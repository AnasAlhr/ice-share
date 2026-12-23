#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
ناقل الملفات المحلي السريع (الإصدار 6) — 100% محلي بدون إنترنت

الميزات الأساسية في هذا الإصدار:
1. يعمل فقط من القرص C:\\ (يرفض التشغيل من الفلاش USB أو أي قرص خارجي).
2. إغلاق حقيقي للخادم: يغلق جميع المنافذ والاتصالات النشطة وخيوط الاكتشاف ويمسح الجلسات والملفات المؤقتة.
3. واجهة نظيفة وبسيطة: إصلاح تداخل وتجاوز عناصر بطاقة QR، وإزالة القوائم المعقدة في مشاركة كمبيوتر مع كمبيوتر.
4. عرض الحواسيب فقط المتصلة بنفس الراوتر (يستبعد الراوتر والهواتف والأجهزة المجهولة) مع اسم الحاسوب واسم المستخدم.
5. نظام دعوات تفاعلي بين حاسوبين:
   - إرسال دعوة -> إشعار عند الطرف الآخر بخيارين: (قبول المشاركة) أو (رفض المشاركة).
   - بعد القبول -> يختار التطبيق الوضع: (إرسال ملف) أو (مشاركة/استقبال ملف).
   - إذا اختار إرسال: يرفع من التطبيق والحاسوب الثاني ينزله تلقائياً.
   - إذا اختار استقبال: تظهر قائمة في الحاسوب الثاني تطلب إدراج الملفات لمشاركتها.
6. 32 مساراً متوازياً حقيقياً في المتصفح (بدون برامج خارجية) عبر مجموعة منافذ محلية متعددة (Multi-Port Pool):
   - متصفح الحاسوب (/p): يعرض في البداية طلب تثبيت إضافة كروم محلية (مُضمَّنة داخل البرنامج كملف ZIP).
   - متصفح الجوال (/m): يعرض في البداية طلب تثبيت مختلفة خاصة بالجوال (تطبيق ويب PWA على الشاشة الرئيسية).
"""
import atexit
import collections
import concurrent.futures
import ctypes
import gc
import hashlib
import http.client
import http.server
import io
import ipaddress
import json
import os
import re
import secrets
import shutil
import socket
import socketserver
import struct
import subprocess
import sys
import tempfile
import threading
import time
import signal
import urllib.parse
import webbrowser
import zipfile
import zlib
from datetime import datetime

def _ensure_std_streams():
    """في أوضاع --noconsole/--windowed قد يكون stdout أو stderr بقيمة None."""
    for _name in ("stdout", "stderr"):
        if getattr(sys, _name, None) is None:
            try:
                setattr(sys, _name, open(os.devnull, "w", encoding="utf-8"))
            except Exception:
                pass


_ensure_std_streams()


def _log_diag(message):
    """سجل تشخيصي آمن لا ينهار حتى في أوضاع --noconsole/--windowed."""
    try:
        stream = getattr(sys, "stderr", None)
        if stream is not None:
            stamp = datetime.now().strftime("%H:%M:%S")
            stream.write(f"[Ice.Share {stamp}] {message}\n")
            stream.flush()
    except Exception:
        pass


APP_TITLE = "ناقل الملفات المحلي"
BASE_PORT = 9876          # المنفذ الرئيسي للخادم الشبكي
WORKER_PORT_COUNT = 5     # + 5 منافذ إضافية = 6 أصول × 6 اتصالات = حتى 36 مساراً متوازياً في المتصفح
CTRL_BASE_PORT = 9920     # لوحة التحكم: 127.0.0.1 فقط
DISCOVERY_PORT = 9870     # UDP: اكتشاف الحواسيب التي تشغّل البرنامج على نفس الراوتر
DISCOVERY_PROBE = b"QRLT-DISCOVER-v2"
DISCOVERY_MCAST_GROUP = "239.255.77.76"
def _resolve_helper_port():
    raw = str(os.environ.get("QRLT_HELPER_PORT", "19876") or "19876").strip()
    try:
        p = int(raw)
        return p if 0 < p < 65536 else 19876
    except (TypeError, ValueError):
        return 19876


HELPER_PORT = _resolve_helper_port()
DISK_SAFETY_MARGIN = 64 * 1024 * 1024
CHUNK = 4 * 1024 * 1024   # حجم القطعة الواحدة (4 ميجابايت)
STREAMS = 32              # عدد المسارات المتوازية
HTTP_TIMEOUT = 60
POLL_WAIT = 20
PEER_TTL = 3600
GIVE_UP_AFTER = 3000
INVITE_TTL = 180
MAX_PEERS = 16
MAX_JSON = 64 * 1024
MAX_FILE_SIZE = 1 << 40       # 1 TB حد أقصى لحجم الملف
MAX_CHUNK_SIZE = CHUNK        # 4 MB حد أقصى لحجم القطعة
MAX_DRAIN_BYTES = 64 * 1024 * 1024
MAX_CHUNK_RETRIES = 4
SPEED_WINDOW = 3.0
SELF_ID = secrets.token_hex(8)
HOST_NAME = (os.environ.get("COMPUTERNAME") or socket.gethostname() or "PC")[:40]
USER_NAME = (os.environ.get("USERNAME") or os.environ.get("USER") or "")[:40]
DISPLAY_HOST = f"{HOST_NAME} ({USER_NAME})" if USER_NAME and USER_NAME.lower() != HOST_NAME.lower() else HOST_NAME
NO_WINDOW = 0x08000000 if os.name == "nt" else 0


# ==============================================================================
# فحص مسار التشغيل: القرص C:\ فقط ومنع التشغيل المباشر من الفلاش USB
# ==============================================================================
def _show_error_box(message):
    if os.name == "nt":
        try:
            msg_box = ctypes.windll.user32.MessageBoxW
            msg_box.argtypes = [ctypes.c_void_p, ctypes.c_wchar_p, ctypes.c_wchar_p, ctypes.c_uint]
            msg_box.restype = ctypes.c_int
            msg_box(None, str(message), APP_TITLE, 0x10)
            return
        except Exception:
            pass
    elif sys.platform == "darwin":
        try:
            esc = str(message).replace('"', '\\"')
            subprocess.run(["osascript", "-e", f'display dialog "{esc}" with title "{APP_TITLE}" buttons {{"OK"}} with icon stop'],
                           capture_output=True, timeout=10)
            return
        except Exception:
            pass
    else:
        for cmd in (["zenity", "--error", f"--title={APP_TITLE}", f"--text={message}"],
                    ["kdialog", "--error", str(message), "--title", APP_TITLE]):
            if shutil.which(cmd[0]):
                try:
                    subprocess.run(cmd, capture_output=True, timeout=10)
                    return
                except Exception:
                    pass
    try:
        sys.stderr.write(str(message) + "\n")
    except Exception:
        pass


def _drive_check_bypassed():
    return ("--allow-any-drive" in sys.argv
            or os.environ.get("QRLT_ALLOW_ANY_DRIVE", "").strip().lower() in ("1", "true", "yes")
            or os.environ.get("QRLT_SKIP_DRIVE_CHECK", "").strip().lower() in ("1", "true", "yes"))


def enforce_c_drive_only():
    """يتحقق على ويندوز من سلامة مسار التشغيل: يسمح بجميع الأقراص المحلية الثابتة (C:, D:, E:...)،
    ويُبقي القفل الصارم على C:\\ فقط عند تمرير --strict-c-drive أو QRLT_STRICT_C_DRIVE=1."""
    if os.name != "nt":
        return True
    if _drive_check_bypassed():
        return True
    strict_c = ("--strict-c-drive" in sys.argv
                or os.environ.get("QRLT_STRICT_C_DRIVE", "").strip().lower() in ("1", "true", "yes"))
    try:
        target = sys.executable if getattr(sys, "frozen", False) else os.path.abspath(__file__)
        target = os.path.realpath(os.path.abspath(target))
        drive, _ = os.path.splitdrive(target)
        drive_upper = drive.upper()
        drive_root = (drive_upper + "\\") if drive_upper else ""
        if not drive_upper:
            _show_error_box("لا يمكن تشغيل البرنامج من مسار شبكي (UNC).\nيرجى نسخه إلى قرص محلي ثابت (مثل C:\\ أو D:\\) ثم تشغيله.")
            return False
        DRIVE_REMOVABLE = 2
        DRIVE_FIXED = 3
        get_drive_type = ctypes.windll.kernel32.GetDriveTypeW
        get_drive_type.argtypes = [ctypes.c_wchar_p]
        get_drive_type.restype = ctypes.c_uint
        drive_type = get_drive_type(drive_root)
        if drive_type == DRIVE_REMOVABLE:
            _show_error_box(
                "تم اكتشاف تشغيل من فلاش USB أو قرص قابل للإزالة.\n"
                "لضمان استقرار التخزين المؤقت والصلاحيات، يرجى نسخ البرنامج إلى قرص محلي ثابت (مثل C:\\ أو D:\\)."
            )
            return False
        if strict_c and (drive_upper != "C:" or drive_type != DRIVE_FIXED):
            _show_error_box(
                f"وضع القفل الصارم مفعّل: المسار الحالي هو ({drive_root}).\n"
                "يرجى نسخ البرنامج إلى القرص C:\\ ثم تشغيله من هناك."
            )
            return False
    except Exception as exc:
        _log_diag(f"Drive check warning (continuing safely): {exc}")
        return True
    return True


# ==============================================================================
# المجلدات المؤقتة والحالة المشتركة
# ==============================================================================
TEMP_ROOT = tempfile.mkdtemp(prefix="qr_local_transfer_v6_")
RECEIVED_DIR = os.path.join(TEMP_ROOT, "received")
SHARED_DIR = os.path.join(TEMP_ROOT, "shared")
OUT_DIR = os.path.join(TEMP_ROOT, "outgoing")
CLIENT_DIR = os.path.join(TEMP_ROOT, "client")
PARTS_DIR = os.path.join(TEMP_ROOT, "parts")
for _folder in (RECEIVED_DIR, SHARED_DIR, OUT_DIR, CLIENT_DIR, PARTS_DIR):
    os.makedirs(_folder, exist_ok=True)

STATE_LOCK = threading.RLock()
STATE_COND = threading.Condition(STATE_LOCK)
SHUTDOWN_EVENT = threading.Event()
SOCK_LOCK = threading.Lock()
ACTIVE_SOCKETS = set()
NET_LOCK = threading.RLock()
LAST_NET_REFRESH = 0.0
_SCAN_LOCK = threading.Lock()
_SCAN_CACHE = {"ts": 0.0, "hosts": []}
_SCAN_CACHE_TTL = 5.0

STATE = {
    "server_enabled": False,
    "net_error": "",
    "mode": "mobile_to_pc",         # "mobile_to_pc" | "pc_to_mobile"
    "security": "approve",          # "approve" | "pin" | "auto"
    "auto_zip": os.environ.get("QRLT_AUTO_ZIP", "0").strip().lower() in ("1", "true", "yes"),
    "pin": "2026",
    "room": f"QR-{int(time.time()) % 900000 + 100000}",
    "devices": {},                  # الموبايلات
    "received": [],
    "shared": [],
    "history": [],
    "peers": {},                    # الحواسيب المتصلة (/p أو البرنامج)
    "transfers": {},
    "client": None,
}


# ==============================================================================
# أدوات مساعدة عامة
# ==============================================================================
def new_id(prefix):
    return f"{prefix}_{int(time.time() * 1000)}_{os.urandom(3).hex()}"


def same_secret(a, b):
    return secrets.compare_digest(str(a or "").encode("utf-8"), str(b or "").encode("utf-8"))


def port_or_none(value):
    try:
        port = int(value)
    except (TypeError, ValueError):
        return None
    return port if 0 < port < 65536 else None


def ip_or_none(value):
    try:
        return str(ipaddress.ip_address(str(value)))
    except ValueError:
        return None


def int_or(value, default):
    try:
        return int(value)
    except (TypeError, ValueError):
        return default


USER_SELECTED_IP = ""


def get_lan_ip_candidates():
    """يعيد قائمة بجميع عناوين الشبكة المحلية (LAN IPv4) مرتبةً حسب الأولوية."""
    candidates = []

    def _add(ip):
        ip = ip_or_none(ip)
        if not ip or ":" in ip:
            return
        if ip.startswith("127.") or ip.startswith("169.254.") or ip == "0.0.0.0":
            return
        if ip not in candidates:
            candidates.append(ip)

    # 1. المسار الافتراضي للخروج نحو الشبكة المحلية
    for target in ("192.168.1.1", "10.255.255.255", "172.16.0.1", "8.8.8.8"):
        s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        try:
            s.settimeout(0.25)
            s.connect((target, 1))
            _add(s.getsockname()[0])
        except Exception:
            pass
        finally:
            s.close()

    # 2. جميع العناوين المرتبطة باسم المضيف
    try:
        for info in socket.getaddrinfo(socket.gethostname(), None, socket.AF_INET):
            _add(info[4][0])
    except Exception:
        pass

    try:
        _add(socket.gethostbyname(socket.gethostname()))
    except Exception:
        pass

    def _rank(ip):
        try:
            addr = ipaddress.ip_address(ip)
        except ValueError:
            return 99
        if not addr.is_private:
            return 50
        # تقليل أولوية شبكات المحاكاة/الافتراضية الشائعة (VirtualBox / libvirt / Docker / WSL)
        if ip.startswith("192.168.56.") or ip.startswith("192.168.122."):
            return 35
        if ip.startswith("172.17.") or ip.startswith("172.18.") or ip.startswith("172.19."):
            return 32
        if ip.startswith("192.168."):
            return 1
        if ip.startswith("10."):
            return 2
        if ip.startswith("172."):
            return 5
        return 10

    candidates.sort(key=_rank)
    return candidates


def get_lan_ip():
    """يختار أفضل عنوان شبكة محلية (LAN IPv4) حقيقي مع احترام اختيار المستخدم اليدوي إن وجد."""
    candidates = get_lan_ip_candidates()
    if USER_SELECTED_IP and USER_SELECTED_IP in candidates:
        return USER_SELECTED_IP
    if not candidates:
        return "127.0.0.1"
    return candidates[0]


def find_free_ports(start_port, count=1, bind_host="0.0.0.0", span=160):
    ports = []
    p = start_port
    limit = min(65535, start_port + span)
    while len(ports) < count and p < limit:
        with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as s:
            try:
                s.bind((bind_host, p))
                ports.append(p)
            except OSError:
                pass
        p += 1
    return ports


ACTIVE_IP = get_lan_ip()
_found_net_ports = find_free_ports(BASE_PORT, 1 + WORKER_PORT_COUNT, bind_host="0.0.0.0")
ACTIVE_PORT = _found_net_ports[0] if _found_net_ports else BASE_PORT
WORKER_PORTS = _found_net_ports[1:] if len(_found_net_ports) > 1 else []
ALL_NET_PORTS = [ACTIVE_PORT] + WORKER_PORTS
_found_ctrl_ports = find_free_ports(CTRL_BASE_PORT, 1, bind_host="127.0.0.1", span=200)
CTRL_PORT = _found_ctrl_ports[0] if _found_ctrl_ports else None
if CTRL_PORT is None:
    _log_diag(f"No free control port found in range {CTRL_BASE_PORT}..{CTRL_BASE_PORT + 200}")


def refresh_network_state(force=False):
    """يعيد فحص عنوان الشبكة المحلية والمنافذ ديناميكياً عند الحاجة أو عند تغيّر الاتصال."""
    global ACTIVE_IP, ACTIVE_PORT, WORKER_PORTS, ALL_NET_PORTS, LAST_NET_REFRESH
    now = time.time()
    with NET_LOCK:
        if not force and (now - LAST_NET_REFRESH) < 5.0:
            return False
        LAST_NET_REFRESH = now
        changed = False
        new_ip = get_lan_ip()
        if new_ip and new_ip != ACTIVE_IP:
            ACTIVE_IP = new_ip
            changed = True
        if force and not NET.servers:
            ports = find_free_ports(BASE_PORT, 1 + WORKER_PORT_COUNT)
            if ports:
                new_active = ports[0]
                new_workers = ports[1:] if len(ports) > 1 else []
                if new_active != ACTIVE_PORT or new_workers != WORKER_PORTS:
                    ACTIVE_PORT = new_active
                    WORKER_PORTS = new_workers
                    ALL_NET_PORTS = [ACTIVE_PORT] + WORKER_PORTS
                    changed = True
        return changed


def is_allowed_cors_origin(origin):
    """يسمح فقط بمصادر الشبكة المحلية وإضافة كروم بدلاً من * المفتوح."""
    if not origin:
        return True
    if origin == "null":
        return False
    try:
        parsed = urllib.parse.urlparse(origin)
        if parsed.scheme == "chrome-extension":
            return bool(parsed.netloc and parsed.netloc.strip())
        if parsed.scheme not in ("http", "https"):
            return False
        host = (parsed.hostname or "").strip().lower()
        if host in ("localhost", "127.0.0.1", "::1"):
            return True
        if host == ACTIVE_IP.lower():
            return True
        addr = ipaddress.ip_address(host)
        return bool(addr.is_private or addr.is_loopback or addr.is_link_local)
    except Exception:
        return False


def check_disk_space(target_dir, required_bytes):
    """يتحقق من توفر المساحة الحرة الفعلية على القرص قبل حجز أو قبول ملف."""
    try:
        req = max(0, int(required_bytes or 0)) + DISK_SAFETY_MARGIN
        free = shutil.disk_usage(target_dir).free
        return free >= req, free
    except Exception:
        return True, 0


def _safe_close_socket(sock):
    """يغلق المقبس بأمان بدون رمي OSError/ValueError على مقبس مغلق أو غير متصل."""
    if sock is None:
        return
    try:
        if sock.fileno() == -1:
            return
    except (OSError, ValueError):
        return
    try:
        sock.shutdown(socket.SHUT_RDWR)
    except (OSError, ValueError):
        pass
    try:
        sock.close()
    except (OSError, ValueError):
        pass


def no_udp_reset(sock):
    try:
        if hasattr(socket, "SIO_UDP_CONNRESET"):
            sock.ioctl(socket.SIO_UDP_CONNRESET, False)
    except Exception:
        pass


def http_json(method, ip, port, path, body=None, headers=None, timeout=5):
    conn = http.client.HTTPConnection(ip, port, timeout=timeout)
    try:
        hdrs = dict(headers or {})
        data = None
        if body is not None:
            data = json.dumps(body).encode("utf-8")
            hdrs["Content-Type"] = "application/json"
        conn.request(method, path, body=data, headers=hdrs)
        resp = conn.getresponse()
        raw = resp.read()
        try:
            parsed = json.loads(raw.decode("utf-8") or "{}")
        except ValueError:
            parsed = {}
        return resp.status, (parsed if isinstance(parsed, dict) else {})
    finally:
        conn.close()


# ==============================================================================
# توليد إضافة كروم المحلية (Manifest V3 ZIP) وملفات PWA للجوال
# ==============================================================================
def build_chrome_extension_zip():
    """يبني إضافة كروم تفاعلية (Manifest V3) متكاملة مع الأداة المساعدة وجسر /p مع أقل صلاحيات ضرورية."""
    default_host = f"{ACTIVE_IP}:{ACTIVE_PORT}"
    manifest = {
        "manifest_version": 3,
        "name": "ناقل الملفات المحلي — دعوات و32 مسار",
        "version": "2.1.0",
        "description": "استقبال دعوات المشاركة بالخلفية والتكامل مع الأداة المساعدة (32 اتصالاً متزامناً) مع بديل تلقائي عبر المتصفح.",
        "permissions": ["notifications", "storage", "alarms", "tabs", "nativeMessaging"],
        "host_permissions": ["http://*/*"],
        "background": {"service_worker": "background.js"},
        "content_scripts": [
            {
                "matches": ["http://*/*"],
                "js": ["bridge.js"],
                "run_at": "document_idle",
                "all_frames": False,
            }
        ],
        "action": {"default_title": "ناقل الملفات المحلي", "default_popup": "popup.html"},
    }
    bridge_js = r"""
(() => {
  'use strict';
  const meta = document.querySelector('meta[name="qrlt-app"][content="ice-share"]');
  if (!meta) return;
  const ALLOWED_TYPES = new Set([
    'QRLT_PING',
    'QRLT_HELPER_STATUS',
    'QRLT_HELPER_DOWNLOAD',
    'QRLT_POLL_NOW',
  ]);
  window.addEventListener('message', (ev) => {
    if (ev.source !== window || !ev.data || ev.data.source !== 'qrlt-page') return;
    const { reqId, msg } = ev.data;
    if (!reqId || !msg || !ALLOWED_TYPES.has(msg.type)) return;
    try {
      chrome.runtime.sendMessage(msg, (resp) => {
        const err = chrome.runtime.lastError ? chrome.runtime.lastError.message : null;
        window.postMessage({
          source: 'qrlt-ext',
          reqId,
          resp: err ? { ok: false, mode: 'browser_fallback', error: err } : (resp || { ok: false }),
        }, window.location.origin);
      });
    } catch (e) {
      window.postMessage({
        source: 'qrlt-ext',
        reqId,
        resp: { ok: false, mode: 'browser_fallback', error: String(e) },
      }, window.location.origin);
    }
  });
  window.postMessage({ source: 'qrlt-ext', event: 'BRIDGE_READY', version: '2.1.0' }, window.location.origin);
})();
"""
    background_js = r"""
const ICON_DATA = 'data:image/png;base64,iVBORw0KGgoAAAANSUhEUgAAAAEAAAABCAYAAAAfFcSJAAAADUlEQVR42mP8z8BQDwAEhQGAhKmMIQAAAABJRU5ErkJggg==';
const DEFAULT_HOST = '__DEFAULT_HOST__';
const BASE_PORTS = [9876, 9877, 9878, 9879, 9880, 9881, 9882, 9883, 9884, 9885, 9886, 9887, 9888, 9889, 9890];
let polling = false;
let discovering = false;
let failCount = 0;
let pendingInvite = null;
let seenInvites = new Set();

function normalizeHost(raw) {
  return String(raw || '').trim().replace(/^https?:\/\//i, '').replace(/\/.*$/, '');
}

function splitHost(host) {
  const clean = normalizeHost(host);
  const idx = clean.lastIndexOf(':');
  if (idx > 0) {
    const port = Number(clean.slice(idx + 1));
    return { ip: clean.slice(0, idx), port: (port > 0 && port < 65536) ? port : 9876 };
  }
  return { ip: clean, port: 9876 };
}

function isPrivateOrLoopbackHost(hostname) {
  const h = String(hostname || '').toLowerCase();
  if (h === 'localhost' || h === '127.0.0.1' || h === '::1') return true;
  const m = /^(\d{1,3})\.(\d{1,3})\.(\d{1,3})\.(\d{1,3})$/.exec(h);
  if (!m) return false;
  const a = Number(m[1]), b = Number(m[2]);
  if (a === 10 || a === 127) return true;
  if (a === 192 && b === 168) return true;
  if (a === 172 && b >= 16 && b <= 31) return true;
  return false;
}

function isValidLocalDownloadUrl(rawUrl) {
  try {
    const u = new URL(String(rawUrl || ''));
    if (u.protocol !== 'http:') return false;
    if (u.username || u.password) return false;
    if (!isPrivateOrLoopbackHost(u.hostname)) return false;
    if (u.pathname !== '/api/peer/file') return false;
    return true;
  } catch (e) {
    return false;
  }
}

function isTrustedSender(sender) {
  if (!sender) return false;
  if (sender.id && sender.id !== chrome.runtime.id) return false;
  if (!sender.tab || !sender.url) return true; // extension popup / internal
  try {
    const u = new URL(sender.url);
    return u.protocol === 'http:' && isPrivateOrLoopbackHost(u.hostname);
  } catch (e) {
    return false;
  }
}

function fetchWithTimeout(url, opts = {}, ms = 2500) {
  const ctrl = new AbortController();
  const timer = setTimeout(() => ctrl.abort(), ms);
  return fetch(url, { ...opts, signal: ctrl.signal, cache: 'no-store' }).finally(() => clearTimeout(timer));
}

async function getCfg() {
  const d = await chrome.storage.local.get(['host', 'peerId', 'secret', 'version', 'status', 'hostId', 'hostName', 'clientId', 'lastSeen', 'failCount', 'helperMode']);
  let clientId = d.clientId || '';
  if (!clientId) {
    clientId = 'ext_' + Date.now().toString(36) + '_' + Math.random().toString(36).slice(2, 10);
    await chrome.storage.local.set({ clientId });
  }
  return {
    host: normalizeHost(d.host || DEFAULT_HOST),
    peerId: d.peerId || '',
    secret: d.secret || '',
    version: Number(d.version || 0),
    status: d.status || 'waiting',
    hostId: d.hostId || '',
    hostName: d.hostName || '',
    clientId,
    lastSeen: Number(d.lastSeen || 0),
    failCount: Number(d.failCount || 0),
    helperMode: d.helperMode || 'unknown',
  };
}

async function saveCfg(patch) {
  await chrome.storage.local.set(patch);
}

function guessPcName() {
  const u = navigator.userAgent || '';
  const os = /Windows/i.test(u) ? 'Windows' : /Mac/i.test(u) ? 'Mac' : /Linux/i.test(u) ? 'Linux' : 'PC';
  return 'حاسوب ' + os + ' (إضافة)';
}

async function probeIdentity(host, ms = 1000) {
  const clean = normalizeHost(host);
  if (!clean) return null;
  try {
    const r = await fetchWithTimeout(`http://${clean}/api/identity`, {}, ms);
    if (!r.ok) return null;
    const d = await r.json();
    if (d && d.app === 'qr_local_transfer' && d.kind === 'pc') {
      const { ip, port } = splitHost(clean);
      const activePort = Number(d.port || port || 9876);
      return {
        host: `${ip}:${activePort}`,
        hostId: String(d.id || ''),
        hostName: String(d.name || ''),
      };
    }
  } catch (e) {}
  return null;
}

async function discoverHost(preferredHost = '') {
  if (discovering) return null;
  discovering = true;
  try {
    const pref = normalizeHost(preferredHost);
    const def = normalizeHost(DEFAULT_HOST);
    const tried = new Set();

    const tryOne = async (h, ms = 900) => {
      const c = normalizeHost(h);
      if (!c || tried.has(c)) return null;
      tried.add(c);
      return probeIdentity(c, ms);
    };

    if (pref) {
      const hit = await tryOne(pref, 1100);
      if (hit) return hit;
    }
    if (def && def !== pref) {
      const hit = await tryOne(def, 1100);
      if (hit) return hit;
    }

    const seedIps = [];
    if (pref) seedIps.push(splitHost(pref).ip);
    if (def && !seedIps.includes(splitHost(def).ip)) seedIps.push(splitHost(def).ip);
    if (!seedIps.includes('127.0.0.1')) seedIps.push('127.0.0.1');

    for (const ip of seedIps) {
      if (!ip) continue;
      const hits = await Promise.all(BASE_PORTS.map((p) => tryOne(`${ip}:${p}`, 650)));
      const found = hits.find(Boolean);
      if (found) return found;
    }

    const subnetSeed = seedIps.find((ip) => /^\d+\.\d+\.\d+\.\d+$/.test(ip) && !ip.startsWith('127.'));
    if (subnetSeed) {
      const prefix = subnetSeed.split('.').slice(0, 3).join('.');
      const targetPort = (pref ? splitHost(pref).port : (def ? splitHost(def).port : 9876)) || 9876;
      const portsToScan = targetPort === 9876 ? [9876] : [targetPort, 9876];
      for (const port of portsToScan) {
        const candidates = [];
        for (let i = 1; i <= 254; i++) {
          const cand = `${prefix}.${i}:${port}`;
          if (!tried.has(cand)) candidates.push(cand);
        }
        const batchSize = 32;
        for (let i = 0; i < candidates.length; i += batchSize) {
          const batch = candidates.slice(i, i + batchSize);
          const hits = await Promise.all(batch.map((cand) => tryOne(cand, 550)));
          const found = hits.find(Boolean);
          if (found) return found;
        }
      }
    }
    return null;
  } finally {
    discovering = false;
  }
}

async function openOrFocusPeerTab(host, peerId, secret) {
  const qs = peerId && secret ? `?peer_id=${encodeURIComponent(peerId)}&secret=${encodeURIComponent(secret)}` : '';
  const target = `http://${host}/p${qs}`;
  try {
    const tabs = await chrome.tabs.query({ url: `http://${host}/p*` });
    if (tabs && tabs.length > 0) {
      const tab = tabs[0];
      await chrome.tabs.update(tab.id, { url: target, active: true });
      if (tab.windowId) {
        try { await chrome.windows.update(tab.windowId, { focused: true }); } catch (e) {}
      }
      return target;
    }
  } catch (e) {}
  await chrome.tabs.create({ url: target });
  return target;
}

async function ensureRegistered(cfg, forceNew = false) {
  if (!forceNew && cfg.peerId && cfg.secret) return cfg;
  const payload = {
    name: guessPcName(),
    kind: 'browser',
    is_computer: true,
    client_id: cfg.clientId,
  };
  if (!forceNew && cfg.peerId && cfg.secret) {
    payload.peer_id = cfg.peerId;
    payload.secret = cfg.secret;
  }
  const r = await fetchWithTimeout(`http://${cfg.host}/api/peer/hello`, {
    method: 'POST',
    headers: { 'Content-Type': 'application/json' },
    body: JSON.stringify(payload),
  }, 5000);
  const d = await r.json();
  if (!r.ok || !d.ok) throw new Error('hello_failed');
  failCount = 0;
  const next = {
    ...cfg,
    host: cfg.host,
    peerId: d.peer_id,
    secret: d.secret,
    version: 0,
    status: 'waiting',
    hostId: String(d.host_id || cfg.hostId || ''),
    hostName: String(d.host_name || cfg.hostName || ''),
    lastSeen: Date.now(),
    failCount: 0,
  };
  await saveCfg({
    host: next.host,
    peerId: next.peerId,
    secret: next.secret,
    version: 0,
    status: 'waiting',
    hostId: next.hostId,
    hostName: next.hostName,
    lastSeen: next.lastSeen,
    failCount: 0,
  });
  return next;
}

async function showInviteNotification(cfg, invId, hostName) {
  pendingInvite = { host: cfg.host, peerId: cfg.peerId, secret: cfg.secret, inviteId: invId };
  chrome.notifications.create('qrlt-inv-' + invId, {
    type: 'basic',
    iconUrl: ICON_DATA,
    title: 'دعوة مشاركة ملفات',
    message: `${hostName || cfg.host} يرسل لك دعوة مشاركة. هل توافق؟`,
    buttons: [{ title: 'قبول المشاركة' }, { title: 'رفض المشاركة' }],
    requireInteraction: true,
    priority: 2,
  });
}

async function pollOnce() {
  if (polling) return;
  polling = true;
  try {
    let cfg = await getCfg();
    if (!cfg.host) {
      const discovered = await discoverHost('');
      if (!discovered) {
        failCount += 1;
        await saveCfg({ status: 'offline', failCount });
        return;
      }
      cfg.host = discovered.host;
      cfg.hostId = discovered.hostId;
      cfg.hostName = discovered.hostName;
      cfg.peerId = '';
      cfg.secret = '';
      cfg.version = 0;
      await saveCfg({ host: cfg.host, hostId: cfg.hostId, hostName: cfg.hostName, peerId: '', secret: '', version: 0, status: 'waiting', failCount: 0 });
    }
    cfg = await ensureRegistered(cfg);
    const url = `http://${cfg.host}/api/peer/poll?peer_id=${encodeURIComponent(cfg.peerId)}&secret=${encodeURIComponent(cfg.secret)}&since=${cfg.version}`;
    const r = await fetchWithTimeout(url, {}, 25000);
    if (r.status === 403 || r.status === 404) {
      failCount = 0;
      await ensureRegistered({ ...cfg, peerId: '', secret: '', version: 0 }, true);
      return;
    }
    if (!r.ok) {
      failCount += 1;
      if (failCount >= 3) await saveCfg({ status: 'offline', failCount });
      return;
    }
    const v = await r.json();
    failCount = 0;
    const now = Date.now();
    if (cfg.hostId && v.host_id && String(v.host_id) !== cfg.hostId) {
      await ensureRegistered({ ...cfg, peerId: '', secret: '', version: 0, hostId: String(v.host_id) }, true);
      return;
    }
    if (v.status === 'closed') {
      await saveCfg({ peerId: '', secret: '', version: 0, status: 'waiting', lastSeen: now, failCount: 0 });
      return;
    }
    const nextStatus = v.status || 'waiting';
    await saveCfg({
      version: Number(v.version || 0),
      status: nextStatus,
      hostId: String(v.host_id || cfg.hostId || ''),
      hostName: String(v.host_name || cfg.hostName || ''),
      lastSeen: now,
      failCount: 0,
    });
    if (nextStatus === 'session') return;
    if (v.invite && v.invite.id && !seenInvites.has(v.invite.id)) {
      seenInvites.add(v.invite.id);
      await showInviteNotification(cfg, v.invite.id, v.host_name);
    }
  } catch (e) {
    failCount += 1;
    let cfg = null;
    try { cfg = await getCfg(); } catch (_) {}
    if (failCount >= 2 && cfg) {
      const found = await discoverHost(cfg.host);
      if (found) {
        const hostChanged = found.host !== cfg.host || (cfg.hostId && found.hostId && found.hostId !== cfg.hostId);
        const nextCfg = {
          ...cfg,
          host: found.host,
          hostId: found.hostId,
          hostName: found.hostName,
          peerId: hostChanged ? '' : cfg.peerId,
          secret: hostChanged ? '' : cfg.secret,
          version: hostChanged ? 0 : cfg.version,
        };
        await saveCfg({
          host: nextCfg.host,
          hostId: nextCfg.hostId,
          hostName: nextCfg.hostName,
          peerId: nextCfg.peerId,
          secret: nextCfg.secret,
          version: nextCfg.version,
          status: 'waiting',
          lastSeen: Date.now(),
          failCount: 0,
        });
        failCount = 0;
        try {
          await ensureRegistered(nextCfg, hostChanged);
          return;
        } catch (_) {}
      }
    }
    if (failCount >= 3) await saveCfg({ status: 'offline', failCount });
  } finally {
    polling = false;
  }
}

async function respondInvite(allow) {
  if (!pendingInvite) return;
  const info = pendingInvite;
  pendingInvite = null;
  try {
    const r = await fetchWithTimeout(`http://${info.host}/api/peer/respond`, {
      method: 'POST',
      headers: { 'Content-Type': 'application/json' },
      body: JSON.stringify({
        peer_id: info.peerId,
        secret: info.secret,
        invite_id: info.inviteId,
        allow: !!allow,
      }),
    }, 5000);
    if (r.ok) {
      failCount = 0;
      await saveCfg({ status: allow ? 'accepted' : 'waiting', lastSeen: Date.now(), failCount: 0 });
    }
    if (allow) await openOrFocusPeerTab(info.host, info.peerId, info.secret);
  } catch (e) {}
}

function tryNativeHelper(payload) {
  return new Promise((resolve) => {
    if (!chrome.runtime.sendNativeMessage) return resolve(null);
    try {
      chrome.runtime.sendNativeMessage('com.iceshare.helper', payload, (resp) => {
        if (chrome.runtime.lastError || !resp || !resp.ok) return resolve(null);
        resolve(resp);
      });
    } catch (_) { resolve(null); }
  });
}

async function checkHelperStatus() {
  const nat = await tryNativeHelper({ action: 'health' });
  if (nat) {
    await saveCfg({ helperMode: 'native' });
    return { ok: true, mode: 'native', data: nat };
  }
  try {
    const r = await fetchWithTimeout('http://127.0.0.1:__HELPER_PORT__/health', {}, 1200);
    if (r.ok) {
      const data = await r.json();
      await saveCfg({ helperMode: 'http' });
      return { ok: true, mode: 'http', data };
    }
  } catch (_) {}
  await saveCfg({ helperMode: 'browser_fallback' });
  return { ok: false, mode: 'browser_fallback' };
}

chrome.notifications.onButtonClicked.addListener((notifId, btnIdx) => {
  if (!notifId.startsWith('qrlt-inv-')) return;
  chrome.notifications.clear(notifId);
  respondInvite(btnIdx === 0);
});

chrome.runtime.onInstalled.addListener(() => {
  chrome.storage.local.get(['host'], (d) => {
    if (!d.host && DEFAULT_HOST) chrome.storage.local.set({ host: DEFAULT_HOST });
  });
  chrome.alarms.create('qrlt_poll', { periodInMinutes: 0.25 });
  checkHelperStatus();
  pollOnce();
});

chrome.runtime.onStartup.addListener(() => {
  failCount = 0;
  chrome.alarms.create('qrlt_poll', { periodInMinutes: 0.25 });
  checkHelperStatus();
  pollOnce();
});

chrome.alarms.onAlarm.addListener((a) => {
  if (a.name === 'qrlt_poll') pollOnce();
});

chrome.runtime.onMessage.addListener((msg, sender, sendResponse) => {
  if (!msg || typeof msg !== 'object') return;
  if (!isTrustedSender(sender)) {
    sendResponse({ ok: false, error: 'forbidden_sender' });
    return true;
  }
  if (msg.type === 'QRLT_PING') {
    sendResponse({ ok: true, turbo: 32, version: '2.1.0', bridge: true });
    return true;
  }
  if (msg.type === 'QRLT_GET_STATUS') {
    getCfg().then((cfg) => sendResponse({ ok: true, ...cfg }));
    return true;
  }
  if (msg.type === 'QRLT_AUTO_DISCOVER') {
    (async () => {
      const cfg = await getCfg();
      await saveCfg({ status: 'discovering' });
      const found = await discoverHost(cfg.host);
      if (!found) {
        await saveCfg({ status: 'offline' });
        sendResponse({ ok: false });
        return;
      }
      failCount = 0;
      await saveCfg({ host: found.host, hostId: found.hostId, hostName: found.hostName, peerId: '', secret: '', version: 0, status: 'waiting', lastSeen: Date.now(), failCount: 0 });
      try { await ensureRegistered({ ...cfg, host: found.host, hostId: found.hostId, hostName: found.hostName, peerId: '', secret: '', version: 0 }, true); } catch (_) {}
      sendResponse({ ok: true, host: found.host, hostName: found.hostName });
    })();
    return true;
  }
  if (msg.type === 'QRLT_SET_HOST') {
    const manualHost = normalizeHost(msg.host);
    (async () => {
      const cfg = await getCfg();
      let targetHost = manualHost || cfg.host;
      await saveCfg({ status: 'connecting' });
      let hit = targetHost ? await probeIdentity(targetHost, 1200) : null;
      if (!hit) hit = await discoverHost(targetHost);
      if (hit) {
        targetHost = hit.host;
        failCount = 0;
        const nextCfg = { ...cfg, host: targetHost, hostId: hit.hostId, hostName: hit.hostName, peerId: '', secret: '', version: 0 };
        await saveCfg({ host: targetHost, hostId: hit.hostId, hostName: hit.hostName, peerId: '', secret: '', version: 0, status: 'waiting', lastSeen: Date.now(), failCount: 0 });
        try {
          await ensureRegistered(nextCfg, true);
          sendResponse({ ok: true, host: targetHost, status: 'waiting' });
          return;
        } catch (_) {}
      }
      await saveCfg({ host: targetHost, peerId: '', secret: '', version: 0, status: 'offline' });
      sendResponse({ ok: false, host: targetHost, status: 'offline' });
    })();
    return true;
  }
  if (msg.type === 'QRLT_CONNECT_AND_OPEN') {
    const manualHost = normalizeHost(msg.host);
    (async () => {
      let cfg = await getCfg();
      let targetHost = manualHost || cfg.host;
      await saveCfg({ status: 'connecting' });
      let hit = targetHost ? await probeIdentity(targetHost, 1200) : null;
      if (!hit) {
        await saveCfg({ status: 'discovering' });
        hit = await discoverHost(targetHost);
      }
      if (!hit) {
        await saveCfg({ status: 'offline' });
        sendResponse({ ok: false, host: targetHost, status: 'offline' });
        return;
      }
      failCount = 0;
      const sameHost = hit.host === cfg.host && (!cfg.hostId || hit.hostId === cfg.hostId);
      cfg = await ensureRegistered({
        ...cfg,
        host: hit.host,
        hostId: hit.hostId,
        hostName: hit.hostName,
        peerId: sameHost ? cfg.peerId : '',
        secret: sameHost ? cfg.secret : '',
        version: sameHost ? cfg.version : 0,
      }, !sameHost);
      await openOrFocusPeerTab(cfg.host, cfg.peerId, cfg.secret);
      sendResponse({ ok: true, host: cfg.host, status: cfg.status });
    })().catch(async () => {
      await saveCfg({ status: 'offline' });
      sendResponse({ ok: false, status: 'offline' });
    });
    return true;
  }
  if (msg.type === 'QRLT_OPEN_PAGE') {
    getCfg().then(async (cfg) => {
      await openOrFocusPeerTab(cfg.host, cfg.peerId, cfg.secret);
      sendResponse({ ok: true });
    });
    return true;
  }
  if (msg.type === 'QRLT_HELPER_STATUS') {
    checkHelperStatus().then((res) => sendResponse(res));
    return true;
  }
  if (msg.type === 'QRLT_HELPER_DOWNLOAD') {
    (async () => {
      const p = msg.payload || {};
      if (!isValidLocalDownloadUrl(p.url)) {
        sendResponse({ ok: false, mode: 'rejected', error: 'untrusted_download_url' });
        return;
      }
      const payload = Object.assign({ action: 'download' }, p);
      const nat = await tryNativeHelper(payload);
      if (nat) {
        await saveCfg({ helperMode: 'native' });
        sendResponse({ ok: true, mode: 'native', data: nat });
        return;
      }
      try {
        const r = await fetchWithTimeout('http://127.0.0.1:__HELPER_PORT__/download', {
          method: 'POST',
          headers: { 'Content-Type': 'application/json' },
          body: JSON.stringify(p),
        }, 300000);
        const data = await r.json().catch(() => ({}));
        if (r.ok && data.ok) {
          await saveCfg({ helperMode: 'http' });
          sendResponse({ ok: true, mode: 'http', data });
          return;
        }
        sendResponse({ ok: false, mode: 'browser_fallback', error: data.error || ('HTTP ' + r.status) });
      } catch (err) {
        await saveCfg({ helperMode: 'browser_fallback' });
        sendResponse({ ok: false, mode: 'browser_fallback', error: String(err) });
      }
    })();
    return true;
  }
  if (msg.type === 'QRLT_POLL_NOW') {
    Promise.all([pollOnce(), checkHelperStatus()]).then(([, h]) => sendResponse({ ok: true, helper: h }));
    return true;
  }
});

setInterval(pollOnce, 4000);
""".replace("__DEFAULT_HOST__", default_host).replace("__HELPER_PORT__", str(HELPER_PORT))

    popup_html = """<!DOCTYPE html>
<html lang="ar" dir="rtl">
<head>
<meta charset="UTF-8" />
<style>
  body { width: 296px; margin: 0; padding: 12px; font-family: system-ui, -apple-system, BlinkMacSystemFont, 'Segoe UI', 'Noto Sans Arabic', 'DejaVu Sans', Tahoma, Arial, sans-serif; background: #f8fafc; color: #0f172a; }
  h3 { margin: 0 0 8px; font-size: 14px; }
  input { width: 100%; box-sizing: border-box; padding: 7px 8px; border: 1px solid #cbd5e1; border-radius: 8px; direction: ltr; text-align: left; font-family: monospace; }
  button { width: 100%; margin-top: 8px; border: 0; border-radius: 8px; padding: 9px; font-weight: 800; cursor: pointer; color: #fff; background: #2563eb; }
  button.sec { background: #059669; }
  button.soft { background: #e2e8f0; color: #0f172a; }
  .st { font-size: 12px; color: #334155; margin-top: 8px; font-weight: 700; line-height: 1.5; }
  .hst { font-size: 11px; margin-top: 6px; padding: 6px 8px; border-radius: 8px; background: #fffbeb; color: #92400e; border: 1px solid #fcd34d; font-weight: 700; line-height: 1.5; }
  .hst.ok { background: #ecfdf5; color: #065f46; border-color: #6ee7b7; }
  .row { display: flex; gap: 6px; margin-top: 6px; }
  .row button { margin-top: 0; padding: 7px; font-size: 12px; }
</style>
</head>
<body>
  <h3>⚡ ناقل الملفات — إضافة الدعوات</h3>
  <input id="host" type="text" placeholder="192.168.1.10:9876" />
  <button id="save">ربط وفتح النقل</button>
  <div class="row">
    <button id="set-host" class="soft">حفظ العنوان</button>
    <button id="discover" class="soft">🔍 بحث تلقائي</button>
  </div>
  <div class="row">
    <button id="open" class="sec">فتح (/p)</button>
    <button id="refresh" class="soft">↻ فحص الأداة</button>
  </div>
  <div id="st" class="st">جارٍ التحقق…</div>
  <div id="helper-st" class="hst">جارٍ فحص الأداة المساعدة…</div>
  <script src="popup.js"></script>
</body>
</html>
"""
    popup_js = """
const $ = (id) => document.getElementById(id);
const STATUS_MAP = {
  waiting: '🟢 متصل وينتظر الدعوات',
  invited: '🟡 لديك دعوة الآن!',
  accepted: '🟢 تم قبول المشاركة',
  session: '🟢 في جلسة نقل',
  connecting: '🔄 جارٍ الاتصال بالمضيف…',
  discovering: '🔍 جارٍ البحث تلقائياً عن المضيف…',
  offline: '🔴 الحاسوب المضيف غير متاح',
};
function renderHelper(h) {
  const el = $('helper-st');
  if (!el) return;
  if (h && h.ok && h.mode === 'native') {
    el.className = 'hst ok';
    el.textContent = '🚀 الوضع السريع: الأداة المساعدة متصلة (Native Messaging — 32 اتصالاً)';
  } else if (h && h.ok && h.mode === 'http') {
    el.className = 'hst ok';
    el.textContent = '🚀 الوضع السريع: الأداة المساعدة متصلة (HTTP محلي — 32 اتصالاً)';
  } else {
    el.className = 'hst';
    el.textContent = '🐢 الوضع البديل: الأداة المساعدة غير متصلة (التنزيل عبر المتصفح فقط)';
  }
}
function refresh() {
  chrome.runtime.sendMessage({ type: 'QRLT_GET_STATUS' }, (d) => {
    if (!d) return;
    if (d.host && document.activeElement !== $('host')) $('host').value = d.host;
    $('st').textContent = STATUS_MAP[d.status] || '⚪ غير مرتبط';
  });
}
function refreshHelper() {
  chrome.runtime.sendMessage({ type: 'QRLT_HELPER_STATUS' }, (h) => renderHelper(h));
}
$('save').onclick = () => {
  $('st').textContent = '🔄 جارٍ الربط وفتح النقل…';
  chrome.runtime.sendMessage({ type: 'QRLT_CONNECT_AND_OPEN', host: $('host').value }, (res) => {
    if (res && res.host) $('host').value = res.host;
    refresh();
  });
};
$('set-host').onclick = () => {
  $('st').textContent = '🔄 جارٍ حفظ العنوان…';
  chrome.runtime.sendMessage({ type: 'QRLT_SET_HOST', host: $('host').value }, (res) => {
    if (res && res.host) $('host').value = res.host;
    refresh();
  });
};
$('discover').onclick = () => {
  $('st').textContent = '🔍 جارٍ البحث تلقائياً…';
  chrome.runtime.sendMessage({ type: 'QRLT_AUTO_DISCOVER' }, (res) => {
    if (res && res.host) $('host').value = res.host;
    refresh();
  });
};
$('refresh').onclick = () => {
  $('helper-st').className = 'hst';
  $('helper-st').textContent = 'جارٍ إعادة فحص الأداة والمضيف…';
  chrome.runtime.sendMessage({ type: 'QRLT_POLL_NOW' }, (res) => {
    if (res && res.helper) renderHelper(res.helper);
    refresh();
  });
};
$('open').onclick = () => chrome.runtime.sendMessage({ type: 'QRLT_OPEN_PAGE' });
chrome.storage.onChanged.addListener(() => refresh());
refresh();
refreshHelper();
"""
    readme_txt = (
        "طريقة تثبيت إضافة الدعوات والتكامل مع الأداة المساعدة (Chrome / Edge / Brave / Chromium):\n"
        "1. فك الضغط عن هذا الملف (ZIP) في مجلد.\n"
        "2. افتح صفحة الإضافات في المتصفح: chrome://extensions (أو edge://extensions / brave://extensions).\n"
        "3. فعّل 'وضع مطوّر البرامج' (Developer mode).\n"
        "4. اضغط 'تحميل إضافة غير مضغوطة' (Load unpacked) واختر المجلد.\n"
        f"5. الإضافة مبرمجة تلقائياً على الحاسوب المضيف: {default_host}\n"
        "6. الصلاحيات المطلوبة (بالحد الأدنى):\n"
        "   - notifications: إشعارات الدعوة (قبول / رفض).\n"
        "   - storage: حفظ عنوان المضيف وحالة الأداة المساعدة.\n"
        "   - alarms: استطلاع الدعوات بالخلفية في Manifest V3.\n"
        "   - tabs: فتح/إظهار صفحة النقل (/p).\n"
        "   - nativeMessaging: التواصل المباشر الآمن مع الأداة المساعدة (com.iceshare.helper).\n"
        "   - host_permissions (http://*/*): ضروري لأن Chrome MV3 لا يقبل أنماطاً جزئية مثل http://192.168.*/* لاكتشاف الأجهزة على الشبكة المحلية.\n"
        "7. ملاحظة مهمة: الإضافة وحدها لا تتجاوز حد اتصالات المتصفح؛ للتنزيل بـ 32 اتصالاً متزامناً فعلياً شغّل الأداة المساعدة (أو النسخة المستقلة Ice.Share-Helper).\n"
        "   وإذا لم تعمل الأداة المساعدة، ينتقل التنزيل تلقائياً للطريقة البديلة عبر المتصفح دون توقف أو فقدان ملفات.\n"
    )
    buf = io.BytesIO()
    with zipfile.ZipFile(buf, "w", zipfile.ZIP_DEFLATED) as zf:
        zf.writestr("manifest.json", json.dumps(manifest, ensure_ascii=False, indent=2))
        zf.writestr("bridge.js", bridge_js)
        zf.writestr("background.js", background_js)
        zf.writestr("popup.html", popup_html)
        zf.writestr("popup.js", popup_js)
        zf.writestr("طريقة_التثبيت.txt", readme_txt)
    return buf.getvalue()


def _make_app_icon_png(size=192):
    """يولّد أيقونة PNG حقيقية بألوان ice.share باستخدام المكتبة القياسية فقط."""
    def _chunk(ctype, data):
        body = ctype + data
        return struct.pack(">I", len(data)) + body + struct.pack(">I", zlib.crc32(body) & 0xFFFFFFFF)

    rows = bytearray()
    cx = size / 2.0
    cy = size / 2.0
    r_outer = size * 0.42
    r_inner = size * 0.24
    for y in range(size):
        rows.append(0)
        dy = y - cy
        for x in range(size):
            dx = x - cx
            dist = (dx * dx + dy * dy) ** 0.5
            t = (x + y) / (2.0 * size)
            # تدرج أزرق-كحلي مع حلقة بيضاء في المنتصف
            if r_inner < dist < r_outer and abs(dx) > size * 0.06:
                rows.extend((248, 250, 252, 255))
            elif dist <= r_inner * 0.65:
                rows.extend((56, 189, 248, 255))
            else:
                rr = int(15 + 22 * t)
                gg = int(23 + 76 * t)
                bb = int(42 + 193 * t)
                rows.extend((rr, gg, bb, 255))
    raw_ihdr = struct.pack(">IIBBBBB", size, size, 8, 6, 0, 0, 0)
    png = b"\x89PNG\r\n\x1a\n"
    png += _chunk(b"IHDR", raw_ihdr)
    png += _chunk(b"IDAT", zlib.compress(bytes(rows), 6))
    png += _chunk(b"IEND", b"")
    return png


_ICON_192_PNG = _make_app_icon_png(192)
_ICON_512_PNG = _make_app_icon_png(512)


def build_helper_zip():
    """يبني حزمة البرنامج المساعد الخفيف (Helper) لتنزيل الملفات بـ 32 اتصالاً متزامناً حقيقياً."""
    helper_py = '#!/usr/bin/env python3\n# -*- coding: utf-8 -*-\n"""Ice.Share Companion Helper — تنزيل بـ 32 اتصالاً متزامناً حقيقياً مع حماية Origin/SSRF ومقاييس دقيقة."""\nimport concurrent.futures\nimport hashlib\nimport http.client\nimport http.server\nimport ipaddress\nimport json\nimport os\nimport re\nimport shutil\nimport socketserver\nimport sys\nimport threading\nimport time\nimport urllib.parse\n\nHELPER_PORT = int(os.environ.get("QRLT_HELPER_PORT", "__HELPER_PORT__") or "__HELPER_PORT__")\nDEFAULT_STREAMS = 32\nCHUNK = 4 * 1024 * 1024\nSAFETY_MARGIN = 64 * 1024 * 1024\nMAX_DOWNLOAD_SIZE = 1 << 40\n_WIN_RESERVED = {\n    "CON", "PRN", "AUX", "NUL",\n    *(f"COM{i}" for i in range(1, 10)),\n    *(f"LPT{i}" for i in range(1, 10)),\n}\n\n\ndef get_downloads_dir():\n    return os.path.join(os.path.expanduser("~"), "Downloads")\n\n\ndef sanitize_name(name):\n    raw = os.path.basename(str(name or "").replace("\\\\", "/"))\n    clean = "".join("_" if (c in \'<>:"/\\\\|?*\' or ord(c) < 32) else c for c in raw).strip(" .")\n    if not clean or clean in (".", ".."):\n        return "file"\n    stem = clean.split(".", 1)[0].upper()\n    if stem in _WIN_RESERVED:\n        clean = "_" + clean\n    return clean[:180]\n\n\ndef _is_private_or_loopback_ip(host):\n    if not host:\n        return False\n    h = str(host).strip().strip("[]").lower()\n    if h in ("localhost", "127.0.0.1", "::1"):\n        return True\n    try:\n        addr = ipaddress.ip_address(h)\n        return bool(addr.is_private or addr.is_loopback or addr.is_link_local)\n    except ValueError:\n        return False\n\n\ndef allowed_origin(origin):\n    """يسمح فقط بإضافة المتصفح أو عناوين الشبكة المحلية الخاصة/المحلية ويرفض المواقع الخارجية أو null."""\n    if not origin:\n        return True\n    if str(origin).strip().lower() == "null":\n        return False\n    try:\n        p = urllib.parse.urlparse(str(origin))\n        if p.scheme == "chrome-extension":\n            return bool(p.netloc and re.fullmatch(r"[a-p]{32}|[A-Za-z0-9_-]{8,64}", p.netloc))\n        if p.scheme not in ("http", "https"):\n            return False\n        return _is_private_or_loopback_ip(p.hostname or "")\n    except Exception:\n        return False\n\n\ndef validate_download_url(url):\n    """يمنع SSRF ويسمح فقط بـ http:// نحو عنوان محلي/شبكة خاصة ومسار /api/peer/file."""\n    p = urllib.parse.urlparse(str(url or ""))\n    if p.scheme != "http":\n        raise ValueError("forbidden_scheme")\n    if p.username or p.password:\n        raise ValueError("forbidden_userinfo")\n    if not _is_private_or_loopback_ip(p.hostname or ""):\n        raise ValueError("forbidden_target_host")\n    allow_any_path = os.environ.get("QRLT_HELPER_ALLOW_ANY_PATH", "").strip() == "1"\n    if not allow_any_path and p.path != "/api/peer/file":\n        raise ValueError("forbidden_target_path")\n    return p\n\n\ndef download_parallel(url, dest_name, size, ports=None, streams=DEFAULT_STREAMS, dest_dir=None, chunk_size=CHUNK):\n    parsed = validate_download_url(url)\n    host = parsed.hostname\n    base_port = parsed.port or 9876\n    path_q = parsed.path + (("?" + parsed.query) if parsed.query else "")\n    port_list = []\n    for p in (ports or []):\n        try:\n            pi = int(p)\n            if 0 < pi < 65536 and pi not in port_list:\n                port_list.append(pi)\n        except (TypeError, ValueError):\n            pass\n    if not port_list:\n        port_list = [base_port]\n    elif base_port not in port_list:\n        port_list.insert(0, base_port)\n\n    size = int(size or 0)\n    if size < 0 or size > MAX_DOWNLOAD_SIZE:\n        raise ValueError("invalid_size")\n    chunk_size = max(64 * 1024, int(chunk_size or CHUNK))\n\n    dl_dir = dest_dir if dest_dir else get_downloads_dir()\n    os.makedirs(dl_dir, exist_ok=True)\n    clean = sanitize_name(dest_name)\n    free = shutil.disk_usage(dl_dir).free\n    if size > 0 and free < size + SAFETY_MARGIN:\n        raise OSError("no_space")\n\n    base, ext = os.path.splitext(clean)\n    n = 0\n    while True:\n        out_path = os.path.join(dl_dir, clean if n == 0 else f"{base} ({n}){ext}")\n        if not os.path.exists(out_path):\n            break\n        n += 1\n\n    started_at = time.perf_counter()\n    if size == 0:\n        with open(out_path, "wb"):\n            pass\n        return out_path, {\n            "mode": "helper",\n            "bytes_total": 0,\n            "chunks_total": 0,\n            "chunks_unique": 0,\n            "peak_concurrent": 0,\n            "retries": 0,\n            "ports_used": [],\n            "duration_sec": round(time.perf_counter() - started_at, 4),\n            "speed_mbps": 0.0,\n            "sha256": hashlib.sha256(b"").hexdigest(),\n        }\n\n    part_path = out_path + ".qrltpart"\n    with open(part_path, "wb") as fp:\n        fp.truncate(size)\n\n    total_chunks = (size + chunk_size - 1) // chunk_size\n    lock = threading.Lock()\n    stats = {\n        "bytes": 0,\n        "active": 0,\n        "peak": 0,\n        "retries": 0,\n        "done": set(),\n        "ports_used": set(),\n    }\n\n    def fetch_chunk(idx):\n        start = idx * chunk_size\n        end = min(size, start + chunk_size) - 1\n        need = end - start + 1\n        last_err = None\n        for attempt in range(max(4, len(port_list) + 2)):\n            port = port_list[(idx + attempt) % len(port_list)] if attempt < len(port_list) else base_port\n            conn = None\n            entered = False\n            try:\n                if attempt > 0:\n                    with lock:\n                        stats["retries"] += 1\n                conn = http.client.HTTPConnection(host, port, timeout=60)\n                with lock:\n                    stats["active"] += 1\n                    entered = True\n                    if stats["active"] > stats["peak"]:\n                        stats["peak"] = stats["active"]\n                conn.request("GET", path_q, headers={"Range": f"bytes={start}-{end}"})\n                resp = conn.getresponse()\n                if resp.status not in (200, 206):\n                    last_err = RuntimeError(f"HTTP {resp.status}")\n                    resp.read()\n                    continue\n                expected_sha = (resp.getheader("X-Chunk-SHA256") or "").strip().lower()\n                if resp.status == 200 and total_chunks > 1:\n                    raw_all = resp.read()\n                    if len(raw_all) < end + 1:\n                        raise IOError("short_full_body")\n                    data = raw_all[start:end + 1]\n                else:\n                    chunks_buf = []\n                    got = 0\n                    while got < need:\n                        buf = resp.read(min(1 << 20, need - got))\n                        if not buf:\n                            break\n                        chunks_buf.append(buf)\n                        got += len(buf)\n                    data = b"".join(chunks_buf)\n                if len(data) != need:\n                    raise IOError(f"short_chunk_{idx}: {len(data)} != {need}")\n                if expected_sha and hashlib.sha256(data).hexdigest().lower() != expected_sha:\n                    raise IOError(f"chunk_sha256_mismatch_{idx}")\n                with lock:\n                    if idx not in stats["done"]:\n                        with open(part_path, "r+b") as fp:\n                            fp.seek(start)\n                            fp.write(data)\n                        stats["done"].add(idx)\n                        stats["bytes"] += len(data)\n                        stats["ports_used"].add(port)\n                return\n            except Exception as exc:\n                last_err = exc\n                time.sleep(min(1.5, 0.15 * (attempt + 1)))\n            finally:\n                if entered:\n                    with lock:\n                        stats["active"] = max(0, stats["active"] - 1)\n                if conn:\n                    conn.close()\n        raise last_err or RuntimeError(f"chunk_{idx}_failed")\n\n    workers = max(1, min(int(streams or DEFAULT_STREAMS), total_chunks, 32))\n    try:\n        with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as pool:\n            futs = [pool.submit(fetch_chunk, i) for i in range(total_chunks)]\n            for f in concurrent.futures.as_completed(futs):\n                f.result()\n        if len(stats["done"]) != total_chunks or stats["bytes"] != size:\n            raise IOError(f"incomplete_download: {len(stats[\'done\'])}/{total_chunks} chunks, {stats[\'bytes\']}/{size} bytes")\n        h_final = hashlib.sha256()\n        with open(part_path, "rb") as fp:\n            while True:\n                buf = fp.read(1 << 20)\n                if not buf:\n                    break\n                h_final.update(buf)\n        os.replace(part_path, out_path)\n    except Exception:\n        try:\n            if os.path.exists(part_path):\n                os.remove(part_path)\n        except OSError:\n            pass\n        raise\n\n    dur = max(0.0001, time.perf_counter() - started_at)\n    return out_path, {\n        "mode": "helper",\n        "bytes_total": size,\n        "chunks_total": total_chunks,\n        "chunks_unique": len(stats["done"]),\n        "workers_requested": workers,\n        "peak_concurrent": stats["peak"],\n        "retries": stats["retries"],\n        "ports_used": sorted(stats["ports_used"]),\n        "duration_sec": round(dur, 4),\n        "speed_mbps": round((size / (1024 * 1024)) / dur, 2),\n        "sha256": h_final.hexdigest(),\n    }\n\n\nclass HelperServer(socketserver.ThreadingMixIn, http.server.HTTPServer):\n    daemon_threads = True\n    allow_reuse_address = True\n\n\nclass HelperHandler(http.server.BaseHTTPRequestHandler):\n    def log_message(self, fmt, *args):\n        return\n\n    def _cors(self):\n        origin = self.headers.get("Origin", "")\n        if origin and allowed_origin(origin):\n            self.send_header("Access-Control-Allow-Origin", origin)\n            self.send_header("Vary", "Origin")\n        self.send_header("Access-Control-Allow-Methods", "GET, POST, OPTIONS")\n        self.send_header("Access-Control-Allow-Headers", "Content-Type")\n        self.send_header("X-Content-Type-Options", "nosniff")\n\n    def _json(self, obj, code=200):\n        raw = json.dumps(obj, ensure_ascii=False).encode("utf-8")\n        self.send_response(code)\n        self._cors()\n        self.send_header("Content-Type", "application/json; charset=utf-8")\n        self.send_header("Content-Length", str(len(raw)))\n        self.send_header("Cache-Control", "no-store")\n        self.end_headers()\n        self.wfile.write(raw)\n\n    def do_OPTIONS(self):\n        origin = self.headers.get("Origin", "")\n        if origin and not allowed_origin(origin):\n            self.send_response(403)\n            self.send_header("Content-Length", "0")\n            self.end_headers()\n            return\n        self.send_response(204)\n        self._cors()\n        self.send_header("Content-Length", "0")\n        self.end_headers()\n\n    def do_GET(self):\n        origin = self.headers.get("Origin", "")\n        if origin and not allowed_origin(origin):\n            return self._json({"ok": False, "error": "forbidden_origin"}, 403)\n        if self.path.startswith("/health"):\n            return self._json({\n                "ok": True,\n                "helper": "ice_share_helper",\n                "mode": "http",\n                "streams": DEFAULT_STREAMS,\n                "port": HELPER_PORT,\n            })\n        return self._json({"ok": False, "error": "not_found"}, 404)\n\n    def do_POST(self):\n        origin = self.headers.get("Origin", "")\n        if origin and not allowed_origin(origin):\n            return self._json({"ok": False, "error": "forbidden_origin"}, 403)\n        sfs = (self.headers.get("Sec-Fetch-Site") or "").strip().lower()\n        if sfs == "cross-site" and not str(origin).startswith("chrome-extension://"):\n            return self._json({"ok": False, "error": "forbidden_cross_site"}, 403)\n        if not self.path.startswith("/download"):\n            return self._json({"ok": False, "error": "not_found"}, 404)\n        try:\n            try:\n                length = int(self.headers.get("Content-Length", "0") or 0)\n            except (TypeError, ValueError):\n                return self._json({"ok": False, "error": "bad_length"}, 400)\n            if length < 0 or length > 64 * 1024:\n                return self._json({"ok": False, "error": "payload_too_large"}, 413)\n            body = json.loads((self.rfile.read(length) or b"{}").decode("utf-8"))\n            out, metrics = download_parallel(\n                body["url"],\n                body.get("name", "file"),\n                int(body.get("size", 0)),\n                body.get("ports") or [],\n                int(body.get("streams", 32)),\n            )\n            return self._json({"ok": True, "path": out, "mode": "http", "metrics": metrics})\n        except ValueError as exc:\n            return self._json({"ok": False, "error": str(exc)}, 403)\n        except Exception as exc:\n            return self._json({"ok": False, "error": str(exc)}, 500)\n\n\ndef run_helper_server(port=None):\n    bind_port = int(port or HELPER_PORT)\n    print(f"Ice.Share Helper listening on http://127.0.0.1:{bind_port} (up to 32 parallel connections)")\n    HelperServer(("127.0.0.1", bind_port), HelperHandler).serve_forever()\n\n\nif __name__ == "__main__":\n    run_helper_server()\n'.replace('__HELPER_PORT__', str(HELPER_PORT))
    native_host_py = '#!/usr/bin/env python3\n# -*- coding: utf-8 -*-\n"""Chrome Native Messaging stdio host wrapper for Ice.Share Companion Helper."""\nimport json\nimport os\nimport struct\nimport sys\n\nif not getattr(sys, "frozen", False):\n    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))\nimport qrlt_helper\n\n\ndef read_msg():\n    raw_len = sys.stdin.buffer.read(4)\n    if len(raw_len) < 4:\n        return None\n    msg_len = struct.unpack("<I", raw_len)[0]\n    data = sys.stdin.buffer.read(msg_len)\n    if not data:\n        return None\n    return json.loads(data.decode("utf-8"))\n\n\ndef send_msg(obj):\n    raw = json.dumps(obj, ensure_ascii=False).encode("utf-8")\n    sys.stdout.buffer.write(struct.pack("<I", len(raw)))\n    sys.stdout.buffer.write(raw)\n    sys.stdout.buffer.flush()\n\n\ndef main():\n    while True:\n        msg = read_msg()\n        if msg is None:\n            break\n        try:\n            action = msg.get("action", "health")\n            if action == "health":\n                send_msg({\n                    "ok": True,\n                    "helper": "ice_share_helper",\n                    "mode": "native",\n                    "streams": qrlt_helper.DEFAULT_STREAMS,\n                    "port": qrlt_helper.HELPER_PORT,\n                })\n            elif action == "download":\n                out, metrics = qrlt_helper.download_parallel(\n                    msg["url"],\n                    msg.get("name", "file"),\n                    int(msg.get("size", 0)),\n                    msg.get("ports") or [],\n                    int(msg.get("streams", 32)),\n                )\n                send_msg({"ok": True, "path": out, "mode": "native", "metrics": metrics})\n            else:\n                send_msg({"ok": False, "error": "unknown_action"})\n        except Exception as exc:\n            send_msg({"ok": False, "error": str(exc)})\n\n\nif __name__ == "__main__":\n    main()\n'
    install_native_py = '#!/usr/bin/env python3\n# -*- coding: utf-8 -*-\n"""Registers com.iceshare.helper Native Messaging host for Chrome/Edge/Brave/Chromium on Windows / macOS / Linux."""\nimport json\nimport os\nimport sys\n\n\ndef _verify_manifest_file(path):\n    try:\n        return os.path.isfile(path) and os.path.getsize(path) > 20\n    except OSError:\n        return False\n\n\ndef install(ext_id, host_binary=None, base_dirs=None):\n    ext_id = str(ext_id or "").strip()\n    if not ext_id:\n        print("Error: extension ID is required.")\n        return False\n    here = os.path.dirname(os.path.abspath(__file__))\n    if host_binary and os.path.isfile(host_binary):\n        host_path = os.path.abspath(host_binary)\n    else:\n        host_path = os.path.join(here, "native_host.py")\n    manifest = {\n        "name": "com.iceshare.helper",\n        "description": "Ice.Share Companion Helper (up to 32 parallel connections)",\n        "path": host_path,\n        "type": "stdio",\n        "allowed_origins": [f"chrome-extension://{ext_id}/"],\n    }\n    if os.name == "nt":\n        bat_path = os.path.join(here, "native_host.bat")\n        if host_binary and os.path.isfile(host_binary):\n            bat_body = f\'@echo off\\r\\nchcp 65001 >nul\\r\\ncd /d "%~dp0"\\r\\n"{os.path.abspath(host_binary)}" --native-host %*\\r\\n\'\n        else:\n            py_exec = sys.executable if (sys.executable and not getattr(sys, "frozen", False)) else ""\n            if py_exec and os.path.isfile(py_exec):\n                bat_body = f\'@echo off\\r\\nchcp 65001 >nul\\r\\ncd /d "%~dp0"\\r\\n"{py_exec}" "%~dp0native_host.py" %*\\r\\n\'\n            else:\n                bat_body = (\n                    "@echo off\\r\\n"\n                    "chcp 65001 >nul\\r\\n"\n                    \'cd /d "%~dp0"\\r\\n\'\n                    \'if exist "%~dp0ice_share_helper.exe" (\\r\\n\'\n                    \'  "%~dp0ice_share_helper.exe" --native-host %*\\r\\n\'\n                    "  exit /b %ERRORLEVEL%\\r\\n"\n                    ")\\r\\n"\n                    "where py >nul 2>nul\\r\\n"\n                    "if %ERRORLEVEL%==0 (\\r\\n"\n                    \'  py -3 "%~dp0native_host.py" %*\\r\\n\'\n                    "  exit /b %ERRORLEVEL%\\r\\n"\n                    ")\\r\\n"\n                    \'python "%~dp0native_host.py" %*\\r\\n\'\n                )\n        with open(bat_path, "w", encoding="utf-8") as bf:\n            bf.write(bat_body)\n        manifest["path"] = bat_path\n        out = os.path.join(here, "com.iceshare.helper.json")\n        with open(out, "w", encoding="utf-8") as mf:\n            json.dump(manifest, mf, ensure_ascii=False, indent=2)\n        if not _verify_manifest_file(out):\n            print("Failed to verify generated manifest file:", out)\n            return False\n        try:\n            import winreg\n        except ImportError:\n            print("Warning: winreg module unavailable; register manifest manually:", out)\n            return False\n        reg_keys = [\n            r"Software\\Google\\Chrome\\NativeMessagingHosts\\com.iceshare.helper",\n            r"Software\\Microsoft\\Edge\\NativeMessagingHosts\\com.iceshare.helper",\n            r"Software\\Chromium\\NativeMessagingHosts\\com.iceshare.helper",\n            r"Software\\BraveSoftware\\Brave-Browser\\NativeMessagingHosts\\com.iceshare.helper",\n        ]\n        ok_any = False\n        for key_path in reg_keys:\n            try:\n                with winreg.CreateKey(winreg.HKEY_CURRENT_USER, key_path) as k:\n                    winreg.SetValueEx(k, "", 0, winreg.REG_SZ, out)\n                print("Registered Native Messaging host in Windows Registry:", key_path)\n                ok_any = True\n            except (OSError, PermissionError, Exception) as exc:\n                print(f"Skipped Registry key ({key_path}): {exc}")\n        if not ok_any:\n            print("Failed to register Native Messaging host in Registry. Manifest path:", out)\n        return ok_any\n    else:\n        if os.path.isfile(host_path):\n            try:\n                os.chmod(host_path, 0o755)\n            except OSError:\n                pass\n        if base_dirs is not None:\n            target_dirs = list(base_dirs)\n        elif sys.platform == "darwin":\n            target_dirs = [\n                os.path.expanduser("~/Library/Application Support/Google/Chrome/NativeMessagingHosts"),\n                os.path.expanduser("~/Library/Application Support/Chromium/NativeMessagingHosts"),\n                os.path.expanduser("~/Library/Application Support/Microsoft Edge/NativeMessagingHosts"),\n                os.path.expanduser("~/Library/Application Support/BraveSoftware/Brave-Browser/NativeMessagingHosts"),\n            ]\n        else:\n            target_dirs = [\n                os.path.expanduser("~/.config/google-chrome/NativeMessagingHosts"),\n                os.path.expanduser("~/.config/chromium/NativeMessagingHosts"),\n                os.path.expanduser("~/.config/microsoft-edge/NativeMessagingHosts"),\n                os.path.expanduser("~/.config/BraveSoftware/Brave-Browser/NativeMessagingHosts"),\n            ]\n        ok_any = False\n        for target_dir in target_dirs:\n            try:\n                os.makedirs(target_dir, exist_ok=True)\n                out = os.path.join(target_dir, "com.iceshare.helper.json")\n                with open(out, "w", encoding="utf-8") as mf:\n                    json.dump(manifest, mf, ensure_ascii=False, indent=2)\n                if _verify_manifest_file(out):\n                    print("Registered Native Messaging host:", out)\n                    ok_any = True\n                else:\n                    print(f"Manifest verification failed for {out}")\n            except OSError as exc:\n                print(f"Skipped {target_dir}: {exc}")\n        if not ok_any:\n            print("ERROR: Could not create Native Messaging manifest in any valid directory.")\n        return ok_any\n\n\nif __name__ == "__main__":\n    eid = sys.argv[1] if len(sys.argv) > 1 else input("Enter Chrome Extension ID: ")\n    ok = install(eid)\n    sys.exit(0 if ok else 1)\n'
    native_manifest = json.dumps({
        "name": "com.iceshare.helper",
        "description": "Ice.Share Companion Helper (up to 32 parallel connections)",
        "path": "native_host.py",
        "type": "stdio",
        "allowed_origins": ["chrome-extension://REPLACE_WITH_EXTENSION_ID/"]
    }, ensure_ascii=False, indent=2)
    run_bat = (
        "@echo off\r\n"
        "chcp 65001 >nul\r\n"
        "title Ice.Share Helper\r\n"
        'cd /d "%~dp0"\r\n'
        'if exist "%~dp0ice_share_helper.exe" (\r\n'
        '  "%~dp0ice_share_helper.exe" --helper\r\n'
        '  exit /b %ERRORLEVEL%\r\n'
        ")\r\n"
        "where py >nul 2>nul\r\n"
        "if %ERRORLEVEL%==0 (\r\n"
        '  py -3 "%~dp0qrlt_helper.py"\r\n'
        "  goto :end\r\n"
        ")\r\n"
        'python "%~dp0qrlt_helper.py"\r\n'
        ":end\r\n"
        "pause\r\n"
    )
    run_sh = (
        "#!/usr/bin/env bash\n"
        "set -e\n"
        'DIR="$(cd "$(dirname "$0")" && pwd)"\n'
        'if [ -x "$DIR/ice_share_helper" ]; then\n'
        '  exec "$DIR/ice_share_helper" --helper\n'
        "fi\n"
        'exec python3 "$DIR/qrlt_helper.py"\n'
    )
    readme = (
        "الأداة المساعدة — Ice.Share Companion Helper\n"
        "============================================\n"
        "1) الفائدة: تنزيل الملفات حتى 32 اتصالاً متزامناً فعلياً خارج قيود المتصفح.\n"
        f"2) المنفذ المحلي الآمن: http://127.0.0.1:{HELPER_PORT} (يرفض المواقع الخارجية وOrigin: null وروابط الإنترنت العامة).\n"
        "3) التشغيل بدون Python: يمكنك تشغيل ملف البرنامج المستقل نفسه بالخيار --helper أو --native-host\n"
        "   أو تحميل حزمة الأداة المساعدة المستقلة المبنية عبر GitHub Actions (Windows x64/x86، macOS Intel/Apple Silicon، Linux x86_64).\n"
        "4) طريقة التشغيل اليدوية (إذا استخدمت السكربتات):\n"
        "   - Windows: فك الضغط ثم شغّل run_helper.bat (يعمل من أي مجلد حتى مع الفراغات والأحرف العربية).\n"
        "   - macOS / Linux: chmod +x run_helper.sh && ./run_helper.sh\n"
        "5) عند عدم تشغيل الأداة المساعدة: ينتقل صفحة /p تلقائياً للطريقة البديلة عبر المتصفح دون توقف أو تلف ملفات.\n"
    )
    buf = io.BytesIO()
    with zipfile.ZipFile(buf, "w", zipfile.ZIP_DEFLATED) as zf:
        zf.writestr("qrlt_helper.py", helper_py)
        zf.writestr("native_host.py", native_host_py)
        zf.writestr("install_native_host.py", install_native_py)
        zf.writestr("run_helper.bat", run_bat)
        zf.writestr("run_helper.sh", run_sh)
        zf.writestr("native_host_manifest.json", native_manifest)
        zf.writestr("طريقة_التشغيل_والأمان.txt", readme)
    return buf.getvalue()


MOBILE_MANIFEST_JSON = json.dumps({
    "name": "ناقل الملفات — الجوال",
    "short_name": "ناقل الملفات",
    "start_url": "/m",
    "display": "standalone",
    "background_color": "#0f172a",
    "theme_color": "#2563eb",
    "lang": "ar",
    "dir": "rtl",
    "icons": [
        {"src": "/icon-192.png", "sizes": "192x192", "type": "image/png", "purpose": "any maskable"},
        {"src": "/icon-512.png", "sizes": "512x512", "type": "image/png", "purpose": "any maskable"},
    ],
}, ensure_ascii=False)

MOBILE_SW_JS = """
self.addEventListener('install', (e) => { self.skipWaiting(); });
self.addEventListener('activate', (e) => { e.waitUntil(self.clients.claim()); });
self.addEventListener('fetch', (e) => { /* تمرير مباشر للشبكة المحلية */ });
"""


# ==============================================================================
# اكتشاف الحواسيب فقط على نفس الراوتر (مع استبعاد الراوتر والهواتف والأجهزة المجهولة)
# ==============================================================================
MOBILE_ROUTER_OUI = {
    # Apple mobile / general (MAC random عادة للهواتف الحديثة)
    "000393": "Apple", "0017F2": "Apple", "001B63": "Apple", "001FF3": "Apple",
    "001247": "Samsung", "001599": "Samsung", "001632": "Samsung", "001D25": "Samsung",
    "00E0FC": "Huawei", "00259E": "Huawei", "001882": "Huawei",
    "286C07": "Xiaomi", "34CE00": "Xiaomi", "F8A45F": "Xiaomi",
    "50C7BF": "TP-Link", "98DAC4": "TP-Link", "A0F3C1": "TP-Link", "EC086B": "TP-Link",
    "14CC20": "TP-Link", "B04E26": "TP-Link",
    "240AC4": "Espressif", "30AEA4": "Espressif", "3C6105": "Espressif", "84F3EB": "Espressif",
    "0418D6": "Ubiquiti", "245A4C": "Ubiquiti", "F09FC2": "Ubiquiti", "788A20": "Ubiquiti",
    "4419B6": "Hikvision", "BCAD28": "Hikvision", "C056E3": "Hikvision",
    "D83134": "Roku", "B0A737": "Roku",
    "00095B": "Netgear", "A00460": "Netgear", "20E52A": "Netgear",
    "00055D": "D-Link", "1CAFF7": "D-Link", "28107B": "D-Link",
}

PC_BRAND_OUI = {
    "001B77": "Intel", "3CA9F4": "Intel", "4CEB42": "Intel", "0013CE": "Intel", "0002B3": "Intel",
    "00E04C": "Realtek",
    "001422": "Dell", "180373": "Dell", "F8DB88": "Dell",
    "3CD92B": "HP", "00215A": "HP",
    "28D244": "Lenovo",
    "001D60": "ASUS", "2C56DC": "ASUS", "F46D04": "ASUS", "305A3A": "ASUS",
    "00155D": "Microsoft", "0017FA": "Microsoft", "001DD8": "Microsoft", "7C1E52": "Microsoft",
}

MOBILE_NAME_KEYS = ("iphone", "ipad", "ipod", "android", "galaxy", "redmi", "poco", "xiaomi",
                    "huawei", "honor", "oppo", "vivo", "realme", "oneplus", "pixel", "router",
                    "gateway", "mikrotik", "tp-link", "tplink", "camera", "hikvision", "printer", "roku")

ARP_RE = re.compile(r"(\d{1,3}(?:\.\d{1,3}){3})\s+(?:0x\S+\s+0x\S+\s+)?([0-9A-Fa-f]{2}(?:[-:][0-9A-Fa-f]{2}){5})")
IP_NEIGH_RE = re.compile(r"(\d{1,3}(?:\.\d{1,3}){3})\s+dev\s+\S+\s+lladdr\s+([0-9A-Fa-f]{2}(?::[0-9A-Fa-f]{2}){5})")
PC_PORTS = (445, 139, 3389, 22, 5900)


def read_arp_table():
    text = ""
    try:
        if os.name == "nt":
            raw = subprocess.run(["arp", "-a"], stdin=subprocess.DEVNULL, capture_output=True, timeout=3, creationflags=NO_WINDOW).stdout
            text = raw.decode("utf-8", "ignore")
        elif sys.platform == "darwin":
            raw = subprocess.run(["arp", "-an"], stdin=subprocess.DEVNULL, capture_output=True, timeout=3).stdout
            text = raw.decode("utf-8", "ignore")
        else:
            if os.path.isfile("/proc/net/arp"):
                with open("/proc/net/arp", encoding="utf-8", errors="ignore") as fp:
                    text = fp.read()
            if not text.strip():
                for cmd in (["ip", "neigh"], ["arp", "-n"]):
                    if shutil.which(cmd[0]):
                        raw = subprocess.run(cmd, stdin=subprocess.DEVNULL, capture_output=True, timeout=3).stdout
                        text = raw.decode("utf-8", "ignore")
                        if text.strip():
                            break
    except Exception:
        return []
    rows, seen = [], set()
    for ip, mac in (ARP_RE.findall(text) + IP_NEIGH_RE.findall(text)):
        valid_ip = ip_or_none(ip)
        if not valid_ip or valid_ip in seen:
            continue
        mac = mac.replace("-", ":").lower()
        try:
            first_octet = int(mac[:2], 16)
        except ValueError:
            continue
        if mac in ("00:00:00:00:00:00", "ff:ff:ff:ff:ff:ff") or (first_octet & 1):
            continue
        seen.add(valid_ip)
        rows.append((valid_ip, mac))
    return rows


def probe_computer_port(ip):
    """يتحقق بسرعة إذا كان الجهاز يفتح منفذ حاسوب (SMB/NetBIOS/RDP/SSH/VNC)."""
    for port in PC_PORTS:
        try:
            with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as s:
                s.settimeout(0.22)
                if s.connect_ex((ip, port)) == 0:
                    return True
        except Exception:
            pass
    return False


def get_netbios_name(ip):
    """على ويندوز: يحاول جلب اسم الحاسوب واسم المستخدم المسجَّل عبر NetBIOS."""
    if os.name != "nt" or os.environ.get("QRLT_DISABLE_NETBIOS", "").strip() == "1":
        return "", ""
    try:
        raw = subprocess.run(["nbtstat", "-A", ip], stdin=subprocess.DEVNULL, capture_output=True, timeout=1.5,
                             creationflags=NO_WINDOW).stdout
        text = raw.decode("utf-8", "ignore")
        host, user = "", ""
        for line in text.splitlines():
            m = re.match(r"\s*([A-Za-z0-9_\-\.\s]{1,20}?)\s+<([0-9A-Fa-f]{2})>\s+UNIQUE", line)
            if not m:
                continue
            val = m.group(1).strip()
            code = m.group(2).upper()
            if code == "00" and not host:
                host = val
            elif code == "03" and val.upper() != host.upper() and not user:
                user = val
        return host, user
    except Exception:
        return "", ""


def resolve_computer_info(ip):
    is_pc = probe_computer_port(ip)
    hostname = ""
    try:
        hostname = socket.gethostbyaddr(ip)[0].split(".")[0]
    except Exception:
        pass
    nb_host, nb_user = ("", "")
    if os.name == "nt" and (is_pc or not hostname):
        nb_host, nb_user = get_netbios_name(ip)
        if nb_host:
            is_pc = True
    return ip, is_pc, (nb_host or hostname), nb_user


def discover_hosts(wait=1.2, known_ips=None, force=False):
    now = time.time()
    with _SCAN_LOCK:
        if not force and (now - _SCAN_CACHE["ts"]) < _SCAN_CACHE_TTL and _SCAN_CACHE["hosts"]:
            return list(_SCAN_CACHE["hosts"])
    found = {}
    try:
        sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    except OSError as exc:
        _log_diag(f"UDP socket creation failed: {exc}")
        return []
    try:
        sock.setsockopt(socket.SOL_SOCKET, socket.SO_BROADCAST, 1)
        try:
            sock.setsockopt(socket.IPPROTO_IP, socket.IP_MULTICAST_TTL, 1)
        except OSError:
            pass
        no_udp_reset(sock)
        sock.settimeout(0.2)
        parts = ACTIVE_IP.split(".")
        targets = ["255.255.255.255", DISCOVERY_MCAST_GROUP, "224.0.0.251", "127.0.0.1"]
        if len(parts) == 4 and not ACTIVE_IP.startswith("127."):
            targets.append(".".join(parts[:3]) + ".255")
        # إضافة فقط العناوين المعروفة (من ARP/النظراء النشطين) بدلاً من إغراق كل 254 عنواناً
        if known_ips:
            for kip in list(known_ips)[:48]:
                if kip and kip != ACTIVE_IP and kip not in targets:
                    targets.append(kip)
        for t in targets:
            try:
                sock.sendto(DISCOVERY_PROBE, (t, DISCOVERY_PORT))
            except OSError:
                pass
        deadline = time.time() + wait
        while time.time() < deadline:
            try:
                data, addr = sock.recvfrom(2048)
            except socket.timeout:
                continue
            except OSError:
                time.sleep(0.02)
                continue
            try:
                info = json.loads(data.decode("utf-8"))
            except ValueError:
                continue
            if isinstance(info, dict) and info.get("app") == "qr_local_transfer" and info.get("id") != SELF_ID:
                found[addr[0]] = info
    finally:
        sock.close()

    results, seen = [], set()
    for ip, info in found.items():
        port = port_or_none(info.get("port"))
        if port is None:
            continue
        try:
            status, ident = http_json("GET", ip, port, "/api/identity", timeout=2)
        except Exception:
            continue
        if status != 200 or ident.get("kind") != "pc" or ident.get("id") != info.get("id"):
            continue
        pid = str(ident["id"])
        if pid == SELF_ID or pid in seen:
            continue
        seen.add(pid)
        results.append({
            "id": pid,
            "name": str(ident.get("name") or ip)[:60],
            "username": str(ident.get("username") or "")[:40],
            "ip": ip,
            "port": port,
        })
    with _SCAN_LOCK:
        _SCAN_CACHE["ts"] = time.time()
        _SCAN_CACHE["hosts"] = list(results)
    return results


def scan_computers_only():
    """يعيد قائمة الحواسيب فقط المتصلة بنفس الراوتر (يستبعد الراوتر والهواتف والأجهزة المجهولة)."""
    parts = ACTIVE_IP.split(".")
    prefix = ".".join(parts[:3]) if len(parts) == 4 and not ACTIVE_IP.startswith("127.") else ""
    arp = [(ip, mac) for ip, mac in read_arp_table() if prefix and ip.startswith(prefix + ".") and ip != ACTIVE_IP]
    with STATE_LOCK:
        peer_ips = {p["ip"] for p in STATE["peers"].values() if p["status"] != "closed"}
    try:
        hosts = discover_hosts(wait=1.0, known_ips=[ip for ip, _ in arp] + list(peer_ips))
    except Exception as exc:
        _log_diag(f"discover_hosts fallback to ARP only: {exc}")
        hosts = []
    host_by_ip = {h["ip"]: h for h in hosts}

    # تصفية أولية لاستبعاد الراوتر وعناوين MAC العشوائية (الهواتف) وشركات الهواتف/الراوترات
    candidates = []
    mac_by_ip = {}
    for ip, mac in arp:
        if ip.endswith(".1") or ip.endswith(".254"):
            continue
        mac_by_ip[ip] = mac
        if ip in host_by_ip:
            candidates.append(ip)
            continue
        hexmac = re.sub(r"[^0-9A-Fa-f]", "", mac).upper()
        oui = hexmac[:6]
        is_randomized = bool(len(hexmac) >= 2 and (int(hexmac[:2], 16) & 0x02))
        if is_randomized and oui not in PC_BRAND_OUI:
            # الجوالات الحديثة تستخدم MAC عشوائي — نفحص فقط إذا كانت تفتح منفذ حاسوب لاحقاً
            candidates.append(ip)
            continue
        if oui in MOBILE_ROUTER_OUI:
            continue
        candidates.append(ip)

    resolved = {}
    if candidates:
        pool = concurrent.futures.ThreadPoolExecutor(max_workers=16)
        futs = [pool.submit(resolve_computer_info, ip) for ip in candidates]
        try:
            for fut in concurrent.futures.as_completed(futs, timeout=4):
                try:
                    ip, is_pc, hname, uname = fut.result()
                    resolved[ip] = (is_pc, hname, uname)
                except Exception:
                    continue
        except Exception:
            pass
        if sys.version_info >= (3, 9):
            pool.shutdown(wait=False, cancel_futures=True)
        else:
            pool.shutdown(wait=False)

    with STATE_LOCK:
        peers = [dict(p) for p in STATE["peers"].values() if p["status"] != "closed"]
    peer_by_ip = {}
    for p in peers:
        peer_by_ip.setdefault(p["ip"], p)

    rows = []
    for ip in candidates:
        host = host_by_ip.get(ip)
        peer = peer_by_ip.get(ip)
        is_pc, hname, uname = resolved.get(ip, (False, "", ""))
        mac = mac_by_ip.get(ip, "")
        hexmac = re.sub(r"[^0-9A-Fa-f]", "", mac).upper()
        oui = hexmac[:6]
        low_name = (hname or "").lower()
        if any(k in low_name for k in MOBILE_NAME_KEYS):
            continue
        # يظهر فقط إذا: يشغّل البرنامج، أو متصل من متصفح حاسوب (/p)، أو ثبت أنه حاسوب (منفذ PC / NetBIOS / شركة PC)
        is_known_pc_oui = oui in PC_BRAND_OUI
        if not (host or (peer and peer.get("is_computer")) or is_pc or is_known_pc_oui):
            continue
        comp_name = (host["name"] if host else "") or hname or (peer["name"] if peer else "") or f"PC-{ip.split('.')[-1]}"
        user_name = (host["username"] if host else "") or uname or (peer.get("username", "") if peer else "")
        rows.append({
            "ip": ip,
            "name": comp_name,
            "username": user_name,
            "mac": mac,
            "app_host": ({"id": host["id"], "port": host["port"], "name": host["name"]} if host else None),
            "peer": ({"id": peer["id"], "kind": peer["kind"], "name": peer["name"],
                      "status": peer["status"], "direction": peer["direction"]} if peer else None),
        })

    # أضف أي حاسوب متصل بـ /p أو بالبرنامج ولم يظهر في ARP
    listed = {r["ip"] for r in rows}
    for p in peers:
        if p["ip"] not in listed and p.get("is_computer"):
            rows.append({
                "ip": p["ip"],
                "name": p["name"],
                "username": p.get("username", ""),
                "mac": "",
                "app_host": None,
                "peer": {"id": p["id"], "kind": p["kind"], "name": p["name"],
                         "status": p["status"], "direction": p["direction"]},
            })
            listed.add(p["ip"])

    for h in hosts:
        if h["ip"] not in listed:
            rows.append({
                "ip": h["ip"],
                "name": h["name"],
                "username": h.get("username", ""),
                "mac": "",
                "app_host": {"id": h["id"], "port": h["port"], "name": h["name"]},
                "peer": None,
            })

    rows.sort(key=lambda r: (not r["peer"], not r["app_host"], r["name"].lower()))
    return rows


# ==============================================================================
# واجهة لوحة التحكم (منظمة وبسيطة)
# ==============================================================================
PC_DASHBOARD_HTML = r"""<!DOCTYPE html>
<html lang="ar" dir="rtl">
<head>
<meta charset="UTF-8" />
<meta name="viewport" content="width=device-width, initial-scale=1.0" />
<title>ناقل الملفات المحلي</title>
<style>
  * { box-sizing: border-box; font-family: system-ui, -apple-system, BlinkMacSystemFont, 'Segoe UI', 'Noto Sans Arabic', 'DejaVu Sans', Tahoma, Arial, sans-serif; }
  body { margin: 0; background: #f1f5f9; color: #0f172a; min-height: 100vh; }
  .header { background: #0f172a; color: #fff; position: sticky; top: 0; z-index: 40; box-shadow: 0 2px 12px rgba(0,0,0,.18); }
  .header-in { max-width: 1280px; margin: 0 auto; padding: 12px 18px; display: flex; flex-wrap: wrap; align-items: center; justify-content: space-between; gap: 10px; }
  .brand { display: flex; align-items: center; gap: 10px; }
  .brand-icon { width: 38px; height: 38px; border-radius: 10px; background: linear-gradient(135deg,#2563eb,#6366f1); display: flex; align-items: center; justify-content: center; font-size: 19px; }
  .brand h1 { margin: 0; font-size: 17px; font-weight: 800; }
  .pill { padding: 3px 10px; border-radius: 999px; font-size: 11px; font-weight: 800; }
  .pill-ok { background: #064e3b; color: #6ee7b7; border: 1px solid #059669; }
  .pill-off { background: #4c0519; color: #fda4af; border: 1px solid #e11d48; }
  .btn { border: 0; border-radius: 10px; padding: 8px 14px; font-size: 13px; font-weight: 800; cursor: pointer; display: inline-flex; align-items: center; justify-content: center; gap: 6px; transition: .15s; text-decoration: none; white-space: nowrap; }
  .btn:hover { filter: brightness(1.06); }
  .btn:disabled { opacity: .55; cursor: not-allowed; }
  .btn-green { background: #059669; color: #fff; }
  .btn-red { background: #dc2626; color: #fff; }
  .btn-blue { background: #2563eb; color: #fff; }
  .btn-dark { background: #1e293b; color: #f8fafc; border: 1px solid #334155; }
  .btn-soft { background: #e2e8f0; color: #0f172a; }
  .main { max-width: 1280px; margin: 0 auto; padding: 16px 18px 28px; display: flex; flex-direction: column; gap: 14px; }
  .alert-bar { display: none; background: #fffbeb; border: 2px solid #f59e0b; border-radius: 14px; padding: 12px 16px; align-items: center; justify-content: space-between; flex-wrap: wrap; gap: 10px; }
  .alert-bar.show { display: flex; }
  .tabs { display: grid; grid-template-columns: repeat(4, minmax(0, 1fr)); gap: 10px; }
  @media (max-width: 820px) { .tabs { grid-template-columns: 1fr 1fr; } }
  .tab-btn { border: 1.5px solid #cbd5e1; background: #fff; color: #0f172a; border-radius: 14px; padding: 12px 14px; cursor: pointer; display: flex; align-items: center; justify-content: space-between; gap: 8px; text-align: right; font-weight: 800; font-size: 14px; transition: .15s; }
  .tab-btn.active { background: #2563eb; color: #fff; border-color: #1d4ed8; box-shadow: 0 6px 16px rgba(37,99,235,.22); }
  .tab-count { background: #dbeafe; color: #1d4ed8; padding: 2px 8px; border-radius: 999px; font-size: 11px; font-weight: 900; }
  .tab-btn.active .tab-count { background: rgba(255,255,255,.22); color: #fff; }
  .card { background: #fff; border: 1px solid #dbe3ef; border-radius: 16px; padding: 16px; box-shadow: 0 2px 10px rgba(15,23,42,.04); min-width: 0; }
  .card-hdr { display: flex; align-items: center; justify-content: space-between; gap: 10px; padding-bottom: 10px; margin-bottom: 12px; border-bottom: 1px solid #eef2f7; flex-wrap: wrap; }
  .two-col { display: grid; grid-template-columns: minmax(0, 5fr) minmax(0, 7fr); gap: 14px; align-items: start; }
  @media (max-width: 920px) { .two-col { grid-template-columns: minmax(0, 1fr); } }
  /* إصلاح جذري لمشكلة تجاوز بطاقة QR */
  .stage { background: linear-gradient(180deg,#0f172a,#1e293b); border-radius: 16px; padding: 18px; color: #fff; position: relative; overflow: hidden; }
  .stage-grid { display: grid; grid-template-columns: 230px minmax(0, 1fr); gap: 16px; align-items: center; }
  @media (max-width: 700px) { .stage-grid { grid-template-columns: minmax(0, 1fr); justify-items: center; } }
  .stage-grid > * { min-width: 0; max-width: 100%; }
  .qr-box { background: #fff; padding: 12px; border-radius: 16px; border: 3px solid #38bdf8; text-align: center; width: 224px; max-width: 100%; }
  .qr-box canvas { display: block; margin: 0 auto; image-rendering: pixelated; max-width: 100%; height: auto; }
  .qr-code-txt { color: #0f172a; font-family: monospace; font-size: 15px; font-weight: 900; letter-spacing: 2px; margin-top: 6px; }
  .info-panel { background: rgba(15,23,42,.72); border: 1px solid #334155; border-radius: 12px; padding: 12px; margin-bottom: 10px; min-width: 0; overflow: hidden; }
  .url-row { display: flex; align-items: center; gap: 8px; background: #020617; border: 1px solid #334155; border-radius: 9px; padding: 7px 9px; margin-top: 8px; min-width: 0; }
  .url-txt { font-family: monospace; font-size: 12px; color: #38bdf8; overflow: hidden; text-overflow: ellipsis; white-space: nowrap; direction: ltr; flex: 1; min-width: 0; }
  .stats { display: grid; grid-template-columns: repeat(3, minmax(0, 1fr)); gap: 8px; text-align: center; margin-top: 10px; }
  .stat { background: #020617; border: 1px solid #334155; border-radius: 9px; padding: 7px; min-width: 0; }
  .stat small { display: block; font-size: 10px; color: #94a3b8; }
  .stat b { font-size: 13px; font-family: monospace; color: #34d399; }
  .pbar-wrap { width: 100%; height: 9px; background: #020617; border-radius: 99px; overflow: hidden; margin-top: 8px; }
  .pbar { height: 100%; width: 0%; background: linear-gradient(90deg,#0ea5e9,#10b981); transition: width .15s; }
  .off-overlay { display: none; position: absolute; inset: 0; background: rgba(2,6,23,.93); border-radius: 16px; z-index: 10; flex-direction: column; align-items: center; justify-content: center; gap: 12px; text-align: center; padding: 16px; }
  .off-overlay.show { display: flex; }
  .strip-row { display: flex; flex-wrap: wrap; align-items: center; justify-content: space-between; gap: 10px; background: #fff; border: 1px solid #dbe3ef; border-radius: 14px; padding: 10px 14px; }
  select, input[type=text] { border: 1.5px solid #cbd5e1; border-radius: 9px; padding: 6px 10px; font-size: 12px; font-weight: 700; outline: none; }
  .dropzone { border: 2px dashed #60a5fa; background: #f8fafc; border-radius: 12px; padding: 22px 14px; text-align: center; cursor: pointer; }
  .dropzone.drag { background: #dbeafe; border-color: #2563eb; }
  .list { display: flex; flex-direction: column; gap: 8px; }
  .row-item { background: #f8fafc; border: 1px solid #e2e8f0; border-radius: 12px; padding: 11px 13px; display: flex; align-items: center; justify-content: space-between; gap: 10px; flex-wrap: wrap; }
  .row-main { min-width: 0; flex: 1; }
  .row-title { font-size: 14px; font-weight: 800; color: #0f172a; word-break: break-word; }
  .row-meta { font-size: 12px; color: #64748b; margin-top: 2px; }
  .badge { font-size: 11px; font-weight: 800; padding: 2px 8px; border-radius: 999px; background: #eef2ff; color: #3730a3; display: inline-block; margin-right: 4px; }
  .badge.ok { background: #ecfdf5; color: #047857; }
  .badge.warn { background: #fffbeb; color: #92400e; }
  .link-box { display: flex; align-items: center; gap: 8px; background: #f0f7ff; border: 1px dashed #93c5fd; border-radius: 12px; padding: 10px 12px; margin-bottom: 12px; min-width: 0; }
  .link-box code { flex: 1; min-width: 0; direction: ltr; font-size: 13px; color: #1d4ed8; overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }
  .pbar-sm { height: 8px; background: #e2e8f0; border-radius: 99px; overflow: hidden; margin-top: 6px; width: 100%; }
  .pbar-sm > div { height: 100%; width: 0%; background: linear-gradient(90deg,#0ea5e9,#10b981); transition: width .2s; }
  .muted { color: #64748b; font-size: 12px; }
  .modal { display: none; position: fixed; inset: 0; background: rgba(2,6,23,.82); z-index: 80; align-items: center; justify-content: center; padding: 16px; }
  .modal.show { display: flex; }
  .modal-card { background: #fff; border-radius: 18px; padding: 20px; max-width: 390px; width: 100%; text-align: center; }
  #toast { position: fixed; bottom: 16px; left: 16px; z-index: 99; display: flex; flex-direction: column; gap: 8px; }
  .toast-item { background: #0f172a; color: #fff; padding: 10px 14px; border-radius: 10px; font-size: 12px; font-weight: 700; box-shadow: 0 6px 18px rgba(0,0,0,.22); }
  .toast-item.err { background: #991b1b; }
  .hidden { display: none !important; }
</style>
</head>
<body>
<header class="header">
  <div class="header-in">
    <div class="brand">
      <div class="brand-icon">⚡</div>
      <div>
        <div style="display:flex;align-items:center;gap:8px;flex-wrap:wrap;">
          <h1>ناقل الملفات المحلي</h1>
          <span id="hdr-pill" class="pill pill-ok">الخادم شغّال</span>
        </div>
        <div id="hdr-sub" style="font-size:11px;color:#94a3b8;">32 مساراً متوازياً • يعمل من C:\ فقط</div>
      </div>
    </div>
    <div style="display:flex;align-items:center;gap:8px;flex-wrap:wrap;">
      <button id="btn-toggle-server" class="btn btn-red" type="button">⏹️ إغلاق الخادم</button>
      <button id="btn-copy-dash" class="btn btn-dark" type="button" title="نسخ رابط لوحة التحكم لفتحه يدوياً في Chrome">🔗 نسخ رابط الصفحة</button>
      <button id="btn-open-dl" class="btn btn-dark" type="button">📂 التنزيلات</button>
      <button id="btn-new-qr" class="btn btn-dark" type="button">🔄 تحديث QR</button>
    </div>
  </div>
</header>

<main class="main">
  <!-- تنبيه خطأ الشبكة / الخادم -->
  <div id="net-err-bar" class="alert-bar" style="background:#fef2f2;border-color:#dc2626;color:#991b1b;">
    <div>
      <strong style="font-size:14px;">⚠️ مشكلة في الشبكة أو الوصول للخادم</strong>
      <div id="net-err-desc" class="muted" style="color:#991b1b;"></div>
    </div>
  </div>

  <!-- طلب اتصال موبايل -->
  <div id="approval-bar" class="alert-bar">
    <div>
      <strong style="font-size:14px;">📱 طلب اتصال من موبايل</strong>
      <div id="approval-desc" class="muted"></div>
    </div>
    <div style="display:flex;gap:8px;">
      <button id="btn-approve" class="btn btn-green" type="button">✓ موافقة</button>
      <button id="btn-deny" class="btn btn-red" type="button">✕ رفض</button>
    </div>
  </div>

  <!-- دعوة واردة من حاسوب آخر (عندما يكون هذا الحاسوب مستقبِلاً لدعوة برنامج-لبرنامج) -->
  <div id="invite-bar" class="alert-bar">
    <div>
      <strong style="font-size:14px;">💻 دعوة مشاركة من حاسوب آخر</strong>
      <div id="invite-desc" class="muted"></div>
    </div>
    <div style="display:flex;gap:8px;">
      <button id="btn-inv-ok" class="btn btn-green" type="button">✓ قبول المشاركة</button>
      <button id="btn-inv-no" class="btn btn-red" type="button">✕ رفض المشاركة</button>
    </div>
  </div>

  <section class="tabs">
    <button id="tab-m1" class="tab-btn active" type="button"><span>📱 ⟶ 💻 استلام من الموبايل</span><span class="tab-count" id="cnt-rec">0</span></button>
    <button id="tab-m2" class="tab-btn" type="button"><span>💻 ⟶ 📱 إرسال للموبايل</span><span class="tab-count" id="cnt-sh">0</span></button>
    <button id="tab-pc" class="tab-btn" type="button"><span>💻 ⇄ 💻 كمبيوتر مع كمبيوتر</span><span class="tab-count" id="cnt-pc">0</span></button>
    <button id="tab-hist" class="tab-btn" type="button"><span>📋 السجل</span><span class="tab-count" id="cnt-hist">0</span></button>
  </section>

  <!-- شريط الأمان (يظهر في وضعي الموبايل فقط) -->
  <div id="sec-strip" class="strip-row">
    <div style="display:flex;align-items:center;gap:8px;flex-wrap:wrap;">
      <strong style="font-size:13px;">🛡️ أمان رابط الموبايل:</strong>
      <select id="sel-security">
        <option value="approve">طلب موافقة الحاسوب</option>
        <option value="pin">رمز PIN (4 أرقام) + موافقة</option>
        <option value="auto">دخول مباشر</option>
      </select>
      <input id="inp-pin" type="text" maxlength="4" value="2026" class="hidden" style="width:74px;text-align:center;font-family:monospace;letter-spacing:2px;" />
      <label style="display:inline-flex;align-items:center;gap:6px;font-size:12px;color:#334155;cursor:pointer;" title="معطّل افتراضياً للحفاظ على الاسم والصيغة والسرعة">
        <input id="chk-auto-zip" type="checkbox" /> ضغط ZIP اختياري
      </label>
    </div>
    <div id="ports-info" class="muted"></div>
  </div>

  <!-- عرض الموبايل (الوضع الأول + الوضع الثاني) -->
  <section id="pane-mobile" class="two-col">
    <div class="card">
      <div id="view-m1">
        <div class="card-hdr">
          <strong>📥 الملفات المستلمة</strong>
          <button id="btn-save-all" class="btn btn-green hidden" type="button" style="padding:6px 10px;font-size:12px;">حفظ الكل</button>
        </div>
        <div id="dl-path" class="muted" style="margin-bottom:8px;word-break:break-all;"></div>
        <div id="rec-empty" style="text-align:center;padding:28px;color:#64748b;border:2px dashed #cbd5e1;border-radius:12px;">بانتظار وصول الملفات</div>
        <div id="rec-list" class="list"></div>
      </div>

      <div id="view-m2" class="hidden">
        <div class="card-hdr">
          <strong>📤 ملفات للإرسال إلى الموبايل</strong>
          <button id="btn-clear-shared" class="btn btn-soft hidden" type="button" style="padding:5px 10px;font-size:12px;">مسح الكل</button>
        </div>
        <div id="pc-dropzone" class="dropzone">
          <input id="pc-file-input" type="file" multiple class="hidden" />
          <div style="font-size:28px;">📁</div>
          <div style="font-size:14px;font-weight:800;margin:6px 0;">اسحب الملفات هنا أو اضغط للاختيار</div>
          <button id="btn-pick-pc" class="btn btn-blue" type="button">+ اختيار ملفات</button>
        </div>
        <div id="shared-list" class="list" style="margin-top:10px;"></div>
      </div>
    </div>

    <div class="card">
      <div class="card-hdr">
        <strong id="stage-title">الوضع الأول: من الموبايل إلى الحاسبة</strong>
        <button id="btn-zoom-qr" class="btn btn-blue" type="button" style="padding:6px 12px;font-size:12px;">🔍 تكبير QR</button>
      </div>
      <div class="stage">
        <div id="off-overlay" class="off-overlay">
          <div style="font-size:38px;">⏹️</div>
          <div style="font-size:17px;font-weight:900;">الخادم مغلق فعلياً</div>
          <div style="font-size:12px;color:#94a3b8;">تم إغلاق جميع المنافذ والاتصالات الشبكية.</div>
          <button id="btn-restart" class="btn btn-green" type="button">▶️ تشغيل الخادم</button>
        </div>
        <div class="stage-grid">
          <div style="display:flex;flex-direction:column;align-items:center;">
            <div class="qr-box">
              <div id="qr-wrap"></div>
              <div id="qr-room-txt" class="qr-code-txt">QR-000000</div>
            </div>
            <span id="qr-dir-pill" style="margin-top:8px;background:rgba(16,185,129,.2);color:#6ee7b7;padding:4px 12px;border-radius:999px;font-size:12px;font-weight:800;">📱 ⟶ 💻 استلام</span>
          </div>
          <div>
            <div class="info-panel">
              <div style="display:flex;justify-content:space-between;align-items:center;gap:6px;flex-wrap:wrap;">
                <span style="font-size:12px;color:#94a3b8;font-weight:700;">الرابط المحلي (Wi-Fi)</span>
                <select id="sel-lan-ip" class="hidden" title="اختر عنوان الشبكة الصحيح إذا كان لديك أكثر من بطاقة شبكة" style="background:#020617;color:#38bdf8;border:1px solid #334155;font-family:monospace;font-size:11px;padding:3px 6px;"></select>
                <span style="background:rgba(16,185,129,.2);color:#6ee7b7;padding:2px 8px;border-radius:999px;font-size:11px;font-weight:800;">32 مسار ✓</span>
              </div>
              <div class="url-row">
                <span id="url-preview" class="url-txt">...</span>
                <button id="btn-copy-url" class="btn btn-blue" type="button" style="padding:5px 10px;font-size:12px;">نسخ</button>
              </div>
            </div>
            <div class="info-panel" style="margin-bottom:0;">
              <div style="display:flex;justify-content:space-between;font-size:12px;font-weight:800;gap:6px;">
                <span id="prog-lbl" style="overflow:hidden;text-overflow:ellipsis;white-space:nowrap;">جاهز للنقل</span>
                <span id="prog-pct" style="color:#38bdf8;font-family:monospace;">0%</span>
              </div>
              <div class="pbar-wrap"><div id="prog-bar" class="pbar"></div></div>
              <div class="stats">
                <div class="stat"><small>الشبكة</small><b>محلي Wi-Fi</b></div>
                <div class="stat"><small>الملفات</small><b id="stat-cnt" style="color:#38bdf8;">0</b></div>
                <div class="stat"><small>الحجم</small><b id="stat-sz" style="color:#fbbf24;">0 B</b></div>
              </div>
            </div>
          </div>
        </div>
      </div>
    </div>
  </section>

  <!-- عرض مبسط ومنظم: مشاركة كمبيوتر مع كمبيوتر -->
  <section id="pane-pc" class="hidden" style="display:flex;flex-direction:column;gap:14px;">
    <div class="card">
      <div class="card-hdr">
        <div>
          <strong style="font-size:15px;">💻 الحواسيب المتصلة بنفس الراوتر فقط</strong>
          <div class="muted" id="devices-status">اضغط «بحث» لعرض الحواسيب</div>
        </div>
        <div style="display:flex;gap:8px;flex-wrap:wrap;">
          <button id="btn-scan" class="btn btn-blue" type="button">🔍 بحث عن الحواسيب</button>
        </div>
      </div>

      <div class="link-box">
        <span style="font-size:12px;font-weight:800;color:#1e3a8a;white-space:nowrap;">رابط الحاسوب بدون تطبيق:</span>
        <code id="peer-link">...</code>
        <button id="btn-copy-peer" class="btn btn-blue" type="button" style="padding:5px 10px;font-size:12px;">نسخ الرابط</button><button id="btn-copy-inv-msg" class="btn btn-green" type="button" style="padding:5px 10px;font-size:12px;">📨 نسخ رسالة الدعوة</button>
      </div>

      <div id="computers-list" class="list"></div>
      <input id="pc-send-input" type="file" multiple class="hidden" />
      <input id="client-file-input" type="file" multiple class="hidden" />
    </div>

    <div class="card">
      <div class="card-hdr">
        <strong>📦 النقل الجاري والمكتمل</strong>
        <span class="muted">32 مساراً متوازياً</span>
      </div>
      <div id="transfers-list" class="list"></div>
    </div>
  </section>

  <!-- السجل -->
  <section id="pane-hist" class="card hidden">
    <div class="card-hdr">
      <strong>📋 سجل النقل</strong>
      <button id="btn-clear-hist" class="btn btn-soft" type="button" style="padding:5px 10px;font-size:12px;">مسح السجل</button>
    </div>
    <div id="hist-list" class="list"></div>
  </section>
</main>
<footer style="text-align:center;color:#64748b;font-size:11px;line-height:1.7;padding:12px 10px 18px;margin-top:6px;">جميع الحقوق محفوظة ice.share<br />تم التطوير بواسطة أنس فراس حازم</footer>

<div id="zoom-modal" class="modal">
  <div class="modal-card">
    <div style="display:flex;justify-content:space-between;align-items:center;margin-bottom:12px;">
      <strong id="zoom-lbl" style="color:#1d4ed8;">QR</strong>
      <button id="btn-close-zoom" class="btn btn-soft" type="button" style="padding:5px 10px;">✕</button>
    </div>
    <div id="zoom-qr-wrap" style="display:flex;justify-content:center;"></div>
    <div id="zoom-room" style="font-family:monospace;font-size:20px;font-weight:900;margin-top:10px;letter-spacing:2px;"></div>
  </div>
</div>

<div id="toast"></div>

<script>
const MiniQR = (() => {
  const EXP = new Uint8Array(512), LOG = new Uint8Array(256);
  let x = 1;
  for (let i = 0; i < 255; i++) { EXP[i] = x; LOG[x] = i; x <<= 1; if (x & 0x100) x ^= 0x11d; }
  for (let i = 255; i < 512; i++) EXP[i] = EXP[i - 255];
  const gfMul = (a, b) => (a === 0 || b === 0 ? 0 : EXP[LOG[a] + LOG[b]]);
  function rsGenPoly(ecLen) {
    let poly = [1];
    for (let i = 0; i < ecLen; i++) {
      const next = new Array(poly.length + 1).fill(0);
      for (let j = 0; j < poly.length; j++) { next[j] ^= poly[j]; next[j + 1] ^= gfMul(poly[j], EXP[i]); }
      poly = next;
    }
    return poly;
  }
  function rsEncode(data, ecLen) {
    const gen = rsGenPoly(ecLen), res = new Uint8Array(ecLen);
    for (let i = 0; i < data.length; i++) {
      const f = data[i] ^ res[0];
      for (let j = 0; j < ecLen - 1; j++) res[j] = res[j + 1];
      res[ecLen - 1] = 0;
      if (f !== 0) for (let j = 0; j < ecLen; j++) res[j] ^= gfMul(gen[j + 1], f);
    }
    return res;
  }
  const SPECS = {
    1:[26,10,1,16,0,0,[]], 2:[44,16,1,28,0,0,[6,18]], 3:[70,26,1,44,0,0,[6,22]],
    4:[100,18,2,32,0,0,[6,26]], 5:[134,24,2,43,0,0,[6,30]], 6:[172,16,4,27,0,0,[6,34]],
    7:[196,18,4,31,0,0,[6,22,38]], 8:[242,22,2,38,2,39,[6,24,42]],
    9:[292,22,3,36,2,37,[6,26,46]], 10:[346,26,4,43,1,44,[6,28,50]]
  };
  const FORMAT_M0 = 0x5412;
  const VER_BITS = {7:0x07c94, 8:0x085bc, 9:0x09a99, 10:0x0a4d3};
  function generateMatrix(text) {
    const bytes = Array.from(new TextEncoder().encode(text));
    let v = 1;
    for (let k = 1; k <= 10; k++) {
      const sp = SPECS[k], cap = sp[2]*sp[3] + sp[4]*sp[5];
      if (Math.ceil((4 + (k <= 9 ? 8 : 16) + bytes.length * 8) / 8) <= cap) { v = k; break; }
      if (k === 10) v = 10;
    }
    const sp = SPECS[v], ecLen = sp[1], b1 = sp[2], d1 = sp[3], b2 = sp[4], d2 = sp[5];
    const totalData = b1*d1 + b2*d2, clipped = bytes.slice(0, Math.max(1, totalData - (v <= 9 ? 2 : 3)));
    const bits = [], push = (val, len) => { for (let i = len - 1; i >= 0; i--) bits.push((val >> i) & 1); };
    push(0b0100, 4); push(clipped.length, v <= 9 ? 8 : 16);
    for (const b of clipped) push(b, 8);
    for (let i = 0; i < 4 && bits.length < totalData * 8; i++) bits.push(0);
    while (bits.length % 8 !== 0) bits.push(0);
    const dataCW = [];
    for (let i = 0; i < bits.length; i += 8) { let by = 0; for (let j = 0; j < 8; j++) by = (by << 1) | bits[i + j]; dataCW.push(by); }
    const pad = [0xec, 0x11];
    for (let p = 0; dataCW.length < totalData; p++) dataCW.push(pad[p % 2]);
    const dBlks = [], eBlks = [];
    let off = 0;
    for (let i = 0; i < b1; i++) { const blk = dataCW.slice(off, off + d1); off += d1; dBlks.push(blk); eBlks.push(rsEncode(blk, ecLen)); }
    for (let i = 0; i < b2; i++) { const blk = dataCW.slice(off, off + d2); off += d2; dBlks.push(blk); eBlks.push(rsEncode(blk, ecLen)); }
    const finalCW = [], maxD = Math.max(d1, d2);
    for (let i = 0; i < maxD; i++) for (const blk of dBlks) if (i < blk.length) finalCW.push(blk[i]);
    for (let i = 0; i < ecLen; i++) for (const ec of eBlks) finalCW.push(ec[i]);
    const size = v * 4 + 17;
    const grid = Array.from({length: size}, () => new Int8Array(size).fill(-1));
    const isFunc = Array.from({length: size}, () => new Uint8Array(size));
    const setF = (r, c, val) => { if (r >= 0 && r < size && c >= 0 && c < size) { grid[r][c] = val ? 1 : 0; isFunc[r][c] = 1; } };
    const finder = (tr, tc) => {
      for (let r = -1; r <= 7; r++) for (let c = -1; c <= 7; c++) {
        const rr = tr + r, cc = tc + c;
        if (rr < 0 || rr >= size || cc < 0 || cc >= size) continue;
        const inO = r >= 0 && r <= 6 && c >= 0 && c <= 6;
        setF(rr, cc, inO && (r === 0 || r === 6 || c === 0 || c === 6 || (r >= 2 && r <= 4 && c >= 2 && c <= 4)));
      }
    };
    finder(0, 0); finder(0, size - 7); finder(size - 7, 0);
    for (let i = 8; i < size - 8; i++) { setF(6, i, i % 2 === 0); setF(i, 6, i % 2 === 0); }
    for (const r of sp[6]) for (const c of sp[6]) {
      if (isFunc[r][c]) continue;
      for (let dr = -2; dr <= 2; dr++) for (let dc = -2; dc <= 2; dc++) setF(r + dr, c + dc, Math.max(Math.abs(dr), Math.abs(dc)) !== 1);
    }
    for (let i = 0; i < 9; i++) { if (!isFunc[8][i]) isFunc[8][i] = 1; if (!isFunc[i][8]) isFunc[i][8] = 1; }
    for (let i = 0; i < 8; i++) { isFunc[8][size - 1 - i] = 1; isFunc[size - 1 - i][8] = 1; }
    setF(size - 8, 8, 1);
    if (v >= 7 && VER_BITS[v]) {
      const vb = VER_BITS[v];
      for (let i = 0; i < 18; i++) { const b = (vb >> i) & 1, r = Math.floor(i / 3), c = size - 11 + (i % 3); setF(r, c, b); setF(c, r, b); }
    }
    const allB = [];
    for (const cw of finalCW) for (let b = 7; b >= 0; b--) allB.push((cw >> b) & 1);
    let idx = 0, up = true;
    for (let col = size - 1; col >= 1; col -= 2) {
      if (col === 6) col--;
      for (let i = 0; i < size; i++) {
        const row = up ? size - 1 - i : i;
        for (let dx = 0; dx < 2; dx++) { const c = col - dx; if (!isFunc[row][c]) grid[row][c] = idx < allB.length ? allB[idx++] : 0; }
      }
      up = !up;
    }
    for (let r = 0; r < size; r++) for (let c = 0; c < size; c++) if (!isFunc[r][c] && (r + c) % 2 === 0) grid[r][c] ^= 1;
    const fmtBit = (i) => (FORMAT_M0 >> (14 - i)) & 1;
    const c1 = [[8,0],[8,1],[8,2],[8,3],[8,4],[8,5],[8,7],[8,8],[7,8],[5,8],[4,8],[3,8],[2,8],[1,8],[0,8]];
    const c2 = [[size-1,8],[size-2,8],[size-3,8],[size-4,8],[size-5,8],[size-6,8],[size-7,8],[8,size-8],[8,size-7],[8,size-6],[8,size-5],[8,size-4],[8,size-3],[8,size-2],[8,size-1]];
    for (let i = 0; i < 15; i++) { const b = fmtBit(i); grid[c1[i][0]][c1[i][1]] = b; grid[c2[i][0]][c2[i][1]] = b; }
    return grid;
  }
  function render(text, px = 196) {
    const m = generateMatrix(text), n = m.length, q = 4, tot = n + q * 2;
    const sc = Math.max(4, Math.floor(px / tot)), dim = tot * sc;
    const cv = document.createElement('canvas');
    cv.width = dim; cv.height = dim; cv.style.width = px + 'px'; cv.style.height = px + 'px';
    const ctx = cv.getContext('2d');
    ctx.fillStyle = '#ffffff'; ctx.fillRect(0, 0, dim, dim);
    ctx.fillStyle = '#000000';
    for (let r = 0; r < n; r++) for (let c = 0; c < n; c++) if (m[r][c] === 1) ctx.fillRect((c + q) * sc, (r + q) * sc, sc, sc);
    return cv;
  }
  return { render };
})();

let currentState = null;
let activePanel = 'mobile_to_pc';
let pendingDeviceId = null;
let scanRows = [];
let scanLoaded = false;
let scanBusy = false;
let pendingSendPeer = null;
const seenInvites = new Set();

function fmtBytes(b) {
  if (!b || b <= 0) return '0 B';
  const u = ['B', 'KB', 'MB', 'GB', 'TB'];
  const i = Math.min(u.length - 1, Math.floor(Math.log(b) / Math.log(1024)));
  return (i === 0 ? b : (b / Math.pow(1024, i)).toFixed(1)) + ' ' + u[i];
}
function fmtEta(s) {
  if (s === null || s === undefined || !isFinite(s)) return '—';
  s = Math.round(s);
  if (s < 60) return s + ' ث';
  if (s < 3600) return Math.floor(s / 60) + ' د ' + (s % 60) + ' ث';
  return Math.floor(s / 3600) + ' س ' + Math.floor((s % 3600) / 60) + ' د';
}
function esc(s) { return String(s).replace(/[&<>"']/g, m => ({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[m])); }
function toast(msg, isErr = false, ms = 2800) {
  const el = document.createElement('div');
  el.className = isErr ? 'toast-item err' : 'toast-item';
  el.textContent = msg;
  document.getElementById('toast').appendChild(el);
  setTimeout(() => el.remove(), ms);
}
async function api(path, body) {
  const res = await fetch(path, {
    method: body ? 'POST' : 'GET',
    headers: body ? {'Content-Type': 'application/json'} : {},
    body: body ? JSON.stringify(body) : undefined
  });
  return res.json();
}
function uploadRaw(path, file, onProgress) {
  return new Promise((resolve) => {
    const xhr = new XMLHttpRequest();
    xhr.open('POST', path, true);
    xhr.setRequestHeader('X-File-Name', encodeURIComponent(file.name));
    xhr.upload.onprogress = (e) => { if (e.lengthComputable && onProgress) onProgress(e.loaded, e.total); };
    xhr.onload = () => { let d = {}; try { d = JSON.parse(xhr.responseText); } catch (e) {} resolve({status: xhr.status, data: d}); };
    xhr.onerror = () => resolve({status: 0, data: {error: 'network'}});
    xhr.send(file);
  });
}

function getMobileUrl() {
  if (!currentState) return '';
  const m = currentState.mode === 'mobile_to_pc' ? 'upload' : 'download';
  return `${currentState.origin}/m?room=${encodeURIComponent(currentState.room)}&mode=${m}`;
}
function drawQR() {
  const url = getMobileUrl();
  if (!url) return;
  const w = document.getElementById('qr-wrap');
  w.innerHTML = ''; w.appendChild(MiniQR.render(url, 196));
  document.getElementById('qr-room-txt').textContent = currentState.room;
  document.getElementById('url-preview').textContent = url;
  if (document.getElementById('zoom-modal').classList.contains('show')) {
    const zw = document.getElementById('zoom-qr-wrap');
    zw.innerHTML = ''; zw.appendChild(MiniQR.render(url, 280));
    document.getElementById('zoom-room').textContent = currentState.room;
  }
}

function showPanel(p) {
  activePanel = p;
  document.getElementById('tab-m1').classList.toggle('active', p === 'mobile_to_pc');
  document.getElementById('tab-m2').classList.toggle('active', p === 'pc_to_mobile');
  document.getElementById('tab-pc').classList.toggle('active', p === 'pc');
  document.getElementById('tab-hist').classList.toggle('active', p === 'history');
  const isMob = p === 'mobile_to_pc' || p === 'pc_to_mobile';
  document.getElementById('pane-mobile').classList.toggle('hidden', !isMob);
  document.getElementById('sec-strip').classList.toggle('hidden', !isMob);
  document.getElementById('view-m1').classList.toggle('hidden', p !== 'mobile_to_pc');
  document.getElementById('view-m2').classList.toggle('hidden', p !== 'pc_to_mobile');
  document.getElementById('pane-pc').classList.toggle('hidden', p !== 'pc');
  document.getElementById('pane-hist').classList.toggle('hidden', p !== 'history');
  if (p === 'pc' && !scanLoaded) scanComputers();
}

async function poll() {
  try {
    const st = await api('/api/state');
    renderAll(st);
    const eb = document.getElementById('net-err-bar');
    const ed = document.getElementById('net-err-desc');
    if (eb && ed) {
      if (st.net_error) {
        ed.textContent = st.net_error;
        eb.classList.add('show');
      } else {
        eb.classList.remove('show');
      }
    }
    const selIp = document.getElementById('sel-lan-ip');
    if (selIp && Array.isArray(st.lan_candidates)) {
      if (st.lan_candidates.length > 1) {
        const sig = st.lan_candidates.join('|');
        if (selIp.dataset.sig !== sig) {
          selIp.innerHTML = st.lan_candidates.map(ip => `<option value="${esc(ip)}">${esc(ip)}</option>`).join('');
          selIp.dataset.sig = sig;
        }
        if (document.activeElement !== selIp && st.active_ip) selIp.value = st.active_ip;
        selIp.classList.remove('hidden');
      } else {
        selIp.classList.add('hidden');
      }
    }
  } catch (e) {
    const eb = document.getElementById('net-err-bar');
    const ed = document.getElementById('net-err-desc');
    if (eb && ed) {
      ed.textContent = 'تعذّر الاتصال بخادم لوحة التحكم المحلي. تأكد أن البرنامج ما زال يعمل ثم حدّث الصفحة.';
      eb.classList.add('show');
    }
  }
}

function renderAll(st) {
  const qrChanged = !currentState || currentState.room !== st.room || currentState.mode !== st.mode || currentState.origin !== st.origin;
  currentState = st;

  const on = st.server_enabled;
  const btn = document.getElementById('btn-toggle-server');
  btn.className = 'btn ' + (on ? 'btn-red' : 'btn-green');
  btn.textContent = on ? '⏹️ إغلاق الخادم' : '▶️ تشغيل الخادم';
  const hp = document.getElementById('hdr-pill');
  hp.className = 'pill ' + (on ? 'pill-ok' : 'pill-off');
  hp.textContent = on ? 'الخادم شغّال' : 'الخادم مغلق';
  document.getElementById('ports-info').textContent = on ? `المنافذ النشطة: ${st.active_ports_count} (${st.active_ports_count * 6} مساراً كحد أقصى)` : 'لا توجد منافذ مفتوحة حالياً';
  document.getElementById('off-overlay').classList.toggle('show', !on);

  document.getElementById('sel-security').value = st.security;
  document.getElementById('inp-pin').classList.toggle('hidden', st.security !== 'pin');
  if (document.activeElement !== document.getElementById('inp-pin')) document.getElementById('inp-pin').value = st.pin;

  const pending = st.pending_devices || [];
  const bar = document.getElementById('approval-bar');
  if (pending.length > 0 && on) {
    pendingDeviceId = pending[0].id;
    document.getElementById('approval-desc').textContent = `الجهاز (${pending[0].label}) يطلب الموافقة`;
    bar.classList.add('show');
  } else {
    pendingDeviceId = null;
    bar.classList.remove('show');
  }

  const cl = st.client;
  const invBar = document.getElementById('invite-bar');
  if (cl && cl.invite && cl.active) {
    document.getElementById('invite-desc').textContent = `${cl.host_name} يرسل لك دعوة مشاركة`;
    invBar.classList.add('show');
    if (!seenInvites.has(cl.invite.id)) {
      seenInvites.add(cl.invite.id);
      toast('📨 دعوة مشاركة من ' + cl.host_name, false, 5000);
    }
  } else {
    invBar.classList.remove('show');
  }

  const isM1 = st.mode === 'mobile_to_pc';
  document.getElementById('stage-title').textContent = isM1 ? 'الوضع الأول: من الموبايل إلى الحاسبة' : 'الوضع الثاني: من الحاسبة إلى الموبايل';
  document.getElementById('qr-dir-pill').textContent = isM1 ? '📱 ⟶ 💻 استلام من الموبايل' : '💻 ⟶ 📱 إرسال للموبايل';
  document.getElementById('zoom-lbl').textContent = isM1 ? 'من الموبايل إلى الحاسبة' : 'من الحاسبة إلى الموبايل';

  document.getElementById('cnt-rec').textContent = String(st.received.length);
  document.getElementById('cnt-sh').textContent = String(st.shared.length);
  document.getElementById('cnt-hist').textContent = String(st.history.length);
  document.getElementById('cnt-pc').textContent = String(new Set(st.peers.filter(p => p.status !== 'closed').map(p => p.ip)).size);

  document.getElementById('rec-empty').classList.toggle('hidden', st.received.length > 0);
  document.getElementById('btn-save-all').classList.toggle('hidden', st.received.length === 0);
  document.getElementById('dl-path').textContent = st.downloads ? 'الحفظ في: ' + st.downloads : '';
  document.getElementById('rec-list').innerHTML = st.received.map(f => `
    <div class="row-item">
      <div class="row-main">
        <div class="row-title">📄 ${esc(f.name)}</div>
        <div class="row-meta">${fmtBytes(f.size)} • ${f.time}${f.from ? ' • من: ' + esc(f.from) : ''}</div>
      </div>
      <button class="btn btn-green" data-save-rec="${esc(f.id)}" type="button" style="padding:6px 12px;font-size:12px;">حفظ</button>
    </div>`).join('');

  document.getElementById('btn-clear-shared').classList.toggle('hidden', st.shared.length === 0);
  document.getElementById('shared-list').innerHTML = st.shared.map(f => `
    <div class="row-item">
      <div class="row-main">
        <div class="row-title">📁 ${esc(f.name)}</div>
        <div class="row-meta">${fmtBytes(f.size)}</div>
      </div>
      <button class="btn btn-soft" data-del-shared="${esc(f.id)}" type="button" style="padding:5px 10px;font-size:12px;color:#b91c1c;">حذف</button>
    </div>`).join('');

  document.getElementById('hist-list').innerHTML = st.history.length === 0
    ? '<div class="muted" style="text-align:center;padding:20px;">السجل فارغ</div>'
    : st.history.map(h => {
        const icon = {mobile_to_pc:'📱', pc_to_mobile:'💻', pc_out:'⬆️', pc_in:'⬇️'}[h.direction] || '📄';
        return `<div class="row-item"><div class="row-main"><div class="row-title">${icon} ${esc(h.name)}</div><div class="row-meta">${fmtBytes(h.size)} • ${h.time}</div></div><span style="color:#059669;font-weight:900;">✓</span></div>`;
      }).join('');

  const activeFiles = isM1 ? st.received : st.shared;
  document.getElementById('stat-cnt').textContent = String(activeFiles.length);
  document.getElementById('stat-sz').textContent = fmtBytes(activeFiles.reduce((a, b) => a + b.size, 0));
  document.getElementById('peer-link').textContent = st.peer_link;

  renderComputers(st);
  renderTransfers(st);
  if (qrChanged) drawQR();
}

function renderComputers(st) {
  const list = document.getElementById('computers-list');
  const status = document.getElementById('devices-status');
  const live = (st.peers || []).filter(p => p.status !== 'closed');
  const stRank = { session: 4, accepted: 3, invited: 2, waiting: 1 };
  const peerScore = (p) => (stRank[p.status] || 0) * 10 + (p.kind === 'app' ? 5 : 0) + (String(p.name || '').includes('إضافة') ? 2 : 0);
  const peerByIp = {};
  live.forEach(p => {
    if (!peerByIp[p.ip] || peerScore(p) > peerScore(peerByIp[p.ip])) {
      peerByIp[p.ip] = p;
    }
  });

  const rows = [];
  const seenIps = new Set();
  scanRows.forEach(r => {
    if (seenIps.has(r.ip)) return;
    seenIps.add(r.ip);
    const p = peerByIp[r.ip] || null;
    if (p) {
      rows.push({ ip: r.ip, name: p.name || r.name, username: p.username || r.username || '', app_host: r.app_host, _peer: p });
    } else {
      rows.push({ ip: r.ip, name: r.name, username: r.username || '', app_host: r.app_host, _peer: null });
    }
  });
  Object.values(peerByIp).forEach(p => {
    if (!seenIps.has(p.ip)) {
      seenIps.add(p.ip);
      rows.push({ ip: p.ip, name: p.name, username: p.username || '', app_host: null, _peer: p });
    }
  });

  if (!st.server_enabled) {
    status.textContent = 'الخادم مغلق: شغّله لاستقبال اتصالات الحواسيب.';
  } else if (scanBusy && rows.length === 0) {
    status.textContent = 'جارٍ البحث عن الحواسيب المتصلة بالراوتر…';
  } else {
    status.textContent = rows.length ? `عُثر على ${rows.length} حاسوب متصل بنفس الراوتر` : 'لم يُعثر على حواسيب أخرى بعد. تأكد أن الحاسوب الآخر فتح الرابط أو شغّل البرنامج.';
  }

  if (rows.length === 0) {
    list.innerHTML = '';
    return;
  }

  const joinedAddr = st.client ? st.client.addr : '';
  list.innerHTML = rows.map(r => {
    const peer = r._peer !== undefined ? r._peer : (peerByIp[r.ip] || null);
    const title = r.username ? `${esc(r.name)} — ${esc(r.username)}` : esc(r.name);
    const badges = [];
    if (r.app_host) badges.push('<span class="badge ok">يشغّل البرنامج</span>');
    if (peer) badges.push(`<span class="badge ${peer.status === 'accepted' || peer.status === 'session' ? 'ok' : (peer.status === 'invited' ? 'warn' : '')}">${peer.kind === 'app' ? 'متصل عبر البرنامج' : 'متصل عبر المتصفح'}</span>`);

    let actions = '';
    if (peer) {
      if (peer.status === 'waiting') {
        actions = `<button class="btn btn-blue" data-invite-peer="${esc(peer.id)}" type="button">📨 إرسال دعوة مشاركة</button>`;
      } else if (peer.status === 'invited') {
        actions = `<span class="badge warn">بانتظار قبول الدعوة…</span> <button class="btn btn-soft" data-cancel-peer="${esc(peer.id)}" type="button" style="padding:5px 10px;font-size:12px;">إلغاء</button>`;
      } else if (peer.status === 'accepted') {
        // الحاسوب الثاني وافق! الآن يختار صاحب التطبيق: إرسال أم مشاركة/استقبال
        actions = `<button class="btn btn-blue" data-choose-mode="${esc(peer.id)}" data-dir="send" type="button">📤 إرسال ملفات</button>
                   <button class="btn btn-green" data-choose-mode="${esc(peer.id)}" data-dir="receive" type="button">📥 مشاركة / استقبال</button>
                   <button class="btn btn-soft" data-disc-peer="${esc(peer.id)}" type="button" style="padding:5px 10px;font-size:12px;">إنهاء</button>`;
      } else if (peer.status === 'session') {
        if (peer.direction === 'send') {
          actions = `<button class="btn btn-blue" data-send-peer="${esc(peer.id)}" type="button">📤 رفع ملفات للإرسال</button>
                     <button class="btn btn-soft" data-choose-mode="${esc(peer.id)}" data-dir="receive" type="button" style="padding:6px 10px;font-size:12px;">تبديل لاستقبال</button>
                     <button class="btn btn-soft" data-disc-peer="${esc(peer.id)}" type="button" style="padding:5px 10px;font-size:12px;">إنهاء</button>`;
        } else {
          actions = `<span class="badge ok">ينتظر إدراج الملف من الحاسوب الآخر</span>
                     <button class="btn btn-soft" data-choose-mode="${esc(peer.id)}" data-dir="send" type="button" style="padding:6px 10px;font-size:12px;">تبديل لإرسال</button>
                     <button class="btn btn-soft" data-disc-peer="${esc(peer.id)}" type="button" style="padding:5px 10px;font-size:12px;">إنهاء</button>`;
        }
      }
    } else if (r.app_host && joinedAddr !== `${r.ip}:${r.app_host.port}`) {
      actions = `<button class="btn btn-green" data-join="${esc(r.ip)}:${r.app_host.port}" type="button">🔗 انضمام ودعوة</button>`;
    } else {
      actions = `<span class="muted">افتح الرابط أعلاه في متصفحه</span>`;
    }

    // في حال هذا الحاسوب انضم لبرنامج آخر وأصبحت الجلسة في وضع استقبال (يرفع الملفات إليه)
    if (st.client && st.client.active && st.client.addr === `${r.ip}:${r.app_host ? r.app_host.port : ''}` && st.client.status === 'session' && st.client.direction === 'receive') {
      actions = `<button class="btn btn-blue" id="btn-client-pick" type="button">📤 اختر ملفات لإرسالها إليه</button>
                 <button class="btn btn-soft" id="btn-client-leave" type="button" style="padding:5px 10px;font-size:12px;">مغادرة</button>`;
    }

    return `<div class="row-item">
      <div class="row-main">
        <div class="row-title">🖥️ ${title} ${badges.join('')}</div>
        <div class="row-meta">IP: ${esc(r.ip)}</div>
      </div>
      <div style="display:flex;gap:6px;flex-wrap:wrap;align-items:center;">${actions}</div>
    </div>`;
  }).join('');
}

function renderTransfers(st) {
  const tl = document.getElementById('transfers-list');
  const rows = st.transfers || [];
  tl.innerHTML = rows.length === 0
    ? '<div class="muted" style="text-align:center;padding:14px;">لا يوجد نقل حالياً.</div>'
    : rows.map(t => {
        const label = t.dir === 'to_peer' ? '⬆️ إرسال إلى ' + esc(t.peer_name)
          : t.dir === 'from_peer' ? '⬇️ استلام من ' + esc(t.peer_name)
          : t.dir === 'down' ? '⬇️ تنزيل من ' + esc(t.peer_name)
          : '⬆️ رفع إلى ' + esc(t.peer_name);
        const pct = t.size ? Math.min(100, Math.round(t.bytes / t.size * 100)) : 0;
        const stTxt = {ready:'جاهز للتنزيل', receiving:'جارٍ الاستلام', running:'جارٍ النقل', done:'✓ مكتمل', error:'✕ فشل', cancelled:'أُلغي'}[t.state] || t.state;
        const extra = (t.state === 'running' || t.state === 'receiving')
          ? `${fmtBytes(t.speed)}/ث • متبقي: ${fmtEta(t.eta)}`
          : (t.state === 'error' ? esc(t.error) : '');
        const cancel = (t.state === 'running' || t.state === 'receiving' || t.state === 'ready')
          ? `<button class="btn btn-soft" data-cancel-tr="${esc(t.id)}" type="button" style="padding:4px 8px;font-size:11px;color:#b91c1c;">إلغاء</button>` : '';
        return `<div class="row-item" style="flex-direction:column;align-items:stretch;">
          <div style="display:flex;justify-content:space-between;align-items:center;gap:8px;">
            <div class="row-main">
              <div class="row-title">${label}: ${esc(t.name)}</div>
              <div class="row-meta">${fmtBytes(t.bytes)} من ${fmtBytes(t.size)} • ${stTxt}${extra ? ' • ' + extra : ''}</div>
            </div>${cancel}
          </div>
          <div class="pbar-sm"><div style="width:${pct}%"></div></div>
        </div>`;
      }).join('');
}

async function scanComputers() {
  if (scanBusy) return;
  scanBusy = true;
  if (currentState) renderComputers(currentState);
  try {
    const d = await api('/api/devices');
    scanRows = d.devices || [];
    scanLoaded = true;
  } catch (e) { toast('تعذّر البحث عن الحواسيب', true); }
  scanBusy = false;
  if (currentState) renderComputers(currentState);
}

async function uploadSharedFiles(files) {
  for (const f of Array.from(files || [])) {
    document.getElementById('prog-lbl').textContent = 'تجهيز: ' + f.name;
    const res = await uploadRaw('/api/share', f, (loaded, total) => {
      const p = Math.round(loaded / total * 100);
      document.getElementById('prog-bar').style.width = p + '%';
      document.getElementById('prog-pct').textContent = p + '%';
    });
    if (res.status !== 200) toast('❌ فشل تجهيز ' + f.name, true);
  }
  document.getElementById('prog-lbl').textContent = 'جاهز للنقل';
  poll();
  toast('تمت إضافة الملفات للموبايل');
}

// الأحداث
document.getElementById('btn-toggle-server').onclick = async () => renderAll(await api('/api/config', {server_enabled: !currentState.server_enabled}));
document.getElementById('btn-restart').onclick = async () => renderAll(await api('/api/config', {server_enabled: true}));
document.getElementById('btn-new-qr').onclick = async () => { renderAll(await api('/api/config', {renew_room: true})); toast('تم تحديث رمز QR'); };
document.getElementById('sel-security').onchange = async (e) => renderAll(await api('/api/config', {security: e.target.value}));
const selLanEl = document.getElementById('sel-lan-ip');
if (selLanEl) selLanEl.onchange = async (e) => {
  renderAll(await api('/api/config', {active_ip: e.target.value}));
  toast('تم تحديث عنوان الشبكة: ' + e.target.value);
};
document.getElementById('inp-pin').oninput = async (e) => {
  const v = e.target.value.replace(/\D/g, '').slice(0, 4); e.target.value = v;
  if (v.length === 4) renderAll(await api('/api/config', {pin: v}));
};
document.getElementById('tab-m1').onclick = async () => { showPanel('mobile_to_pc'); renderAll(await api('/api/config', {mode: 'mobile_to_pc'})); };
document.getElementById('tab-m2').onclick = async () => { showPanel('pc_to_mobile'); renderAll(await api('/api/config', {mode: 'pc_to_mobile'})); };
document.getElementById('tab-pc').onclick = () => showPanel('pc');
document.getElementById('tab-hist').onclick = () => showPanel('history');
document.getElementById('btn-approve').onclick = async () => { if (pendingDeviceId) renderAll(await api('/api/approve', {device_id: pendingDeviceId, allow: true})); };
document.getElementById('btn-deny').onclick = async () => { if (pendingDeviceId) renderAll(await api('/api/approve', {device_id: pendingDeviceId, allow: false})); };
function copyText(text) {
  if (!text) return false;
  if (navigator.clipboard && window.isSecureContext) {
    navigator.clipboard.writeText(text).catch(() => fallbackCopyText(text));
    return true;
  }
  return fallbackCopyText(text);
}
function fallbackCopyText(text) {
  try {
    const ta = document.createElement('textarea');
    ta.value = text;
    ta.style.position = 'fixed';
    ta.style.opacity = '0';
    document.body.appendChild(ta);
    ta.focus();
    ta.select();
    document.execCommand('copy');
    ta.remove();
    return true;
  } catch (e) { return false; }
}
const btnCopyDash = document.getElementById('btn-copy-dash');
if (btnCopyDash) btnCopyDash.onclick = () => {
  copyText(location.href);
  toast('تم نسخ رابط الصفحة لفتحه في Chrome');
};
document.getElementById('btn-copy-url').onclick = () => { copyText(getMobileUrl()); toast('تم نسخ الرابط'); };
document.getElementById('btn-copy-peer').onclick = () => { if (currentState) copyText(currentState.peer_link); toast('تم نسخ رابط الحاسوب'); };
document.getElementById('btn-copy-inv-msg').onclick = () => {
  if (!currentState) return;
  const msg = `افتح هذا الرابط لمرة واحدة لتفعيل استقبال دعوات المشاركة والإضافة (32 مسار):\n${currentState.peer_link}`;
  copyText(msg);
  toast('تم نسخ رسالة الدعوة الجاهزة');
};
document.getElementById('btn-zoom-qr').onclick = () => { document.getElementById('zoom-modal').classList.add('show'); drawQR(); };
document.getElementById('btn-close-zoom').onclick = () => document.getElementById('zoom-modal').classList.remove('show');
document.getElementById('zoom-modal').onclick = (e) => { if (e.target.id === 'zoom-modal') e.target.classList.remove('show'); };
document.getElementById('btn-open-dl').onclick = async () => {
  const d = await api('/api/open_downloads', {});
  if (!d.ok) toast('❌ تعذّر فتح المجلد: ' + (d.error || ''), true);
};

// ملفات الموبايل
const dz = document.getElementById('pc-dropzone'), fi = document.getElementById('pc-file-input');
document.getElementById('btn-pick-pc').onclick = (e) => { e.stopPropagation(); fi.click(); };
dz.onclick = (e) => { if (!e.target.closest('button')) fi.click(); };
fi.onchange = (e) => { uploadSharedFiles(e.target.files); fi.value = ''; };
['dragenter', 'dragover'].forEach(ev => dz.addEventListener(ev, e => { e.preventDefault(); dz.classList.add('drag'); }));
['dragleave', 'drop'].forEach(ev => dz.addEventListener(ev, e => { e.preventDefault(); dz.classList.remove('drag'); }));
dz.addEventListener('drop', e => { if (e.dataTransfer && e.dataTransfer.files) uploadSharedFiles(e.dataTransfer.files); });
document.getElementById('shared-list').onclick = async (e) => {
  const b = e.target.closest('[data-del-shared]');
  if (b) renderAll(await api('/api/delete_shared', {id: b.dataset.delShared}));
};
document.getElementById('btn-clear-shared').onclick = async () => renderAll(await api('/api/clear_shared', {}));
document.getElementById('chk-auto-zip').onchange = async (e) => { renderAll(await api('/api/config', {auto_zip: e.target.checked})); toast(e.target.checked ? 'تم تفعيل ضغط ZIP الاختياري' : 'تم تعطيل ضغط ZIP — تُرسل الملفات بصيغتها الأصلية'); };
document.getElementById('btn-clear-hist').onclick = async () => renderAll(await api('/api/clear_history', {}));
document.getElementById('rec-list').onclick = async (e) => {
  const b = e.target.closest('[data-save-rec]');
  if (!b) return;
  const d = await api('/api/save_received', {id: b.dataset.saveRec});
  toast(d.ok ? '✅ تم الحفظ في التنزيلات' : '❌ ' + (d.error || 'فشل الحفظ'), !d.ok);
};
document.getElementById('btn-save-all').onclick = async () => {
  const d = await api('/api/save_received', {all: true});
  toast(d.ok ? '✅ تم حفظ جميع الملفات' : '❌ ' + (d.error || 'فشل الحفظ'), !d.ok);
};

// مشاركة كمبيوتر مع كمبيوتر
document.getElementById('btn-scan').onclick = scanComputers;
document.getElementById('computers-list').onclick = async (e) => {
  const inv = e.target.closest('[data-invite-peer]');
  if (inv) {
    const r = await api('/api/pc/invite', {peer_id: inv.dataset.invitePeer});
    toast(r.ok ? '📨 تم إرسال الدعوة، بانتظار قبول الحاسوب الآخر' : '❌ ' + (r.error || 'تعذّرت الدعوة'), !r.ok);
    poll();
    return;
  }
  const modeBtn = e.target.closest('[data-choose-mode]');
  if (modeBtn) {
    const r = await api('/api/pc/set_direction', {peer_id: modeBtn.dataset.chooseMode, direction: modeBtn.dataset.dir});
    if (!r.ok) toast('❌ ' + (r.error || 'تعذّر تغيير الوضع'), true);
    else if (modeBtn.dataset.dir === 'send') toast('اختر الملفات التي تريد إرسالها');
    else toast('تم إرسال طلب إدراج ملفات إلى الحاسوب الآخر');
    poll();
    return;
  }
  const sendBtn = e.target.closest('[data-send-peer]');
  if (sendBtn) { pendingSendPeer = sendBtn.dataset.sendPeer; document.getElementById('pc-send-input').click(); return; }
  const cancelBtn = e.target.closest('[data-cancel-peer]');
  if (cancelBtn) { await api('/api/pc/cancel_invite', {peer_id: cancelBtn.dataset.cancelPeer}); poll(); return; }
  const discBtn = e.target.closest('[data-disc-peer]');
  if (discBtn) { await api('/api/pc/disconnect', {peer_id: discBtn.dataset.discPeer}); poll(); return; }
  const joinBtn = e.target.closest('[data-join]');
  if (joinBtn) {
    const r = await api('/api/pc/join', {host: joinBtn.dataset.join});
    toast(r.ok ? 'تم الانضمام للحاسوب الآخر' : '❌ ' + (r.error || 'تعذّر الانضمام'), !r.ok);
    poll();
    return;
  }
  if (e.target.closest('#btn-client-pick')) document.getElementById('client-file-input').click();
  if (e.target.closest('#btn-client-leave')) { await api('/api/pc/leave', {}); poll(); }
};
document.getElementById('pc-send-input').onchange = async (e) => {
  const files = Array.from(e.target.files || []); e.target.value = '';
  if (!pendingSendPeer || !files.length) return;
  for (const f of files) {
    const res = await uploadRaw(`/api/pc/send?peer_id=${encodeURIComponent(pendingSendPeer)}`, f, null);
    toast(res.status === 200 ? '📤 تم تجهيز ' + f.name + ' للتنزيل' : '❌ فشل رفع ' + f.name, res.status !== 200);
  }
  poll();
};
document.getElementById('client-file-input').onchange = async (e) => {
  const files = Array.from(e.target.files || []); e.target.value = '';
  for (const f of files) {
    const res = await uploadRaw('/api/pc/client_send', f, null);
    toast(res.status === 200 ? '📤 بدأ رفع ' + f.name : '❌ فشل رفع ' + f.name, res.status !== 200);
  }
  poll();
};
document.getElementById('btn-inv-ok').onclick = async () => { await api('/api/pc/client_respond', {allow: true}); poll(); toast('تم قبول المشاركة'); };
document.getElementById('btn-inv-no').onclick = async () => { await api('/api/pc/client_respond', {allow: false}); poll(); toast('تم رفض المشاركة'); };
document.getElementById('transfers-list').onclick = async (e) => {
  const b = e.target.closest('[data-cancel-tr]');
  if (b) { await api('/api/pc/transfer_cancel', {id: b.dataset.cancelTr}); poll(); }
};

setInterval(poll, 1200);
setInterval(() => { if (activePanel === 'pc' && !scanBusy) scanComputers(); }, 10000);
poll();
</script>
</body>
</html>
"""


# ==============================================================================
# واجهة الجوال (/m) مع طلب إضافة خاص بالجوال (تثبيت تطبيق ويب PWA على الشاشة الرئيسية)
# ==============================================================================
MOBILE_PAGE_HTML = r"""<!DOCTYPE html>
<html lang="ar" dir="rtl">
<head>
<meta charset="UTF-8" />
<meta name="viewport" content="width=device-width, initial-scale=1.0" />
<link rel="manifest" href="/manifest.json" />
<meta name="theme-color" content="#2563eb" />
<title>ناقل الملفات — الجوال</title>
<style>
  * { box-sizing: border-box; font-family: system-ui, -apple-system, BlinkMacSystemFont, 'Segoe UI', 'Noto Sans Arabic', 'DejaVu Sans', Tahoma, Arial, sans-serif; }
  body { margin: 0; background: #eff3f9; color: #0f172a; min-height: 100vh; padding: 14px; }
  .wrap { max-width: 520px; margin: 0 auto; display: flex; flex-direction: column; gap: 12px; }
  .hero { background: linear-gradient(180deg,#0f172a,#1e293b); color: #fff; border-radius: 18px; padding: 16px; }
  .card { background: #fff; border: 1px solid #dbe3ef; border-radius: 16px; padding: 16px; }
  .addon-card { background: #eff6ff; border: 2px solid #3b82f6; border-radius: 16px; padding: 14px; }
  .btn { border: 0; border-radius: 11px; padding: 11px 16px; font-size: 13px; font-weight: 800; cursor: pointer; display: inline-flex; align-items: center; justify-content: center; gap: 6px; text-decoration: none; }
  .btn-green { background: #059669; color: #fff; }
  .btn-blue { background: #2563eb; color: #fff; }
  .btn-soft { background: #e2e8f0; color: #0f172a; }
  .pbar-wrap { width: 100%; height: 10px; background: #0f172a; border-radius: 99px; overflow: hidden; margin-top: 8px; }
  .pbar { height: 100%; width: 0%; background: linear-gradient(90deg,#0ea5e9,#10b981); transition: width .12s; }
  .file-row { background: #f8fafc; border: 1px solid #cbd5e1; border-radius: 12px; padding: 10px 12px; display: flex; align-items: center; justify-content: space-between; gap: 8px; margin-bottom: 8px; }
  .hidden { display: none !important; }
  input[type=text] { border: 2px solid #93c5fd; border-radius: 12px; padding: 10px; font-size: 20px; font-family: monospace; font-weight: 900; text-align: center; letter-spacing: 5px; width: 160px; }
</style>
</head>
<body>
<div class="wrap">
  <div class="hero">
    <div style="display:flex;justify-content:space-between;align-items:center;gap:8px;flex-wrap:wrap;">
      <div>
        <strong id="m-title" style="font-size:16px;">متصل بالحاسوب</strong>
        <div id="m-room" style="font-family:monospace;font-size:12px;color:#38bdf8;">---</div>
      </div>
      <span id="m-pill" style="font-size:11px;font-weight:800;padding:3px 10px;border-radius:999px;background:rgba(16,185,129,.2);color:#6ee7b7;">جارٍ الاتصال</span>
    </div>
    <div id="m-net-note" style="font-size:11px;color:#cbd5e1;margin-top:8px;line-height:1.5;display:none;"></div>
  </div>

  <!-- إضافة خاصة بالجوال (مختلفة عن إضافة كروم للحاسوب): تثبيت كإضافة ويب PWA -->
  <div id="mobile-addon" class="addon-card">
    <strong style="font-size:14px;color:#1e3a8a;">📲 إضافة الجوال السريعة (بدون برامج خارجية)</strong>
    <p style="font-size:12px;color:#334155;margin:6px 0 10px;line-height:1.7;">
      أضف ناقل الملفات إلى الشاشة الرئيسية في جوالك (تطبيق ويب خفيف) لتفعيل الاتصال السريع متعدد المسارات واستقرار الرفع والتنزيل في متصفح الجوال.
    </p>
    <div style="display:flex;gap:8px;flex-wrap:wrap;">
      <button id="btn-install-pwa" class="btn btn-blue" type="button">➕ إضافة للجوال</button>
      <button id="btn-skip-addon" class="btn btn-soft" type="button">متابعة الآن</button>
    </div>
  </div>

  <div class="card">
    <div id="box-wait" style="text-align:center;padding:24px 12px;">
      <div id="wait-ico" style="font-size:36px;margin-bottom:6px;">⏳</div>
      <div id="wait-txt" style="font-size:14px;font-weight:800;">بانتظار موافقة الحاسوب...</div>
    </div>

    <div id="box-pin" class="hidden" style="text-align:center;padding:20px 12px;">
      <div style="font-size:32px;margin-bottom:6px;">🔒</div>
      <div style="font-size:14px;font-weight:800;margin-bottom:10px;">أدخل رمز PIN</div>
      <div><input id="pin-val" type="text" maxlength="4" inputmode="numeric" placeholder="0000" /></div>
      <div id="pin-err" style="color:#dc2626;font-size:12px;font-weight:800;margin-top:6px;"></div>
      <button id="btn-pin-ok" class="btn btn-green" type="button" style="margin-top:12px;width:160px;">تأكيد الدخول</button>
    </div>

    <div id="box-upload" class="hidden">
      <input id="m-file-in" type="file" multiple class="hidden" />
      <button id="btn-m-pick" class="btn btn-green" type="button" style="width:100%;padding:13px;">+ اختيار ورفع ملفات للحاسوب</button>
      <div id="up-prog-box" class="hidden" style="background:#0f172a;color:#fff;border-radius:12px;padding:12px;margin-top:10px;">
        <div style="display:flex;justify-content:space-between;font-size:12px;font-weight:800;">
          <span id="up-name">جارٍ الرفع...</span>
          <span id="up-pct" style="color:#38bdf8;font-family:monospace;">0%</span>
        </div>
        <div class="pbar-wrap"><div id="up-bar" class="pbar"></div></div>
      </div>
      <div id="up-done-list" style="margin-top:10px;"></div>
    </div>

    <div id="box-download" class="hidden">
      <div style="display:flex;justify-content:space-between;align-items:center;gap:8px;margin-bottom:10px;flex-wrap:wrap;">
        <strong style="font-size:14px;">📥 ملفات الحاسوب الجاهزة</strong>
        <button id="btn-dl-all-mob" class="btn btn-green hidden" type="button" style="padding:6px 12px;font-size:12px;">⬇️ تنزيل الكل معاً</button>
      </div>
      <div id="dl-list"></div>
    </div>
  </div>
  <footer style="text-align:center;color:#64748b;font-size:11px;line-height:1.7;padding:12px 10px 18px;margin-top:6px;">جميع الحقوق محفوظة ice.share<br />تم التطوير بواسطة أنس فراس حازم</footer>
</div>

<script>
const params = new URLSearchParams(window.location.search);
const room = params.get('room') || '';
const mode = params.get('mode') || 'upload';
const devId = 'mob_' + Math.random().toString(36).slice(2, 10);
let deferredPrompt = null;
let remoteFiles = [];
const mobMainPort = Number(location.port) || 9876;
let mobPorts = [mobMainPort];
let mobHealthyPorts = [mobMainPort];
let mobSequential = false;
let mobDiagChecked = false;
let mobDiagPromise = null;
let mobNetNote = '';
const isXiaomiUA = /Xiaomi|MIUI|HyperOS|Redmi|POCO/i.test(navigator.userAgent || '');
const pickMobBase = (i) => {
  const list = (mobHealthyPorts && mobHealthyPorts.length) ? mobHealthyPorts : [mobMainPort];
  return `${location.protocol}//${location.hostname}:${list[i % list.length]}`;
};

function updateMobStatusUI() {
  const pill = document.getElementById('m-pill');
  const note = document.getElementById('m-net-note');
  if (pill) {
    if (!mobDiagChecked) {
      pill.textContent = 'متصل — جارٍ فحص المنافذ...';
    } else if (mobSequential) {
      pill.textContent = `متصل ✓ (منفذ رئيسي ${mobMainPort})`;
    } else {
      pill.textContent = `متصل ✓ (${mobHealthyPorts.length} منافذ)`;
    }
  }
  if (note) {
    if (mobNetNote) {
      note.textContent = mobNetNote;
      note.style.display = 'block';
    } else {
      note.style.display = 'none';
    }
  }
}

async function probeMobPort(port, ms = 1400) {
  const ctrl = new AbortController();
  const timer = setTimeout(() => ctrl.abort(), ms);
  try {
    const r = await fetch(`${location.protocol}//${location.hostname}:${port}/api/identity`, { signal: ctrl.signal, cache: 'no-store' });
    return r.ok;
  } catch (e) {
    return false;
  } finally {
    clearTimeout(timer);
  }
}

async function checkMobPorts() {
  if (mobDiagChecked) return;
  if (mobDiagPromise) return mobDiagPromise;
  mobDiagPromise = (async () => {
    const extra = mobPorts.filter(p => p !== mobMainPort);
    if (!extra.length) {
      mobHealthyPorts = [mobMainPort];
      mobSequential = isXiaomiUA;
      mobNetNote = isXiaomiUA
        ? `تم تفعيل الوضع المستقر لأجهزة شاومي على المنفذ الرئيسي (${mobMainPort}).`
        : '';
      mobDiagChecked = true;
      updateMobStatusUI();
      return;
    }
    const extraRes = await Promise.all(extra.map(async (p) => ({ p, ok: await probeMobPort(p, 1300) })));
    const workingExtra = extraRes.filter(r => r.ok).map(r => r.p);
    if (!workingExtra.length) {
      // المنافذ الإضافية محجوبة (شائع في Xiaomi / MIUI / HyperOS) -> سقوط تلقائي للمنفذ الرئيسي ومسار متسلسل مستقر
      mobHealthyPorts = [mobMainPort];
      mobSequential = true;
      mobNetNote = `المنافذ الإضافية محجوبة على هذا الجهاز — تم التحويل تلقائياً للمنفذ الرئيسي (${mobMainPort}) والوضع المتسلسل المستقر.`;
    } else if (workingExtra.length < extra.length) {
      mobHealthyPorts = isXiaomiUA ? [mobMainPort, ...workingExtra.slice(0, 1)] : [mobMainPort, ...workingExtra];
      mobSequential = isXiaomiUA;
      mobNetNote = `بعض المنافذ الإضافية غير متاحة — تعمل الجلسة بأمان عبر ${mobHealthyPorts.length} منافذ نشطة.`;
    } else {
      mobHealthyPorts = isXiaomiUA ? [mobMainPort, ...workingExtra.slice(0, 1)] : [mobMainPort, ...workingExtra];
      mobSequential = false;
      mobNetNote = isXiaomiUA
        ? `جهاز شاومي: اتصال مستقر عبر ${mobHealthyPorts.length} منافذ.`
        : '';
    }
    mobDiagChecked = true;
    updateMobStatusUI();
  })().finally(() => { mobDiagPromise = null; });
  return mobDiagPromise;
}

document.getElementById('m-room').textContent = room;
document.getElementById('m-title').textContent = mode === 'upload' ? 'رفع ملفات إلى الحاسوب' : 'استلام ملفات من الحاسوب';

if ('serviceWorker' in navigator) {
  navigator.serviceWorker.register('/sw.js').catch(() => {});
}
window.addEventListener('beforeinstallprompt', (e) => { e.preventDefault(); deferredPrompt = e; });
if (localStorage.getItem('qrlt_mobile_addon_done') === '1') {
  document.getElementById('mobile-addon').classList.add('hidden');
}
document.getElementById('btn-install-pwa').onclick = async () => {
  if (deferredPrompt) {
    deferredPrompt.prompt();
    try { await deferredPrompt.userChoice; } catch (e) {}
    deferredPrompt = null;
  } else {
    alert('لإضافة ناقل الملفات على الجوال: اضغط قائمة المتصفح (⋮ أو المشاركة) ثم اختر "إضافة إلى الشاشة الرئيسية".');
  }
  localStorage.setItem('qrlt_mobile_addon_done', '1');
  document.getElementById('mobile-addon').classList.add('hidden');
};
document.getElementById('btn-skip-addon').onclick = () => {
  localStorage.setItem('qrlt_mobile_addon_done', '1');
  document.getElementById('mobile-addon').classList.add('hidden');
};

function fmt(b) {
  if (!b) return '0 B';
  const u = ['B','KB','MB','GB','TB'], i = Math.min(4, Math.floor(Math.log(b)/Math.log(1024)));
  return (i === 0 ? b : (b / Math.pow(1024, i)).toFixed(1)) + ' ' + u[i];
}
function esc(s) { return String(s).replace(/[&<>"']/g, m => ({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[m])); }
function showBox(name) { ['wait','pin','upload','download'].forEach(k => document.getElementById('box-' + k).classList.toggle('hidden', k !== name)); }

async function checkAccess() {
  try {
    const r = await fetch(`/api/mobile_status?room=${encodeURIComponent(room)}&device_id=${encodeURIComponent(devId)}`);
    const d = await r.json();
    if (!d.server_enabled || !d.room_valid) {
      document.getElementById('m-pill').textContent = 'الرابط مغلق';
      document.getElementById('wait-ico').textContent = '🔒';
      document.getElementById('wait-txt').textContent = 'تم إغلاق الخادم من الحاسوب';
      showBox('wait'); return;
    }
    if (d.status === 'pin') { document.getElementById('m-pill').textContent = 'يتطلب PIN'; showBox('pin'); }
    else if (d.status === 'pending') { document.getElementById('m-pill').textContent = 'بانتظار الموافقة'; showBox('wait'); }
    else if (d.status === 'denied') { document.getElementById('m-pill').textContent = 'مرفوض'; document.getElementById('wait-ico').textContent = '✕'; document.getElementById('wait-txt').textContent = 'تم رفض الطلب من الحاسوب'; showBox('wait'); }
    else if (d.status === 'approved') {
      if (d.ports && d.ports.length) mobPorts = d.ports;
      updateMobStatusUI();
      await checkMobPorts();
      const activeMode = d.mode === 'mobile_to_pc' ? 'upload' : 'download';
      showBox(activeMode);
      if (activeMode === 'download') { remoteFiles = d.shared || []; renderDownloads(); }
    }
  } catch (e) {}
}

function renderDownloads() {
  const box = document.getElementById('dl-list');
  const dlAllBtn = document.getElementById('btn-dl-all-mob');
  if (dlAllBtn) dlAllBtn.classList.toggle('hidden', remoteFiles.length < 2);
  if (!remoteFiles.length) {
    box.innerHTML = '<div style="text-align:center;color:#64748b;padding:18px;border:2px dashed #cbd5e1;border-radius:12px;">بانتظار اختيار الملفات من الحاسوب</div>';
    return;
  }
  box.innerHTML = remoteFiles.map((f, idx) => {
    const href = `${pickMobBase(idx)}/download/shared/${encodeURIComponent(f.id)}?device_id=${encodeURIComponent(devId)}&room=${encodeURIComponent(room)}`;
    return `<div class="file-row"><div style="min-width:0;"><div style="font-size:13px;font-weight:800;word-break:break-all;">📁 ${esc(f.name)}</div><div style="font-size:11px;color:#64748b;">${fmt(f.size)}</div></div><a class="btn btn-blue" style="padding:7px 12px;font-size:12px;" href="${href}" download="${esc(f.name)}">تنزيل</a></div>`;
  }).join('');
}
const dlAllEl = document.getElementById('btn-dl-all-mob');
if (dlAllEl) dlAllEl.onclick = () => {
  remoteFiles.forEach((f, idx) => {
    setTimeout(() => {
      const a = document.createElement('a');
      a.href = `${pickMobBase(idx)}/download/shared/${encodeURIComponent(f.id)}?device_id=${encodeURIComponent(devId)}&room=${encodeURIComponent(room)}`;
      a.download = f.name;
      document.body.appendChild(a); a.click(); a.remove();
    }, idx * 120);
  });
};

document.getElementById('btn-pin-ok').onclick = async () => {
  const pin = document.getElementById('pin-val').value.trim();
  const r = await fetch('/api/verify_pin', { method: 'POST', headers: {'Content-Type':'application/json'}, body: JSON.stringify({room, device_id: devId, pin}) });
  const d = await r.json();
  document.getElementById('pin-err').textContent = d.ok ? '' : 'رمز PIN غير صحيح';
  if (d.ok) checkAccess();
};

document.getElementById('btn-m-pick').onclick = () => document.getElementById('m-file-in').click();
function sendOneMobFile(f, idx, base) {
  return new Promise((resolve) => {
    const xhr = new XMLHttpRequest();
    xhr.open('POST', `${base}/api/upload?room=${encodeURIComponent(room)}&device_id=${encodeURIComponent(devId)}`, true);
    xhr.setRequestHeader('X-File-Name', encodeURIComponent(f.name));
    xhr.upload.onprogress = (ev) => {
      if (ev.lengthComputable) {
        const p = Math.round(ev.loaded / ev.total * 100);
        document.getElementById('up-bar').style.width = p + '%';
        document.getElementById('up-pct').textContent = p + '%';
      }
    };
    xhr.onload = () => resolve(xhr.status === 200);
    xhr.onerror = () => resolve(false);
    xhr.send(f);
  });
}
document.getElementById('m-file-in').onchange = async (e) => {
  const files = Array.from(e.target.files || []);
  if (!files.length) return;
  document.getElementById('up-prog-box').classList.remove('hidden');
  const uploadOneWithFallback = async (f, idx) => {
    let ok = await sendOneMobFile(f, idx, pickMobBase(idx));
    if (!ok) {
      // سقوط تلقائي للمنفذ الرئيسي والوضع المتسلسل دون فشل الجلسة (مناسب لـ Xiaomi/MIUI/HyperOS)
      mobHealthyPorts = [mobMainPort];
      mobSequential = true;
      mobDiagChecked = true;
      mobNetNote = `تم التحويل تلقائياً إلى المنفذ الرئيسي (${mobMainPort}) والوضع المتسلسل لضمان اكتمال النقل.`;
      updateMobStatusUI();
      ok = await sendOneMobFile(f, idx, location.origin);
    }
    const row = document.createElement('div');
    row.className = 'file-row';
    row.innerHTML = `<div style="font-size:13px;font-weight:800;">📄 ${esc(f.name)}</div><span style="color:${ok ? '#059669' : '#dc2626'};font-weight:900;">${ok ? '✓' : '✕'}</span>`;
    document.getElementById('up-done-list').prepend(row);
  };
  if (mobSequential || isXiaomiUA || mobHealthyPorts.length <= 1) {
    document.getElementById('up-name').textContent = `جارٍ رفع ${files.length} ملف بوضع مستقر (المنفذ ${mobMainPort})…`;
    for (let idx = 0; idx < files.length; idx++) {
      await uploadOneWithFallback(files[idx], idx);
    }
  } else {
    document.getElementById('up-name').textContent = `جارٍ رفع ${files.length} ملف بالتوازي…`;
    await Promise.all(files.map((f, idx) => uploadOneWithFallback(f, idx)));
  }
  document.getElementById('up-name').textContent = '✓ اكتمل الرفع';
  e.target.value = '';
};

checkAccess();
setInterval(checkAccess, 1500);
</script>
</body>
</html>
"""


# ==============================================================================
# واجهة متصفح الحاسوب (/p): إضافة كروم للـ 32 مساراً + دعوة بقبول/رفض + رفع/تنزيل
# ==============================================================================
PEER_PAGE_HTML = r"""<!DOCTYPE html>
<html lang="ar" dir="rtl">
<head>
<meta charset="UTF-8" />
<meta name="viewport" content="width=device-width, initial-scale=1.0" />
<meta name="qrlt-app" content="ice-share" />
<title>ناقل الملفات — مشاركة حاسوب</title>
<style>
  * { box-sizing: border-box; font-family: system-ui, -apple-system, BlinkMacSystemFont, 'Segoe UI', 'Noto Sans Arabic', 'DejaVu Sans', Tahoma, Arial, sans-serif; }
  body { margin: 0; background: #eef3fb; color: #0f172a; min-height: 100vh; }
  .wrap { max-width: 580px; margin: 0 auto; padding: 18px; display: flex; flex-direction: column; gap: 12px; }
  .top { background: #0f172a; color: #fff; border-radius: 16px; padding: 16px; }
  .top h1 { margin: 0; font-size: 17px; }
  .pill { display: inline-block; font-size: 12px; font-weight: 800; padding: 4px 10px; border-radius: 999px; margin-top: 8px; background: #1e293b; color: #e2e8f0; }
  .pill.ok { background: #064e3b; color: #6ee7b7; }
  .pill.warn { background: #78350f; color: #fde68a; }
  .pill.bad { background: #4c0519; color: #fda4af; }
  .card { background: #fff; border: 1px solid #dbe3ef; border-radius: 16px; padding: 16px; }
  .card.inv { border: 2px solid #f59e0b; background: #fffbeb; }
  .card.ext { border: 2px solid #2563eb; background: #eff6ff; }
  .btn { border: 0; border-radius: 11px; padding: 10px 16px; font-size: 13px; font-weight: 800; cursor: pointer; color: #fff; display: inline-flex; align-items: center; gap: 6px; text-decoration: none; }
  .b-blue { background: #2563eb; }
  .b-green { background: #059669; }
  .b-red { background: #dc2626; }
  .b-soft { background: #e2e8f0; color: #0f172a; }
  .row { display: flex; gap: 8px; flex-wrap: wrap; align-items: center; }
  .muted { color: #64748b; font-size: 12px; line-height: 1.7; }
  .item { border: 1px solid #dbe3ef; border-radius: 11px; padding: 10px 12px; margin-top: 8px; }
  .bar { height: 8px; background: #e2e8f0; border-radius: 99px; overflow: hidden; margin: 6px 0; }
  .bar > div { height: 100%; width: 0; background: linear-gradient(90deg,#0ea5e9,#10b981); transition: width .2s; }
  .hide { display: none !important; }
  input[type=file] { display: none; }
</style>
</head>
<body>
<div class="wrap">
  <div class="top">
    <h1>💻 مشاركة الملفات بين الحواسيب</h1>
    <div id="who" style="font-size:12px;color:#cbd5e1;margin-top:4px;">جارٍ الاتصال...</div>
    <span id="status" class="pill">جارٍ الاتصال</span>
    <span id="mode-pill" class="pill warn" style="margin-right:6px;">جارٍ فحص الأداة المساعدة…</span>
  </div>

  <!-- طلب إضافة كروم (مُضمَّنة داخل التطبيق — بدون أي برنامج خارجي) -->
  <div id="ext-card" class="card ext">
    <strong style="font-size:14px;color:#1e3a8a;">⚡ إضافة كروم لتسريع وتأمين 32 مساراً</strong>
    <p class="muted" style="margin:6px 0 10px;">
      أضف هذه الإضافة الخفيفة لمتصفح كروم (بدون تنزيل أي برنامج خارجي) لتفعيل إشعارات الدعوة الفورية وتشغيل 32 مساراً متوازياً عبر مجموعة المنافذ المحلية بأمان وبدون أخطاء.
    </p>
    <div class="row">
      <a class="btn b-blue" href="/api/download/chrome_ext" download="qrlt_chrome_extension.zip">⬇️ تحميل إضافة كروم</a>
      <a class="btn b-green" href="/api/download/helper" download="ice_share_helper.zip">⚙️ الأداة المساعدة (32 مساراً حقيقياً)</a>
      <button id="btn-ext-ok" class="btn b-soft" type="button">متابعة بالمتصفح</button>
    </div>
    <div style="display:flex;align-items:center;justify-content:space-between;gap:8px;margin-top:8px;flex-wrap:wrap;">
      <div id="helper-diag" class="muted" style="font-weight:700;"></div>
      <button id="btn-rediag" class="btn b-soft" type="button" style="padding:4px 10px;font-size:11px;">🔄 إعادة فحص المنافذ</button>
    </div>
  </div>

  <!-- إشعار الدعوة: قبول المشاركة أو رفض المشاركة -->
  <div id="invite" class="card inv hide">
    <h2 style="margin:0 0 8px;font-size:16px;">📨 دعوة مشاركة ملفات</h2>
    <p id="inv-txt" class="muted" style="margin:0 0 12px;"></p>
    <div class="row">
      <button id="btn-yes" class="btn b-green">✓ قبول المشاركة</button>
      <button id="btn-no" class="btn b-red">✕ رفض المشاركة</button>
    </div>
  </div>

  <!-- تم القبول وبانتظار أن يختار التطبيق الوضع (إرسال أم مشاركة/استقبال) -->
  <div id="wait-mode" class="card hide">
    <strong style="font-size:14px;color:#059669;">✓ تم قبول المشاركة</strong>
    <p class="muted" style="margin:6px 0 0;">بانتظار أن يختار الحاسوب الآخر الوضع (إرسال ملف أو طلب ملفات منك)…</p>
  </div>

  <!-- وضع الإرسال من الحاسوب ذي التطبيق -> تنزيل الملفات -->
  <div id="send-card" class="card hide">
    <h2 style="margin:0 0 8px;font-size:15px;">📥 ملفات جاهزة للتنزيل (32 مساراً)</h2>
    <div id="offers"></div>
    <p id="offers-empty" class="muted">بانتظار أن يرفع الحاسوب الآخر الملف…</p>
  </div>

  <!-- وضع المشاركة/الاستقبال من هذا الحاسوب -> طلب إدراج الملف لمشاركته -->
  <div id="recv-card" class="card hide">
    <h2 style="margin:0 0 8px;font-size:15px;">📤 أدرج الملفات لمشاركتها</h2>
    <p class="muted" style="margin:0 0 10px;">طلب منك الحاسوب الآخر مشاركة ملف. اختر الملفات أدناه ليتم رفعها بـ 32 مساراً متوازياً:</p>
    <button id="btn-pick" class="btn b-blue">+ إدراج ملفات للمشاركة</button>
    <input id="file-in" type="file" multiple />
    <div id="uploads"></div>
  </div>

  <div id="gone" class="card hide">
    <strong style="color:#dc2626;">انتهت الجلسة</strong>
    <p id="gone-txt" class="muted"></p>
    <button id="btn-again" class="btn b-blue">إعادة الاتصال</button>
  </div>
  <footer style="text-align:center;color:#64748b;font-size:11px;line-height:1.7;padding:12px 10px 18px;margin-top:6px;">جميع الحقوق محفوظة ice.share<br />تم التطوير بواسطة أنس فراس حازم</footer>
</div>

<script>
(() => {
  'use strict';
  const $ = (id) => document.getElementById(id);
  const enc = encodeURIComponent;
  const WORKERS = 32;
  const HELPER_PORT = Number('__HELPER_PORT__') || 19876;
  const CLIENT_ID_KEY = 'qrlt_client_id';
  const PEER_STORE_KEY = 'qrlt_peer_session';
  function getClientId() {
    let cid = localStorage.getItem(CLIENT_ID_KEY) || '';
    if (!cid) {
      cid = 'web_' + Date.now().toString(36) + '_' + Math.random().toString(36).slice(2, 10);
      localStorage.setItem(CLIENT_ID_KEY, cid);
    }
    return cid;
  }
  const S = { clientId: getClientId(), peerId: '', secret: '', version: 0, chunk: 4 * 1024 * 1024,
              host: '', hostId: '', ports: [], healthyPorts: [], concurrency: 12, maxStreams: 32,
              helperOk: false, helperMode: 'browser_fallback', extBridge: false, diagNote: '', status: 'connecting', direction: null, invite: null,
              offers: [], dl: new Map(), ul: new Map(), seen: new Set(), active: false, failCount: 0 };
  const qs = () => `peer_id=${enc(S.peerId)}&secret=${enc(S.secret)}`;
  const esc = (s) => String(s).replace(/[&<>"']/g, m => ({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[m]));
  const fmt = (b) => { if (!b) return '0 B'; const u=['B','KB','MB','GB','TB'], i=Math.min(4,Math.floor(Math.log(b)/Math.log(1024))); return (i===0?b:(b/Math.pow(1024,i)).toFixed(1))+' '+u[i]; };
  const pickBase = (i) => {
    const list = (S.healthyPorts && S.healthyPorts.length) ? S.healthyPorts : ((S.ports && S.ports.length) ? S.ports : [Number(location.port) || 9876]);
    const p = list[i % list.length];
    return `${location.protocol}//${location.hostname}:${p}`;
  };

  async function probePort(port, ms = 1800) {
    const ctrl = new AbortController();
    const t = setTimeout(() => ctrl.abort(), ms);
    try {
      const r = await fetch(`${location.protocol}//${location.hostname}:${port}/api/identity`, { signal: ctrl.signal, cache: 'no-store' });
      return r.ok;
    } catch (e) {
      return false;
    } finally {
      clearTimeout(t);
    }
  }

  const _extPending = new Map();
  let _extSeq = 0;
  window.addEventListener('message', (ev) => {
    if (ev.source !== window || !ev.data || ev.data.source !== 'qrlt-ext') return;
    if (ev.data.event === 'BRIDGE_READY') {
      S.extBridge = true;
      return;
    }
    const cb = _extPending.get(ev.data.reqId);
    if (cb) {
      _extPending.delete(ev.data.reqId);
      cb(ev.data.resp || null);
    }
  });
  function extRequest(msg, timeoutMs = 1500) {
    return new Promise((resolve) => {
      const reqId = 'r_' + (++_extSeq) + '_' + Date.now();
      const timer = setTimeout(() => {
        _extPending.delete(reqId);
        resolve(null);
      }, timeoutMs);
      _extPending.set(reqId, (resp) => {
        clearTimeout(timer);
        resolve(resp);
      });
      window.postMessage({ source: 'qrlt-page', reqId, msg }, window.location.origin);
    });
  }
  function updateModePill() {
    const mp = $('mode-pill');
    if (!mp) return;
    if (S.helperOk && S.helperMode === 'native') {
      mp.className = 'pill ok';
      mp.textContent = '🚀 الطريقة السريعة: الأداة المساعدة (Native Messaging — 32 اتصالاً)';
    } else if (S.helperOk && S.helperMode === 'http') {
      mp.className = 'pill ok';
      mp.textContent = '🚀 الطريقة السريعة: الأداة المساعدة (HTTP محلي — 32 اتصالاً)';
    } else {
      mp.className = 'pill warn';
      mp.textContent = '🐢 الطريقة البديلة: المتصفح (الأداة المساعدة غير متصلة)';
    }
  }
  async function runDiagnostics() {
    // 1. فحص جسر إضافة كروم واستدعاء QRLT_PING + QRLT_HELPER_STATUS فعلياً
    S.helperOk = false;
    S.helperMode = 'browser_fallback';
    const ping = await extRequest({ type: 'QRLT_PING' }, 600);
    if (ping && ping.ok) {
      S.extBridge = true;
      const hs = await extRequest({ type: 'QRLT_HELPER_STATUS' }, 1800);
      if (hs && hs.ok) {
        S.helperOk = true;
        S.helperMode = hs.mode || 'native';
      }
    }
    // 2. إذا لم تُرجع الإضافة حالة الأداة، نفحص منفذ الأداة المساعدة المحلي مباشرة
    if (!S.helperOk) {
      try {
        const ctrl = new AbortController();
        const t = setTimeout(() => ctrl.abort(), 900);
        const hr = await fetch(`http://127.0.0.1:${HELPER_PORT}/health`, { signal: ctrl.signal, cache: 'no-store' });
        clearTimeout(t);
        if (hr.ok) {
          S.helperOk = true;
          S.helperMode = 'http';
        }
      } catch (e) {}
    }
    updateModePill();
    // فحص المنافذ الإضافية أولاً ثم المنفذ الرئيسي (دعم كامل لأجهزة Xiaomi / MIUI / HyperOS)
    const mainPort = Number(location.port) || 9876;
    const allPorts = (S.ports && S.ports.length) ? S.ports : [mainPort];
    const extraPorts = allPorts.filter(p => p !== mainPort);
    const isXiaomi = /Xiaomi|MIUI|HyperOS|Redmi|POCO/i.test(navigator.userAgent || '');
    const extraResults = await Promise.all(extraPorts.map(async (p) => ({ p, ok: await probePort(p, 1500) })));
    const mainOk = await probePort(mainPort, 1800);
    const healthyExtra = extraResults.filter(r => r.ok).map(r => r.p);
    const failedExtra = extraResults.filter(r => !r.ok).map(r => r.p);
    const healthy = mainOk ? [mainPort, ...healthyExtra] : [...healthyExtra];
    S.healthyPorts = healthy.length ? healthy : [mainPort];
    if (!mainOk && healthy.length === 0) {
      S.concurrency = 1;
      S.diagNote = `تعذّر الوصول للمنفذ الرئيسي (${mainPort}) — جارٍ التحويل للوضع المتسلسل وإعادة المحاولة`;
    } else if (mainOk && failedExtra.length > 0) {
      S.healthyPorts = healthyExtra.length === 0 ? [mainPort] : healthy;
      S.concurrency = healthyExtra.length === 0 ? 1 : (isXiaomi ? 2 : Math.max(2, Math.min(8, healthy.length * 2)));
      const modeTxt = S.concurrency === 1 ? 'الوضع المتسلسل على المنفذ الرئيسي' : `توازي منخفض (${S.concurrency} مسارات)`;
      S.diagNote = `دعم شاومي/الشبكة: المنفذ الرئيسي (${mainPort}) يعمل، والمنافذ المحجوبة (${failedExtra.join(', ')}) — تم التبديل تلقائياً إلى ${modeTxt}`;
    } else {
      S.concurrency = isXiaomi ? Math.min(4, Math.max(1, healthy.length)) : Math.min(32, Math.max(6, healthy.length * 5));
      S.diagNote = S.helperOk
        ? 'الأداة المساعدة متصلة (32 مساراً حقيقياً ✓)'
        : `متصل عبر ${healthy.length} منافذ نشطة (المنفذ الرئيسي: ${mainPort} • التوازي: ${S.concurrency})`;
    }
    const el = $('helper-diag');
    if (el) el.textContent = S.diagNote;
  }

  if (localStorage.getItem('qrlt_ext_dismissed') === '1') $('ext-card').classList.add('hide');
  $('btn-ext-ok').onclick = () => { localStorage.setItem('qrlt_ext_dismissed', '1'); $('ext-card').classList.add('hide'); };

  async function postJSON(path, body, base = '') {
    const r = await fetch(base + path, { method: 'POST', headers: {'Content-Type': 'application/json'}, body: JSON.stringify(body), cache: 'no-store' });
    let data = {}; try { data = await r.json(); } catch (e) {}
    return { status: r.status, data };
  }
  async function runPool(items, fn) {
    let idx = 0, failed = null, active = 0, streakOk = 0;
    let target = Math.max(1, Math.min(S.concurrency || 1, S.maxStreams, items.length));
    await new Promise((resolve, reject) => {
      const pump = () => {
        if (failed) { if (active === 0) reject(failed); return; }
        if (idx >= items.length && active === 0) { resolve(); return; }
        while (active < target && idx < items.length && !failed) {
          const it = items[idx++];
          active++;
          Promise.resolve().then(() => fn(it)).then(() => {
            active--; streakOk++;
            if (streakOk >= 6 && target < Math.min(S.maxStreams, items.length)) {
              target = Math.min(S.maxStreams, target + 2);
              S.concurrency = target;
              streakOk = 0;
            }
            pump();
          }).catch((e) => {
            active--; streakOk = 0;
            target = Math.max(1, Math.floor(target / 2));
            S.concurrency = target;
            failed = failed || e;
            pump();
          });
        }
      };
      pump();
    });
  }

  function guessName() {
    const u = navigator.userAgent || '';
    const os = /Windows/i.test(u) ? 'Windows' : /Mac OS|Macintosh/i.test(u) ? 'Mac' : /Linux/i.test(u) ? 'Linux' : 'PC';
    return `حاسوب ${os}`;
  }

  function savePeerSession() {
    try {
      localStorage.setItem(PEER_STORE_KEY, JSON.stringify({
        peerId: S.peerId, secret: S.secret, hostId: S.hostId, origin: location.origin,
      }));
    } catch (e) {}
  }

  async function hello(forceNew = false) {
    const payload = { name: guessName(), kind: 'browser', is_computer: true, client_id: S.clientId };
    if (!forceNew && S.peerId && S.secret) {
      payload.peer_id = S.peerId;
      payload.secret = S.secret;
    }
    const r = await postJSON('/api/peer/hello', payload);
    if (r.status !== 200 || !r.data.ok) throw new Error('hello_failed');
    S.peerId = r.data.peer_id; S.secret = r.data.secret;
    S.host = r.data.host_name || 'الحاسوب';
    S.hostId = String(r.data.host_id || '');
    S.chunk = r.data.chunk || S.chunk;
    S.ports = r.data.ports || [Number(location.port) || 9876];
    S.version = 0;
    S.status = 'waiting';
    S.direction = null;
    S.invite = null;
    S.failCount = 0;
    savePeerSession();
    runDiagnostics();
  }

  async function connect() {
    S.active = true;
    S.failCount = 0;
    $('gone').classList.add('hide');
    const urlP = new URLSearchParams(location.search);
    const extPid = urlP.get('peer_id'), extSec = urlP.get('secret');
    if (extPid && extSec && !S.peerId) {
      S.peerId = extPid; S.secret = extSec; S.version = 0;
      S.ports = [Number(location.port) || 9876];
      savePeerSession();
      render();
      pollLoop();
      return;
    }
    if (!S.peerId || !S.secret) {
      try {
        const saved = JSON.parse(localStorage.getItem(PEER_STORE_KEY) || '{}');
        if (saved && saved.origin === location.origin && saved.peerId && saved.secret) {
          S.peerId = saved.peerId; S.secret = saved.secret; S.hostId = saved.hostId || '';
        }
      } catch (e) {}
    }
    try { await hello(false); } catch (e) {
      $('status').className = 'pill bad'; $('status').textContent = 'تعذّر الاتصال';
      $('gone-txt').textContent = 'تأكد أن البرنامج يعمل على الحاسوب الآخر.'; $('gone').classList.remove('hide'); return;
    }
    render();
    pollLoop();
  }

  async function pollLoop() {
    while (S.active) {
      try {
        const r = await fetch(`/api/peer/poll?${qs()}&since=${S.version}`, { cache: 'no-store' });
        if (r.status === 403 || r.status === 404) {
          // إعادة تسجيل تلقائية (re-hello) عند إعادة تشغيل المستقبل أو المضيف
          $('status').className = 'pill warn'; $('status').textContent = 'جارٍ إعادة التسجيل تلقائياً…';
          try {
            await hello(true);
            $('gone').classList.add('hide');
            render();
            continue;
          } catch (e) {
            S.failCount += 1;
            if (S.failCount >= 3) {
              S.active = false;
              $('status').className = 'pill bad'; $('status').textContent = 'انتهت الجلسة';
              $('gone-txt').textContent = 'أُنهيت الجلسة أو أُغلق الخادم من الحاسوب الآخر.'; $('gone').classList.remove('hide'); return;
            }
            await new Promise(res => setTimeout(res, 1500));
            continue;
          }
        }
        if (!r.ok) {
          await new Promise(res => setTimeout(res, 1200));
          continue;
        }
        const v = await r.json();
        S.failCount = 0;
        if (S.hostId && v.host_id && String(v.host_id) !== S.hostId) {
          // تغيّر معرف المضيف (تمت إعادة تشغيله) -> إعادة تسجيل تلقائية
          await hello(true);
          render();
          continue;
        }
        S.hostId = String(v.host_id || S.hostId || '');
        S.version = v.version; S.status = v.status; S.direction = v.direction;
        S.offers = v.offers || []; S.host = v.host_name || S.host;
        if (v.ports && v.ports.length) S.ports = v.ports;
        S.invite = v.invite || null;
        if (S.status === 'closed') {
          S.active = false;
          $('status').className = 'pill bad'; $('status').textContent = 'انتهت الجلسة';
          $('gone-txt').textContent = 'أُنهيت الجلسة من الحاسوب الآخر. اضغط إعادة الاتصال للمتابعة.'; $('gone').classList.remove('hide'); return;
        }
        if (S.invite && !S.seen.has(S.invite.id)) {
          S.seen.add(S.invite.id);
          if (typeof Notification !== 'undefined' && Notification.permission === 'granted') {
            new Notification('دعوة مشاركة ملفات', { body: `${S.host} يدعوك للمشاركة` });
          }
        }
        render();
      } catch (e) {
        $('status').className = 'pill warn'; $('status').textContent = 'جارٍ إعادة الاتصال…';
        await new Promise(res => setTimeout(res, 1500));
      }
    }
  }

  function render() {
    $('who').textContent = `متصل بـ ${S.host} • عدد مسارات النقل المتاحة: ${Math.min(32, (S.ports.length || 1) * 6)}`;
    const stMap = {
      waiting: ['', 'متصل — بانتظار دعوة من الحاسوب'],
      invited: ['warn', 'لديك دعوة مشاركة'],
      accepted: ['ok', 'تم قبول المشاركة'],
      session: ['ok', S.direction === 'send' ? 'وضع الإرسال: تستقبل ملفات' : 'وضع المشاركة: أدرج ملفاتك'],
      closed: ['bad', 'انتهت الجلسة']
    };
    const [cls, txt] = stMap[S.status] || ['', 'جارٍ الاتصال'];
    $('status').className = 'pill ' + cls; $('status').textContent = txt;

    $('invite').classList.toggle('hide', !S.invite);
    if (S.invite) $('inv-txt').textContent = `${S.host} يرسل لك دعوة لمشاركة الملفات. هل توافق؟`;
    $('wait-mode').classList.toggle('hide', S.status !== 'accepted');
    $('send-card').classList.toggle('hide', !(S.status === 'session' && S.direction === 'send') && S.dl.size === 0);
    $('recv-card').classList.toggle('hide', !(S.status === 'session' && S.direction === 'receive') && S.ul.size === 0);
    renderOffers(); renderUploads();
  }

  function renderOffers() {
    const rows = [];
    for (const o of S.offers) {
      const d = S.dl.get(o.id);
      if (d) {
        const pct = d.size ? Math.min(100, Math.round(d.got / d.size * 100)) : 0;
        rows.push(`<div class="item"><strong>${esc(d.name)}</strong><div class="muted">${fmt(d.got)} من ${fmt(d.size)} • ${esc(d.modeLabel || '')} • ${d.state === 'done' ? '✓ اكتمل التنزيل' : (d.state === 'error' ? d.err : pct + '%')}</div><div class="bar"><div style="width:${pct}%"></div></div></div>`);
      } else {
        rows.push(`<div class="item" style="display:flex;justify-content:space-between;align-items:center;gap:8px;"><div><strong>${esc(o.name)}</strong><div class="muted">${fmt(o.size)}</div></div><button class="btn b-blue" data-dl="${esc(o.id)}">⬇️ تنزيل</button></div>`);
      }
    }
    $('offers').innerHTML = rows.join('');
    $('offers-empty').classList.toggle('hide', rows.length > 0);
  }

  function renderUploads() {
    $('uploads').innerHTML = Array.from(S.ul.values()).map(d => {
      const pct = d.size ? Math.min(100, Math.round(d.got / d.size * 100)) : 0;
      return `<div class="item"><strong>${esc(d.name)}</strong><div class="muted">${fmt(d.got)} من ${fmt(d.size)} • ${d.state === 'done' ? '✓ تم الإرسال' : (d.state === 'error' ? d.err : pct + '%')}</div><div class="bar"><div style="width:${pct}%"></div></div></div>`;
    }).join('');
  }

  async function downloadOffer(offer) {
    const d = { id: offer.id, name: offer.name, size: offer.size, got: 0, state: 'running', err: '' };
    S.dl.set(offer.id, d); renderOffers();
    try {
      d.modeLabel = S.helperOk ? `الطريقة السريعة (${S.helperMode})` : 'الطريقة البديلة (المتصفح)';
      renderOffers();
      if (S.helperOk) {
        const hUrl = `${location.origin}/api/peer/file?transfer_id=${enc(d.id)}&${qs()}`;
        const payload = { url: hUrl, name: d.name, size: d.size, ports: S.healthyPorts, streams: 32 };
        let helperRes = null;
        if (S.extBridge) {
          helperRes = await extRequest({ type: 'QRLT_HELPER_DOWNLOAD', payload }, 300000);
        }
        if (!helperRes || !helperRes.ok) {
          try {
            const hr = await fetch(`http://127.0.0.1:${HELPER_PORT}/download`, {
              method: 'POST',
              headers: { 'Content-Type': 'application/json' },
              body: JSON.stringify(payload),
            });
            if (hr.ok) helperRes = await hr.json().catch(() => null);
          } catch (e) {}
        }
        if (helperRes && helperRes.ok) {
          const m = (helperRes.data && helperRes.data.metrics) || helperRes.metrics || {};
          d.modeLabel = `✓ الطريقة السريعة (${m.peak_concurrent || '?'} اتصال متزامن فعلي)`;
          d.state = 'done'; d.got = d.size;
          postJSON('/api/peer/offer_done', { peer_id: S.peerId, secret: S.secret, transfer_id: d.id }).catch(() => {});
          renderOffers(); return;
        }
        S.helperOk = false;
        S.helperMode = 'browser_fallback';
        updateModePill();
        d.modeLabel = 'تحوّل تلقائياً إلى الطريقة البديلة (المتصفح)';
        renderOffers();
      }
      const CH = S.chunk, total = d.size, n = Math.max(1, Math.ceil(total / CH));
      const parts = new Array(n);
      const idxs = Array.from({ length: n }, (_, i) => i);
      await runPool(idxs, async (i) => {
        const start = i * CH, end = Math.min(total, start + CH) - 1;
        const suffix = `/api/peer/file?transfer_id=${enc(d.id)}&${qs()}`;
        let okRes = null, lastErr = null;
        const bases = [pickBase(i), location.origin];
        for (let attempt = 0; attempt < 4 && !okRes; attempt++) {
          const base = bases[Math.min(attempt, bases.length - 1)];
          try {
            const r = await fetch(base + suffix, { headers: { Range: `bytes=${start}-${end}` }, cache: 'no-store' });
            if (r.status === 206) okRes = r;
            else lastErr = new Error('HTTP ' + r.status);
          } catch (err) { lastErr = err; }
          if (!okRes) await new Promise(res => setTimeout(res, 250 * (attempt + 1)));
        }
        if (!okRes) throw (lastErr || new Error('download_failed'));
        parts[i] = await okRes.blob();
        d.got += (end - start + 1);
        renderOffers();
      });
      const u = URL.createObjectURL(new Blob(parts, { type: 'application/octet-stream' }));
      const a = document.createElement('a'); a.href = u; a.download = d.name; document.body.appendChild(a); a.click(); a.remove();
      setTimeout(() => URL.revokeObjectURL(u), 60000);
      d.state = 'done'; d.got = d.size;
      postJSON('/api/peer/offer_done', { peer_id: S.peerId, secret: S.secret, transfer_id: d.id }).catch(() => {});
    } catch (e) { d.state = 'error'; d.err = 'فشل التنزيل'; }
    renderOffers();
  }

  async function uploadFile(file) {
    const id = 'u' + Date.now() + Math.random().toString(36).slice(2, 6);
    const d = { id, name: file.name, size: file.size, got: 0, state: 'running', err: '' };
    S.ul.set(id, d); renderUploads();
    try {
      const st = await postJSON('/api/peer/transfer/start', { peer_id: S.peerId, secret: S.secret, name: file.name, size: file.size });
      if (st.status !== 200 || !st.data.ok) throw new Error(st.data.error || 'start_failed');
      const tid = st.data.transfer_id, total = st.data.total, CH = st.data.chunk || S.chunk;
      const idxs = Array.from({ length: total }, (_, i) => i);
      await runPool(idxs, async (i) => {
        const part = file.slice(i * CH, Math.min(file.size, (i + 1) * CH));
        const suffix = `/api/peer/chunk?transfer_id=${enc(tid)}&index=${i}&${qs()}`;
        let ok = false, lastErr = null;
        const bases = [pickBase(i), location.origin];
        for (let attempt = 0; attempt < 4 && !ok; attempt++) {
          const base = bases[Math.min(attempt, bases.length - 1)];
          try {
            const r = await fetch(base + suffix, { method: 'PUT', body: part, cache: 'no-store' });
            if (r.status === 200) ok = true;
            else lastErr = new Error('HTTP ' + r.status);
          } catch (err) { lastErr = err; }
          if (!ok) await new Promise(res => setTimeout(res, 250 * (attempt + 1)));
        }
        if (!ok) throw (lastErr || new Error('upload_failed'));
        d.got += part.size; renderUploads();
      });
      const fin = await postJSON('/api/peer/transfer/finish', { peer_id: S.peerId, secret: S.secret, transfer_id: tid });
      if (fin.status !== 200) throw new Error('finish_failed');
      d.state = 'done'; d.got = file.size;
    } catch (e) { d.state = 'error'; d.err = 'فشل الرفع'; }
    renderUploads();
  }

  async function respond(allow) {
    if (!S.invite) return;
    const inv = S.invite;
    await postJSON('/api/peer/respond', { peer_id: S.peerId, secret: S.secret, invite_id: inv.id, allow });
    S.invite = null;
    S.status = allow ? 'accepted' : 'waiting';
    render();
  }

  $('btn-yes').onclick = () => respond(true);
  $('btn-no').onclick = () => respond(false);
  $('btn-pick').onclick = () => $('file-in').click();
  $('file-in').onchange = (e) => { Array.from(e.target.files || []).forEach(uploadFile); e.target.value = ''; };
  $('offers').onclick = (e) => {
    const b = e.target.closest('[data-dl]');
    if (!b) return;
    const offer = S.offers.find(o => o.id === b.dataset.dl);
    if (offer) downloadOffer(offer);
  };
  const rd = $('btn-rediag'); if (rd) rd.onclick = runDiagnostics;
  $('btn-again').onclick = connect;
  connect();
})();
</script>
</body>
</html>
"""


# ==============================================================================
# مساعدات الحفظ في مجلد التنزيلات
# ==============================================================================
def get_downloads_dir():
    if os.name == "nt":
        try:
            class _GUID(ctypes.Structure):
                _fields_ = [("Data1", ctypes.c_uint32), ("Data2", ctypes.c_uint16),
                            ("Data3", ctypes.c_uint16), ("Data4", ctypes.c_uint8 * 8)]
            guid = _GUID(0x374DE290, 0x123F, 0x4565,
                         (ctypes.c_uint8 * 8)(0x91, 0x64, 0x39, 0xC4, 0x92, 0x5E, 0x46, 0x7B))
            shell32, ole32 = ctypes.windll.shell32, ctypes.windll.ole32
            shell32.SHGetKnownFolderPath.argtypes = [ctypes.c_void_p, ctypes.c_uint32, ctypes.c_void_p, ctypes.POINTER(ctypes.c_void_p)]
            shell32.SHGetKnownFolderPath.restype = ctypes.c_long
            ole32.CoTaskMemFree.argtypes = [ctypes.c_void_p]
            out = ctypes.c_void_p()
            if shell32.SHGetKnownFolderPath(ctypes.byref(guid), 0, None, ctypes.byref(out)) == 0 and out.value:
                path = ctypes.wstring_at(out.value)
                ole32.CoTaskMemFree(out)
                if os.path.isdir(path):
                    return path
        except Exception:
            pass
    if sys.platform.startswith("linux") and shutil.which("xdg-user-dir"):
        try:
            raw = subprocess.run(["xdg-user-dir", "DOWNLOAD"], capture_output=True, timeout=3).stdout
            p = raw.decode("utf-8", "ignore").strip()
            if p and os.path.isdir(p):
                return p
        except Exception:
            pass
    return os.path.join(os.path.expanduser("~"), "Downloads")


def sanitize_name(name):
    return "".join("_" if (c in '<>:"/\\|?*' or ord(c) < 32) else c for c in name).strip(" .") or "file"


def _is_safe_id(value):
    s = str(value or "")
    if not s or len(s) > 128:
        return False
    if ".." in s or "/" in s or "\\" in s or "\x00" in s:
        return False
    return all(ch.isalnum() or ch in ("_", "-") for ch in s)


def _is_safe_child_path(base_dir, target_path):
    if not base_dir or not target_path:
        return False
    try:
        base_real = os.path.realpath(base_dir)
        target_real = os.path.realpath(target_path)
        return os.path.commonpath([base_real, target_real]) == base_real and target_real != base_real
    except (OSError, ValueError):
        return False


def wrap_light_zip(src_path, orig_name, enabled=None):
    """يضغط الملف بصيغة ZIP خفيفة فقط عند تفعيل الخيار صراحةً (معطّل افتراضياً لحماية الملفات الأصلية والسرعة)."""
    if enabled is None:
        with STATE_LOCK:
            enabled = bool(STATE.get("auto_zip", False))
    if not enabled or orig_name.lower().endswith(".zip"):
        return src_path, orig_name, os.path.getsize(src_path)
    zip_name = f"{orig_name}.zip"
    zip_path = src_path + ".zip"
    try:
        zip_kwargs = {"compression": zipfile.ZIP_DEFLATED}
        if sys.version_info >= (3, 7):
            zip_kwargs["compresslevel"] = 1
        with zipfile.ZipFile(zip_path, "w", **zip_kwargs) as zf:
            zf.write(src_path, arcname=orig_name)
        try:
            os.remove(src_path)
        except OSError:
            pass
        return zip_path, zip_name, os.path.getsize(zip_path)
    except Exception:
        try:
            if os.path.exists(zip_path):
                os.remove(zip_path)
        except OSError:
            pass
        return src_path, orig_name, os.path.getsize(src_path)


def copy_to_downloads(src, name):
    folder = get_downloads_dir()
    os.makedirs(folder, exist_ok=True)
    base, ext = os.path.splitext(name)
    n = 0
    while True:
        dest = os.path.join(folder, name if n == 0 else f"{base} ({n}){ext}")
        try:
            fout = open(dest, "xb")
        except FileExistsError:
            n += 1
            continue
        try:
            with fout, open(src, "rb") as fin:
                shutil.copyfileobj(fin, fout, 1024 * 1024)
        except Exception:
            try:
                os.remove(dest)
            except OSError:
                pass
            raise
        return dest


# ==============================================================================
# منطق الجلسات والدعوات والنقل المقسّم إلى قطع
# ==============================================================================
class Cancelled(Exception):
    pass


def new_transfer(role, **fields):
    t = {"id": new_id("tr"), "role": role, "peer_id": "", "peer_name": "", "dir": "", "name": "",
         "size": 0, "state": "ready", "path": "", "part": "", "temp": [], "total": 0, "done": set(),
         "bytes": 0, "flow": 0, "samples": collections.deque(maxlen=512),
         "started": time.time(), "updated": time.time(), "error": ""}
    t.update(fields)
    return t


def add_flow_locked(t, n):
    now = time.time()
    t["flow"] += n
    t["updated"] = now
    t["samples"].append((now, t["flow"]))


def transfer_row(t, now):
    recent = [s for s in t["samples"] if now - s[0] <= SPEED_WINDOW]
    speed = 0.0
    if len(recent) >= 2 and (recent[-1][0] - recent[0][0]) > 0.2:
        speed = max(0.0, (recent[-1][1] - recent[0][1]) / (recent[-1][0] - recent[0][0]))
    rem = max(0, t["size"] - t["bytes"])
    eta = (rem / speed) if (speed > 0 and rem > 0) else None
    return {"id": t["id"], "role": t["role"], "peer_name": t["peer_name"], "dir": t["dir"],
            "name": t["name"], "size": t["size"], "bytes": min(t["bytes"], t["size"]),
            "state": t["state"], "speed": speed, "eta": eta, "error": t["error"]}


def cancel_transfer_locked(t, error="أُلغي النقل"):
    if t["state"] in ("done", "cancelled"):
        return
    t["state"] = "cancelled"
    t["error"] = error
    t["updated"] = time.time()
    for path in t["temp"]:
        try:
            os.remove(path)
        except OSError:
            pass
    part_path = t.get("part") or ""
    if part_path:
        base_name = os.path.basename(part_path)
        parent_dir = os.path.dirname(part_path)
        if os.path.isdir(parent_dir):
            try:
                for entry in os.listdir(parent_dir):
                    if entry.startswith(base_name + ".") and entry.endswith(".tmp"):
                        try:
                            os.remove(os.path.join(parent_dir, entry))
                        except OSError:
                            pass
            except OSError:
                pass
    t["temp"] = []


def bump_peer_locked(p):
    p["version"] += 1
    STATE_COND.notify_all()


def authorized_peer_locked(pid, secret):
    p = STATE["peers"].get(pid)
    if p is None or not same_secret(p["secret"], secret):
        return None
    p["last_seen"] = time.time()
    return p


def expire_invites_locked(now):
    for p in STATE["peers"].values():
        inv = p["invite"]
        if inv and now - inv["ts"] > INVITE_TTL:
            p["invite"] = None
            if p["status"] == "invited":
                p["status"] = "waiting"
            bump_peer_locked(p)


def drop_peer_locked(pid):
    for tid, t in list(STATE["transfers"].items()):
        if t["peer_id"] == pid:
            cancel_transfer_locked(t, "انقطعت الجلسة")
            STATE["transfers"].pop(tid, None)
    STATE["peers"].pop(pid, None)
    STATE_COND.notify_all()


def prune_peers_locked(now):
    for pid, p in list(STATE["peers"].items()):
        limit = 60 if p["status"] == "closed" else (120 if p["status"] in ("waiting", "invited") else PEER_TTL)
        if now - p["last_seen"] > limit:
            drop_peer_locked(pid)


def prune_transfers_locked(now):
    for tid, t in list(STATE["transfers"].items()):
        if t["state"] in ("done", "cancelled", "error") and now - t["updated"] > 1800:
            STATE["transfers"].pop(tid, None)


def peer_view_locked(p):
    offers = [{"id": t["id"], "name": t["name"], "size": t["size"]}
              for t in STATE["transfers"].values()
              if t["role"] == "host" and t["peer_id"] == p["id"] and t["dir"] == "to_peer" and t["state"] == "ready"]
    inv = p["invite"]
    return {"ok": True, "version": p["version"], "status": p["status"], "direction": p["direction"],
            "host_name": DISPLAY_HOST, "host_id": SELF_ID, "ports": ALL_NET_PORTS,
            "invite": ({"id": inv["id"]} if inv else None), "offers": offers}


def _reuse_peer_locked(existing, ip, name, username, is_comp, kind, client_id, now):
    existing["ip"] = ip
    existing["name"] = name
    existing["username"] = username
    existing["is_computer"] = is_comp
    existing["kind"] = kind
    if client_id:
        existing["client_id"] = client_id
    existing["last_seen"] = now
    if existing["status"] == "closed":
        existing["status"] = "waiting"
        existing["direction"] = None
        existing["invite"] = None
    bump_peer_locked(existing)
    return {"ok": True, "peer_id": existing["id"], "secret": existing["secret"],
            "host_name": DISPLAY_HOST, "host_id": SELF_ID, "chunk": CHUNK,
            "ports": ALL_NET_PORTS, "version": existing["version"], "reused": True}


def _evict_peer_slot_locked():
    """يفرّغ خانة من MAX_PEERS بإزالة الجلسات المغلقة ثم الأقدم في وضع waiting."""
    closed = sorted((p for p in STATE["peers"].values() if p["status"] == "closed"), key=lambda x: x["last_seen"])
    if closed:
        drop_peer_locked(closed[0]["id"])
        return True
    waiting = sorted((p for p in STATE["peers"].values() if p["status"] == "waiting"), key=lambda x: x["last_seen"])
    if waiting:
        drop_peer_locked(waiting[0]["id"])
        return True
    return False


def peer_hello(body, ip):
    kind = "app" if body.get("kind") == "app" else "browser"
    name = re.sub(r"\s+", " ", str(body.get("name") or "")).strip()[:40] or f"PC-{ip.split('.')[-1]}"
    username = re.sub(r"\s+", " ", str(body.get("username") or "")).strip()[:40]
    client_id = str(body.get("client_id") or "").strip()[:80]
    prev_pid = str(body.get("peer_id") or "").strip()
    prev_secret = str(body.get("secret") or "").strip()
    is_comp = bool(body.get("is_computer", True))
    now = time.time()
    with STATE_LOCK:
        if not STATE["server_enabled"]:
            return None, "server_off"
        prune_peers_locked(now)
        if prev_pid and prev_secret:
            existing = STATE["peers"].get(prev_pid)
            if existing is not None and same_secret(existing["secret"], prev_secret):
                return _reuse_peer_locked(existing, ip, name, username, is_comp, kind, client_id, now), None
        if client_id:
            for existing in list(STATE["peers"].values()):
                if existing.get("client_id") == client_id and existing["kind"] == kind:
                    return _reuse_peer_locked(existing, ip, name, username, is_comp, kind, client_id, now), None
        while len(STATE["peers"]) >= MAX_PEERS:
            if not _evict_peer_slot_locked():
                return None, "too_many"
        pid = new_id("peer")
        secret = secrets.token_hex(16)
        STATE["peers"][pid] = {
            "id": pid, "secret": secret, "client_id": client_id, "kind": kind, "name": name, "username": username,
            "is_computer": is_comp, "ip": ip, "status": "waiting", "direction": None,
            "invite": None, "version": 1, "last_seen": now, "created": now,
        }
        STATE_COND.notify_all()
    return {"ok": True, "peer_id": pid, "secret": secret, "host_name": DISPLAY_HOST,
            "host_id": SELF_ID, "chunk": CHUNK, "ports": ALL_NET_PORTS, "version": 1}, None


def peer_poll(pid, secret, since):
    deadline = time.time() + POLL_WAIT
    with STATE_COND:
        p = authorized_peer_locked(pid, secret)
        if p is None:
            return None
        while STATE["server_enabled"] and not SHUTDOWN_EVENT.is_set() and p["version"] == since and STATE["peers"].get(pid) is p:
            now = time.time()
            if now >= deadline:
                break
            expire_invites_locked(now)
            if p["version"] != since:
                break
            p["last_seen"] = now
            STATE_COND.wait(timeout=min(1.0, max(0.05, deadline - now)))
        if SHUTDOWN_EVENT.is_set() or not STATE["server_enabled"] or STATE["peers"].get(pid) is not p:
            return None
        p["last_seen"] = time.time()
        expire_invites_locked(p["last_seen"])
        return peer_view_locked(p)


def peer_respond(pid, secret, invite_id, allow):
    with STATE_LOCK:
        p = authorized_peer_locked(pid, secret)
        if p is None:
            return 403
        inv = p["invite"]
        if not inv or inv["id"] != invite_id or time.time() - inv["ts"] > INVITE_TTL:
            return 409
        p["invite"] = None
        if allow and STATE["server_enabled"] and p["status"] != "closed":
            p["status"] = "accepted"
            p["direction"] = None
        else:
            p["status"] = "waiting"
            p["direction"] = None
        bump_peer_locked(p)
        return 200


def peer_bye(pid, secret):
    with STATE_LOCK:
        if authorized_peer_locked(pid, secret) is None:
            return False
        drop_peer_locked(pid)
        return True


def host_invite(pid):
    with STATE_LOCK:
        p = STATE["peers"].get(pid)
        if p is None:
            return "not_found"
        if p["status"] != "waiting":
            return "busy"
        p["invite"] = {"id": new_id("inv"), "ts": time.time()}
        p["status"] = "invited"
        bump_peer_locked(p)
    return ""


def host_set_direction(pid, direction):
    if direction not in ("send", "receive"):
        return "bad_direction"
    with STATE_LOCK:
        p = STATE["peers"].get(pid)
        if p is None:
            return "not_found"
        if p["status"] not in ("accepted", "session"):
            return "not_accepted"
        p["status"] = "session"
        p["direction"] = direction
        bump_peer_locked(p)
    return ""


def host_cancel_invite(pid):
    with STATE_LOCK:
        p = STATE["peers"].get(pid)
        if p is None or p["invite"] is None:
            return False
        p["invite"] = None
        p["status"] = "waiting"
        bump_peer_locked(p)
        return True


def host_disconnect(pid):
    with STATE_LOCK:
        p = STATE["peers"].get(pid)
        if p is None:
            return False
        for tid, t in list(STATE["transfers"].items()):
            if t["peer_id"] == pid:
                cancel_transfer_locked(t, "أنهى الحاسوب الجلسة")
                STATE["transfers"].pop(tid, None)
        p["status"] = "closed"
        p["direction"] = None
        p["invite"] = None
        bump_peer_locked(p)
        return True


def host_register_offer(pid, staged_path, name, size):
    with STATE_LOCK:
        p = STATE["peers"].get(pid)
        if p is None or p["status"] != "session" or p["direction"] != "send":
            return "", "not_in_session"
        t = new_transfer("host", peer_id=pid, peer_name=p["name"], dir="to_peer", name=name, size=size,
                         state="ready", path=staged_path, temp=[staged_path],
                         total=(size + CHUNK - 1) // CHUNK)
        STATE["transfers"][t["id"]] = t
        bump_peer_locked(p)
        return t["id"], ""


def host_offer_done(pid, secret, tid):
    staged = ""
    with STATE_LOCK:
        if authorized_peer_locked(pid, secret) is None:
            return 403
        t = STATE["transfers"].get(tid)
        if t is None or t["peer_id"] != pid or t["dir"] != "to_peer":
            return 404
        if t["state"] == "ready":
            t["state"], t["bytes"], t["updated"] = "done", t["size"], time.time()
            staged, t["temp"] = t["path"], []
            STATE["history"].insert(0, {"direction": "pc_out", "name": t["name"], "size": t["size"],
                                        "time": datetime.now().strftime("%H:%M")})
            STATE_COND.notify_all()
    if staged:
        try:
            os.remove(staged)
        except OSError:
            pass
    return 200


def start_incoming(pid, secret, name, size):
    if size < 0 or size > (1 << 40):
        return None, "bad_size"
    with STATE_LOCK:
        p = authorized_peer_locked(pid, secret)
        if p is None:
            return None, "forbidden"
        if p["status"] != "session" or p["direction"] != "receive":
            return None, "not_in_session"
        ok_space, _ = check_disk_space(PARTS_DIR, size)
        if not ok_space:
            return None, "no_space"
        clean = sanitize_name(name)
        t = new_transfer("host", peer_id=pid, peer_name=p["name"], dir="from_peer", name=clean, size=size,
                         state="receiving", total=(size + CHUNK - 1) // CHUNK)
        t["part"] = os.path.join(PARTS_DIR, t["id"] + ".part")
        t["temp"] = [t["part"]]
        STATE["transfers"][t["id"]] = t
    try:
        with open(t["part"], "wb") as fp:
            fp.truncate(size)
    except OSError as exc:
        with STATE_LOCK:
            cancel_transfer_locked(t, str(exc))
        return None, "disk"
    return {"ok": True, "transfer_id": t["id"], "chunk": CHUNK, "total": t["total"]}, ""


def store_chunk(pid, secret, tid, index, length, rfile, expected_sha256=""):
    with STATE_LOCK:
        p = authorized_peer_locked(pid, secret)
        if p is None:
            return 403
        t = STATE["transfers"].get(tid)
        if t is None or t["peer_id"] != pid or t["dir"] != "from_peer" or t["state"] != "receiving":
            return 404
        if not (0 <= index < t["total"]) or length != min(CHUNK, t["size"] - index * CHUNK):
            return 400
        part = t["part"]
    tmp_path = f"{part}.chunk_{index}_{secrets.token_hex(4)}.tmp"
    expected_sha = str(expected_sha256 or "").strip().lower()
    hasher = hashlib.sha256()
    try:
        with open(tmp_path, "wb") as tf:
            rem = length
            while rem > 0:
                buf = rfile.read(min(1 << 20, rem))
                if not buf:
                    raise IOError("short body")
                tf.write(buf)
                hasher.update(buf)
                rem -= len(buf)
                with STATE_LOCK:
                    add_flow_locked(t, len(buf))
            tf.flush()
        if expected_sha and hasher.hexdigest().lower() != expected_sha:
            return 422
        with open(tmp_path, "rb") as tf, open(part, "r+b") as fp:
            fp.seek(index * CHUNK)
            while True:
                buf = tf.read(1 << 20)
                if not buf:
                    break
                fp.write(buf)
            fp.flush()
    except Exception:
        return 500
    finally:
        try:
            if os.path.exists(tmp_path):
                os.remove(tmp_path)
        except OSError:
            pass
    with STATE_LOCK:
        if index not in t["done"]:
            t["done"].add(index)
            t["bytes"] += length
        t["updated"] = time.time()
    return 200


def finish_incoming(pid, secret, tid):
    with STATE_LOCK:
        p = authorized_peer_locked(pid, secret)
        t = STATE["transfers"].get(tid)
        if p is None or t is None or t["peer_id"] != pid or t["dir"] != "from_peer":
            return 403, {"ok": False, "error": "forbidden"}
        if t["state"] == "done":
            return 200, {"ok": True}
        if t["state"] != "receiving":
            return 409, {"ok": False, "error": "transfer_not_active"}
        missing = [i for i in range(t["total"]) if i not in t["done"]]
        if missing:
            return 409, {"ok": False, "missing": missing[:256]}
        part, name, size, sender = t["part"], t["name"], t["size"], t["peer_name"]
    fid = new_id("f")
    final = os.path.join(RECEIVED_DIR, f"{fid}_{name}")
    last_replace_err = None
    for _att in range(4):
        try:
            os.replace(part, final)
            last_replace_err = None
            break
        except OSError as exc:
            last_replace_err = exc
            time.sleep(0.15 * (_att + 1))
    if last_replace_err is not None:
        _log_diag(f"os.replace failed for {name}: {last_replace_err}")
        return 500, {"ok": False, "error": "file_locked"}
    stamp = datetime.now().strftime("%H:%M")
    with STATE_LOCK:
        t["state"], t["path"], t["temp"], t["bytes"], t["updated"] = "done", final, [], size, time.time()
        STATE["received"].insert(0, {"id": fid, "name": name, "size": size, "time": stamp, "path": final, "from": sender})
        STATE["history"].insert(0, {"direction": "pc_in", "name": name, "size": size, "time": stamp})
    return 200, {"ok": True}


def transfer_status(pid, secret, tid):
    with STATE_LOCK:
        p = authorized_peer_locked(pid, secret)
        if p is None:
            return 403, {"ok": False}
        t = STATE["transfers"].get(tid)
        if t is None or t["peer_id"] != pid:
            return 404, {"ok": False}
        return 200, {"ok": True, "state": t["state"], "total": t["total"], "size": t["size"], "done": sorted(t["done"])}


def parse_range(header, size):
    if not header:
        return None
    m = re.fullmatch(r"\s*bytes=(\d*)-(\d*)\s*", header)
    if not m or (m.group(1) == "" and m.group(2) == ""):
        raise ValueError("bad range")
    if m.group(1) == "":
        n = int(m.group(2))
        if n == 0 or size == 0:
            raise ValueError("bad range")
        return max(0, size - n), size - 1
    start = int(m.group(1))
    end = min(int(m.group(2)) if m.group(2) else size - 1, size - 1)
    if start > end:
        raise ValueError("bad range")
    return start, end


def serve_peer_file(handler, qs):
    pid = (qs.get("peer_id") or [""])[0]
    secret = (qs.get("secret") or [""])[0]
    tid = (qs.get("transfer_id") or [""])[0]
    with STATE_LOCK:
        p = authorized_peer_locked(pid, secret)
        if p is None:
            return handler.send_error_json(403, "forbidden")
        t = STATE["transfers"].get(tid)
        if t is None or t["peer_id"] != pid or t["dir"] != "to_peer" or t["state"] != "ready":
            return handler.send_error_json(404, "gone")
        path, size, name = t["path"], t["size"], t["name"]
    if not _is_safe_child_path(OUT_DIR, path) or not os.path.isfile(path):
        return handler.send_error_json(404, "gone")
    try:
        rng = parse_range(handler.headers.get("Range"), size)
    except ValueError:
        handler.send_response(416)
        handler.send_header("Content-Range", f"bytes */{size}")
        handler.send_header("Content-Length", "0")
        handler.end_headers()
        return
    start, end = rng if rng else (0, size - 1)
    code = 206 if rng else 200
    length = max(0, end - start + 1)
    handler.send_response(code)
    handler.send_header("Content-Type", "application/octet-stream")
    handler.send_header("Content-Disposition", f"attachment; filename*=UTF-8''{urllib.parse.quote(name)}")
    handler.send_header("Accept-Ranges", "bytes")
    handler.send_header("Content-Length", str(length))
    if code == 206:
        handler.send_header("Content-Range", f"bytes {start}-{end}/{size}")
    if 0 < length <= CHUNK:
        try:
            h_chunk = hashlib.sha256()
            with open(path, "rb") as hfp:
                hfp.seek(start)
                hrem = length
                while hrem > 0:
                    hbuf = hfp.read(min(1 << 20, hrem))
                    if not hbuf:
                        break
                    h_chunk.update(hbuf)
                    hrem -= len(hbuf)
            handler.send_header("X-Chunk-SHA256", h_chunk.hexdigest())
        except OSError:
            pass
    handler.send_header("Cache-Control", "no-store")
    handler.end_headers()
    try:
        with open(path, "rb") as fp:
            fp.seek(start)
            rem = length
            while rem > 0:
                buf = fp.read(min(1 << 20, rem))
                if not buf:
                    break
                handler.wfile.write(buf)
                rem -= len(buf)
                with STATE_LOCK:
                    add_flow_locked(t, len(buf))
                    t["bytes"] = min(size, t["flow"])
    except (OSError, ValueError):
        return


# ==============================================================================
# عميل برنامج-إلى-برنامج (32 مساراً متوازياً)
# ==============================================================================
class Joined:
    def __init__(self, ip, port):
        self.ip, self.port = ip, port
        self.host_name = ""
        self.host_id = ""
        self.peer_id = ""
        self.secret = ""
        self.version = 0
        self.last_seen = time.time()
        self.status = "connecting"
        self.direction = None
        self.invite = None
        self.offers = []
        self.error = ""
        self.active = True
        self.started_offers = set()

    def addr(self):
        return f"{self.ip}:{self.port}"


CLIENTS = {}  # addr -> Joined (يدعم الاتصال بأكثر من حاسوب بنفس الوقت)


def _first_client_locked():
    for c in CLIENTS.values():
        if c.active:
            return c
    return next(iter(CLIENTS.values()), None)


def client_view_locked():
    c = _first_client_locked()
    if c is None:
        return None
    return {"host_name": c.host_name, "addr": c.addr(), "status": c.status,
            "direction": c.direction, "invite": c.invite, "error": c.error, "active": c.active}


def clients_list_locked():
    return [{"host_name": c.host_name, "addr": c.addr(), "status": c.status,
             "direction": c.direction, "invite": c.invite, "error": c.error, "active": c.active}
            for c in CLIENTS.values()]


def run_chunks(indices, fn, max_retries=MAX_CHUNK_RETRIES):
    errors = []
    if not indices:
        return errors

    def _run_with_retry(i):
        last_exc = None
        for attempt in range(max_retries + 1):
            try:
                fn(i, attempt)
                return
            except TypeError:
                fn(i)
                return
            except Exception as exc:
                last_exc = exc
                if attempt < max_retries:
                    time.sleep(min(2.0, 0.25 * (2 ** attempt)))
        raise last_exc if last_exc is not None else IOError(f"chunk_{i}_failed")

    workers = max(1, min(STREAMS, len(indices)))
    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as pool:
        futs = {pool.submit(_run_with_retry, i): i for i in indices}
        for fut in concurrent.futures.as_completed(futs):
            exc = fut.exception()
            if exc is not None:
                idx = futs[fut]
                errors.append(f"chunk {idx}: {exc}")
    return errors


def download_offer(c, offer):
    t = new_transfer("client", peer_name=c.host_name, dir="down", name=offer["name"], size=offer["size"],
                     state="running", total=(offer["size"] + CHUNK - 1) // CHUNK)
    t["part"] = os.path.join(PARTS_DIR, t["id"] + ".part")
    t["temp"] = [t["part"]]
    with open(t["part"], "wb") as fp:
        fp.truncate(offer["size"])
    with STATE_LOCK:
        STATE["transfers"][t["id"]] = t

    def dl_one(i, attempt=0):
        start = i * CHUNK
        end = min(t["size"], start + CHUNK) - 1
        need = end - start + 1
        port_pool = [p for p in (getattr(c, "ports", None) or [c.port]) if p]
        target_port = port_pool[(i + attempt) % len(port_pool)]
        tmp_path = f"{t['part']}.dl_{i}_{attempt}_{secrets.token_hex(3)}.tmp"
        conn = http.client.HTTPConnection(c.ip, target_port, timeout=HTTP_TIMEOUT)
        hasher = hashlib.sha256()
        try:
            conn.request("GET", f"/api/peer/file?transfer_id={offer['id']}&peer_id={c.peer_id}&secret={c.secret}",
                         headers={"Range": f"bytes={start}-{end}"})
            resp = conn.getresponse()
            if resp.status != 206:
                raise IOError(f"HTTP {resp.status}")
            expected_sha = (resp.getheader("X-Chunk-SHA256") or "").strip().lower()
            got = 0
            with open(tmp_path, "wb") as tf:
                while got < need:
                    buf = resp.read(min(1 << 20, need - got))
                    if not buf:
                        raise IOError("short")
                    tf.write(buf)
                    hasher.update(buf)
                    got += len(buf)
                    with STATE_LOCK:
                        add_flow_locked(t, len(buf))
                tf.flush()
            if expected_sha and hasher.hexdigest().lower() != expected_sha:
                raise IOError("chunk_sha256_mismatch")
            with open(tmp_path, "rb") as tf, open(t["part"], "r+b") as fp:
                fp.seek(start)
                while True:
                    buf = tf.read(1 << 20)
                    if not buf:
                        break
                    fp.write(buf)
                fp.flush()
            with STATE_LOCK:
                if i not in t["done"]:
                    t["done"].add(i)
                    t["bytes"] += need
        finally:
            conn.close()
            try:
                if os.path.exists(tmp_path):
                    os.remove(tmp_path)
            except OSError:
                pass

    try:
        errs = run_chunks(list(range(t["total"])), dl_one)
        if errs:
            raise IOError(errs[0])
        saved = copy_to_downloads(t["part"], sanitize_name(t["name"]))
        part_to_remove = t["part"]
        with STATE_LOCK:
            t["state"], t["temp"], t["bytes"], t["path"] = "done", [], t["size"], saved
            STATE["history"].insert(0, {"direction": "pc_in", "name": t["name"], "size": t["size"],
                                        "time": datetime.now().strftime("%H:%M")})
        try:
            if part_to_remove and os.path.exists(part_to_remove):
                os.remove(part_to_remove)
        except OSError as rm_exc:
            _log_diag(f"Could not remove temp part file ({part_to_remove}): {rm_exc}")
        try:
            http_json("POST", c.ip, c.port, "/api/peer/offer_done",
                      body={"peer_id": c.peer_id, "secret": c.secret, "transfer_id": offer["id"]}, timeout=10)
        except Exception as notify_exc:
            _log_diag(f"offer_done notification failed after download completed: {notify_exc}")
    except Exception as exc:
        part_to_remove = t.get("part", "")
        should_remove = False
        with STATE_LOCK:
            if t["state"] != "done":
                t["state"], t["error"], t["temp"] = "error", str(exc), []
                should_remove = True
        if should_remove and part_to_remove:
            try:
                if os.path.exists(part_to_remove):
                    os.remove(part_to_remove)
            except OSError:
                pass


def upload_job(c, t):
    def up_one(i, tid, attempt=0):
        length = min(CHUNK, t["size"] - i * CHUNK)
        port_pool = [p for p in (getattr(c, "ports", None) or [c.port]) if p]
        target_port = port_pool[(i + attempt) % len(port_pool)]
        hasher = hashlib.sha256()
        with open(t["path"], "rb") as hfp:
            hfp.seek(i * CHUNK)
            hrem = length
            while hrem > 0:
                hbuf = hfp.read(min(1 << 20, hrem))
                if not hbuf:
                    raise IOError("short")
                hasher.update(hbuf)
                hrem -= len(hbuf)
        chunk_sha = hasher.hexdigest()
        conn = http.client.HTTPConnection(c.ip, target_port, timeout=HTTP_TIMEOUT)
        try:
            conn.putrequest("PUT", f"/api/peer/chunk?transfer_id={tid}&index={i}&peer_id={c.peer_id}&secret={c.secret}")
            conn.putheader("Content-Length", str(length))
            conn.putheader("X-Chunk-SHA256", chunk_sha)
            conn.endheaders()
            with open(t["path"], "rb") as fp:
                fp.seek(i * CHUNK)
                rem = length
                while rem > 0:
                    buf = fp.read(min(1 << 20, rem))
                    if not buf:
                        raise IOError("short")
                    conn.send(buf)
                    rem -= len(buf)
                    with STATE_LOCK:
                        add_flow_locked(t, len(buf))
            if conn.getresponse().status != 200:
                raise IOError("chunk_failed")
            with STATE_LOCK:
                if i not in t["done"]:
                    t["done"].add(i)
                    t["bytes"] += length
        finally:
            conn.close()

    try:
        code, info = http_json("POST", c.ip, c.port, "/api/peer/transfer/start",
                               body={"peer_id": c.peer_id, "secret": c.secret, "name": t["name"], "size": t["size"]},
                               timeout=HTTP_TIMEOUT)
        if code != 200 or not info.get("ok"):
            raise IOError(info.get("error") or "start_failed")
        tid = info["transfer_id"]
        errs = run_chunks(list(range(int(info["total"]))), lambda i, attempt=0: up_one(i, tid, attempt))
        if errs:
            raise IOError(errs[0])
        code, _ = http_json("POST", c.ip, c.port, "/api/peer/transfer/finish",
                            body={"peer_id": c.peer_id, "secret": c.secret, "transfer_id": tid}, timeout=HTTP_TIMEOUT)
        if code != 200:
            raise IOError("finish_failed")
        path_to_remove = t["path"]
        with STATE_LOCK:
            t["state"], t["temp"], t["bytes"] = "done", [], t["size"]
            STATE["history"].insert(0, {"direction": "pc_out", "name": t["name"], "size": t["size"],
                                        "time": datetime.now().strftime("%H:%M")})
        try:
            if path_to_remove and os.path.exists(path_to_remove):
                os.remove(path_to_remove)
        except OSError as rm_exc:
            _log_diag(f"Could not remove staged upload file ({path_to_remove}): {rm_exc}")
    except Exception as exc:
        path_to_remove = t.get("path", "")
        should_remove = False
        with STATE_LOCK:
            if t["state"] != "done":
                t["state"], t["error"], t["temp"] = "error", str(exc), []
                should_remove = True
        if should_remove and path_to_remove:
            try:
                if os.path.exists(path_to_remove):
                    os.remove(path_to_remove)
            except OSError:
                pass


def _client_rehello(c):
    """إعادة تسجيل تلقائية (re-hello) عند إعادة تشغيل المضيف أو انتهاء صلاحية الهوية."""
    try:
        code, info = http_json("POST", c.ip, c.port, "/api/peer/hello",
                               body={"name": HOST_NAME, "username": USER_NAME, "kind": "app",
                                     "is_computer": True, "client_id": SELF_ID,
                                     "peer_id": c.peer_id, "secret": c.secret},
                               timeout=6)
        if code == 200 and info.get("ok"):
            with STATE_LOCK:
                c.peer_id = info["peer_id"]
                c.secret = info["secret"]
                c.host_name = info.get("host_name", c.ip)
                c.host_id = str(info.get("host_id") or "")
                c.version = 0
                c.status = "waiting"
                c.direction = None
                c.invite = None
                c.last_seen = time.time()
                c.error = ""
            return True
    except Exception:
        pass
    return False


def client_poll_loop(c):
    while True:
        with STATE_LOCK:
            if not c.active:
                return
            peer_id, secret, version, known_host_id = c.peer_id, c.secret, c.version, c.host_id
        try:
            code, view = http_json("GET", c.ip, c.port,
                                   f"/api/peer/poll?peer_id={peer_id}&secret={secret}&since={version}",
                                   timeout=POLL_WAIT + 10)
        except Exception:
            time.sleep(1.5)
            continue
        if code in (403, 404) or not view.get("ok"):
            if _client_rehello(c):
                continue
            time.sleep(2.0)
            continue
        incoming_host_id = str(view.get("host_id") or "")
        if known_host_id and incoming_host_id and incoming_host_id != known_host_id:
            if _client_rehello(c):
                continue
            time.sleep(1.5)
            continue
        offers_to_start = []
        with STATE_LOCK:
            if incoming_host_id:
                c.host_id = incoming_host_id
            c.version = int(view["version"])
            c.status = view["status"]
            c.direction = view["direction"]
            c.offers = list(view.get("offers") or [])
            c.invite = view.get("invite")
            c.last_seen = time.time()
            if c.status == "closed":
                c.active = False
                return
            if c.status == "session" and c.direction == "send":
                for offer in c.offers:
                    oid = offer.get("id")
                    if oid and oid not in c.started_offers:
                        c.started_offers.add(oid)
                        offers_to_start.append(dict(offer))
        for offer in offers_to_start:
            threading.Thread(target=download_offer, args=(c, offer), daemon=True).start()


def join_host(text):
    raw = re.sub(r"^https?://", "", (text or "").strip()).strip("/").split("/")[0]
    m = re.fullmatch(r"([A-Za-z0-9.\-]+)(?::(\d{1,5}))?", raw)
    if not m:
        return "عنوان غير صحيح"
    ip = ip_or_none(m.group(1))
    port = port_or_none(m.group(2) or BASE_PORT)
    if not ip or not port:
        return "عنوان غير صحيح"
    addr = f"{ip}:{port}"
    with STATE_LOCK:
        old = CLIENTS.get(addr)
        if old and old.active and old.status != "closed":
            return ""
    try:
        code, info = http_json("POST", ip, port, "/api/peer/hello",
                               body={"name": HOST_NAME, "username": USER_NAME, "kind": "app",
                                     "is_computer": True, "client_id": SELF_ID}, timeout=6)
    except Exception:
        return "تعذّر الوصول للحاسوب"
    if code != 200 or not info.get("ok"):
        return "رفض الحاسوب الاتصال"
    c = Joined(ip, port)
    c.peer_id, c.secret, c.host_name = info["peer_id"], info["secret"], info.get("host_name", ip)
    c.host_id = str(info.get("host_id") or "")
    c.last_seen = time.time()
    with STATE_LOCK:
        CLIENTS[addr] = c
    threading.Thread(target=client_poll_loop, args=(c,), daemon=True).start()
    return ""


def leave_host(addr=None):
    targets = []
    with STATE_LOCK:
        if addr:
            c = CLIENTS.pop(addr, None)
            if c:
                c.active = False
                targets.append(c)
        else:
            for c in list(CLIENTS.values()):
                c.active = False
                targets.append(c)
            CLIENTS.clear()
    for c in targets:
        try:
            http_json("POST", c.ip, c.port, "/api/peer/bye", body={"peer_id": c.peer_id, "secret": c.secret}, timeout=2)
        except Exception:
            pass


def client_respond(allow, addr=None):
    with STATE_LOCK:
        c = CLIENTS.get(addr) if addr else next((x for x in CLIENTS.values() if x.active and x.invite), None)
        inv = c.invite if c else None
    if not c or not inv:
        return "لا توجد دعوة"
    try:
        code, _ = http_json("POST", c.ip, c.port, "/api/peer/respond",
                            body={"peer_id": c.peer_id, "secret": c.secret, "invite_id": inv["id"], "allow": bool(allow)},
                            timeout=10)
    except Exception:
        return "تعذّر الرد"
    if code == 200:
        with STATE_LOCK:
            c.invite = None
            c.status = "accepted" if allow else "waiting"
        return ""
    return "انتهت الدعوة"


def client_stage_upload(path, name, size, addr=None):
    with STATE_LOCK:
        c = CLIENTS.get(addr) if addr else next(
            (x for x in CLIENTS.values() if x.active and x.status == "session" and x.direction == "receive"), None
        )
        if not c or not c.active or c.status != "session" or c.direction != "receive":
            return "لستَ في جلسة استقبال"
        t = new_transfer("client", peer_name=c.host_name, dir="up", name=name, size=size,
                         state="running", path=path, temp=[path], total=(size + CHUNK - 1) // CHUNK)
        STATE["transfers"][t["id"]] = t
    threading.Thread(target=upload_job, args=(c, t), daemon=True).start()
    return ""


# ==============================================================================
# الخادم الشبكي الحقيقي (Multi-Port Pool + Real Socket Termination)
# ==============================================================================
class ThreadedServer(socketserver.ThreadingMixIn, http.server.HTTPServer):
    daemon_threads = True
    allow_reuse_address = (os.name != "nt")
    block_on_close = False
    request_queue_size = 128


class NetServer:
    """يدير جميع المنافذ (الرئيسي + منافذ التسريع الـ 32 مسار) ويغلقها فعلياً عند الإيقاف."""

    def __init__(self):
        self.lock = threading.Lock()
        self.servers = []
        self.disc_stop = None
        self.disc_thread = None

    def start(self):
        global ACTIVE_PORT, WORKER_PORTS, ALL_NET_PORTS
        with self.lock:
            if self.servers:
                return True
            SHUTDOWN_EVENT.clear()
            refresh_network_state(force=True)
            started = []
            bound_ports = []
            err_parts = []
            for port in list(ALL_NET_PORTS):
                try:
                    srv = ThreadedServer(("0.0.0.0", port), NetHandler)
                    threading.Thread(target=srv.serve_forever, kwargs={"poll_interval": 0.2},
                                     daemon=True, name=f"lan-{port}").start()
                    started.append(srv)
                    bound_ports.append(port)
                except OSError as exc:
                    win_code = getattr(exc, "winerror", None)
                    detail = f"port {port}: {exc}"
                    if win_code == 10013:
                        detail += " (محظور من جدار الحماية أو يحتاج صلاحية)"
                    elif win_code == 10048:
                        detail += " (المنفذ مستخدم بالفعل)"
                    _log_diag(f"NetServer bind failed -> {detail}")
                    err_parts.append(detail)
            if not started:
                alt_candidates = find_free_ports(BASE_PORT + 100, 1 + WORKER_PORT_COUNT, bind_host="0.0.0.0", span=300)
                for port in alt_candidates:
                    try:
                        srv = ThreadedServer(("0.0.0.0", port), NetHandler)
                        threading.Thread(target=srv.serve_forever, kwargs={"poll_interval": 0.2},
                                         daemon=True, name=f"lan-alt-{port}").start()
                        started.append(srv)
                        bound_ports.append(port)
                    except OSError as exc:
                        err_parts.append(f"alt port {port}: {exc}")
                if started:
                    _log_diag(f"NetServer fell back to alternate ports: {bound_ports}")
            if not started:
                err_msg = " | ".join(err_parts) or "unknown_bind_error"
                with STATE_LOCK:
                    STATE["server_enabled"] = False
                    STATE["net_error"] = f"تعذّر فتح المنافذ (تحقق من جدار الحماية في Windows 11 أو إغلاق النسخة السابقة): {err_msg}"
                _log_diag(f"NetServer failed to start any port: {err_msg}")
                return False
            if err_parts:
                _log_diag(f"NetServer started with {len(started)}/{len(ALL_NET_PORTS)} ports; skipped: {' ; '.join(err_parts)}")
            ACTIVE_PORT = bound_ports[0]
            WORKER_PORTS = bound_ports[1:]
            ALL_NET_PORTS = list(bound_ports)
            self.servers = started
            self.disc_stop = threading.Event()
            self.disc_thread = start_discovery(self.disc_stop)
            with STATE_LOCK:
                STATE["server_enabled"] = True
                STATE["net_error"] = ""
                STATE_COND.notify_all()
            return True

    def stop(self):
        """إغلاق حقيقي: يوقف الاكتشاف، يقطع جميع المقابس النشطة فوراً، ويحرر جميع المنافذ."""
        with self.lock:
            SHUTDOWN_EVENT.set()
            with STATE_LOCK:
                STATE["server_enabled"] = False
                STATE["devices"].clear()
                for pid in list(STATE["peers"].keys()):
                    drop_peer_locked(pid)
                STATE_COND.notify_all()

            if self.disc_stop is not None:
                self.disc_stop.set()
            if self.disc_thread is not None:
                self.disc_thread.join(timeout=1.5)
                self.disc_thread = None

            # إغلاق كل اتصال شبكي نشط فوراً وبأمان بدون OSError/ValueError
            with SOCK_LOCK:
                sockets = list(ACTIVE_SOCKETS)
                ACTIVE_SOCKETS.clear()
            for s in sockets:
                _safe_close_socket(s)

            # إغلاق وتحرير جميع خوادم المنافذ
            servers, self.servers = self.servers, []
            for srv in servers:
                try:
                    srv.shutdown()
                    srv.server_close()
                except Exception:
                    pass

            for folder in (OUT_DIR, PARTS_DIR, CLIENT_DIR):
                if not os.path.isdir(folder):
                    continue
                try:
                    entries = list(os.listdir(folder))
                except OSError:
                    continue
                for name in entries:
                    full = os.path.join(folder, name)
                    if os.path.isfile(full) or os.path.islink(full):
                        try:
                            os.remove(full)
                        except OSError:
                            pass
            gc.collect()


def start_discovery(stop_evt):
    sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    try:
        sock.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
        sock.bind(("0.0.0.0", DISCOVERY_PORT))
    except OSError as exc:
        _log_diag(f"UDP discovery bind failed on port {DISCOVERY_PORT}: {exc}")
        sock.close()
        return None
    try:
        mreq = socket.inet_aton(DISCOVERY_MCAST_GROUP) + socket.inet_aton("0.0.0.0")
        sock.setsockopt(socket.IPPROTO_IP, socket.IP_ADD_MEMBERSHIP, mreq)
    except OSError:
        pass
    no_udp_reset(sock)
    sock.settimeout(0.4)

    def loop():
        try:
            while not stop_evt.is_set():
                try:
                    data, addr = sock.recvfrom(512)
                except socket.timeout:
                    continue
                except OSError:
                    if stop_evt.is_set():
                        break
                    time.sleep(0.05)
                    continue
                if data != DISCOVERY_PROBE:
                    continue
                reply = {
                    "app": "qr_local_transfer", "v": 6, "id": SELF_ID,
                    "name": HOST_NAME, "username": USER_NAME, "port": ACTIVE_PORT,
                }
                try:
                    sock.sendto(json.dumps(reply, ensure_ascii=False).encode("utf-8"), addr)
                except OSError:
                    pass
        finally:
            sock.close()

    t = threading.Thread(target=loop, daemon=True, name="discovery")
    t.start()
    return t


NET = NetServer()


def snapshot_state():
    refresh_network_state(force=False)
    now = time.time()
    with STATE_LOCK:
        prune_peers_locked(now)
        expire_invites_locked(now)
        prune_transfers_locked(now)
        pending = [{"id": k, "label": v["label"]} for k, v in STATE["devices"].items() if v["status"] == "pending"]
        peers = [{"id": p["id"], "name": p["name"], "username": p.get("username", ""), "kind": p["kind"],
                  "ip": p["ip"], "status": p["status"], "direction": p["direction"]}
                 for p in STATE["peers"].values()]
        transfers = [transfer_row(t, now) for t in STATE["transfers"].values()]
        transfers.sort(key=lambda r: r["id"], reverse=True)
        return {
            "origin": f"http://{ACTIVE_IP}:{ACTIVE_PORT}",
            "peer_link": f"http://{ACTIVE_IP}:{ACTIVE_PORT}/p",
            "active_ip": ACTIVE_IP,
            "lan_candidates": get_lan_ip_candidates(),
            "downloads": get_downloads_dir(),
            "server_enabled": STATE["server_enabled"],
            "net_error": STATE.get("net_error", ""),
            "active_ports_count": len(NET.servers),
            "active_max_streams": min(STREAMS, len(NET.servers) * 6),
            "mode": STATE["mode"],
            "security": STATE["security"],
            "auto_zip": bool(STATE.get("auto_zip", False)),
            "helper_port": HELPER_PORT,
            "ports": list(ALL_NET_PORTS),
            "pin": STATE["pin"],
            "room": STATE["room"],
            "pending_devices": pending,
            "received": [{"id": f["id"], "name": f["name"], "size": f["size"], "time": f["time"], "from": f.get("from", "")} for f in STATE["received"]],
            "shared": [{k: f[k] for k in ("id", "name", "size", "time")} for f in STATE["shared"]],
            "history": list(STATE["history"]),
            "peers": peers,
            "transfers": transfers,
            "client": client_view_locked(),
            "clients": clients_list_locked(),
        }


# ==============================================================================
# معالجات HTTP
# ==============================================================================
class BaseHandler(http.server.BaseHTTPRequestHandler):
    timeout = HTTP_TIMEOUT
    disable_nagle_algorithm = True
    server_version = "QRLocal/6"
    sys_version = ""

    def log_message(self, format, *args):
        return

    def content_length(self):
        try:
            return max(0, int(self.headers.get("Content-Length", "0") or 0))
        except (TypeError, ValueError):
            return 0

    def drain(self, length):
        rem = min(max(0, int(length or 0)), MAX_DRAIN_BYTES)
        while rem > 0:
            buf = self.rfile.read(min(1 << 20, rem))
            if not buf:
                break
            rem -= len(buf)

    def read_json(self, length):
        if length > MAX_JSON:
            return None
        raw = self.rfile.read(length) if length > 0 else b""
        try:
            d = json.loads(raw.decode("utf-8") or "{}")
            return d if isinstance(d, dict) else {}
        except ValueError:
            return {}

    def copy_body_to(self, dest, length):
        written = 0
        try:
            with open(dest, "wb") as out:
                rem = length
                while rem > 0:
                    buf = self.rfile.read(min(1 << 20, rem))
                    if not buf:
                        break
                    out.write(buf)
                    written += len(buf)
                    rem -= len(buf)
        except OSError:
            written = -1
        if written != length:
            try:
                os.remove(dest)
            except OSError:
                pass
            return None
        return written

    def send_cors(self):
        origin = self.headers.get("Origin", "")
        if origin and is_allowed_cors_origin(origin):
            self.send_header("Access-Control-Allow-Origin", origin)
            self.send_header("Vary", "Origin")
            if self.headers.get("Access-Control-Request-Private-Network", "").lower() == "true":
                self.send_header("Access-Control-Allow-Private-Network", "true")
        elif not origin:
            self.send_header("Access-Control-Allow-Origin", f"http://{ACTIVE_IP}:{ACTIVE_PORT}")
        self.send_header("Access-Control-Allow-Methods", "GET, POST, PUT, OPTIONS")
        self.send_header("Access-Control-Allow-Headers", "Content-Type, Range, X-File-Name, X-Chunk-SHA256")
        self.send_header("Access-Control-Expose-Headers", "Content-Length, Content-Range, Accept-Ranges, Content-Disposition, X-Chunk-SHA256")
        self.send_header("X-Content-Type-Options", "nosniff")

    def send_json(self, obj, code=200):
        raw = json.dumps(obj, ensure_ascii=False).encode("utf-8")
        self.send_response(code)
        self.send_cors()
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(raw)))
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        self.wfile.write(raw)

    def send_html(self, html, code=200):
        raw = html.encode("utf-8")
        self.send_response(code)
        self.send_cors()
        self.send_header("Content-Type", "text/html; charset=utf-8")
        self.send_header("Content-Length", str(len(raw)))
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        self.wfile.write(raw)

    def send_error_json(self, code, error):
        self.send_json({"ok": False, "error": error}, code=code)


class NetHandler(BaseHandler):
    def handle(self):
        sock = self.request
        with SOCK_LOCK:
            ACTIVE_SOCKETS.add(sock)
        try:
            super().handle()
        finally:
            with SOCK_LOCK:
                ACTIVE_SOCKETS.discard(sock)

    def do_OPTIONS(self):
        origin = self.headers.get("Origin", "")
        if origin and not is_allowed_cors_origin(origin):
            self.send_response(403)
            self.send_header("Content-Length", "0")
            self.end_headers()
            return
        self.send_response(204)
        self.send_cors()
        self.send_header("Content-Length", "0")
        self.end_headers()

    def do_GET(self):
        try:
            self.route_get()
        except Exception:
            try:
                self.send_error_json(500, "server_error")
            except Exception:
                pass

    def do_POST(self):
        try:
            self.route_post()
        except Exception:
            try:
                self.send_error_json(500, "server_error")
            except Exception:
                pass

    do_PUT = do_POST

    def route_get(self):
        parsed = urllib.parse.urlparse(self.path)
        path, qs = parsed.path, urllib.parse.parse_qs(parsed.query)
        if path == "/m":
            return self.send_html(MOBILE_PAGE_HTML)
        if path == "/p":
            return self.send_html(PEER_PAGE_HTML.replace("__HELPER_PORT__", str(HELPER_PORT)))
        if path == "/manifest.json":
            raw = MOBILE_MANIFEST_JSON.encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Type", "application/manifest+json; charset=utf-8")
            self.send_header("Content-Length", str(len(raw)))
            self.end_headers()
            self.wfile.write(raw)
            return
        if path == "/sw.js":
            raw = MOBILE_SW_JS.encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Type", "application/javascript; charset=utf-8")
            self.send_header("Content-Length", str(len(raw)))
            self.end_headers()
            self.wfile.write(raw)
            return
        if path in ("/icon-192.png", "/icon-512.png"):
            icon_data = _ICON_192_PNG if path.endswith("192.png") else _ICON_512_PNG
            self.send_response(200)
            self.send_header("Content-Type", "image/png")
            self.send_header("Content-Length", str(len(icon_data)))
            self.end_headers()
            self.wfile.write(icon_data)
            return
        if path == "/api/download/helper":
            data = build_helper_zip()
            self.send_response(200)
            self.send_cors()
            self.send_header("Content-Type", "application/zip")
            self.send_header("Content-Disposition", 'attachment; filename="ice_share_helper.zip"')
            self.send_header("Content-Length", str(len(data)))
            self.end_headers()
            self.wfile.write(data)
            return
        if path == "/api/download/chrome_ext":
            data = build_chrome_extension_zip()
            self.send_response(200)
            self.send_cors()
            self.send_header("Content-Type", "application/zip")
            self.send_header("Content-Disposition", 'attachment; filename="qrlt_chrome_extension.zip"')
            self.send_header("Content-Length", str(len(data)))
            self.end_headers()
            self.wfile.write(data)
            return
        if path == "/api/identity":
            return self.send_json({"app": "qr_local_transfer", "v": 6, "kind": "pc", "id": SELF_ID,
                                   "name": HOST_NAME, "username": USER_NAME, "port": ACTIVE_PORT})
        if path == "/api/diag":
            return self.send_json({
                "ok": True, "ip": ACTIVE_IP, "lan_candidates": get_lan_ip_candidates(), "main_port": ACTIVE_PORT,
                "ports": list(ALL_NET_PORTS), "helper_port": HELPER_PORT,
                "active_servers": len(NET.servers), "active_ports_count": len(NET.servers),
                "active_max_streams": min(STREAMS, len(NET.servers) * 6),
                "auto_zip": bool(STATE.get("auto_zip", False)),
                "net_error": STATE.get("net_error", ""),
            })
        if path == "/api/mobile_status":
            room = (qs.get("room") or [""])[0]
            dev_id = (qs.get("device_id") or [""])[0]
            with STATE_LOCK:
                if not STATE["server_enabled"] or room != STATE["room"]:
                    payload = {"server_enabled": False, "room_valid": False}
                else:
                    if dev_id not in STATE["devices"]:
                        sec = STATE["security"]
                        init_st = "approved" if sec == "auto" else ("pin" if sec == "pin" else "pending")
                        STATE["devices"][dev_id] = {"status": init_st, "label": self.client_address[0], "ts": time.time()}
                    dev = STATE["devices"][dev_id]
                    payload = {
                        "server_enabled": True, "room_valid": True, "status": dev["status"], "mode": STATE["mode"],
                        "ports": ALL_NET_PORTS,
                        "shared": [{k: f[k] for k in ("id", "name", "size")} for f in STATE["shared"]]
                        if dev["status"] == "approved" else [],
                    }
            return self.send_json(payload)
        if path.startswith("/download/shared/"):
            fid = urllib.parse.unquote(path.split("/", 3)[3])
            if not _is_safe_id(fid):
                return self.send_error_json(400, "invalid_file_id")
            room, dev_id = (qs.get("room") or [""])[0], (qs.get("device_id") or [""])[0]
            with STATE_LOCK:
                dev = STATE["devices"].get(dev_id)
                if not STATE["server_enabled"] or room != STATE["room"] or not dev or dev["status"] != "approved":
                    return self.send_error_json(403, "forbidden")
                item = next((f for f in STATE["shared"] if f["id"] == fid), None)
            if not item or not _is_safe_child_path(SHARED_DIR, item.get("path", "")) or not os.path.isfile(item["path"]):
                return self.send_error_json(404, "not_found")
            self.send_response(200)
            self.send_header("Content-Type", "application/octet-stream")
            self.send_header("Content-Disposition", f"attachment; filename*=UTF-8''{urllib.parse.quote(item['name'])}")
            self.send_header("Content-Length", str(os.path.getsize(item["path"])))
            self.end_headers()
            with open(item["path"], "rb") as fp:
                shutil.copyfileobj(fp, self.wfile, 1 << 20)
            return
        if path == "/api/peer/poll":
            view = peer_poll((qs.get("peer_id") or [""])[0], (qs.get("secret") or [""])[0],
                             int_or((qs.get("since") or ["0"])[0], 0))
            return self.send_error_json(404, "gone") if view is None else self.send_json(view)
        if path == "/api/peer/file":
            return serve_peer_file(self, qs)
        if path == "/api/peer/transfer/status":
            code, data = transfer_status((qs.get("peer_id") or [""])[0], (qs.get("secret") or [""])[0],
                                         (qs.get("transfer_id") or [""])[0])
            return self.send_json(data, code=code)
        return self.send_error_json(404, "not_found")

    def route_post(self):
        origin = self.headers.get("Origin", "")
        if origin and not is_allowed_cors_origin(origin):
            self.drain(self.content_length())
            return self.send_error_json(403, "forbidden_origin")
        parsed = urllib.parse.urlparse(self.path)
        path, qs, length = parsed.path, urllib.parse.parse_qs(parsed.query), self.content_length()
        if path == "/api/upload":
            if length > MAX_FILE_SIZE:
                self.drain(length)
                return self.send_error_json(413, "too_big")
            room, dev_id = (qs.get("room") or [""])[0], (qs.get("device_id") or [""])[0]
            with STATE_LOCK:
                dev = STATE["devices"].get(dev_id)
                allowed = bool(STATE["server_enabled"] and room == STATE["room"] and dev and dev["status"] == "approved")
            if not allowed:
                self.drain(length)
                return self.send_error_json(403, "forbidden")
            ok_space, _ = check_disk_space(RECEIVED_DIR, length)
            if not ok_space:
                self.drain(length)
                return self.send_error_json(507, "no_space")
            fname = sanitize_name(os.path.basename(urllib.parse.unquote(self.headers.get("X-File-Name", ""))))
            fid = new_id("f")
            dest = os.path.join(RECEIVED_DIR, f"{fid}_{fname}")
            written = self.copy_body_to(dest, length)
            if written is None:
                return self.send_error_json(400, "connection_lost")
            with STATE_LOCK:
                STATE["received"].insert(0, {"id": fid, "name": fname, "size": written,
                                             "time": datetime.now().strftime("%H:%M"), "path": dest, "from": "موبايل"})
                STATE["history"].insert(0, {"direction": "mobile_to_pc", "name": fname, "size": written,
                                            "time": datetime.now().strftime("%H:%M")})
            return self.send_json({"ok": True, "id": fid})
        if path == "/api/peer/chunk":
            if length > MAX_CHUNK_SIZE:
                self.drain(length)
                return self.send_error_json(413, "chunk_too_big")
            code = store_chunk((qs.get("peer_id") or [""])[0], (qs.get("secret") or [""])[0],
                               (qs.get("transfer_id") or [""])[0], int_or((qs.get("index") or ["-1"])[0], -1),
                               length, self.rfile, expected_sha256=self.headers.get("X-Chunk-SHA256", ""))
            if code in (400, 403, 404):
                self.drain(length)
            if code == 200:
                return self.send_json({"ok": True}, code=200)
            err_map = {400: "bad_chunk", 403: "forbidden", 404: "transfer_not_found", 422: "chunk_sha256_mismatch", 500: "chunk_write_failed"}
            return self.send_error_json(code, err_map.get(code, "chunk_failed"))

        body = self.read_json(length)
        if body is None:
            return self.send_error_json(413, "too_big")
        if path == "/api/verify_pin":
            room, dev_id, pin = str(body.get("room", "")), str(body.get("device_id", "")), str(body.get("pin", "")).strip()
            with STATE_LOCK:
                ok = bool(room == STATE["room"] and dev_id in STATE["devices"] and pin == STATE["pin"])
                if ok:
                    STATE["devices"][dev_id]["status"] = "pending"
            return self.send_json({"ok": ok})
        if path == "/api/peer/hello":
            data, err = peer_hello(body, self.client_address[0])
            return self.send_json(data) if data else self.send_error_json(429 if err == "too_many" else 503, err)
        if path == "/api/peer/respond":
            code = peer_respond(str(body.get("peer_id", "")), str(body.get("secret", "")),
                                str(body.get("invite_id", "")), bool(body.get("allow")))
            return self.send_json({"ok": code == 200}, code=code)
        if path == "/api/peer/bye":
            peer_bye(str(body.get("peer_id", "")), str(body.get("secret", "")))
            return self.send_json({"ok": True})
        if path == "/api/peer/transfer/start":
            data, err = start_incoming(str(body.get("peer_id", "")), str(body.get("secret", "")),
                                       str(body.get("name", "")), int_or(body.get("size"), -1))
            if not data:
                code = 507 if err == "no_space" else (409 if err == "not_in_session" else (403 if err == "forbidden" else 400))
                return self.send_error_json(code, err)
            return self.send_json(data)
        if path == "/api/peer/transfer/finish":
            code, data = finish_incoming(str(body.get("peer_id", "")), str(body.get("secret", "")),
                                         str(body.get("transfer_id", "")))
            return self.send_json(data, code=code)
        if path == "/api/peer/offer_done":
            code = host_offer_done(str(body.get("peer_id", "")), str(body.get("secret", "")),
                                   str(body.get("transfer_id", "")))
            return self.send_json({"ok": code == 200}, code=code)
        return self.send_error_json(404, "not_found")


class CtrlHandler(BaseHandler):
    def origin_ok(self, post):
        if self.headers.get("Host", "") not in (f"127.0.0.1:{CTRL_PORT}", f"localhost:{CTRL_PORT}"):
            return False
        if post:
            origin = self.headers.get("Origin")
            if origin and origin not in (f"http://127.0.0.1:{CTRL_PORT}", f"http://localhost:{CTRL_PORT}"):
                return False
        return True

    def do_GET(self):
        if not self.origin_ok(False):
            return self.send_error_json(403, "forbidden")
        path = urllib.parse.urlparse(self.path).path
        if path in ("/", "/index.html"):
            return self.send_html(PC_DASHBOARD_HTML)
        if path == "/api/state":
            return self.send_json(snapshot_state())
        if path == "/api/devices":
            return self.send_json({"ok": True, "devices": scan_computers_only()})
        return self.send_error_json(404, "not_found")

    def do_POST(self):
        if not self.origin_ok(True):
            self.drain(self.content_length())
            return self.send_error_json(403, "forbidden")
        parsed = urllib.parse.urlparse(self.path)
        path, qs, length = parsed.path, urllib.parse.parse_qs(parsed.query), self.content_length()
        if path == "/api/share":
            if length > MAX_FILE_SIZE:
                self.drain(length)
                return self.send_error_json(413, "too_big")
            ok_space, _ = check_disk_space(SHARED_DIR, length)
            if not ok_space:
                self.drain(length)
                return self.send_error_json(507, "no_space")
            fname = sanitize_name(os.path.basename(urllib.parse.unquote(self.headers.get("X-File-Name", ""))))
            fid = new_id("s")
            dest = os.path.join(SHARED_DIR, f"{fid}_{fname}")
            written = self.copy_body_to(dest, length)
            if written is None:
                return self.send_error_json(400, "connection_lost")
            dest, fname, written = wrap_light_zip(dest, fname)
            with STATE_LOCK:
                STATE["shared"].append({"id": fid, "name": fname, "size": written,
                                        "time": datetime.now().strftime("%H:%M"), "path": dest})
                STATE["history"].insert(0, {"direction": "pc_to_mobile", "name": fname, "size": written,
                                            "time": datetime.now().strftime("%H:%M")})
            return self.send_json({"ok": True, "id": fid})
        if path == "/api/pc/send":
            if length > MAX_FILE_SIZE:
                self.drain(length)
                return self.send_error_json(413, "too_big")
            ok_space, _ = check_disk_space(OUT_DIR, length)
            if not ok_space:
                self.drain(length)
                return self.send_error_json(507, "no_space")
            pid = (qs.get("peer_id") or [""])[0]
            fname = sanitize_name(os.path.basename(urllib.parse.unquote(self.headers.get("X-File-Name", ""))))
            staged = os.path.join(OUT_DIR, f"{new_id('out')}_{fname}")
            written = self.copy_body_to(staged, length)
            if written is None:
                return self.send_error_json(400, "connection_lost")
            staged, fname, written = wrap_light_zip(staged, fname)
            tid, err = host_register_offer(pid, staged, fname, written)
            if err:
                try:
                    os.remove(staged)
                except OSError:
                    pass
                return self.send_error_json(409, err)
            return self.send_json({"ok": True, "transfer_id": tid})
        if path == "/api/pc/client_send":
            if length > MAX_FILE_SIZE:
                self.drain(length)
                return self.send_error_json(413, "too_big")
            ok_space, _ = check_disk_space(CLIENT_DIR, length)
            if not ok_space:
                self.drain(length)
                return self.send_error_json(507, "no_space")
            fname = sanitize_name(os.path.basename(urllib.parse.unquote(self.headers.get("X-File-Name", ""))))
            staged = os.path.join(CLIENT_DIR, f"{new_id('up')}_{fname}")
            written = self.copy_body_to(staged, length)
            if written is None:
                return self.send_error_json(400, "connection_lost")
            err = client_stage_upload(staged, fname, written)
            if err:
                try:
                    os.remove(staged)
                except OSError:
                    pass
                return self.send_error_json(409, err)
            return self.send_json({"ok": True})

        body = self.read_json(length)
        if body is None:
            return self.send_error_json(413, "too_big")
        if path == "/api/config":
            with STATE_LOCK:
                if body.get("mode") in ("mobile_to_pc", "pc_to_mobile"):
                    STATE["mode"] = body["mode"]
                if body.get("security") in ("approve", "pin", "auto"):
                    STATE["security"] = body["security"]
                if "pin" in body:
                    STATE["pin"] = str(body["pin"])[:4]
                if "auto_zip" in body:
                    STATE["auto_zip"] = bool(body["auto_zip"])
                if body.get("renew_room"):
                    STATE["room"] = f"QR-{int.from_bytes(os.urandom(3), 'big') % 900000 + 100000}"
                    STATE["devices"].clear()
                if "active_ip" in body:
                    cand = ip_or_none(body.get("active_ip"))
                    if cand and cand in get_lan_ip_candidates():
                        global USER_SELECTED_IP, ACTIVE_IP
                        USER_SELECTED_IP = cand
                        ACTIVE_IP = cand
            if "server_enabled" in body:
                NET.start() if body["server_enabled"] else NET.stop()
            return self.send_json(snapshot_state())
        if path == "/api/approve":
            dev_id, allow = body.get("device_id"), bool(body.get("allow"))
            with STATE_LOCK:
                if dev_id in STATE["devices"]:
                    STATE["devices"][dev_id]["status"] = "approved" if allow else "denied"
            return self.send_json(snapshot_state())
        if path == "/api/delete_shared":
            target_id = body.get("id")
            to_remove = []
            with STATE_LOCK:
                kept = []
                for f in STATE["shared"]:
                    if f["id"] == target_id:
                        to_remove.append(f.get("path", ""))
                    else:
                        kept.append(f)
                STATE["shared"] = kept
            for rp in to_remove:
                if rp:
                    try:
                        os.remove(rp)
                    except OSError:
                        pass
            return self.send_json(snapshot_state())
        if path == "/api/clear_shared":
            with STATE_LOCK:
                to_remove = [f.get("path", "") for f in STATE["shared"]]
                STATE["shared"] = []
            for rp in to_remove:
                if rp:
                    try:
                        os.remove(rp)
                    except OSError:
                        pass
            return self.send_json(snapshot_state())
        if path == "/api/clear_history":
            with STATE_LOCK:
                STATE["history"] = []
            return self.send_json(snapshot_state())
        if path == "/api/save_received":
            with STATE_LOCK:
                items = [dict(f) for f in (STATE["received"] if body.get("all") else [x for x in STATE["received"] if x["id"] == body.get("id")])]
            saved, err = [], ""
            for f in items:
                try:
                    saved.append(copy_to_downloads(f["path"], sanitize_name(f["name"])))
                except Exception as exc:
                    err = str(exc)
            return self.send_json({"ok": bool(saved) and not err, "saved": saved, "error": err})
        if path == "/api/open_downloads":
            folder = get_downloads_dir()
            try:
                if os.name == "nt":
                    os.startfile(folder)
                elif sys.platform == "darwin":
                    subprocess.Popen(["open", folder])
                else:
                    subprocess.Popen(["xdg-open", folder])
                return self.send_json({"ok": True})
            except Exception as exc:
                return self.send_json({"ok": False, "error": str(exc)})
        if path == "/api/pc/invite":
            err = host_invite(str(body.get("peer_id", "")))
            return self.send_json({"ok": err == "", "error": err}, code=200 if not err else 400)
        if path == "/api/pc/set_direction":
            err = host_set_direction(str(body.get("peer_id", "")), str(body.get("direction", "")))
            return self.send_json({"ok": err == "", "error": err}, code=200 if not err else 400)
        if path == "/api/pc/cancel_invite":
            return self.send_json({"ok": host_cancel_invite(str(body.get("peer_id", "")))})
        if path == "/api/pc/disconnect":
            return self.send_json({"ok": host_disconnect(str(body.get("peer_id", "")))})
        if path == "/api/pc/join":
            err = join_host(str(body.get("host", "")))
            return self.send_json({"ok": err == "", "error": err}, code=200 if not err else 400)
        if path == "/api/pc/leave":
            leave_host()
            return self.send_json({"ok": True})
        if path == "/api/pc/client_respond":
            err = client_respond(bool(body.get("allow")))
            return self.send_json({"ok": err == "", "error": err}, code=200 if not err else 409)
        if path == "/api/network/refresh":
            changed = refresh_network_state(force=True)
            return self.send_json({"ok": True, "changed": changed, "state": snapshot_state()})
        if path == "/api/pc/transfer_cancel":
            with STATE_LOCK:
                t = STATE["transfers"].pop(str(body.get("id", "")), None)
                if t:
                    cancel_transfer_locked(t, "أُلغي النقل")
            return self.send_json({"ok": bool(t)})
        return self.send_error_json(404, "not_found")


# ==============================================================================
# التشغيل الرئيسي
# ==============================================================================
def _wait_for_dashboard(url_port, timeout=6.0):
    """ينتظر حتى يصبح خادم الواجهة المحلي جاهزاً فعلياً قبل فتح النافذة لتفادي الشاشة البيضاء."""
    deadline = time.time() + timeout
    while time.time() < deadline:
        try:
            conn = http.client.HTTPConnection("127.0.0.1", url_port, timeout=1.0)
            try:
                conn.request("GET", "/api/state")
                resp = conn.getresponse()
                resp.read()
                if resp.status == 200:
                    return True
            finally:
                conn.close()
        except Exception:
            time.sleep(0.1)
    return False


def _find_chromium_app_browser():
    """يبحث عن Chrome أولاً (ثم Edge/Brave/Chromium) لفتح الواجهة بوضع تطبيق مستقل على جميع الأنظمة."""
    candidates = []
    if os.name == "nt":
        for env_key in ("PROGRAMFILES", "PROGRAMFILES(X86)", "LOCALAPPDATA"):
            base = os.environ.get(env_key, "")
            if not base:
                continue
            candidates.append(os.path.join(base, "Google", "Chrome", "Application", "chrome.exe"))
        for env_key in ("PROGRAMFILES(X86)", "PROGRAMFILES", "LOCALAPPDATA"):
            base = os.environ.get(env_key, "")
            if not base:
                continue
            candidates.extend([
                os.path.join(base, "Microsoft", "Edge", "Application", "msedge.exe"),
                os.path.join(base, "BraveSoftware", "Brave-Browser", "Application", "brave.exe"),
                os.path.join(base, "Chromium", "Application", "chrome.exe"),
            ])
        for cmd in ("chrome", "msedge", "brave", "chromium"):
            found = shutil.which(cmd)
            if found:
                candidates.append(found)
    elif sys.platform == "darwin":
        candidates.extend([
            "/Applications/Google Chrome.app/Contents/MacOS/Google Chrome",
            "/Applications/Microsoft Edge.app/Contents/MacOS/Microsoft Edge",
            "/Applications/Brave Browser.app/Contents/MacOS/Brave Browser",
            "/Applications/Chromium.app/Contents/MacOS/Chromium",
        ])
    else:
        for cmd in ("google-chrome", "google-chrome-stable", "chromium", "chromium-browser",
                    "microsoft-edge", "microsoft-edge-stable", "brave-browser"):
            found = shutil.which(cmd)
            if found:
                candidates.append(found)
    for exe in candidates:
        if exe and os.path.isfile(exe):
            return exe
    return None


def _run_in_browser_fallback(url):
    """بديل مضمون يعمل على جميع الأنظمة (ويندوز 10/11 32/64 بت، ماك، لينكس) بدون شاشة بيضاء."""
    stop_evt = threading.Event()

    def _on_sig(signum, frame):
        stop_evt.set()

    for sig_name in ("SIGINT", "SIGTERM", "SIGBREAK"):
        sig = getattr(signal, sig_name, None)
        if sig is not None:
            try:
                signal.signal(sig, _on_sig)
            except Exception:
                pass

    browser_exe = _find_chromium_app_browser()
    proc = None
    if browser_exe:
        profile_dir = os.path.join(TEMP_ROOT, "app_profile")
        os.makedirs(profile_dir, exist_ok=True)
        args = [
            browser_exe,
            f"--app={url}",
            f"--user-data-dir={profile_dir}",
            "--no-proxy-server",
            "--proxy-bypass-list=<-loopback>",
            "--disable-gpu-compositing",
            "--disable-features=TranslateUI",
            "--no-first-run",
            "--no-default-browser-check",
            "--window-size=1320,860",
        ]
        try:
            proc = subprocess.Popen(args, stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL,
                                    stderr=subprocess.DEVNULL, creationflags=NO_WINDOW)
        except Exception as exc:
            _log_diag(f"Chromium app launch failed: {exc}")
            proc = None

    started_at = time.time()
    delegated_fallback_done = False

    if proc is None:
        _open_url_in_default_browser(url)
        delegated_fallback_done = True

    try:
        if sys.stderr is not None:
            sys.stderr.write(f"\n{APP_TITLE} يعمل الآن على: {url}\nأغلق النافذة أو اضغط Ctrl+C لإيقاف الخادم.\n")
            sys.stderr.flush()
    except Exception:
        pass

    try:
        while not stop_evt.is_set():
            if proc is not None and proc.poll() is not None:
                elapsed = time.time() - started_at
                # في الأجهزة المدرسية قد يرفض Chrome/Edge خيار --user-data-dir أو يسلّم النافذة لعملية قائمة؛
                # عندها لا نغلق الخادم فوراً حتى لا تظهر صفحة بيضاء/خطأ، بل نفتح الرابط في المتصفح الافتراضي.
                if elapsed < 5.0 and not delegated_fallback_done:
                    _log_diag(f"Browser app process exited early ({elapsed:.1f}s); falling back to default browser while keeping server alive.")
                    _open_url_in_default_browser(url)
                    delegated_fallback_done = True
                    proc = None
                else:
                    time.sleep(0.5)
                    break
            stop_evt.wait(0.4)
    except KeyboardInterrupt:
        pass


def _open_url_in_default_browser(url):
    """يفتح الرابط في المتصفح الافتراضي بأمان عبر جميع الأنظمة."""
    opened = False
    try:
        opened = bool(webbrowser.open(url, new=1, autoraise=True))
    except Exception as exc:
        _log_diag(f"webbrowser.open failed: {exc}")
    if not opened and os.name == "nt" and hasattr(os, "startfile"):
        try:
            os.startfile(url)
            opened = True
        except Exception:
            pass
    if not opened and sys.platform == "darwin" and shutil.which("open"):
        try:
            subprocess.Popen(["open", url], stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            opened = True
        except Exception:
            pass
    elif not opened and sys.platform.startswith("linux") and shutil.which("xdg-open"):
        try:
            subprocess.Popen(["xdg-open", url], stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            opened = True
        except Exception:
            pass
    return opened


def _pick_ui_fonts(root):
    """يختار خطوطاً متوفرة فعلياً على النظام (Windows / macOS / Linux) مع دعم العربية."""
    try:
        import tkinter.font as tkfont
        fams = {f.lower(): f for f in tkfont.families(root)}
    except Exception:
        fams = {}
    ui_prefs = ("Segoe UI", "SF Pro Text", "Helvetica Neue", "Noto Sans Arabic", "DejaVu Sans", "Liberation Sans", "Tahoma", "Arial")
    mono_prefs = ("Consolas", "Menlo", "DejaVu Sans Mono", "Liberation Mono", "Courier New")
    ui_font = next((fams[p.lower()] for p in ui_prefs if p.lower() in fams), "TkDefaultFont")
    mono_font = next((fams[p.lower()] for p in mono_prefs if p.lower() in fams), "TkFixedFont")
    return ui_font, mono_font


def _launch_tkinter_ui(url):
    """واجهة بايثون أصلية وخفيفة باستخدام tkinter بدون أي اعتماد على WebView أو pythonnet."""
    if sys.platform == "darwin":
        os.environ.setdefault("TK_SILENCE_DEPRECATION", "1")
    import tkinter as tk
    from tkinter import messagebox

    root = tk.Tk()
    ui_font, mono_font = _pick_ui_fonts(root)
    root.title(f"{APP_TITLE} — تحكم سريع")
    root.geometry("600x450")
    root.minsize(520, 390)
    root.configure(bg="#f1f5f9")

    # ترويسة
    hdr = tk.Frame(root, bg="#0f172a", padx=16, pady=12)
    hdr.pack(fill="x")
    tk.Label(hdr, text=f"⚡ {APP_TITLE}", font=(ui_font, 14, "bold"), fg="#f8fafc", bg="#0f172a").pack(anchor="e")
    status_var = tk.StringVar(value="جارٍ التحقق من حالة الخادم...")
    status_lbl = tk.Label(hdr, textvariable=status_var, font=(ui_font, 10, "bold"), fg="#6ee7b7", bg="#0f172a")
    status_lbl.pack(anchor="e", pady=(4, 0))

    # بطاقة معلومات الاتصال والشبكة
    info_card = tk.Frame(root, bg="#ffffff", bd=1, relief="solid", padx=14, pady=12)
    info_card.pack(fill="x", padx=16, pady=12)

    lan_var = tk.StringVar(value="")
    ports_var = tk.StringVar(value="")
    mob_var = tk.StringVar(value="")
    peer_var = tk.StringVar(value="")
    err_var = tk.StringVar(value="")

    tk.Label(info_card, textvariable=lan_var, font=(ui_font, 10, "bold"), fg="#0f172a", bg="#ffffff", anchor="e").pack(fill="x", pady=2)
    tk.Label(info_card, textvariable=ports_var, font=(ui_font, 9), fg="#334155", bg="#ffffff", anchor="e").pack(fill="x", pady=2)
    tk.Label(info_card, text="رابط الجوال (/m):", font=(ui_font, 9, "bold"), fg="#1e3a8a", bg="#ffffff", anchor="e").pack(fill="x", pady=(6, 0))
    mob_entry = tk.Entry(info_card, textvariable=mob_var, font=(mono_font, 9), readonlybackground="#f8fafc", state="readonly")
    mob_entry.pack(fill="x", pady=2)
    tk.Label(info_card, text="رابط الحاسوب (/p):", font=(ui_font, 9, "bold"), fg="#1e3a8a", bg="#ffffff", anchor="e").pack(fill="x", pady=(6, 0))
    peer_entry = tk.Entry(info_card, textvariable=peer_var, font=(mono_font, 9), readonlybackground="#f8fafc", state="readonly")
    peer_entry.pack(fill="x", pady=2)
    err_lbl = tk.Label(info_card, textvariable=err_var, font=(ui_font, 9), fg="#b91c1c", bg="#ffffff", anchor="e", wraplength=510, justify="right")
    err_lbl.pack(fill="x", pady=(4, 0))

    toast_var = tk.StringVar(value="جاهز — يمكنك فتح لوحة التحكم في المتصفح أو نسخ الروابط مباشرة.")

    def _copy(text, label):
        try:
            root.clipboard_clear()
            root.clipboard_append(text)
            toast_var.set(f"تم نسخ {label}.")
        except Exception as exc:
            toast_var.set(f"تعذّر النسخ: {exc}")

    def _toggle_server():
        try:
            if STATE.get("server_enabled"):
                NET.stop()
                toast_var.set("تم إغلاق الخادم وتحرير جميع المنافذ.")
            else:
                ok = NET.start()
                toast_var.set("تم تشغيل الخادم بنجاح." if ok else "تعذّر تشغيل الخادم — راجع رسالة الخطأ أعلاه.")
            _refresh()
        except Exception as exc:
            toast_var.set(f"خطأ: {exc}")

    def _refresh_net():
        try:
            refresh_network_state(force=True)
            _refresh()
            toast_var.set(f"تم تحديث الشبكة: {ACTIVE_IP}:{ACTIVE_PORT}")
        except Exception as exc:
            toast_var.set(f"تعذّر تحديث الشبكة: {exc}")

    def _open_dl():
        folder = get_downloads_dir()
        try:
            if os.name == "nt":
                os.startfile(folder)
            elif sys.platform == "darwin":
                subprocess.Popen(["open", folder])
            else:
                subprocess.Popen(["xdg-open", folder])
        except Exception as exc:
            messagebox.showerror(APP_TITLE, f"تعذّر فتح مجلد التنزيلات:\n{exc}")

    # أزرار التحكم
    btns = tk.Frame(root, bg="#f1f5f9", padx=16)
    btns.pack(fill="x", pady=(2, 8))
    btns.columnconfigure((0, 1), weight=1)

    toggle_btn = tk.Button(btns, text="⏹️ إغلاق الخادم", font=(ui_font, 10, "bold"), bg="#dc2626", fg="#fff",
                           relief="flat", pady=7, command=_toggle_server)
    toggle_btn.grid(row=0, column=0, sticky="ew", padx=(0, 6), pady=4)
    tk.Button(btns, text="🌐 فتح لوحة التحكم في المتصفح", font=(ui_font, 10, "bold"), bg="#2563eb", fg="#fff",
              relief="flat", pady=7, command=lambda: _open_url_in_default_browser(url)).grid(row=0, column=1, sticky="ew", padx=(6, 0), pady=4)

    tk.Button(btns, text="📱 نسخ رابط الجوال (/m)", font=(ui_font, 9, "bold"), bg="#059669", fg="#fff",
              relief="flat", pady=6, command=lambda: _copy(mob_var.get(), "رابط الجوال")).grid(row=1, column=0, sticky="ew", padx=(0, 6), pady=4)
    tk.Button(btns, text="💻 نسخ رابط الحاسوب (/p)", font=(ui_font, 9, "bold"), bg="#0f766e", fg="#fff",
              relief="flat", pady=6, command=lambda: _copy(peer_var.get(), "رابط الحاسوب")).grid(row=1, column=1, sticky="ew", padx=(6, 0), pady=4)

    tk.Button(btns, text="🔄 تحديث الشبكة والمنافذ", font=(ui_font, 9, "bold"), bg="#e2e8f0", fg="#0f172a",
              relief="flat", pady=6, command=_refresh_net).grid(row=2, column=0, sticky="ew", padx=(0, 6), pady=4)
    tk.Button(btns, text="📂 فتح التنزيلات", font=(ui_font, 9, "bold"), bg="#e2e8f0", fg="#0f172a",
              relief="flat", pady=6, command=_open_dl).grid(row=2, column=1, sticky="ew", padx=(6, 0), pady=4)

    tk.Label(root, textvariable=toast_var, font=(ui_font, 9), fg="#475569", bg="#f1f5f9", anchor="e").pack(fill="x", padx=18, pady=(2, 8))

    def _refresh():
        try:
            st = snapshot_state()
            on = bool(st.get("server_enabled"))
            status_var.set("● الخادم شغّال — متصل بالشبكة المحلية" if on else "● الخادم مغلق")
            status_lbl.configure(fg="#6ee7b7" if on else "#fda4af")
            toggle_btn.configure(text="⏹️ إغلاق الخادم" if on else "▶️ تشغيل الخادم", bg="#dc2626" if on else "#059669")
            lan_var.set(f"عنوان الشبكة (LAN IP): {ACTIVE_IP}   |   المنفذ الرئيسي: {ACTIVE_PORT}")
            ports_var.set(
                f"المنافذ النشطة: {st.get('active_ports_count', 0)}  |  "
                f"أقصى توازي: {st.get('active_max_streams', 0)} مساراً  |  "
                f"الأداة المساعدة: {HELPER_PORT}"
            )
            mode_q = "upload" if st.get("mode") == "mobile_to_pc" else "download"
            mob_var.set(f"{st['origin']}/m?room={urllib.parse.quote(st['room'])}&mode={mode_q}")
            peer_var.set(st.get("peer_link", f"{st['origin']}/p"))
            err_var.set(st.get("net_error", "") or "")
        except Exception:
            pass
        root.after(1500, _refresh)

    def _on_close():
        try:
            root.destroy()
        except Exception:
            pass

    root.protocol("WM_DELETE_WINDOW", _on_close)
    _refresh()
    root.update_idletasks()
    if root.winfo_width() < 200 or root.winfo_height() < 150:
        raise RuntimeError("tkinter_window_failed_to_render")
    root.mainloop()


def _resolve_ui_mode():
    env_mode = os.environ.get("QRLT_UI_MODE", "auto").strip().lower()
    for arg in sys.argv[1:]:
        if arg.startswith("--ui="):
            env_mode = arg.split("=", 1)[1].strip().lower()
    return env_mode if env_mode in ("auto", "tk", "browser") else "auto"


def _launch_ui(url):
    """يختار تلقائياً أفضل واجهة للبيئة الحالية مع سقوط فوري وموثوق للمتصفح."""
    _wait_for_dashboard(CTRL_PORT, timeout=6.0)
    ui_mode = _resolve_ui_mode()
    if ui_mode == "browser":
        _run_in_browser_fallback(url)
        return
    try:
        _launch_tkinter_ui(url)
        return
    except Exception as exc:
        _log_diag(f"tkinter UI unavailable, falling back to browser: {exc}")
    _run_in_browser_fallback(url)


def _get_report_file_path():
    """يعيد مسار ملف التقرير من --report-file أو QRLT_REPORT_FILE لضمان موثوقية الإخراج في وضع --noconsole."""
    env_p = os.environ.get("QRLT_REPORT_FILE", "").strip()
    args = sys.argv[1:]
    for i, arg in enumerate(args):
        if arg.startswith("--report-file="):
            return arg.split("=", 1)[1].strip()
        if arg == "--report-file" and i + 1 < len(args):
            return args[i + 1].strip()
    return env_p


def _emit_test_line(line, is_error=False):
    """يكتب سطر نتيجة الاختبار في ملف التقرير (إن وُجد) وفي stdout/stderr الحقيقي (إن لم يكن devnull)."""
    report_path = _get_report_file_path()
    if report_path:
        try:
            parent = os.path.dirname(os.path.abspath(report_path))
            if parent:
                os.makedirs(parent, exist_ok=True)
            with open(report_path, "w", encoding="utf-8") as rf:
                rf.write(line + "\n")
        except Exception:
            pass
    stream = getattr(sys, "stderr" if is_error else "stdout", None)
    if stream is not None:
        try:
            name = getattr(stream, "name", "")
            if name != os.devnull:
                stream.write(line + "\n")
                stream.flush()
        except Exception:
            pass


def _is_valid_chrome_match_pattern(pat):
    """يتحقق من مطابقة أنماط host_permissions لقواعد Chrome MV3 Match Patterns."""
    if pat == "<all_urls>":
        return True
    m = re.fullmatch(r"(http|https|\*)/?://([^/]+)(/.*)", pat)
    if not m:
        m = re.fullmatch(r"(http|https|\*)://([^/]+)(/.*)", pat)
    if not m:
        return False
    host = m.group(2)
    if "*" in host:
        return host == "*" or bool(re.fullmatch(r"\*\.[^*]+", host))
    return True


def run_smoke_test():
    """اختبار تشغيلي شامل بدون واجهة: HTTP، نقل ملف فعلي مجزأ ومتوازٍ مع SHA-256، رفض القطع الفاسدة،
    إلغاء وتنظيف المؤقتات، إضافة كروم MV3، Helper ZIP واتصال Native Messaging الفعلي عبر stdio."""
    dashboard = None
    try:
        if CTRL_PORT is None:
            raise RuntimeError("no_free_ctrl_port")
        dashboard = ThreadedServer(("127.0.0.1", CTRL_PORT), CtrlHandler)
        threading.Thread(target=dashboard.serve_forever, kwargs={"poll_interval": 0.2},
                         daemon=True, name="smoke-dashboard").start()
        if not _wait_for_dashboard(CTRL_PORT, timeout=5.0):
            raise RuntimeError("dashboard_not_ready")
        if not NET.start():
            raise RuntimeError("net_server_failed_to_start")

        def _http_req(method, host, port, req_path, body=None, headers=None):
            conn = http.client.HTTPConnection(host, port, timeout=10)
            try:
                hdrs = {"Host": f"{host}:{port}"}
                if headers:
                    hdrs.update(headers)
                conn.request(method, req_path, body=body, headers=hdrs)
                resp = conn.getresponse()
                return resp.status, dict(resp.getheaders()), resp.read()
            finally:
                conn.close()

        checks = {}
        # 1. جميع مسارات لوحة التحكم والخادم الشبكي
        for p in ("/", "/api/state"):
            st, _, body = _http_req("GET", "127.0.0.1", CTRL_PORT, p)
            assert st == 200 and len(body) > 50, f"dashboard {p} failed: {st}"
            checks[f"dash:{p}"] = st
        for p in ("/api/identity", "/api/diag", "/m", "/p", "/manifest.json", "/sw.js", "/icon-192.png"):
            st, _, body = _http_req("GET", "127.0.0.1", ACTIVE_PORT, p)
            assert st == 200 and len(body) > 20, f"lan {p} failed: {st}"
            checks[f"lan:{p}"] = st

        # 2. اختبار مسار الموبايل الفعلي (/m): فحص حالة -> موافقة -> رفع ملف -> مطابقة SHA-256 على القرص
        room_id = STATE["room"]
        mob_dev = "smoke_mob_1"
        st, _, raw = _http_req("GET", "127.0.0.1", ACTIVE_PORT, f"/api/mobile_status?room={room_id}&device_id={mob_dev}")
        assert st == 200 and json.loads(raw).get("room_valid") is True
        with STATE_LOCK:
            STATE["devices"][mob_dev]["status"] = "approved"
        mob_payload = os.urandom(256 * 1024)
        st, _, raw = _http_req("POST", "127.0.0.1", ACTIVE_PORT,
                               f"/api/upload?room={room_id}&device_id={mob_dev}",
                               body=mob_payload, headers={"X-File-Name": "mob_test.bin"})
        assert st == 200 and json.loads(raw).get("ok") is True
        with STATE_LOCK:
            mob_saved = STATE["received"][0]["path"]
        with open(mob_saved, "rb") as fp:
            assert hashlib.sha256(fp.read()).digest() == hashlib.sha256(mob_payload).digest()
        checks["mobile_upload_sha256"] = "ok"

        # 3. اختبار نقل متوازٍ ومجزأ بين طرفين (5MB = قطعتان) + رفض SHA-256 خاطئ (422) + رفض finish ناقص (409)
        st, _, raw = _http_req("POST", "127.0.0.1", ACTIVE_PORT, "/api/peer/hello",
                               body=json.dumps({"name": "SmokePeer", "kind": "browser", "is_computer": True}).encode(),
                               headers={"Content-Type": "application/json"})
        assert st == 200
        pd = json.loads(raw)
        pid, sec = pd["peer_id"], pd["secret"]
        assert host_invite(pid) == ""
        with STATE_LOCK:
            inv_id = STATE["peers"][pid]["invite"]["id"]
        st, _, _ = _http_req("POST", "127.0.0.1", ACTIVE_PORT, "/api/peer/respond",
                             body=json.dumps({"peer_id": pid, "secret": sec, "invite_id": inv_id, "allow": True}).encode(),
                             headers={"Content-Type": "application/json"})
        assert st == 200
        assert host_set_direction(pid, "receive") == ""

        big_payload = os.urandom(5 * 1024 * 1024)
        st, _, raw = _http_req("POST", "127.0.0.1", ACTIVE_PORT, "/api/peer/transfer/start",
                               body=json.dumps({"peer_id": pid, "secret": sec, "name": "big5m.bin", "size": len(big_payload)}).encode(),
                               headers={"Content-Type": "application/json"})
        assert st == 200
        sd = json.loads(raw)
        tid = sd["transfer_id"]
        assert sd["total"] == 2
        c0, c1 = big_payload[:CHUNK], big_payload[CHUNK:]

        # رفض قطعة SHA-256 غير صحيحة
        st, _, _ = _http_req("PUT", "127.0.0.1", ACTIVE_PORT,
                             f"/api/peer/chunk?peer_id={pid}&secret={sec}&transfer_id={tid}&index=0",
                             body=c0, headers={"X-Chunk-SHA256": "0" * 64})
        assert st == 422, f"expected 422 bad sha256, got {st}"

        # رفض finish لملف غير مكتمل
        st, _, _ = _http_req("POST", "127.0.0.1", ACTIVE_PORT, "/api/peer/transfer/finish",
                             body=json.dumps({"peer_id": pid, "secret": sec, "transfer_id": tid}).encode(),
                             headers={"Content-Type": "application/json"})
        assert st == 409, f"expected 409 incomplete finish, got {st}"

        # رفع القطعتين بالتوازي
        def _put_part(idx_part):
            i, part = idx_part
            sha = hashlib.sha256(part).hexdigest()
            s, _, _ = _http_req("PUT", "127.0.0.1", ACTIVE_PORT,
                                f"/api/peer/chunk?peer_id={pid}&secret={sec}&transfer_id={tid}&index={i}",
                                body=part, headers={"X-Chunk-SHA256": sha})
            assert s == 200, f"chunk {i} failed: {s}"

        with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
            list(pool.map(_put_part, [(0, c0), (1, c1)]))

        st, _, raw = _http_req("POST", "127.0.0.1", ACTIVE_PORT, "/api/peer/transfer/finish",
                               body=json.dumps({"peer_id": pid, "secret": sec, "transfer_id": tid}).encode(),
                               headers={"Content-Type": "application/json"})
        assert st == 200 and json.loads(raw).get("ok") is True
        with STATE_LOCK:
            big_saved = STATE["received"][0]["path"]
        with open(big_saved, "rb") as fp:
            got_big = fp.read()
        assert len(got_big) == len(big_payload)
        assert hashlib.sha256(got_big).digest() == hashlib.sha256(big_payload).digest()
        checks["peer_parallel_5mb_sha256"] = "ok"

        # 4. اختبار تنزيل Range (206) من المضيف للطرف الثاني مع X-Chunk-SHA256
        assert host_set_direction(pid, "send") == ""
        offer_data = os.urandom(128 * 1024)
        offer_path = os.path.join(OUT_DIR, "smoke_offer.bin")
        with open(offer_path, "wb") as fp:
            fp.write(offer_data)
        offer_id, offer_err = host_register_offer(pid, offer_path, "smoke_offer.bin", len(offer_data))
        assert offer_id and not offer_err
        st, hdrs, part_body = _http_req("GET", "127.0.0.1", ACTIVE_PORT,
                                        f"/api/peer/file?transfer_id={offer_id}&peer_id={pid}&secret={sec}",
                                        headers={"Range": f"bytes=0-{len(offer_data) - 1}"})
        assert st == 206 and len(part_body) == len(offer_data)
        assert hashlib.sha256(part_body).digest() == hashlib.sha256(offer_data).digest()
        hdr_lower = {k.lower(): v for k, v in hdrs.items()}
        assert hdr_lower.get("x-chunk-sha256", "").lower() == hashlib.sha256(offer_data).hexdigest().lower()
        st, _, _ = _http_req("POST", "127.0.0.1", ACTIVE_PORT, "/api/peer/offer_done",
                             body=json.dumps({"peer_id": pid, "secret": sec, "transfer_id": offer_id}).encode(),
                             headers={"Content-Type": "application/json"})
        assert st == 200
        checks["peer_range_download_206"] = "ok"

        # 5. اختبار إلغاء النقل وتنظيف الملفات المؤقتة + حارس 409
        t_tid = "t_smoke_cancel"
        part_p = os.path.join(PARTS_DIR, f"{t_tid}.part")
        tmp_p = os.path.join(PARTS_DIR, f"{t_tid}.part.chunk_0_test.tmp")
        with open(part_p, "wb") as fp:
            fp.write(b"x")
        with open(tmp_p, "wb") as fp:
            fp.write(b"y")
        with STATE_LOCK:
            t_obj = {"id": t_tid, "peer_id": pid, "peer_name": "SmokePeer", "dir": "from_peer", "name": "cancel.bin",
                     "size": 10, "total": 1, "done": set(), "bytes": 0, "state": "receiving",
                     "part": part_p, "path": part_p, "temp": [part_p], "error": "", "updated": time.time()}
            STATE["transfers"][t_tid] = t_obj
            cancel_transfer_locked(t_obj)
        assert not os.path.exists(part_p) and not os.path.exists(tmp_p)
        fin_code, fin_body = finish_incoming(pid, sec, t_tid)
        assert fin_code == 409 and fin_body.get("error") == "transfer_not_active"
        checks["cancel_and_409_guard"] = "ok"

        # 6. فحص إضافة كروم MV3 وصحة أنماط host_permissions
        st_ext, _, ext_bytes = _http_req("GET", "127.0.0.1", ACTIVE_PORT, "/api/download/chrome_ext")
        assert st_ext == 200
        with zipfile.ZipFile(io.BytesIO(ext_bytes), "r") as zf:
            names = set(zf.namelist())
            assert {"manifest.json", "background.js", "popup.html", "popup.js"}.issubset(names)
            ext_manifest = json.loads(zf.read("manifest.json").decode("utf-8"))
            perms = ext_manifest.get("host_permissions", [])
            assert perms and all(_is_valid_chrome_match_pattern(p) for p in perms), f"invalid match pattern in {perms}"
        checks["ext_zip_mv3_valid"] = "ok"

        # 7. فحص Helper ZIP + تجربة Native Messaging الفعلية عبر stdio (داخل مجلد باسم عربي ومسافات)
        st_hlp, _, hlp_bytes = _http_req("GET", "127.0.0.1", ACTIVE_PORT, "/api/download/helper")
        assert st_hlp == 200
        nm_dir = os.path.join(TEMP_ROOT, "اختبار مسار")
        os.makedirs(nm_dir, exist_ok=True)
        with zipfile.ZipFile(io.BytesIO(hlp_bytes), "r") as zf:
            names = set(zf.namelist())
            assert {"qrlt_helper.py", "native_host.py", "install_native_host.py"}.issubset(names)
            for member in ("qrlt_helper.py", "native_host.py", "install_native_host.py"):
                out_f = os.path.join(nm_dir, member)
                with open(out_f, "wb") as fp:
                    fp.write(zf.read(member))
                # فحص الصياغة داخل كل ملف
                with open(out_f, "r", encoding="utf-8") as fp:
                    compile(fp.read(), out_f, "exec")
        if not getattr(sys, "frozen", False):
            req_bytes = json.dumps({"action": "health"}).encode("utf-8")
            frame = struct.pack("<I", len(req_bytes)) + req_bytes
            proc = subprocess.run([sys.executable, os.path.join(nm_dir, "native_host.py")],
                                  input=frame, capture_output=True, timeout=8)
            assert proc.returncode == 0 and len(proc.stdout) >= 4, f"native host failed rc={proc.returncode}"
            resp_len = struct.unpack("<I", proc.stdout[:4])[0]
            resp_obj = json.loads(proc.stdout[4:4 + resp_len].decode("utf-8"))
            assert resp_obj.get("ok") is True and resp_obj.get("mode") == "native"
            checks["native_messaging_stdio"] = "ok"
        else:
            checks["native_messaging_stdio"] = "syntax_only_in_frozen"
        checks["helper_zip"] = "ok"

        report = {"ok": True, "platform": sys.platform, "frozen": bool(getattr(sys, "frozen", False)),
                  "lan_ip": ACTIVE_IP, "lan_candidates": get_lan_ip_candidates(),
                  "main_port": ACTIVE_PORT, "ctrl_port": CTRL_PORT, "checks": checks}
        _emit_test_line("ICE_SHARE_SMOKE_TEST_OK " + json.dumps(report, ensure_ascii=False), is_error=False)
        return 0
    except Exception as exc:
        _emit_test_line(f"ICE_SHARE_SMOKE_TEST_FAIL {exc}", is_error=True)
        return 1
    finally:
        try:
            NET.stop()
        except Exception:
            pass
        if dashboard is not None:
            try:
                dashboard.shutdown()
                dashboard.server_close()
            except Exception:
                pass
        try:
            shutil.rmtree(TEMP_ROOT, ignore_errors=True)
        except Exception:
            pass


def run_self_check():
    """فحص سريع ومستقل بدون فتح واجهة أو تعليق، يكتب حالة الشبكة والمنافذ والبيئة في stdout وملف التقرير."""
    try:
        import importlib.util
        core_mods = ("collections", "concurrent.futures", "http.server", "json", "socket", "threading", "zipfile")
        missing_mods = [m for m in core_mods if importlib.util.find_spec(m) is None]
        ports_ok = bool(isinstance(ACTIVE_PORT, int) and 0 < ACTIVE_PORT < 65536
                        and isinstance(CTRL_PORT, int) and 0 < CTRL_PORT < 65536)
        tk_available = False
        try:
            tk_available = importlib.util.find_spec("tkinter") is not None
        except Exception:
            tk_available = False
        report = {
            "ok": (not missing_mods) and ports_ok,
            "missing_core_modules": missing_mods,
            "ports_ok": ports_ok,
            "platform": sys.platform,
            "os_name": os.name,
            "frozen": bool(getattr(sys, "frozen", False)),
            "python": sys.version.split()[0],
            "lan_ip": ACTIVE_IP,
            "lan_candidates": get_lan_ip_candidates(),
            "main_port": ACTIVE_PORT,
            "worker_ports": list(WORKER_PORTS),
            "all_net_ports_count": len(ALL_NET_PORTS),
            "ctrl_port": CTRL_PORT,
            "helper_port": HELPER_PORT,
            "drive_check_bypassed": _drive_check_bypassed(),
            "ui_backend": "tkinter" if tk_available else "browser_fallback",
            "tk_available": tk_available,
            "webview_available": False,
            "windows_webview2": None,
            "chromium_fallback": bool(_find_chromium_app_browser()),
        }
        _emit_test_line("ICE_SHARE_SELF_CHECK_OK " + json.dumps(report, ensure_ascii=False), is_error=False)
    finally:
        try:
            shutil.rmtree(TEMP_ROOT, ignore_errors=True)
        except Exception:
            pass
    return 0




def _load_embedded_helper_module():
    """يحمّل وحدة الأداة المساعدة المضمّنة في الذاكرة لتشغيل --helper و--native-host بدون تثبيت Python خارجي."""
    import types
    buf = io.BytesIO(build_helper_zip())
    with zipfile.ZipFile(buf, "r") as zf:
        code = zf.read("qrlt_helper.py").decode("utf-8")
    mod = types.ModuleType("qrlt_helper")
    mod.__file__ = "<embedded:qrlt_helper.py>"
    exec(compile(code, mod.__file__, "exec"), mod.__dict__)
    return mod


def run_standalone_helper():
    mod = _load_embedded_helper_module()
    mod.run_helper_server(HELPER_PORT)
    return 0


def run_standalone_native_host():
    mod = _load_embedded_helper_module()
    sys.modules["qrlt_helper"] = mod
    buf = io.BytesIO(build_helper_zip())
    with zipfile.ZipFile(buf, "r") as zf:
        code = zf.read("native_host.py").decode("utf-8")
    ns = {"__name__": "__main__", "__file__": "<embedded:native_host.py>"}
    exec(compile(code, "<embedded:native_host.py>", "exec"), ns)
    return 0


def run_standalone_install_native_host(ext_id):
    import types
    buf = io.BytesIO(build_helper_zip())
    with zipfile.ZipFile(buf, "r") as zf:
        code = zf.read("install_native_host.py").decode("utf-8")
    mod = types.ModuleType("install_native_host")
    mod.__file__ = __file__ if not getattr(sys, "frozen", False) else sys.executable
    exec(compile(code, "<embedded:install_native_host.py>", "exec"), mod.__dict__)
    host_bin = sys.executable if getattr(sys, "frozen", False) else None
    ok = mod.install(ext_id, host_binary=host_bin)
    return 0 if ok else 1


def run_helper_benchmark():
    """اختبار حقيقي يقيس العدد الفعلي للاتصالات المتزامنة على الخادم والأداة المساعدة مع ملفات متعددة الأحجام
    وحالات فشل المنافذ وإعادة المحاولة والحماية الأمنية وتطابق SHA-256."""
    mod = _load_embedded_helper_module()
    bench_dir = tempfile.mkdtemp(prefix="qrlt_bench_")
    servers = []
    try:
        # إنشاء ملفات اختبار بأحجام مختلفة
        sizes = {
            "empty_0b": 0,
            "tiny_1k": 1024,
            "boundary_4m": 4 * 1024 * 1024,
            "partial_5m": 5 * 1024 * 1024,
            "large_140m": 140 * 1024 * 1024,  # 35 قطعة × 4MB -> يشبع 32 اتصالاً متزامناً فعلياً
        }
        files_meta = {}
        for key, sz in sizes.items():
            fp_path = os.path.join(bench_dir, f"{key}.bin")
            h = hashlib.sha256()
            if key == "large_140m":
                # بيانات سريعة التوليد لكن غير متكررة لكل قطعة عبر بذرة مختلفة
                block = os.urandom(1024 * 1024)
                with open(fp_path, "wb") as fp:
                    for i in range(sz // (1024 * 1024)):
                        b = bytes([(x ^ (i & 0xFF)) for x in block[:4096]]) + block[4096:]
                        fp.write(b)
                        h.update(b)
            else:
                data = os.urandom(sz) if sz else b""
                with open(fp_path, "wb") as fp:
                    fp.write(data)
                h.update(data)
            files_meta[key] = {"path": fp_path, "size": sz, "sha256": h.hexdigest()}

        # خادم Range متعدد المنافذ (6 منافذ) يقيس عدد الاتصالات المتزامنة الفعلية من جهة الخادم
        srv_lock = threading.Lock()
        srv_state = {"active": 0, "peak": 0, "fail_once_key": "fault_chunk_0", "failed_once": False, "range_hits": 0}

        class BenchHandler(http.server.BaseHTTPRequestHandler):
            def log_message(self, fmt, *args):
                return

            def do_GET(self):
                parsed = urllib.parse.urlparse(self.path)
                if parsed.path != "/api/peer/file":
                    self.send_response(404)
                    self.end_headers()
                    return
                qs = urllib.parse.parse_qs(parsed.query)
                key = (qs.get("key") or [""])[0]
                inject_fail = (qs.get("inject_fail") or ["0"])[0] == "1"
                meta = files_meta.get(key)
                if not meta:
                    self.send_response(404)
                    self.end_headers()
                    return
                rng = self.headers.get("Range")
                start, end = parse_range(rng, meta["size"]) if rng and meta["size"] > 0 else (0, max(0, meta["size"] - 1))
                length = max(0, end - start + 1) if meta["size"] > 0 else 0

                if inject_fail and start == 0:
                    with srv_lock:
                        if not srv_state["failed_once"]:
                            srv_state["failed_once"] = True
                            self.send_response(500)
                            self.send_header("Content-Length", "0")
                            self.end_headers()
                            return

                with srv_lock:
                    srv_state["active"] += 1
                    srv_state["range_hits"] += 1
                    if srv_state["active"] > srv_state["peak"]:
                        srv_state["peak"] = srv_state["active"]
                try:
                    # تأخير محاكاة بسيط للاتصال المتزامن لقياس التراكب الفعلي للاتصالات الـ 32
                    if key == "large_140m":
                        time.sleep(0.18)
                    with open(meta["path"], "rb") as fp:
                        fp.seek(start)
                        data = fp.read(length)
                    sha = hashlib.sha256(data).hexdigest()
                    self.send_response(206 if rng else 200)
                    self.send_header("Content-Length", str(len(data)))
                    self.send_header("Content-Range", f"bytes {start}-{end}/{meta['size']}")
                    self.send_header("X-Chunk-SHA256", sha)
                    self.end_headers()
                    self.wfile.write(data)
                finally:
                    with srv_lock:
                        srv_state["active"] = max(0, srv_state["active"] - 1)

        free_ports = find_free_ports(19100, 6, bind_host="127.0.0.1", span=400)
        assert len(free_ports) >= 4, f"need >=4 free ports, got {free_ports}"
        for p in free_ports:
            srv = ThreadedServer(("127.0.0.1", p), BenchHandler)
            threading.Thread(target=srv.serve_forever, kwargs={"poll_interval": 0.1}, daemon=True).start()
            servers.append(srv)

        dl_out_dir = os.path.join(bench_dir, "تنزيلات اختبار")
        os.makedirs(dl_out_dir, exist_ok=True)
        size_results = {}
        for key, meta in files_meta.items():
            with srv_lock:
                srv_state["active"] = 0
                srv_state["peak"] = 0
                srv_state["range_hits"] = 0
            url = f"http://127.0.0.1:{free_ports[0]}/api/peer/file?key={key}"
            out_path, metrics = mod.download_parallel(
                url, f"{key}.bin", meta["size"], ports=free_ports, streams=32, dest_dir=dl_out_dir
            )
            assert os.path.getsize(out_path) == meta["size"]
            assert metrics["sha256"] == meta["sha256"], f"SHA mismatch on {key}"
            assert metrics["chunks_unique"] == metrics["chunks_total"]
            with srv_lock:
                srv_peak = srv_state["peak"]
                range_hits = srv_state["range_hits"]
            size_results[key] = {
                **metrics,
                "server_peak_concurrent": srv_peak,
                "server_range_hits": range_hits,
                "sha256_match": True,
            }

        # اختبار فشل منفذين + حقن خطأ HTTP 500 مرة واحدة على القطعة الأولى -> إعادة المحاولة والنجاح
        dead_ports = find_free_ports(19600, 2, bind_host="127.0.0.1", span=100)
        fault_ports = dead_ports + free_ports[:2]
        with srv_lock:
            srv_state["failed_once"] = False
        fault_meta = files_meta["partial_5m"]
        fault_url = f"http://127.0.0.1:{free_ports[0]}/api/peer/file?key=partial_5m&inject_fail=1"
        fault_out, fault_metrics = mod.download_parallel(
            fault_url, "fault_5m.bin", fault_meta["size"], ports=fault_ports, streams=32, dest_dir=dl_out_dir
        )
        assert os.path.getsize(fault_out) == fault_meta["size"]
        assert fault_metrics["sha256"] == fault_meta["sha256"]
        assert fault_metrics["retries"] >= 1, f"expected retries >= 1, got {fault_metrics['retries']}"

        # اختبار الحماية الأمنية للأداة المساعدة (رفض المواقع الخارجية / SSRF / Origin: null)
        sec_checks = {}
        for bad_url, label in (
            ("http://example.com/api/peer/file", "block_public_domain"),
            ("https://127.0.0.1:9876/api/peer/file", "block_wrong_scheme"),
            ("http://127.0.0.1:9876/secret", "block_wrong_path"),
            ("http://user:pass@127.0.0.1:9876/api/peer/file", "block_userinfo"),
        ):
            blocked = False
            try:
                mod.validate_download_url(bad_url)
            except ValueError:
                blocked = True
            assert blocked, f"security check failed: {label}"
            sec_checks[label] = "blocked"
        assert mod.allowed_origin("null") is False
        assert mod.allowed_origin("https://evil.example") is False
        assert mod.allowed_origin("http://127.0.0.1:9876") is True
        assert mod.allowed_origin("chrome-extension://abcdefghijklmnopqrstuvwxyzabcdef") is True
        sec_checks["origin_filtering"] = "ok"

        # اختبار install_native_host على Linux/macOS: لا يُعلن النجاح إذا لم يُنشأ أي ملف
        import types
        buf = io.BytesIO(build_helper_zip())
        with zipfile.ZipFile(buf, "r") as zf:
            inst_code = zf.read("install_native_host.py").decode("utf-8")
        inst_mod = types.ModuleType("inst_test")
        inst_mod.__file__ = os.path.join(bench_dir, "install_native_host.py")
        exec(compile(inst_code, inst_mod.__file__, "exec"), inst_mod.__dict__)
        if os.name != "nt":
            # 1) فشل متوقع عند تمرير مجلد غير صالح
            bad_res = inst_mod.install("abcdefghijklmnopqrstuvwxyzabcdef", base_dirs=["/proc/invalid_qrlt_dir"])
            assert bad_res is False, "install() must return False when no manifest directory succeeded!"
            # 2) نجاح متوقع عند تمرير مجلد صالح يحتوي مسافات وأحرف عربية
            good_dir = os.path.join(bench_dir, "مسار متصفح اختبار")
            good_res = inst_mod.install("abcdefghijklmnopqrstuvwxyzabcdef", base_dirs=[good_dir])
            assert good_res is True and os.path.isfile(os.path.join(good_dir, "com.iceshare.helper.json"))
            sec_checks["install_native_host_truthful"] = "ok"
        else:
            sec_checks["install_native_host_truthful"] = "skipped_on_windows"

        large_srv_peak = size_results["large_140m"]["server_peak_concurrent"]
        large_cli_peak = size_results["large_140m"]["peak_concurrent"]
        assert large_srv_peak >= 20, f"expected >=20 real server-side concurrent connections, got {large_srv_peak}"

        report = {
            "ok": True,
            "platform": sys.platform,
            "large_file_client_peak_concurrent": large_cli_peak,
            "large_file_server_peak_concurrent": large_srv_peak,
            "sizes": size_results,
            "fault_tolerance": {
                **fault_metrics,
                "sha256_match": True,
                "dead_ports_included": dead_ports,
            },
            "security": sec_checks,
        }
        _emit_test_line("ICE_SHARE_HELPER_BENCHMARK_OK " + json.dumps(report, ensure_ascii=False), is_error=False)
        return 0
    except Exception as exc:
        _emit_test_line(f"ICE_SHARE_HELPER_BENCHMARK_FAIL {exc}", is_error=True)
        return 1
    finally:
        for srv in servers:
            try:
                srv.shutdown()
                srv.server_close()
            except Exception:
                pass
        try:
            shutil.rmtree(bench_dir, ignore_errors=True)
        except Exception:
            pass


if __name__ == "__main__":
    if sys.stdout is None:
        try:
            sys.stdout = open(os.devnull, "w", encoding="utf-8")
        except Exception:
            pass
    if sys.stderr is None:
        try:
            sys.stderr = open(os.devnull, "w", encoding="utf-8")
        except Exception:
            pass

    if "--helper" in sys.argv:
        sys.exit(run_standalone_helper())
    if "--native-host" in sys.argv:
        sys.exit(run_standalone_native_host())
    if "--install-native-host" in sys.argv:
        _idx = sys.argv.index("--install-native-host")
        _eid = sys.argv[_idx + 1] if _idx + 1 < len(sys.argv) else ""
        sys.exit(run_standalone_install_native_host(_eid))
    if "--benchmark-helper" in sys.argv:
        sys.exit(run_helper_benchmark())
    if "--self-check" in sys.argv:
        sys.exit(run_self_check())
    if "--smoke-test" in sys.argv:
        sys.exit(run_smoke_test())
    if not enforce_c_drive_only():
        sys.exit(1)

    if CTRL_PORT is None:
        _show_error_box(
            f"تعذّر إيجاد منفذ محلي حر للوحة التحكم ({CTRL_BASE_PORT}–{CTRL_BASE_PORT + 200}).\n"
            "يرجى إغلاق أي نسخ سابقة من البرنامج أو التحقق من إعدادات جدار الحماية ثم إعادة المحاولة."
        )
        sys.exit(1)

    try:
        dashboard = ThreadedServer(("127.0.0.1", CTRL_PORT), CtrlHandler)
    except OSError as exc:
        _log_diag(f"Dashboard server bind failed on 127.0.0.1:{CTRL_PORT}: {exc}")
        _show_error_box(
            f"تعذّر تشغيل خادم لوحة التحكم على المنفذ {CTRL_PORT}:\n{exc}\n\n"
            "قد يكون المنفذ مستخدماً أو محظوراً من جدار الحماية في Windows 11."
        )
        sys.exit(1)

    _cleaned_up = {"done": False}
    def _final_cleanup():
        if _cleaned_up["done"]:
            return
        _cleaned_up["done"] = True
        try:
            leave_host()
        except Exception:
            pass
        try:
            NET.stop()
        except Exception:
            pass
        try:
            dashboard.shutdown()
            dashboard.server_close()
        except Exception:
            pass
        try:
            shutil.rmtree(TEMP_ROOT, ignore_errors=True)
        except Exception:
            pass
    atexit.register(_final_cleanup)
    threading.Thread(target=dashboard.serve_forever, kwargs={"poll_interval": 0.2},
                     daemon=True, name="dashboard").start()
    if not NET.start():
        _log_diag("Network server could not start initially; dashboard remains open for diagnostics.")

    try:
        _launch_ui(f"http://127.0.0.1:{CTRL_PORT}/")
    except Exception as exc:
        _show_error_box(f"تعذّر فتح النافذة:\n{exc}")
    finally:
        _final_cleanup()