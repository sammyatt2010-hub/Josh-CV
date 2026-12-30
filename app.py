"""Pole Position: Josh's local job finder. Everything is in this one file."""
import base64
import hmac
import html as html_lib
import json
import math
import os
import pandas as pd
import pypdfium2 as pdfium
import re
import requests
import smtplib
import ssl
import streamlit as st
import time
from bs4 import BeautifulSoup
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import date, datetime, timedelta
from email.message import EmailMessage
from email.utils import formataddr, make_msgid
from fpdf import FPDF
from threading import Lock
from typing import Any, Callable, Dict, List, Optional, Set, Tuple
from urllib.parse import parse_qs, quote, quote_plus, unquote, urljoin, urlparse
from zoneinfo import ZoneInfo


# ======================================================================
# FINDING WEBSITES, EMAILS AND PHONE NUMBERS (from Prospect Engine)
# ======================================================================

FREE_HEADERS = {"User-Agent": "LocalJobFinder/1.0 (personal, low volume)"}
_FREE_CACHE: Dict[str, Any] = {}

LEGAL_SUFFIX_WORDS = {
    "LTD", "LIMITED", "PLC", "LLP", "LP", "GROUP", "HOLDINGS", "UK", "(UK)",
    "CO", "COMPANY", "THE", "T/A", "INTERNATIONAL",
}


GENERIC_NAME_WORDS = {
    "and", "the", "of", "dental", "dentist", "dentists", "practice", "practices",
    "surgery", "clinic", "clinics", "medical", "health", "healthcare", "care",
    "solicitors", "solicitor", "law", "legal", "lawyers", "partners", "partnership",
    "accountants", "accountancy", "accounting", "tax", "bookkeeping", "associates",
    "estate", "estates", "agents", "agency", "lettings", "letting", "property",
    "properties", "residential", "sales", "services", "consultants", "consultancy",
    "management", "uk", "ltd", "limited", "llp", "plc", "group", "holdings", "co",
}


BLOCKED_DOMAINS = {
    "company-information.service.gov.uk", "gov.uk", "companieshouse.gov.uk",
    "endole.co.uk", "duedil.com", "opencorporates.com", "companycheck.co.uk",
    "checkcompany.co.uk", "companiesintheuk.co.uk", "bizdb.co.uk", "companieslist.co.uk",
    "company-data.co.uk", "ukcompanieslist.com", "find-and-update.company-information.service.gov.uk",
    "linkedin.com", "facebook.com", "instagram.com", "twitter.com", "x.com",
    "youtube.com", "tiktok.com", "pinterest.com", "wikipedia.org",
    "yell.com", "thomsonlocal.com", "scoot.co.uk", "192.com", "cylex-uk.co.uk",
    "freeindex.co.uk", "hotfrog.co.uk", "yelp.co.uk", "yelp.com", "trustpilot.com",
    "google.com", "google.co.uk", "bing.com", "duckduckgo.com", "maps.apple.com",
    "rightmove.co.uk", "zoopla.co.uk", "onthemarket.com", "primelocation.com",
    "allagents.co.uk", "getagent.co.uk", "homipi.co.uk", "propertymark.co.uk",
    "whatclinic.com", "doctify.com", "topdoctors.co.uk", "cqc.org.uk", "gdc-uk.org",
    "lawsociety.org.uk", "solicitors.lawsociety.org.uk", "sra.org.uk",
    "reviewsolicitors.co.uk", "solicitors.guru", "icaew.com", "accaglobal.com",
    "checkatrade.com", "ratedpeople.com", "bark.com", "mybuilder.com",
    "indeed.com", "indeed.co.uk", "glassdoor.co.uk", "reed.co.uk", "totaljobs.com",
    "zoominfo.com", "rocketreach.co", "apollo.io", "dnb.com", "kompass.com",
    "crunchbase.com", "bloomberg.com", "misterwhat.co.uk", "brownbook.net",
    "fyple.co.uk", "opendi.co.uk", "tuugo.co.uk", "infobel.com", "cybo.com",
    "n49.com", "businessmagnet.co.uk", "streetcheck.co.uk", "amazon.co.uk",
    "ebay.co.uk", "gumtree.com", "tripadvisor.co.uk", "118118.com", "ukphonebook.com",
}


BLOCKED_EXACT_ONLY = {"nhs.uk"}


FREE_MAIL_DOMAINS = {
    "gmail.com", "googlemail.com", "hotmail.com", "hotmail.co.uk", "outlook.com",
    "live.co.uk", "live.com", "yahoo.com", "yahoo.co.uk", "btinternet.com",
    "btconnect.com", "icloud.com", "me.com", "aol.com", "sky.com", "virginmedia.com",
    "talktalk.net", "nhs.net",
}


CONTACT_PAGE_HINTS = [
    "contact", "get-in-touch", "get in touch", "getintouch", "find-us", "find us",
    "our-team", "our team", "meet-the-team", "meet the team", "team", "our-people",
    "people", "branches", "offices", "about",
]


JUNK_EMAIL_MARKERS = (
    "example.", "sentry", "wixpress", "domain.com", "yourname", "youremail",
    "email.com", "@2x", "noreply", "no-reply", "donotreply", "u003e", "godaddy",
    "wordpress", "schema.org", "@sentry", "@ingest", "test@",
)


IMAGE_EXTS = (".png", ".jpg", ".jpeg", ".gif", ".webp", ".svg", ".css", ".js")


WEB_EMAIL_RE = re.compile(r"[A-Za-z0-9._%+'-]+@(?:[A-Za-z0-9-]+\.)+[A-Za-z]{2,24}")


PHONE_TEXT_RE = re.compile(
    r"(?:\+\s?44\s?(?:\(0\)\s?)?|0044\s?|\(?0)\d[\d \-\(\)]{7,14}\d"
)


def domain_of(url: str) -> Optional[str]:
    if not url:
        return None
    if "://" not in url:
        url = "https://" + url
    host = (urlparse(url).hostname or "").lower().strip(".")
    return host[4:] if host.startswith("www.") else host or None


FOREIGN_OK_TLDS = {"uk", "co", "io", "me", "ai", "tv", "eu", "ly", "fm", "cc"}


BLOCKED_DOMAINS |= {
    "zhihu.com", "baidu.com", "quora.com", "reddit.com", "medium.com", "weibo.com", "bilibili.com", "vk.com",
    "naver.com", "yahoo.com", "msn.com", "imdb.com", "booking.com", "expedia.co.uk", "trivago.co.uk",
    "github.com", "apple.com", "microsoft.com", "wikimedia.org", "wiktionary.org", "britannica.com",
    "find-open.co.uk", "yably.co.uk", "locallife.co.uk", "companieshousedata.co.uk", "ukbusinessforums.co.uk",
    "bizstats.co.uk", "companydatashop.com", "checkcompany.uk", "find-and-update.company-information.service.gov.uk",
}


def is_blocked_domain(domain: str) -> bool:
    domain = domain.lower()
    if domain in BLOCKED_EXACT_ONLY:
        return True
    tld = domain.rsplit(".", 1)[-1]
    if len(tld) == 2 and tld not in FOREIGN_OK_TLDS:
        return True  # Another country's site (.cn, .de, .ru…): never a UK firm's own website
    return any(domain == b or domain.endswith("." + b) for b in BLOCKED_DOMAINS)


def domain_label(domain: str) -> str:
    """'www.hart-new-homes.co.uk' -> 'hartnewhomes'"""
    parts = domain.lower().split(".")
    for suffix_len in (3, 2, 1):  # handles .co.uk, .org.uk, .com etc
        tail = ".".join(parts[-suffix_len:])
        if tail in {"co.uk", "org.uk", "me.uk", "ltd.uk", "plc.uk", "nhs.uk", "net.uk"} and len(parts) > 2:
            return re.sub(r"[^a-z0-9]", "", parts[-3])
    return re.sub(r"[^a-z0-9]", "", parts[-2] if len(parts) >= 2 else parts[0])


def distinctive_name_tokens(company_name: str) -> List[str]:
    """'HART NEW HOMES (WALSALL) LIMITED' -> ['hart', 'new', 'homes', 'walsall']"""
    words = re.sub(r"[^a-z0-9 ]", " ", company_name.lower().replace("&", " and ")).split()
    words = [w for w in words if w.upper() not in LEGAL_SUFFIX_WORDS]
    distinct = [w for w in words if w not in GENERIC_NAME_WORDS]
    return distinct or words


def guess_domains(company_name: str) -> List[str]:
    """Likely domains straight from the name — a fallback when search engines block us."""
    words = [w for w in re.sub(r"[^a-z0-9& ]", " ", company_name.lower()).split()
             if w.upper() not in LEGAL_SUFFIX_WORDS and w != "&"]
    if not words:
        return []
    joined, hyphen = "".join(words), "-".join(words)
    distinct = [w for w in words if w not in GENERIC_NAME_WORDS]
    guesses = [f"{joined}.co.uk", f"{joined}.com", f"{hyphen}.co.uk", f"{joined}.uk"]
    if distinct and distinct != words:
        short = "".join(distinct)
        if len(short) >= 5:
            guesses.append(f"{short}.co.uk")
    return [g for g in dict.fromkeys(guesses) if len(g) <= 70]


def decode_cfemail(hex_string: str) -> Optional[str]:
    """Decodes Cloudflare's 'email protection' obfuscation."""
    try:
        data = bytes.fromhex(hex_string)
        key = data[0]
        return "".join(chr(b ^ key) for b in data[1:])
    except (ValueError, IndexError):
        return None


def clean_email(raw: str) -> Optional[str]:
    em = unquote(raw or "").strip().strip(".,;:()<>[]'\"").lower()
    em = em.split("?")[0]
    m = WEB_EMAIL_RE.fullmatch(em)
    if not m or len(em) > 80:
        return None
    if em.endswith(IMAGE_EXTS) or any(j in em for j in JUNK_EMAIL_MARKERS):
        return None
    return em


def extract_emails(soup: BeautifulSoup, html: str) -> Set[str]:
    found: Set[str] = set()
    # 1. mailto: links
    for a in soup.select('a[href^="mailto:" i]'):
        em = clean_email(a["href"].split(":", 1)[1])
        if em:
            found.add(em)
    # 2. Cloudflare-protected emails
    for el in soup.select("[data-cfemail]"):
        em = clean_email(decode_cfemail(el.get("data-cfemail", "")) or "")
        if em:
            found.add(em)
    for a in soup.select('a[href*="/cdn-cgi/l/email-protection#"]'):
        em = clean_email(decode_cfemail(a["href"].split("#", 1)[1]) or "")
        if em:
            found.add(em)
    # 3. Visible text, including "name [at] firm [dot] co.uk" style
    text = soup.get_text(" ")
    text = re.sub(r"\s*[\[\(\{]\s*at\s*[\]\)\}]\s*", "@", text, flags=re.I)
    text = re.sub(r"\s*[\[\(\{]\s*dot\s*[\]\)\}]\s*", ".", text, flags=re.I)
    # 4. Structured data (JSON-LD "email": "...")
    for script in soup.find_all("script", type="application/ld+json"):
        text += " " + (script.string or "")
    for raw in WEB_EMAIL_RE.findall(text):
        em = clean_email(raw)
        if em:
            found.add(em)
    found |= spelled_out_emails(text)
    return found


SPELLED_EMAIL_RE = re.compile(r"\b([a-z0-9._%+-]{2,40})\s+at\s+([a-z0-9-]{2,40}(?:\s+dot\s+[a-z]{2,10}){1,3})\b", re.I)


THIRD_PARTY_EMAIL_MARKERS = (
    "gov.uk", "ico.org.uk", "fca.org.uk", "sra.org.uk", "cqc.org.uk", "nhs.uk", "police.uk", "citizensadvice",
    "ombudsman", "propertymark", "tpos.co.uk", "theprs.co.uk", "rics.org", "trustpilot", "checkatrade",
    "trustatrader", "yell.com", "which.co.uk", "safeagent", "depositprotection", "mydeposits", "tenancydeposit",
    "rightmove", "zoopla", "onthemarket", "wix.com", "squarespace", "godaddy", "123-reg", "ionos", "google.com",
    "facebook", "instagram", "linkedin", "companieshouse", "lawsociety", "bark.com", "nextdoor",
)


CREDIT_RE = re.compile(r"\b(website|site|web\s*design|designed|developed|built|powered|hosted|created|seo|marketing|managed)"
                       r"\s+(by|with)\b", re.I)


def raw_html_emails(html: str) -> Set[str]:
    """Addresses anywhere in the page source (attributes, scripts). Only trusted when they match the firm."""
    found: Set[str] = set()
    for raw in WEB_EMAIL_RE.findall(html or ""):
        em = clean_email(raw)
        if em:
            found.add(em)
    return found


def spelled_out_emails(text: str) -> Set[str]:
    found: Set[str] = set()
    for local, rest in SPELLED_EMAIL_RE.findall(text or ""):
        dom = re.sub(r"\s+dot\s+", ".", rest, flags=re.I)
        em = clean_email(local + "@" + dom)
        if em:
            found.add(em)
    return found


def credited_domains(soup: BeautifulSoup) -> Set[str]:
    """Domains linked from 'Website by…' style credits (web agencies)."""
    out: Set[str] = set()
    for a in soup.find_all("a", href=True):
        ctx = a.get_text(" ", strip=True) + " " + (a.parent.get_text(" ", strip=True)[:160] if a.parent else "")
        if CREDIT_RE.search(ctx):
            d = domain_of(a["href"]) if a["href"].startswith("http") else None
            if d:
                out.add(d)
    return out


def _email_label(domain: str) -> str:
    """'klmtyres.co.uk' -> 'klmtyres'; 'mail.smith-law.com' -> 'smithlaw'."""
    parts = (domain or "").lower().split(".")
    if len(parts) >= 3 and parts[-2] in ("co", "org", "ltd", "plc", "me", "net", "ac", "gov", "nhs"):
        label = parts[-3]
    else:
        label = parts[-2] if len(parts) >= 2 else parts[0]
    return re.sub(r"[^a-z0-9]", "", label)


def domain_matches_business(domain: str, names: List[str]) -> bool:
    """Does an email's domain look like the firm's own name? e.g. klmtyres.co.uk for 'KLM TYRES LIMITED'."""
    lab = _email_label(domain)
    if len(lab) < 3:
        return False
    for name in names:
        if not name:
            continue
        words = [w for w in re.sub(r"[^a-z0-9 ]", " ", name.lower().replace("&", " and ")).split()
                 if w.upper() not in LEGAL_SUFFIX_WORDS and w not in ("and", "the")]
        core = "".join(words)
        if len(core) >= 4 and (core == lab or core in lab or (len(lab) >= 5 and lab in core)):
            return True
        if words and len(core) >= 4 and all(w in lab for w in words):
            return True
        distinct = [t for t in distinctive_name_tokens(name) if len(t) >= 3]
        if distinct and sum(len(t) for t in distinct) >= 4 and all(t in lab for t in distinct):
            return True
    return False


def is_third_party_email(email: str, agency_domains: Set[str]) -> bool:
    dom = email.split("@", 1)[-1]
    return any(m in dom for m in THIRD_PARTY_EMAIL_MARKERS) or any(dom == a or dom.endswith("." + a) for a in agency_domains)


def normalise_uk_phone(raw: str) -> Optional[str]:
    """Any UK format -> standard display format, e.g. '+44 (0)1922 123456' -> '01922 123456'."""
    if not raw:
        return None
    raw = unquote(raw).replace("(0)", "")
    digits = re.sub(r"\D", "", raw)
    if digits.startswith("0044"):
        digits = "0" + digits[4:]
    elif digits.startswith("44") and len(digits) == 12:
        digits = "0" + digits[2:]
    if not digits.startswith("0") or len(digits) not in (10, 11) or digits[1] not in "123578":
        return None
    d = digits
    if len(d) == 10:
        return f"{d[:5]} {d[5:]}"
    if d.startswith("02"):
        return f"{d[:3]} {d[3:7]} {d[7:]}"            # 020 7946 0000
    if d.startswith(("03", "08")):
        return f"{d[:4]} {d[4:7]} {d[7:]}"            # 0800 123 4567
    if d.startswith("07"):
        return f"{d[:5]} {d[5:]}"                     # 07700 900123
    if d[2] == "1" or d[3] == "1":
        return f"{d[:4]} {d[4:7]} {d[7:]}"            # 0121 234 5678
    return f"{d[:5]} {d[5:]}"                         # 01922 123456


def extract_phones(soup: BeautifulSoup, html: str) -> List[Tuple[str, int]]:
    """Returns (phone, weight). Clickable tel: links count more than plain text."""
    out: List[Tuple[str, int]] = []
    for a in soup.select('a[href^="tel:" i], a[href^="callto:" i]'):
        ph = normalise_uk_phone(a["href"].split(":", 1)[1])
        if ph:
            out.append((ph, 3))
    for script in soup(["script", "style", "noscript"]):
        script.decompose()
    for raw in PHONE_TEXT_RE.findall(soup.get_text(" ")):
        ph = normalise_uk_phone(raw)
        if ph:
            out.append((ph, 1))
    return out


def _sim(a: str, b: str) -> float:
    ta, tb = set(distinctive_name_tokens(a or "")), set(distinctive_name_tokens(b or ""))
    if not ta or not tb:
        return 0.0
    return len(ta & tb) / max(len(ta), len(tb))


def _free_get_json(url: str, **kwargs) -> Optional[Any]:
    try:
        resp = requests.get(url, headers={**FREE_HEADERS, **kwargs.pop("headers", {})}, timeout=kwargs.pop("timeout", 10), **kwargs)
        if resp.status_code != 200:
            return None
        return resp.json()
    except (requests.exceptions.RequestException, ValueError):
        return None


def dns_has(domain: str, rtype: str) -> Optional[bool]:
    """True/False if the domain has records of this type (Google DNS-over-HTTPS, free). None if unknown."""
    key = f"dns:{domain}:{rtype}"
    if key not in _FREE_CACHE:
        data = _free_get_json("https://dns.google/resolve", params={"name": domain, "type": rtype}, timeout=6)
        if data is None:
            _FREE_CACHE[key] = None
        elif data.get("Status") == 3:  # NXDOMAIN: the domain doesn't exist
            _FREE_CACHE[key] = False
        else:
            _FREE_CACHE[key] = any(a.get("type") in (15 if rtype == "MX" else 1, 5) for a in (data.get("Answer") or []))
    return _FREE_CACHE[key]


def email_domain_ok(email: str) -> Optional[bool]:
    """Can this address receive mail? False only when DNS says the domain has no mail server at all."""
    domain = (email or "").rsplit("@", 1)[-1].lower()
    if not domain:
        return False
    mx = dns_has(domain, "MX")
    if mx is not False:
        return mx
    return dns_has(domain, "A")  # Mail can still be delivered to the domain's A record


def filter_deliverable(emails: List[str]) -> Tuple[List[str], List[str]]:
    """(kept, dropped): drops addresses whose domain can't receive email (typos, dead domains)."""
    kept, dropped = [], []
    for e in emails:
        (dropped if email_domain_ok(e) is False else kept).append(e)
    return kept, dropped


GENERIC_EMAIL_PREFIXES = {
    "info", "information", "enquiries", "enquiry", "enq", "sales", "lettings", "letting",
    "rentals", "lets", "office", "admin", "administration", "contact", "contactus",
    "mail", "post", "reception", "frontdesk", "support", "help", "hello", "hi", "team",
    "accounts", "account", "finance", "billing", "invoices", "payments", "bookings",
    "booking", "appointments", "appts", "careers", "jobs", "recruitment", "hr",
    "marketing", "newsletter", "news", "press", "media", "privacy", "dpo", "data",
    "gdpr", "complaints", "feedback", "service", "services", "customerservice",
    "customerservices", "general", "manager", "management", "partners", "property",
    "properties", "valuations", "valuation", "maintenance", "repairs", "lettingsteam",
    "salesteam", "dental", "dentist", "surgery", "practice", "practicemanager",
    "clinic", "patients", "patient", "law", "legal", "conveyancing", "probate",
    "family", "tax", "payroll", "bookkeeping", "audit", "web", "webmaster", "website",
    "it", "tech", "office1", "branch", "new", "newbusiness", "referrals", "clients",
}


def first_name_from_email(email: str) -> Optional[str]:
    """'david.mann@x.co.uk' -> 'David'. Returns None for inboxes like info@ or accounts@."""
    prefix = email.split("@", 1)[0].lower()
    compact = re.sub(r"[^a-z]", "", prefix)
    if not compact or compact in GENERIC_EMAIL_PREFIXES:
        return None
    first = re.split(r"[._\-]", prefix)[0]
    first = re.sub(r"[^a-z]", "", first)
    # Must look like a first name: letters only, 3-12 chars, not a generic word
    if 3 <= len(first) <= 12 and first not in GENERIC_EMAIL_PREFIXES and first.isalpha():
        # 'dmann' style (initial + surname) can't be trusted as a first name
        has_separator = any(sep in prefix for sep in "._-")
        if not has_separator:
            if len(first) > 8:
                return None
            # Two leading consonants that rarely start a first name = initial + surname ('dmann', 'pbywater')
            vowels = set("aeiouy")
            ok_clusters = {"br", "ch", "cl", "cr", "dr", "fl", "fr", "gl", "gr", "kr",
                           "ph", "pr", "sc", "sh", "st", "th", "tr", "bl", "chr", "sk"}
            if first[0] not in vowels and first[1] not in vowels and first[:2] not in ok_clusters:
                return None
        return first.capitalize()
    return None



CAREERS_RE = re.compile(r"\b(careers?|jobs?|vacanc(?:y|ies)|join (?:us|our team|the team)|work (?:for|with) us|recruitment)\b", re.I)


def find_careers_page(soup: BeautifulSoup, root: str) -> Optional[str]:
    """The site's own vacancies page, if it links to one (it may sit on a recruitment sub-domain)."""
    for a in soup.find_all("a", href=True):
        text = a.get_text(" ", strip=True)
        href = urljoin(root + "/", a["href"].strip())
        if not href.startswith("http") or len(text) > 60:
            continue
        path = urlparse(href).path.replace("-", " ").replace("_", " ").replace("/", " ")
        same_site = domain_of(href) == domain_of(root)
        if CAREERS_RE.search(text) or (same_site and CAREERS_RE.search(path)):
            return href.split("#")[0]
    return None


class ContactFinder:
    def __init__(self) -> None:
        self.session = requests.Session()
        self.session.headers.update({
            "User-Agent": ("Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36"
                           " (KHTML, like Gecko) Chrome/124.0.0.0 Safari/537.36"),
            "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
            "Accept-Language": "en-GB,en;q=0.9",
        })

    def _fetch_html(self, url: str, timeout: int = 7) -> Optional[Tuple[str, str]]:
        """GETs a page. Returns (final_url_after_redirects, html) or None."""
        try:
            resp = self.session.get(url, timeout=timeout, allow_redirects=True)
            ctype = resp.headers.get("Content-Type", "").lower()
            if resp.status_code == 200 and ("html" in ctype or not ctype):
                return resp.url, resp.text
        except requests.exceptions.RequestException:
            pass
        return None

    def _search_duckduckgo(self, query: str) -> Tuple[List[str], Optional[str]]:
        url = f"https://html.duckduckgo.com/html/?q={quote_plus(query)}"
        try:
            resp = self.session.get(url, timeout=7)
        except requests.exceptions.RequestException:
            return [], "DuckDuckGo unreachable"
        if resp.status_code != 200 or "anomaly" in resp.text.lower()[:5000]:
            return [], "DuckDuckGo blocked the request"
        soup = BeautifulSoup(resp.text, "html.parser")
        urls: List[str] = []
        for a in soup.select("a.result__a[href]"):
            href = a["href"]
            if "uddg=" in href:
                href = unquote(parse_qs(urlparse(href).query).get("uddg", [""])[0])
            if href.startswith("//"):
                href = "https:" + href
            urls.append(href)
        if not urls:  # Older markup: display URL only
            for span in soup.select(".result__url"):
                urls.append("https://" + span.get_text().strip())
        return urls, None

    def _search_bing(self, query: str) -> Tuple[List[str], Optional[str]]:
        url = f"https://www.bing.com/search?q={quote_plus(query)}&setlang=en-GB&cc=GB"
        try:
            resp = self.session.get(url, timeout=7)
        except requests.exceptions.RequestException:
            return [], "Bing unreachable"
        if resp.status_code != 200:
            return [], "Bing blocked the request"
        soup = BeautifulSoup(resp.text, "html.parser")
        urls: List[str] = []
        for a in soup.select("li.b_algo h2 a[href]"):
            href = a["href"]
            if "bing.com/ck/a" in href:  # Bing tracking wrapper: u=a1<base64url>
                u = parse_qs(urlparse(href).query).get("u", [""])[0]
                if u.startswith("a1"):
                    try:
                        b64 = u[2:] + "=" * (-len(u[2:]) % 4)
                        href = base64.urlsafe_b64decode(b64).decode("utf-8", "ignore")
                    except Exception:
                        continue
            urls.append(href)
        return urls, None

    def _score_candidate(
        self, domain: str, html: str, company_name: str,
        company_number: Optional[str], postcode: Optional[str], town: Optional[str],
    ) -> Tuple[int, List[str]]:
        """Scores how likely a site belongs to this company. Returns (score, reasons)."""
        score, reasons = 0, []
        tokens = distinctive_name_tokens(company_name)
        compact = "".join(tokens)
        label = domain_label(domain)

        # 1. Domain vs company name
        if compact and len(compact) >= 4 and (compact in label or (len(label) >= 5 and label in compact)):
            score += 45
            reasons.append("domain matches company name")
        else:
            hits = [t for t in tokens if len(t) >= 3 and t in label]
            if hits:
                score += min(15 * len(hits), 30)
                reasons.append(f"domain contains '{', '.join(hits)}'")

        soup = BeautifulSoup(html, "html.parser")
        title = (soup.title.get_text(" ", strip=True) if soup.title else "").lower()
        og = soup.find("meta", attrs={"property": "og:site_name"})
        if og and og.get("content"):
            title += " " + og["content"].lower()
        text = soup.get_text(" ", strip=True)
        text_l = text.lower()
        text_compact = re.sub(r"\s+", "", text_l)

        # 2. Page title / site name
        title_hits = [t for t in tokens if len(t) >= 3 and t in title]
        if title_hits:
            score += min(10 * len(title_hits), 20)
            reasons.append("name in page title")

        # 3. UK companies must show their registered number on their website
        if company_number:
            num = company_number.lstrip("0")
            if re.search(rf"(?<!\d)0*{re.escape(num)}(?!\d)", text_compact) and len(num) >= 5:
                score += 50
                reasons.append(f"company number {company_number} shown on site")

        # 4. Legal name / location on page
        legal = re.sub(r"\s+", " ", company_name.lower()).strip()
        if legal and legal in text_l:
            score += 20
            reasons.append("full legal name on site")
        if postcode and postcode.replace(" ", "").lower() in text_compact:
            score += 15
            reasons.append(f"registered postcode {postcode} on site")
        elif town and len(town) > 3 and town.lower() in text_l:
            score += 5
            reasons.append(f"mentions {town}")
        return score, reasons

    def auto_discover_website(
        self,
        company_name: str,
        location: Optional[str] = None,
        company_number: Optional[str] = None,
        postcode: Optional[str] = None,
        places_website: Optional[str] = None,
        trading_name: Optional[str] = None,
        listing_source: str = "Google Maps",
    ) -> Dict[str, Any]:
        """Finds the firm's own website. Returns url, confidence, reasons and notes."""
        places_domain = domain_of(places_website) if places_website else None
        notes: List[str] = []
        clean_name = " ".join(w for w in re.sub(r"[^\w&' ]", " ", company_name).split()
                              if w.upper() not in LEGAL_SUFFIX_WORDS)
        query = f"{clean_name} {location or ''}".strip()

        # A. Search engines (DuckDuckGo, then Bing as a fallback)
        search_urls: List[str] = []
        engines = () if places_domain else (self._search_duckduckgo, self._search_bing)  # Listed site: no need to search
        for engine in engines:
            urls, err = engine(query)
            if err:
                notes.append(err)
            search_urls.extend(urls)
            if urls:
                break

        candidates: List[str] = []
        for u in search_urls:
            d = domain_of(u)
            if d and not is_blocked_domain(d) and d not in candidates:
                candidates.append(d)
        candidates = candidates[:6]

        # B. Domain guesses (works even when search engines block us)
        guessed_only: Set[str] = set()
        for guess in guess_domains(company_name) + (guess_domains(trading_name) if trading_name else []):
            if guess not in candidates:
                candidates.append(guess)
                guessed_only.add(guess)
        # The Google Maps listing's own website goes first
        if places_domain and not is_blocked_domain(places_domain):
            candidates = [places_domain] + [c for c in candidates if c != places_domain]

        # C. Fetch & score candidates in parallel
        rejected_guesses: List[str] = []

        def check(domain: str):
            page = self._fetch_html(f"https://{domain}") or self._fetch_html(f"http://{domain}")
            if not page:
                return None
            final_url, html = page
            final_domain = domain_of(final_url) or domain
            if is_blocked_domain(final_domain):
                return None
            score, reasons = self._score_candidate(
                final_domain, html, company_name, company_number, postcode, location
            )
            if trading_name:
                t_score, t_reasons = self._score_candidate(
                    final_domain, html, trading_name, company_number, postcode, location
                )
                if t_score > score:
                    score, reasons = t_score, t_reasons
            on_listing = bool(places_domain and final_domain in (places_domain, "www." + places_domain))
            if on_listing:
                score += 35
                reasons = [f"website on the firm's {listing_source} listing"] + reasons
            elif domain in guessed_only:
                # A guessed address (e.g. elliott.com) must prove it's this firm: a matching name in the
                # web address or page title isn't enough, since big unrelated sites share common names.
                strong = ("company number", "full legal name", "registered postcode", "mentions ")
                if not any(r.startswith(strong) for r in reasons):
                    rejected_guesses.append(final_domain)
                    return None
            return final_url, final_domain, score, reasons

        results = []
        with ThreadPoolExecutor(max_workers=6) as pool:
            for res in pool.map(check, candidates):
                if res:
                    results.append(res)

        if not results:
            if places_website and places_domain and not is_blocked_domain(places_domain):
                notes.append(f"Website didn't respond to us, but it's on the firm's {listing_source} listing")
                parsed_p = urlparse(places_website if "://" in places_website else "https://" + places_website)
                return {"url": f"{parsed_p.scheme}://{parsed_p.netloc}", "confidence": "Medium",
                        "reasons": [f"website on the firm's {listing_source} listing"], "notes": notes}
            if rejected_guesses:
                notes.append("Ignored " + ", ".join(sorted(set(rejected_guesses))[:3])
                             + ": nothing on the site ties it to this company")
            else:
                notes.append("No candidate website responded")
            return {"url": None, "confidence": None, "reasons": [], "notes": notes}

        results.sort(key=lambda r: r[2], reverse=True)
        final_url, final_domain, score, reasons = results[0]
        if score < 35:
            notes.append(f"Best candidate {final_domain} scored too low to trust")
            return {"url": None, "confidence": None, "reasons": reasons, "notes": notes,
                    "rejected": final_domain}

        confidence = "High" if score >= 80 else "Medium" if score >= 55 else "Low"
        parsed = urlparse(final_url)
        return {
            "url": f"{parsed.scheme}://{parsed.netloc}",
            "confidence": confidence,
            "reasons": reasons,
            "notes": notes,
        }

    def _find_contact_pages(self, soup: BeautifulSoup, root: str) -> List[str]:
        root_host = domain_of(root)
        ranked: List[Tuple[int, str]] = []
        for a in soup.find_all("a", href=True):
            href = urljoin(root + "/", a["href"].strip())
            if not href.startswith("http") or domain_of(href) != root_host:
                continue
            path_and_text = (urlparse(href).path + " " + a.get_text(" ", strip=True)).lower()
            for rank, hint in enumerate(CONTACT_PAGE_HINTS):
                if hint in path_and_text:
                    clean = href.split("#")[0].rstrip("/")
                    if clean != root.rstrip("/"):
                        ranked.append((rank, clean))
                    break
        seen, pages = set(), []
        for _, url in sorted(ranked):
            if url not in seen:
                seen.add(url)
                pages.append(url)
        return pages[:4]

    def scrape_contact_channels(self, base_url: str, names: Optional[List[str]] = None) -> Dict[str, Any]:
        """Emails and phones from the firm's site: home page, contact/about/team pages, then (if still no email)
        privacy, terms and the usual contact addresses. `names` (company / trading name) lets an email on a
        different domain count when it's clearly the firm's own, e.g. kieran@klmtyres.co.uk on millomtyrecentre.co.uk."""
        empty = {"emails": [], "other_emails": [], "phones": [], "description": "",
                 "resolved_url": None, "pages_checked": [], "notes": [],
                 "careers_url": None, "text": ""}
        if not base_url:
            return empty
        if not base_url.startswith("http"):
            base_url = f"https://{base_url}"
        names = [n for n in (names or []) if n]

        home = self._fetch_html(base_url)
        if not home and base_url.startswith("https://"):
            home = self._fetch_html("http://" + base_url[len("https://"):])
        if not home:
            return {**empty, "resolved_url": base_url}

        final_url, home_html = home
        parsed = urlparse(final_url)
        root = f"{parsed.scheme}://{parsed.netloc}"
        site_domain = domain_of(root)
        home_soup = BeautifulSoup(home_html, "html.parser")

        extra_pages = self._find_contact_pages(home_soup, root)
        if not extra_pages:
            extra_pages = [urljoin(root, p) for p in ("/contact", "/contact-us", "/about", "/about-us")]

        pages_html = [(final_url, home_html)]
        with ThreadPoolExecutor(max_workers=4) as pool:
            for url, page in zip(extra_pages, pool.map(self._fetch_html, extra_pages)):
                if page:
                    pages_html.append((page[0], page[1]))

        email_hits: Dict[str, int] = {}   # seen on the page itself (links, text, Cloudflare-protected)
        raw_hits: Set[str] = set()        # anywhere in the page source
        agencies: Set[str] = set()
        phone_scores: Dict[str, int] = {}
        description = ""
        notes: List[str] = []

        def read_pages(pages: List[Tuple[str, str]]) -> None:
            nonlocal description
            for _, html in pages:
                soup = BeautifulSoup(html, "html.parser")
                if not description:
                    for attrs in ({"name": "description"}, {"property": "og:description"}):
                        tag = soup.find("meta", attrs=attrs)
                        if tag and tag.get("content"):
                            description = tag["content"].strip()
                            break
                for em in extract_emails(soup, html):
                    email_hits[em] = email_hits.get(em, 0) + 1
                raw_hits.update(raw_html_emails(html))
                agencies.update(credited_domains(soup))
                for ph, weight in extract_phones(soup, html):
                    phone_scores[ph] = phone_scores.get(ph, 0) + weight

        def is_own(dom: str) -> bool:
            return bool(site_domain) and (dom == site_domain or dom.endswith("." + site_domain) or site_domain.endswith("." + dom))

        def sort_out() -> Tuple[List[str], List[str], List[str]]:
            own, freemail, other = [], [], []
            for em in sorted(set(email_hits) | raw_hits):
                dom = em.split("@", 1)[1]
                seen = em in email_hits
                if is_own(dom):
                    own.append(em)
                elif is_third_party_email(em, agencies - {site_domain}):
                    if seen:
                        other.append(em)
                elif domain_matches_business(dom, names):
                    own.append(em)
                elif dom in FREE_MAIL_DOMAINS:
                    if seen:
                        freemail.append(em)
                elif seen:
                    other.append(em)
            return own, freemail, other

        read_pages(pages_html)
        own, freemail, other = sort_out()

        # Still nothing: privacy/terms pages and the usual contact addresses often carry the email
        if not own and not freemail:
            fetched = {u.rstrip("/") for u, _ in pages_html} | {u.rstrip("/") for u in extra_pages}
            more: List[str] = []
            for a in home_soup.find_all("a", href=True):
                href = urljoin(root + "/", a["href"].strip()).split("#")[0].rstrip("/")
                label = (urlparse(href).path + " " + a.get_text(" ", strip=True)).lower()
                if domain_of(href) == site_domain and any(w in label for w in ("privacy", "terms", "legal", "gdpr", "imprint")):
                    more.append(href)
            more += [urljoin(root, p).rstrip("/") for p in ("/contact", "/contact-us", "/contactus", "/get-in-touch",
                                                           "/about", "/about-us", "/privacy-policy", "/privacy")]
            more = [u for u in dict.fromkeys(more) if u not in fetched][:6]
            if more:
                second: List[Tuple[str, str]] = []
                with ThreadPoolExecutor(max_workers=4) as pool:
                    for url, page in zip(more, pool.map(self._fetch_html, more)):
                        if page:
                            second.append((page[0], page[1]))
                read_pages(second)
                pages_html += second
                own, freemail, other = sort_out()

        # Last check for a lone address on another domain: does that domain lead back to this site?
        if not own and not freemail and other:
            for dom in list(dict.fromkeys(e.split("@", 1)[1] for e in other))[:2]:
                if self._domain_points_to(dom, site_domain):
                    moved = [e for e in other if e.split("@", 1)[1] == dom]
                    own += moved
                    other = [e for e in other if e not in moved]
                    notes.append(f"Email on {dom} accepted: that address's website leads back to {site_domain}")
                    break
        for em in own:
            dom = em.split("@", 1)[1]
            if not is_own(dom) and not any(dom in n for n in notes):
                notes.append(f"Email on {dom} accepted: the domain matches the business name")

        phones = sorted(phone_scores, key=lambda p: (-phone_scores[p], p))[:5]
        return {
            "emails": sorted(set(own)) + sorted(set(freemail)),
            "other_emails": sorted(set(other)),
            "phones": phones,
            "description": description,
            "resolved_url": root,
            "pages_checked": [u for u, _ in pages_html],
            "notes": notes,
            "careers_url": find_careers_page(home_soup, root),
            "text": " ".join(BeautifulSoup(h, "html.parser").get_text(" ", strip=True)[:20000] for _, h in pages_html[:4]),
        }

    def _domain_points_to(self, email_domain: str, site_domain: Optional[str]) -> bool:
        """True if the email's domain redirects to, or links to, the firm's website."""
        if not site_domain or any(m in email_domain for m in THIRD_PARTY_EMAIL_MARKERS):
            return False
        for url in (f"https://{email_domain}", f"https://www.{email_domain}"):
            page = self._fetch_html(url, timeout=5)
            if page:
                final_dom = domain_of(page[0]) or ""
                return final_dom == site_domain or site_domain in page[1][:300000]
        return False


# ======================================================================
# COMPANIES HOUSE
# ======================================================================

API = "https://api.company-information.service.gov.uk"
PAGE = "https://find-and-update.company-information.service.gov.uk/company/"

SIC_KINDS = {
    "Cars & motorsport": {"45111": "car dealer", "45112": "used car dealer", "45190": "vehicle dealer", "45200": "car repair",
                          "45320": "car parts", "45400": "motorcycle", "77110": "car rental"},
    "Computers & tech": {"95110": "computer repair", "95120": "phone repair", "47410": "computer", "47421": "mobile phone",
                         "62020": "it support"},
    "Shops & garden centres": {"47190": "shop", "47520": "hardware", "47640": "sports", "47650": "toys", "47610": "books",
                               "47760": "florist, garden or pet shop", "47789": "shop", "47110": "food shop"},
    "Cafes & restaurants": {"56101": "restaurant", "56102": "cafe", "47240": "bakery"},
    "Sports, leisure & kids' activities": {"93110": "sports facility", "93120": "sports club", "93130": "fitness",
                                           "93210": "amusement park", "93290": "leisure", "85510": "sports coaching"},
    "Offices & estate agents": {"68310": "estate agent", "69201": "accountant", "69202": "bookkeeper", "69102": "solicitor",
                                "66220": "insurance", "79110": "travel agency"},
}


class CompaniesHouseError(RuntimeError):
    pass


def _get(path: str, key: str, **params: Any) -> Optional[Dict[str, Any]]:
    """JSON, or None when Companies House has nothing (404)."""
    try:
        r = requests.get(API + path, auth=(key, ""), params=params, timeout=12)
    except requests.exceptions.RequestException as exc:
        raise CompaniesHouseError(f"Companies House didn't answer ({exc.__class__.__name__}).")
    if r.status_code == 404:
        return None
    if r.status_code != 200:
        raise CompaniesHouseError({
            401: "Companies House rejected the key. Check COMPANIES_HOUSE_KEY in Secrets.",
            429: "Companies House has had enough lookups for now. Try again in 5 minutes.",
        }.get(r.status_code, f"Companies House returned an error ({r.status_code})."))
    try:
        return r.json()
    except ValueError:
        raise CompaniesHouseError("Companies House sent something unreadable. Try again shortly.")


def _word(w: str) -> str:
    if not re.search(r"[AEIOUY]", w) and len(re.sub(r"\W", "", w)) <= 4:
        return w  # KLM, BMW, MG
    return w if w in ("MOT", "IT", "UK", "AMG") else w[:1] + w[1:].lower()


def friendly_name(legal: str) -> str:
    """'DAVE'S MG & MOT CENTRE LIMITED' -> 'Dave's MG & MOT Centre'"""
    name = re.sub(r"\b(LIMITED|LTD\.?|PLC|LLP|CYF)\s*$", "", (legal or "").strip(), flags=re.I).strip(" ,.")
    if not name.isupper():
        return name
    words = [_word(w) for w in name.split()]
    small = {"And", "Of", "The", "For", "At", "In"}
    return " ".join(w.lower() if i and w in small else w for i, w in enumerate(words))


def locate_many(postcodes: List[str]) -> Dict[str, Tuple[float, float]]:
    """Coordinates for up to a few hundred postcodes (postcodes.io, 100 at a time)."""
    out: Dict[str, Tuple[float, float]] = {}
    todo = sorted({re.sub(r"\s+", "", p).upper() for p in postcodes if p})
    for i in range(0, len(todo), 100):
        try:
            r = requests.post("https://api.postcodes.io/postcodes", json={"postcodes": todo[i:i + 100]}, timeout=15)
            rows = r.json().get("result") or [] if r.status_code == 200 else []
        except (requests.exceptions.RequestException, ValueError):
            rows = []
        for row in rows:
            res = row.get("result") or {}
            if res.get("latitude") is not None:
                out[re.sub(r"\s+", "", row["query"]).upper()] = (res["latitude"], res["longitude"])
    if todo and not out:
        raise CompaniesHouseError("Found companies, but couldn't work out where they are. Try again in a minute.")
    return out


def search(sector: str, town: str, key: str) -> List[Dict[str, Any]]:
    """Active companies of this type registered in the town, at least a year old."""
    data = _get("/advanced-search/companies", key, sic_codes=",".join(SIC_KINDS[sector]), location=town,
                company_status="active", incorporated_to=(date.today() - timedelta(days=365)).isoformat(), size=500)
    rows = []
    for it in (data or {}).get("items") or []:
        addr = it.get("registered_office_address") or {}
        if not addr.get("postal_code"):
            continue
        kind = next((SIC_KINDS[sector][s] for s in it.get("sic_codes") or [] if s in SIC_KINDS[sector]), "")
        rows.append({"number": it.get("company_number", ""), "legal": it.get("company_name", ""), "kind": kind,
                     "postcode": addr["postal_code"].upper(), "town": addr.get("locality", "")})
    return rows


NUMBER_RE = re.compile(r"(?:company|registered|registration|reg\.?|co\.?)\W{0,3}(?:in england(?: (?:and|&) wales)?\W{0,3})?"
                       r"(?:registration\W{0,3})?(?:number|no\.?|num|#)\W{0,6}(?:is\W{0,3})?((?:OC|SC)?\d{6,8})\b", re.I)


def number_on_site(text: str) -> Optional[str]:
    """UK companies have to show their registered number on their website: the surest match there is."""
    found = {m.upper() for m in NUMBER_RE.findall(text or "")}
    found = {n.zfill(8) if n.isdigit() else n for n in found}
    return found.pop() if len(found) == 1 else None  # Two different numbers: can't tell which is theirs


def _outcode(pc: str) -> str:
    pc = re.sub(r"\s+", "", pc or "").upper()
    return pc[:-3] if len(pc) > 4 else ""


def match_by_name(name: str, postcode: str, town: str, key: str) -> Optional[Tuple[str, bool]]:
    """(company number, sure?). 'Sure' needs the same name and the same postcode."""
    data = _get("/search/companies", key, q=name, items_per_page=20)
    best = None
    for it in (data or {}).get("items") or []:
        if it.get("company_status") != "active" or _sim(name, it.get("title", "")) < 0.75:
            continue
        addr = it.get("address") or {}
        pc = addr.get("postal_code", "")
        same_pc = bool(postcode) and re.sub(r"\s+", "", pc).upper() == re.sub(r"\s+", "", postcode).upper()
        nearby = (_outcode(pc) and _outcode(pc) == _outcode(postcode)) or (
            town and town.lower() in f"{addr.get('locality', '')} {it.get('address_snippet', '')}".lower())
        if same_pc:
            return it["company_number"], True
        if nearby and not best:
            best = it["company_number"], False
    return best


def _person(raw: str) -> str:
    """'BYWATER, Paul James' -> 'Paul Bywater'"""
    if "," not in raw:
        return raw.title()
    last, first = raw.split(",", 1)
    names = [w for w in first.replace(".", " ").split() if w.lower() not in
             ("mr", "mrs", "ms", "miss", "dr", "sir", "prof", "professor", "rev") and len(w) > 1]
    return " ".join(([names[0].title()] if names else []) + [last.strip().title()])


def ch_profile(number: str, key: str) -> Optional[Dict[str, Any]]:
    """The company, its directors, and which of them also own it."""
    co = _get(f"/company/{number}", key)
    if not co:
        return None
    officers = (_get(f"/company/{number}/officers", key, items_per_page=100) or {}).get("items") or []
    owners = set()
    for o in (_get(f"/company/{number}/persons-with-significant-control", key) or {}).get("items") or []:
        el = o.get("name_elements") or {}
        if not o.get("ceased_on") and el.get("surname"):
            owners.add(((el.get("forename") or "").split() or [""])[0].lower() + " " + el["surname"].lower())
    people = []
    for o in officers:
        if o.get("resigned_on") or o.get("officer_role") not in ("director", "llp-designated-member", "llp-member"):
            continue  # Skips secretaries and companies acting as directors
        name = _person(o.get("name", ""))
        if name and all(name != p["name"] for p in people):
            people.append({"name": name, "owner": name.lower() in owners, "since": (o.get("appointed_on") or "")[:4]})
    people.sort(key=lambda p: (not p["owner"], p["since"] or "9999"))
    return {"number": number, "legal": co.get("company_name", ""), "status": co.get("company_status", ""),
            "since": (co.get("date_of_creation") or "")[:4], "directors": people[:4], "director_count": len(people),
            "url": PAGE + number}


def enrich(b: Dict[str, Any], site_text: str, home_town: str, key: str) -> Tuple[Optional[Dict[str, Any]], str]:
    """(company details or None, note on how it was matched)."""
    number, sure, how = b.get("company_number") or "", True, "found through Companies House"
    if not number:
        number = number_on_site(site_text) or ""
        how = "its company number is on their website"
        if number and b.get("confidence") == "Low":
            sure = False  # Not certain the website is theirs
    if not number:
        hit = match_by_name(b["name"], b.get("postcode", ""), b.get("town") or home_town, key)
        if not hit:
            return None, "Companies House: no confident match (it may be a sole trader, or trade under another name)"
        number, sure = hit
        how = "same name and postcode" if sure else "same name and area, so check it's the right one"
    co = ch_profile(number, key)
    if not co:
        return None, f"Companies House: {number} wasn't found"
    co["sure"] = sure
    return co, f"Companies House: matched {co['legal']} ({how})"


def boss_first_name(co: Optional[Dict[str, Any]]) -> str:
    """Safe to greet by name only at a small firm we're sure about: at a big one the director won't read it."""
    if not co or not co.get("sure") or not co["directors"] or co.get("director_count", 9) > 3 or co.get("status") != "active":
        return ""
    first = co["directors"][0]["name"].split()[0]
    return first if len(first) > 1 else ""


# ======================================================================
# FINDING PLACES NEARBY
# ======================================================================

# ------------------------------------------------------------------
# What to look for. "osm" = OpenStreetMap tags (free). "google" = Google Maps searches (optional).
# ------------------------------------------------------------------
SECTORS: Dict[str, Dict[str, Any]] = {
    "Cars & motorsport": {
        "osm": [("shop", "car|car_parts|motorcycle|car_repair|tyres"), ("amenity", "car_wash|car_rental"),
                ("sport", "karting|motor|motocross")],
        "google": ["car dealership", "car valeting and detailing", "car parts shop", "go karting"],
    },
    "Computers & tech": {
        "osm": [("shop", "computer|electronics|mobile_phone|video_games|hifi"), ("craft", "electronics_repair")],
        "google": ["computer repair shop", "phone repair shop"],
    },
    "Shops & garden centres": {
        "osm": [("shop", "garden_centre|hardware|doityourself|pet|books|toys|clothes|shoes|gift|furniture|"
                         "department_store|variety_store|charity|convenience|supermarket|newsagent|greengrocer|"
                         "bicycle|sports|outdoor|florist|farm")],
        "google": ["garden centre", "independent shop", "bike shop"],
    },
    "Cafes & restaurants": {
        "osm": [("amenity", "cafe|restaurant|ice_cream|fast_food"), ("shop", "bakery|coffee")],
        "google": ["cafe", "family restaurant"],
    },
    "Sports, leisure & kids' activities": {
        "osm": [("leisure", "sports_centre|golf_course|horse_riding|trampoline_park|bowling_alley|indoor_play|"
                            "swimming_pool|miniature_golf"), ("tourism", "attraction|zoo|museum")],
        "google": ["soft play centre", "leisure centre", "children's activity club"],
    },
    "Offices & estate agents": {
        "osm": [("office", "estate_agent|accountant|insurance|it|lawyer|company"), ("shop", "estate_agent|travel_agency")],
        "google": ["estate agents", "accountants"],
    },
}

CAR_MAKES = ["Abarth", "Alfa Romeo", "Aston Martin", "Audi", "Bentley", "BMW", "BYD", "Citroen", "Cupra", "Dacia",
             "Ducati", "Ferrari", "Fiat", "Ford", "Harley-Davidson", "Honda", "Hyundai", "Jaguar", "Jeep", "Kia",
             "Lamborghini", "Land Rover", "Lexus", "Lotus", "Maserati", "Mazda", "McLaren", "Mercedes-Benz", "MG",
             "Mini", "Mitsubishi", "Morgan", "Nissan", "Peugeot", "Polestar", "Porsche", "Renault", "Rolls-Royce",
             "Saab", "SEAT", "Skoda", "Smart", "Subaru", "Suzuki", "Tesla", "Toyota", "Triumph", "Vauxhall",
             "Volkswagen", "Volvo", "Yamaha", "Kawasaki"]
_MAKE_LOOKUP = {re.sub(r"[^a-z]", "", m.lower()): m for m in CAR_MAKES}
_AMBIGUOUS_MAKES = {"Mini", "Smart", "Triumph", "Morgan", "Lotus", "Jeep"}  # Everyday words: need the business to be a dealer

# National names that recruit through their own website, so emailing the branch rarely works
CHAINS = {"halfords", "halfords autocentre", "kwik fit", "kwikfit", "ats", "ats euromaster", "hi-q", "national tyres",
          "enterprise", "europcar", "hertz", "tesco", "tesco express", "sainsbury's", "sainsbury's local", "asda",
          "aldi", "lidl", "morrisons", "co-op", "co-op food", "the co-operative food", "iceland", "waitrose", "spar",
          "one stop", "premier", "greggs", "costa", "costa coffee", "starbucks", "caffe nero", "caffè nero", "mcdonald's",
          "kfc", "burger king", "subway", "domino's", "domino's pizza", "pizza hut", "nando's", "wickes", "b&q",
          "screwfix", "toolstation", "currys", "argos", "next", "primark", "matalan", "tk maxx", "h&m", "new look",
          "pets at home", "dobbies", "home bargains", "b&m", "poundland", "the range", "dunelm", "sports direct",
          "jd sports", "decathlon", "waterstones", "wh smith", "whsmith", "boots", "superdrug", "ee", "o2",
          "vodafone", "three", "cex", "game", "smyths toys", "evans halshaw", "arnold clark", "we buy any car"}

GENERIC_NAMES = {"hand car wash", "car wash", "super hand car wash", "garage", "cafe", "arc", "ces", "shop", "restaurant"}

# These answered at different times when tested, so the app tries each in turn
OVERPASS_SERVERS = [
    "https://overpass.kumi.systems/api/interpreter",
    "https://overpass-api.de/api/interpreter",
    "https://overpass.private.coffee/api/interpreter",
]


class FinderError(RuntimeError):
    pass


# ------------------------------------------------------------------
# Distance and travel
# ------------------------------------------------------------------

def locate_postcode(postcode: str) -> Dict[str, Any]:
    pc = re.sub(r"\s+", "", postcode or "").upper()
    if not pc:
        raise FinderError("Add HOME_POSTCODE to Secrets (or type it on the My profile page).")
    data = _free_get_json(f"https://api.postcodes.io/postcodes/{pc}")
    res = (data or {}).get("result") or {}
    if not res.get("latitude"):
        raise FinderError(f"Couldn't look up the postcode {postcode}. Check it, or try again in a minute.")
    return {"postcode": res["postcode"], "lat": res["latitude"], "lon": res["longitude"],
            "town": res.get("admin_district") or ""}


def miles_between(lat1: float, lon1: float, lat2: float, lon2: float) -> float:
    r = 3958.8
    p1, p2 = math.radians(lat1), math.radians(lat2)
    a = (math.sin((p2 - p1) / 2) ** 2
         + math.cos(p1) * math.cos(p2) * math.sin(math.radians(lon2 - lon1) / 2) ** 2)
    return 2 * r * math.asin(math.sqrt(a))


ROAD_FACTOR = 1.3  # Roads wiggle: typical road distance compared with a straight line


def travel(crow_miles: float) -> Dict[str, Any]:
    road = crow_miles * ROAD_FACTOR
    return {"miles": round(road, 1), "walk": int(round(road / 3.0 * 60)), "cycle": max(1, int(round(road / 9.0 * 60)))}


def directions_url(home_postcode: str, biz: Dict[str, Any], mode: str = "transit") -> str:
    return ("https://www.google.com/maps/dir/?api=1"
            f"&origin={quote_plus(home_postcode)}&destination={biz['lat']},{biz['lon']}&travelmode={mode}")


# ------------------------------------------------------------------
# Work rules for school-age teenagers (checked December 2026, see README for sources)
# ------------------------------------------------------------------

def work_rule(biz: Dict[str, Any], school_age: bool) -> Tuple[str, str]:
    """('ok' | 'care' | 'no', plain-English note)."""
    if not school_age:
        return "ok", ""
    kind, name = (biz.get("kind") or "").lower(), (biz.get("name") or "").lower()
    if "fish and chip" in kind or re.search(r"\b(fish bar|fish and chips?|fish & chips?|chippy|fryer|fisheries)\b", name):
        return "no", "Wolverhampton Council doesn't allow school-age children to work in fish and chip shops."
    if re.search(r"\b(pub|bar|betting|butcher|petrol|fuel)\b", kind) or "butcher" in name:
        return "no", "This type of workplace isn't open to school-age children."
    if any(w in kind for w in ("car repair", "tyres", "mechanic")):
        return "care", "Ask about car washing, tidying or the front desk. Workshops may count as industrial sites, so the council should confirm."
    if kind in ("cafe", "restaurant", "fast food", "bakery", "ice cream", "coffee") or "restaurant" in kind:
        return "care", "Front of house (tables, counter) rather than the kitchen, and no serving alcohol."
    return "ok", ""


# ------------------------------------------------------------------
# Free source: OpenStreetMap
# ------------------------------------------------------------------

def _overpass(query: str) -> List[Dict[str, Any]]:
    problems = []
    for server in OVERPASS_SERVERS:
        host = server.split("/")[2]
        try:
            resp = requests.post(server, data={"data": query}, headers=FREE_HEADERS, timeout=(5, 35))
            if resp.status_code != 200:
                problems.append(f"{host}: {resp.status_code}")
                continue
            body = resp.json()  # A busy server answers with a web page instead, which lands in ValueError
            if "runtime error" in str(body.get("remark", "")):
                problems.append(f"{host}: busy")
                continue
            return body.get("elements", [])
        except ValueError:
            problems.append(f"{host}: busy")
        except requests.exceptions.RequestException as exc:
            problems.append(f"{host}: {exc.__class__.__name__}")
    raise FinderError("The free map servers are all busy (" + "; ".join(problems) + "). Wait a minute and search again.")


def build_osm_query(sectors: List[str], home: Dict[str, Any], radius_miles: float) -> str:
    dlat = radius_miles / 69.0
    dlon = radius_miles / (69.0 * math.cos(math.radians(home["lat"])))
    bbox = f"{home['lat'] - dlat:.4f},{home['lon'] - dlon:.4f},{home['lat'] + dlat:.4f},{home['lon'] + dlon:.4f}"
    parts = [f'nwr["{key}"~"^({vals})$"]["name"];' for s in sectors for key, vals in SECTORS[s]["osm"]]
    return f"[out:json][timeout:30][bbox:{bbox}];({''.join(parts)});out center tags;"


def _sector_for(tags: Dict[str, str], sectors: List[str]) -> Tuple[Optional[str], str]:
    for s in sectors:
        for key, vals in SECTORS[s]["osm"]:
            if tags.get(key) in vals.split("|"):
                kind = tags[key].replace("_", " ")
                if kind == "car":
                    kind = "car dealer"
                if "fish" in tags.get("cuisine", ""):
                    kind = "fish and chip shop"
                return s, kind
    return None, ""


def _make_from(text: str) -> Optional[str]:
    flat = re.sub(r"[^a-z]", "", (text or "").lower())
    if flat in _MAKE_LOOKUP:
        return _MAKE_LOOKUP[flat]
    if flat.startswith("mercedes"):
        return "Mercedes-Benz"
    return None


def makes_in_name(name: str) -> List[str]:
    hits = []
    low = " " + re.sub(r"[^a-z0-9]+", " ", (name or "").lower()) + " "
    for m in CAR_MAKES:
        if m not in _AMBIGUOUS_MAKES and " " + re.sub(r"[^a-z0-9]+", " ", m.lower()) + " " in low:
            hits.append(m)
    if " mercedes " in low and "Mercedes-Benz" not in hits:
        hits.append("Mercedes-Benz")
    return hits


def is_chain(name: str, brand: str = "") -> bool:
    if brand and _make_from(brand.split(";")[0]):
        brand = ""  # A car make isn't an employer: "Audi" dealers are run by local or regional groups
    if brand:
        return True
    low = (name or "").lower().strip()
    return low in CHAINS or any(low.startswith(x + " ") for x in CHAINS if len(x) > 4) or "evans halshaw" in low


def _record(**kw: Any) -> Dict[str, Any]:
    base = {"id": "", "name": "", "sector": "", "kind": "", "lat": 0.0, "lon": 0.0, "miles": 0.0, "walk": 0, "cycle": 0,
            "address": "", "postcode": "", "town": "", "website": "", "phone": "", "emails": [], "other_emails": [],
            "chain": False, "makes": [], "dealer": False, "source": "", "careers_url": "", "confidence": "",
            "reasons": [], "notes": [], "looked_up": False, "contact_name": "", "email": "",
            "place": "confirmed", "company_number": "", "company": None}
    base.update(kw)
    return base


def search_osm(sectors: List[str], home: Dict[str, Any], radius_miles: float) -> List[Dict[str, Any]]:
    out = []
    for el in _overpass(build_osm_query(sectors, home, radius_miles)):
        tags = el.get("tags") or {}
        lat = el.get("lat") or (el.get("center") or {}).get("lat")
        lon = el.get("lon") or (el.get("center") or {}).get("lon")
        if lat is None or not tags.get("name") or tags.get("access") == "private" or "BCLM" in tags.get("operator", ""):
            continue  # "private"/BCLM = replica shops inside the Black Country Living Museum
        sector, kind = _sector_for(tags, sectors)
        t = travel(miles_between(home["lat"], home["lon"], lat, lon))
        if not sector or t["miles"] > radius_miles:
            continue
        brand = tags.get("brand", "")
        makes = [m for m in (_make_from(b) for b in brand.split(";")) if m] or (
            makes_in_name(tags["name"]) if sector == "Cars & motorsport" else [])
        phone = (tags.get("phone") or tags.get("contact:phone") or "").split(";")[0]
        email = clean_email((tags.get("email") or tags.get("contact:email") or "").split(";")[0])
        site = tags.get("website") or tags.get("contact:website") or ""
        if site and not site.startswith("http"):
            site = "https://" + site
        out.append(_record(
            id=f"osm-{el['type'][0]}{el['id']}", name=tags["name"].strip(), sector=sector, kind=kind, lat=lat, lon=lon,
            address=" ".join(x for x in (tags.get("addr:housenumber"), tags.get("addr:street")) if x),
            postcode=tags.get("addr:postcode", ""), town=tags.get("addr:city", ""), website=site,
            phone=normalise_uk_phone(phone) or "", emails=[email] if email else [], email=email or "",
            chain=is_chain(tags["name"], brand), makes=makes[:2], dealer=tags.get("shop") in ("car", "motorcycle"),
            source="OpenStreetMap", **t))
    return out


# ------------------------------------------------------------------
# Optional source: Google Maps (needs GOOGLE_PLACES_API_KEY)
# ------------------------------------------------------------------
PLACES_URL = "https://places.googleapis.com/v1/places:searchText"
PLACES_FIELDS = ",".join("places." + f for f in (
    "id", "displayName", "websiteUri", "nationalPhoneNumber", "formattedAddress", "businessStatus", "location",
    "primaryTypeDisplayName", "primaryType"))


def _places(body: Dict[str, Any], key: str) -> List[Dict[str, Any]]:
    try:
        resp = requests.post(PLACES_URL, json={"regionCode": "GB", "languageCode": "en-GB", **body}, timeout=10,
                             headers={"X-Goog-Api-Key": key, "X-Goog-FieldMask": PLACES_FIELDS})
    except requests.exceptions.RequestException as exc:
        raise FinderError(f"Google Maps didn't answer ({exc.__class__.__name__}).")
    if resp.status_code != 200:
        hint = {403: "the key isn't allowed. Turn on Places API (New) for it", 429: "today's quota is used up"}.get(
            resp.status_code, "check the key")
        raise FinderError(f"Google Maps lookup failed ({resp.status_code}): {hint}.")
    return [p for p in resp.json().get("places", []) if p.get("businessStatus", "OPERATIONAL") == "OPERATIONAL"
            and (p.get("location") or {}).get("latitude") is not None]


def _split_uk_address(addr: str) -> Tuple[str, str]:
    m = re.search(r"\b([A-Z]{1,2}\d[A-Z\d]? ?\d[A-Z]{2})\b", addr or "")
    pc = m.group(1) if m else ""
    street = re.sub(r",?\s*UK$", "", addr or "").replace(pc, "").strip(" ,")
    return street, pc


def search_google(sectors: List[str], home: Dict[str, Any], radius_miles: float, key: str,
                  allowance: int) -> Tuple[List[Dict[str, Any]], int]:
    """Returns (businesses, lookups used). One lookup = up to 20 businesses."""
    out, used = [], 0
    dlat = radius_miles / 69.0
    dlon = radius_miles / (69.0 * math.cos(math.radians(home["lat"])))
    box = {"rectangle": {"low": {"latitude": home["lat"] - dlat, "longitude": home["lon"] - dlon},
                         "high": {"latitude": home["lat"] + dlat, "longitude": home["lon"] + dlon}}}
    for s in sectors:
        for q in SECTORS[s]["google"]:
            if used >= allowance:
                return out, used
            used += 1
            for p in _places({"textQuery": q, "pageSize": 20, "locationRestriction": box}, key):
                lat, lon = p["location"]["latitude"], p["location"]["longitude"]
                t = travel(miles_between(home["lat"], home["lon"], lat, lon))
                if t["miles"] > radius_miles:
                    continue
                name = (p.get("displayName") or {}).get("text", "")
                street, pc = _split_uk_address(p.get("formattedAddress", ""))
                kind = ((p.get("primaryTypeDisplayName") or {}).get("text") or q).lower()
                out.append(_record(
                    id="g-" + p.get("id", name), name=name, sector=s, kind=kind, lat=lat, lon=lon, address=street,
                    postcode=pc, website=p.get("websiteUri", ""), phone=normalise_uk_phone(p.get("nationalPhoneNumber", "")) or "",
                    chain=is_chain(name), makes=makes_in_name(name)[:2] if s == "Cars & motorsport" else [],
                    dealer="dealer" in kind, source="Google Maps", **t))
    return out, used


def search_companies(sectors: List[str], home: Dict[str, Any], radius_miles: float, key: str) -> List[Dict[str, Any]]:
    """Firms registered nearby. Their address is the registered office, not necessarily where they trade."""
    rows = []
    try:
        for s in sectors:
            rows += [(s, r) for r in search(s, home["town"], key)]
        spots = locate_many([r["postcode"] for _, r in rows])
    except CompaniesHouseError as exc:
        raise FinderError(str(exc))
    out, seen = [], set()
    for s, r in rows:
        spot = spots.get(re.sub(r"\s+", "", r["postcode"]))
        if not spot or r["number"] in seen:
            continue
        t = travel(miles_between(home["lat"], home["lon"], *spot))
        if t["miles"] > radius_miles:
            continue
        seen.add(r["number"])
        name = friendly_name(r["legal"])
        out.append(_record(id="ch-" + r["number"], name=name, sector=s, kind=r["kind"], lat=spot[0], lon=spot[1],
                           postcode=r["postcode"], town=r["town"], chain=is_chain(name), source="Companies House",
                           makes=makes_in_name(name)[:2] if s == "Cars & motorsport" else [], dealer="dealer" in r["kind"],
                           place="registered", company_number=r["number"], **t))
    return out


def google_match(biz: Dict[str, Any], key: str, home: Dict[str, Any]) -> Optional[Dict[str, Any]]:
    """The same business on Google Maps. If we know where it trades: within about 300 metres and a similar name.
    If we only have a registered office (or nothing), a closer name match anywhere within 10 miles of home."""
    known = biz["place"] == "confirmed" and bool(biz["lat"])
    at = biz if known else home
    bias = {"circle": {"center": {"latitude": at["lat"], "longitude": at["lon"]}, "radius": 500.0 if known else 12000.0}}
    body = {"textQuery": f"{biz['name']} {biz['town'] or 'Wolverhampton'}", "pageSize": 5, "locationBias": bias}
    for p in _places(body, key):
        spot = (p["location"]["latitude"], p["location"]["longitude"])
        near = miles_between(at["lat"], at["lon"], *spot) < (0.2 if known else 10)
        name = (p.get("displayName") or {}).get("text", "")
        if near and _sim(name, biz["name"]) >= (0.34 if known else 0.66):
            street, pc = _split_uk_address(p.get("formattedAddress", ""))
            return {"name": name, "website": p.get("websiteUri", ""), "address": street, "postcode": pc,
                    "phone": normalise_uk_phone(p.get("nationalPhoneNumber", "")) or "", "lat": spot[0], "lon": spot[1]}
    return None


def merge(lists: List[List[Dict[str, Any]]]) -> List[Dict[str, Any]]:
    """Joins sources: the same name within about 250 metres is one business. Nearest first."""
    merged: List[Dict[str, Any]] = []
    for biz in [b for lst in lists for b in lst]:
        # A registered office can be streets away from the shop itself, so those match on name over a wider area
        reach = 0.16 if biz["place"] == "confirmed" else 2.0
        need = 0.6 if biz["place"] == "confirmed" else 0.75
        twin = next((m for m in merged if m["id"] == biz["id"] or (
            miles_between(m["lat"], m["lon"], biz["lat"], biz["lon"]) < reach
            and m["place"] == "confirmed"
            and (m["name"].lower() == biz["name"].lower() or _sim(m["name"], biz["name"]) >= need))), None)
        if not twin:
            merged.append(dict(biz))
            continue
        if biz["place"] == "registered":
            twin["company_number"] = twin["company_number"] or biz["company_number"]
            continue  # Never let a registered office overwrite where they actually trade
        for k in ("website", "phone", "address", "postcode", "town", "email", "emails", "makes"):
            twin[k] = twin[k] or biz[k]
        twin["dealer"] = twin["dealer"] or biz["dealer"]
        twin["chain"] = twin["chain"] or biz["chain"]
    return sorted(merged, key=lambda b: b["miles"])


# ------------------------------------------------------------------
# Contact lookup for one business
# ------------------------------------------------------------------
_EMAIL_ORDER = ("jobs", "careers", "career", "recruitment", "hr", "vacancies", "work", "manager", "info", "hello",
                "enquiries", "enquiry", "contact", "contactus", "office", "admin", "reception", "mail", "shop", "team", "sales")
_EMAIL_AVOID = ("privacy", "dpo", "gdpr", "dataprotection", "accounts", "invoices", "press", "media", "complaints",
                "webmaster", "legal", "unsubscribe", "returns", "billing", "finance", "orders")


def best_email(emails: List[str]) -> str:
    def rank(e: str) -> Tuple[int, str]:
        local = e.split("@", 1)[0]
        flat = re.sub(r"[^a-z]", "", local)
        if any(flat.startswith(x) for x in _EMAIL_AVOID):
            return 99, e
        for i, word in enumerate(_EMAIL_ORDER):
            if flat == word or local.startswith((word + ".", word + "-", word + "_")):
                return i, e
        return 30, e
    ranked = sorted(emails, key=rank)
    return ranked[0] if ranked and rank(ranked[0])[0] < 99 else ""


def makes_on_site(text: str) -> List[str]:
    counts = []
    for m in CAR_MAKES:
        if m in _AMBIGUOUS_MAKES:
            continue
        n = len(re.findall(rf"\b{re.escape(m)}\b", text or ""))  # Case matters: a proper mention, not part of a word
        if n >= 2:
            counts.append((n, m))
    return [m for _, m in sorted(counts, reverse=True)[:2]]


def look_up(biz: Dict[str, Any], home: Dict[str, Any], google: Optional[Callable] = None,
            ch_key: str = "") -> Dict[str, Any]:
    """Fills in website, email, phone and vacancies page. `google` is a function that spends one Google lookup."""
    b = _record(**biz)  # Fills in anything missing from places saved by an earlier version
    b["looked_up"] = True
    notes: List[str] = []
    site, listed = b["website"], bool(b["website"])
    if b["chain"]:
        b["notes"] = ["National chain: these take applications through their own website, so there's no email to find."]
        return b
    if (not site or not b["phone"] or b["place"] != "confirmed") and google and b["name"].lower() not in GENERIC_NAMES:
        try:
            hit = google(b)
            if hit:
                notes.append(f"Google Maps: matched '{hit['name']}'")
                for k in ("website", "phone", "address", "postcode"):
                    b[k] = hit[k] if k in ("address", "postcode") and b["place"] != "confirmed" else (b[k] or hit[k])
                if b["place"] != "confirmed" or not b["lat"]:  # Now we know where they really are
                    b.update(place="confirmed", lat=hit["lat"], lon=hit["lon"],
                             **travel(miles_between(home["lat"], home["lon"], hit["lat"], hit["lon"])))
                site, listed = b["website"], bool(b["website"])
        except FinderError as exc:
            notes.append(str(exc))

    text = ""
    finder = ContactFinder()
    if site:
        d = domain_of(site) or ""
        if is_blocked_domain(d):
            notes.append(f"Their only listed page is on {d}, so there's no website to check")
            site = ""
        else:
            b["confidence"], b["reasons"] = "High", [f"website listed on {b['source'] if biz['website'] else 'Google Maps'}"]
    elif b["name"].lower() in GENERIC_NAMES or _make_from(b["name"]):
        notes.append("The name is too general to find the right website safely")
    else:
        found = finder.auto_discover_website(b["name"], location=b["town"] or home["town"],
                                             company_number=b["company_number"] or None, postcode=b["postcode"] or None)
        site = found.get("url") or ""
        b["confidence"], b["reasons"] = found.get("confidence") or "", found.get("reasons") or []
        notes += found.get("notes") or []

    if site:
        got = finder.scrape_contact_channels(site, names=[b["name"]])
        text = got.get("text") or ""
        b["website"] = got.get("resolved_url") or site if not listed else site
        if not got["pages_checked"]:
            notes.append("Their website didn't respond")
        emails, dead = filter_deliverable(got["emails"])
        if dead:
            notes.append("Skipped (can't receive email): " + ", ".join(dead[:2]))
        b["emails"] = list(dict.fromkeys(b["emails"] + emails))
        b["other_emails"] = got["other_emails"]
        if not b["phone"] and got["phones"]:
            b["phone"] = got["phones"][0]
        b["careers_url"] = got.get("careers_url") or ""
        if b["sector"] == "Cars & motorsport" and not b["makes"]:
            b["makes"] = makes_on_site(got.get("text", ""))
            b["makes_from_site"] = bool(b["makes"])
        notes += got.get("notes") or []
    if ch_key:
        try:
            if b["company_number"] or not (_make_from(b["name"]) or b["name"].lower() in GENERIC_NAMES):
                b["company"], note = enrich(b, text, home["town"], ch_key)
                notes.append(note)
        except CompaniesHouseError as exc:
            notes.append(str(exc))
    typed_in = biz.get("source") == "Added by you" and biz.get("email")
    b["email"] = typed_in or best_email(b["emails"])
    if b["email"]:
        # A name in the address itself (dave@) beats the director's
        b["contact_name"] = first_name_from_email(b["email"]) or (
            boss_first_name(b["company"]) if b["confidence"] != "Low" else "")
    b["notes"] = notes
    time.sleep(0.1)
    return b


def route(b: Dict[str, Any]) -> str:
    """The best way to approach this business."""
    if b["chain"]:
        return "Apply online"
    if b.get("email"):
        return "Email"
    if b.get("careers_url"):
        return "Apply online"
    if not b.get("looked_up"):
        return "Not checked yet"
    return "Pop in" if b.get("place", "confirmed") == "confirmed" else "Needs checking"


def apply_online_url(b: Dict[str, Any], town: str) -> str:
    return b.get("careers_url") or ("https://www.google.com/search?q="
                                    + quote_plus(f"{b['name']} careers part time {town} age 16"))


def google_search_url(b: Dict[str, Any], town: str) -> str:
    return "https://www.google.com/search?q=" + quote_plus(f"{b['name']} {town}")


# ======================================================================
# EMAILS, CV AND SENDING
# ======================================================================

# ------------------------------------------------------------------
# Profile. Private details (surname, phone, email, school) start blank: they come from Secrets or the My profile page.
# ------------------------------------------------------------------
DEFAULT_PROFILE: Dict[str, Any] = {
    "first_name": "Josh",
    "surname": "",
    "age": "16",
    "area": "Finchfield",
    "town": "Wolverhampton",
    "email": "",
    "phone": "",
    "school": "",
    "education": "",
    "stage": "",  # "school" = still in Year 11, "post16" = finished Year 11, "" = not answered yet
    "availability": "every other weekend (Saturday and Sunday) and after school on weekdays",
    "travel": "on foot or by bus",
    "strengths": "Confident and polite talking to adults and customers\n"
                 "Reliable timekeeping and a professional attitude\n"
                 "Patient and supportive, including with younger children\n"
                 "Keen computer technician who picks up new systems quickly\n"
                 "Detailed knowledge of cars, manufacturers and motorsport",
    "exp_title": "Classroom support, first school",
    "exp_when": "Over a few weeks",
    "exp_points": "Helped to coordinate lessons and assisted the teacher in the classroom\n"
                  "Supported children with their maths and English work\n"
                  "Helped run PE activities for children with special educational needs\n"
                  "Turned up on time, followed instructions and worked as part of a school team",
    "interests": "Cars and motorsport, computers and technology, politics and current affairs",
    "referee": "",
}


def full_name(p: Dict[str, Any]) -> str:
    return f"{p['first_name']} {p['surname']}".strip()


def lines(text: str) -> List[str]:
    return [x.strip(" -•\t") for x in (text or "").splitlines() if x.strip(" -•\t")]


# ------------------------------------------------------------------
# What Josh says to each type of business
# ------------------------------------------------------------------
PITCH: Dict[str, Dict[str, Any]] = {
    "Cars & motorsport": {
        "subject": "Weekend or after-school help at {biz}?",
        "why": "Cars are what I'm most passionate about. I follow motorsport closely, I know the manufacturers and their "
               "ranges really well, and {hook}",
        "hook": "I'd love to learn how a business like yours works.",
        "duties": "washing and valeting cars, keeping the place tidy, welcoming customers or helping in the office",
        "cv": "with a real passion for cars and motorsport, and detailed knowledge of manufacturers and their models",
        "help": ["Washing, valeting and preparing cars", "Keeping the showroom and cars looking their best",
                 "Welcoming customers and answering simple questions", "Office help: filing, stock lists, updating records"],
        "first": "cars",
    },
    "Computers & tech": {
        "subject": "Weekend or after-school help at {biz}?",
        "why": "I'm a keen computer technician and technology is something I spend a lot of my own time on. I'd love to learn "
               "more from people who do it for a living.",
        "duties": "booking in repairs, helping customers, testing equipment, or keeping stock and the workshop organised",
        "cv": "and a keen computer technician who enjoys solving problems and explaining things clearly",
        "help": ["Welcoming customers and booking in repairs", "Testing and setting up equipment",
                 "Organising stock and parts", "Explaining technology in plain English"],
        "first": "computer",
    },
    "Shops & garden centres": {
        "subject": "Weekend or after-school help at {biz}?",
        "why": "I'd like to get some proper experience of working with customers, and I'd much rather do that somewhere local "
               "to me.",
        "duties": "stocking shelves, serving customers, carrying things to cars or keeping the shop tidy",
        "cv": "looking for a first job in a local shop, where being friendly and dependable matters",
        "help": ["Serving and helping customers", "Stocking and tidying shelves", "Deliveries, unpacking and stockroom work",
                 "Opening up, closing down and cleaning"],
        "first": "talking",
    },
    "Cafes & restaurants": {
        "subject": "Weekend or after-school help at {biz}?",
        "why": "I enjoy talking to people of all ages, and I'd like to work somewhere friendly and busy where I can learn "
               "quickly.",
        "duties": "clearing and setting tables, taking orders, serving at the counter or helping to tidy up",
        "cv": "who is friendly, polite and comfortable chatting to customers of all ages",
        "help": ["Clearing, setting and serving tables", "Taking orders and helping at the counter",
                 "Keeping the front of house clean and tidy", "Staying calm and polite when it's busy"],
        "first": "talking",
    },
    "Sports, leisure & kids' activities": {
        "subject": "Weekend or after-school help at {biz}?",
        "why": "I've already helped to run PE activities for children, including children with special educational needs, and "
               "I really enjoyed it. I'd love to do more of that sort of thing.",
        "duties": "setting up activities, helping with children's sessions, working on reception or keeping things tidy",
        "cv": "with experience of supporting children in the classroom and in PE, including children with special "
              "educational needs",
        "help": ["Setting up and packing away activities", "Supporting children's sessions and parties",
                 "Welcoming visitors at reception", "Being patient and encouraging with younger children"],
        "first": "patient",
    },
    "Offices & estate agents": {
        "subject": "Weekend or after-school help at {biz}?",
        "why": "I'm confident talking to adults, good with computers and interested in politics and current affairs, so I think "
               "I'd fit in well in a professional office.",
        "duties": "filing, scanning, data entry, answering the door or helping with leaflets and displays",
        "cv": "who is confident with adults, good with computers and interested in how businesses work",
        "help": ["Filing, scanning and data entry", "Greeting visitors", "Helping colleagues with everyday computer jobs",
                 "Leaflets, displays and general errands"],
        "first": "talking",
    },
}


def tidy_name(name: str) -> str:
    """'BRINDLEY KIA LTD' -> 'Brindley Kia'; drops Google-style extras after a dash or pipe."""
    name = re.split(r"\s+[|–—-]\s+", name or "")[0]
    name = re.sub(r"\b(limited|ltd\.?|plc|llp)\s*$", "", name, flags=re.I).strip(" ,.")
    return friendly_name(name)


def car_hook(b: Dict[str, Any]) -> str:
    makes = [m for m in b.get("makes") or []]
    if not makes:
        return PITCH["Cars & motorsport"]["hook"]
    joined = " and ".join(makes[:2])
    if b.get("makes_from_site"):
        return f"I saw on your website that you work with {joined}, so I'd love to learn from your team."
    if b.get("dealer"):
        return f"I'd love to spend time around {joined} and learn how a dealership works."
    return PITCH["Cars & motorsport"]["hook"]


def distance_text(b: Dict[str, Any]) -> str:
    m = float(b.get("miles") or 0)
    if not m or b.get("place") == "registered":  # A registered office isn't where they trade
        return ""
    if m < 1:
        return ", less than a mile from you"
    n = int(round(m))
    return f", about {n} mile{'' if n == 1 else 's'} from you"


def build_email(b: Dict[str, Any], p: Dict[str, Any], personal: str = "") -> Tuple[str, str]:
    pitch = PITCH.get(b["sector"], PITCH["Shops & garden centres"])
    biz = tidy_name(b["name"])
    who = (b.get("contact_name") or "").strip()
    hello = f"Hello {who}," if who else f"Hello {biz} team,"
    why = pitch["why"].format(hook=car_hook(b)) if "{hook}" in pitch["why"] else pitch["why"]
    paras = [
        hello,
        f"My name is {p['first_name']}. I'm {p['age']} and I live in {p['area']}{distance_text(b)}. I'm looking for my first "
        "part-time job, and I wanted to ask whether you have any work now, or might do soon.",
        why,
    ]
    if personal.strip():
        paras.append(personal.strip())
    paras += [
        f"I'd be happy to start with whatever is most useful to you, such as {pitch['duties']}.",
        "I'm comfortable talking to adults and customers, and I take being on time seriously. I've spent a few weeks "
        "helping in a first school, where I supported children with maths, English and PE.",
        f"I'm free {p['availability']}, and I can get to you {p['travel']}.",
    ]
    if p.get("stage") == "school":
        paras.append("As I'm still in Year 11, I can work up to two hours on a school day or a Sunday and up to eight on a "
                     "Saturday. Employers also need a child work permit from the council, and I'm happy to send you the "
                     "details.")
    paras += [
        "I've attached my CV. I'd be glad to come in for a chat or a trial shift, and if you don't have anything at the "
        "moment, please do keep my details for later.",
        "Thank you for reading this.",
    ]
    sign = ["Kind regards,", full_name(p)] + [x for x in (p["phone"], p["email"]) if x]
    subject = pitch["subject"].format(biz=biz) + f" ({p['first_name']}, {p['age']}, {p['area']})"
    return subject, "\n\n".join(paras) + "\n\n" + "\n".join(sign)


def build_follow_up(b: Dict[str, Any], p: Dict[str, Any]) -> Tuple[str, str]:
    biz, who = tidy_name(b["name"]), (b.get("contact_name") or "").strip()
    subject = b.get("subject") or PITCH.get(b["sector"], PITCH["Shops & garden centres"])["subject"].format(biz=biz)
    body = "\n\n".join([
        f"Hello {who}," if who else f"Hello {biz} team,",
        "I emailed last week to ask about part-time work, and I just wanted to check that it reached you. I know you're "
        "busy, so a quick yes, no or not yet is absolutely fine.",
        f"I'm still very keen, and I'm free {p['availability']}. My CV is attached again to save you looking for it.",
        "Thank you for your time.",
    ]) + "\n\n" + "\n".join(["Kind regards,", full_name(p)] + [x for x in (p["phone"], p["email"]) if x])
    return (subject if subject.lower().startswith("re:") else "Re: " + subject), body


# ------------------------------------------------------------------
# PDFs
# ------------------------------------------------------------------
INK, GREY, RED, PALE = (23, 27, 38), (92, 100, 117), (214, 52, 32), (244, 245, 248)


def pdf_text(t: Any) -> str:
    t = str(t or "")
    for a, z in {"\u2013": "-", "\u2014": "-", "\u2018": "'", "\u2019": "'", "\u201c": '"', "\u201d": '"',
                 "\u2026": "...", "\u00a0": " ", "\u2022": "-"}.items():
        t = t.replace(a, z)
    return t.encode("latin-1", "replace").decode("latin-1")


class _Doc(FPDF):
    def __init__(self) -> None:
        super().__init__(format="A4")
        self.set_margins(18, 16, 18)
        self.set_auto_page_break(True, 14)
        self.add_page()

    def font(self, size: float, style: str = "", colour: Tuple[int, int, int] = INK) -> None:
        self.set_font("Helvetica", style, size)
        self.set_text_color(*colour)

    def heading(self, text: str) -> None:
        self.ln(3.6)
        self.font(11.5, "B", RED)
        self.cell(0, 6, pdf_text(text), new_x="LMARGIN", new_y="NEXT")
        self.set_draw_color(218, 221, 228)
        self.set_line_width(0.25)
        self.line(self.l_margin, self.get_y() + 0.3, self.w - self.r_margin, self.get_y() + 0.3)
        self.ln(2.4)

    def para(self, text: str, h: float = 5.3, size: float = 11) -> None:
        self.font(size)
        self.multi_cell(0, h, pdf_text(text), align="L", new_x="LMARGIN", new_y="NEXT")

    def bullets(self, items: List[str], x: float = 0, w: float = 0) -> None:
        x = x or self.l_margin
        w = w or (self.w - self.r_margin - x)
        for it in items:
            y = self.get_y()
            self.set_fill_color(*RED)
            self.ellipse(x + 0.6, y + 2.0, 1.4, 1.4, "F")
            self.font(11)
            self.set_xy(x + 4.2, y)
            self.multi_cell(w - 4.2, 5.2, pdf_text(it), align="L", new_x="LMARGIN", new_y="NEXT")
            self.ln(0.7)


def build_cv(p: Dict[str, Any], sector: str) -> bytes:
    pitch = PITCH.get(sector, PITCH["Shops & garden centres"])
    d = _Doc()
    d.set_title(pdf_text(f"{full_name(p)} CV"))
    d.set_author(pdf_text(full_name(p)))
    d.set_fill_color(*RED)
    d.rect(0, 0, d.w, 4, "F")
    d.set_y(13)
    d.font(25, "B")
    d.cell(0, 11, pdf_text(full_name(p)), new_x="LMARGIN", new_y="NEXT")
    d.font(11.5, "", GREY)
    # Area only: the full home address is left off on purpose
    contact = [f"{p['area']}, {p['town']}"] + [x for x in (p["phone"], p["email"]) if x]
    d.cell(0, 6.5, pdf_text("   |   ".join(contact)), new_x="LMARGIN", new_y="NEXT")

    d.heading("About me")
    d.para(f"I'm a reliable, well-spoken {p['age']}-year-old {pitch['cv']}. I'm looking for my first part-time job, close to "
           "home, where I can work hard, learn and be useful from day one.")

    d.heading("How I can help")
    left, col = pitch["help"], (d.w - d.l_margin - d.r_margin - 8) / 2
    y0 = d.get_y()
    d.bullets(left[:2], d.l_margin, col)
    y1 = d.get_y()
    d.set_y(y0)
    d.bullets(left[2:], d.l_margin + col + 8, col)
    d.set_y(max(y1, d.get_y()))

    strengths = lines(p["strengths"])
    if strengths:
        d.heading("Strengths")
        strengths.sort(key=lambda s: 0 if pitch["first"] in s.lower() else 1)  # Most relevant first, rest in order
        d.bullets(strengths)

    if p["exp_title"]:
        d.heading("Experience")
        d.font(11, "B")
        d.cell(125, 5.6, pdf_text(p["exp_title"]))
        d.font(10.5, "", GREY)
        d.cell(0, 5.6, pdf_text(p["exp_when"]), align="R", new_x="LMARGIN", new_y="NEXT")
        d.ln(1)
        d.bullets(lines(p["exp_points"]))

    if p["school"] or p["education"]:
        d.heading("Education")
        if p["school"]:
            d.font(11, "B")
            d.cell(0, 5.6, pdf_text(p["school"]), new_x="LMARGIN", new_y="NEXT")
        if p["education"]:
            d.para(p["education"])

    d.heading("Availability")
    d.para(f"I'm free {p['availability']}. I can travel {p['travel']}.")
    if p["interests"]:
        d.heading("Interests")
        d.para(p["interests"].rstrip(".") + ".")
    if p["referee"]:
        d.heading("Reference")
        d.para(p["referee"])
    return bytes(d.output())


def build_popin_sheet(rows: List[Dict[str, Any]], p: Dict[str, Any]) -> bytes:
    """A printable list of places to visit in person, nearest first."""
    d = _Doc()
    d.set_fill_color(*RED)
    d.rect(0, 0, d.w, 4, "F")
    d.set_y(12)
    d.font(19, "B")
    d.cell(0, 9, "Places to pop in", new_x="LMARGIN", new_y="NEXT")
    d.para("Take a printed CV for each one. Go at a quiet time, not over lunch, and ask for the manager.", size=10.5)
    d.ln(1.5)
    d.set_fill_color(*PALE)
    d.font(10.5, "B")
    d.cell(0, 7, "  What to say", fill=True, new_x="LMARGIN", new_y="NEXT")
    d.font(10.5)
    d.multi_cell(0, 5.4, pdf_text(
        f"\"Hi, I'm {p['first_name']}. I'm {p['age']} and I live in {p['area']}. I'm looking for part-time work at weekends and after "
        "school. Is the manager free for a minute? If not, could I leave my CV, and who should I ask for when I call back?\""),
        align="L", fill=True, padding=(1, 3, 3, 3), new_x="LMARGIN", new_y="NEXT")
    d.ln(4)
    for b in rows:
        if d.get_y() > 262:
            d.add_page()
        y = d.get_y()
        d.set_draw_color(*GREY)
        d.rect(d.l_margin, y + 1, 4, 4)
        d.set_xy(d.l_margin + 8, y)
        d.font(11.5, "B")
        d.cell(118, 5.8, pdf_text(tidy_name(b["name"])[:55]))
        d.font(10, "", GREY)
        d.cell(0, 5.8, f"{b['miles']} mi, {b['walk']} min walk" if b.get("miles") else "", align="R", new_x="LMARGIN", new_y="NEXT")
        d.set_x(d.l_margin + 8)
        info = [x for x in (b.get("kind", "").capitalize(), b.get("address"), b.get("postcode"), b.get("phone")) if x]
        boss = [x["name"] for x in ((b.get("company") or {}).get("directors") or [])[:2]] if (b.get("company") or {}).get("sure") else []
        if boss:
            info.append("Run by " + " and ".join(boss))
        d.multi_cell(0, 5, pdf_text("  |  ".join(info)), align="L", new_x="LMARGIN", new_y="NEXT")
        d.set_x(d.l_margin + 8)
        d.cell(0, 6.5, "Spoke to: ______________________    Call back: ______________", new_x="LMARGIN", new_y="NEXT")
        d.ln(2.5)
    return bytes(d.output())


# ------------------------------------------------------------------
# Sending
# ------------------------------------------------------------------

def cv_filename(p: Dict[str, Any]) -> str:
    return re.sub(r"[^A-Za-z0-9]+", "_", full_name(p)).strip("_") + "_CV.pdf"


def build_message(p: Dict[str, Any], to: str, subject: str, body: str, cv: bytes, sender: str = "") -> EmailMessage:
    m = EmailMessage()
    if sender:
        m["From"] = formataddr((full_name(p), sender))
        m["Message-ID"] = make_msgid(domain=sender.split("@")[-1])
    m["To"] = to
    m["Subject"] = " ".join(subject.split())
    if p["email"] and p["email"].lower() != sender.lower():
        m["Reply-To"] = p["email"]
    m.set_content(body)
    m.add_attachment(cv, maintype="application", subtype="pdf", filename=cv_filename(p))
    return m


def draft_file(p: Dict[str, Any], to: str, subject: str, body: str, cv: bytes) -> bytes:
    m = build_message(p, to, subject, body, cv)
    m["X-Unsent"] = "1"  # Outlook opens it as a draft, ready to send
    return bytes(m)


def gmail_link(to: str, subject: str, body: str) -> str:
    return f"https://mail.google.com/mail/?view=cm&fs=1&to={quote(to)}&su={quote(subject)}&body={quote(body)}"


def send(msg: EmailMessage, host: str, port: int, user: str, password: str, bcc: str = "") -> None:
    """Raises RuntimeError with a plain-English reason if it doesn't go."""
    to = [msg["To"]] + ([bcc] if bcc else [])
    ctx = ssl.create_default_context()
    try:
        if port == 465:
            server = smtplib.SMTP_SSL(host, port, timeout=25, context=ctx)
        else:
            server = smtplib.SMTP(host, port, timeout=25)
            server.starttls(context=ctx)
        with server:
            server.login(user, password.replace(" ", ""))
            refused = server.send_message(msg, from_addr=user, to_addrs=to)
    except smtplib.SMTPAuthenticationError:
        raise RuntimeError("The mailbox rejected the sign-in. Gmail needs an app password here, not the normal password.")
    except smtplib.SMTPRecipientsRefused:
        raise RuntimeError("The mail server refused that address. Check it's typed correctly.")
    except (smtplib.SMTPException, OSError) as exc:
        raise RuntimeError(f"The email didn't go ({exc.__class__.__name__}). Nothing has been marked as sent.")
    if msg["To"] in (refused or {}):
        raise RuntimeError("The mail server refused that address. Check it's typed correctly.")


# ======================================================================
# SAVING TO GITHUB
# ======================================================================

class Store:
    def __init__(self, token: str = "", repo: str = "", path: str = "job_finder.json", branch: str = "main",
                 local_path: str = ".job_finder.json") -> None:
        self.token, self.repo, self.path, self.branch, self.local_path = token, repo, path, branch, local_path
        self.last_error: Optional[str] = None

    @property
    def permanent(self) -> bool:
        return bool(self.token and self.repo)

    def _url(self) -> str:
        return f"https://api.github.com/repos/{self.repo}/contents/{self.path}"

    def _headers(self) -> Dict[str, str]:
        return {"Authorization": f"Bearer {self.token}", "Accept": "application/vnd.github+json",
                "X-GitHub-Api-Version": "2022-11-28"}

    @staticmethod
    def _describe(code: int) -> str:
        return {401: "GitHub rejected the token. Check GITHUB_TOKEN in Secrets.",
                403: "The GitHub token needs 'Contents: Read and write' on the data repo.",
                404: "GitHub can't find the data repo. Check GITHUB_REPO, and that the token covers it.",
                }.get(code, f"GitHub returned an error ({code}).")

    def _read(self) -> Tuple[Dict[str, Any], Optional[str]]:
        if not self.permanent:
            try:
                with open(self.local_path, encoding="utf-8") as fh:
                    return json.load(fh), None
            except (FileNotFoundError, json.JSONDecodeError):
                return {}, None
        r = requests.get(self._url(), headers=self._headers(), params={"ref": self.branch}, timeout=12)
        if r.status_code == 404:
            repo = requests.get(f"https://api.github.com/repos/{self.repo}", headers=self._headers(), timeout=12)
            if repo.status_code == 200:
                return {}, None  # First run: the file is created on the first save
            raise RuntimeError(self._describe(404))
        if r.status_code != 200:
            raise RuntimeError(self._describe(r.status_code))
        body = r.json()
        raw = base64.b64decode(body.get("content") or b"").decode("utf-8-sig").strip()
        if not raw and body.get("size", 0) > 0:  # GitHub leaves content out of files over 1 MB
            raise RuntimeError("The saved data file has grown too big for GitHub to return.")
        try:
            data = json.loads(raw) if raw else {}
        except json.JSONDecodeError:
            raise RuntimeError(f"{self.path} on GitHub isn't valid. Restore an earlier version from its History page.")
        return data, body.get("sha")

    def load(self) -> Dict[str, Any]:
        self.last_error = None
        try:
            return self._read()[0]
        except RuntimeError as exc:
            self.last_error = str(exc)
        except requests.exceptions.RequestException as exc:
            self.last_error = f"Couldn't reach GitHub ({exc.__class__.__name__})."
        return {}

    def save(self, changes: Dict[str, Any], message: str = "Update") -> Dict[str, Any]:
        """Applies {key: value, or None to delete}. Re-reads first, so two open tabs don't overwrite each other."""
        for _ in range(3):
            data, sha = self._read()
            for k, v in changes.items():
                if v is None:
                    data.pop(k, None)
                else:
                    data[k] = v
            text = json.dumps(data, indent=1, sort_keys=True)
            if not self.permanent:
                with open(self.local_path + ".tmp", "w", encoding="utf-8") as fh:
                    fh.write(text)
                os.replace(self.local_path + ".tmp", self.local_path)
                return data
            body = {"message": message, "branch": self.branch, "content": base64.b64encode(text.encode()).decode()}
            if sha:
                body["sha"] = sha
            r = requests.put(self._url(), headers=self._headers(), json=body, timeout=15)
            if r.status_code in (200, 201):
                return data
            if r.status_code not in (409, 422):
                raise RuntimeError(self._describe(r.status_code))
        raise RuntimeError("GitHub was busy. Try again.")


# ======================================================================
# THE APP ITSELF
# ======================================================================

APP_NAME = "Pole Position"
PERMIT_URL = "https://www.gov.uk/child-employment/restrictions-on-child-employment"
MAX_LOOKUPS = 15          # businesses checked per click
FOLLOW_UP_DAYS = 7
EMAIL_RE = re.compile(r"^[A-Za-z0-9._%+'-]+@(?:[A-Za-z0-9-]+\.)+[A-Za-z]{2,24}$")
STATUSES = ["Applied", "Followed up", "Replied", "Interview or trial", "Got the job", "No thanks"]

st.set_page_config(page_title=APP_NAME, page_icon="🏁", layout="wide")

CSS = """
@import url('https://fonts.googleapis.com/css2?family=Inter:wght@400;500;600;700;800&display=swap');
:root{--bg:#0A0E1A;--surface:#111827;--surface-2:#161F33;--surface-3:#1C2740;--border:rgba(148,163,184,.14);--border-strong:rgba(148,163,184,.26);--text:#E7EAF3;--muted:#9AA6BD;--faint:#6F7C95;--accent:#FF6A3D;--accent-2:#FFB52E;--accent-soft:rgba(255,106,61,.14);--good:#34D399;--warn:#FBBF24;--bad:#F87171;--radius:14px;--grad:linear-gradient(135deg,#FF5A36 0%,#FFB52E 100%);}
html,body,[class*="css"],.stApp,button,input,textarea,select{font-family:'Inter',system-ui,-apple-system,'Segoe UI',sans-serif}
.stApp{background:radial-gradient(1100px 480px at 90% -10%,rgba(255,106,61,.10),transparent 60%),var(--bg)}
[data-testid="stHeader"]{background:transparent}[data-testid="stDecoration"]{display:none}footer{visibility:hidden}
.block-container{padding-top:2rem!important;padding-bottom:3rem!important;max-width:1320px}
[data-testid="stWidgetLabel"] p{font-size:.82rem!important;font-weight:600!important;color:var(--muted)!important}
[data-testid="stCaptionContainer"],[data-testid="stCaptionContainer"] p{color:var(--muted)!important;opacity:1!important}
[class*="st-key-card-"]{background:linear-gradient(180deg,rgba(22,31,51,.85) 0%,rgba(17,24,39,.85) 100%);border:1px solid var(--border)!important;border-radius:var(--radius);padding:22px 22px 18px;box-shadow:0 20px 40px -24px rgba(0,0,0,.6);margin-bottom:18px}
[data-baseweb="input"],[data-baseweb="select"]>div,[data-baseweb="textarea"]{background:var(--surface)!important;border:1px solid var(--border-strong)!important;border-radius:10px!important}
[data-baseweb="input"]:focus-within,[data-baseweb="select"]>div:focus-within,[data-baseweb="textarea"]:focus-within{border-color:var(--accent)!important;box-shadow:0 0 0 3px var(--accent-soft)!important}
[data-baseweb="input"]>div,[data-baseweb="base-input"]{background:transparent!important}
.stButton button,.stDownloadButton button,.stFormSubmitButton button,.stLinkButton a{border-radius:10px!important;font-weight:600!important;border:1px solid var(--border-strong)!important;background:var(--surface-2)!important;color:var(--text)!important}
.stButton button:hover,.stDownloadButton button:hover,.stLinkButton a:hover{border-color:var(--accent)!important}
.stApp [data-testid="stBaseButton-primary"],.stApp [data-testid="stBaseButton-primaryFormSubmit"],.stApp [data-testid="stBaseLinkButton-primary"]{background:var(--grad)!important;border:none!important}
[data-testid="stBaseButton-primary"] p,[data-testid="stBaseButton-primaryFormSubmit"] p,[data-testid="stBaseLinkButton-primary"] p{color:#1A0E08!important;font-weight:700!important}
.stButton button:disabled{opacity:.45}
[data-testid="stDataFrame"]{border:1px solid var(--border);border-radius:12px;overflow:hidden}
[data-testid="stExpander"] details{background:var(--surface);border:1px solid var(--border)!important;border-radius:12px!important}
[data-testid="stAlert"]{border-radius:12px!important}
.hero{display:flex;align-items:flex-end;justify-content:space-between;gap:24px;flex-wrap:wrap;padding:0 2px 18px}
.hero .t{font-size:2.05rem;font-weight:800;letter-spacing:-.035em;line-height:1.1;color:var(--text)}
.hero .t span{background:var(--grad);-webkit-background-clip:text;background-clip:text;color:transparent}
.hero .s{color:var(--muted);font-size:.97rem;margin-top:8px}
.flag{height:8px;border-radius:4px;margin-bottom:18px;opacity:.55;background:conic-gradient(#E7EAF3 25%,#0A0E1A 0 50%,#E7EAF3 0 75%,#0A0E1A 0) 0 0/8px 8px;-webkit-mask:linear-gradient(90deg,#000,transparent 70%);mask:linear-gradient(90deg,#000,transparent 70%)}
.stats{display:flex;gap:26px}.stats div{text-align:right}.stats b{display:block;font-size:1.5rem;font-weight:800;color:var(--text);font-variant-numeric:tabular-nums}.stats span{font-size:.8rem;color:var(--muted)}
.h{font-size:1.12rem;font-weight:700;color:var(--text)}.hs{font-size:.88rem;color:var(--muted);margin:3px 0 14px}
.chip{display:inline-flex;padding:4px 10px;border-radius:999px;font-size:.78rem;font-weight:600;background:var(--surface-3);color:var(--text);border:1px solid var(--border);margin:0 6px 6px 0}
.chip.good{background:rgba(52,211,153,.12);color:var(--good)}.chip.warn{background:rgba(251,191,36,.12);color:var(--warn)}.chip.bad{background:rgba(248,113,113,.12);color:var(--bad)}.chip.accent{background:var(--accent-soft);color:#FFA98C}
.kv{display:grid;grid-template-columns:92px 1fr;gap:7px 12px;font-size:.9rem;margin:10px 0 14px}.kv span{color:var(--muted)}.kv div{color:var(--text);overflow-wrap:anywhere}.kv a{color:#FFA98C}
.login{text-align:center;margin:10vh 0 22px}.login .t{font-size:1.8rem;font-weight:800;letter-spacing:-.03em;color:var(--text)}.login .s{color:var(--muted);margin-top:6px}
.check{display:flex;gap:10px;align-items:baseline;padding:6px 0;font-size:.92rem;color:var(--text)}.check i{font-style:normal;font-weight:700;width:18px}.check .y{color:var(--good)}.check .n{color:var(--warn)}
@media(max-width:640px){.hero .t{font-size:1.6rem}.stats{gap:18px}.stats div{text-align:left}}
"""


def esc(v: Any) -> str:
    return html_lib.escape(str(v if v is not None else ""), quote=True)


def show(markup: str) -> None:
    st.markdown("".join(x.strip() for x in markup.splitlines()), unsafe_allow_html=True)


def chip(text: str, tone: str = "") -> str:
    return f'<span class="chip {tone}">{esc(text)}</span>'


def heading(title: str, sub: str = "") -> None:
    show(f'<div class="h">{esc(title)}</div><div class="hs">{esc(sub)}</div>')


def secret(key: str, default: str = "") -> str:
    try:
        return str(st.secrets.get(key, default) or default).strip()
    except Exception:
        return default


def safe_link(url: str) -> str:
    return url if re.match(r"^https?://", url or "") else ""


def now_uk() -> datetime:
    return datetime.now(ZoneInfo("Europe/London"))


show(f"<style>{CSS}</style>")


# ------------------------------------------------------------------
# Sign in (locked if APP_PASSWORD is missing)
# ------------------------------------------------------------------
def gate() -> None:
    if st.session_state.get("ok"):
        return
    pw = secret("APP_PASSWORD")
    _, mid, _ = st.columns([1, 1.5, 1])
    with mid:
        show(f'<div class="login"><div class="t">{APP_NAME}</div><div class="s">Josh\'s local job finder</div></div>')
        if not pw:
            st.error("This app is locked until APP_PASSWORD is added under Settings, Secrets.")
            st.stop()
        with st.container(key="card-login"), st.form("login", border=False):
            typed = st.text_input("Password", type="password")
            if st.form_submit_button("Sign in", type="primary", width="stretch"):
                if hmac.compare_digest(typed.encode(), pw.encode()):
                    st.session_state["ok"] = True
                    st.rerun()
                st.error("That password isn't right. Try again.")
    st.stop()


gate()

# ------------------------------------------------------------------
# Saved data
# ------------------------------------------------------------------
STORE = Store(secret("GITHUB_TOKEN"), secret("GITHUB_REPO"), secret("GITHUB_PATH", "job_finder.json"),
              secret("GITHUB_BRANCH", "main"))
ss = st.session_state
if "data" not in ss:
    ss["data"] = STORE.load()
    ss["load_error"] = STORE.last_error
if ss.get("load_error"):
    # Never carry on with an empty list: Josh could email the same place twice
    st.error("Couldn't open the saved data, so the app has paused to protect it. " + ss["load_error"])
    if st.button("Try again"):
        del ss["data"]
        st.rerun()
    st.stop()


def save(changes: Dict[str, Any], message: str) -> bool:
    try:
        ss["data"] = STORE.save(changes, message)
        return True
    except Exception as exc:
        reason = str(exc) if isinstance(exc, RuntimeError) else f"Couldn't reach GitHub ({exc.__class__.__name__})."
        ss["flash"] = ("error", "That wasn't saved. " + reason)
        return False


def flash(kind: str, text: str) -> None:
    ss["flash"] = (kind, text)


def businesses() -> Dict[str, Dict[str, Any]]:
    return {k[4:]: v for k, v in ss["data"].items() if k.startswith("biz:")}


def profile() -> Dict[str, Any]:
    p = dict(DEFAULT_PROFILE)
    for field, key in (("first_name", "JOSH_FIRST_NAME"), ("surname", "JOSH_SURNAME"), ("email", "JOSH_EMAIL"),
                       ("phone", "JOSH_PHONE"), ("school", "JOSH_SCHOOL")):
        p[field] = secret(key) or p[field]
    p["email"] = p["email"] or secret("GMAIL_ADDRESS")
    p["postcode"] = secret("HOME_POSTCODE")
    p.update({k: v for k, v in (ss["data"].get("profile") or {}).items() if v or k not in ("surname", "email", "phone", "school", "postcode")})
    return p


P = profile()
SCHOOL_AGE = P.get("stage") != "post16"  # Unanswered counts as school age: the safer assumption
GMAIL, GMAIL_PW = secret("GMAIL_ADDRESS"), secret("GMAIL_APP_PASSWORD")
CAN_SEND = bool(GMAIL and GMAIL_PW)
PARENT = secret("PARENT_EMAIL")
try:
    DAILY_LIMIT = max(1, min(int(secret("DAILY_EMAIL_LIMIT", "10")), 25))
    GOOGLE_LIMIT = max(0, int(secret("GOOGLE_DAILY_LIMIT", "25")))
except ValueError:
    DAILY_LIMIT, GOOGLE_LIMIT = 10, 25
GOOGLE_KEY = secret("GOOGLE_PLACES_API_KEY")
CH_KEY = secret("COMPANIES_HOUSE_KEY")
TODAY = now_uk().date().isoformat()


def google_left() -> int:
    use = ss["data"].get("google_use") or {}
    return GOOGLE_LIMIT - (use.get("n", 0) if use.get("day") == TODAY else 0) if GOOGLE_KEY else 0


def google_use_record(extra: int) -> Dict[str, Any]:
    return {"google_use": {"day": TODAY, "n": GOOGLE_LIMIT - google_left() + extra}}


def sent_today() -> int:
    return sum(1 for b in businesses().values() for d in (b.get("sent_at"), b.get("followed_at")) if (d or "")[:10] == TODAY)


def profile_gaps() -> List[str]:
    gaps = []
    if not P["surname"]:
        gaps.append("surname")
    if not EMAIL_RE.match(P["email"] or ""):
        gaps.append("email address")
    if not P["phone"]:
        gaps.append("phone number")
    if not P["stage"]:
        gaps.append("school year")
    return gaps


@st.cache_data(ttl=86400, show_spinner=False)
def home_location(postcode: str) -> Dict[str, Any]:
    return locate_postcode(postcode)


@st.cache_data(ttl=43200, show_spinner=False)
def osm_results(sectors: tuple, home: Dict[str, Any], radius: float) -> List[Dict[str, Any]]:
    return search_osm(list(sectors), home, radius)


@st.cache_data(ttl=43200, show_spinner=False)
def company_results(sectors: tuple, home: Dict[str, Any], radius: float) -> List[Dict[str, Any]]:
    return search_companies(list(sectors), home, radius, CH_KEY)


@st.cache_data(ttl=600, show_spinner=False)
def cv_pdf(p: Dict[str, Any], sector: str) -> bytes:
    return build_cv(p, sector)


def cv_image(pdf: bytes):
    doc = pdfium.PdfDocument(pdf)
    return doc[0].render(scale=1.6).to_pil()


def when(iso: Optional[str]) -> str:
    try:
        d = datetime.fromisoformat(iso or "")
        return f"{d.day} {d:%b}"
    except ValueError:
        return ""


def follow_up_due(b: Dict[str, Any]) -> bool:
    if b.get("status") != "Applied" or b.get("applied_by") != "Email" or not b.get("sent_at"):
        return False
    return now_uk() - datetime.fromisoformat(b["sent_at"]) >= timedelta(days=FOLLOW_UP_DAYS)


ALL = businesses()
TO_DO = {k: b for k, b in ALL.items() if not b.get("status")}
DONE = {k: b for k, b in ALL.items() if b.get("status")}

# ------------------------------------------------------------------
# Header
# ------------------------------------------------------------------
show(f"""<div class="hero"><div><div class="t">Pole <span>Position</span></div>
<div class="s">Find somewhere local, make it personal, get the job.</div></div>
<div class="stats"><div><b>{len(TO_DO)}</b><span>shortlisted</span></div><div><b>{len(DONE)}</b><span>applied</span></div>
<div><b>{sum(1 for b in DONE.values() if b['status'] in ('Replied', 'Interview or trial', 'Got the job'))}</b><span>good news</span></div></div></div>
<div class="flag"></div>""")

PAGES = ["Find places", "Apply", "Track", "My profile"]
if ss.get("go"):
    ss["page"] = ss.pop("go")
page = st.segmented_control("Page", PAGES, key="page", default=None if "page" in ss else PAGES[0],
                            label_visibility="collapsed") or ss.get("last_page", PAGES[0])
ss["last_page"] = page

if ss.get("flash"):
    kind, text = ss.pop("flash")
    getattr(st, kind)(text)
    if kind == "success":
        st.toast(text)  # Also visible when the page is scrolled down
if not STORE.permanent:
    st.warning("Test mode: nothing is saved permanently until GITHUB_TOKEN and GITHUB_REPO are in Secrets.")


# ------------------------------------------------------------------
# Page 1: Find places
# ------------------------------------------------------------------
def run_lookups(picked: List[Dict[str, Any]], home: Dict[str, Any], again: bool = False) -> None:
    lock, spent, left = Lock(), [0], google_left()

    def google(biz: Dict[str, Any]):
        with lock:
            if spent[0] >= left:
                return None
            spent[0] += 1
        return google_match(biz, GOOGLE_KEY, home)

    bar = st.progress(0.0, "Finding contact details")
    changes: Dict[str, Any] = {}
    with ThreadPoolExecutor(max_workers=4) as pool:
        jobs = {pool.submit(look_up, b, home, google if GOOGLE_KEY else None, CH_KEY): b for b in picked}
        for i, job in enumerate(as_completed(jobs), 1):
            src = jobs[job]
            try:
                b = job.result()
            except Exception as exc:  # One odd website mustn't lose the rest
                b = {**src, "looked_up": True, "notes": [f"The lookup failed ({exc.__class__.__name__})"]}
            b["added_at"] = src.get("added_at") or now_uk().isoformat()
            changes["biz:" + b["id"]] = b
            bar.progress(i / len(jobs), f"Checked {tidy_name(b['name'])}")
    if spent[0]:
        changes.update(google_use_record(spent[0]))
    routes = [route(b) for k, b in changes.items() if k.startswith("biz:")]
    if save(changes, f"Shortlisted {len(routes)}"):
        ss["results"] = [r for r in ss.get("results", []) if "biz:" + r["id"] not in changes]
        ss["go"] = "Apply"
        tail = f", {routes.count('Needs checking')} that need checking" if "Needs checking" in routes else ""
        flash("success", "Contact details refreshed." if again else
              f"Added {len(routes)} to the shortlist: {routes.count('Email')} to email, "
              f"{routes.count('Apply online')} to apply online, {routes.count('Pop in')} to pop in to{tail}.")
    st.rerun()


def page_find() -> None:
    with st.container(key="card-search"):
        heading("What sort of place?", f"Searches around {P['postcode'] or 'home'}. No car needed: the walk and bike times are estimates.")
        sectors = st.pills("Type of work", list(SECTORS), selection_mode="multi", default=["Cars & motorsport"],
                           key="sectors")
        a, b, c = st.columns([1.7, 1.5, 1], vertical_alignment="bottom")
        radius = a.slider("How far is OK? (miles by road)", 0.5, 8.0, 3.0, 0.5)
        use_google = b.toggle("Search Google Maps too", value=bool(GOOGLE_KEY), disabled=not GOOGLE_KEY,
                              help="Finds more places and their websites. Needs GOOGLE_PLACES_API_KEY in Secrets."
                              if not GOOGLE_KEY else f"{max(0, google_left())} Google lookups left today.")
        use_ch = b.toggle("Search Companies House too", value=bool(CH_KEY), disabled=not CH_KEY,
                          help="Adds registered local firms that aren't on the map." if CH_KEY else
                          "Needs COMPANIES_HOUSE_KEY in Secrets.")
        if c.button("Search", type="primary", width="stretch", disabled=not sectors):
            try:
                with st.spinner("Searching nearby"):
                    home = home_location(P["postcode"])
                    found, problems = [], []
                    try:
                        found.append(osm_results(tuple(sectors), home, radius))
                    except FinderError as exc:
                        problems.append(str(exc))
                    if use_google and google_left() > 0:
                        try:
                            rows, used = search_google(sectors, home, radius, GOOGLE_KEY, google_left())
                            found.append(rows)
                            save(google_use_record(used), "Google lookups")
                        except FinderError as exc:
                            problems.append(str(exc))
                    if use_ch:
                        try:
                            found.append(company_results(tuple(sectors), home, radius))
                        except FinderError as exc:
                            problems.append(str(exc))
                    if found or not problems:
                        ss["results"], ss["home"] = merge(found), home
                        ss["search_n"] = ss.get("search_n", 0) + 1
                    for p in problems:
                        st.warning(p)
            except FinderError as exc:
                st.error(str(exc))

    if "results" in ss:
        known = businesses()
        rows = [r for r in ss["results"] if r["id"] not in known]
        with st.container(key="card-results"):
            blocked = [r for r in rows if work_rule(r, SCHOOL_AGE)[0] == "no"]
            rows = [r for r in rows if work_rule(r, SCHOOL_AGE)[0] != "no"]
            heading(f"{len(rows)} places nearby", f"Tick up to {MAX_LOOKUPS}, then the app looks for their email, phone and vacancies page.")
            x, y = st.columns(2)
            hide = x.toggle("Hide big national chains", value=False, help="Chains usually only take applications on their own website.")
            n_reg = sum(1 for r in rows if r["place"] == "registered")
            only_map = y.toggle(f"Hide the {n_reg} only on Companies House", value=False,
                                help="These may be run from someone's home, so they need a bit more checking.") if n_reg else False
            if only_map:
                rows = [r for r in rows if r["place"] == "confirmed"]
            if hide:
                rows = [r for r in rows if not r["chain"]]
            if not rows:
                st.write("Nothing new here. Try a wider distance or another type of work.")
            else:
                df = pd.DataFrame([{
                    "Pick": False, "Business": tidy_name(r["name"]), "What": r["kind"].capitalize(), "Miles": r["miles"],
                    "Walk (min)": r["walk"], "Bike (min)": r["cycle"],
                    "How to apply": "Online (chain)" if r["chain"] else "Website listed" if r["website"] else "To check",
                    "Bus": directions_url(P["postcode"], r) if r["place"] == "confirmed" else None,
                    "Worth knowing": " ".join(x for x in (
                        "Registered address only, so the distance is a guide." if r["place"] == "registered" else "",
                        work_rule(r, SCHOOL_AGE)[1]) if x)} for r in rows])
                edited = st.data_editor(
                    df, hide_index=True, width="stretch", height=min(460, 40 + 35 * len(df)),
                    key=f"grid-{ss['search_n']}-{hide}-{only_map}-{len(known)}", disabled=[x for x in df.columns if x != "Pick"],
                    column_config={"Pick": st.column_config.CheckboxColumn(width="small"),
                                   "Business": st.column_config.TextColumn(width="medium"),
                                   "Miles": st.column_config.NumberColumn(format="%.1f", width="small"),
                                   "Walk (min)": st.column_config.NumberColumn(width="small"),
                                   "Bike (min)": st.column_config.NumberColumn(width="small"),
                                   "What": st.column_config.TextColumn(width="small"),
                                   "Worth knowing": st.column_config.TextColumn(width="large"),
                                   "Bus": st.column_config.LinkColumn(display_text="Bus route", width="small")})
                picked = [rows[i] for i in edited.index[edited["Pick"]]]
                over = len(picked) > MAX_LOOKUPS
                if st.button(f"Find contact details for {len(picked)}" if picked else "Tick some places first",
                             type="primary", disabled=not picked or over):
                    run_lookups(picked, ss["home"])
                if over:
                    st.caption(f"That's {len(picked)}. Do {MAX_LOOKUPS} at a time so each one gets proper attention.")
                with st.expander("See them on a map"):
                    spots = [{"lat": r["lat"], "lon": r["lon"]} for r in rows if r["place"] == "confirmed"]
                    if spots:
                        st.map(pd.DataFrame(spots), size=45, color="#FF6A3D")
                    else:
                        st.write("None of these have a confirmed address yet.")
            if blocked:
                st.caption(f"Left out {len(blocked)} that can't employ school-age teenagers: "
                           + ", ".join(tidy_name(b["name"]) for b in blocked[:5]) + ".")
            used = {r["source"] for r in ss["results"]} - {"OpenStreetMap"}
            st.caption("Sources: OpenStreetMap contributors" + "".join(f", {u}" for u in sorted(used)) + ".")

    with st.expander("Add a place yourself"):
        with st.form("manual", clear_on_submit=True):
            a, b = st.columns(2)
            name = a.text_input("Business name")
            sector = b.selectbox("Type of work", list(SECTORS))
            email = a.text_input("Email (if you have it)")
            site = b.text_input("Website (if you have it)")
            if st.form_submit_button("Add to shortlist", type="primary"):
                email = email.strip().lower()
                if not name.strip():
                    st.error("Add the business name.")
                elif email and not EMAIL_RE.match(email):
                    st.error("That email address doesn't look right.")
                else:
                    key = "m-" + re.sub(r"[^a-z0-9]+", "-", name.lower()).strip("-")
                    if key in businesses():
                        st.error("That one is already on your list.")
                    else:
                        site = site.strip()
                        site = "https://" + site if site and not site.startswith("http") else site
                        rec = _record(id=key, name=name.strip(), sector=sector, website=site, emails=[email] if email else [],
                                         email=email, source="Added by you", confidence="Added by you",
                                         looked_up=True, place="unknown", added_at=now_uk().isoformat())
                        if site or CH_KEY:
                            with st.spinner("Checking their details"):
                                try:
                                    rec = look_up(rec, home_location(P["postcode"]), None, CH_KEY)
                                except FinderError:
                                    pass  # The postcode service is down: keep what was typed in
                            rec["confidence"] = "Added by you"
                        if save({"biz:" + key: rec}, f"Added {name}"):
                            ss["go"], ss["pick"] = "Apply", key
                            flash("success", f"{name.strip()} is on your shortlist.")
                        st.rerun()


# ------------------------------------------------------------------
# Page 2: Apply
# ------------------------------------------------------------------
def mark(key: str, b: Dict[str, Any], how: str, **extra: Any) -> bool:
    return save({"biz:" + key: {**b, "status": "Applied", "applied_by": how, "sent_at": now_uk().isoformat(), **extra}},
                f"Applied: {b['name']}")


def clashes(email: str, key: str) -> Optional[str]:
    for k, b in businesses().items():
        if k != key and b.get("status") and (b.get("sent_to") or "").lower() == email.lower():
            return b["name"]
    return None


def compose(key: str, b: Dict[str, Any], follow_up: bool = False) -> None:
    """The email editor, with the CV that goes with it."""
    tag = f"{key}-{'f' if follow_up else 'a'}"
    to = st.text_input("To", value=(b.get("sent_to") if follow_up else b.get("email")) or "", key=f"to-{tag}",
                       placeholder="No email found. Type one here if you have it.").strip().lower()
    if not follow_up:
        c1, c2 = st.columns([1, 2])
        who = c1.text_input("Manager's first name", value=b.get("contact_name", ""), key=f"who-{tag}",
                            help="Leave blank to write to the whole team.")
        personal = c2.text_input("One line of your own", key=f"own-{tag}",
                                 placeholder="Something true, e.g. I walk past most days and love the cars out front.")
        subject0, body0 = build_email({**b, "contact_name": who}, P, personal)
    else:
        who = b.get("contact_name", "")
        subject0, body0 = build_follow_up(b, P)
    ver = abs(hash((subject0, body0)))  # New details at the top = a fresh draft below
    subject = st.text_input("Subject", value=subject0, key=f"sub-{tag}-{ver}")
    body = st.text_area("Email", value=body0, height=470, key=f"body-{tag}-{ver}")
    cv = cv_pdf(P, b["sector"])

    gaps, problems = profile_gaps(), []
    if gaps:
        problems.append("Add your " + ", ".join(gaps) + " on the My profile page first.")
    if not EMAIL_RE.match(to):
        problems.append("Add a valid email address at the top.")
    elif not follow_up and clashes(to, key):
        problems.append(f"You've already emailed this address for {clashes(to, key)}.")
    if sent_today() >= DAILY_LIMIT:
        problems.append(f"That's {DAILY_LIMIT} emails today, which is plenty. Carry on tomorrow.")
    if tag in ss.get("sending", {}):  # A second click, or a send that was cut off part-way
        problems.append("This one may already have gone. Check the Sent folder in Gmail, then reload this page if it needs resending.")
    checked = st.checkbox("I've read this, it's all true, and it's going to the right place", key=f"ok-{tag}-{ver}")
    if PARENT:
        st.caption(f"A copy also goes to {PARENT}.")

    def record(how: str) -> bool:
        if follow_up:
            return save({"biz:" + key: {**b, "status": "Followed up", "followed_at": now_uk().isoformat()}}, f"Followed up: {b['name']}")
        return mark(key, b, how, sent_to=to, subject=subject, body=body, contact_name=who)

    if CAN_SEND:
        if st.button("Send with CV attached", type="primary", width="stretch", disabled=bool(problems) or not checked, key=f"send-{tag}"):
            ss.setdefault("sending", {})[tag] = True  # Stops a double click sending it twice
            try:
                with st.spinner("Sending"):
                    send(build_message(P, to, subject, body, cv, GMAIL), secret("SMTP_HOST", "smtp.gmail.com"),
                            int(secret("SMTP_PORT", "465")), GMAIL, GMAIL_PW, PARENT)
            except (RuntimeError, ValueError) as exc:
                ss["sending"].pop(tag, None)
                st.error(str(exc))
            else:
                if record("Email"):
                    ss["sending"].pop(tag, None)
                    flash("success", f"Sent to {tidy_name(b['name'])}. Nice one!")
                else:
                    flash("error", f"The email to {tidy_name(b['name'])} DID go, but it couldn't be saved here. Don't send it again.")
                    ss["data"]["biz:" + key] = {**b, "status": "Applied", "applied_by": "Email", "sent_to": to,
                                                "sent_at": now_uk().isoformat()}
                st.rerun()
    else:
        st.info("Sending from the app is off until GMAIL_ADDRESS and GMAIL_APP_PASSWORD are in Secrets. You can still send it yourself:")
        x, y, z = st.columns(3)
        if problems or not checked:
            x.button("Open in Gmail", disabled=True, width="stretch", key=f"gm-{tag}")
        else:
            x.link_button("Open in Gmail", gmail_link(to, subject, body), width="stretch", type="primary")
        y.download_button("Download CV", cv, cv_filename(P), "application/pdf", width="stretch", key=f"cv2-{tag}")
        if z.button("Mark as sent", width="stretch", disabled=bool(problems) or not checked, key=f"done-{tag}"):
            if record("Email"):
                flash("success", "Marked as sent.")
            st.rerun()
    for p in problems:
        st.caption(p)


def page_apply() -> None:
    if not TO_DO:
        with st.container(key="card-empty"):
            heading("Your shortlist is empty", "Search for places, tick the ones you like, and they'll appear here with an email ready to go.")
            if st.button("Find places", type="primary"):
                ss["go"] = "Find places"
                st.rerun()
        return
    order = {"Email": 0, "Apply online": 1, "Pop in": 2, "Needs checking": 3, "Not checked yet": 4}
    keys = sorted(TO_DO, key=lambda k: (order[route(TO_DO[k])], TO_DO[k]["miles"]))
    if ss.get("pick") not in keys:
        ss["pick"] = keys[0]
    left, right = st.columns([1, 1.75], gap="medium")
    with left:
        with st.container(key="card-list"):
            key = st.selectbox(f"Shortlist ({len(keys)})", keys, key="pick",
                               format_func=lambda k: f"{tidy_name(TO_DO[k]['name'])} · {route(TO_DO[k])}")
            b = TO_DO[key]
            way = route(b)
            conf = b.get("confidence", "")
            tone = {"High": "good", "Medium": "good", "Low": "warn"}.get(conf, "")
            show(chip(way, "accent") + (chip("Website match: " + conf.lower(), tone) if conf and conf != "Added by you" else "")
                 + (chip("Has a vacancies page", "good") if b.get("careers_url") else "")
                 + "".join(chip(m) for m in b.get("makes") or []))
            site = safe_link(b.get("website", ""))
            here = b.get("place", "confirmed") == "confirmed" and bool(b.get("miles"))
            trip = f"{b['miles']} miles, {b['walk']} min walk, {b['cycle']} min by bike" if here else ""
            co = b.get("company") or {}
            boss = ", ".join(d["name"] + (" (owner)" if d["owner"] else "") for d in co.get("directors") or [])
            rows = [("Type", esc(b["kind"].capitalize() or b["sector"])),
                    ("Address" if here else "Registered", esc(", ".join(x for x in (b.get("address"), b.get("postcode")) if x))), ("Getting there", esc(trip)),
                    ("Phone", esc(b.get("phone"))),
                    ("Website", f'<a href="{esc(site)}" target="_blank" rel="noopener">{esc(site.split("//")[-1].strip("/")[:60])}</a>' if site else ""),
                    ("Run by", esc(boss)),
                    ("Company", f'<a href="{esc(co["url"])}" target="_blank" rel="noopener">{esc(co["legal"])}</a>, since {esc(co["since"])}' if co else "")]
            show('<div class="kv">' + "".join(f"<span>{k}</span><div>{v}</div>" for k, v in rows if v) + "</div>")
            level, note = work_rule(b, SCHOOL_AGE)
            if note:
                (st.error if level == "no" else st.warning)(note)
            if co and co.get("status") != "active":
                st.error(f"Companies House lists this company as {co.get('status', 'closed').replace('-', ' ')}. Check they're still open before you apply.")
            elif co and not co.get("sure"):
                st.warning("The company match is a best guess, so double-check the names before you use them.")
            if b.get("place") == "registered":
                st.warning("This is a registered address, which could be someone's home or their accountant. Don't turn up there.")
            if conf == "Low":
                st.warning("The website might belong to a different business. Open it and check before you email.")
            if here:
                st.link_button("Bus route on Google Maps", directions_url(P["postcode"], b), width="stretch")
            if len(b.get("emails") or []) > 1:
                st.caption("Other addresses found: " + ", ".join(e for e in b["emails"] if e != b.get("email"))[:200])
            with st.expander("How this was found"):
                for n in (b.get("reasons") or []) + (b.get("notes") or []):
                    st.caption(n)
                st.caption("Source: " + (b.get("source") or ""))
            if st.button("Check details again", width="stretch", help="Looks everything up afresh. Useful after adding a new key."):
                try:
                    run_lookups([b], home_location(P["postcode"]), again=True)
                except FinderError as exc:
                    st.error(str(exc))
            if st.button("Remove from shortlist", width="stretch"):
                if save({"biz:" + key: None}, f"Removed {b['name']}"):
                    flash("success", f"Removed {tidy_name(b['name'])}.")
                st.rerun()
        pop = [TO_DO[k] for k in keys if route(TO_DO[k]) == "Pop in"]
        if pop:
            with st.container(key="card-pop"):
                heading("Print a pop-in list", f"{len(pop)} with no email. Small places often prefer meeting you anyway.")
                st.download_button("Download the list", build_popin_sheet(sorted(pop, key=lambda x: x["miles"]), P),
                                   "Places_to_pop_in.pdf", "application/pdf", width="stretch")
    with right:
        if level == "no":
            return
        with st.container(key="card-write"):
            if way == "Email":
                heading("Your email", "Written for this business. Change anything you like so it sounds like you.")
                compose(key, b)
            else:
                if way == "Apply online":
                    heading("Apply on their website", "They take applications online. Your CV below is already matched to the job type.")
                    st.link_button("Open their vacancies" if b.get("careers_url") else "Search for their vacancies",
                                   apply_online_url(b, P["town"]), type="primary", width="stretch")
                    st.caption("Before you start, check the advert for a minimum age and whether they take people still in Year 11.")
                elif way == "Needs checking":
                    heading("Find out where they trade", "No email or shop address turned up yet. A quick search or phone call usually sorts it.")
                    if b.get("phone"):
                        st.markdown(f"**Ring:** {esc(b['phone'])}")
                    st.link_button("Search for them on Google", google_search_url(b, P["town"]), type="primary", width="stretch")
                else:
                    heading("Pop in or ring", "No email turned up, so go in person with a printed CV, or phone and ask for the manager.")
                    if b.get("phone"):
                        st.markdown(f"**Ring:** {esc(b['phone'])}")
                    if co.get("sure") and co.get("directors"):
                        st.markdown(f"**Ask for:** {esc(co['directors'][0]['name'])}")
                    show('<div class="hs" style="font-size:.95rem;line-height:1.6">'
                         + esc(f"“Hi, I'm {P['first_name']}. I'm {P['age']} and I live in {P['area']}. I'm looking for part-time work at weekends "
                               "and after school. Is the manager free for a minute?”") + "</div>")
                if st.button("Done, I've applied", width="stretch", key=f"m-{key}"):
                    if mark(key, b, "Online" if way == "Apply online" else "In person"):
                        flash("success", f"{tidy_name(b['name'])} moved to Track.")
                    st.rerun()
                with st.expander("I found an email address"):
                    compose(key, b)
        with st.container(key="card-cv"):
            heading("The CV that goes with it", f"Matched to: {b['sector']}")
            pdf = cv_pdf(P, b["sector"])
            st.image(cv_image(pdf), width="stretch")
            st.download_button("Download this CV", pdf, cv_filename(P), "application/pdf", width="stretch")


# ------------------------------------------------------------------
# Page 3: Track
# ------------------------------------------------------------------
def page_track() -> None:
    if not DONE:
        with st.container(key="card-empty"):
            heading("No applications yet", "Once you send your first one, you'll see replies to chase and results here.")
        return
    due = {k: b for k, b in DONE.items() if follow_up_due(b)}
    if due:
        with st.container(key="card-due"):
            heading("Time to follow up", f"No reply after {FOLLOW_UP_DAYS} days. One polite nudge is fine, then leave it.")
            key = st.selectbox("Who", sorted(due, key=lambda k: due[k]["sent_at"]),
                               format_func=lambda k: f"{tidy_name(due[k]['name'])} · emailed {when(due[k]['sent_at'])}")
            with st.expander("Write the follow-up", expanded=True):
                compose(key, due[key], follow_up=True)
    with st.container(key="card-track"):
        heading("Everywhere you've applied", "Change the result when you hear back. Notes are for names, times and anything to remember.")
        keys = sorted(DONE, key=lambda k: DONE[k].get("sent_at", ""), reverse=True)
        df = pd.DataFrame([{"Business": tidy_name(DONE[k]["name"]), "Applied": when(DONE[k].get("sent_at")),
                            "How": DONE[k].get("applied_by", ""), "Result": DONE[k]["status"], "Notes": DONE[k].get("note", ""),
                            "Phone": DONE[k].get("phone", ""), "Emailed to": DONE[k].get("sent_to", "")} for k in keys])
        ed = st.data_editor(df, hide_index=True, width="stretch", disabled=["Business", "Applied", "How", "Phone", "Emailed to"],
                            key=f"track-{len(keys)}",
                            column_config={"Result": st.column_config.SelectboxColumn(options=STATUSES, required=True),
                                           "Notes": st.column_config.TextColumn(width="large")})
        changes = {}
        for i, k in enumerate(keys):
            result, note = ed.at[i, "Result"], ed.at[i, "Notes"] or ""
            if result != DONE[k]["status"] or note != DONE[k].get("note", ""):
                changes["biz:" + k] = {**DONE[k], "status": result, "note": note}
        if st.button("Save changes", type="primary", disabled=not changes):
            if save(changes, "Updated results"):
                if any(v["status"] == "Got the job" for v in changes.values()):
                    st.balloons()
                flash("success", "Saved.")
            st.rerun()


# ------------------------------------------------------------------
# Page 4: My profile
# ------------------------------------------------------------------
def page_profile() -> None:
    left, right = st.columns([1.6, 1], gap="medium")
    with left, st.container(key="card-profile"):
        heading("About you", "This fills in every email and CV. Make sure it's all true and sounds like you.")
        with st.form("profile", border=False):
            new: Dict[str, Any] = {}
            a, b, c = st.columns([1.2, 1.4, .6])
            new["first_name"] = a.text_input("First name", P["first_name"])
            new["surname"] = b.text_input("Surname", P["surname"])
            new["age"] = c.text_input("Age", P["age"])
            a, b = st.columns(2)
            new["email"] = a.text_input("Email", P["email"])
            new["phone"] = b.text_input("Phone", P["phone"])
            a, b = st.columns(2)
            new["postcode"] = a.text_input("Home postcode", P["postcode"], help="Used for distances only. It never goes on the CV or emails.")
            new["area"] = b.text_input("Area shown to employers", P["area"])
            stage = st.radio("School year", ["school", "post16"], index={"school": 0, "post16": 1}.get(P["stage"]), horizontal=True,
                             format_func={"school": "In Year 11 now", "post16": "Finished Year 11"}.get)
            a, b = st.columns(2)
            new["school"] = a.text_input("School or college", P["school"], placeholder="Left off the CV if blank")
            new["education"] = b.text_input("What you're studying", P["education"], placeholder="e.g. Year 11, taking 9 GCSEs")
            new["availability"] = st.text_input("When you're free", P["availability"])
            new["travel"] = st.text_input("How you get around", P["travel"])
            new["strengths"] = st.text_area("Strengths (one per line)", P["strengths"], height=140)
            a, b = st.columns([1.6, 1])
            new["exp_title"] = a.text_input("Experience", P["exp_title"])
            new["exp_when"] = b.text_input("When", P["exp_when"])
            new["exp_points"] = st.text_area("What you did (one per line)", P["exp_points"], height=120)
            new["interests"] = st.text_input("Interests", P["interests"])
            new["referee"] = st.text_input("Reference", P["referee"], placeholder="Only add someone who has agreed. Left off if blank.")
            if st.form_submit_button("Save profile", type="primary"):
                new = {k: v.strip() for k, v in new.items()}
                new["stage"] = stage or ""
                if new["email"] and not EMAIL_RE.match(new["email"]):
                    st.error("That email address doesn't look right.")
                else:
                    if save({"profile": new}, "Updated profile"):
                        flash("success", "Profile saved.")
                    st.rerun()
    with right:
        with st.container(key="card-ready"):
            heading("Ready to race?")
            gaps = profile_gaps()
            items = [(not gaps, "Profile complete" if not gaps else "Still needed: " + ", ".join(gaps)),
                     (CAN_SEND, f"Sends from {GMAIL}" if CAN_SEND else "Gmail isn't linked yet"),
                     (bool(PARENT), f"Copies go to {PARENT}" if PARENT else "No parent copy set (optional)"),
                     (bool(GOOGLE_KEY), f"Google Maps on, {max(0, google_left())} lookups left today" if GOOGLE_KEY else "Google Maps off (optional, finds more websites)"),
                     (bool(CH_KEY), "Companies House on" if CH_KEY else "Companies House off (optional, shows who runs a place)"),
                     (STORE.permanent, "Everything is saved" if STORE.permanent else "Saving isn't set up yet")]
            show("".join(f'<div class="check"><i class="{"y" if ok else "n"}">{"✓" if ok else "–"}</i><div>{esc(t)}</div></div>' for ok, t in items))
        with st.container(key="card-rules"):
            heading("The work rules" + ("" if SCHOOL_AGE else " after Year 11"))
            if SCHOOL_AGE:
                st.markdown(
                    "These apply until the **last Friday in June of Year 11**, even once you're 16.\n\n"
                    "- School days: up to 2 hours\n- Saturday: up to 8 hours\n- **Sunday: up to 2 hours**\n"
                    "- Term time: up to 12 hours a week in total\n- Only between 7am and 7pm\n- An hour's break after 4 hours\n\n"
                    "The employer applies for a **work permit** from the council where the job is. In Wolverhampton that's free: "
                    "childemployment@wolverhampton.gov.uk or 01902 555233.")
                st.link_button("Check the rules on GOV.UK", PERMIT_URL, width="stretch")
            else:
                st.markdown("The school-age limits and work permits no longer apply. Under-18s still have their own limits on hours and breaks.")


{"Find places": page_find, "Apply": page_apply, "Track": page_track, "My profile": page_profile}[page]()
