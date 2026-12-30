"""Finds a business's own website, email and phone. Carried over from Prospect Engine (same checks, same scoring)."""
import base64
import re
from concurrent.futures import ThreadPoolExecutor
from typing import Any, Dict, List, Optional, Set, Tuple
from urllib.parse import parse_qs, quote_plus, unquote, urljoin, urlparse

import requests
from bs4 import BeautifulSoup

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


EMAIL_RE = re.compile(r"[A-Za-z0-9._%+'-]+@(?:[A-Za-z0-9-]+\.)+[A-Za-z]{2,24}")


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
    m = EMAIL_RE.fullmatch(em)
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
    for raw in EMAIL_RE.findall(text):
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
    for raw in EMAIL_RE.findall(html or ""):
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
