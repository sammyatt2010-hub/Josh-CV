"""Pole Position: Josh's local job finder."""
import hmac
import html as html_lib
import re
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, timedelta
from threading import Lock
from typing import Any, Dict, List, Optional
from zoneinfo import ZoneInfo

import pandas as pd
import pypdfium2 as pdfium
import streamlit as st

import applications as ap
import finder as fd
from store import Store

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
    p = dict(ap.DEFAULT_PROFILE)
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
    return fd.locate_postcode(postcode)


@st.cache_data(ttl=43200, show_spinner=False)
def osm_results(sectors: tuple, home: Dict[str, Any], radius: float) -> List[Dict[str, Any]]:
    return fd.search_osm(list(sectors), home, radius)


@st.cache_data(ttl=600, show_spinner=False)
def cv_pdf(p: Dict[str, Any], sector: str) -> bytes:
    return ap.build_cv(p, sector)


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
def run_lookups(picked: List[Dict[str, Any]], home: Dict[str, Any]) -> None:
    lock, spent, left = Lock(), [0], google_left()

    def google(biz: Dict[str, Any]):
        with lock:
            if spent[0] >= left:
                return None
            spent[0] += 1
        return fd.google_match(biz, GOOGLE_KEY)

    bar = st.progress(0.0, "Finding contact details")
    changes: Dict[str, Any] = {}
    with ThreadPoolExecutor(max_workers=4) as pool:
        jobs = {pool.submit(fd.look_up, b, home, google if GOOGLE_KEY else None): b for b in picked}
        for i, job in enumerate(as_completed(jobs), 1):
            src = jobs[job]
            try:
                b = job.result()
            except Exception as exc:  # One odd website mustn't lose the rest
                b = {**src, "looked_up": True, "notes": [f"The lookup failed ({exc.__class__.__name__})"]}
            b["added_at"] = now_uk().isoformat()
            changes["biz:" + b["id"]] = b
            bar.progress(i / len(jobs), f"Checked {ap.tidy_name(b['name'])}")
    if spent[0]:
        changes.update(google_use_record(spent[0]))
    routes = [fd.route(b) for k, b in changes.items() if k.startswith("biz:")]
    if save(changes, f"Shortlisted {len(routes)}"):
        ss["results"] = [r for r in ss.get("results", []) if "biz:" + r["id"] not in changes]
        ss["go"] = "Apply"
        flash("success", f"Added {len(routes)} to the shortlist: {routes.count('Email')} to email, "
                         f"{routes.count('Apply online')} to apply online, {routes.count('Pop in')} to pop in to.")
    st.rerun()


def page_find() -> None:
    with st.container(key="card-search"):
        heading("What sort of place?", f"Searches around {P['postcode'] or 'home'}. No car needed: the walk and bike times are estimates.")
        sectors = st.pills("Type of work", list(fd.SECTORS), selection_mode="multi", default=["Cars & motorsport"],
                           key="sectors")
        a, b, c = st.columns([2, 1.2, 1], vertical_alignment="bottom")
        radius = a.slider("How far is OK? (miles by road)", 0.5, 8.0, 3.0, 0.5)
        use_google = b.toggle("Search Google Maps too", value=bool(GOOGLE_KEY), disabled=not GOOGLE_KEY,
                              help="Finds more places and their websites. Needs GOOGLE_PLACES_API_KEY in Secrets."
                              if not GOOGLE_KEY else f"{max(0, google_left())} Google lookups left today.")
        if c.button("Search", type="primary", width="stretch", disabled=not sectors):
            try:
                with st.spinner("Searching nearby"):
                    home = home_location(P["postcode"])
                    found, problems = [], []
                    try:
                        found.append(osm_results(tuple(sectors), home, radius))
                    except fd.FinderError as exc:
                        problems.append(str(exc))
                    if use_google and google_left() > 0:
                        try:
                            rows, used = fd.search_google(sectors, home, radius, GOOGLE_KEY, google_left())
                            found.append(rows)
                            save(google_use_record(used), "Google lookups")
                        except fd.FinderError as exc:
                            problems.append(str(exc))
                    if found or not problems:
                        ss["results"], ss["home"] = fd.merge(found), home
                        ss["search_n"] = ss.get("search_n", 0) + 1
                    for p in problems:
                        st.warning(p)
            except fd.FinderError as exc:
                st.error(str(exc))

    if "results" in ss:
        known = businesses()
        rows = [r for r in ss["results"] if r["id"] not in known]
        with st.container(key="card-results"):
            blocked = [r for r in rows if fd.work_rule(r, SCHOOL_AGE)[0] == "no"]
            rows = [r for r in rows if fd.work_rule(r, SCHOOL_AGE)[0] != "no"]
            heading(f"{len(rows)} places nearby", f"Tick up to {MAX_LOOKUPS}, then the app looks for their email, phone and vacancies page.")
            hide = st.toggle("Hide big national chains", value=False, help="Chains usually only take applications on their own website.")
            if hide:
                rows = [r for r in rows if not r["chain"]]
            if not rows:
                st.write("Nothing new here. Try a wider distance or another type of work.")
            else:
                df = pd.DataFrame([{
                    "Pick": False, "Business": ap.tidy_name(r["name"]), "What": r["kind"].capitalize(), "Miles": r["miles"],
                    "Walk (min)": r["walk"], "Bike (min)": r["cycle"],
                    "How to apply": "Online (chain)" if r["chain"] else "Website listed" if r["website"] else "To check",
                    "Bus": fd.directions_url(P["postcode"], r), "Worth knowing": fd.work_rule(r, SCHOOL_AGE)[1]} for r in rows])
                edited = st.data_editor(
                    df, hide_index=True, width="stretch", height=min(460, 40 + 35 * len(df)),
                    key=f"grid-{ss['search_n']}-{hide}-{len(known)}", disabled=[x for x in df.columns if x != "Pick"],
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
                    st.map(pd.DataFrame([{"lat": r["lat"], "lon": r["lon"]} for r in rows]), size=45, color="#FF6A3D")
            if blocked:
                st.caption(f"Left out {len(blocked)} that can't employ school-age teenagers: "
                           + ", ".join(ap.tidy_name(b["name"]) for b in blocked[:5]) + ".")
            st.caption("Map data from OpenStreetMap contributors"
                       + (" and Google Maps." if any(r["source"] == "Google Maps" for r in ss["results"]) else "."))

    with st.expander("Add a place yourself"):
        with st.form("manual", clear_on_submit=True):
            a, b = st.columns(2)
            name = a.text_input("Business name")
            sector = b.selectbox("Type of work", list(fd.SECTORS))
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
                        rec = fd._record(id=key, name=name.strip(), sector=sector, website=site, emails=[email] if email else [],
                                         email=email, source="Added by you", confidence="Added by you",
                                         looked_up=True, added_at=now_uk().isoformat())
                        if site:
                            with st.spinner("Checking their website"):
                                rec = fd.look_up(rec, {"town": P["town"]})
                            rec["email"], rec["confidence"] = email or rec["email"], "Added by you"
                            rec["added_at"] = now_uk().isoformat()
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
        subject0, body0 = ap.build_email({**b, "contact_name": who}, P, personal)
    else:
        who = b.get("contact_name", "")
        subject0, body0 = ap.build_follow_up(b, P)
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
                    ap.send(ap.build_message(P, to, subject, body, cv, GMAIL), secret("SMTP_HOST", "smtp.gmail.com"),
                            int(secret("SMTP_PORT", "465")), GMAIL, GMAIL_PW, PARENT)
            except (RuntimeError, ValueError) as exc:
                ss["sending"].pop(tag, None)
                st.error(str(exc))
            else:
                if record("Email"):
                    ss["sending"].pop(tag, None)
                    flash("success", f"Sent to {ap.tidy_name(b['name'])}. Nice one!")
                else:
                    flash("error", f"The email to {ap.tidy_name(b['name'])} DID go, but it couldn't be saved here. Don't send it again.")
                    ss["data"]["biz:" + key] = {**b, "status": "Applied", "applied_by": "Email", "sent_to": to,
                                                "sent_at": now_uk().isoformat()}
                st.rerun()
    else:
        st.info("Sending from the app is off until GMAIL_ADDRESS and GMAIL_APP_PASSWORD are in Secrets. You can still send it yourself:")
        x, y, z = st.columns(3)
        if problems or not checked:
            x.button("Open in Gmail", disabled=True, width="stretch", key=f"gm-{tag}")
        else:
            x.link_button("Open in Gmail", ap.gmail_link(to, subject, body), width="stretch", type="primary")
        y.download_button("Download CV", cv, ap.cv_filename(P), "application/pdf", width="stretch", key=f"cv2-{tag}")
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
    order = {"Email": 0, "Apply online": 1, "Pop in": 2, "Not checked yet": 3}
    keys = sorted(TO_DO, key=lambda k: (order[fd.route(TO_DO[k])], TO_DO[k]["miles"]))
    if ss.get("pick") not in keys:
        ss["pick"] = keys[0]
    left, right = st.columns([1, 1.75], gap="medium")
    with left:
        with st.container(key="card-list"):
            key = st.selectbox(f"Shortlist ({len(keys)})", keys, key="pick",
                               format_func=lambda k: f"{ap.tidy_name(TO_DO[k]['name'])} · {fd.route(TO_DO[k])}")
            b = TO_DO[key]
            way = fd.route(b)
            conf = b.get("confidence", "")
            tone = {"High": "good", "Medium": "good", "Low": "warn"}.get(conf, "")
            show(chip(way, "accent") + (chip("Website match: " + conf.lower(), tone) if conf and conf != "Added by you" else "")
                 + (chip("Has a vacancies page", "good") if b.get("careers_url") else "")
                 + "".join(chip(m) for m in b.get("makes") or []))
            site = safe_link(b.get("website", ""))
            trip = f"{b['miles']} miles, {b['walk']} min walk, {b['cycle']} min by bike" if b.get("miles") else ""
            rows = [("Type", esc(b["kind"].capitalize() or b["sector"])),
                    ("Address", esc(", ".join(x for x in (b.get("address"), b.get("postcode")) if x))), ("Getting there", esc(trip)),
                    ("Phone", esc(b.get("phone"))),
                    ("Website", f'<a href="{esc(site)}" target="_blank" rel="noopener">{esc(site.split("//")[-1].strip("/")[:60])}</a>' if site else "")]
            show('<div class="kv">' + "".join(f"<span>{k}</span><div>{v}</div>" for k, v in rows if v) + "</div>")
            level, note = fd.work_rule(b, SCHOOL_AGE)
            if note:
                (st.error if level == "no" else st.warning)(note)
            if conf == "Low":
                st.warning("The website might belong to a different business. Open it and check before you email.")
            if b.get("miles"):
                st.link_button("Bus route on Google Maps", fd.directions_url(P["postcode"], b), width="stretch")
            if len(b.get("emails") or []) > 1:
                st.caption("Other addresses found: " + ", ".join(e for e in b["emails"] if e != b.get("email"))[:200])
            with st.expander("How this was found"):
                for n in (b.get("reasons") or []) + (b.get("notes") or []):
                    st.caption(n)
                st.caption("Source: " + (b.get("source") or ""))
            if st.button("Remove from shortlist", width="stretch"):
                if save({"biz:" + key: None}, f"Removed {b['name']}"):
                    flash("success", f"Removed {ap.tidy_name(b['name'])}.")
                st.rerun()
        pop = [TO_DO[k] for k in keys if fd.route(TO_DO[k]) == "Pop in"]
        if pop:
            with st.container(key="card-pop"):
                heading("Print a pop-in list", f"{len(pop)} with no email. Small places often prefer meeting you anyway.")
                st.download_button("Download the list", ap.build_popin_sheet(sorted(pop, key=lambda x: x["miles"]), P),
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
                                   fd.apply_online_url(b, P["town"]), type="primary", width="stretch")
                    st.caption("Before you start, check the advert for a minimum age and whether they take people still in Year 11.")
                else:
                    heading("Pop in or ring", "No email turned up, so go in person with a printed CV, or phone and ask for the manager.")
                    if b.get("phone"):
                        st.markdown(f"**Ring:** {esc(b['phone'])}")
                    show('<div class="hs" style="font-size:.95rem;line-height:1.6">'
                         + esc(f"“Hi, I'm {P['first_name']}. I'm {P['age']} and I live in {P['area']}. I'm looking for part-time work at weekends "
                               "and after school. Is the manager free for a minute?”") + "</div>")
                if st.button("Done, I've applied", width="stretch", key=f"m-{key}"):
                    if mark(key, b, "Online" if way == "Apply online" else "In person"):
                        flash("success", f"{ap.tidy_name(b['name'])} moved to Track.")
                    st.rerun()
                with st.expander("I found an email address"):
                    compose(key, b)
        with st.container(key="card-cv"):
            heading("The CV that goes with it", f"Matched to: {b['sector']}")
            pdf = cv_pdf(P, b["sector"])
            st.image(cv_image(pdf), width="stretch")
            st.download_button("Download this CV", pdf, ap.cv_filename(P), "application/pdf", width="stretch")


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
                               format_func=lambda k: f"{ap.tidy_name(due[k]['name'])} · emailed {when(due[k]['sent_at'])}")
            with st.expander("Write the follow-up", expanded=True):
                compose(key, due[key], follow_up=True)
    with st.container(key="card-track"):
        heading("Everywhere you've applied", "Change the result when you hear back. Notes are for names, times and anything to remember.")
        keys = sorted(DONE, key=lambda k: DONE[k].get("sent_at", ""), reverse=True)
        df = pd.DataFrame([{"Business": ap.tidy_name(DONE[k]["name"]), "Applied": when(DONE[k].get("sent_at")),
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
