"""Josh's tailored emails, CV and pop-in sheet."""
import re
import smtplib
import ssl
from email.message import EmailMessage
from email.utils import formataddr, make_msgid
from typing import Any, Dict, List, Tuple
from urllib.parse import quote

from fpdf import FPDF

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
    return name.title() if name.isupper() and len(name) > 4 else name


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
    if not m:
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
