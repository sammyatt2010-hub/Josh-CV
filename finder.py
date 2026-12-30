"""Finds businesses near home, works out how far they are, and looks up how to contact them."""
import math
import re
import time
from typing import Any, Callable, Dict, List, Optional, Tuple
from urllib.parse import quote_plus

import requests

import contacts as c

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
    data = c._free_get_json(f"https://api.postcodes.io/postcodes/{pc}")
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
            resp = requests.post(server, data={"data": query}, headers=c.FREE_HEADERS, timeout=(5, 35))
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
            "reasons": [], "notes": [], "looked_up": False, "contact_name": "", "email": ""}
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
        email = c.clean_email((tags.get("email") or tags.get("contact:email") or "").split(";")[0])
        site = tags.get("website") or tags.get("contact:website") or ""
        if site and not site.startswith("http"):
            site = "https://" + site
        out.append(_record(
            id=f"osm-{el['type'][0]}{el['id']}", name=tags["name"].strip(), sector=sector, kind=kind, lat=lat, lon=lon,
            address=" ".join(x for x in (tags.get("addr:housenumber"), tags.get("addr:street")) if x),
            postcode=tags.get("addr:postcode", ""), town=tags.get("addr:city", ""), website=site,
            phone=c.normalise_uk_phone(phone) or "", emails=[email] if email else [], email=email or "",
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
                    postcode=pc, website=p.get("websiteUri", ""), phone=c.normalise_uk_phone(p.get("nationalPhoneNumber", "")) or "",
                    chain=is_chain(name), makes=makes_in_name(name)[:2] if s == "Cars & motorsport" else [],
                    dealer="dealer" in kind, source="Google Maps", **t))
    return out, used


def google_match(biz: Dict[str, Any], key: str) -> Optional[Dict[str, str]]:
    """The same business on Google Maps: must be within about 300 metres AND share its name."""
    bias = {"circle": {"center": {"latitude": biz["lat"], "longitude": biz["lon"]}, "radius": 500.0}}
    body = {"textQuery": f"{biz['name']} {biz['town'] or 'Wolverhampton'}", "pageSize": 5, "locationBias": bias}
    for p in _places(body, key):
        near = miles_between(biz["lat"], biz["lon"], p["location"]["latitude"], p["location"]["longitude"]) < 0.2
        name = (p.get("displayName") or {}).get("text", "")
        if near and c._sim(name, biz["name"]) >= 0.34:
            street, pc = _split_uk_address(p.get("formattedAddress", ""))
            return {"name": name, "website": p.get("websiteUri", ""), "address": street, "postcode": pc,
                    "phone": c.normalise_uk_phone(p.get("nationalPhoneNumber", "")) or ""}
    return None


def merge(lists: List[List[Dict[str, Any]]]) -> List[Dict[str, Any]]:
    """Joins sources: the same name within about 250 metres is one business. Nearest first."""
    merged: List[Dict[str, Any]] = []
    for biz in [b for lst in lists for b in lst]:
        twin = next((m for m in merged if m["id"] == biz["id"] or (
            miles_between(m["lat"], m["lon"], biz["lat"], biz["lon"]) < 0.16
            and (m["name"].lower() == biz["name"].lower() or c._sim(m["name"], biz["name"]) >= 0.6))), None)
        if not twin:
            merged.append(dict(biz))
            continue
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


def look_up(biz: Dict[str, Any], home: Dict[str, Any], google: Optional[Callable] = None) -> Dict[str, Any]:
    """Fills in website, email, phone and vacancies page. `google` is a function that spends one Google lookup."""
    b = dict(biz)
    b["looked_up"] = True
    notes: List[str] = []
    site, listed = b["website"], bool(b["website"])
    if b["chain"]:
        b["notes"] = ["National chain: these take applications through their own website, so there's no email to find."]
        return b
    if (not site or not b["phone"]) and google and b["name"].lower() not in GENERIC_NAMES:
        try:
            hit = google(b)
            if hit:
                notes.append(f"Google Maps: matched '{hit['name']}'")
                for k in ("website", "phone", "address", "postcode"):
                    b[k] = b[k] or hit[k]
                site, listed = b["website"], bool(b["website"])
        except FinderError as exc:
            notes.append(str(exc))

    finder = c.ContactFinder()
    if site:
        d = c.domain_of(site) or ""
        if c.is_blocked_domain(d):
            notes.append(f"Their only listed page is on {d}, so there's no website to check")
            site = ""
        else:
            b["confidence"], b["reasons"] = "High", [f"website listed on {b['source'] if biz['website'] else 'Google Maps'}"]
    elif b["name"].lower() in GENERIC_NAMES or _make_from(b["name"]):
        notes.append("The name is too general to find the right website safely")
    else:
        found = finder.auto_discover_website(b["name"], location=b["town"] or home["town"], postcode=b["postcode"] or None)
        site = found.get("url") or ""
        b["confidence"], b["reasons"] = found.get("confidence") or "", found.get("reasons") or []
        notes += found.get("notes") or []

    if site:
        got = finder.scrape_contact_channels(site, names=[b["name"]])
        b["website"] = got.get("resolved_url") or site if not listed else site
        if not got["pages_checked"]:
            notes.append("Their website didn't respond")
        emails, dead = c.filter_deliverable(got["emails"])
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
    b["email"] = best_email(b["emails"])
    if b["email"]:
        b["contact_name"] = c.first_name_from_email(b["email"]) or ""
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
    return "Pop in" if b.get("looked_up") else "Not checked yet"


def apply_online_url(b: Dict[str, Any], town: str) -> str:
    return b.get("careers_url") or ("https://www.google.com/search?q="
                                    + quote_plus(f"{b['name']} careers part time {town} age 16"))
