#!/usr/bin/env python3
"""Google Maps software-company research: Islamabad + Rawalpindi.

Setup:
    python -m pip install playwright
    python -m playwright install chromium
Run:
    python islamabad_rawalpindi_scraper.py --target 200

Collects public listing details (name, website) and role-based email addresses
published on company sites. No API key. Uses a SQLite checkpoint for resume.
Results are not guaranteed: searches may be incomplete or blocked.

Google Maps restricts bulk downloads; use automated collection only where
authorized and stop if Maps shows an access restriction. See
https://www.google.com/help/terms_maps/
"""
from __future__ import annotations

import argparse
import csv
import html
import ipaddress
import logging
import os
import sqlite3
from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import dataclass
import re
import socket
import time
from html.parser import HTMLParser
from pathlib import Path
from urllib.error import HTTPError, URLError
from urllib.parse import parse_qs, quote, unquote, urljoin, urlsplit, urlunsplit
from urllib.request import HTTPRedirectHandler, Request, build_opener
from urllib.robotparser import RobotFileParser

from playwright.sync_api import Error as PlaywrightError
from playwright.sync_api import TimeoutError as PlaywrightTimeout
from playwright.sync_api import sync_playwright

DEFAULT_OUTPUT = "islamabad_rawalpindi_software_companies.csv"
DEFAULT_TARGET = 200
CITIES = ("Islamabad", "Rawalpindi")
USER_AGENT = "CompanyContactFinder/1.0"
EMAIL_RE = re.compile(
    r"\b[A-Za-z0-9][A-Za-z0-9._%+\-]{0,63}@[A-Za-z0-9.-]+\.[A-Za-z]{2,24}\b"
)
# Collect public role-based business addresses, not individual employees.
ROLES = {
    "hr", "jobs", "careers", "career", "hiring", "recruitment", "recruiting",
    "talent", "talentacquisition", "people", "info", "contact", "hello",
    "office", "admin", "sales", "support", "business", "inquiries",
    "enquiries", "marketing", "connect", "team", "general", "help",
    "customerservice", "partnerships", "recruit", "apply", "enquiry",
    "inquiry", "contactus", "businessdevelopment", "hrdepartment"
}
LINK_KEYWORDS = re.compile(r"contact|career|recruit|hiring|vacanc|job|about", re.I)
EXCLUDED_HOSTS = {
    "facebook.com", "instagram.com", "linkedin.com", "twitter.com",
    "x.com", "youtube.com", "wa.me", "whatsapp.com", "tiktok.com",
    "google.com", "maps.google.com", "goo.gl", "linktr.ee"
}
LOG = logging.getLogger("scraper")


def hostname(url: str) -> str:
    return (urlsplit(url).hostname or "").lower().removeprefix("www.")


def normalize_website(value: str) -> str:
    """Extract an ordinary website URL, including Google outbound URLs."""
    value = html.unescape(value.strip())
    if not value:
        return ""
    try:
        initial = urlsplit(value)
        if hostname(value) == "google.com" and initial.path == "/url":
            params = parse_qs(initial.query)
            value = (params.get("q") or params.get("url") or [""])[0]
        parsed = urlsplit(value)
        host = hostname(value)
        if (parsed.scheme not in {"https", "http"} or not host
                or parsed.username or parsed.password
                or any(host == h or host.endswith("." + h) for h in EXCLUDED_HOSTS)):
            return ""
        return urlunsplit((parsed.scheme, parsed.netloc, parsed.path or "/", parsed.query, ""))
    except ValueError:
        return ""


def public_http_url(url: str) -> bool:
    """Refuse private or special-purpose network targets."""
    try:
        p = urlsplit(url)
        if p.scheme not in {"http", "https"} or not p.hostname or p.username or p.password:
            return False
        port = p.port or (443 if p.scheme == "https" else 80)
        if port not in {80, 443}:
            return False
        ips = {item[4][0] for item in socket.getaddrinfo(p.hostname, port, type=socket.SOCK_STREAM)}
        return bool(ips) and all(ipaddress.ip_address(ip).is_global for ip in ips)
    except (OSError, ValueError):
        return False


class PublicRedirects(HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        if not public_http_url(newurl):
            raise URLError("Non-public redirect refused")
        return super().redirect_request(req, fp, code, msg, headers, newurl)


class NoRedirects(HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


def fetch(url: str, limit: int = 2_000_000, follow_redirects: bool = True) -> tuple[str, str]:
    if not public_http_url(url):
        raise URLError("Non-public or invalid URL refused")
    request = Request(url, headers={"User-Agent": USER_AGENT, "Accept": "text/html,text/plain,*/*;q=0.1"})
    opener = build_opener(PublicRedirects() if follow_redirects else NoRedirects())
    with opener.open(request, timeout=12) as response:
        final_url = response.geturl()
        content_type = response.headers.get_content_type()
        if content_type not in {"text/html", "application/xhtml+xml", "text/plain"}:
            raise ValueError(f"Skipped content type: {content_type}")
        body = response.read(limit + 1)
        if len(body) > limit:
            raise ValueError("Page exceeds download limit")
        try:
            decoded = body.decode(response.headers.get_content_charset() or "utf-8", errors="replace")
        except LookupError:
            decoded = body.decode("utf-8", errors="replace")
        return final_url, decoded


class ContactParser(HTMLParser):
    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.links: list[str] = []
        self.text: list[str] = []
        self.mailto: list[str] = []
        self.hidden = 0

    def handle_starttag(self, tag, attrs):
        if tag in {"script", "style", "template", "noscript"}:
            self.hidden += 1
        if tag == "a" and not self.hidden:
            href = dict(attrs).get("href") or ""
            if href.lower().startswith("mailto:"):
                self.mailto.append(unquote(href[7:].split("?")[0]))
            elif href:
                self.links.append(href)

    def handle_endtag(self, tag):
        if tag in {"script", "style", "template", "noscript"} and self.hidden:
            self.hidden -= 1

    def handle_data(self, data):
        if not self.hidden:
            self.text.append(data)


def extract_contacts(markup: str) -> tuple[set[str], list[str]]:
    parser = ContactParser()
    parser.feed(markup)
    text = " ".join(parser.text + parser.mailto)
    # Support ordinary explicitly published forms such as info [at] example [dot] com.
    text = re.sub(r"\s*(?:\[at\]|\(at\))\s*", "@", text, flags=re.I)
    text = re.sub(r"\s*(?:\[dot\]|\(dot\))\s*", ".", text, flags=re.I)
    emails = set()
    for address in EMAIL_RE.findall(text):
        address = address.lower()
        local, domain = address.rsplit("@", 1)
        role = re.sub(r"[^a-z]", "", local)
        prefix = re.split(r"[._+\-]", local)[0]
        if (role in ROLES or prefix in ROLES) and not (
            domain in {"example.com", "example.org", "example.net", "domain.com"}
            or domain.endswith((".example", ".invalid", ".test"))
            or domain.split(".")[-1] in {"png", "jpeg", "jpg", "gif", "svg", "webp"}
        ):
            emails.add(address)
    return emails, parser.links


def robots_for(url: str, cache: dict) -> RobotFileParser | None:
    p = urlsplit(url)
    origin = f"{p.scheme}://{p.netloc}"
    if origin in cache:
        return cache[origin]
    parser = RobotFileParser(origin + "/robots.txt")
    try:
        _, body = fetch(parser.url, limit=500_000)
        parser.parse(body.splitlines())
    except HTTPError as exc:
        if exc.code in {404, 410}:
            parser.parse([])  # No robots.txt file.
        else:
            parser = None  # Permission/error/temporary restriction: skip.
    except (OSError, ValueError):
        parser = None
    cache[origin] = parser
    return parser


def permitted_fetch(url: str, cache: dict) -> tuple[str, str]:
    # Recheck public URL and robots permission at every redirect destination.
    for _ in range(5):
        if not public_http_url(url):
            raise ValueError("Non-public or invalid URL")
        robots = robots_for(url, cache)
        if robots is None or not robots.can_fetch(USER_AGENT, url):
            raise ValueError("robots.txt disallows or could not be checked")
        delay = robots.crawl_delay(USER_AGENT) or robots.crawl_delay("*") or 1.0
        if delay > 60:
            raise ValueError("Site requests an extended crawl delay")
        time.sleep(max(1.0, delay))
        try:
            return fetch(url, follow_redirects=False)
        except HTTPError as exc:
            if exc.code not in {301, 302, 303, 307, 308} or not exc.headers.get("Location"):
                raise
            url = urljoin(url, exc.headers["Location"])
    raise ValueError("Too many website redirects")


def find_company_emails(website: str, page_limit: int = 5) -> set[str]:
    """Search home page and a bounded set of linked contact/careers pages."""
    if not website:
        return set()
    cache: dict = {}
    pending = [website]
    visited: set[str] = set()
    emails: set[str] = set()
    sitehost = hostname(website)
    while pending and len(visited) < page_limit:
        url = pending.pop(0)
        if url in visited:
            continue
        visited.add(url)
        try:
            final_url, document = permitted_fetch(url, cache)
            if len(visited) == 1:
                sitehost = hostname(final_url)
            if hostname(final_url) != sitehost:
                continue
            found, links = extract_contacts(document)
            emails.update(found)
            for link in links:
                full = urljoin(final_url, link)
                p = urlsplit(full)
                full = urlunsplit((p.scheme, p.netloc, p.path, p.query, ""))
                if (p.scheme in {"http", "https"} and hostname(full) == sitehost
                        and LINK_KEYWORDS.search(p.path)
                        and full not in visited and full not in pending):
                    pending.append(full)
            # Some sites don't expose contact links in their raw HTML.
            if len(visited) == 1:
                for path in ("/contact", "/contact-us", "/careers", "/about"):
                    candidate = urljoin(final_url, path)
                    if candidate not in visited and candidate not in pending:
                        pending.append(candidate)
            # Recruitment and contact links are more valuable than generic pages.
            pending.sort(key=lambda u: (0 if re.search(r"career|job|hiring|recruit|vacanc", u, re.I)
                                       else 1 if re.search(r"contact", u, re.I) else 2))
            if len(emails) >= 8:
                break
        except (OSError, ValueError) as exc:
            LOG.debug("Website page skipped: %s (%s)", url, exc)
    return emails


SEARCH_TERMS = (
    "software companies", "software houses", "software development companies",
    "web development companies", "mobile app development companies",
    "custom software development", "IT software services", "AI software companies",
)
CITY_RE = re.compile(r"\b(?:Islamabad|Rawalpindi|Rwp|Islamabad Capital Territory)\b", re.I)
TECH_RE = re.compile(r"software|web (?:design|development)|website design|app development|"
                     r"information technology|\bit (?:consult|service|solution)|"
                     r"computer (?:consult|support|service)|tech(?:nology|nologies)?|"
                     r"artificial intelligence|digital solutions|software development", re.I)
UNRELATED_RE = re.compile(r"restaurant|hotel|school|college|university|hospital|"
                           r"real estate|grocery|computer repair|computer store|"
                           r"computer accessories|electronics store|training cent(?:er|re)", re.I)
END_RE = re.compile(r"(?:you.ve reached the end of the list|end of results|end of the list)", re.I)


class AccessBlocked(RuntimeError):
    """Stop immediately rather than attempt to bypass an access restriction."""


class TemporaryMapsError(RuntimeError):
    """A navigation or loading error; the checkpoint remains resumable."""


@dataclass(frozen=True)
class Place:
    name: str
    website: str
    address: str
    category: str


def default_queries() -> list[str]:
    # Interleave cities so both are researched before proceeding to further terms.
    return [f"{term} in {city}, Pakistan" for term in SEARCH_TERMS for city in CITIES]


def place_key(href: str) -> str:
    """Prefer the stable ID embedded in public place links; fall back to path."""
    url = unquote(href)
    match = re.search(r"!1s(0x[0-9a-f]+:0x[0-9a-f]+|ChI[A-Za-z0-9_-]+)", url, re.I)
    if match:
        return match.group(1).lower()
    match = re.search(r"!16s(/g/[A-Za-z0-9_-]+)", url)
    if match:
        return match.group(1)
    p = urlsplit(href)
    return p.path.rstrip("/").casefold()


def company_key(name: str) -> str:
    name = name.casefold().strip()
    name = re.sub(r"\b(?:\(pvt\)|pvt\.?|private|limited|ltd\.?|inc\.?|llc|smc)\b", " ", name)
    return re.sub(r"[^\w]", "", name)


def email_order(email: str) -> tuple[int, str]:
    local = email.split("@", 1)[0]
    if re.match(r"^(hr|jobs?|careers?|hiring|recruit|talent|apply)", local):
        return 0, email
    if re.match(r"^(info|contact|hello|office|enquir|inquir)", local):
        return 1, email
    return 2, email


def safe_cell(value: str) -> str:
    value = (value or "").strip()
    return "'" + value if value.startswith(("=", "+", "-", "@", "\t", "\r")) else value


class Checkpoint:
    """SQLite is the source of truth; CSV is an atomic, regenerable export."""
    def __init__(self, path: Path):
        path.parent.mkdir(parents=True, exist_ok=True)
        self.db = sqlite3.connect(path)
        self.db.row_factory = sqlite3.Row
        self.db.executescript("""
            CREATE TABLE IF NOT EXISTS searches(
                query TEXT PRIMARY KEY, completed INTEGER NOT NULL DEFAULT 0
            );
            CREATE TABLE IF NOT EXISTS candidates(
                id INTEGER PRIMARY KEY,
                place_key TEXT UNIQUE NOT NULL,
                href TEXT NOT NULL,
                label TEXT NOT NULL,
                query TEXT NOT NULL,
                status TEXT NOT NULL DEFAULT 'pending',
                reason TEXT NOT NULL DEFAULT ''
            );
            CREATE TABLE IF NOT EXISTS companies(
                id INTEGER PRIMARY KEY,
                name TEXT NOT NULL,
                name_key TEXT UNIQUE NOT NULL,
                website TEXT NOT NULL DEFAULT '',
                site_key TEXT NOT NULL DEFAULT '',
                email TEXT NOT NULL DEFAULT '',
                address TEXT NOT NULL DEFAULT '',
                category TEXT NOT NULL DEFAULT '',
                enriched INTEGER NOT NULL DEFAULT 0
            );
            CREATE UNIQUE INDEX IF NOT EXISTS unique_site
                ON companies(site_key) WHERE site_key <> '';
        """)

    def close(self):
        self.db.close()

    def count(self) -> int:
        return self.db.execute("SELECT COUNT(*) FROM companies").fetchone()[0]

    def completed(self, query: str) -> bool:
        row = self.db.execute("SELECT completed FROM searches WHERE query=?", (query,)).fetchone()
        return bool(row and row[0])

    def mark_complete(self, query: str):
        self.db.execute("INSERT OR REPLACE INTO searches VALUES(?,1)", (query,))
        self.db.commit()

    def add_candidates(self, hits: dict[str, tuple[str, str]], query: str) -> int:
        before = self.db.total_changes
        self.db.executemany(
            "INSERT OR IGNORE INTO candidates(place_key,href,label,query) VALUES(?,?,?,?)",
            [(key, href, label, query) for key, (href, label) in hits.items()]
        )
        self.db.commit()
        return self.db.total_changes - before

    def pending_candidates(self):
        return list(self.db.execute("SELECT * FROM candidates WHERE status='pending' ORDER BY id"))

    def mark_candidate(self, candidate_id: int, status: str, reason: str = ""):
        self.db.execute("UPDATE candidates SET status=?,reason=? WHERE id=?",
                        (status, reason, candidate_id))
        self.db.commit()

    def add_company(self, place: Place) -> bool:
        name = place.name.strip()
        key = company_key(name)
        site = hostname(place.website) if place.website else ""
        if not key:
            return False
        existing = self.db.execute(
            "SELECT * FROM companies WHERE name_key=? OR (site_key<>'' AND site_key=?)",
            (key, site)
        ).fetchone()
        if existing:
            # Improve a previously discovered company that had no website, unless
            # that domain is already attached to another company record.
            if place.website and not existing["website"] and not self.db.execute(
                "SELECT 1 FROM companies WHERE site_key=?", (site,)
            ).fetchone():
                self.db.execute(
                    "UPDATE companies SET website=?,site_key=?,enriched=0 WHERE id=?",
                    (place.website, site, existing["id"])
                )
                self.db.commit()
            return False
        self.db.execute(
            """INSERT INTO companies(name,name_key,website,site_key,address,category,enriched)
               VALUES(?,?,?,?,?,?,?)""",
            (name, key, place.website, site, place.address, place.category, int(not place.website))
        )
        self.db.commit()
        return True

    def unenriched(self):
        return list(self.db.execute("SELECT id,name,website FROM companies WHERE enriched=0 ORDER BY id"))

    def save_email(self, company_id: int, emails: set[str]):
        email = "; ".join(sorted(emails, key=email_order))
        self.db.execute("UPDATE companies SET email=?,enriched=1 WHERE id=?", (email, company_id))
        self.db.commit()

    def retry_blank_emails(self):
        self.db.execute("UPDATE companies SET enriched=0 WHERE website<>'' AND email=''")
        self.db.commit()

    def export(self, path: Path, email_only: bool = False) -> int:
        path.parent.mkdir(parents=True, exist_ok=True)
        temporary = path.with_name(path.name + ".tmp")
        query = "SELECT name,email,website FROM companies"
        if email_only:
            query += " WHERE email<>''"
        query += " ORDER BY id"
        rows = list(self.db.execute(query))
        with temporary.open("w", newline="", encoding="utf-8-sig") as f:
            writer = csv.DictWriter(f, fieldnames=["name", "email", "website"])
            writer.writeheader()
            for row in rows:
                writer.writerow({key: safe_cell(row[key]) for key in writer.fieldnames})
        os.replace(temporary, path)
        return len(rows)

    def stats(self):
        return self.db.execute(
            "SELECT COUNT(*),SUM(website<>''),SUM(email<>''),SUM(enriched=0) FROM companies"
        ).fetchone()


def check_maps_access(page, response=None):
    if response is not None and response.status in {401, 403, 429}:
        raise AccessBlocked(f"Google Maps returned HTTP {response.status}; stopping.")
    url = page.url.lower()
    if "/sorry/" in url or "consent.google." in url:
        raise AccessBlocked("Google Maps displayed consent/verification. Review it in your normal browser; script stopped.")
    try:
        banner = page.get_by_text(
            re.compile(r"unusual traffic|verify (?:that )?you are human|our systems have detected", re.I)
        ).first
        if banner.is_visible():
            raise AccessBlocked("Google Maps displayed an access verification. Script stopped.")
    except PlaywrightError:
        pass


def maps_goto(page, url: str, timeout_ms: int = 50_000):
    last_error = None
    for attempt in range(2):
        try:
            response = page.goto(url, wait_until="domcontentloaded", timeout=timeout_ms)
            check_maps_access(page, response)
            if response is not None and response.status >= 500:
                raise TemporaryMapsError(f"Maps returned HTTP {response.status}")
            return
        except (PlaywrightError, TemporaryMapsError) as exc:
            check_maps_access(page)
            last_error = exc
            if attempt == 0:
                page.wait_for_timeout(4000)
    raise TemporaryMapsError(str(last_error))


def feed_snapshot(feed) -> dict:
    return feed.evaluate("""(el) => ({
        rows: [...el.querySelectorAll('a[href*="/maps/place/"]')].map(a => ({
            href: a.href, label: a.getAttribute('aria-label') || a.innerText || ''
        })),
        atBottom: el.scrollTop + el.clientHeight >= el.scrollHeight - 8,
        text: el.innerText.slice(-1500)
    })""")


def collect_search(page, query: str, cp: Checkpoint, per_query: int,
                   load_wait: float, max_scrolls: int) -> int:
    """Search and incrementally save visible links while a Maps feed loads."""
    LOG.info("\nSearching: %s", query)
    maps_goto(page, "https://www.google.com/maps/search/" + quote(query, safe="") + "?hl=en")
    feed = page.locator('[role="feed"]').first
    try:
        feed.wait_for(state="visible", timeout=35_000)
        feed.locator('a[href*="/maps/place/"]').first.wait_for(state="attached", timeout=30_000)
    except PlaywrightTimeout:
        check_maps_access(page)
        # A genuine no-results state can be completed. A layout or network failure cannot.
        if page.get_by_text(re.compile(r"no results found|couldn.t find any results", re.I)).first.is_visible():
            cp.mark_complete(query)
            return 0
        raise TemporaryMapsError("Results panel/listings did not finish loading")
    discovered: dict[str, tuple[str, str]] = {}
    new_total = 0

    def consume(snap: dict):
        nonlocal new_total
        batch = {}
        for row in snap["rows"]:
            href, label = row["href"].strip(), row["label"].strip()
            if not href or not label:
                continue
            key = place_key(href)
            if len(discovered) + len(batch) >= per_query:
                break
            if key not in discovered:
                batch[key] = (href, label)
        discovered.update(batch)
        if batch:
            new_total += cp.add_candidates(batch, query)

    stagnant = 0
    completed = False
    for scroll_number in range(max_scrolls):
        check_maps_access(page)
        snap = feed_snapshot(feed)
        consume(snap)
        if len(discovered) >= per_query:
            completed = True
            break
        if snap["atBottom"] and END_RE.search(snap["text"]):
            completed = True
            break
        before = len(discovered)
        feed.evaluate("(el) => el.scrollBy(0, Math.max(350, Math.floor(el.clientHeight * .8)))")
        # Always give dynamic cards time to appear. At the bottom, wait longer for new pages.
        page.wait_for_timeout(1200)
        after_scroll = feed_snapshot(feed)
        consume(after_scroll)
        deadline = time.monotonic() + (load_wait if after_scroll["atBottom"] else min(3.0, load_wait))
        while time.monotonic() < deadline and len(discovered) < per_query:
            check_maps_access(page)
            snap = feed_snapshot(feed)
            consume(snap)
            if snap["atBottom"] and END_RE.search(snap["text"]):
                completed = True
                break
            # At the bottom, a changed card count means lazy loading progressed.
            if len(discovered) > before and not snap["atBottom"]:
                break
            page.wait_for_timeout(700)
        snap = feed_snapshot(feed)
        consume(snap)
        if completed or len(discovered) >= per_query:
            completed = True
            break
        stagnant = stagnant + 1 if snap["atBottom"] and len(discovered) == before else 0
        LOG.info("  Scroll %d: %d listings (%d new across searches)", scroll_number + 1,
                 len(discovered), new_total)
        if stagnant >= 3:
            # Three full waits at the bottom are a bounded end-of-feed heuristic.
            completed = True
            break
    if completed:
        cp.mark_complete(query)
    else:
        LOG.warning("Scroll budget reached; this query remains resumable.")
    LOG.info("Search finished: %d listings; %d new candidates.", len(discovered), new_total)
    return new_total


def first_text(page, selectors: list[str], attr: str | None = None) -> str:
    for selector in selectors:
        try:
            loc = page.locator(selector).first
            if not loc.is_visible():
                continue
            result = loc.get_attribute(attr, timeout=2000) if attr else loc.inner_text(timeout=2000)
            if result and result.strip():
                return result.strip()
        except PlaywrightError:
            continue
    return ""


def read_place(page, href: str, label: str) -> Place:
    maps_goto(page, href)
    try:
        page.locator("h1").first.wait_for(state="visible", timeout=25_000)
    except PlaywrightTimeout:
        check_maps_access(page)
        raise TemporaryMapsError("Listing title did not finish loading")
    # Wait for actual address information, not just the heading.
    address_selector = 'button[data-item-id="address"]'
    try:
        page.locator(address_selector).first.wait_for(state="visible", timeout=12_000)
    except PlaywrightTimeout:
        check_maps_access(page)
    page.wait_for_timeout(1200)
    check_maps_access(page)
    name = first_text(page, ["h1"]) or label
    address = first_text(page, [address_selector], "aria-label")
    if not address:
        address = first_text(page, [address_selector, '[data-item-id="address"]'])
    address = re.sub(r"^Address:\s*", "", address, flags=re.I)
    category = first_text(page, ['button[jsaction*="pane.rating.category"]', 'button.DkEaL'])
    website = ""
    for selector in ('a[data-item-id="authority"]', 'a[aria-label^="Website:"]', 'a[aria-label="Website"]'):
        candidate = first_text(page, [selector], "href")
        website = normalize_website(candidate)
        if website:
            break
    return Place(name, website, address, category)


def relevant(place: Place) -> tuple[bool, str]:
    if not place.address or not CITY_RE.search(place.address):
        return False, "address not confirmed in Islamabad/Rawalpindi"
    label = place.category or ""
    if UNRELATED_RE.search(label):
        return False, "unrelated category"
    if not TECH_RE.search(label) and not TECH_RE.search(place.name):
        return False, "software/technology category not confirmed"
    return True, ""


def drain_candidates(page, cp: Checkpoint, target: int, output: Path, email_only: bool):
    for candidate in cp.pending_candidates():
        if cp.count() >= target:
            break
        try:
            place = read_place(page, candidate["href"], candidate["label"])
        except AccessBlocked:
            raise
        except (PlaywrightError, TemporaryMapsError) as exc:
            LOG.warning("  Listing temporarily unavailable: %s (%s)", candidate["label"], exc)
            # Leave pending for the next run (no tight retry loop).
            continue
        allowed, reason = relevant(place)
        if not allowed:
            cp.mark_candidate(candidate["id"], "skipped", reason)
            LOG.debug("  Skipped %s: %s", place.name, reason)
        else:
            added = cp.add_company(place)
            cp.mark_candidate(candidate["id"], "done", "" if added else "duplicate")
            if added:
                cp.export(output, email_only)
                LOG.info("  [%d/%d] %s | %s", cp.count(), target, place.name, place.website or "(no website listed)")
        page.wait_for_timeout(1500)


def enrich_websites(cp: Checkpoint, output: Path, email_only: bool, workers: int, pages_per_site: int):
    rows = cp.unenriched()
    if not rows:
        return
    LOG.info("\nChecking public emails on %d company websites (%d parallel workers).", len(rows), workers)
    pool = ThreadPoolExecutor(max_workers=workers)
    jobs = {}
    try:
        for row in rows:
            jobs[pool.submit(find_company_emails, row["website"], pages_per_site)] = row
        completed = 0
        for future in as_completed(jobs):
            row = jobs[future]
            completed += 1
            try:
                emails = future.result()
            except Exception as exc:
                LOG.warning("  Website check failed for %s: %s", row["name"], exc)
                continue  # resume later
            cp.save_email(row["id"], emails)
            cp.export(output, email_only)
            LOG.info("  [%d/%d] %s | %s", completed, len(rows), row["name"],
                     "; ".join(sorted(emails, key=email_order)) or "(no public email found)")
    finally:
        pool.shutdown(wait=True, cancel_futures=True)


def print_summary(cp: Checkpoint, output: Path, target: int, email_only: bool):
    saved = cp.export(output, email_only)
    count, websites, emails, pending = (int(n or 0) for n in cp.stats())
    LOG.info("\n=== Summary ===")
    LOG.info("Unique companies: %d / %d target", count, target)
    LOG.info("With websites: %d | With public emails: %d | Website checks pending: %d",
             websites, emails, pending)
    LOG.info("CSV rows: %d | File: %s", saved, output.resolve())
    if count < target:
        LOG.warning("Target shortfall: %d. Actual results depend on listings and access.", target - count)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--target", "--limit", type=int, default=DEFAULT_TARGET, help="Unique-company target, default 200")
    parser.add_argument("--query", action="append", help="Custom search query (repeatable); default searches both cities")
    parser.add_argument("--output", default=DEFAULT_OUTPUT)
    parser.add_argument("--checkpoint", help="SQLite path (default: CSV filename with .sqlite3)")
    parser.add_argument("--per-query", type=int, default=90, help="Maximum results per individual search")
    parser.add_argument("--load-wait", type=float, default=12, help="Seconds to wait for more results at the bottom of the feed")
    parser.add_argument("--max-scrolls", type=int, default=60, help="Maximum scroll cycles per query")
    parser.add_argument("--workers", type=int, default=4, help="Independent website-email workers (1–8)")
    parser.add_argument("--pages-per-site", type=int, default=5)
    parser.add_argument("--headless", action="store_true")
    parser.add_argument("--email-only", action="store_true", help="Filter CSV to rows with email (may be fewer than target)")
    parser.add_argument("--retry-blank-emails", action="store_true", help="Revisit previously checked sites without emails")
    parser.add_argument("--verbose", action="store_true")
    args = parser.parse_args()
    if not 1 <= args.target <= 500:
        parser.error("--target must be between 1 and 500")
    if not 1 <= args.per_query <= 120 or not 1 <= args.max_scrolls <= 100:
        parser.error("Invalid search bounds")
    if not 3 <= args.load_wait <= 45 or not 1 <= args.workers <= 8 or not 1 <= args.pages_per_site <= 10:
        parser.error("Invalid wait time, workers, or pages-per-site")
    logging.basicConfig(level=logging.DEBUG if args.verbose else logging.INFO, format="%(message)s")
    output = Path(args.output)
    checkpoint = Path(args.checkpoint) if args.checkpoint else output.with_suffix(".sqlite3")
    if checkpoint.resolve() == output.resolve():
        parser.error("CSV and checkpoint files must be different")
    cp = Checkpoint(checkpoint)
    interrupted = False
    access_blocked = False
    browser_failed = False
    try:
        LOG.info("Resuming: %d/%d companies. Checkpoint: %s", cp.count(), args.target, checkpoint)
        if args.retry_blank_emails:
            cp.retry_blank_emails()
        cp.export(output, args.email_only)
        if cp.count() < args.target:
            try:
                with sync_playwright() as playwright:
                    browser = playwright.chromium.launch(headless=args.headless)
                    try:
                        context = browser.new_context(locale="en-US")
                        search_page = context.new_page()
                        details_page = context.new_page()
                        # Recover listings saved before any previous interruption.
                        drain_candidates(details_page, cp, args.target, output, args.email_only)
                        queries = args.query or default_queries()
                        for index, query in enumerate(queries):
                            if cp.count() >= args.target:
                                break
                            if not cp.completed(query):
                                try:
                                    collect_search(search_page, query, cp, args.per_query, args.load_wait, args.max_scrolls)
                                except (TemporaryMapsError, PlaywrightError) as exc:
                                    check_maps_access(search_page)
                                    LOG.warning("Search not completed: %s (%s). Will retry on another run.", query, exc)
                            # Collect the two city searches in each pair before processing.
                            if args.query or index % 2 == 1 or index == len(queries) - 1:
                                drain_candidates(details_page, cp, args.target, output, args.email_only)
                    finally:
                        browser.close()
            except AccessBlocked as exc:
                LOG.error("%s No further Maps requests will be made.", exc)
                access_blocked = True
            except PlaywrightError as exc:
                browser_failed = True
                LOG.error("Browser unavailable: %s", exc)
                LOG.info("Install browser with: python -m playwright install chromium")
        if not access_blocked:
            enrich_websites(cp, output, args.email_only, args.workers, args.pages_per_site)
    except KeyboardInterrupt:
        interrupted = True
        LOG.info("\nStopped by user. Checkpoint retained.")
    finally:
        try:
            print_summary(cp, output, args.target, args.email_only)
        finally:
            cp.close()
    return 130 if interrupted else 1 if access_blocked or browser_failed else 0


if __name__ == "__main__":
    raise SystemExit(main())



