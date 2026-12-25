#!/usr/bin/env python3
"""Generate and check the reference list in docs/related-work.md.

The list is generated from docs/references.bib; --write regenerates it.
Without options, checks the list itself and needs no network. With --online,
also compares each entry with the record at Crossref, arXiv or the AFP.
Neither check shows that a source supports what the text says about it.
"""

from __future__ import annotations

import argparse
import html
import json
import re
import sys
import time
import unicodedata
import urllib.error
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from pathlib import Path

DOCUMENT = Path(__file__).resolve().parents[1] / "docs" / "related-work.md"
BIBLIOGRAPHY = DOCUMENT.with_name("references.bib")
START, END = "<!-- references:start -->", "<!-- references:end -->"
BIB_ENTRY = re.compile(r"^@(\w+)\{([^,\s]+),\n(.*?)^\}$", re.M | re.S)
BIB_FIELD = re.compile(r"^\s*(\w+)\s*=\s*\{(.*)\},?$")
ENTRY = re.compile(r"^(\d+)\. (.+)$")
CITATION = re.compile(r"\[(\d+)\](?!\()")
LINK = re.compile(r"\]\((https?://[^)\s]+)\)")
ATOM = "{http://www.w3.org/2005/Atom}"


def parse(text: str) -> tuple[list[tuple[int, str]], list[int]]:
    """Split the document into numbered references and the numbers cited."""
    body, _, rest = text.partition("\n## References\n")
    section = rest.partition("\n## ")[0]
    entries = [(int(m[1]), m[2]) for m in map(ENTRY.match, section.splitlines()) if m]
    return entries, [int(n) for n in CITATION.findall(body)]


def check_list(text: str) -> list[str]:
    entries, cited = parse(text)
    if not entries:
        return ["no references found"]
    problems = []
    numbers = [n for n, _ in entries]
    if numbers != list(range(1, len(numbers) + 1)):
        problems.append("references are not numbered 1, 2, 3 and so on")
    links: dict[str, int] = {}
    for number, entry in entries:
        found = LINK.findall(entry)
        if not found:
            problems.append(f"[{number}] has no DOI or other link")
        for link in found:
            if link in links:
                problems.append(f"[{number}] has the same link as [{links[link]}]")
            links[link] = number
    problems += [f"[{n}] is cited but not listed" for n in sorted(set(cited) - set(numbers))]
    problems += [f"[{n}] is listed but never cited" for n in sorted(set(numbers) - set(cited))]
    return problems


def read_bib(text: str) -> list[dict[str, str]]:
    """Entries of the .bib file, in order. Each field is one line, in braces.

    This is a small subset of BibTeX. Anything outside it raises ValueError,
    so that no entry or field is dropped without notice.
    """
    left = [line for line in BIB_ENTRY.sub("", text).splitlines() if line.strip()]
    if any(not line.startswith("%") for line in left):
        raise ValueError(f"cannot read: {next(x for x in left if not x.startswith('%'))!r}")
    entries, keys = [], set()
    for _, key, body in BIB_ENTRY.findall(text):
        if key in keys:
            raise ValueError(f"{key}: key used twice")
        keys.add(key)
        fields = {}
        for line in body.splitlines():
            field = BIB_FIELD.match(line)
            if not field or field[1].lower() in fields:
                raise ValueError(f"{key}: cannot read {line.strip()!r}")
            value = field[2]
            if value.startswith("{") and value.endswith("}"):
                value = value[1:-1]  # braces that keep the capitals of a title
            fields[field[1].lower()] = value
        missing = [name for name in ("author", "title", "year") if name not in fields]
        if missing:
            raise ValueError(f"{key}: no {', '.join(missing)}")
        entries.append(fields)
    return entries


def format_authors(field: str) -> str:
    """'Family, G. and others' as 'G. Family et al.', without the last stop."""
    names = field.split(" and ")
    others = names[-1] == "others"
    if others:
        names.pop()
    names = [" ".join(reversed(n.split(", ", 1))) for n in names]
    if others:
        return ", ".join(names) + " et al"
    if len(names) == 1:
        return names[0]
    return f"{', '.join(names[:-1])} and {names[-1]}"


def format_entry(fields: dict[str, str]) -> str:
    parts = [format_authors(fields["author"]), fields["title"]]
    venue = fields.get("journal") or fields.get("booktitle")
    venue = f"*{venue}*" if venue else fields.get("institution")
    date = " ".join(filter(None, (fields.get("month"), fields["year"]))) + (f"; {fields['note']}" if "note" in fields else "")
    parts.append(f"{venue}, {date}" if venue else date)
    if "doi" in fields:
        label, link = f"doi:{fields['doi']}", f"https://doi.org/{fields['doi']}"
    elif "eprint" in fields:
        label, link = f"arXiv:{fields['eprint']}", f"https://arxiv.org/abs/{fields['eprint']}"
    else:
        label, link = fields.get("urltext", "link"), fields.get("url")
    stopped = " ".join(p if p.endswith(("?", "!", ".")) else f"{p}." for p in parts)
    return f"{stopped} [{label}]({link})" if link else stopped


def generate(document: str, bibliography: str) -> str:
    """The document with the list between the markers rebuilt."""
    before, start, rest = document.partition(START)
    _, end, after = rest.partition(END)
    if not start or not end:
        raise ValueError(f"the document needs {START} and {END}")
    listed = "\n".join(f"{n}. {format_entry(e)}" for n, e in enumerate(read_bib(bibliography), 1))
    return f"{before}{START}\n\n{listed}\n\n{END}{after}"


def normalise(text: str) -> str:
    """Lower-case words only, without accents, markup or punctuation."""
    text = re.sub(r"<[^>]+>", " ", html.unescape(text))
    text = unicodedata.normalize("NFKD", text.replace("’", "'"))
    text = "".join(c for c in text if not unicodedata.combining(c)).lower()
    return " ".join(re.findall(r"[a-z0-9]+", text.replace("'", "")))


def compare(entry: str, title: str, author: str | None, years: set[int]) -> list[str]:
    """Differences between a list entry and the publisher's record."""
    # The visible text, so that a DOI or URL cannot satisfy a comparison.
    visible = re.sub(r"\[[^\]]*\]\([^)]*\)", "", entry)
    words = f" {normalise(visible)} "
    problems = []
    if f" {normalise(title)} " not in words:
        problems.append(f"title differs from the record: {title!r}")
    if author and f" {normalise(author)} " not in words:
        problems.append(f"first author in the record is {author!r}")
    if years and not years & {int(y) for y in re.findall(r"\b(?:19|20)\d\d\b", visible)}:
        problems.append(f"year in the record is {', '.join(map(str, sorted(years)))}")
    return problems


def fetch(url: str) -> str:
    request = urllib.request.Request(url, headers={"User-Agent": "citation-check"})
    for attempt in range(4):
        try:
            with urllib.request.urlopen(request, timeout=30) as response:
                return response.read().decode("utf-8")
        except urllib.error.HTTPError as error:
            if error.code not in (429, 500, 502, 503, 504) or attempt == 3:
                raise
        except (urllib.error.URLError, TimeoutError):
            if attempt == 3:
                raise
        time.sleep(3 * (attempt + 1))
    raise AssertionError("unreachable")


def record(link: str) -> tuple[str, str | None, set[int]] | None:
    """Title, first author and years for a link, or None if it cannot be checked."""
    if link.startswith("https://doi.org/"):
        doi = urllib.parse.quote(link.removeprefix("https://doi.org/"))
        work = json.loads(fetch(f"https://api.crossref.org/works/{doi}"))["message"]
        title = work["title"][0]
        authors = work.get("author") or [{}]
        keys = ("issued", "published-print", "published-online", "published")
        years = {work[k]["date-parts"][0][0] for k in keys if k in work}
        author = authors[0].get("family")
        if author and "given" not in authors[0]:
            author = author.split()[-1]  # the whole name is in the surname field
        return title, author, years - {None}
    if link.startswith("https://arxiv.org/abs/"):
        ident = link.removeprefix("https://arxiv.org/abs/")
        feed = ET.fromstring(fetch(f"https://export.arxiv.org/api/query?id_list={ident}"))
        entry = feed.find(f"{ATOM}entry")
        if entry is None or entry.find(f"{ATOM}author") is None:
            raise ValueError("arXiv has no such paper")
        title = " ".join(entry.findtext(f"{ATOM}title", "").split())
        author = entry.findtext(f"{ATOM}author/{ATOM}name", "").split()[-1]
        return title, author, {int(entry.findtext(f"{ATOM}published", "")[:4])}
    if link.startswith(("https://isa-afp.org/entries/", "https://www.isa-afp.org/entries/")):
        page = fetch(link)
        heading = re.search(r"<h1[^>]*>(.*?)</h1>", page, re.S)
        if heading is None:
            raise ValueError("AFP page has no heading")
        # Tags go without a space: the AFP wraps single capitals in their own.
        return " ".join(re.sub(r"<[^>]+>", "", heading[1]).split()), None, set()
    return None


def check_online(text: str) -> tuple[list[str], list[int]]:
    """Problems found, and the numbers of entries with no record to compare."""
    problems, unchecked = [], []
    for number, entry in parse(text)[0]:
        results = []
        for link in LINK.findall(entry):
            try:
                found = record(link)
            except (OSError, ValueError, KeyError, ET.ParseError) as error:
                problems.append(f"[{number}] could not be checked at {link}: {error}")
                results.append(None)
                continue
            if found:
                results.append(found)
                problems += [f"[{number}] {p}" for p in compare(entry, *found)]
            time.sleep(1)
        if not results:
            unchecked.append(number)
    return problems, unchecked


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--online", action="store_true", help="compare with publishers' records")
    parser.add_argument("--write", action="store_true", help="regenerate the list")
    args = parser.parse_args(argv)
    text = DOCUMENT.read_text(encoding="utf-8")
    try:
        generated = generate(text, BIBLIOGRAPHY.read_text(encoding="utf-8"))
    except ValueError as error:
        print(error)
        return 1
    if args.write:
        DOCUMENT.write_text(generated, encoding="utf-8")
        text = generated
    problems = check_list(text)
    if text != generated:
        problems.append("the list differs from references.bib: run `make references`")
    if args.online:
        found, unchecked = check_online(text)
        problems += found
        if unchecked:
            print("no record to compare, check by hand:", ", ".join(f"[{n}]" for n in unchecked))
    for problem in problems:
        print(problem)
    print(f"{len(parse(text)[0])} references, {len(problems)} problem(s)")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
