"""Locate each numbered entry in the printed book and list all source headings."""
import argparse
import csv
import io
import json
from pathlib import Path
import re
import subprocess
import unicodedata

ROOT = Path(__file__).resolve().parents[1]
CLAIM = re.compile(r"^\*\*([A-Za-z -]+) ((?:[A-Z]\.)?\d+(?:\.\d+)?[a-z]?) \((.+?)\)\.\*\*")
NUMBER = re.compile(r"^\*\*(?:Theorem|Proposition|Lemma|Definition|Remark|Example|Corollary|Construction) \S*\d")
RESULT_NUMBER = r"\d+\.\d+[a-z]?"
THEOREM_PAIR = re.compile(rf"\bTheorems ({RESULT_NUMBER}) and ({RESULT_NUMBER})\b")
HEADING = re.compile(r"^(#{2,4}) (.*)")
RESULT_FIELDS = ["volume", "id", "number", "kind", "title", "page", "source", "line", "section"]
SECTION_FIELDS = ["volume", "level", "heading", "source", "line"]


def require(condition, message):
    if not condition:
        raise ValueError(message)


def save(path, fields, rows, write):
    buf = io.StringIO()
    out = csv.DictWriter(buf, fields, lineterminator="\n")
    out.writeheader()
    out.writerows(rows)
    if write:
        path.write_text(buf.getvalue())
    else:
        require(path.read_text() == buf.getvalue(), f"Stale {path.name}")


def check_statement_order(chapter, statements):
    """Allow 2.2a after 2.2, without renumbering later citations."""
    number, suffix = 0, "a"
    for key in statements:
        if key == f"{chapter}.{number + 1}":
            number += 1
            suffix = "a"
        else:
            require(number > 0 and suffix <= "z" and key == f"{chapter}.{number}{suffix}",
                    "Unexpected result number " + key)
            suffix = chr(ord(suffix) + 1)


def inventory(directory):
    meta = json.loads((directory / "book.json").read_text())
    volume = meta["volume"]
    source = directory / (meta["slug"] + ".md")
    pdf = source.with_suffix(".pdf")
    text = subprocess.check_output(["pdftotext", "-layout", pdf, "-"], text=True)
    pages = unicodedata.normalize("NFKC", text).rstrip("\f").split("\f")
    require(all(len(page.strip()) > 90 for page in pages), f"Empty page in {pdf}")
    contents = source.read_text()
    for label in re.findall(r"^\*Figure ([0IVX]+\.\d+)\.", contents, re.M):
        captions = re.findall(r"(?m)^[ \t]*Figure " + re.escape(label) + r"\.", text)
        require(len(captions) == 1, "Missing or repeated caption " + label)
    # The series identifier survives changes to the printed chapter number.
    with (directory / "proofs/numbering.tsv").open() as fh:
        addresses = list(csv.DictReader(fh, delimiter="\t"))
    with (directory / "proofs/equations.tsv").open() as fh:
        equations = list(csv.DictReader(fh, delimiter="\t"))
    for rows in (addresses, equations):
        for field in ("id", "number"):
            require(len({r[field] for r in rows}) == len(rows), "Duplicate " + field)
    keys = {row["number"]: row for row in addresses}
    require(list(keys) == [m[2] for line in contents.splitlines() if (m := CLAIM.match(line))],
            "Manuscript order differs from proofs/numbering.tsv")
    tags = re.findall(r"\\tag\{(.*?)\}", contents)
    require(tags == [r["number"] for r in equations], "Equation map differs from manuscript")
    for chapter, body in re.findall(r"(?ms)^## (\d+)\. (.*?)(?=^## |\Z)", contents):
        statements = [m[2] for line in body.splitlines() if (m := CLAIM.match(line))]
        check_statement_order(chapter, statements)
        numbers = re.findall(r"\\tag\{(.*?)\}", body)
        require(numbers == [f"{chapter}.{n+1}" for n in range(len(numbers))],
                "Nonsequential equations in Chapter " + chapter)
    # Predecessor references have their own numerical addresses.
    prose = re.sub(r"\[\d+, [^]\n]+\]", "", contents.partition("## References")[0])
    prose = THEOREM_PAIR.sub(r"Theorem \1 and Theorem \2", prose)
    for kind, key in re.findall(rf"\b(Theorem|Proposition|Definition|Corollary|Lemma|Remark|Construction|Example) ({RESULT_NUMBER})\b", prose):
        require(key in keys and keys[key]["kind"] == kind, f"Invalid reference to {kind} {key}")
    results, sections, span = {}, [], {}
    for number, line in enumerate(contents.splitlines(), 1):
        here = dict(volume=volume, source=source.name, line=number)
        if m := HEADING.match(line):
            level = len(m[1])
            span = {k: v for k, v in span.items() if k < level}
            span[level] = m[2]
            sections.append(dict(**here, level=level, heading=m[2]))
        entry = CLAIM.match(line)
        require(entry or not NUMBER.match(line), f"Unparsed label in {volume} at {number}")
        if not entry:
            continue
        kind, key, title = entry.groups()
        row = keys[key]
        require((kind, title) == (row["kind"], row["title"]), "Outdated address for " + key)
        prefix = re.escape(title.split()[0].split("-")[0])
        pattern = re.compile(re.escape(kind) + r"\s+" + re.escape(key) + r"\s*\(\s*" + prefix)
        hits = [j for j, page in enumerate(pages, 1) if pattern.search(page)]
        require(len(hits) == 1 and key not in results, f"Ambiguous location for {volume} {key} {hits}")
        results[key] = dict(**here, kind=kind, id=row["id"], number=key, title=title, page=hits[0], section=" / ".join(span.values()))
    if volume != "Introduction" and meta.get("focus") is not None:
        # The printed index is generated from TeX labels. Compare it against
        # an independent search for the headings in the typeset body.
        index = text.rsplit("\nIndex of results\n", 1)[-1].partition("\nReferences\n")[0]
        rows = re.findall(rf"(?m)^[ \t]*({RESULT_NUMBER})[ \t]+(\w+)[ \t]+[^\n]+?[ \t]+(\d+)[ \t]*$", index)
        expected = [(key, entry["kind"], str(entry["page"])) for key, entry in results.items()]
        require(rows == expected, "Printed index and result pages disagree")
    print(f"{volume} · {len(pages)} pages · {len(results)} numbered entries · {len(sections)} headings")
    return list(results.values()), sections


def update(directory,write=False):
    rows, sections = inventory(directory)
    save(directory / "sections.csv", SECTION_FIELDS, sections, write)
    save(directory / "results.csv", RESULT_FIELDS, rows, write)
    return rows

if __name__=="__main__":
    import sys
    update(Path.cwd(),"--write" in sys.argv)
