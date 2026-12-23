"""Check the local TeX inputs and PDF. This script does not fetch URLs."""
from collections import Counter
import hashlib
from pathlib import Path
import re
import subprocess
from urllib.parse import urlparse
from xml.etree import ElementTree as ET

from pypdf import PdfReader

ROOT = Path(__file__).resolve().parents[1]
PAPER = ROOT / "paper"
PDF = ROOT / "Controller-Degree.pdf"
TITLE = "Controller degree at the boundary of simultaneous stabilization"


def require(ok, what):
    if not ok:
        raise AssertionError(what)


def read_source():
    main = (PAPER / "main.tex").read_text(encoding="utf-8")
    inputs = re.findall(r"\\input\{([^}]+)\}", main)
    require(set(inputs + ["main"]) == {f.stem for f in PAPER.glob("*.tex")},
            "unexpected or missing source file")
    source = "\n".join([main, *((PAPER / (name+".tex")).read_text(encoding="utf-8")
                                for name in inputs)])
    labels = re.findall(r"\\label\{([^}]+)\}", source)
    refs = re.findall(r"\\(?:eq)?ref\{([^}]+)\}", source)
    items = re.findall(r"\\bibitem\{([^}]+)\}", source)
    cites = re.findall(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}", source)
    require(len(set(labels)) == len(labels), "duplicate source label")
    require(not (set(refs) - set(labels)), "missing label")
    require(set(items) == set(cites) and len(items) == len(set(items)), "citation mismatch")
    abstract = re.search(r"\\begin\{abstract\}(.*?)\\end\{abstract\}", source, re.S)[1]
    words = len(abstract.split())
    require(words <= 150, "abstract longer than 150 space-delimited tokens")
    require(source.count(r"\begin{CD}") == source.count(r"\end{CD}") == 1,
            "unexpected diagram count")
    print(f"Source: {len(inputs)+1} inputs, {len(labels)} labels, {len(refs)} references, "
          f"{len(cites)} citations, {len(items)} bibliography entries.")
    print(f"Abstract: {words} space-delimited tokens. One covering diagram.")
    uris = set(re.findall(r"\\href\{([^}]+)\}", source))
    for uri in uris:
        parts = urlparse(uri)
        require(parts.scheme == "https" and not parts.query and not parts.username, "URL check")
    return labels, items, uris, refs, cites


def rd(command):
    return subprocess.run(command, check=True, stdout=subprocess.PIPE).stdout


def check_content(pdf):
    text = rd(["pdftotext", "-layout", str(PDF), "-"]).decode("utf-8")
    flat = " ".join(text.split())
    for key in ["HAIBO LU", "Shanghai Institute of Technology", "GPT-6.3 Astra",
                "Declaration of AI use", "The author takes responsibility for the mathematical conclusions",
                "reviewing the proofs and reproducibility materials",
                "Theorem 1.2", "Theorem 1.3", "Corollary 2.3", "Example 2.4"]:
        require(key.lower() in flat.lower(), "PDF text missing " + key)
    require(all(flag not in text for flag in ["??", "\ufffd", "Undefined control sequence"]),
            "bad text marker")
    require(all(ord(c) >= 32 or c in "\n\r\t\f" for c in text), "unmapped control glyph")
    require(not re.search(r"[\ue000-\uf8ff]", text), "private-use glyph in extracted text")
    data = ET.fromstring(rd(["pdftotext", "-bbox", str(PDF), "-"]))
    pages = data.findall(".//{*}page")
    require(len(pages) == len(pdf.pages), "page count mismatch")
    margins = []
    for number, page in enumerate(pages, 1):
        width, height = float(page.get("width")), float(page.get("height"))
        require(abs(width-210*72/25.4) < 0.1 and abs(height-297*72/25.4) < 0.1,
                f"non-A4 page {number}")
        words = page.findall(".//{*}word")
        require(len(words) > 20, f"short page {number}")
        require(any(w.text == str(number) for w in words), f"missing page number {number}")
        for word in words:
            x0, y0, x1, y1 = [float(word.get(a)) for a in ("xMin", "yMin", "xMax", "yMax")]
            margins.append(min(x0, y0, width-x1, height-y1))
    require(min(margins) >= 18, "word bounding box within 18 points of a paper edge")
    fonts = rd(["pdffonts", str(PDF)]).decode().splitlines()[2:]
    require(fonts and all(row.split()[-5] == "yes" for row in fonts), "unembedded fonts")
    require(all("Type 3" not in row for row in fonts), "bitmap font")
    print(f"PDF: {len(pages)} numbered A4 pages, minimum word-to-edge distance "
          f"{min(margins):.1f} pt, {len(fonts)} embedded font entries.")
    return text.split("\f"), pages


def check_links(pdf, source_urls):
    internal = Counter()
    external = set()
    destinations = pdf.named_destinations
    for entry in destinations.values():
        page = pdf.get_destination_page_number(entry)
        require(page is not None and 0 <= page < len(pdf.pages), "invalid named destination")
    for page in pdf.pages:
        for obj in page.get("/Annots", []):
            ann = obj.get_object()
            require(ann["/Subtype"] == "/Link", "unexpected PDF annotation")
            action = ann["/A"]
            if action["/S"] == "/GoTo":
                require(action["/D"] in destinations, "missing link destination")
                internal[action['/D']] += 1
            elif action["/S"] == "/URI":
                external.add(action["/URI"])
            else:
                raise AssertionError("unexpected link action")
    require(external == source_urls, "external link set differs from source")
    print(f"Links: {sum(internal.values())} internal annotations with resolved targets, "
          f"{len(external)} distinct public URLs matching TeX.")
    return destinations, internal


def tag_at_destination(page, destination, number):
    # In this right-numbered layout the anchor sits just above the tag.
    # Poppler measures down from the top, PDF destinations up from the bottom.
    y = float(page.get("height")) - float(destination["/Top"])
    right = float(page.get("width")) - 25 * 72 / 25.4
    return any(word.text == f"({number})"
               and abs(float(word.get("xMax")) - right) <= 4
               and -2 <= float(word.get("yMin")) - y <= 15
               for word in page.findall(".//{*}word"))


def check_build(pdf, page_text, pages, destinations, internal, labels, items, refs, cites):
    build = ROOT / "work" / "build"
    if not (build / "main.log").exists():
        print("Build log absent. Run build.py before this script to audit TeX diagnostics.")
        return
    require((build / "main.pdf").read_bytes() == PDF.read_bytes(), "stale build")
    log = (build / "main.log").read_text(errors="replace")
    diagnostic = r"Warning|(?:^|\s)warning\b|Overfull|Underfull|^!|Missing character|duplicate ignored"
    require(not re.search(diagnostic, log, re.M), "TeX diagnostics present")
    aux = (build / "main.aux").read_text(errors="replace")
    # amsmath adds a pair of braces to explicit tags such as (3.10a).
    records = re.findall(
        r"\\newlabel\{([^}]+)\}\{\{(\{[\d.]+[a-z]\}|[^{}]*)\}\{(\d+)\}\{[^}]*\}\{([^}]+)\}",
        aux)
    links = {name: target for name, _, _, target in records}
    require(len(records) == len(labels) and set(labels) == set(links),
            "source and aux labels differ")
    numbers = set()
    equation_targets = set()
    for label, number, page, dest in records:
        require(dest in destinations, f"missing TeX destination for {label}")
        location = pdf.get_destination_page_number(destinations[dest])
        require(location + 1 == int(page), "wrong target page for " + label)
        if label.startswith("eq:"):
            require(dest not in equation_targets, "duplicate equation target " + dest)
            equation_targets.add(dest)
            number = number.strip("{}")
            require(number not in numbers, "duplicate equation tag " + number)
            numbers.add(number)
            require(f"({number})" in page_text[location], "equation tag absent for " + label)
            require(tag_at_destination(pages[location], destinations[dest], number),
                    "wrong within-page equation destination for " + label)
    require(equation_targets == {k for k in destinations if k.startswith(("equation.", "AMS."))},
            "unexpected PDF equation destinations")
    expected = Counter(links[key] for key in refs)
    expected.update("cite." + key for key in cites)
    require(expected == internal, "internal reference multiplicities disagree")
    print(f"Cross-check: all {len(records)} label pages, {len(equation_targets)} printed equation "
          "tags with within-page destinations, "
          "and link multiplicities agree.")
    for item in items:
        require("cite." + item in destinations, "missing citation target " + item)
    print("Build: zero diagnostic flags. All labeled and cited objects have PDF destinations.")


def main():
    labels, items, uris, refs, cites = read_source()
    pdf = PdfReader(PDF, strict=True)
    require(not pdf.is_encrypted and pdf.metadata.title == TITLE and
            pdf.metadata.author == "Haibo Lu", "metadata")
    page_text, pages = check_content(pdf)
    destinations, internal = check_links(pdf, uris)
    check_build(pdf, page_text, pages, destinations, internal, labels, items, refs, cites)
    print("SHA256", hashlib.sha256(PDF.read_bytes()).hexdigest())


if __name__ == "__main__":
    main()
