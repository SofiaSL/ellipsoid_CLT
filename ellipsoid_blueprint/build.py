"""Build the self-contained site for the Gaussian ellipsoid CLT."""

import argparse
import base64
from collections import Counter
import hashlib
from graphlib import TopologicalSorter
from html import escape
import json
from pathlib import Path
import re
import subprocess
import tempfile
from urllib.parse import quote


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
STANDARD = {"Classical.choice", "propext", "Quot.sound"}
MANUSCRIPT_SOURCE = HERE / "machinascript.tex"
MANUSCRIPT_PDF = MANUSCRIPT_SOURCE.with_suffix(".pdf")
REF_KINDS = {"thm": "Theorem", "prop": "Proposition", "lem": "Lemma", "cor": "Corollary",
             "sec": "Section", "eq": "Equation", "fig": "Figure"}
GUIDES = {
    "docs/critical-clt.md": "Proof guide",
    "docs/overview.md": "Lean dependency guide",
    "docs/building.md": "Build instructions",
    "scripts/replay_blueprint.py": "Replay script",
    "scripts/blueprint_audit.lean": "Lean audit",
}


def source_digest():
    table = hashlib.sha256()
    files = [ROOT / name for name in (
        "lean-toolchain", "lakefile.toml", "lake-manifest.json", "comparator.json",
        "scripts/blueprint_audit.lean", "scripts/replay_blueprint.py",
    )]
    files.extend(ROOT / name for name in ("main.lean", "challenge.lean", "solution.lean"))
    files.extend((ROOT / "Ellipsoid").rglob("*.lean"))
    for path in sorted(files, key=lambda p: p.relative_to(ROOT).as_posix()):
        name = path.relative_to(ROOT).as_posix()
        contents = path.read_bytes().replace(b"\r\n", b"\n")
        digest = hashlib.sha256(contents).hexdigest()
        table.update(f"{name}\0{digest}\n".encode())
    return table.hexdigest()


def load_catalog():
    return json.loads((HERE / "catalog.json").read_text(encoding="utf-8"))


def declaration_source(entry, record=None):
    path = ROOT / entry["file"]
    lines = path.read_text(encoding="utf-8").splitlines()
    name = entry["name"].rsplit(".", 1)[-1]
    header = re.compile(r"^(?:@\[.*?\]\s*)?(?:noncomputable\s+)?(?:def|theorem|lemma|abbrev|structure)\s+(?:[\w']+\.)*" +
                        re.escape(name) + r"(?=[\s:{(]|$)")
    starts = [i for i, line in enumerate(lines) if header.match(line)]
    if len(starts) != 1:
        raise ValueError(f"Expected one declaration of {name} in {entry['file']}, found {len(starts)}")
    start = starts[0]
    if record and record.get("line") is not None and record.get("endLine") is not None:
        first, last = record["line"], record["endLine"]
        if not (1 <= first <= start + 1 <= last <= len(lines)):
            raise ValueError(f"Kernel source range for {entry['name']} misses its declaration")
        excerpt = "\n".join(lines[first-1:last]).rstrip()
        return first, first + len(excerpt.splitlines()) - 1, excerpt
    end = start + 1
    while end < len(lines):
        line = lines[end]
        if line and not line[0].isspace() and not line.startswith(("where", "|")):
            break
        end += 1
    excerpt = "\n".join(lines[start:end]).rstrip()
    return start + 1, start + len(excerpt.splitlines()), excerpt


def prose_renderer(sections, nodes):
    """Link numbered references in the guides and explanations to the compiled paper index."""
    targets = {node["ref"]: key for key, node in nodes.items()}
    for key, section in sections.items():
        targets[section["ref"]] = key
        for part in section["parts"]:
            targets["Section " + part["number"]] = "part-" + part["number"]
    references = re.compile(r"\b(?:" + "|".join(map(re.escape, targets)) + r")\b(?!\.\d)")

    def markup(text, current=None):
        def link(match):
            label = match.group()
            target = targets[label]
            if target == current:
                return label
            return f'<a class="cite" href="#{escape(target)}">{label}</a>'

        safe = escape(text)
        safe = re.sub(r"\^(?:\(([^()<>]+)\)|(\d+|[a-zA-Z]))", r"<sup>\1\2</sup>", safe)
        # Single-letter subscripts can occur next to each other, as in D_iD_j.
        safe = re.sub(r"([A-Za-zΑ-Ωα-ωℓ𝔡‖])_(max|[A-Za-zα-ωℓ*])", r"\1<sub>\2</sub>", safe)
        safe = re.sub(r"([DK])ₘ₀", r"\1<sub>m<sub>0</sub></sub>", safe)
        return references.sub(link, safe)

    return markup


def tag_id(entry):
    return "lean-" + entry["name"].replace(".", "-")


def source_url(path):
    return "sources.html#" + quote(path)


def stylesheet():
    """Embed the site typefaces and license so both pages work offline."""
    css = (HERE / "style.css").read_text(encoding="utf-8")
    fonts = HERE / "fonts"
    for name in re.findall(r'url\("fonts/([^/"]+\.woff2)"\)', css):
        font = fonts / name
        encoded = base64.b64encode(font.read_bytes()).decode("ascii")
        css = css.replace(f'url("fonts/{font.name}")', f'url("data:font/woff2;base64,{encoded}")')
    license_text = (fonts / "OFL.txt").read_text(encoding="utf-8")
    return f"/*\n{license_text}*/\n{css}"


def render_sources(catalog, paper):
    """Keep the exact source files readable without a checkout or a running server."""
    lean_files = {entry["name"]: entry["file"] for entry in catalog["declarations"]}
    refs = paper["manuscriptIndex"]["references"]
    related = {}
    for key, row in paper["statements"].items():
        paths = {lean_files[name] for name in row["lean"]}
        for path in paths.union(row.get("sources", [])):
            link = f'<a href="index.html#{key}">{escape(refs[key]["ref"])}</a>'
            related.setdefault(path, []).append(link)
    links, sections = [], []
    for path in [*GUIDES, *sorted(related)]:
        label = escape(GUIDES.get(path, path))
        links.append(f'<li><a href="{source_url(path)}">{label}</a></li>')
        body = escape((ROOT / path).read_text(encoding="utf-8"), quote=False)
        back = " · ".join(related.get(path, []))
        paper_links = f'<p>Related paper results &nbsp; {back}</p>' if back else ""
        sections.append(f'<section id="{escape(path)}"><h2>{escape(path)}</h2>{paper_links}'
                        f'<pre><code>{body}</code></pre></section>')
    return f'''<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<link rel="icon" type="image/svg+xml" sizes="any" href="favicon.svg">
<title>Source files · Gaussian ellipsoid fitting</title>
<style>{stylesheet()}</style></head><body class="source-files">
<header><a href="index.html">← Paper blueprint</a> · <a href="sources.html">All source files</a></header>
{''.join(sections)}
<nav><h1>Source files</h1><p>Start with the proof guide for the main argument or the dependency guide to follow it through the Lean files. Each source file links back to the results it supports in the paper.</p><ul>{''.join(links)}</ul></nav></body></html>
'''


def status(entry, record):
    if record is None:
        return "pending", "Awaiting kernel replay"
    if set(record["axioms"]) - STANDARD:
        return "open", "Depends on an admission or additional axiom"
    return "checked", "Checked definition" if entry["kind"] == "Definition" else "Kernel checked"


def manuscript_digests():
    tex = MANUSCRIPT_SOURCE.read_bytes().replace(b"\r\n", b"\n")
    pdf = MANUSCRIPT_PDF.read_bytes()
    return {"sourceDigest": hashlib.sha256(tex).hexdigest(),
            "pdfDigest": hashlib.sha256(pdf).hexdigest()}


def manuscript_index(aux):
    """Read the numbered statements, their pages and their sections from the compiled manuscript."""
    if aux.with_suffix(".pdf").read_bytes() != MANUSCRIPT_PDF.read_bytes():
        raise ValueError("The PDF next to the .aux differs from the manuscript PDF.")
    labels = set(re.findall(r"\\label\{([^}]*)\}", MANUSCRIPT_SOURCE.read_text(encoding="utf-8")))
    # Explicitly tagged equations have an extra brace around their number.
    pattern = r"^\\newlabel\{([^}]+)\}\{\{\{?([^{}]+)\}?\}\{(\d+)\}\{(.*)\}\{([^{}]+)\}\{\}\}$"
    refs = {}
    for match in re.finditer(pattern, aux.read_text(encoding="utf-8"), re.MULTILINE):
        label, number, page, title, anchor = match.groups()
        if label not in labels:
            raise ValueError(f"Unexpected compiled label {label!r}. Recompile the manuscript.")
        if label in refs:
            raise ValueError(f"Duplicate manuscript label {label!r}")
        kind = REF_KINDS[label.split(":", 1)[0]]
        if kind in {"Theorem", "Corollary", "Proposition", "Lemma"} and anchor != f"{kind.lower()}.{number}":
            raise ValueError(f"Statement type or number disagrees with {label!r} in the compiled manuscript.")
        if anchor.startswith("appendix."):
            kind = "Appendix"
        ref = f"Equation ({number})" if kind == "Equation" else f"{kind} {number}"
        item = {"ref": ref, "page": int(page)}
        if not anchor.startswith(("AMS.", "equation.", "subsection.")):
            # A few appendix headings include citations or TeX accents.
            title = re.sub(r";\s*\\cite\s*\{[^}]+\}", "", title)
            item["title"] = title.replace(r"\'e", "é").replace("--", "–")
        refs[label] = item
    if labels != refs.keys():
        missing = sorted(labels - refs.keys())
        raise ValueError(f"Unresolved manuscript labels {missing}. Recompile the manuscript.")
    return {**manuscript_digests(), "references": refs}


def named_pages(refs, statements):
    """Resolve the PDF bookmarks that have no numbered label in the manuscript."""
    sections, _ = outline(refs)
    names = {"notation-index"}
    names.update(row["proof"]["destination"] for row in statements.values() if "proof" in row)
    for section in sections.values():
        for part in section["parts"]:
            if part["target"].startswith("nameddest="):
                names.add(part["target"].removeprefix("nameddest="))
    listing = subprocess.check_output(
        ["pdfinfo", "-dests", MANUSCRIPT_PDF], text=True)
    pages = {name: int(page) for page, name in re.findall(r'^[ \t]*(\d+)[ \t]+\[.*\][ \t]+"([^"]+)"', listing, re.M)
             if name in names}
    if names != pages.keys():
        raise ValueError(f"Missing PDF destinations: {sorted(names - pages.keys())}")
    return pages


def export_dolls():
    """Render the manuscript's TikZ figure as a standalone, font-free SVG."""
    preamble = MANUSCRIPT_SOURCE.read_text(encoding="utf-8").split(r"\begin{document}", 1)[0]
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        (folder / "dolls.tex").write_text(preamble + r"""
\usepackage[active,tightpage]{preview}
\setlength{\PreviewBorder}{4pt}
\begin{document}
\begin{preview}\color{ink}\dollfamily\end{preview}
\end{document}
""", encoding="utf-8")
        subprocess.run(["pdflatex", "-halt-on-error", "-interaction=nonstopmode", "dolls.tex"],
                       cwd=folder, check=True)
        subprocess.run(["dvisvgm", "--pdf", "--no-fonts", "--bbox=papersize", "--precision=3",
                        "-o", "dolls.svg", "dolls.pdf"], cwd=folder, check=True)
        svg = (folder / "dolls.svg").read_text(encoding="utf-8")
    # The labels are paths. Keep them legible on both GitHub color schemes.
    svg = svg.replace("<defs>", """<title>Nested cones as matryoshka dolls</title>
<style>
@media (prefers-color-scheme: dark) {
  g[fill="#152e40"], g[fill="#455d6b"] { fill: #e6edf3 }
  g[fill="#006963"] { fill: #83e2cf }
}
</style>
<defs>""", 1)
    publish("matryoshkas.svg", svg.encode("utf-8"))


def sync_manuscript(aux):
    paper = json.loads((HERE / "paper.json").read_text(encoding="utf-8"))
    index = manuscript_index(aux)
    paper["manuscriptIndex"] = index
    paper["namedPages"] = named_pages(index["references"], paper["statements"])
    prepare_paper(paper, load_catalog())
    publish("paper.json", (json.dumps(paper, indent=2, ensure_ascii=False) + "\n").encode())
    print("Synchronized manuscript labels and pages. Rebuild the blueprint to refresh the HTML.")


def check_manuscript(paper):
    """The replay archive has the TeX and PDF but does not require a local LaTeX installation."""
    if not (HERE / "matryoshkas.svg").is_file():
        raise ValueError("Missing illustration. Run python3 ellipsoid_blueprint/build.py --export-dolls.")
    index = paper.get("manuscriptIndex", {})
    fix = "Compile the manuscript and run python3 ellipsoid_blueprint/build.py --sync-manuscript."
    if any(index.get(k) != v for k, v in manuscript_digests().items()):
        raise ValueError(f"The manuscript source or PDF has changed. {fix}")
    aux = MANUSCRIPT_SOURCE.with_suffix(".aux")
    if aux.exists() and manuscript_index(aux) != index:
        raise ValueError(f"The manuscript index differs from the compiled labels. {fix}")


def check_reachability(roots, rows, field):
    reachable, todo = set(), list(roots)
    while todo:
        name = todo.pop()
        if name not in rows:
            raise ValueError(f"Missing item in dependency graph: {name}")
        if name not in reachable:
            reachable.add(name)
            todo.extend(rows[name][field])
    if reachable != rows.keys():
        raise ValueError(f"Unconnected proof steps: {sorted(rows.keys() - reachable)}")


def check_replay(catalog, audit, digest, require_complete):
    entries = catalog["declarations"]
    lookup = {e["name"]: e for e in entries}
    if len(lookup) != len(entries):
        raise ValueError("Duplicate Lean declaration in catalog")
    main = catalog["main"]
    if [e["name"] for e in entries if e["kind"] == "Main theorem"] != [main]:
        raise ValueError("The catalog must designate one main theorem")
    if audit and audit.get("sourceDigest") != digest:
        raise ValueError("Audit and current source digests differ. Replay the sources before rebuilding.")
    catalog_digest = hashlib.sha256((HERE/"catalog.json").read_bytes().replace(b"\r\n", b"\n")).hexdigest()
    if audit and audit.get("catalogDigest") != catalog_digest:
        raise ValueError("Audit and current catalog differ. Replay the displayed declarations.")
    toolchain = (ROOT/"lean-toolchain").read_text(encoding="utf-8").strip()
    if audit and audit.get("toolchain") != toolchain:
        raise ValueError("The audit toolchain does not match the repository.")
    if audit and audit.get("dependencyMode") != "transitive-reduction-of-selected-declarations":
        raise ValueError("Unknown dependency graph convention")
    records = {r["name"]: r for r in audit.get("declarations", [])}
    for row in records.values():
        if not isinstance(row.get("axioms"), list) or not isinstance(row.get("dependencies"), list):
            raise ValueError("Audit row is missing its kernel axiom or dependency list")
    if (audit or require_complete) and records.keys() != lookup.keys():
        raise ValueError("A complete replay of every catalog declaration is required")
    if require_complete:
        # Independent extensions have their own audit rows. Check the exact
        # dependency closure of the comparator theorem against the rest.
        primary = {k: r for k, r in records.items() if not lookup[k].get("additional")}
        check_reachability([main], primary, "dependencies")
        for name, record in records.items():
            if set(record["axioms"]) - STANDARD:
                raise ValueError(f"Unexpected axiom in {name}")
            if not set(record["dependencies"]) <= records.keys():
                raise ValueError(f"Unknown proof dependency in {name}")
    return lookup, records, toolchain


# The homepage shows the first two levels of the paper graph. Only the
# captions are shortened here. The statement index supplies all the edges.
BRANCHES = {
    "prop:surplus-clt": "The Gaussian surplus law",
    "prop:surplus-fit": "Completing a fit",
    "prop:deficit-fit": "Excluding a fit",
}

LEAF_CAPTIONS = {
    "lem:residual-geometry": "Residual geometry",
    "prop:uniform-support": "Uniform support",
    "lem:reference-cost": "Reference vector and tail cost",
    "lem:three-evaluations": "Concavity at three points",
    "lem:signed-supremum": "Signed supremum",
    "lem:initial-cap": "Initial variance",
    "prop:regular-separator": "Regular separators",
    "lem:one-cut": "One rank-one cut",
    "prop:width-band": "The width band",
    "cor:verified-cut-inputs": "Summing the cut errors",
    "prop:covariance-transport": "Variance under cuts",
    "prop:level-coupling": "Nearby trace levels",
    "prop:cap-removal": "Removing the cap",
    "lem:trace-localization": "Trace localization",
    "cor:direction-diameter": "Diameter of the directions",
    "cor:deterministic-weight-mean": "Mean support bound",
    "cor:reserved-block-score": "One score for all levels",
    "lem:martingale-limit": "Row martingale",
}


# Place the seven-column organogram by topic. Each tuple gives the paper
# label, horizontal center and half-width on a 0–14 scale, and a short title.
# Numbers, full titles and all edges come from the manuscript index.
GRAPH_ROWS = [
    [("thm:spectrum-macro", 3.5, 3, "Optimal minimum eigenvalue"),
     ("thm:spectrum-rank", 10.5, 3, "Ranks and multiplicities")],
    [("lem:semicircle-overlap", 2, 2, "Initial overlap"),
     ("thm:spectrum-edges", 8, 2.5, "The two spectral edges"),
     ("lem:spectrum-dual", 12.5, 1.5, "Dual rank")],
    [("thm:spectrum-bulk", 4, 3, "Spectrum of all fits"),
     ("thm:spectrum-price", 11, 2, "Joint spectral cost")],
    [("lem:spectrum-track", 2, 2, "Width and mean loss"),
     ("thm:joint-thresholds", 6, 2, "Joint thresholds"),
     ("prop:spectrum-price", 11, 2, "Initial loss")],
    [("lem:spectrum-start", 2, 2, "Initial dimension"),
     ("thm:main", 7, 3, "Ellipsoid fitting CLT"),
     ("lem:joint-signs", 12, 2, "Uniform sign tests")],
    [("prop:surplus-clt", 2, 2, BRANCHES["prop:surplus-clt"]),
     ("prop:surplus-fit", 7, 2, BRANCHES["prop:surplus-fit"]),
     ("prop:deficit-fit", 12, 2, BRANCHES["prop:deficit-fit"])],
    [("lem:joint-dimension", 2, 2, "Joint dimension"),
     ("prop:regular-separator", 5, 1, "Separator"),
     ("cor:deterministic-weight-mean", 7, 1, "Mean profile"),
     ("cor:reserved-block-score", 9, 1, "Block score"),
     ("lem:three-evaluations", 11, 1, "Concavity"),
     ("lem:signed-supremum", 13, 1, "Sign")],
    [("lem:martingale-limit", 1, 1, "Martingale"),
     ("prop:uniform-support", 3, 1, "Support"),
     ("lem:reference-cost", 5, 1, "Tail cost"),
     ("prop:spectral-support-comparison", 7, 1, "Signed sum"),
     ("cor:direction-diameter", 9, 1, "Diameter"),
     ("lem:shifted-support", 12, 2, "Shifted support")],
    [("lem:spectrum-sc", 2, 2, "GOE law"),
     ("lem:separator-tail", 5, 1, "Heavy tails"),
     ("lem:signed-velocity", 7, 1, "Derivative"),
     ("lem:trace-localization", 9, 1, "Trace"),
     ("prop:cap-removal", 11, 1, "Cap removal"),
     ("prop:level-coupling", 13, 1, "Coupling")],
    [("prop:separator-spread", 5, 2, "Separator head"),
     ("lem:unrestricted-transfer", 10, 2, "Uncapped loss"),
     ("prop:covariance-transport", 13, 1, "Covariance")],
    [("lem:nearby-capped-witness", 2, 2, "Capped witness"),
     ("lem:schatten-word-control", 5, 1, "Schatten"),
     ("cor:verified-cut-inputs", 8, 2, "Summing cut errors"),
     ("lem:spectrum-mixed", 12, 2, "Loss and energy")],
    [("cor:small-slopes", 2, 2, "Four shifts"),
     ("prop:slope-concentration", 5, 1, "Traces"),
     ("cor:late-coefficient-error", 7, 1, "Late cuts"),
     ("prop:middle-coefficient-test", 9.5, 1.5, "Middle cuts"),
     ("lem:spectrum-local", 12.5, 1.5, "Local loss")],
    [("prop:shifted-energy-transport", 2, 2, "Energy transport"),
     ("lem:rotated-traces", 8, 2, "Rotation"),
     ("cor:history-escape", 11, 1, "Capped escape"),
     ("lem:residual-geometry", 13, 1, "Residuals")],
    [("lem:hermite-regression", 1, 1, "Hermite"),
     ("lem:backward-path", 3, 1, "Path"),
     ("prop:width-band", 6, 2, "Width band"),
     ("thm:rank-one-escape", 11, 3, "Escape without the cap")],
    [("lem:energy-transport", 3, 1, "One step"),
     ("cor:coarse-row-loss", 5, 1, "Coarse loss"),
     ("lem:spectral-grouping", 10, 1, "Groups"),
     ("lem:fixed-head-escape", 12.5, 1.5, "Fixed head")],
    [("lem:mixed-trace-identity", 3, 2, "Cut coefficients"),
     ("lem:one-cut", 7, 2, "One cut")],
    [("lem:shifted-cut", 3, 1, "Shifted cut"),
     ("lem:integrated-correction", 7, 2, "Integrated correction"),
     ("prop:exceptional-tail", 11.5, 2.5, "Tail witness")],
    [("lem:shifted-energy-band", 3, 1, "Energy"),
     ("lem:transform-tails", 5, 1, "Tails"),
     ("prop:transform-expansion", 7, 1, "Transform"),
     ("lem:exceptional-weight-width", 11, 1, "Weight tails"),
     ("cor:compact-rank-one-comparison", 13, 1, "Minimax")],
    [("lem:directional-traces", 3, 1, "Power tests"),
     ("lem:exceptional-probes", 5, 1, "Probes"),
     ("lem:radial-correction", 7, 1, "Radial term"),
     ("cor:gaussian-game", 11, 1, "Game"),
     ("prop:rank-one-minimax-detail", 13, 1, "GOE game")],
    [("lem:invariant-support-order", 3, 1, "Order"),
     ("lem:log-determinant", 7, 1, "Log det"),
     ("lem:gaussian-array-comparison-detail", 11, 1, "Arrays"),
     ("lem:common-gibbs-third", 13, 1, "Weights")],
    [("lem:gaussian-traces", 2, 2, "GOE traces"),
     ("lem:radial-factorization", 7, 1.5, "Radial law"),
     ("lem:game-concentration", 12, 2, "Game concentration")],
    [("lem:initial-cap", 1.5, 1.5, "Initial cap"),
     ("cor:quantile-control", 4, 1, "Moments"),
     ("lem:ray-transform", 7, 1.5, "Ray integral"),
     ("prop:gaussian-cut", 9.5, 1, "Gaussian cut"),
     ("lem:quadratic-forms", 12.5, 1.5, "Quadratic forms")],
    [("cor:goe-norm", 1.5, 1.5, "GOE norm"),
     ("cor:projection-concentration", 4.5, 1.5, "Projection"),
     ("cor:cut-residual", 8.5, 2, "Residual test")],
    [("prop:gaussian-functional-inequalities", 4.5, 2, "Concentration"),
     ("prop:support-duality", 8.5, 2, "Support duality")],
]


def outline(refs):
    """Use actual TeX order, including proof-only and unlabelled subsections."""
    sections, order = {}, {}
    for line in MANUSCRIPT_SOURCE.read_text(encoding="utf-8").splitlines():
        match = re.fullmatch(r"\\(sub)?section\{(.+?)\}(?:\\label\{([^}]+)\})?", line)
        if match:
            sub, heading, key = match.groups()
            if not sub:
                section = sections[key] = {**refs[key], "parts": [], "id": key}
                section_no = section["ref"].split()[-1]
                continue
            number = f'{section_no}.{len(section["parts"]) + 1}'
            heading = re.sub(r"~\\ref\{([^}]+)\}", lambda m: " " + refs[m[1]]["ref"].split()[-1], heading)
            part = {"number": number, "title": heading, "labels": [],
                    "target": f'page={refs[key]["page"]}' if key else f'nameddest=subsection.{number}'}
            section["parts"].append(part)
        for label in re.findall(r"\\label\{((?:thm|lem|cor|prop):[^}]+)\}", line):
            if not refs[label]["ref"].split()[-1].startswith(section_no + "."):
                raise ValueError(f"Section mismatch for {label}")
            order[label] = (section, part)
            part["labels"].append(label)
    return sections, order


def prepare_paper(paper, catalog):
    refs = paper["manuscriptIndex"]["references"]
    sections, order = outline(refs)
    entries = paper["statements"]
    declarations = {e["name"] for e in catalog["declarations"]}
    for expected, actual in [(sections.keys(), paper["sections"].keys()), (order.keys(), entries.keys())]:
        if expected != actual:
            raise ValueError(f"Update paper.json for manuscript labels {sorted(expected ^ actual)}")
    nodes = {}
    linked = set()
    for key, (sec, part) in order.items():
        row = entries[key]
        if not row["summary"].strip() or not row["idea"].strip():
            raise ValueError(f"Missing explanation for {key}")
        if "proof" in row:
            proof = row["proof"]
            if proof["section"] not in sections or proof["destination"] not in paper["namedPages"]:
                raise ValueError(f"Invalid proof location for {key}")
        for field, valid in (("needs", entries), ("lean", declarations)):
            items = row[field]
            if len(set(items)) != len(items) or any(v not in valid for v in items):
                raise ValueError(f"Invalid or repeated {field} for {key}: {items}")
        for title, url in row.get("references", {}).items():
            if not title.strip() or not url.startswith("https://"):
                raise ValueError(f"Invalid reference for {key}: {title}")
        for path in row.get("sources", []):
            if (not path.startswith("Ellipsoid/") or not path.endswith(".lean") or
                    ".." in Path(path).parts or not (ROOT / path).is_file()):
                raise ValueError(f"Invalid Lean source for {key}: {path}")
        linked.update(row["lean"])
        nodes[key] = {**refs[key], **row, "id": key, "section": sec, "part": part, "users": []}
    if linked != declarations:
        raise ValueError(f"Missing paper links for {sorted(declarations - linked)}")
    for node in nodes.values():
        for dep in node["needs"]:
            nodes[dep]["users"].append(node["id"])
    # The direction of a citation matters, especially for proofs resumed later.
    # These edges are independent of the kernel's reduction of Lean dependencies.
    topo = list(TopologicalSorter({k: n["needs"] for k, n in nodes.items()}).static_order())
    # Keep the CLT proof independent of its applications. A shorter path
    # into Appendix B should not displace the path back to Theorem 1.1.
    extensions = {"sec:joint-thresholds", "sec:fit-spectrum"}
    # The exact Gaussian cut is a benchmark for the rank-one calculation.
    # Keep the path to the CLT for their shared prerequisites.
    benchmarks = {"prop:gaussian-cut"}
    core = {k: n for k, n in nodes.items()
            if n["section"]["id"] not in extensions and k not in benchmarks}
    check_reachability(["thm:main"], core, "needs")
    goals = benchmarks | {"thm:main", "thm:joint-thresholds", "thm:spectrum-rank",
             "thm:spectrum-edges", "thm:spectrum-macro"}
    check_reachability(goals, nodes, "needs")
    for key in reversed(topo):
        users = (u for u in nodes[key]["users"] if key not in core or u in core)
        onward = [] if key in goals else min((nodes[u]["route"] for u in users), key=len)
        nodes[key]["route"] = [key, *onward]
    for sec in sections:
        # A proof path can pass through a result stated earlier and proved here.
        local = {k for k, node in nodes.items()
                 if node["section"]["id"] == sec or node.get("proof", {}).get("section") == sec}
        for title, path in paper["sections"][sec]["paths"].items():
            if len(path) < 2 or local.isdisjoint(path):
                raise ValueError(f"Invalid paper path in {sec}: {title}")
            for dep, user in zip(path, path[1:]):
                if dep not in nodes[user]["needs"]:
                    raise ValueError(f"No paper edge from {dep} to {user} in {title}")
    if set(nodes["thm:main"]["needs"]) != BRANCHES.keys():
        raise ValueError("Overview disagrees with the main theorem's prerequisites")
    return sections, nodes


def pdf_destination(fragment, named_pages=None):
    """Provide the page behind a bookmark for PDF viewers that only accept numbers."""
    fallback = ""
    if fragment.startswith("nameddest="):
        page = named_pages[fragment.removeprefix("nameddest=")]
        fallback = f' data-page="{int(page)}"'
    return (f'href="{MANUSCRIPT_PDF.name}#{escape(fragment)}"{fallback} target="ellipsoid-machinascript" '
            'title="Open in the machinascript tab"')


def pdf(page, caption=None):
    return (f'<a class="pdf" {pdf_destination(f"page={page}")}>'
            f'{escape(caption or f"PDF · p. {page}")} <span aria-hidden="true">↗</span></a>')


def paper_link(node, caption=None, cls="result"):
    title = f' title="{escape(node["title"])}"' if caption else ""
    return (f'<a class="{cls}" href="#{node["id"]}"{title}><span class="ref">{escape(node["ref"])}</span>'
            f'<span>{escape(caption or node["title"])}</span></a>')


def overview(nodes, lookup):
    def branch(label, caption):
        leaves = "".join(f'<li>{paper_link(nodes[k], LEAF_CAPTIONS.get(k), "leaf")}</li>'
                         for k in nodes[label]["needs"])
        return f'<div class="branch">{paper_link(nodes[label], caption, "fork")}<ul>{leaves}</ul></div>'

    branches = "".join(branch(label, caption) for label, caption in BRANCHES.items())
    return f'''<section class="view home" id="dependencies">
<div class="line"><span class="eyebrow">Proof blueprint</span>{pdf(1, "Machinascript · PDF")}</div>
<h1>Central limit theorem for ellipsoid fitting</h1>
<p class="intro">Draw an infinite sequence <math><msub><mi>g</mi><mn>1</mn></msub><mo>,</mo><msub><mi>g</mi><mn>2</mn></msub><mo>,</mo><mo>…</mo></math>
of independent standard Gaussian points in <math><msup><mi>ℝ</mi><mi>d</mi></msup></math>.
Add one point at a time. At each step we can choose a new centered ellipsoid, but it must pass through every point so far. How long can we keep going? The fitting threshold
<math><msub><mi>N</mi><mi>d</mi></msub></math> is the largest <math><mi>n</mi><mo>∈</mo><mi>ℕ</mi></math>
for which a single positive semidefinite matrix <math><mi>X</mi></math> satisfies
<math><msubsup><mi>g</mi><mi>i</mi><mo>⊤</mo></msubsup><mi>X</mi><msub><mi>g</mi><mi>i</mi></msub><mo>=</mo><mn>1</mn></math>
for every <math><mi>i</mi><mo>∈</mo><mo>[</mo><mi>n</mi><mo>]</mo></math>.</p>
<p class="intro">The answer is close to <i>d</i>²/4. Both the shift in the center and the fluctuations from sample to sample are of order <i>d</i>. <a href="#thm:main">Theorem 1.1</a> gives the limiting law on that scale.</p>
<div class="formula" aria-label="Limiting law of the fitting threshold">
<math display="block"><mfrac><mrow><msub><mi>N</mi><mi>d</mi></msub><mo>−</mo><msup><mi>d</mi><mn>2</mn></msup><mo>/</mo><mn>4</mn></mrow><mi>d</mi></mfrac>
<mo>⟹</mo><mi mathvariant="script">𝒩</mi><mo>(</mo><mfrac><mn>1</mn><mn>4</mn></mfrac><mo>−</mo>
<mfrac><mn>352</mn><mrow><mn>225</mn><msup><mi>π</mi><mn>2</mn></msup></mrow></mfrac><mo>,</mo>
<mfrac><mn>4</mn><msup><mi>π</mi><mn>2</mn></msup></mfrac><mo>−</mo><mfrac><mn>1</mn><mn>4</mn></mfrac><mo>)</mo></math></div>
<p class="hint">In Lean, start with the <a href="#{tag_id(lookup["EllipsoidFitting.CriticalCLT.infinite_threshold_CLT"])}">infinite-sample theorem</a> or the <a href="#{tag_id(lookup["EllipsoidFitting.CriticalCLT.surplus_CLT"])}">Gaussian limit for the surplus</a>.</p>
<h2>From points to nested cones</h2>
<p class="caption">Any common positive value in the fitting equations will do, since we can rescale the matrix afterward. Fix the ratio of that value to the trace. Each equation now cuts out a hyperplane through zero, so the candidate matrices form nested cones like matryoshka dolls.</p>
<figure class="dolls">
<a {pdf_destination("page=1")}><img src="matryoshkas.svg" alt="Five nested cones, from the matriarch, the PSD cone, through the capped cone and successive cuts to the baby Kₘ."></a>
<figcaption>The matriarch is the cone of all positive semidefinite matrices. A bound on the largest eigenvalue gives the next doll. Each point then cuts the cone down further, until we reach the baby Kₘ.</figcaption>
</figure>
<div class="line"><h2>Dependency graph</h2><a href="#manuscript">All {len(nodes)} results →</a></div>
<p class="caption">To measure a cone, project an independent GOE matrix onto it. The mean squared length of this projection is the cone’s statistical dimension. Each cut costs about one unit. With <i>r</i> points still unseen, subtract <i>r</i> from the remaining dimension and divide by <i>d</i> to get the surplus <i>Z<sub>d</sub></i>.</p>
<p class="hint">The first branch gives the law of the surplus. The others explain what each sign tells us about fitting. Each branch lists every direct prerequisite of its proposition. Select any result to follow the proof.</p>
<div class="tree" aria-label="Main arguments in the paper">
{paper_link(nodes["thm:main"], "Ellipsoid fitting CLT", "root")}
<div class="branches">{branches}</div></div>
<p class="caption">The last two branches use the same <i>r</i> points. A positive surplus lets us complete a fit. A negative surplus rules out every possible fit. Both conclusions hold with high probability away from zero. The Gaussian law tells us how often each sign occurs and how rarely the test is too close to call.</p>
<h2>Beyond the fitting threshold</h2>
<p class="caption">What if we prescribe the trace of the fitting matrix? Compare two trace levels on the same sample. The <a href="#thm:joint-thresholds">joint threshold theorem</a> shows that their thresholds share the same Gaussian fluctuation. It cancels when we take the difference, leaving a predictable cost that grows quadratically with distance from the optimal level.</p>
<p class="caption"><a href="#sec:fit-spectrum">Appendix B</a> asks how different two fits can look. At the threshold, every fit has the same <a href="#thm:spectrum-bulk">limiting eigenvalue distribution</a> for <i>dX</i>, with half its mass at zero. A fit minimizing the trace has about half its eigenvalues exactly zero. A fit maximizing the smallest eigenvalue is <a href="#thm:spectrum-rank">positive definite</a>, with about half its eigenvalues equal to that small positive minimum. Removing a fixed fraction of the rows reveals <a href="#thm:spectrum-macro">Gaussian fluctuations of the optimal minimum</a>.</p>
<a href="#sec:introduction" class="next">Read from Section 1 →</a></section>'''


def path_links(nodes, keys):
    links = []
    for key in keys:
        node = nodes[key]
        title = escape(f'{node["ref"]} · {node["title"]}')
        number = node["ref"].split()[-1]
        links.append(f'<a href="#{key}" title="{title}" aria-label="{title}">{number}</a>')
    return '<span class="path">' + '<span aria-hidden="true">→</span>'.join(links) + '</span>'


def graph_paths(nodes, boxes):
    """Route the transitive reduction down through the gaps between statements."""
    # GRAPH_ROWS is in reverse topological order. A citation is redundant in
    # the drawing exactly when another input already leads to it.
    reachable, edges = {}, []
    for key in reversed(boxes):
        needs = nodes[key]["needs"]
        if any(boxes[dep][1] <= boxes[key][1] for dep in needs):
            raise ValueError(f"Place all prerequisites below {key} in GRAPH_ROWS")
        indirect = set().union(*(reachable[dep] for dep in needs))
        reachable[key] = indirect.union(needs)
        edges.extend((key, dep) for dep in needs if dep not in indirect)

    def distance(edge):
        x, y, _ = boxes[edge[0]]
        u, v, _ = boxes[edge[1]]
        # Keep the three branches of Theorem 1.1 together as in the preview.
        return v - y, edge[0] != "thm:main", abs(u - x)

    # Give the short forks first choice of track. Shared inputs can merge
    # and a single result can branch, but unrelated lines need separate tracks.
    vertical, horizontal = {}, {}

    def cross(row, start, end, source, target):
        if start == end:
            return row
        left, right = sorted((start, end))
        runs = horizontal.setdefault(row, [])
        busy = {offset for lo, hi, a, b, offset in runs if lo <= right and left <= hi
                and not (a == source and boxes[a][1] + 50 == row or
                         b == target and boxes[b][1] - 50 == row)}
        offset = next(d for d in (0, 5, -5, 10, -10, 15, -15) if d not in busy)
        runs.append((left, right, source, target, offset))
        return row + offset

    # The nearest parent supplies the main branch. Draw all other uses of
    # the same prerequisite more lightly so the hierarchy stays legible.
    placed = set()
    for source, target in sorted(edges, key=distance):
        x, y, _ = boxes[source]
        u, v, _ = boxes[target]
        # Keep the center clear for straight links from the row above.
        if x != u or v > y + 100:
            u += 12 if x >= u else -12
        # After the initial M, SVG treats each coordinate pair as a line.
        # The hover animation can replay these points in either direction.
        if v == y + 100:
            mid = cross(y + 50, x, u, source, target)
            path = f"M{x},{y} {x},{mid} {u},{mid} {u},{v}"
        else:
            # Reserve a clear vertical lane through all intermediate rows.
            def clear(lane):
                return (all(abs(cx - lane) >= half - 8 for cx, cy, half in boxes.values() if y < cy < v)
                        and all(a == source or b == target or bottom < y + 50 or top > v - 50
                                for a, b, top, bottom in vertical.get(lane, ())))

            lanes = (lane for lane in range(-55, 1456, 5) if clear(lane))
            lane = min(lanes, key=lambda t: abs(x - t) + abs(u - t) + min(abs(x - t), abs(u - t)))
            vertical.setdefault(lane, []).append((source, target, y + 50, v - 50))
            top = cross(y + 50, x, lane, source, target)
            bottom = cross(v - 50, lane, u, source, target)
            path = f"M{x},{y} {x},{top} {lane},{top} {lane},{bottom} {u},{bottom} {u},{v}"
        kind = "shared" if target in placed else "primary"
        placed.add(target)
        yield f'<path class="{kind}" data-from="{source}" data-to="{target}" d="{path}"/>'


def statement_graph(nodes):
    boxes, links = {}, []
    for row, items in enumerate(GRAPH_ROWS):
        right = 0
        for key, center, half, caption in items:
            if key in boxes or center - half < right or center + half > 14:
                raise ValueError(f"Duplicate or overlapping statement in GRAPH_ROWS: {key}")
            right = center + half
            boxes[key] = (int(100 * center), 100 * row + 50, int(100 * half))
            node = nodes[key]
            kind = ("root" if key == "thm:main" else "fork" if key in BRANCHES or
                    key.startswith("thm:") else "step")
            ref = node["ref"].replace("Proposition", "Prop.") if kind != "step" else node["ref"].split()[-1]
            title = escape(f'{node["ref"]} · {node["title"]}')
            col = int((center - half) * 2) + 1
            links.append(f'<a href="#{key}" class="{kind}" aria-label="{title}" '
                         f'style="grid-row:{row+1};grid-column:{col}/span {int(4*half)}">'
                         f'<span class="ref">{ref}</span><span>{escape(caption)}</span></a>')
    if boxes.keys() != nodes.keys():
        raise ValueError(f"Update GRAPH_ROWS for {boxes.keys() ^ nodes.keys()}")
    # Paint short forks above longer connections at crossings.
    paths = "".join(reversed(list(graph_paths(nodes, boxes))))
    return f'''<details class="statement-dag">
<summary>
<svg width="28" height="28" viewBox="0 0 28 28" aria-hidden="true" fill="none"
     stroke="currentColor" stroke-width="1.7" stroke-linejoin="round">
<rect x="10" y="2" width="8" height="6" rx="1.25"/>
<path d="M14 8V19M4 19V13.5H24V19"/>
<rect x="1" y="19" width="6" height="6" rx="1.25"/>
<rect x="11" y="19" width="6" height="6" rx="1.25"/>
<rect x="21" y="19" width="6" height="6" rx="1.25"/>
</svg>
<span class="show-graph">Show dependency graph</span><span class="hide-graph">Hide graph</span>
</summary>
<div class="dag-panel">
<div class="dag-header"><strong>Dependency graph</strong>
<p class="hint">Follow the lines down to prerequisites. Hover or focus a result to trace its links.</p></div>
<div class="organogram">
<svg aria-hidden="true" viewBox="0 0 1400 {100*len(GRAPH_ROWS)}" preserveAspectRatio="none">{paths}<g class="flow"></g></svg>
{"".join(links)}</div></div></details>'''


def directory(sections, nodes, paper, lookup, markup):
    blocks = []
    for sec in sections.values():
        guide = paper["sections"][sec["id"]]
        paths = "".join(f'<li>{escape(label)}{path_links(nodes, keys)}</li>'
                        for label, keys in guide["paths"].items())
        parts = []
        for part in sec["parts"]:
            rows = []
            for key in part["labels"]:
                node = nodes[key]
                terms = " ".join([node["summary"], node["idea"], *node.get("references", {}), *node["lean"],
                                  *(lookup[name]["title"] for name in node["lean"]), *node.get("sources", [])])
                rows.append(f'<li data-terms="{escape(terms)}">{paper_link(node)}{pdf(node["page"], "p. "+str(node["page"]))}</li>')
            heading = (f'<a {pdf_destination(part["target"], paper["namedPages"])}>{part["number"]} &nbsp;'
                       f'{escape(part["title"])} <span aria-hidden="true">↗</span></a>')
            parts.append(f'<div class="part" id="part-{part["number"]}" tabindex="-1"><h3>{heading}</h3><ul>{"".join(rows)}</ul></div>')
        blocks.append(f'''<section class="chapter" id="{sec["id"]}">
<div class="line"><span class="eyebrow">{sec["ref"]}</span>{pdf(sec["page"])}</div>
<h2>{escape(sec["title"])}</h2><p>{markup(guide["lead"], sec["id"])}</p>
<div class="routes"><h3>Proof paths</h3><p>Each arrow points to a result that uses the preceding one.</p>
<ul>{paths}</ul></div>{"".join(parts)}</section>''')
    return f'''<section id="manuscript" class="view">
<div id="find"><h1>Statement index</h1>
<p>Browse {len(nodes)} results in paper order. Select a statement for its proof idea and dependencies, or follow a subsection heading into the PDF. The section guides explain how each group of results advances the argument.</p>
<label for="reference-search" hidden>Search by number, title, idea or Lean name
<input id="reference-search" type="search" autocomplete="off" placeholder="Try {nodes["prop:cap-removal"]["ref"].split()[-1]}, cap removal or pilotLaw"></label>
<p id="matches" role="status" aria-live="polite"></p>
{statement_graph(nodes)}</div>
{"".join(blocks)}</section>'''


def lean_link(entry):
    return (f'<a href="#{tag_id(entry)}"><span>{escape(entry["title"])}</span>'
            f'<code>{escape(entry["name"])}</code></a>')


def result_view(node, nodes, lookup, previous, following, named_pages, markup):
    sec, part = node["section"], node["part"]

    def neighbors(heading, ids, empty):
        items = "".join(f'<li>{paper_link(nodes[key])}</li>' for key in ids)
        body = f'<ul>{items}</ul>' if ids else f'<p class="empty">{empty}</p>'
        return f'<div><h3>{heading} <span>{len(ids)}</span></h3>{body}</div>'

    route = ""
    if len(node["route"]) > 2:
        goal = nodes[node["route"][-1]]["ref"]
        route = f'<div class="route">One path to {goal} {path_links(nodes, node["route"])}</div>'
    edges = neighbors("Uses", node["needs"], "No prerequisites in this selection.")
    edges += neighbors("Used by", node["users"], "No further use in this selection.")
    def formal_links(additional):
        return "".join(f'<li>{lean_link(lookup[name])}<a class="file" href="{source_url(lookup[name]["file"])}">File ↗</a></li>'
                       for name in node["lean"] if bool(lookup[name].get("additional")) == additional)

    attached, extra = formal_links(False), formal_links(True)
    files = "".join(f'<li><a href="{source_url(p)}"><code>{escape(p)}</code> ↗</a></li>'
                    for p in node.get("sources", []))
    formal = ""
    if attached or extra or files:
        decl = f'<ul class="links">{attached}</ul>' if attached else ""
        if extra:
            decl += f'<h4>Additional formal results</h4><ul class="links">{extra}</ul>'
        sources = f'<h4>Related source files</h4><ul>{files}</ul>' if files else ""
        note = node.get("formalNote", "Follow the related steps in Lean below. Open a declaration to see its precise hypotheses, the argument and the paper results that use it. A single declaration may contribute to several proofs.")
        formal = f'''<details class="formal"><summary>Lean connections</summary>
<p>{markup(note, node["id"])}</p>
{decl}{sources}</details>'''
    prev = f'<a href="#{previous["id"]}">← {previous["ref"]}</a>' if previous else '<span></span>'
    nxt = f'<a href="#{following["id"]}">{following["ref"]} →</a>' if following else ''
    references = ""
    if node.get("references"):
        links = " · ".join(f'<a href="{escape(url)}">{escape(title)}</a>'
                           for title, url in node["references"].items())
        references = f'<p class="idea"><strong>References</strong> {links}</p>'
    proof_link = ""
    if "proof" in node:
        name = node["proof"]["destination"]
        target = pdf_destination("nameddest=" + name, named_pages)
        proof_link = f' <a class="pdf" {target}>Proof · p. {named_pages[name]} <span aria-hidden="true">↗</span></a>'
    return f'''<article class="view statement" id="{node["id"]}" data-section="{sec["id"]}">
<div class="line"><a class="crumb" href="#part-{part["number"]}">← {part["number"]} &nbsp; {escape(part["title"])}</a>{pdf(node["page"])}</div>
<div class="focus"><span class="eyebrow">{escape(node["ref"])}</span>
<h1>{escape(node["title"])}</h1><p>{markup(node["summary"], node["id"])}</p>
<p class="idea"><strong>{"Application" if references else "Proof idea"}</strong> {markup(node["idea"], node["id"])}{proof_link}</p>{references}</div>
{formal}
<section class="local"><div class="line"><h2>Dependencies</h2><a href="#dependencies">Overview ↗</a></div>
{route}<div class="edges">{edges}</div></section>
<nav class="pager" aria-label="Paper order">{prev}<a href="#{sec["id"]}">{sec["ref"]}</a>{nxt}</nav>
</article>'''


def lean_view(entry, record, linked, lookup, users, markup):
    state, label = status(entry, record)
    start, end, code = declaration_source(entry, record)
    proof = "How it is defined" if entry["kind"] == "Definition" else "Formal argument"
    evidence = ""
    if record:
        axes = ", ".join(sorted(record["axioms"])) or "none"
        evidence = f'<p>Kernel axioms used — <code>{escape(axes)}</code>.</p>'
        if record.get("type"):
            evidence += f'<details><summary>Elaborated type</summary><pre><code>{escape(record["type"])}</code></pre></details>'
    related = ""
    if entry.get("additional"):
        related = '<p class="hint">This additional result is checked separately from the proof of the threshold CLT.</p>'
    if record:
        for heading, names in (("Selected prerequisites", record["dependencies"]), ("Declarations using this result", users)):
            if names:
                items = "".join(f'<li>{lean_link(lookup[name])}</li>' for name in names)
                related += f'<details><summary>{heading} ({len(names)})</summary><ul class="links">{items}</ul></details>'
    refs = "".join(f'<li>{paper_link(node)}</li>' for node in linked)
    return f'''<article class="view lean" id="{tag_id(entry)}">
<div class="line"><a href="#sources">← Lean and replay</a><span class="state {state}">{escape(label)}</span></div>
<h1>{escape(entry["title"])}</h1><code class="fullname">{escape(entry["name"])}</code>
<p>{markup(entry["description"])}</p><p class="idea"><strong>{proof}</strong> {markup(entry["proof"])}</p>
<h2>In the paper</h2><ul class="backlinks">{refs}</ul>
{related}
<h2>Lean declaration</h2>{evidence}
<p><a href="{source_url(entry['file'])}">{escape(entry["file"])} ↗</a> &nbsp; Lines {start}–{end}</p>
<pre tabindex="0"><code>{escape(code)}</code></pre></article>'''


def replay_view(catalog, records, toolchain, audit, digest):
    entries = catalog["declarations"]
    states = Counter(status(e, records.get(e["name"]))[0] for e in entries)
    count = " · ".join(f"{states[key]} {title}" for key, title in
                       [("checked", "kernel checked"), ("open", "with additional axioms"),
                        ("pending", "awaiting replay")] if states[key])
    report = '<a href="audit.json">Lean audit and dependencies</a>' if audit else ""
    if (HERE / "replay.zip").is_file():
        report += ' <a href="replay.zip" download>Download replay archive ↓</a>'
    snapshot = ""
    if audit:
        snapshot = (f'<p>The replay of the {escape(audit["scope"])} inspected {audit["projectDeclarations"]:,} declarations in '
                    f'{audit["projectModules"]:,} project modules. '
                    f'{audit["dependentDeclarations"]:,} declarations depend on additional axioms. '
                    f'{len(audit["directAdmissions"]):,} introduce or use one directly.</p>'
                    f'<details><summary>Source digest</summary><code>{digest}</code></details>')
    guides = " ".join(f'<a href="{source_url(path)}">{label}</a>' for path, label in GUIDES.items())

    def rows(additional):
        return "".join(f'<li>{lean_link(e)}</li>' for e in sorted(entries, key=lambda x: x["title"])
                       if bool(e.get("additional")) == additional)

    return f'''<section class="view" id="sources">
<div class="line"><span class="eyebrow">Formal proof</span><a href="sources.html">Source files ↗</a></div>
<h1>Lean and replay</h1>
<p>Start with <a href="#thm:main">Theorem 1.1</a> on an infinite sequence of standard Gaussian rows. Lean first proves <a href="#lean-EllipsoidFitting-CriticalCLT-infinite_threshold_CLT">that version of the CLT</a>. The comparator asks about a finite sample with a different normalization. Almost surely the stopping index is small enough to fit inside this sample, and rescaling the points can be absorbed into the fitting matrix. The two formulations therefore give the same law after adjusting the centering.</p>
<h2>Following the proof in Lean</h2>
<p>For <a href="#prop:surplus-clt">Proposition 1.2</a>, the key question is how much randomness remains after subtracting the expected cost of every cut. Lean applies <a href="#lem:martingale-limit">Lemma 7.1</a> to the <a href="#lean-EllipsoidFitting-CriticalCLT-PilotWidth-centered_loss_CLT">centered losses</a>. Its variance hypothesis comes from <a href="#prop:covariance-transport">Proposition 5.16</a>. Tracking the <a href="#lean-EllipsoidFitting-CriticalCLT-PilotWidth-diagonal_transport">diagonal covariance</a> at each step and applying Gaussian Poincaré gives the <a href="#lean-EllipsoidFitting-CriticalCLT-PilotWidth-predictable_variance">limiting variance</a>.</p>
<p>To see how the estimates for one cut enter the argument, follow the <a href="#lean-EllipsoidFitting-CriticalCLT-Level-Shift-perturbation_transport">recurrence (16)</a> for shifted projection energies back to the probe estimates in <a href="#lem:shifted-energy-band">Lemma 5.7</a> and <a href="#lem:shifted-cut">Lemma 5.8</a>. For two systems, the <a href="#lean-EllipsoidFitting-CriticalCLT-CovarianceCut-loss_covariance_uniform">loss covariance (5.4)</a> and the <a href="#lean-EllipsoidFitting-CriticalCLT-CovarianceCut-mixed_uniform">mixed pairing (17)</a> together determine the <a href="#lean-EllipsoidFitting-CriticalCLT-Covariance-drift_of_rays">drift in (18)</a>. Each of these estimates starts from hypotheses about the individual cones.</p>
<p>Lean also proves that <a href="#lean-EllipsoidFitting-CriticalCLT-Level-Joint-centered_loss_agreement_stopped">the centered losses agree asymptotically at fixed levels</a> on the first block. The joint theorem for random thresholds in <a href="#sec:joint-thresholds">Section 8</a> and the spectral results in <a href="#sec:fit-spectrum">Appendix B</a> remain outside the formal proof.</p>
<h2>Checking the proof</h2>
<p>The comparator checks <code>{escape(catalog["main"])}</code>. Open any declaration below to inspect its source, dependencies and axiom report. A kernel check allows only <code>propext</code>, <code>Classical.choice</code> and <code>Quot.sound</code>.</p>
{snapshot}
<p>Using <code>{escape(toolchain)}</code>, run <code>python3 scripts/replay_blueprint.py</code> from the repository root to verify the solution and rebuild the blueprint.</p>
<nav class="tools">{report} {guides}</nav>
<h2>Selected declarations</h2><p>{count}</p>
<h3>Used in the threshold proof</h3><ul class="links">{rows(False)}</ul>
<h3>Additional formal results</h3>
<p>These declarations have their own proofs and axiom checks. The comparator theorem does not depend on them.</p>
<ul class="links">{rows(True)}</ul></section>'''


def render(catalog, paper, audit, digest, require_complete):
    lookup, records, toolchain = check_replay(catalog, audit, digest, require_complete)
    sections, nodes = prepare_paper(paper, catalog)
    markup = prose_renderer(sections, nodes)
    nav = "".join(f'<a href="#{sec["id"]}"><b>{sec["ref"].split()[-1]}</b>'
                  f'<span>{escape(sec["title"])}</span></a>' for sec in sections.values())
    reverse = {name: [] for name in lookup}
    ordered = list(nodes.values())
    views = []
    for i, node in enumerate(ordered):
        for name in node["lean"]:
            reverse[name].append(node)
        views.append(result_view(node, nodes, lookup, ordered[i-1] if i else None,
                                 ordered[i+1] if i+1 < len(ordered) else None, paper["namedPages"], markup))
    users = {name: [] for name in lookup}
    for row in records.values():
        for dep in row["dependencies"]:
            users[dep].append(row["name"])
    declarations = "".join(lean_view(e, records.get(name), reverse[name], lookup, users[name], markup)
                           for name, e in lookup.items())
    js = (HERE/"navigation.js").read_text(encoding="utf-8")
    return f'''<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<link rel="icon" type="image/svg+xml" sizes="any" href="favicon.svg">
<link rel="canonical" href="https://sofia.lc/blog/ellipsoid_blueprint/">
<meta name="description" content="Follow the central limit theorem for ellipsoid fitting through the results of the machinascript, with links to the Lean proof.">
<title>Central limit theorem for ellipsoid fitting</title><style>{stylesheet()}</style></head>
<body><a class="skip" href="#main">Skip to content</a>
<div class="layout"><aside>
<div class="brand"><a href="#dependencies">
<svg width="44" height="40" viewBox="0 0 46 42" aria-hidden="true">
<g transform="translate(23 21) rotate(-30)" stroke="currentColor" fill="none">
  <ellipse rx="20" ry="13.5" stroke-width="1.55"/>
  <ellipse rx="8.2" ry="13.5" stroke-width="1.3"/>
  <path d="M0 -18V18" stroke-width="1.2"/>
  <g fill="currentColor" stroke="none">
    <circle cy="-18" r="1.55"/><circle cy="18" r="1.55"/><circle r="2.45"/>
  </g>
  <g transform="rotate(9)">
    <path d="M-19.5 0a19.5 6.2 0 0 1 39 0" stroke-width="1.15"/>
    <path d="M-19.5 0a19.5 7.25 0 0 0 39 0a19.5 4.9 0 0 1 -39 0Z" fill="var(--paper)" stroke-width="1.05"/>
  </g>
</g></svg>
Ellipsoid fitting</a><button id="menu" aria-controls="contents" aria-expanded="false" hidden>Contents</button></div>
<nav id="contents" aria-label="Blueprint">
<a href="#dependencies">Dependency graph</a>
<a href="#manuscript">Statement index <kbd hidden>/</kbd></a>
<span class="nav-title">Machinascript</span>{nav}
<span class="nav-title">Resources</span>
<a {pdf_destination("nameddest=notation-index", paper["namedPages"])}>Notation index ↗</a>
<a href="#sources">Lean and replay</a></nav></aside>
<main id="main" tabindex="-1">{overview(nodes, lookup)}{directory(sections, nodes, paper, lookup, markup)}
{"".join(views)}{replay_view(catalog, records, toolchain, audit, digest)}{declarations}</main>
</div><script>{js}</script></body></html>
'''


def publish(filename, contents):
    with tempfile.NamedTemporaryFile(dir=HERE, suffix=".tmp", delete=False) as handle:
        staged = Path(handle.name)
        handle.write(contents)
    try:
        staged.chmod(0o644)
        staged.replace(HERE / filename)
    finally:
        staged.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--digest", action="store_true", help="print the digest used by the replay report")
    parser.add_argument("--require-complete", action="store_true",
                        help="require matching audit rows for all catalog entries")
    parser.add_argument("--sync-manuscript", nargs="?", type=Path, metavar="AUX",
                        const=MANUSCRIPT_SOURCE.with_suffix(".aux"),
                        help="refresh the paper index from the matching LaTeX .aux file")
    parser.add_argument("--export-dolls", action="store_true",
                        help="render matryoshkas.svg from the TikZ drawing in the manuscript")
    args = parser.parse_args()
    if args.export_dolls:
        export_dolls()
        if not args.sync_manuscript:
            return
    if args.sync_manuscript:
        sync_manuscript(args.sync_manuscript)
        return
    path = HERE/"audit.json"
    audit = json.loads(path.read_text(encoding="utf-8-sig")) if path.exists() else {}
    digest = source_digest()
    if args.digest:
        print(digest)
        return
    catalog = load_catalog()
    paper = json.loads((HERE / "paper.json").read_text(encoding="utf-8"))
    check_manuscript(paper)
    page = render(catalog, paper, audit, digest, args.require_complete)
    sources = render_sources(catalog, paper)
    publish("sources.html", sources.encode("utf-8"))
    publish("index.html", page.encode("utf-8"))


if __name__ == "__main__":
    main()
