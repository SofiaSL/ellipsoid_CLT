"""Build the self-contained site for the Gaussian ellipsoid CLT."""

import argparse
from collections import Counter
import hashlib
from html import escape
import json
from pathlib import Path
import re
import tempfile
import textwrap
from urllib.parse import quote


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
STANDARD = {"Classical.choice", "propext", "Quot.sound"}
MANUSCRIPT = "machinascript.pdf"
MANUSCRIPT_SOURCE = ROOT / "research/manuscript/machinascript.tex"
REF_KINDS = {"thm": "Theorem", "prop": "Proposition", "lem": "Lemma", "cor": "Corollary",
             "sec": "Section", "eq": "Equation"}
GUIDES = {
    "docs/overview.md": "Proof guide",
    "docs/building.md": "Build instructions",
    "scripts/replay_blueprint.py": "Replay script",
    "scripts/blueprint_audit.lean": "Lean audit",
}


def source_digest(clt=False):
    table = hashlib.sha256()
    files = [ROOT / name for name in (
        "lean-toolchain", "lakefile.toml", "lake-manifest.json", "comparator.json",
        "scripts/blueprint_audit.lean", "scripts/replay_blueprint.py",
    )]
    if clt:
        files.extend(ROOT / name for name in ("main.lean", "challenge.lean", "solution.lean"))
        files.extend((ROOT / "Ellipsoid").rglob("*.lean"))
    for child in (() if clt else ROOT.iterdir()):
        if child.is_dir() and child.name not in {".lake", ".git", "scripts"}:
            files.extend(child.rglob("*.lean"))
        elif child.is_file() and child.suffix == ".lean":
            files.append(child)
    for path in sorted(files, key=lambda p: p.relative_to(ROOT).as_posix()):
        name = path.relative_to(ROOT).as_posix()
        contents = path.read_bytes().replace(b"\r\n", b"\n")
        digest = hashlib.sha256(contents).hexdigest()
        table.update(f"{name}\0{digest}\n".encode())
    return table.hexdigest()


def load_catalog():
    catalog = json.loads((HERE / "catalog.json").read_text(encoding="utf-8"))
    check_manuscript(catalog)
    return catalog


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


def markup(text):
    safe = escape(text)
    safe = re.sub(r"\^\(([^()<>]+)\)", r"<sup>\1</sup>", safe)
    safe = re.sub(r"(μ|I|n|N|Z|δ)_([A-Za-z]+)", r"\1<sub>\2</sub>", safe)
    return safe


def tag_id(entry):
    return "lean-" + entry["name"].replace(".", "-")


def source_url(path):
    return "sources.html#" + quote(path)


def render_sources(catalog):
    """Keep the exact source files readable without a checkout or a running server."""
    files = {e["file"] for c in catalog["chapters"] for e in c["declarations"]}
    links, sections = [], []
    for path in [*GUIDES, *sorted(files)]:
        label = escape(GUIDES.get(path, path))
        links.append(f'<li><a href="{source_url(path)}">{label}</a></li>')
        body = escape((ROOT / path).read_text(encoding="utf-8"), quote=False)
        sections.append(f'<section id="{escape(path)}"><h2>{escape(path)}</h2>'
                        f'<pre><code>{body}</code></pre></section>')
    return f'''<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>Source files · Gaussian ellipsoid fitting</title>
<style>
body {{ margin: 1.5rem auto; max-width: 76rem; padding: 0 1rem; color: #1c2830; font: 1rem/1.6 system-ui, sans-serif; }}
a {{ color: #165c73; }} h2, li {{ overflow-wrap: anywhere; }}
pre {{ background: #f4f7f7; padding: 1rem; overflow: auto; font-size: .92rem; }}
section {{ display: none; scroll-margin-top: 6rem; }}
section:target {{ display: block; }} section:target ~ nav {{ display: none; }}
</style></head><body>
<header><a href="index.html">← CLT blueprint</a> · <a href="sources.html">All source files</a></header>
{''.join(sections)}
<nav><h1>Source files</h1><ul>{''.join(links)}</ul></nav></body></html>
'''


def status(entry, record):
    if record is None:
        return "pending", "Awaiting kernel replay"
    if set(record["axioms"]) - STANDARD:
        return "open", "Depends on an admission or additional axiom"
    return "checked", "Checked definition" if entry["kind"] == "Definition" else "Kernel checked"


def manuscript_digests():
    tex = MANUSCRIPT_SOURCE.read_bytes().replace(b"\r\n", b"\n")
    pdf = MANUSCRIPT_SOURCE.with_suffix(".pdf").read_bytes()
    return {"sourceDigest": hashlib.sha256(tex).hexdigest(),
            "pdfDigest": hashlib.sha256(pdf).hexdigest()}


def manuscript_index(aux):
    """Read the numbered statements, their pages and their sections from the compiled manuscript."""
    if aux.with_suffix(".pdf").read_bytes() != MANUSCRIPT_SOURCE.with_suffix(".pdf").read_bytes():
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


def sync_manuscript(aux):
    catalog = json.loads((HERE / "catalog.json").read_text(encoding="utf-8"))
    index = manuscript_index(aux)
    catalog["manuscriptIndex"] = index
    for chapter in catalog["chapters"]:
        for entry in chapter["declarations"]:
            label = entry["manuscript"]["label"]
            if label not in index["references"]:
                raise ValueError(f"Unknown manuscript label {label!r} for {entry['name']}")
            item = index["references"][label]
            entry["manuscript"] = {"label": label, "ref": item["ref"], "page": item["page"]}
    publish("catalog.json", (json.dumps(catalog, indent=2, ensure_ascii=False) + "\n").encode())
    print("Synchronized the manuscript index and card references. Replay the blueprint to refresh the audit.")


def check_manuscript(catalog):
    """The replay archive has the TeX and PDF but does not require a local LaTeX installation."""
    index = catalog.get("manuscriptIndex", {})
    fix = "Compile the manuscript and run python3 ellipsoid_blueprint/build.py --sync-manuscript."
    if any(index.get(k) != v for k, v in manuscript_digests().items()):
        raise ValueError(f"The manuscript source or PDF has changed. {fix}")
    aux = MANUSCRIPT_SOURCE.with_suffix(".aux")
    if aux.exists() and manuscript_index(aux) != index:
        raise ValueError(f"The manuscript index differs from the compiled labels. {fix}")
    for chapter in catalog["chapters"]:
        for entry in chapter["declarations"]:
            item = entry["manuscript"]
            resolved = index["references"].get(item["label"])
            if not resolved or any(item.get(key) != resolved[key] for key in ("ref", "page")):
                raise ValueError(f"Stale manuscript reference for {entry['name']}. {fix}")


def manuscript_reference(entry):
    return entry["manuscript"]["ref"], entry["manuscript"]["page"]


def card_title(entry):
    return escape(f'{entry["manuscript"]["ref"]} · {entry["title"]}')


def render_index(catalog):
    """Keep every manuscript statement visible, independently of the selection for Lean replay."""
    cards = {}
    for chapter in catalog["chapters"]:
        for entry in chapter["declarations"]:
            label = entry["manuscript"]["label"]
            cards.setdefault(label, []).append(f'<a href="#{tag_id(entry)}">{escape(entry["title"])}</a>')
    groups = []
    count = linked = 0
    for label, item in catalog["manuscriptIndex"]["references"].items():
        ref, page = escape(item["ref"]), item["page"]
        title = escape(item.get("title", ""))
        if label.startswith("sec:") and title:
            groups.append((f"{ref} · {title}", []))
            continue
        if not title and label not in cards:
            continue
        if title:
            count += 1
            linked += int(label in cards)
        lean = ""
        if label in cards:
            lean = '<div class="index-cards">Lean · ' + " · ".join(cards[label]) + '</div>'
        caption = f" · {title}" if title else ""
        groups[-1][1].append(f'<li><a href="{MANUSCRIPT}#page={page}"><strong>{ref}</strong>'
                             f'{caption} (p. {page})</a>{lean}</li>')
    sections = "".join(f'<details><summary>{title}</summary><ul>{"".join(rows)}</ul></details>'
                       for title, rows in groups)
    return f"""<section id="manuscript" class="chapter index"><h2>Manuscript index</h2>
<p>Each of the {count} numbered statements links to its page in the PDF. This guide lists selected
Lean declarations under {linked} of them and under the equations used for definitions. Statements
without a card can still occur in the formal proof.</p>
<label for="reference-search" hidden>Find a statement by number or title
<input id="reference-search" type="search" placeholder="Lemma 6.18" autocomplete="off"></label>
<p id="reference-empty" hidden role="status">No matching statement.</p>{sections}</section>"""


def render_entry(entry, record, lookup):
    state, label = status(entry, record)
    start, end, code = declaration_source(entry, record)
    name = escape(entry["name"])
    if record is not None:
        axes = ", ".join(sorted(record["axioms"])) or "none"
        axiom_text = f'<p>Kernel axioms used — <code>{escape(axes)}</code>.</p>'
        direct = filtered_links(record, lookup)
        deps = ("<p>Selected dependencies " + " · ".join(direct) + ".</p>" if direct else
                "<p>No selected prerequisite for this declaration.</p>")
        kernel_type = (f'<details><summary>Elaborated type</summary><pre><code>{escape(record["type"])}</code>'
                       '</pre></details>' if record.get("type") else "")
    else:
        axiom_text = '<p>The current source snapshot has no replay result for this declaration.</p>'
        deps, kernel_type = "", ""
    note = "Reading the definition" if entry["kind"] == "Definition" else "Proof outline"
    ref, page = manuscript_reference(entry)
    return f'''<article class="theorem" id="{tag_id(entry)}">
<div class="card-heading"><h3><a class="num" href="{MANUSCRIPT}#page={page}">{escape(ref)} <small>(p. {page})</small></a> {escape(entry["title"])}</h3>
<span class="state {state}">{escape(label)}</span></div>
<p>{markup(entry["description"])}</p>
<details><summary>{note}</summary><p>{markup(entry["proof"])}</p></details>
<details class="formal"><summary>Inspect the Lean declaration</summary>
<p><code class="fullname">{name}</code></p>{axiom_text}{deps}{kernel_type}
<details><summary>Lean source · {escape(entry["file"])}, lines {start}–{end}</summary>
<pre><code>{escape(code)}</code></pre></details>
<a href="{source_url(entry['file'])}">Open the source file</a></details></article>'''


def filtered_links(record, lookup):
    return [f'<a href="#{tag_id(lookup[n])}">{card_title(lookup[n])}</a>'
            for n in record["dependencies"] if n in lookup]


def diagram_positions(nodes):
    """Keep the theorem at the left, with its supporting branches to the right."""
    order = {node["name"]: i for i, node in enumerate(nodes)}
    uses = {name: [] for name in order}
    for node in nodes:
        for name in node["needs"]:
            uses[name].append(node["name"])
    positions, remaining = {}, set(order)
    depth = 0
    while remaining:
        layer = [name for name in remaining if remaining.isdisjoint(uses[name])]
        if not layer:
            raise ValueError("Cycle in the selected dependencies")
        def key(name):
            users = uses[name]
            return (sum(positions[n][1] for n in users) / len(users) if users else 0, order[name])
        for j, name in enumerate(sorted(layer, key=key)):
            positions[name] = (22 + depth * 269, 42 + j * 126)
        remaining.difference_update(layer)
        depth += 1
    return positions


def full_diagram(nodes):
    positions = diagram_positions(nodes)
    width = max(x for x, _ in positions.values()) + 226
    height = max(y for _, y in positions.values()) + 125
    by_name = {n["name"]: n for n in nodes}
    shown = {n["state"] for n in nodes}
    legend_names = {"checked": "Checked result", "definition": "Checked definition",
                    "open": "Additional axiom", "pending": "Awaiting replay"}
    legend = "".join(f'<span class="{key}">{label}</span>' for key, label in legend_names.items() if key in shown)
    edges, boxes = [], []
    detour = 0
    for n in nodes:
        x, y = positions[n["name"]]
        for dep in n["needs"]:
            dx, dy = positions[dep]
            start, end = dx - 1, x + 209
            if dx - x > 269:
                # Route edges that span several columns above the intervening cards.
                rail = 8 + (detour % 5) * 6
                detour += 1
                path = (f"M {start} {dy+51} H {start-18} V {rail} "
                        f"H {end+18} V {y+51} H {end}")
            else:
                bend = (start - end) * .55
                path = (f"M {start} {dy+51} C {start-bend} {dy+51}, "
                        f"{end+bend} {y+51}, {end} {y+51}")
            edges.append(f'<path class="edge" data-from="{by_name[dep]["id"]}" data-to="{n["id"]}" '
                         f'd="{path}" marker-end="url(#graph-arrow)"/>')
        lines = textwrap.wrap(n["title"], width=27, break_long_words=False)
        tspans = "".join(f'<tspan x="11" dy="{0 if i == 0 else 15}">{escape(line)}</tspan>'
                         for i, line in enumerate(lines))
        state_text = "Additional axiom" if n["state"] == "open" else n["label"]
        boxes.append(f'<a class="map-node {n["state"]}" data-node="{n["id"]}" href="#{n["id"]}" '
                     f'transform="translate({x} {y})"><title>{escape(n["name"])} — {escape(n["ref"])} — {escape(n["label"])}</title>'
                     '<rect width="205" height="102" rx="6"/>'
                     f'<text class="map-ref" x="11" y="18">{escape(n["ref"])}</text>'
                     f'<text class="map-title" y="{45 if len(lines)<3 else 37}">{tspans}</text>'
                     f'<text class="map-state" x="11" y="91">{escape(state_text)}</text></a>')
    return f'''<div class="map-toolbar"><strong>All selected declarations</strong>
<div class="map-zoom" hidden><button type="button" data-zoom="out" aria-label="Zoom out">−</button>
<button type="button" data-zoom="reset">100%</button><button type="button" data-zoom="in" aria-label="Zoom in">+</button>
<button type="button" data-zoom="fit">Fit width</button></div></div>
<p class="map-hint">Start with the theorem on the left. Follow its branches to the right to inspect prerequisites. Select a card to see the Lean source.</p>
<div class="map-key" aria-label="Diagram legend">{legend}</div>
<div class="map-scroll" tabindex="0" role="region" aria-label="Scrollable dependency diagram">
<svg class="full-map" width="{width}" height="{height}" viewBox="0 0 {width} {height}" aria-labelledby="map-title">
<title id="map-title">Prerequisites lead to the declarations that use them</title><defs>
<marker id="graph-arrow" markerWidth="8" markerHeight="6" refX="7" refY="3" orient="auto">
<path d="M0,0 L8,3 L0,6 Z" fill="#59727e"/></marker></defs>
{''.join(edges)}{''.join(boxes)}</svg></div>'''


def graph(chapters, lookup, records):
    if records:
        explanation = ("An arrow runs from a prerequisite to a result that uses it. The graph retains selected "
                       "declarations and removes edges already represented by a longer selected path. Other lemmas "
                       "used in a proof remain available in its Lean source.")
        graph_rows = records
    else:
        explanation = ("This guide groups the proof steps by their role in the theorem. "
                       "Arrows point from a supporting declaration to the step it helps prove. "
                       "Some arrows span omitted lemmas. A matching replay replaces these editorial "
                       "links with dependencies extracted from the Lean environment.")
        graph_rows = {name: {"dependencies": entry["needs"]} for name, entry in lookup.items()}
    data = []
    table = []
    for c in chapters:
        for e in c["declarations"]:
            if e["name"] not in graph_rows:
                continue
            row = graph_rows[e["name"]]
            children = [n for n in row["dependencies"] if n in graph_rows]
            state, label = status(e, records.get(e["name"]))
            if state == "checked" and e["kind"] in {"Definition"}:
                state = "definition"
            if state == "pending":
                label = e["kind"]
            data.append({"name": e["name"], "title": e["title"], "id": tag_id(e),
                         "chapter": c["title"], "ref": e["manuscript"]["ref"], "needs": children,
                         "state": state, "label": label})
            table.append(f'<li><a href="#{tag_id(e)}">{card_title(e)}</a> — ' +
                         (", ".join(filtered_links(row, lookup)) or "no selected prerequisite") + '</li>')
    packed = json.dumps(data, ensure_ascii=False).replace("<", "\\u003c")
    return f'''<p>{explanation}</p>{full_diagram(data)}
<div id="explorer" hidden><label for="target">Explore a declaration</label>
<select id="target"></select><div id="neighbours" aria-live="polite"></div></div>
<details><summary>All selected dependency edges</summary><ul class="edges">{"".join(table)}</ul></details>
<script type="application/json" id="graph-data">{packed}</script>'''


def check_reachability(main, rows, field):
    reachable, todo = set(), [main]
    while todo:
        name = todo.pop()
        if name not in rows:
            raise ValueError(f"Missing declaration in the proof map: {name}")
        if name not in reachable:
            reachable.add(name)
            todo.extend(rows[name][field])
    if reachable != rows.keys():
        raise ValueError(f"Unconnected proof steps: {sorted(rows.keys() - reachable)}")


def render(catalog, audit, digest, require_complete):
    chapters = catalog["chapters"]
    entries = [e for c in chapters for e in c["declarations"]]
    lookup = {e["name"]: e for e in entries}
    if len(lookup) != len(entries):
        raise ValueError("Duplicate Lean declaration in catalog")
    main = catalog["main"]
    if [e["name"] for e in entries if e["kind"] == "Main theorem"] != [main]:
        raise ValueError("The catalog must designate one main theorem")
    check_reachability(main, lookup, "needs")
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
        check_reachability(main, records, "dependencies")
    links = [(c["id"], c["title"]) for c in chapters] + [
        ("dependencies", "Dependency graph"), ("manuscript", "Manuscript index"), ("sources", "Sources and replay")
    ]
    nav = "".join(f'<a href="#{key}">{escape(title)}</a>' for key, title in links)
    blocks = []
    for i, c in enumerate(chapters):
        cards = "".join(render_entry(e, records.get(e["name"]), lookup)
                        for e in c["declarations"])
        prev = f'<a href="#{chapters[i-1]["id"]}">← Previous chapter</a>' if i else ""
        nxt = links[i+1][0]
        blocks.append(f'''<section class="chapter" id="{c["id"]}">
<h2>{escape(c["title"])}</h2><p class="lead">{markup(c["lead"])}</p>{cards}
<nav class="pager" aria-label="Chapter navigation">{prev}<a href="#top">Blueprint</a>
<a href="#{nxt}">{'Next chapter' if i+1 < len(chapters) else 'Dependency graph'} →</a></nav></section>''')
    states = Counter(status(e, records.get(e["name"]))[0] for e in entries)
    count = " · ".join(f"{states[key]} {title}" for key, title in
                       [("checked", "kernel checked"), ("open", "with additional axioms"),
                        ("pending", "awaiting replay")] if states[key])
    graph_html = graph(chapters, lookup, records)
    report = '<a href="audit.json">Machine-readable replay report</a>.' if audit else ""
    if (HERE/"replay.zip").is_file():
        report += ' <a href="replay.zip" download>Download the Lean replay archive</a>.'
    snapshot = ""
    if audit:
        scope = (f'The replay of the {escape(audit["scope"])} inspected {audit["projectDeclarations"]:,} declarations in '
                 f'{audit["projectModules"]:,} project modules. '
                 f'{audit["dependentDeclarations"]:,} declarations depend on axioms beyond '
                 '<code>propext</code>, <code>Classical.choice</code> and <code>Quot.sound</code>. '
                 f'{len(audit["directAdmissions"]):,} introduce or use such an axiom directly.')
        snapshot = (f'<p>{scope}</p><p>The replay digest covers the audited source tree, the toolchain and dependency '
                    f'configuration, and the audit scripts. <code class="digest">{digest}</code>.</p>')
    css = (HERE/"style.css").read_text(encoding="utf-8")
    js = (HERE/"navigation.js").read_text(encoding="utf-8")
    guide_links = " · ".join(f'<a href="{source_url(path)}">{label}</a>'
                             for path, label in GUIDES.items() if path != "docs/overview.md")
    return f'''<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<link rel="canonical" href="https://sofia.lc/blog/ellipsoid_blueprint/">
<meta name="description" content="The central limit theorem for the longest fitting prefix of a Gaussian sample, with an interactive guide to the Lean proof.">
<title>A central limit theorem for Gaussian ellipsoid fitting</title><style>{css}</style></head><body>
<a class="skip" href="#top">Skip to the blueprint</a>
<div class="layout"><aside><a class="home" href="#top">Ellipsoid fitting</a>
<nav aria-label="Contents">{nav}</nav></aside>
<main id="top" data-theorem="{escape(main)}"><header><p class="eyebrow">Lean proof blueprint</p><h1>A central limit theorem for Gaussian ellipsoid fitting</h1>
<p class="intro">How far along an ordered Gaussian sample can we go before a single centered ellipsoid no longer fits every point? Write <i>N<sub>d</sub></i> for the longest fitting prefix length in dimension <i>d</i>.</p>
<div class="formula" aria-label="Limiting distribution">
<div>(<i>N<sub>d</sub></i> − <i>μ<sub>d</sub></i>) / <i>d</i> &nbsp;⇒&nbsp; 𝒩(0, <i>σ</i>²)</div>
<div><i>μ<sub>d</sub></i> = <i>d</i>(<i>d</i> + 1)/4 − <i>κd</i>, &nbsp; <i>κ</i> = 352/(225π²), &nbsp; <i>σ</i>² = 4/π² − 1/4</div></div>
<p><a href="#{tag_id(lookup[main])}">Read the theorem</a> · <a href="#dependencies">Explore its proof</a> · <a href="#manuscript">Statement index</a> · <a href="{MANUSCRIPT}">Manuscript (PDF)</a></p>
<p>Card numbers link to the corresponding statement or equation in the manuscript. Several Lean
declarations can support one statement. The chapter order follows the Lean proof, and a kernel check
applies to the displayed Lean declaration. The proof notes explain differences in formulation.</p>
<div class="summary"><span>{len(chapters)} chapters · {len(entries)} selected declarations</span><span>{count}</span></div>
</header><nav class="mobile" aria-label="Chapter list"><details><summary>Chapters and dependencies</summary>{nav}</details></nav>
{"".join(blocks)}
<section class="chapter" id="dependencies"><h2>Dependency graph</h2>{graph_html}</section>
{render_index(catalog)}
<section class="chapter" id="sources"><h2>Sources and replay</h2>
<p>The main declaration is <a href="{source_url(lookup[main]['file'])}"><code class="fullname">{escape(main)}</code></a>.
Each card includes the Lean source and links to the numbered result of the <a href="{MANUSCRIPT}">manuscript</a> that it formalizes or supports.
The <a href="{source_url('docs/overview.md')}">proof guide</a> describes where the formal argument differs from the manuscript.</p>
<p>This page uses <code>{escape(toolchain)}</code>. Run <code>python3 scripts/replay_blueprint.py --clt --no-package</code> from the repository root to check the solution and regenerate this page.
The generator reads Lean source files and any matching replay report. Without a report it labels declarations as awaiting replay.</p>
<p>A kernel check label requires a matching audit entry whose axiom set is contained in
<code>propext</code>, <code>Classical.choice</code> and <code>Quot.sound</code>.
Expand a declaration to inspect the available evidence.
{guide_links}. {report}</p>{snapshot}
</section></main></div><script>{js}</script></body></html>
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
                        help="update the catalog from the matching LaTeX .aux file before replay")
    args = parser.parse_args()
    if args.sync_manuscript:
        sync_manuscript(args.sync_manuscript)
        return
    path = HERE/"audit.json"
    audit = json.loads(path.read_text(encoding="utf-8-sig")) if path.exists() else {}
    digest = source_digest(clt=audit.get("cltOnly", False))
    if args.digest:
        print(digest)
        return
    catalog = load_catalog()
    page = render(catalog, audit, digest, args.require_complete)
    sources = render_sources(catalog)
    publish(MANUSCRIPT, MANUSCRIPT_SOURCE.with_suffix(".pdf").read_bytes())
    publish("sources.html", sources.encode("utf-8"))
    publish("index.html", page.encode("utf-8"))


if __name__ == "__main__":
    main()
