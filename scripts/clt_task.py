"""Print one small CLT assignment and create its draft without overwriting work."""
import argparse
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
GUIDE = Path(__file__).with_name("clt-agent-tasks.md")
HEADER = re.compile(r"^## (\w+) — (.+)$", re.M)


def definition(name):
    pattern = re.compile(r"^(?:noncomputable )?(?:abbrev|def|structure) " + re.escape(name) + r"\b", re.M)
    for path in sorted((ROOT / "roadmap").glob("ellipsoid_clt*.lean")):
        text = path.read_text()
        match = pattern.search(text)
        if match:
            pos = match.start()
            line = text.count("\n", 0, pos) + 1
            return f"-- {path.name}:{line}\n" + text[pos:].split("\n\n", 1)[0]
    raise SystemExit(f"Definition {name} moved. Update {GUIDE.name}.")


def main():
    text = GUIDE.read_text()
    ids = list(HEADER.finditer(text))
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("task", nargs="?", choices=[m[1] for m in ids])
    task = parser.parse_args().task
    print("Archived exercises. The Lean CLT builds without these drafts.")
    if not task:
        for match in ids:
            print(f"{match[1]:10} {match[2]}")
        return

    match = next(m for m in ids if m[1] == task)
    card = text[match.end():].split("\n## ", 1)[0].strip()
    fields, body = card.split("\n\n", 1)
    meta = dict(line.split(": ", 1) for line in fields.splitlines())
    hints, code = body.split("```lean\n")
    statement = code.split("```")[0].strip()
    name = statement.split()[1]
    context = "\n\n".join(definition(n) for n in meta["Read"].split())
    module = "roadmap.ellipsoid_clt_" + meta["Module"]
    path = Path(".lake/clt_tasks") / (task + ".lean")
    draft = f"""import {module}

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Filter
open scoped BigOperators Topology
namespace EllipsoidFitting.CriticalCLT

{statement}
  -- Supply the proof here.

#print axioms {name}
end EllipsoidFitting.CriticalCLT
"""
    (ROOT / path).parent.mkdir(parents=True, exist_ok=True)
    try:
        with (ROOT / path).open("x") as f:
            f.write(draft)
    except FileExistsError:
        print("Resuming existing draft. Compare the header to the current goal below.")
    print(f"""{match[2]} ({module})
Edit only {path}. Preserve the statement. No sorry, new axioms, native_decide
or heartbeat changes. Do not invoke the parent result or anything depending on it.
Check with python3 scripts/check_file.py --warnings {path}
Accept only propext, Classical.choice and Quot.sound in the axiom report.

{hints.strip()}

{statement}

{context}""")


if __name__ == "__main__":
    main()
