#!/usr/bin/env python3
"""Extract and validate the self-contained research handoff.

Usage: python validate_research_handoff.py HANDOFF.json EMPTY_OUTPUT_DIRECTORY
The standard library suffices for extraction, hashing, DAG and syntax checks.
With --numerical, the numerical aggregate validator additionally needs NumPy
and SciPy. It reconstructs saved observations; it does not solve any new SDP.
"""
from __future__ import annotations
import argparse
import ast
import base64
import gzip
import hashlib
import json
from pathlib import Path
import subprocess
import sys


def digest(data):
    return hashlib.sha256(data).hexdigest()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("handoff", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--numerical", action="store_true")
    args = parser.parse_args()
    handoff = args.handoff.resolve()
    document = json.loads(handoff.read_text())
    assert document["schema_version"] == "ellipsoid-critical-center-handoff/1.0"
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=True)
    if any(out.iterdir()):
        raise ValueError("Use an empty output directory to check portability.")
    paths = set()
    checked = []

    def emit(path, data, expected):
        rel = Path(path)
        if rel.is_absolute() or ".." in rel.parts or path in paths:
            raise ValueError("Invalid or duplicate asset path: " + path)
        paths.add(path)
        actual = digest(data)
        assert actual == expected, path
        dest = out / rel
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(data)
        checked.append({"path": path, "sha256": actual, "bytes": len(data)})

    for asset in document["text_assets"]:
        emit(asset["path"], asset["content"].encode("utf-8"), asset["sha256"])
    for asset in document["binary_assets"]:
        data = base64.b64decode(asset["base64"], validate=True)
        if asset["encoding"] == "gzip+base64":
            data = gzip.decompress(data)
        else:
            assert asset["encoding"] == "base64"
        emit(asset["path"], data, asset["sha256"])

    def check_dag(items, dependency_key):
        mapping = {item["id"]: item for item in items}
        assert len(mapping) == len(items)
        done, active = set(), set()

        def visit(key):
            assert key in mapping, "Unknown dependency: " + key
            if key in done:
                return
            assert key not in active, "Dependency cycle at " + key
            active.add(key)
            for dep in mapping[key][dependency_key]:
                visit(dep)
            active.remove(key)
            done.add(key)

        for key in mapping:
            visit(key)

    check_dag(document["claim_ledger"], "dependencies")
    check_dag(document["work_packages"], "depends_on")
    questions = [q["id"] for w in document["work_packages"] for q in w["questions"]]
    assert len(questions) == len(set(questions))
    statuses = set(document["claim_status_semantics"])
    assert all(c["status"] in statuses for c in document["claim_ledger"])
    if document["artifact_state"] == "final":
        period = document["research_period"]
        assert period["minimum_satisfied"]
        assert period["elapsed_wall_seconds"] >= period["user_requested_minimum_seconds"]
    tex = (out / "report/report.tex").read_text()
    section = (out / "report/numerical_section.tex").read_text()
    assert "LARGE_DIMENSION_COMPLETION_INSERTION_POINT" not in section
    assert "24/60" in section
    assert "\\end{document}" in tex

    fragment = document["numerical_evidence"]
    assert fragment["schema"] == "ellipsoid-clt-independent-numerical-audit/v1"
    extraction = fragment["extraction_python_source"]
    ast.parse(extraction)
    subprocess.run([sys.executable, "-c", extraction, str(handoff), str(out / "numerics")], check=True)
    parsed = []
    for path in sorted(out.rglob("*.py")):
        ast.parse(path.read_text())
        parsed.append(str(path.relative_to(out)))
    aggregate = None
    if args.numerical:
        subprocess.run([sys.executable, str(out / "numerics/validate_handoff.py"), str(handoff)],
                       cwd=out / "numerics", check=True)
        aggregate = json.loads((out / "numerics/handoff_validation.json").read_text())
        assert aggregate["verified"]
    report = {
        "verified": True,
        "input_sha256": digest(handoff.read_bytes()),
        "artifact_state": document["artifact_state"],
        "text_assets": len(document["text_assets"]),
        "binary_assets": len(document["binary_assets"]),
        "checked_assets": checked,
        "claims": len(document["claim_ledger"]),
        "work_packages": len(document["work_packages"]),
        "questions": len(questions),
        "dependency_graphs_acyclic": True,
        "parsed_python_files": parsed,
        "numerical_aggregate_validation": aggregate,
    }
    (out / "validation_report.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({k: v for k, v in report.items()
                      if k not in ("checked_assets", "parsed_python_files", "numerical_aggregate_validation")}, indent=2))


if __name__ == "__main__":
    main()
