"""Build the Lean project, audit its declarations, and regenerate the blueprint.

The default command fails if any project declaration uses an unapproved axiom.
Use --clt to audit the solution and its imported project modules.
Use --draft to inspect open estimates during proof development.
"""

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import zipfile


ROOT = Path(__file__).resolve().parents[1]
BLUEPRINT = ROOT / "blueprint"
LIBRARIES = ("EllipsoidFitting", "EllipsoidFittingProof", "EllipsoidFittingRoadmap")
SOURCE_DIRS = ("graph", "linalg", "model", "proof", "quantitative", "random_matrix", "roadmap", "tighter")


def source_digest():
    return subprocess.check_output(
        [sys.executable, str(BLUEPRINT / "build.py"), "--digest"], cwd=ROOT, text=True
    ).strip()


def project_modules():
    names = {"main", "definitions", "solution"}
    for directory in SOURCE_DIRS:
        names.update(".".join(path.relative_to(ROOT).with_suffix("").parts)
                     for path in (ROOT / directory).rglob("*.lean"))
    return names


def audit_driver(names):
    """Load every project module, including independent research modules."""
    body = (ROOT / "scripts/blueprint_audit.lean").read_text(encoding="utf-8")
    loaded = {line.removeprefix("import ").strip() for line in body.splitlines()
              if line.startswith("import ")}
    preamble = "".join(f"import {name}\n" for name in sorted(names - loaded))
    return preamble + body


def reduce_edges(rows):
    neighbors = {row["name"]: set(row["dependencies"]) for row in rows}
    ancestors = {}
    visiting = set()

    def collect(name):
        if name in ancestors:
            return ancestors[name]
        if name in visiting:
            raise ValueError(f"cycle among displayed Lean declarations at {name}")
        visiting.add(name)
        reached = set(neighbors[name])
        for child in neighbors[name]:
            reached.update(collect(child))
        visiting.remove(name)
        ancestors[name] = reached
        return reached

    for row in rows:
        name = row["name"]
        collect(name)
        redundant = set().union(*(ancestors[child] for child in neighbors[name]))
        row["dependencies"] = sorted(neighbors[name] - redundant)


def package_replay(report, clt):
    files = ["lean-toolchain", "lakefile.toml", "lake-manifest.json", "main.lean", "definitions.lean",
             "blueprint/catalog.json", "blueprint/audit.json", "blueprint/build.py",
             "blueprint/style.css", "blueprint/navigation.js", "docs/building.md",
             "docs/critical-clt.md", "challenge.lean", "solution.lean", "comparator.json",
             "scripts/blueprint_audit.lean", "scripts/replay_blueprint.py",
             "scripts/check_axioms.lean", "scripts/check_main_statements.lean",
             "scripts/check_critical_clt.lean", "scripts/check_critical_window.lean"]
    for directory in SOURCE_DIRS:
        files.extend(path.relative_to(ROOT).as_posix() for path in (ROOT / directory).rglob("*.lean"))
    instructions = (
        "# Ellipsoid fitting proof replay\n\n"
        "This archive contains the Lean sources, pinned toolchain and Mathlib revision, "
        "declaration catalog, audit output, and blueprint renderer.\n\n"
        "From the extracted directory, with elan and Python 3.10 or later on PATH, run\n\n"
        "```sh\nlake exe cache get\npython scripts/replay_blueprint.py" + (" --clt" if clt else "") + "\n```\n\n"
        "The strict replay returns a nonzero exit code whenever an audited declaration depends "
        "on an axiom beyond propext, Classical.choice and Quot.sound. During development, "
        "the --draft option also renders a blueprint with open estimates. The declaration "
        "table and the reduced dependency graph are recorded in blueprint/audit.json. "
        "Open blueprint/index.html after the replay.\n\n"
        f"Source digest: {report['sourceDigest']}\n"
        f"Project declarations depending on further axioms: {report['dependentDeclarations']}\n"
    )
    destination = BLUEPRINT / "replay.zip"
    with tempfile.NamedTemporaryFile(dir=BLUEPRINT, suffix=".zip", delete=False) as handle:
        staged = Path(handle.name)
    try:
        with zipfile.ZipFile(staged, "w", compression=zipfile.ZIP_DEFLATED) as archive:
            archive.writestr("REPLAY.md", instructions)
            for filename in sorted(files):
                archive.write(ROOT / filename, filename)
        staged.replace(destination)
    finally:
        staged.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--clt", action="store_true",
                        help="audit the comparator solution and its project dependencies")
    parser.add_argument("--no-package", action="store_true", help="omit the downloadable replay archive")
    parser.add_argument("--draft", action="store_true", help="render and report any open statements")
    parser.add_argument("--build-root", type=Path,
                        help="equivalent checkout with a shorter absolute path on Windows")
    parser.add_argument("--threads", type=int, help="set LEAN_NUM_THREADS for the build and Lean audit")
    args = parser.parse_args()
    if args.threads is not None and args.threads < 1:
        parser.error("--threads must be positive")
    build_root = (args.build_root or ROOT).resolve()
    if args.build_root is None and os.name == "nt":
        cache_root = (ROOT / ".lake").resolve().parent
        if cache_root != ROOT and all((cache_root / name).is_dir() and
                                      (ROOT / name).samefile(cache_root / name)
                                      for name in (*SOURCE_DIRS, "scripts")):
            build_root = cache_root
    if build_root != ROOT:
        for directory in (*SOURCE_DIRS, "scripts"):
            if not (ROOT / directory).samefile(build_root / directory):
                raise ValueError(f"The alternate build root must share the {directory} directory.")
        for filename in ("main.lean", "definitions.lean", "solution.lean", "lean-toolchain",
                         "lakefile.toml", "lake-manifest.json"):
            if (ROOT / filename).read_bytes() != (build_root / filename).read_bytes():
                raise ValueError(f"Different {filename} at the alternate build root.")
    digest = source_digest()
    catalog = json.loads((BLUEPRINT / "catalog.json").read_text(encoding="utf-8"))
    entries = [entry for chapter in catalog["chapters"] for entry in chapter["declarations"]]
    names = [entry["name"] for entry in entries]
    if not names or len(names) != len(set(names)):
        raise ValueError("The blueprint needs distinct, fully qualified declaration names.")

    env = os.environ.copy()
    if args.threads is not None:
        env["LEAN_NUM_THREADS"] = str(args.threads)
    elif os.name == "nt":
        env.setdefault("LEAN_NUM_THREADS", str(min(3, os.cpu_count() or 1)))
    targets = ("challenge", "solution") if args.clt else (*LIBRARIES, "solution")
    subprocess.run(["lake", "build", *targets], cwd=build_root, env=env, check=True)
    expected = {"solution", "main", "definitions"} if args.clt else project_modules()
    with tempfile.TemporaryDirectory() as scratch:
        targets, output = Path(scratch) / "names.txt", Path(scratch) / "audit.json"
        targets.write_text("\n".join(names), encoding="utf-8")
        env.update(ELLIPSOID_BLUEPRINT_NAMES=str(targets), ELLIPSOID_BLUEPRINT_AUDIT=str(output))
        driver = Path(scratch) / "BlueprintAudit.lean"
        driver.write_text(audit_driver(expected), encoding="utf-8")
        subprocess.run(["lake", "env", "lean", str(driver)], cwd=build_root, env=env, check=True)
        report = json.loads(output.read_text(encoding="utf-8"))

    modules = set(report.pop("modules"))
    missing = expected - modules
    if missing:
        raise ValueError(f"Modules missing from the audit imports: {sorted(missing)}")
    if [r["name"] for r in report["declarations"]] != names:
        raise ValueError("The audit output does not match the blueprint declaration list.")
    for entry, row in zip(entries, report["declarations"], strict=True):
        if entry["file"] != row["module"].replace(".", "/") + ".lean":
            raise ValueError(f"Source module mismatch for {row['name']}")
    reduce_edges(report["declarations"])
    if source_digest() != digest:
        raise RuntimeError("Lean sources changed during the replay; rerun the audit.")
    report.update(sourceDigest=digest, catalogDigest=hashlib.sha256(
                  (BLUEPRINT / "catalog.json").read_bytes().replace(b"\r\n", b"\n")).hexdigest(),
                  toolchain=(ROOT / "lean-toolchain").read_text().strip(),
                  dependencyMode="transitive-reduction-of-selected-declarations",
                  projectModules=len(modules),
                  scope="CLT solution and its imports" if args.clt else "all project libraries")
    temporary = BLUEPRINT / "audit.json.tmp"
    temporary.write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    temporary.replace(BLUEPRINT / "audit.json")
    if not args.no_package:
        package_replay(report, args.clt)
    subprocess.run([sys.executable, str(BLUEPRINT / "build.py")], cwd=ROOT, check=True)
    for name in report["directAdmissions"]:
        print(f"Open Lean declaration: {name}")
    print(f"Audited {report['projectDeclarations']} declarations across {len(modules)} project modules.")
    if report["dependentDeclarations"] and not args.draft:
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
