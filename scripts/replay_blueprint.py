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
import runpy
import subprocess
import sys
import tempfile
import zipfile


ROOT = Path(__file__).resolve().parents[1]
BLUEPRINT = ROOT / "ellipsoid_blueprint"
LIBRARIES = ("EllipsoidFitting", "EllipsoidFittingProof", "EllipsoidFittingRoadmap")
ARCHIVE_DIRS = ("graph", "linalg", "model", "proof", "quantitative", "random_matrix", "roadmap", "tighter")


def project_modules(directories):
    return {".".join(path.relative_to(ROOT).with_suffix("").parts)
            for directory in directories for path in (ROOT / directory).rglob("*.lean")}


def audit_driver(names):
    """The archived sources and the standalone proof declare overlapping Lean names."""
    body = (ROOT / "scripts/blueprint_audit.lean").read_text(encoding="utf-8")
    preamble = "".join(f"import {name}\n" for name in sorted(names))
    return preamble + body.removeprefix("import solution\n")


def run_audit(imports, names, build_root, env):
    with tempfile.TemporaryDirectory() as scratch:
        targets, output = Path(scratch) / "names.txt", Path(scratch) / "audit.json"
        targets.write_text("\n".join(names), encoding="utf-8")
        audit_env = dict(env, ELLIPSOID_BLUEPRINT_NAMES=str(targets), ELLIPSOID_BLUEPRINT_AUDIT=str(output))
        driver = Path(scratch) / "BlueprintAudit.lean"
        driver.write_text(audit_driver(imports), encoding="utf-8")
        subprocess.run(["lake", "env", "lean", str(driver)], cwd=build_root, env=audit_env, check=True)
        return json.loads(output.read_text(encoding="utf-8"))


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
    files = ["lean-toolchain", "lakefile.toml", "lake-manifest.json", "main.lean",
             "docs/building.md",
             "docs/critical-clt.md", "challenge.lean", "solution.lean", "comparator.json",
             "scripts/blueprint_audit.lean", "scripts/replay_blueprint.py",
             "scripts/check_axioms.lean", "scripts/check_main_statements.lean", "scripts/check_kernel.lean",
             "scripts/build.py", "scripts/prune_lake_setup_json.py", "scripts/check_file.py",
             "scripts/module_index.py", "docs/overview.md", "docs/module-index.md", "docs/results.md",
             "docs/critical-window.md", "docs/signed-angular-sections.md",
             "research/manuscript/machinascript.pdf", "research/manuscript/machinascript.tex",
             "research/manuscript/check_sections.py", "readme.md"]
    files.extend(f"{BLUEPRINT.name}/{file}" for file in (
        "catalog.json", "paper.json", "audit.json", "build.py", "style.css", "navigation.js"
    ))
    files.extend(path.relative_to(ROOT).as_posix() for path in sorted((BLUEPRINT / "fonts").iterdir())
                 if path.suffix == ".woff2" or path.name == "OFL.txt")
    directories = ["Ellipsoid"]
    if not clt:
        directories.extend(ARCHIVE_DIRS)
        files.extend(["definitions.lean", "scripts/check_critical_clt.lean",
                      "scripts/check_critical_window.lean", "scripts/check_angular_coefficient.lean"])
    for directory in directories:
        files.extend(path.relative_to(ROOT).as_posix() for path in (ROOT / directory).rglob("*.lean"))
    instructions = (
        "# Ellipsoid fitting proof replay\n\n"
        "This archive contains the Lean sources, pinned toolchain and Mathlib revision, "
        "declaration catalog, audit output, and blueprint renderer.\n\n"
        "From the extracted directory, with elan and Python 3.10 or later on PATH, run\n\n"
        "```sh\nlake exe cache get\npython3 scripts/replay_blueprint.py" + (" --clt" if clt else "") + "\n```\n\n"
        "The strict replay returns a nonzero exit code whenever an audited declaration depends "
        "on an axiom beyond propext, Classical.choice and Quot.sound. During development, "
        "the --draft option also renders a blueprint with open estimates. The declaration "
        f"table and the reduced dependency graph are recorded in {BLUEPRINT.name}/audit.json. "
        f"The blueprint follows the manuscript dependencies in {BLUEPRINT.name}/paper.json. "
        f"Open {BLUEPRINT.name}/index.html after the replay.\n\n"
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
        staged.chmod(0o644)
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
    shared_dirs = ("Ellipsoid", "scripts") if args.clt else ("Ellipsoid", "scripts", *ARCHIVE_DIRS)
    if args.build_root is None and os.name == "nt":
        cache_root = (ROOT / ".lake").resolve().parent
        if cache_root != ROOT and all((cache_root / name).is_dir() and
                                      (ROOT / name).samefile(cache_root / name)
                                      for name in shared_dirs):
            build_root = cache_root
    if build_root != ROOT:
        for directory in shared_dirs:
            if not (ROOT / directory).samefile(build_root / directory):
                raise ValueError(f"The alternate build root must share the {directory} directory.")
        files = ["main.lean", "solution.lean", "challenge.lean", "lean-toolchain",
                 "lakefile.toml", "lake-manifest.json"]
        if not args.clt:
            files.append("definitions.lean")
        for filename in files:
            if (ROOT / filename).read_bytes() != (build_root / filename).read_bytes():
                raise ValueError(f"Different {filename} at the alternate build root.")
    renderer = runpy.run_path(str(BLUEPRINT / "build.py"))
    digest = renderer["source_digest"](clt=args.clt)
    catalog = renderer["load_catalog"]()
    entries = catalog["declarations"]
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
    # Import the solution alone so the report verifies its actual dependency closure.
    expected = {"main", "solution"} | project_modules(("Ellipsoid",))
    report = run_audit({"solution"}, names, build_root, env)
    unexpected = set(report["modules"]) - expected
    if unexpected:
        raise ValueError(f"Unexpected standalone CLT imports: {sorted(unexpected)}")
    if not args.clt:
        archived = {"definitions"} | project_modules(ARCHIVE_DIRS)
        extra = run_audit(archived, [], build_root, env)
        expected.update(archived)
        for key in ("modules", "projectDeclarations", "dependentDeclarations", "directAdmissions"):
            report[key] += extra[key]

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
    if renderer["source_digest"](clt=args.clt) != digest:
        raise RuntimeError("Lean sources changed during the replay; rerun the audit.")
    report.update(cltOnly=args.clt, sourceDigest=digest, catalogDigest=hashlib.sha256(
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
