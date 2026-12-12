#!/usr/bin/env python3
"""Try a new degree exponent κ = 1/R without committing to it.

    python3 scripts/try_exponent.py 290            # stages 1 and 2: static table, budget module (about a minute)
    python3 scripts/try_exponent.py 290 --full     # stage 3 as well: rebuild the proof library (tens of minutes)
    python3 scripts/try_exponent.py 290 --keep     # leave polynomialRoot = 290 in place afterwards
    python3 scripts/try_exponent.py 290 --modules graph.polynomial.random_collision_mean proof.polynomial.horizontal_profiles
                                                   # stage 3 on just these modules and what they import

Stages, each stopping the run if it fails:
  1. `scripts/exponent_budget.py --root R`: every `pow_div_dimension` call is one inequality
     `(n + 3)·κ < t`; this lists the ones that fail, without compiling.
  2. `lake build quantitative.polynomial`: the constraints on the hand-derived exponents
     (escape length, tree size, collision cost cap, the decays), each a `norm_num` lemma.
  3. `lake build EllipsoidFittingProof`: everything under `proof/`, which is where the estimates are.
     It does not build `main.lean`, whose window exponent is a literal and must be
     changed together with `scripts/check_main_statements.lean` once a new window is established.

The script edits `quantitative/polynomial.lean` (`polynomialRoot` and the two simp lemmas
that spell out its value) and restores it on exit unless `--keep`. Restoring makes the next build
recompile everything that depends on it.
"""
import argparse
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PARAMS = ROOT / "quantitative/polynomial.lean"


def run(cmd, **kw):
    return subprocess.run(cmd, cwd=ROOT, text=True, capture_output=True, **kw)


def errors(out):
    blocks, on = [], False
    for line in out.split("\n"):
        if re.match(r"^(error: )?\S+\.lean:\d+:\d+: error", line) or line.startswith("error: "):
            on = True
        elif re.match(r"^\S+\.lean:\d+:\d+: (warning|info)", line) or line.startswith(("✔", "⚠", "warning")):
            on = False
        if on:
            blocks.append(line)
    return "\n".join(blocks)


def patch(text, r):
    text = re.sub(r"def polynomialRoot : ℕ := \d+", f"def polynomialRoot : ℕ := {r}", text)
    text = re.sub(r"polynomialExponent = 1 / \d+", f"polynomialExponent = 1 / {r}", text)
    text = re.sub(r"polynomialWindowExponent = \d+ / \d+|polynomialWindowExponent = 1 / \d+",
                  f"polynomialWindowExponent = 3 / {r}", text)
    return text


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("root", type=int, help="candidate polynomialRoot R, so κ = 1/R")
    ap.add_argument("--full", action="store_true", help="also rebuild the proof library")
    ap.add_argument("--modules", nargs="+", help="stage 3 builds these modules instead of the library")
    ap.add_argument("--keep", action="store_true", help="keep the edit of polynomial_parameters.lean")
    ap.add_argument("--threads", type=int, default=24)
    ap.add_argument("--force", action="store_true", help="continue even if the static table fails")
    args = ap.parse_args()

    print(f"== stage 1: static table at κ = 1/{args.root}")
    r = run([sys.executable, "scripts/exponent_budget.py", "--root", str(args.root), "--top", "5"])
    print("\n".join(r.stdout.split("\n")[:12]))
    failing = [l for l in r.stdout.split("\n") if " FAIL " in l]
    if r.returncode and not args.force:
        print(f"{len(failing)} pow_div_dimension constraints fail; the proofs of those estimates need a better exponent first.")
        print("Run `python3 scripts/exponent_budget.py --root", args.root, "` to see them all (or --force to go on).")
        return 1

    original = PARAMS.read_text()
    PARAMS.write_text(patch(original, args.root))
    try:
        print(f"== stage 2: quantitative.polynomial at polynomialRoot = {args.root}")
        env_cmd = ["lake", "build", "quantitative.polynomial"]
        r = run(env_cmd)
        if r.returncode:
            print(errors(r.stdout + r.stderr) or (r.stdout + r.stderr)[-2000:])
            print("The budget module fails: the first error above is a constraint κ violates.")
            return 1
        print("budget module builds: all hand-derived exponent constraints hold.")
        if not args.full and not args.modules:
            print("(use --full to rebuild the proof library, or --modules M... for a few modules)")
            return 0
        targets = args.modules or ["EllipsoidFittingProof"]
        print(f"== stage 3: lake build {' '.join(targets)}" + ("" if args.modules else " (this takes a while)"))
        env = dict(__import__("os").environ, LEAN_NUM_THREADS=str(args.threads))
        r = subprocess.run(["lake", "build", *targets], cwd=ROOT, text=True,
                           capture_output=True, env=env)
        out = r.stdout + r.stderr
        errs = errors(out)
        if r.returncode:
            print(errs or out[-3000:])
            files = sorted(set(re.findall(r"^error: (\S+\.lean):\d+:\d+:", out, re.M)))
            print(f"\nFAILED: {len(files)} files with errors:")
            for f in files:
                print("  ", f)
            return 1
        print(f"{' '.join(targets)} builds at κ = 1/{args.root}.")
        print("main.lean and scripts/check_main_statements.lean pin the public window exponent; "
              "update both together once the new window is established.")
        return 0
    finally:
        if not args.keep:
            PARAMS.write_text(original)
            print("restored quantitative/polynomial.lean")


if __name__ == "__main__":
    sys.exit(main())
