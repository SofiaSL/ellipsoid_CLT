#!/usr/bin/env python3
"""Static exponent budget of the polynomial window.

Every `polynomialDegree.pow_div_dimension n (t := t) …` call in the proof states, and Lean checks,
that `K^n / d^t = o(K⁻³)`, which holds exactly when `(n + 3)·κ < t` for the degree exponent
`κ = 1/polynomialRoot`. So each call site is one inequality on κ, and the call sites together
give the largest κ the *current proofs* can support, without compiling anything.

    python3 scripts/exponent_budget.py                 # table, tightest constraint first
    python3 scripts/exponent_budget.py --root 290      # which constraints fail at κ = 1/290
    python3 scripts/exponent_budget.py --top 10        # only the 10 tightest
    python3 scripts/exponent_budget.py --what-if 1/80=1/56 --top 5
                                                       # if every t = 1/80 became 1/56, what binds next?

The script is read-only. The constraints on the hand-derived exponents live in
`quantitative/polynomial.lean`, which `scripts/try_exponent.py` builds as its second stage.
"""
import argparse
import re
import sys
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CALL = re.compile(r"pow_div_dimension\s+(\([^()]*\)|\S+)\s+\(t\s*:=\s*((?:\([^()]*\)|[^()\s])+)")
POLY_ROOT = re.compile(r"^def polynomialRoot : ℕ := (\d+)", re.M)
# literals that stay in the proofs; each is valid for every polynomialRoot <= 300 (larger kappa)
HAND_TUNED = [
    (r"\^300\b", "K^300: d <= K^300 holds for every polynomialRoot <= 300 (polynomialDegree.dimension_le_three_hundred)"),
    (r"\^\s*616\b|\(616\b", "616 = first-exit variance exponent; needs d^2 <= K^600 <= K^616"),
    (r"polynomialExponent_eq|polynomialWindowExponent_eq", "spells out the value of polynomialRoot"),
]


def parse_fraction(text):
    text = text.strip().strip("()").split(":")[0].strip()
    try:
        return Fraction(text)
    except (ValueError, ZeroDivisionError):
        return None


def parse_int(text):
    text = text.strip()
    m = re.fullmatch(r"\(?(\w+)\s*\+\s*(\d+)\)?", text)
    if text.isdigit():
        return int(text)
    return None if m is None else ("sym", m.group(1), int(m.group(2)))


def scan():
    rows, symbolic = [], []
    for path in sorted(ROOT.rglob("*.lean")):
        rel = path.relative_to(ROOT)
        if rel.parts[0] in (".lake", "scripts"):
            continue
        for i, line in enumerate(path.read_text().split("\n"), 1):
            for m in CALL.finditer(line):
                n, t = parse_int(m.group(1)), parse_fraction(m.group(2))
                if isinstance(n, int) and t is not None:
                    rows.append((t / (n + 3), n, t, f"{rel}:{i}"))
                else:
                    symbolic.append((f"{rel}:{i}", m.group(1), m.group(2)))
    return rows, symbolic


def hand_tuned():
    out = []
    for path in sorted(ROOT.rglob("*.lean")):
        rel = path.relative_to(ROOT)
        if rel.parts[0] in (".lake", "scripts", "quantitative") and rel.name != "polynomial_parameters.lean":
            continue
        if "polynomial" not in str(rel):
            continue
        for i, line in enumerate(path.read_text().split("\n"), 1):
            for pat, why in HAND_TUNED:
                if re.search(pat, line):
                    out.append((f"{rel}:{i}", why))
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--root", type=int, help="candidate polynomialRoot R (κ = 1/R); mark failing constraints")
    ap.add_argument("--top", type=int, default=0, help="show only the tightest N constraints")
    ap.add_argument("--what-if", action="append", default=[], metavar="OLD=NEW",
                    help="pretend every call with t = OLD proved t = NEW (repeatable); "
                         "shows which constraints would bind next")
    args = ap.parse_args()
    current = int(POLY_ROOT.search((ROOT / "quantitative/polynomial.lean").read_text()).group(1))
    rows, symbolic = scan()
    for rule in args.what_if:
        old, new = (Fraction(x) for x in rule.split("="))
        rows = [((new if t == old else t) / (n + 3), n, new if t == old else t, w) for _, n, t, w in rows]
    rows.sort()
    R = args.root or current
    kappa = Fraction(1, R)
    print(f"current polynomialRoot = {current} (κ = 1/{current}, window exponent 3κ = 3/{current})")
    print(f"{len(rows)} constraints (n+3)κ < t, tightest first; checking κ = 1/{R}\n")
    print(f"{'max κ':>9} {'= 1/':>7}  {'n':>4} {'t':>7}  {'':>4} call site")
    shown = rows[: args.top] if args.top else rows
    for kmax, n, t, where in shown:
        bad = (n + 3) * kappa >= t
        print(f"{float(kmax):9.5f} {float(1 / kmax):7.1f}  {n:4d} {str(t):>7}  {'FAIL' if bad else '':>4} {where}")
    fails = [r for r in rows if (r[1] + 3) * kappa >= r[2]]
    tight = rows[0]
    print(f"\ntightest: κ < {tight[0]} = 1/{float(1 / tight[0]):.1f} at {tight[3]}")
    print(f"at κ = 1/{R}: {len(fails)} of {len(rows)} constraints fail")
    if symbolic:
        print(f"\n{len(symbolic)} calls with a symbolic power n (constraint depends on the caller):")
        for where, n, t in symbolic:
            print(f"  {where}   n = {n}, t = {t}")
    print("\nHand-derived exponents (escape length, tree size, collision cost cap, decays) are defined and")
    print("constrained in quantitative/polynomial.lean: `lake build quantitative.polynomial`")
    print("fails at the first constraint a new polynomialRoot violates.")
    print("\nRemaining literals tied to polynomialRoot (valid for every root <= 300; edit with it):")
    for where, why in hand_tuned():
        print(f"  {where}   {why}")
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main())
