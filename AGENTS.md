# Working in this repository

Lean 4 + Mathlib (`v4.36.0`) development extending the sharp phase transition for ellipsoid fitting
(de la Cerda, Potechin, Tulsiani, Xu, arXiv:2608.12415; the canonical text is the November 3, 2026 version, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/193.pdf). The Gaussian ellipsoid CLT is complete. Start with [`readme.md`](readme.md), [`challenge.lean`](challenge.lean) and [`solution.lean`](solution.lean).

## Rules

- Do not run `git commit` or `git push` unless asked.
- Use all cores. `scripts/build.py` does by default; with plain `lake`, set `LEAN_NUM_THREADS`. Do not use `pkill -f`.
- Do not add `sorry`, `native_decide` or new axioms outside `roadmap/`. The audit rejects them.
  `roadmap/` is the only place for deliberate `sorry`.
- Do not change the statements in `main.lean` without changing `scripts/check_main_statements.lean`
  to match. The pin exists so a refactor cannot silently change the claim.
- Keep British spellings out (use "center", "labeled", "fiber").
- Tag a declaration that corresponds to a paper item with a `Paper: <item>.` line in its docstring.
- Do not add `set_option maxHeartbeats`. It was removed from nearly every file.

## Build and check

```bash
python3 scripts/build.py                         # build, axiom audit, statement pin (the full check)
python3 scripts/check_file.py graph/foo/bar.lean # one file, against built imports (fast loop)
```

`check_file.py` does not rebuild dependents. A change to a statement needs the full build. Details:
[`docs/building.md`](docs/building.md).

## Layout

`graph/` and `proof/` are organized by topic directories (`graph/offdiag/gram/...`,
`proof/polynomial/vertical/...`). A module path is its file path.
[`docs/module-index.md`](docs/module-index.md) lists the CLT modules. Use `python3 scripts/module_index.py --all` for the full research index. Search the sources for a declaration name before proving a lemma that may already exist.

- Prefer adding to the existing file of the topic over creating a new one. Keep files to roughly
  200–800 lines; split above about 1000.
- Name files for what they prove (`circle_transport`, not `step2` or `attempt`).
- Start every file with a module docstring whose first paragraph says what it proves. A file with
  several parts lists them there and puts each in its own `section` with a `/-! ## part -/` heading,
  so its `open`, `variable` and local instances stay local to the part.
- A new file goes in the matching directory; add its import to `proof/all.lean` (or a module that
  `proof/all.lean` reaches). Regenerate the index with `python3 scripts/module_index.py`.
- Write a space after `≤`, `<` and `→` when a letter follows: Mathlib declares global tokens such as
  `≤s`, `≤m`, `→g`, so `k≤max` stops parsing as soon as such a module is imported.

## Certificate development tools

```bash
python3 scripts/exponent_budget.py              # every constraint on κ, tightest first (read off the proofs)
python3 scripts/try_exponent.py 256             # does κ = 1/256 pass the static table and the budget module? (seconds)
python3 scripts/try_exponent.py 256 --full      # ... and the whole proof library (tens of minutes)
```

`check_file.py` prints errors only; pass `--warnings` to see the rest of the output.

See the [coefficient checks](docs/exponent-budget.md) and
[CLT verification guide](docs/building.md).

## Known leftovers

About 500 linter warnings remain: about 220 are unused section variables (mostly hypotheses, plus a few instances), about 120 are `<;>` chains
and the rest are redundant tactics and `simpa` calls in files that failed to compile after an automatic
fix. Instance-only `omit … in` lines work. Omitting a hypothesis changes the theorem's arguments and
breaks callers, so restructure those `variable` declarations by hand instead.
