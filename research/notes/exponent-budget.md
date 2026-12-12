# What fixes the exponent

The theorems in `main.lean` have half-width `d^(2 − 1/67)`. This document is the starting
point for improving the exponent `1/67`: what fixes it, which estimates limit it and where each
comes from, and the tools that tell you quickly whether a change works.

## Parametrization

Write `K = ⌈1024·d^κ⌉` with `κ = 1/201` ([`polynomialDegree`](../../quantitative/polynomial.lean)).
The factor `1024` changes no exponent: it only divides the constant of the window by `1024³`, which
brings `(1074135081/8)·1024⁻³ ≈ 0.125` below `1`, so the theorems state the half-width with
constant `1`. The estimates use `d^κ ≤ K ≤ 2048·d^κ`; any larger constant factor would work the
same way, so the constant of the window can be made as small as wanted. The
activation has degree at most `12K + 2` and relative gap `δ = K⁻³`, so the half-width is of order
`d²·d^(−3κ)` and the exponent is `3κ = 1/67`. A larger `κ` gives a smaller slack, provided every
estimate keeps its error `o(K⁻³) = o(d^(−3κ))` (or its failure probability tending to zero). Two
lower bounds ([Limits of the method](limits.md)) say how far any choice of `κ` could go: `δ ≥ 1/(2052 (D+1)³)`
from the activation, and `g(d)/d^(3/2) → ∞` for the dual certificate.

`polynomialRoot = 201` is the one place the value is written
([`quantitative/polynomial.lean`](../../quantitative/polynomial.lean), with
`polynomialExponent = 1/polynomialRoot`, `polynomialWindowExponent = 3κ`, `polynomialWindowConstant`).
The public statements in `main.lean` and `scripts/check_main_statements.lean` spell the window out as
`d^(2 − 1/67)` and must be changed together once a new window is established.

## The three tools

```bash
python3 scripts/exponent_budget.py              # every constraint on κ read off the proofs, tightest first
python3 scripts/exponent_budget.py --root 180   # which direct power tests fail at κ = 1/180
python3 scripts/exponent_budget.py --top 5         # the five tightest direct power tests
python3 scripts/try_exponent.py 256             # static table, then the budget module (about 10 seconds)
python3 scripts/try_exponent.py 256 --full      # then the whole proof library (tens of minutes)
python3 scripts/check_file.py proof/polynomial/vertical/scalar/mean.lean   # one file, errors only
```

**The table is exact.** Every `polynomialDegree.pow_div_dimension n (t := t)` call in the proof states and
Lean checks that `K^n / d^t = o(K⁻³)`, which holds exactly when `(n + 3)·κ < t`. So each call site is one
inequality on `κ`, and `exponent_budget.py` currently finds 62 calls with explicit powers.

**The budget module.** The exponents that are not a direct `pow_div_dimension` call are defined as
formulas in `κ` in [`quantitative/polynomial.lean`](../../quantitative/polynomial.lean):
the escape-length exponent `κ + 2/100000`, the tree-size exponent `κ + 1/33000`, the collision cost cap
`2κ + 1/60000 + 1/120000`, and the decays `1/3 − levelExponent − 24κ`, `1/4 − levelExponent − 20κ` and `7/25 − 2/100 − 20κ`.
Each inequality the proofs need of them is one lemma with a `norm_num` proof, and
`lake build quantitative.polynomial` fails at the first one a new `κ` violates. The proofs in
`graph/polynomial/` use these definitions instead of literals, so they follow `polynomialRoot` by
themselves.

**Checked directions.** The remaining literals `K^300` and `K^616`
(`graph/polynomial/random_collision_mean.lean`, `norm_correction.lean`, `proof/polynomial/vertical.lean`) need
only `polynomialRoot ≤ 300` (`polynomialDegree.dimension_le_three_hundred`), so they are valid for
every larger `κ`. Raising `κ` means lowering `polynomialRoot`.

## The tightest constraints

`max κ` is the largest `κ` the call allows (strictly less). Rows are the tightest of these calls.

| max κ | `1/max κ` | `n` | `t` | call site |
|---|---|---|---|---|
| 0.00556 | 180 | 0 | 1/60 | `proof/polynomial/horizontal_profiles.lean` (affine seed) |
| 0.00556 | 180 | 15 | 1/10 | `proof/polynomial/vertical/inverse_projection_row.lean` |
| 0.00595 | 168 | 25 | 1/6 | `proof/polynomial/vertical/leading.lean` |
| 0.00618 | 210000/1297 ≈ 161.91 | 4 | 1297/30000 | `proof/polynomial/vertical/scalar/endpoint.lean` (direct scalar) |
| 0.00667 | 150 | 2 | 1/30 | `proof/polynomial/vertical/fresh/pin_diagonal.lean` |
| 0.00709 | 141 | 44 | 1/3 | `proof/polynomial/vertical/deleted/repeat.lean` |
| 0.00750 | 400/3 | 7 | 3/40 | `proof/polynomial/vertical/column/centered.lean` |

Six more calls have a symbolic `n` and constrain through their callers. The Jacobi and stem rows used to
be `K^125/d^(1/2)` (`κ < 1/256`) and `K^39/d^(1/6)` (`κ < 1/252`); both were padded and are now `K^41` and
`K^25`.

**Additional limits in the budget module.** With `R = polynomialRoot` and `κ = 1/R`, the three budget inequalities give these exact integer cutoffs.

| Budget lemma | Inequality | Smallest integer `R` |
|---|---|---:|
| `volumeExponent_le` | `2κ + 2/100000 ≤ 1/100` | 201 |
| `capExponent_le` | `2κ + 1/60000 + 1/120000 ≤ 1/100` | 201 |
| `unpaired_budget` | `78κ + 56/33000 + 46/100000 + 1/1024 ≤ 2/5` | 197 |

Root 201 gives the power saving `3/201 = 1/67`. The previous saving was
`3/211`, so the ratio of the new half-width to the previous one is
`d^(−10/14137)`. At root 200, the unrounded
volume already has exponent `2κ = 1/100`, leaving no room for the growing logarithmic
factors in the volume and collision cost bounds. There is a separate obstruction at
the same root in the vertical proof. Its inverse pin estimate absorbs a constant
multiple of `d^(−1/50)` into `K⁻⁴` and uses the strict inequality `4κ < 1/50`.
[Volume and cost inequalities](../../quantitative/polynomial.lean) ·
[Inverse pin estimate](../../proof/polynomial/vertical/coefficient_threshold.lean)

The local count for the short unpaired diagrams fits in `d^(2/5)` at root 201.
Their contribution is a subset of the terms in the full absolute fourth moment,
which is at most `2 d^(−1/4)` per location. This also controls the error from
removing these diagrams. [Native fourth moment and filtered error](../../graph/polynomial/horizontal/unpaired.lean)

## Seed and scalar estimates

The affine seed has radius `O(d^(−1/60))`. At moment order `2q=80`,
the radial Markov estimate costs `d^(−39/10+80/60) = d^(−77/30)`.
Since `77/30 > 2`, constants fit inside the `d⁻²` failure allowance.
The seed collision has decay `O(d^(−1/2+η))` for any fixed positive `η`.
[Radial estimate](../../proof/seed/tracefree_lift.lean) · [Seed assembly](../../proof/polynomial/seed.lean)

The projected identity has radius `O(d^(−a))` for `0 < a < 7/32`.
Taking `a = 21/100` leaves failure probability of order `d^(−7/25)` in
the sixteenth-moment estimate for the ridge residual. The direct source mean
is at most `80 d^(1/6) K^4 (T+2)^4` at the rounded logarithmic horizon.
Using `(T+2)^4 ≤ d^(1/10000)` eventually gives a direct scalar radius of
order `K^4 d^(−1297/30000)`.
[Projected identity](../../proof/polynomial/vertical/initial_hilbert.lean) ·
[Direct scalar](../../proof/polynomial/vertical/scalar/endpoint.lean)

## Working on it

See [`AGENTS.md`](../../AGENTS.md) for the build and check loop. A change to `polynomial_parameters` rebuilds
nearly everything under `proof/polynomial/`, so test a new value with `try_exponent.py` first, and use
`check_file.py` on the leaves while iterating on one estimate.
