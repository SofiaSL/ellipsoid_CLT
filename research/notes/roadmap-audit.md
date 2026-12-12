# Audit of the roadmap

The certified window has half-width `d^(2−1/67)`. The separate
roadmap studies the conjectural half-width `d^(3/2+ε)` using degree
`K = ⌈d^(1/6−ε/3)⌉`. Its final theorems still depend on open estimates.
[Critical-window scaffold and current proof tasks](critical-window.md) · [Certified exponent budget](exponent-budget.md)

## The first collision level

At `ε = 1/8` the degree exponent is `1/8`. The former B1 moment bound at
`p = 4` would give a sixteenth trace moment of order at most
`d^(-1/4) (d^(-11/16))^12 = d^(-17/2)` times a fixed power of `log d`.
For a first-level terminal coefficient at least `1/2`, the fourth trace
moment is at least `1/(16d)`. Applying Cauchy–Schwarz to the trace and then
to the Gaussian integral twice gives a sixteenth moment at least
`1/(16^4 d^7)`. The lower bound eventually exceeds the proposal.
The calibrated primal witness satisfies the coefficient condition eventually.
[First-level moment floor](../../roadmap/critical_backtrack_low.lean)

The old per-level Markov and union-bound lemmas now take
`CollisionMomentBudget` as an explicit hypothesis. The primal and dual
constructions use `calibrated_horizontal_control`. It combines a coarse
spectral escape estimate with the exact split of each witness's activation
error into the propagated first collision and the signed higher-level sum.
The probabilistic cancellation in the higher-level sum remains open.
[Horizontal control](../../roadmap/near_optimal_window.lean)

## Estimates

These size checks record the limitations of the earlier bounds. The current
handoff identifies the estimates consumed by the endpoint. [Proof tasks](critical-window.md)

| statement | claim | existing tool | heuristic check |
|---|---|---|---|
| `backtrack_correction_near_optimal` (per-level route) | `‖A_s‖ ≤ K^(−4−6ε)/4` at all `J` levels | second moment, `K^24/d` (`κ<1/27`) | consistent with `K^(2−1/κ)`; the old radius `K⁻⁵` was **not** for `ε<1/14` (fixed). Needs an operator-norm (high-moment) argument. |
| `seed_collision_response_log_cap_rate` | `d^(−(1/2−η))` | `d^(−1/2+η)` (proved) | cap is `T = 1280 log d`, so finite-size terms are `log²/d`; consistent. |
| `seed_projected_diagonal_sharp` | `d^(−(1/2−η))` | `d^(−1/56)` (`diagonal_correction_of_estimates_at_rate`) | the loss comes from `d^(1/8)·d^(6/7)/d`; the trace multiplier alone costs at most `C d^(−7/8)` before multiplying by the identity lift; consistent. |
| `projection_gap_near_optimal` | projection radius `o(K⁻³)` | `identity_fifth_probability` already gives `O(d^(−1/5))` | Proved by the all-order ridge and clipped-path estimates below. |
| `dual_empirical_energies_near_optimal` (E4) | energies of `W, H, ⟨W,H⟩` within `o(K⁻³)·d` | `horizontalGramRadius = 32(12K+3)·K^(3/4)·r`: needs `K^(−2.25−6ε) = o(K⁻³)`, **false** | the crude envelope `K^(3/4)` (Markov + union bound over `K` levels) is what fails; with true `O(1)` energy the radius is `K·K^(−4−6ε) = K^(−3−6ε)`. Consistent only with a concentration bound for Frobenius energies. |
| `vertical_reduction_near_optimal` | extra radius `ρ = o(K⁻³)` | `K^19/d`, `K^10/d` (`κ<1/22`, `1/13`) | finite-size terms `K^(−4−12ε/(1−2ε))`, below the `K⁻⁴` radius used; consistent. |
| `vertical_near_optimal` (C2) | trace-free remainder `o(K⁻³)` | The production bounds used `K³·‖Π^⊥I‖`. | The feedback now grows by at most $d^{\varepsilon/4}$ with high probability. The remaining estimate is the coupled, restored-column collision on the two calibrated families. [Current vertical target](critical-window.md) |

## Resolved while auditing

* `calR_trace_near_optimal` is **proved** from `eventually_trace_calR_bound` (`|Tr calR| ≤ C d^(1/8)`):
  that bound is on the trace itself, and `δ·d ≥ d^(1/2+ε)/8`.
* `dual_trace_near_optimal` is **proved** from E4, via `dualZ_trace_bound_frob`: with `‖H‖_F² ≤ 4d` the trace
  is `≤ 512 √d`, with no factor `K²`.
* The old C1 statement (`traceFree_identity_sharp`) was unreferenced and is removed;
  `projection_gap_near_optimal` is the one projected-identity statement.

## Verified projection estimate

Let `T` be the Gram matrix of the trace-free sample features, `uᵢ = ‖vᵢ‖²`
and `Z` the trace-free lift of `T⁻¹u`. The exact rank-one identity gives
`Π^⊥ I = (I − Z)/(1 + uᵀT⁻¹u/d)`. The Wishart event bounds the inverse
denominator by `4096/d`. At depth `L = ⌈1280 log d⌉`, replacing the inverse
by its MP polynomial costs at most `64/d²` in the centered lift outside
events of vanishing probability. [Rank-one identity](../../roadmap/finite_forcing_energy.lean) ·
[Inverse replacement and probability bound](../../roadmap/angular_projection_gap.lean)

The clipped centered path $X$ satisfies $\mathbb E\operatorname{tr}(X^{2p})\le d(d^{1/2+\xi})^{2p}$ for every fixed positive integer $p$ and $\xi>0$. The proof extrapolates the inverse from positive shifts and uses dimension-uniform normalized trace moments for each shifted ridge residual. Choosing the moment order after the desired tail exponent gives inverse-polynomial failure at radius $d^{1/2+\eta}$ on the spectral gate. The resulting projected-identity radius is $O(d^{-1/2+\eta})$. [Fixed-order moment proof](../../roadmap/angular.lean) · [Tail transfer](../../roadmap/angular_projection_gap.lean) · [Projection rate](../../roadmap/angular_projection_gap.lean)

The earlier identity-level approach also has a completed diagonal step.
`diagonal_length_sharp` gives radius `1024 d^(−1/2+η)` on the specified
windows with failure at most `d⁻²`, by applying the existing diagonal
energy estimate and absorbing the polylogarithmic trace order.
[Diagonal estimate](../../roadmap/projection_gap_reduction.lean)

## Paper cross-reference (canonical version)

The canonical text ([STOC 2027 #193](https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/193.pdf), November 3, 2026) contains the `Π^⊥I` bound as
Corollary B.4 (via Lemma 5.11, eq. (18), Lemma 4.3), but at the scale `o(δ)`, `δ = D^(−1/2)`,
`D = (loglog d)^a`. Reading of the proof (full notes in [Notes on the projection gap](projection-gap-attempt.md)):

* The `√d` size of `Off(Y)` is sharp and the diagonal part is already `≤ √d`.
* The truncation tail `(D+1)ϑ^D` is polynomial only for `D ≍ log d`, where `[Cqk]^(Ck)` in eq. (18) is `d^(Θ(loglog d))`.
* For constant `D` the paper's bound gives `√d·polylog`, so `identity_levels_sharp` at fixed depth is paper content; the tail is the obstruction.
* A logarithmic-depth block estimate for the trace-free Gram lift is a possible route within the original graph expansion. The all-order ridge proof above gives an independent route.

## Files of `EllipsoidFittingRoadmap`

Build with `lake build EllipsoidFittingRoadmap`. The default build and axiom audit cover the certified theorems separately.

| File | Content |
|---|---|
| `roadmap/critical_window_tasks.lean` | both unit-prefactor probability limits for every positive ε and their conditional assembly |
| `roadmap/critical_chain_orthogonality.lean` | scalar collision and Gram identities for the upper energy estimates, with a clipped-moment tail bound |
| `roadmap/critical_remainder_first_centering.lean` | logarithmic bound for the signed first-collision polynomial on the enlarged edge |
| `roadmap/near_optimal_window.lean` | horizontal, seed, vertical and dual estimates and their certificate assembly |
| `roadmap/gaussian_rotation.lean` | Gaussian concentration toolbox, `wishart_edge` |
| `roadmap/schatten_minkowski.lean` | exact Woodbury form of `ΠI` and `Π^⊥I` |
| `roadmap/projection_gap_reduction.lean` | reduction of `Π^⊥I` to the identity lift; proved diagonal length; open identity-level estimate |
| `roadmap/identity_levels_low.lean` | sharp levels 0 and 1 (`level_one_sharp`) |
| `roadmap/level_two_backtracking.lean` | exact level-2 backtracking and collision splits |
| `roadmap/finite_forcing_energy.lean` | exact trace-free Gram response and its scalar denominator |
| `roadmap/angular_projection_gap.lean` | proved clipped path moments and fixed-order tail transfer |
| `roadmap/angular_projection_gap.lean` | projection gap from the path estimate |
| `roadmap/critical_backtrack_low.lean` | first-level high-moment obstruction |
| `roadmap/restored_column_rate.lean` | local seed, scalar, and profile targets for the intermediate saving `3/239` |

The narrative is in [Notes on the projection gap](projection-gap-attempt.md).
