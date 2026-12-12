# Notes on the projection gap

The experiments below studied the projection of $I$ perpendicular to the span of the Gaussian sample outer products. The target rate is now proved. For every fixed $\eta>0$, $\lVert\Pi^\perp I\rVert_{\mathrm{op}}=O(d^{-1/2+\eta})$ with probability tending to one on the admissible sample schedules. The proof uses ridge extrapolation and moments of every fixed order. [Projection theorem](../../roadmap/angular_projection_gap.lean) · [Proof audit](roadmap-audit.md#verified-projection-estimate)

## Experiment (`scripts/projection_gap_experiment.py`)

`v_r ~ N(0, I/d)`, `m = 0.3 d²`, `M = Π^⊥ I` by least squares in the symmetric basis, 6 samples per `d`:

| d | `‖M‖_op` | `‖M‖_F` | `‖M‖_op·√d` |
|---|---|---|---|
| 8 | 0.862 | 1.24 | 2.44 |
| 16 | 0.614 | 1.16 | 2.46 |
| 32 | 0.436 | 1.15 | 2.47 |
| 56 | 0.338 | 1.18 | 2.53 |

So `‖M‖_op ≈ 2.5/√d` with no visible polylog, and `‖M‖_F ≈ 1.18` is constant. This is the signature of a
GOE-like matrix: with entry scale `σ = ‖M‖_F/√d ≈ 1.18/√d`, the edge is `2σ ≈ 2.4/√d`, matching. For a
fixed `u`: `E uᵀMu ≈ 1.4/d` (`= E‖M‖_F²/d`) and `std(uᵀMu) ≈ 1.7/d`. The claim is therefore true with room
`d^ε`, and the true size is `Θ(d^(−1/2))` (consistent with the proved lower bound `1/(25√d)`).

## Proof plan

1. **Mean.** By rotation invariance `E uᵀMu = E M₁₁ = E tr M / d = E‖M‖_F²/d`, and
   `‖M‖_F² ≤ 4096` on the Wishart event (`frob_projected_identity_le_wishartStatistic`, already proved).
2. **Concentration for a fixed `u`.** `f_u(v) = uᵀM(v)u = ⟨N, M⟩` with `N = Π^⊥(uuᵀ)`. Differentiating the
   projection gives `∂f_u/∂v_r = −2(c^M_r N v_r + c^N_r M v_r)`, where `c^M = G⁻¹b` are the coefficients of
   `ΠI` (`G_{rs} = (v_r·v_s)²`, `b_r = |v_r|²`). Gaussian Lipschitz concentration with
   `L² = Σ_r‖∂_r f_u‖² ≲ ‖c^M‖²·max‖Nv_r‖² + ‖c^N‖²·max‖Mv_r‖²` needs `L² = O(1/d)`, which gives
   `P(|f_u − E f_u| > t) ≤ exp(−c t² d²)`. This holds if `‖c^M‖ = O(1)`: `G` has a spike `≈ d/4` along the
   all-ones direction (`G ≈ I + 11ᵀ/d`), so `c^M ≈ (4/d)·1` and `‖c^M‖² ≈ m·16/d² ≈ 4`. **The repository only
   has `‖G⁻¹‖ ≤ 100`, which loses this** (it would give `‖c^M‖ ≲ √d`). A bound on `bᵀG⁻²b` is new.
3. **Net.** An `ε`-net of the sphere has `9^d` points, and `‖M‖_op ≤ 2 max_net |uᵀMu|`. With
   `t = C/√d` the tail `exp(−c C² d)` beats `9^d` for large `C`, giving `‖M‖_op ≲ C/√d`.

## What is missing for a Lean proof

* the spiked structure of `G` (step 2), including a good event on which the Lipschitz constant is controlled;
* Gaussian Lipschitz concentration (Tsirelson–Ibragimov–Sudakov), which Mathlib does not have
  (it has sub-Gaussian MGFs for independent sums only), plus an extension from a good event to all of `ℝ^{m×d}`;
* the net argument for the operator norm of a symmetric matrix.

Step 1 and the net argument are routine; steps 2 and the concentration inequality are the work.

## Spiked-Gram bound: reduction and experiment

Goal: `‖c‖ = O(1)` for `c = G⁻¹b`, with `G_{rs} = (v_r·v_s)²` (`m × m`) and `b_r = |v_r|²` (`‖b‖ ≈ d/2`).

**Reduction (rigorous, deterministic).** Put `c₀ = (d/m)·1`. Then `(G c₀)_r = (d/m)·v_rᵀ S v_r` with
`S = Σ_s v_s v_sᵀ`, so with `Δ = S − (m/d)I`:

`G c₀ = b + r`, `r_r = (d/m)·v_rᵀ Δ v_r`.

Since `‖c₀‖² = d²/m ≤ 8`, `spiked_solution_bound` (proved, in the roadmap file) gives
`‖c‖ ≤ ‖c₀‖ + ‖G⁻¹‖·‖r‖`, and `‖G⁻¹‖ ≤ 100` is already in the repository. So it suffices to bound `‖r‖`.

**Bound on `‖r‖` (probabilistic, not in the repository).** `Σ_r (v_rᵀΔv_r)² = ⟨Δ, 𝓕Δ⟩` for the frame operator
`𝓕` of the `v_rv_rᵀ`, whose nonzero spectrum is that of `G`. `G = Go + YYᵀ` where `Go` is the off-diagonal Gram
(`‖Go − (1+γ)I‖ ≤ 2.002√γ`, already a window lemma) and `Y = (v_{ri}²)` is `m × d` (`YᵀY ≈ (m/d²)(J + 2I)`: one
spike `≈ m/d` along `1`, bulk `≈ 1`). Splitting `Δ` into trace part, diagonal part and off-diagonal part gives
`⟨Δ,𝓕Δ⟩ ≲ C‖Δ‖_F² + (tr Δ)²·m/d²`, and `E‖Δ‖_F² = m(1 + 1/d)`. Two new lemmas are needed:
(a) `‖Y x‖² ≤ C|x|²` on `x ⊥ 1` (a Wishart-type bound for the `d × d` matrix `YᵀY`);
(b) `‖Δ‖_F² ≤ d^η·m` with probability `1 − d^(−η)` (Markov; the loss `d^η` is affordable since the target has
slack `d^ε`). **(b) is proved** (below), in a stronger form.

**Experiment (`scripts/spiked_gram_experiment.py`, `m = 0.3d²`):**

| d | `‖c‖` | `‖c₀‖` | `‖r‖` | `‖G⁻¹‖` | `λ₁(G)` | `λ₂(G)` | `‖Δ‖_F²/m` | `Σq²/m` |
|---|---|---|---|---|---|---|---|---|
| 16 | 3.03 | 1.84 | 2.84 | 32.7 | 7.6 | 4.9 | 1.14 | 2.4 |
| 32 | 2.87 | 1.83 | 2.66 | 23.2 | 11.6 | 5.9 | 1.09 | 2.1 |
| 48 | 2.91 | 1.83 | 2.18 | 22.7 | 15.9 | 3.8 | 1.02 | 1.4 |
| 64 | 2.91 | 1.83 | 2.40 | 23.0 | 21.0 | 3.8 | 1.01 | 1.7 |

`‖c‖ ≈ 2.9` is flat in `d` while `‖b‖ ≈ d/2` grows; `λ₁(G) ≈ m/d` is the spike and `λ₂(G) = O(1)` the bulk;
`‖Δ‖_F²/m ≈ 1` and `Σq²/m = O(1)`, as the plan predicts.

## Lemma (b): proved

`Δ = Σ_r v_r v_rᵀ − (m/d)·I = −(m/d)·wishartError v`, where `wishartError v = I − (d/m)·Σ v_r v_rᵀ` is the
existing Wishart error, so `‖Δ‖_F² = (m/d)²·wishartStatistic v` (`frob_wishartDelta`, roadmap file). The repository
already has `E wishartStatistic = (d²+d)/m` and the Chebyshev tail `wishartStatistic_tail_le`
(`P(wishartStatistic > 4096) ≤ 1/(128 d²)` for `m ≥ d²/8`). Hence

`wishartDelta_frob_tail`: for `d²/8 ≤ m ≤ d²`, `P(‖Δ‖_F² > 4096·m) ≤ 1/(128 d²)`.

This is stronger than the plan needed (constant 4096 instead of `d^η`, and failure `O(d⁻²)` instead of `d^(−η)`).
Experiment: `‖Δ‖_F²/m ≈ 1.0`, so the constant is far from sharp. Remaining for the spiked-Gram bound:
lemma (a), `‖Y x‖² ≤ C|x|²` for `x ⊥ 1`.

## Lemma (a): replaced by (a′), proved; the spiked-Gram bound is complete

The operator-norm bound on `Y` for `x ⊥ 1` is not needed. Only the sum of squares of the specific quadratic
forms is. With `ρ_rs = rowInner v r s` (Frobenius inner product of the centered rows
`d·v_r v_rᵀ − I`), `T = Σ_s tr(centeredRow_s)` and `Δ = d⁻¹ Σ_s centeredRow_s`:

* `quadForm_eq`: `v_rᵀΔv_r = d⁻² (Σ_s ρ_rs + T)`.
* `quadSum_le`: `Σ_r (v_rᵀΔv_r)² ≤ 2 d⁻⁴ (Σ_r (Σ_s ρ_rs)² + m T²)`.
* `integral_rowSumSq`: the exact mean of `Σ_r (Σ_s ρ_rs)²`, from the existing four-row collision moments
  `integral_rowInner_mul`; with `rowFourthMoment ≤ 212 d⁴` it is `≤ 226·m·d⁴` for `m ≤ d²`.
* `integral_centeredTraceSum_sq`: `E T² = 2dm`, from `integral_centeredRow_entries_mul`.
* **`quadSum_tail`** (Markov): `P(Σ_r (v_rᵀΔv_r)² > t·m) ≤ 452/t` for `m ≤ d²`.
* **`spiked_gram_bound`** (deterministic): if `‖G⁻¹‖ ≤ 100`, `d²/8 ≤ m` and `quadSum ≤ t·m`, then
  `‖G⁻¹b‖ ≤ 3 + 300√t` for `b_r = |v_r|²`, although `‖b‖ ≈ d/2`. It uses `gram_mulVec_const`
  (`(G·(c·1))_r = c(v_rᵀΔv_r + (m/d)|v_r|²)`).

All are in `roadmap/near_optimal_window.lean`, with no `sorry` and only the standard axioms. With
`t = d^η` and the existing window lemmas (`gramMatrix_inverse_of_offdiag_window`), `‖c^M‖ ≤ 3 + 300 d^(η/2)`
with probability `1 − O(d^(−η)) − O(d⁻²)`. That is step 2's key input; the Lipschitz computation on a good
event, Gaussian concentration, and the net argument (step 3) are still missing.

This worked because the repository already contained the needed Gaussian moment machinery
(`integral_rowInner_mul`, `integral_centeredRow_entries_mul`, `wishartStatistic_tail_le`); each of the
other seven statements needs an estimate the repository does not have.

## Step 2: the Lipschitz computation

**Setup.** `A_r = v_r v_rᵀ`, `G_{rs} = ⟨A_r, A_s⟩ = (v_r·v_s)²`, `Π X = Σ_r (G⁻¹𝒜*X)_r A_r` with
`(𝒜*X)_r = v_rᵀXv_r`. For a unit `u` put `a_r = (u·v_r)²`, `b_r = |v_r|²`, `c^M = G⁻¹b`, `c^N = G⁻¹a`,
`M = Π^⊥I = I − Σ c^M_r A_r`, `N = Π^⊥(uuᵀ) = uuᵀ − Σ c^N_r A_r`. Since `Π^⊥` is a self-adjoint projection,

`f_u(v) := uᵀMu = ⟨uuᵀ, Π^⊥I⟩ = 1 − aᵀG⁻¹b`.

**Gradient (derived by hand, checked numerically).** Perturb `v_r` by `h`. Then `δa_r = 2(u·v_r)(u·h)`,
`δb_r = 2 v_r·h`, `δG_{rs} = 2(v_r·v_s)(v_s·h)` for `s ≠ r` and `δG_{rr} = 4|v_r|²(v_r·h)`, and
`δ(aᵀG⁻¹b) = δaᵀc^M + (c^N)ᵀδb − (c^N)ᵀ δG c^M`. Using `Σ_s c^N_s (v_r·v_s) v_s = (Π uuᵀ) v_r` and
`Σ_s c^M_s (v_r·v_s) v_s = (ΠI) v_r`, the diagonal corrections cancel (`−2 − 2 + 4 = 0`) and

**`∂f_u/∂v_r = −2 ( c^M_r · N v_r + c^N_r · M v_r )`.**

`scripts/projection_gap_lipschitz_experiment.py` checks this against finite differences (error `≈ 10⁻⁸`,
`d = 16..40`). It also gives the size of the Lipschitz constant (`m = 0.3d²`):

| d | `L²·d` | `‖c^M‖` | `‖c^N‖` | `max‖Nv_r‖²·d` | `max‖Mv_r‖²·d` | `‖N‖_op` |
|---|---|---|---|---|---|---|
| 16 | 16.8 | 2.88 | 1.17 | 1.40 | 3.67 | 0.46 |
| 24 | 14.5 | 2.80 | 1.17 | 1.72 | 2.51 | 0.38 |
| 32 | 21.2 | 2.96 | 1.25 | 1.76 | 2.81 | 0.50 |
| 40 | 15.9 | 2.93 | 1.30 | 1.62 | 2.19 | 0.35 |

So `L² = Σ_r‖∂_r f_u‖² ≈ 16/d`, as the plan needs, and the bound
`L² ≤ 8(‖c^M‖²·max‖Nv_r‖² + ‖c^N‖²·max‖Mv_r‖²)` is accurate to a constant. `‖c^M‖ = O(1)` is the spiked-Gram
bound (proved). `‖c^N‖ = O(1)` follows the same way, with `a = (1/d)b + q^X`, `X = uuᵀ − I/d`, and
`‖q^X‖² = Σ_r (v_rᵀXv_r)² = O(1)` by the same first-moment computation.

**Why this does not close.** The two maxima are the problem.
* `max_r ‖Mv_r‖² ≤ 2‖M‖²_op`: this is the quantity being bounded.
* `max_r ‖Nv_r‖²`: `N` has an `O(1)` eigenvalue along `u` (`‖N‖_op ≈ 0.4`, from `⟨N,uuᵀ⟩ = ‖N‖_F² ≈ 1/2`), so
  `‖N‖_op² ≈ 0.2` and the crude bound `‖Nv_r‖² ≤ 2‖N‖_op²` gives `L² = O(1)`, not `O(1/d)`. One needs
  `N = c·uuᵀ + N_bulk` with `‖N_bulk‖_op ≲ d^(−1/2+η)` and `max_r(u·v_r)² ≲ log d / d`. The bound on `N_bulk` is
  an operator-norm bound of the same kind as the one being proved, for `Π^⊥(uuᵀ)` in place of `Π^⊥I`.

With `L² = O(1)` the concentration scale is `d^(−1/2)`, which equals the target, so the net argument gets no
room (it needs tail probability `e^(−Θ(d))` at `t ≈ C/√d`). Closing it needs a bootstrap on a *family*:
bound `sup_{u ⊥ w} |⟨Π^⊥(u wᵀ + w uᵀ)... ⟩|` and `‖M‖_op` simultaneously, each Lipschitz constant being
controlled by the others. I have not worked out that induction, and I do not know that it closes.

**Status.** The gradient formula and the Lipschitz size are established (the first by hand plus a numerical
check, not formalized: differentiating `G⁻¹` and the projection in Lean is a separate piece of work). The plan in
steps 1–3 is incomplete: step 2 needs the family bootstrap above, and Gaussian concentration (not in Mathlib)
is still missing.

## Experiment on the family bootstrap (`scripts/projection_gap_family_experiment.py`)

For each `d`, one sample (`m = 0.3d²`), and four directions `u`: a random unit vector, `e₁`, and the top and
bottom eigenvectors of `M = Π^⊥I` (the adversarial choices, since the sup in `‖M‖_op` is attained there). With
`N = Π^⊥(uuᵀ)`, `c = uᵀNu`, `w = (I − uuᵀ)Nu`, `N_bulk = (I − uuᵀ)N(I − uuᵀ)`:

| d | `‖M‖_op√d` | `c` (range over the 4 `u`) | `‖N_bulk‖_op√d` | `‖w‖√d` | `max_r(u·v_r)²·d/log d` | `max_r‖Nv_r‖²·d` | `‖c^N‖` |
|---|---|---|---|---|---|---|---|
| 16 | 2.26 | 0.36–0.70 | 0.87–1.00 | 0.48–0.72 | 2.0–3.3 | 1.5–3.2 | 1.15–1.43 |
| 32 | 2.82 | 0.35–0.73 | 0.86–1.03 | 0.49–0.68 | 1.4–3.0 | 1.3–2.5 | 1.07–1.47 |
| 64 | 2.66 | 0.34–0.66 | 0.99–1.08 | 0.56–0.71 | 1.7–3.3 | 1.7–3.1 | 1.13–1.38 |

Every structured quantity scales as predicted and is flat in `d`, including for the adversarial `u`:
`N = c·uuᵀ + w uᵀ + u wᵀ + N_bulk` with `c = Θ(1)`, `‖w‖ ≈ 0.6/√d`, `‖N_bulk‖_op ≈ 1.0/√d` (smaller than
`‖M‖_op ≈ 2.5/√d`), and `max_r(u·v_r)² ≈ 2.5 log d/d`. So the inputs to the Lipschitz bound,
`max_r‖Nv_r‖² ≈ (c²(u·v_r)² + …) = O(log d/d)` and `max_r‖Mv_r‖² = O(1/d)`, hold numerically for the worst
`u`, and `L² = O(1/d)` follows. The scaling is therefore consistent with the bootstrap closing.

What a proof would have to establish, simultaneously and uniformly over unit `u`:

* (i) `‖M‖_op ≤ R/√d`;
* (ii) `‖(I − uuᵀ)Π^⊥(uuᵀ)(I − uuᵀ)‖_op ≤ R/√d` and `‖(I − uuᵀ)Π^⊥(uuᵀ)u‖ ≤ R/√d`.

Each is a concentration statement whose Lipschitz constant on the event `{(i),(ii)}` is `≲ R·‖c‖/√d·…`, which
is the self-consistent closure. Nothing here proves it; the experiment only shows it is not contradicted.

## Stopping-time argument: attempted, does not close

**1. The circularity can be removed.** Replace `max_r‖Xv_r‖²` by `Σ_r(c_r)²‖Xv_r‖² ≤ ‖c‖_∞²·tr(X S X) ≤
‖c‖_∞²·‖S‖_op‖X‖_F²` with `S = Σ v_r v_rᵀ` (`‖S‖_op ≈ d/4`, `‖X‖_F ≤ 1` for `X = N_u` and `≤ 64` for `X = M`):

`L_u² ≤ 8‖S‖_op ( ‖c^M‖_∞²·‖N_u‖_F² + ‖c^{N_u}‖_∞²·‖M‖_F² )`.

No operator norm of `M` or `N_bulk` appears, so there is nothing to bootstrap: only the Frobenius norms
(already controlled) and the **sup-norms** of the coefficient vectors `c^M = G⁻¹b` and `c^{N_u} = G⁻¹a_u`. If
both are `≲ polylog/d` then `L_u² ≲ polylog/d`.

**2. The sup-norms are the new problem.** `scripts/projection_gap_supnorm_experiment.py`
(`d = 16..64`, `m = 0.3d²`, directions: top/bottom eigenvectors of `M`, random `u`, `u = v̂_r`, and
`(v̂_r + x)/√2`):

| d | `‖c^M‖_∞·d` | `max_u ‖c^{N_u}‖_∞·d` | true `max_u L²·d` | the bound of (1), `·d` |
|---|---|---|---|---|
| 16 | 16 | 16 | 16 | 2.0·10³ |
| 32 | 17 | 26 | 24 | 4.2·10³ |
| 64 | 16 | 66 | 24 | 2.1·10⁴ |

`‖c^M‖_∞·d` is flat (about 16), so the first term is fine. `‖c^{N_u}‖_∞·d` grows like `d` for the adversarial
`u = v̂_r`: `a_r = |v_r|²`, so `c^N_r ≈ 1` at one coordinate. For a fixed generic `u`, `‖c^{N_u}‖_∞ ≲ polylog/d`
holds with high probability (a Schur-complement / leave-one-out computation would show it), and the true
Lipschitz constant stays `L²·d ≈ 16–30` even for the adversarial `u`; the bound of (1) is loose by two orders
of magnitude.

**3. Why the stopping-time argument does not start.** The net argument applies concentration of `f_u` at
`9^d` points `u`. On the event `𝒢_u` where `L_u` is controlled one uses a Lipschitz extension, but
`P(𝒢_u^c)` is then multiplied by the net size `9^d`. So every "previous stage" event must have probability
`1 − o(9^(−d))`, i.e. **exponentially small failure**. The base events available in the repository
(`wishartStatistic ≤ 4096`, the Gram window, `‖G⁻¹‖ ≤ 100`) fail with probability `Θ(d⁻²)`; the sup-norm bound
for `c^{N_u}` holds uniformly only with polynomial probability. A peeling or stopping-time induction needs an
exponentially strong base case, and I do not have one: for instance `P(‖M‖_F > 64)` is only bounded by a
Chebyshev tail.

**Conclusion.** Neither the family bootstrap nor a stopping time closes the net argument with what is
available. Two routes remain: (a) an exponentially small base event (a concentration inequality for the
Wishart statistic, again requiring Gaussian concentration); (b) avoid the net altogether, e.g. bound
`E tr M^{2p}` for `p ~ log d` by a moment method, or a leave-one-out resolvent argument for `M` entrywise.
I have not attempted either.

## Gaussian Lipschitz concentration (done)

`roadmap/gaussian_rotation.lean` (sorry-free, in `EllipsoidFittingRoadmap`) proves Maurey–Pisier
concentration from Mathlib's `stdGaussian_map`:

`gaussian_lipschitz_tail`: for `f` C¹ on `ℝⁿ` with `|Df(z)v| ≤ L‖v‖₂` and `ε ≥ 0`,
`γⁿ{f − E f ≥ ε} ≤ exp(−2ε²/(π²L²))`.

Chain: `rotPair_measurePreserving` → `interpolation_identity` → `jensen_interval` → `inner_bound`
(`integral_exp_clm`) → `mgf_pair_bound` (Fubini in θ) → `mgf_centered` → `gaussian_tail_chernoff`.
Not yet done: the ε-net/bootstrap for the projection gap on top of it, which also needs C¹ (not just
Lipschitz) test functions, i.e. smoothing the sup over the net, and the Wishart-statistic base event.

### Maximum over a finite family (done)

`gaussian_max_tail`: for finitely many C¹ functions `g_k` with a *global* bound `|Dg_k(z)v| ≤ L‖v‖₂`
and `ε ≥ 0`, `δ > 0`: `γⁿ{max_k g_k ≥ E max + ε + δ} ≤ exp(−2ε²/(π²L²))`. Proof: the smooth maximum
`softmax β g = (1/β) log Σ exp(β g_k)` is C¹ with the same gradient bound (`softmax_grad_bound`),
`max ≤ softmax ≤ max + log N/β`, then `gaussian_lipschitz_tail`. This handles the net sup without any
mollification. What it does **not** give: the projection-gap test functions `f_u` have gradient
`−2(c^M_r N v_r + c^N_r M v_r)` that is not globally bounded (polynomial in `‖v_r‖`), so `L` is only
available on a good event. That is the same obstruction as in the stopping-time attempt; a concentration
theorem for functions Lipschitz only on a convex good set (or a truncated surrogate with a global bound)
is the next missing piece.

### Local Lipschitz bound (done)

`gaussian_tail_local`: there is a universal `C ≥ 1` such that for any C¹ `f` on `ℝⁿ` with
`|Df(z)v| ≤ L‖v‖` only for `‖z‖ ≤ 2R`, some `m` has
`γⁿ{f − m ≥ ε} ≤ exp(−2ε²/(π²(CL)²)) + γⁿ{‖x‖ > R}`.
Proof: compose `f` with the smooth radial retraction `z ↦ b(‖z‖²/R²) z` (`retract`, `b` a Mathlib
`ContDiffBump`), whose derivative has norm ≤ `1 + 6C₀` (`enorm_retract_fderiv_le`), apply
`gaussian_lipschitz_tail`, and split on `{‖x‖ ≤ R}` where the retraction is the identity. The mean `m`
is that of the truncation, not of `f`.

Still missing for the projection gap: (1) the Gaussian norm tail `γⁿ{‖x‖ > R}` (also from
`gaussian_lipschitz_tail` applied to a smooth surrogate of the norm), (2) the max version of the local
statement, (3) rescaling `N(0,1)` to the `N(0,I/d)` samples, (4) comparing `m` with `E f`, (5) the
gradient bound for `f_u` on a ball and the net/bootstrap itself.

### Gaussian norm tail (done)

`gaussian_norm_tail`: `γⁿ{‖x‖ > R} ≤ (√2)ⁿ e^(−R²/4)`, by Chernoff with `E exp(Σx²/4) = (√2)ⁿ`
(`integral_exp_quarter`, `mgf_sqn_quarter`). Combined with `gaussian_tail_local` the failure term is
exponentially small once `R² ≫ n`. For `m` samples in `ℝᵈ` (`n = md`), `R ≈ 3√(md)` already makes it
`≤ e^(−md/…)`; the gradient bound for `f_u` must then hold on `‖x‖ ≤ 6√(md)` in the standard scaling.

### Maximum with a local Lipschitz bound (done)

`gaussian_max_tail_local`: universal `C ≥ 1`; for finitely many C¹ `g_k` with `|Dg_k(z)v| ≤ L‖v‖` on
`‖z‖ ≤ 2R`, there is `m` with `γⁿ{max_k g_k ≥ m + ε + δ} ≤ exp(−2ε²/(π²(CL)²)) + γⁿ{‖x‖ > R}`
(via `exists_retraction`, `gaussian_max_tail`). With `gaussian_norm_tail` this is the whole Gaussian
toolbox the net argument needs, in standard scaling `N(0,1)`.

What is left is no longer Gaussian infrastructure but the problem-specific part:
1. rescale to `N(0,I/d)` samples (`z ↦ z/√d`, `L ↦ L/√d`), `n = m·d ≈ d³/4`;
2. a gradient bound for `f_u = uᵀΠ^⊥I u` on `‖x‖ ≤ 2R`, `R ≈ 3√n`, with `L ≲ d^(−1−…)` so that
   `ε²/L² ≫ d` beats a `e^(O(d))` net;
3. the truncated mean `m` of `max_u f_u` to be `o(K⁻³)`, i.e. the sharp first-moment/spiked-Gram bound.
Items 2 and 3 are where the open mathematics is; `scripts/projection_gap_lipschitz_experiment.py`
suggests `L` is not uniformly small (the `‖c^{N_u}‖_∞` issue), so (2) may need a better argument than a
worst-case gradient bound.

## Uniform sup-norm of `c^{N_u}` (reduction + experiment) — **conclusion below is WRONG, see the correction at the end of this file**

**Reduction (exact).** `c^{N_u}_r = (G⁻¹a_u)_r = uᵀ Q_r u` with `Q_r = Σ_s (G⁻¹)_{rs} v_s v_sᵀ`, so
`sup_{|u|=1} ‖c^{N_u}‖_∞ = max_r ‖Q_r‖_op`. The `u`-dependence disappears: the uniform sup-norm is the largest
operator norm of `m` explicit matrices built from the rows of `G⁻¹`.

`scripts/projection_gap_uniform_supnorm_experiment.py` (`m = 0.2d²`):

| d | `sup_u‖c^{N_u}‖_∞·d` | typical `u` | `‖c^M‖_∞·d` |
|---|---|---|---|
| 12 | 44 | 10.7 | 23.5 |
| 16 | 58 | 3.8 | 15.4 |
| 24 | 96 | 4.6 | 25.3 |
| 32 | 76 | 4.1 | 17.0 |
| 40 | 80 | 4.2 | 21.3 |

So the uniform sup-norm is `≈ 80/d`, about 20× the typical-`u` value but still `O(1/d)` (no visible growth
beyond noise over `d = 16..40`). This is what the earlier stopping-time attempt feared might fail; numerically
it does not. A proof would bound `‖Q_r‖_op` through the spiked structure of `G⁻¹` (`G ≈ (1/d)·1bᵀ-type spike +
bulk`, already proved as `spiked_gram_bound`): `Q_r = (1/m·…)` main term `+ Σ_s (bulk)_{rs} v_s v_sᵀ`, whose
operator norm is a matrix-Chernoff/Bernstein-type quantity for each fixed `r` plus a union bound over `r`.
Not attempted in Lean.

### Leave-one-out form of `Q_r` (exact, checked numerically)

`Q_r` is the dual-basis element of `A_r = v_r v_rᵀ` in `span{A_s}`: `⟨Q_r, A_s⟩ = δ_{rs}`. Hence
`Q_r = ρ_r / ‖ρ_r‖_F²` with `ρ_r = Π_{−r}^⊥ A_r` (the part of `A_r` orthogonal to the span of the other `A_s`), and

`‖Q_r‖_op = ‖ρ_r‖_op / ‖ρ_r‖_F²`   (verified to 10⁻¹⁵ at `d = 16`, `m = 51`).

`Π_{−r}` depends only on the other `m − 1` samples, so it is independent of `v_r`. Therefore the uniform
sup-norm needs two things, each for fixed `r` plus a union bound over `r ≤ m`:
* a lower bound `‖ρ_r‖_F² = dist²(A_r, span{A_s}_{s≠r}) ≥ c > 0` (a quadratic form in `v_r` with an independent
  projection: mean `(codim/dim)·‖v_r‖⁴`, concentration by Hanson–Wright / Gaussian Lipschitz);
* an upper bound `‖ρ_r‖_op = sup_u v_rᵀ(Π_{−r}^⊥ uuᵀ)v_r ≲ C/d`.
The second is again a sup over `u` of quadratic forms in `v_r`, with Hanson–Wright tail only `O(1)` at the
needed scale `t ≈ C/d` (since `‖Π^⊥uuᵀ‖_F ≈ 0.7`), so a plain `e^{O(d)}` net does not close it either; it is the
same obstruction as the original `‖Π^⊥I‖_op` bound, one level down, now with the independence of `v_r` from
`Π_{−r}`. I do not have an argument for it.


## CORRECTION: the uniform sup-norm is `Θ(1)`, not `O(1/d)`

`scripts/projection_gap_loo_experiment.py` (`m = 0.2d²`, `d = 16, 32, 64, 96`):

| d | mean `‖ρ_r‖_F²` | mean `‖ρ_r‖_op·d` | max `‖ρ_r‖_op·d` |
|---|---|---|---|
| 16 | 0.68 | 10.8 | 18 |
| 32 | 0.64 | 20.1 | 47 |
| 64 | 0.61 | 39.2 | 67 |
| 96 | 0.61 | 58.6 | 106 |

`‖ρ_r‖_op·d` grows linearly in `d`, i.e. `‖ρ_r‖_op ≈ 0.6` is constant (`ρ_r = A_r − P_{−r}A_r` keeps an
`O(1)` component along `v_r v_rᵀ` itself), and `‖ρ_r‖_F² ≈ 0.6`. Hence `‖Q_r‖_op = ‖ρ_r‖_op/‖ρ_r‖_F² ≈ 1`, so
`sup_u‖c^{N_u}‖_∞ = max_r‖Q_r‖_op = Θ(1)`. The table two sections up (`sup·d ≈ 80`) was read wrongly by me as
"flat in `d`, so `≈ 80/d`": its `d` range (12–40) was too short and noisy to tell `Θ(1)` (`sup ≈ 2–4`) from
`1/d`; the larger `d` here settles it. (The typical-`u` value `≈ 4/d` is right; the sup is attained at `u ≈ v_r`.)

**Consequence.** The worst-`u` gradient bound `L_u² ≲ ‖S‖_op(‖c^M‖²_∞‖N_u‖²_F + ‖c^{N_u}‖²_∞‖M‖²_F)` is
`Θ(d)·Θ(1)`, not `polylog/d`: **a uniform worst-case Lipschitz constant over `u` does not exist**, so the
`e^{O(d)}`-net argument via `gaussian_max_tail_local` cannot give `‖Π^⊥I‖_op ≲ d^(−1/2)`. Any proof must use the
good-event structure (the large `c^{N_u}_r` occur only for `u` near some `v_r`, where `N_u` is also different),
or a different method altogether. I withdraw the earlier suggestion that the uniform sup-norm bound was the
well-defined next target.

## Paper attempt at the trace-moment route (no proof; records what the algebra gives)

Let `S = Σ_r A_r`, `Δ = S − (m/d)I`. Since `S ∈ range Π`, `I = (d/m)(S − Δ)` gives the **exact identity**

`M = Π^⊥I = −(d/m) Π^⊥Δ`, so `‖M‖_op ≤ (d/m)(‖Δ‖_op + ‖ΠΔ‖_op)`.

* `‖Δ‖_op ≲ √d` is the Wishart edge `(m/d)(2√(d/m) + d/m) ≈ √d`, and *is* provable by the tools now in
  `gaussian_rotation.lean`: for fixed unit `u`, `uᵀΔu = Σ_r((u·v_r)² − 1/d)` is a centered sum of `m` terms
  of variance `2/d²`, a Lipschitz function on the ball with tail `exp(−c·d)` at `t ≈ C√d`, matching an `e^{O(d)}`
  net. **Correction:** the Lipschitz route does NOT work here: with `x = √d·v ∈ ℝ^{md}`,
  `uᵀΔu = (1/d)Σ_r((u·x_r)² − 1)` has `‖∇‖² = (4/d²)‖Xu‖²`, and on a Euclidean ball `‖x‖ ≤ R ≈ 3√(md)` the only
  bound is `‖Xu‖² ≤ R²`, giving `t ≈ √m ≈ d/2` instead of `√d` (the true `‖Xu‖² ≈ m` needs the operator-norm
  bound being proved). The right tool is the exact one-dimensional MGF `E e^{λ(g²−1)} = e^{−λ}/√(1−2λ)`
  (Chernoff/Bernstein for a fixed `u`) plus a sphere net; Mathlib has no net-cardinality lemma for spheres.
  (Not formalized.)
  This already gives `(d/m)‖Δ‖_op ≲ 4/√d`.
* The whole difficulty is `‖ΠΔ‖_op`, which must also be `≲ √d·polylog`. Here `ΠΔ = Σ c'_r A_r`,
  `c' = G⁻¹𝒜Δ`, `‖𝒜Δ‖₂ ≈ d/4`, `‖G⁻¹‖ = O(1)`, and `‖ΠΔ‖_F ≤ ‖Δ‖_F ≈ d/2`. Cauchy–Schwarz gives
  `‖ΠΔ‖_op = sup_u ⟨𝒜Δ, c^{N_u}⟩ ≤ ‖𝒜Δ‖₂‖c^{N_u}‖₂ = O(d)`, which loses exactly `√d`; the needed
  cancellation between `𝒜Δ` and `c^{N_u}` is the delocalization of the spectrum of `ΠΔ`.
* Expanding that inner product with `G1 − (m/d)b = 𝒜Δ` returns `uᵀ(S − (m/d)I)u + (m/d)uᵀMu`, i.e. the
  identity above: the moment route needs `E tr (Π^⊥Δ)^{2p}` with `Π^⊥` a *random* projection that depends on
  all `v_r`, and I found no decoupling that makes this a graph-matrix sum. This is the same structure as the
  paper's dual-certificate analysis, and the `d^{3/2+ε}` statement is open there.

Conclusion: the first half (`Δ`) is routine and formalizable; the second half (`ΠΔ`) is the open problem.

### Wishart edge: fixed-direction chi-square tails (done), net and assembly (not done)

`roadmap/gaussian_rotation.lean` now has, sorry-free:
* `integral_exp_sq`: `E exp(c g²) = (1 − 2c)^(−1/2)` for `c < 1/2`;
* `mgf_chi_centered`, `mgf_chi_centered_neg`: `E exp(±l(g²−1)) ≤ exp(4l²)` (`0 ≤ l ≤ 1/4`) and `≤ exp(2l²)` (`l ≥ 0`);
* `chi_sum_upper_tail`: for `m` iid standard normals, `P(Σ(g_i²−1) ≥ t) ≤ exp(−t²/(16m))` for `0 ≤ t ≤ 2m`;
* `chi_sum_lower_tail`: `P(Σ(g_i²−1) ≤ −t) ≤ exp(−t²/(8m))`.

For a fixed direction `w`, `(w·x_r)_r` are iid `N(0,‖w‖²)`, so `wᵀΔw·d` has exactly this tail. Missing for
`‖Δ‖_op ≲ √(d log d)`: (a) the law of `w·x_r` under the sample measure (rotation invariance of the product
Gaussian), (b) a net of the ball. Mathlib has no net-cardinality lemma, but a coordinate grid with mesh
`1/(4√d)` has `(8√d+1)^d` points, losing only a `log d` factor; (c) the deterministic lemma
`sup_{‖u‖=1}|uᵀAu| ≤ 2 max_{g∈grid}|gᵀAg|` for symmetric `A`; (d) the union bound.
This gives only the `Δ` half of `M = −(d/m)Π^⊥Δ`; the `ΠΔ` half is still open.

### Wishart edge (done: `wishart_edge`)

Sorry-free in `roadmap/gaussian_rotation.lean`. For `m` independent standard Gaussian rows `x_r ∈ ℝᵈ`,
`0 ≤ t ≤ 2m`:

`P(∃ unit u, |Σ_r((u·x_r)² − 1)| > 4t) ≤ (2⌈2√d⌉+1)^d · 2·exp(−t²/(16m))`.

Pieces: `chi_sum_upper_tail`/`chi_sum_lower_tail` (chi-square tails), `gammaN_map_dot` and `rowMeasure_transfer`
(law of `w·x_r`, rescaling to standard normals), `rowStat_tail` (fixed direction), `gridSet`/
`exists_grid_near_enorm` (coordinate grid of mesh `1/⌈2√d⌉`, a `1/4`-net), `grid_to_sphere` (deterministic:
quadratic form on the sphere ≤ `b/(1−2η−η²)` from a net; compactness + polarization), `rowStat_eq_qf`, union bound.

With `t² = 16m(d·log(2⌈2√d⌉+1) + log(2/δ))`: `4t ≈ 16√(m d log d)`. In the problem's scaling (`v = x/√d`,
`m ≈ d²/4`) this is `‖Δ‖_op ≲ 8√(d log d)` and `(d/m)‖Δ‖_op ≲ 32√(log d / d)`: the `Δ` half of
`M = −(d/m)Π^⊥Δ` is proved up to the translation to `gaussianSample d m` (rows `N(0, I/d)`), which is a
rescaling of `rowMeasure`. The `ΠΔ` half is still open.

## Woodbury reduction of `Π^⊥I` (done: `roadmap/schatten_minkowski.lean`)

Sorry-free, built on `graph/gram_positive_rank_one_decomposition.lean` (`A = centeredGram`, `e = 𝟙`, `η = ‖vᵢ‖² − 1`, Woodbury
scalars `r, s, u`, `D = s² − ru`; hypotheses: `A` invertible, `D ≠ 0`):

* `gramMatrix_inv_mulVec_one_add_eta`: `M⁻¹(𝟙 + η) = D⁻¹ (s A⁻¹η − u A⁻¹𝟙)` (`woodburyDual`);
* `projS_one_eq_woodbury`: `ΠI = 𝓛*[D⁻¹ (s A⁻¹η − u A⁻¹𝟙)]`;
* `woodbury_dots`: `𝟙ᵀA⁻¹𝟙 = dr`, `ηᵀA⁻¹𝟙 = 𝟙ᵀA⁻¹η = d(s−1)`, `ηᵀA⁻¹η = d(u+1)`;
* `trace_projS_one`, `trace_projPerp_one`, `frobInner_projPerp_one`: `Tr(ΠI) = d(1 + u/D)` and
  **`‖Π^⊥I‖_F² = Tr(Π^⊥I) = −d·u/D`**;
* `projPerp_one_eq_split`: `Π^⊥I = −(u/D)·I + T`, with `T = tracelessPart v = ((D+u)/D) I − 𝓛*[D⁻¹(s A⁻¹η − u A⁻¹𝟙)]`
  and `trace_tracelessPart : Tr T = 0`.

Consequences: the identity part has coefficient `−u/D = ‖Π^⊥I‖_F²/d`, so it is `O(1/d)` as soon as the
Frobenius norm is `O(1)` (the paper's MP appendix bound, in expectation). So
`‖Π^⊥I‖_op ≤ ‖Π^⊥I‖_F²/d + ‖T‖_op`, and **everything is reduced to `‖T‖_op ≲ d^{-1/2}·polylog`**, with
`T` an explicit expression in `𝓛*A⁻¹η`, `𝓛*A⁻¹𝟙` and the scalars. Remaining steps: (i) `|u/D| = ‖Π^⊥I‖_F²/d` with
`‖Π^⊥I‖_F² = O(1)` w.h.p. (the repo only has the radius bound `o(ε)` for the gap; the Frobenius bound is not
formalized); (ii) replace `A⁻¹` by the MP-window polynomial (`graph/mp/*`), making `𝓛*A⁻¹η`, `𝓛*A⁻¹𝟙` graph-matrix
polynomials; (iii) the operator-norm bound `‖T‖_op` for that polynomial, which needs the cancellation-aware
high-moment bound (roadmap B1, `collision_high_moment`) at polynomial degree: the current trace-method bound has
`nonideal ≈ d^(-1/2) exp(O(K⁴)) q²`, too lossy for the `log d`-degree inverse polynomial.

## What the repository already contains (audit, requested before continuing the Woodbury reduction)

* **Exact Woodbury form of the seed.** `graph/gram_positive_rank_one_decomposition.lean`: `calR = 𝓛*M⁻¹η = D⁻¹[(r+s)·𝓛*A⁻¹η − (u+s)·𝓛*A⁻¹𝟙]`
  (`calR_eq_joint_woodbury`), its trace `d(s+u)/D`, and the centered traceless form
  (`calR_centered_eq_joint_woodbury`). `roadmap/schatten_minkowski.lean` (refactored to reuse `woodburyOneVector`, `woodburyEtaVector`, the dot products
  and the lift traces of that file) adds the companion `M⁻¹(𝟙+η)`, `M⁻¹𝟙 = D⁻¹(s a − r b)`, hence `ΠI = calR + 𝓛*M⁻¹𝟙`
  (`projS_one_eq_calR_add`) and `Π^⊥I`, with `a = A⁻¹𝟙`, `b = A⁻¹η`.
* **MP inverse polynomial.** `graph/mp/inverse.lean` (`mpInversePolynomial γ L`, residual bounds),
  `inverse_matrix_transfer.lean` (matrix error on the MP window), `lifted_inverse_eventual.lean`
  (`eventually_mp_lifted_inverse_error_failure_le`: accuracy after the actual constraint lift).
* **Graph (Hermite) expansion.** `graph/mp/graph.lean` (`mpGraphPolynomial`, `mpGraphPartialSum`) and
  `graph/compressed/mp_inverse_identity.lean`: the exact identity between the finite graph sum and the inverse
  polynomial through the offdiagonal feature Gram (`mpGraphPartialSum_actual_compressed_identity`).
* **Comparison with the actual seed.** `graph/compressed/inverse_actual_residual.lean` and
  `proof/polynomial/seed.lean`: `polynomial_seed_error` bounds `seedError v (polynomialDegree d)`, the difference
  between `calR` and its raw MP graph polynomial, by `C d^(-1/80)`, as the sum of the collision response, the projected
  diagonal, the coordinate diagonal and the long-cap inverse error. The rank-one passage from the offdiagonal Gram to
  the full `M` is `GramRankOne.gramMatrix_inverse_of_offdiag_window`.
* **Not present:** a graph-polynomial expansion of `ΠI` / `Π^⊥I` / `𝓛*M⁻¹𝟙` with an operator-norm bound. The
  projection gap is proved by the ridge route (`proof/ridge/*`, `proof/seed/identity_lift.lean`), with radius
  `d^(-1/14)`. The sharp versions of the seed pieces (`seed_collision_response_sharp`, now proved as `seed_collision_response_log_cap_rate`,
  `seed_projected_diagonal_sharp`) are two of the open roadmap statements.

## How much of `Π^⊥I` the existing seed expansion covers (answer: one of two independent combinations)

With `X = 𝓛*A⁻¹𝟙`, `Y = 𝓛*A⁻¹η` (the two lifted inverse terms): `D·calR = (r+s)Y − (u+s)X` (`graph/gram_positive_rank_one_decomposition`) and
`D·ΠI = sY − uX` (`roadmap/schatten_minkowski`). The determinant of this 2×2 system is `D = s² − ru ≠ 0`, so the two
combinations are linearly independent, and inverting gives (Lean: `lift_etaVector_eq`, `lift_oneVector_eq`)

* `𝓛*A⁻¹η = (u+s)·ΠI − u·calR`,
* `𝓛*A⁻¹𝟙 = (r+s)·ΠI − s·calR`,
* `𝓛*M⁻¹𝟙 = ΠI − calR` (the minimal-Frobenius-norm solution of `𝓛Λ = 𝟙`).

Consequences. (1) The repo's seed estimate (`polynomial_seed_error`, radius `d^(−1/80)`, joint Woodbury combination)
controls `calR` only. Writing `Π^⊥I = (I − calR) − 𝓛*M⁻¹𝟙`, the part `I − calR` is covered; the part `𝓛*M⁻¹𝟙 = ΠI − calR`
is not: it needs a second independent expansion (of `ΠI`, equivalently of `X` or `Y` individually, which the seed
proof deliberately keeps together because each is individually large). (2) The `vertical` records of
`OriginalGraphEstimates` expand `corr(H) = (1−γ)⁻¹(γH − ΠH)` only for `H ∈ horizontalSpace` (proper chains of arity
`≥ 2`); `I` is handled as the seed, and the Wishart matrix `Δ = Σ vvᵀ − (m/d)I` through which `Π^⊥I = −(d/m)Π^⊥Δ`
is a degree-one graph matrix, which I did not find among the vertical inputs (this last point is my reading of
`horizontalSpace`, not checked against the arity-one case). (3) So the repository has no graph-polynomial
expansion that determines `Π^⊥I`; the only proof of its smallness is the ridge route (`d^(−1/14)`).

## Reading the paper (arXiv:2608.12415, TeX source) for the graph-matrix decomposition

What the paper's decomposition is (overview.tex §2.3, Ainverse.tex §4):
* `M = A + B`, `A = (1+1/d)I + M_α + M_β + M_D` (`m×m`; `M_α[i,j] = Σ_{a≠b} v_i[a]v_i[b]v_j[a]v_j[b]`,
  `M_β[i,j] = Σ_a (v_i[a]²−1/d)(v_j[a]²−1/d)`, `M_D[i,i] = ‖v_i‖⁴ − 2‖v_i‖²/d − 1`), `B = (1/d)(J + η𝟙ᵀ + 𝟙ηᵀ)`.
* MP polynomials `q_0 = 1`, `q_1 = x−1`, `q_{t+1} = (x−(1+γ))q_t − γ q_{t−1}`; `1/x = (1−γ)⁻¹ Σ (−1)^t q_t(x)`; and
  **`q_t(A) = Σ_{t-fold proper concatenations of α,β} M_τ + o(1)`** (Lemma `mp-polynomial-shape-concatenation`): the
  backtracking intersections (diamond, half-diamond, half-flat) produce exactly the `γ`-terms the recurrence subtracts
  (`M_α² = M_{α∘α} + γI + γM_α`, `M_β² = M_{β∘β} + γM_β`, `M_αM_β = M_{α∘β}`), so only *proper* shapes survive.
* Woodbury scalars (Lemma `hyper-parameter-bounds`): `r = (1+o(1))(m/d)/(1−γ)`, `s = 1+o(1)`, `u = −1+γ+o(1)`.
  Hence `D = s²−ru ≈ m/d` and `‖Π^⊥I‖_F² = −du/D ≈ 2(1−γ)/γ`, matching the numerics.
* vertical.tex: for the corrections of `H_i`, `i ≥ 1`, the Woodbury update is `o(1)` in norm and only `A⁻¹` matters.

What the paper does **not** do: it has no operator-norm bound on `Π^⊥I`. refutation_overview.tex:55 calls it a "negligible
term" with an open `\jnote` (condition "most convenient"), and verification-param.tex:305 only bounds `‖Π^⊥I‖_F²`.
(The repo's [Remarks on the paper](paper-notes.md) §1.1 says the same.) So the sharp bound is not in the paper to be copied; it has to be
derived from the paper's tools.

Derived target (from `projection_woodbury.lean` + the scalar asymptotics). With `D⁻¹s ≈ d/m` and `D⁻¹u ≈ −(1−γ)d/m`:
`Π^⊥I = −(u/D) I + T`, `‖(u/D) I‖ = O(1/d)`, `‖D⁻¹ s Y‖ ≲ (d/m)‖Y‖ = O(1/d)` (`Y = (u+s)ΠI − u calR`, `O(1)`), so it
remains to show **`‖X − cI‖_op ≲ d^(1/2+ε')` for `X = 𝓛*A⁻¹𝟙` and the scalar `c = −(D+u)/u`**, where
`X = Σ_i (A⁻¹𝟙)_i v_i v_iᵀ`. Expanding `A⁻¹𝟙 = (1−γ)⁻¹ Σ(−1)^t q_t(A)𝟙` gives graph matrices with a constant (`𝟙`)
attachment at the free square boundary (the paper attaches `η` = degree-2 Hermite edges; `𝟙` = no edge). The slack
needed is only `d^{ε'}` over the Wishart scale `√d`, not `d^(−1/2)` precision, which is within what the polynomial-degree
vertical estimates give. The leading term is `S/(1−γ) = ((m/d)I + Δ)/(1−γ)` with `‖Δ‖ ≲ √(d log d)` (`wishart_edge`).

## Implementation attempt of the graph-matrix route: `roadmap/projection_gap_reduction.lean`

Finding: the 𝟙-attachment is not needed. The repo already has the exact identity (`offdiagInverseProjection_one_eq`) linking
`Y = Π^⊥I` to the *offdiagonal inverse lift of the identity* `P₁ = offdiagInverseProjection v 1`, and the MP telescoping
identity (`mpGraphPartialSum_actual_compressed_identity`) holds for every `H`, in particular `H = I` (`𝓛I = 𝟙 + η`).
So the identity itself is the attachment. Proved (no `sorry`):

* `offdiag_projPerp_one_eq`: `offdiag Y = −(Tr Y/d)·P₁ − P(diag y)`, `y_i = Y_ii − Tr Y/d`;
* `qfBound_projPerp_one`: `‖P₁‖ ≤ ρ₁`, `‖P(diag y)‖ ≤ ρ₂`, `|y_i| ≤ ρ₃`, `|Tr Y| ≤ T` give
  `‖Π^⊥I‖ ≤ (T/d)(ρ₁+1) + ρ₂ + ρ₃`;
* `identity_lift_telescope`: `P₁ = offdiag[(1−γ)S_L + γ(−1)^L T_{L+1}] − (1−γ)E_L` with the MP graph levels
  `S_L, T_{L+1}` attached to `I` and the compressed inverse error `E_L`;
* `identity_lift_of_levels`: probabilistic transfer, `‖P₁‖ ≤ R + 256/d²` unless the levels exceed `R` or an MP
  window fails or probability `1/(8d²)`: the inverse error for `H = I` is already controlled by the repo
  (`eventually_compressedInversePolynomialError_failure_le`).

Already in the repo and needed: `Tr Y ∈ [1/226, 128]` on the windows (`trace_projPerp_one_bounds`) and
`‖P(diag y)‖ ≤ 19‖y‖₂` (`offdiagInverseProjection_diagonal_qfBound`).

Both estimates now have proofs. For every fixed `η > 0` and every admissible sample schedule:

1. `diagonal_length_sharp_rate` gives `‖y‖₂ ≤ 1024 d^(−1/2+η)` on the two windows with failure probability at most `1/(64d²)`.
2. `seed_identity_lift` combines the projection estimate with this diagonal bound to give `‖P₁‖ ≤ B d^(1/2+η)`. The exact telescope then yields `identity_levels_sharp` for the full signed sum at `L = ⌈1280 log d⌉`, with failure at most `d⁻²` on the windows. The theorem bounds that sum as a whole. The calculations below address individual levels. [Identity lift and MP level sum](../../roadmap/projection_gap_reduction.lean)

## `identity_levels_sharp`, levels 0 and 1 (done): `roadmap/identity_levels_low.lean`

Setup. `S_L = Σ_{l≤L} (−1)^l g_{l+1}(𝓛*_off 𝓛) I` and `T_{L+1} = g_{L+1}(𝓛*_off 𝓛) I` with `g_0 = 1`, `g_1 = X − γ`,
`g_{n+2} = (X−(1+γ)) g_{n+1} − γ g_n`. The `l = 0` summand of `S_L` is `g_1(𝓛*_off 𝓛) I`.

* **Level 0** (`offdiag_level_zero`): `g_0 I = I` has zero off-diagonal part.
* **Level 1** (`offdiag_level_one`): `offdiag g_1(𝓛*_off 𝓛) I = offdiag(Σ ‖vᵢ‖² vᵢvᵢᵀ) = offdiag(S + Σ ηᵢ vᵢvᵢᵀ)`.
  `level_one_sharp`: for `0 < η < 1/2`, eventually in `d`, uniformly in `d²/8 ≤ m ≤ d²/2`,
  `‖offdiag(𝓛*𝓛 I)‖ ≤ 20 d^(1/2+η)` except with probability `d⁻²`.

Proof pieces (all sorry-free): rescaling `gaussianSample d m = (rowMeasure m d).map (x ↦ x/√d)`
(`gaussianSample_apply`); the exact identity `x·(Δ x) = d⁻¹ qf(rowMat X) x` for `Δ = Σ vvᵀ − (m/d)I`
(`wishart_quad_eq`); the Wishart edge in the repo's units (`wishartMat_qfBound`, from `wishart_edge`);
row-norm concentration `|‖v_r‖² − 1| ≤ s/d` for all rows (`rowMeasure_rowNorm_tail`, from the chi-square tails and a
union bound); the deterministic bound `‖offdiag(𝓛*𝓛 I)‖ ≤ 2R + 2ρ(m/d + R)` (`qfBound_level_one`: `offdiag` costs a
factor two, and `‖Σ ηᵢ vᵢvᵢᵀ‖ ≤ ρ‖S‖`); then the asymptotics (`termW_le`, `termR_le`, `level_one_sharp`).

**Level 2 is where the graph-matrix content starts.** `g_2(𝓛*_off 𝓛) I = (𝓛*_off 𝓛)² I − (1+2γ)(𝓛*_off 𝓛) I + γ² I`,
and `(𝓛*_off 𝓛)(W₁) = offdiag Σ_r (v_rᵀ W₁ v_r) v_r v_rᵀ` with `W₁ = offdiag(𝓛*𝓛 I)` the level-one matrix, so the
scalars `v_rᵀ W₁ v_r` are quadratic forms of row `r` in a matrix that itself contains row `r` (its own `α`-self-loop).
Level 1 needed no cancellation, only `‖Δ‖ ≲ √(d log d)`; at level 2 the paper's backtracking identity
`M_α² = M_{α∘α} + γ I + γ M_α` (diamond / half-diamond / half-flat) must be proved for this lifted operator so that
the `γ`-terms cancel against `−(1+2γ)(𝓛*_off 𝓛) I + γ² I`, leaving only the proper `α∘α`-type graph matrices, which are
then bounded by a trace-method norm bound. That is not done.

## Level 2: the backtracking identity for the `𝟙`-terminal (`roadmap/level_two_backtracking.lean`)

Key observation: the repo's one-wrap identity `offdiagLiftConstraint_graph` (`OLC(M_τ) = M_{wrap τ} + wrapCollision τ`) holds
for **every** `FramedShape τ`, not only derivation trees. Splitting `I = 𝟙 + η`, the `η`-part is the repo's `leaf`
(the seed machinery), and the `𝟙`-part is the new terminal `pureShape` (one square, edges to the two boundary circles),
`M_pure = offdiag(Σ_a v_a v_aᵀ)` (`pure_matrix_eq`). So the exact stem telescoping (`stem_sum_residual`) is already
available for the `𝟙`-terminal; only the *evaluation of the collision terms* is new.

Proved (no `sorry`):
* `level_two_wrap`: `(𝓛*_off 𝓛) M_pure = M_{wrap pure} + wrapCollision pure`;
* `wrapCollision_pure_apply`: entrywise, `Σ_{a,b} Σ_{c : Fin 2 ↪ Fin d} [a=b ∨ i∈c ∨ j∈c] v_a[i]v_a[j]v_a[c₀]v_a[c₁]v_b[c₀]v_b[c₁]`;
* **`wrapCollision_pure_split` / `level_two_backtracking`** (the half-diamond): the full circle overlap `{c₀,c₁} = {i,j}`
  (both orderings) contributes *exactly* `γ_{ij}·M_pure[i,j]` with `γ_{ij} = 2 Σ_a v_a[i]² v_a[j]²` (mean `2m/d² = γ`):
  `(𝓛*_off 𝓛) M_pure = M_{wrap pure} + halfDiamond + collisionRest`;
* `halfDiamond_eq`: `halfDiamond = γ M_pure + (Schur product of M_pure with γ_{ij} − γ)`.

Not done (the analytic content of the cancellation): (a) `‖(γ_{ij} − γ) ∘ M_pure‖` small (`γ_{ij}` concentrates around `γ` entrywise;
the Schur product needs a norm bound, e.g. via the Gram structure `γ_{ij} = 2⟨u_i,u_j⟩`, `u_i = (v_a[i]²)_a`); (b) splitting
`collisionRest` into the square-collision `a = b` part (the paper's diamond, `≈ M_pure + η-terms`, coefficient `1` in
`g₂ = X² − (1+2γ)X + γ²`), the single-circle-overlap part (the other `γ`), and a remainder; (c) trace-method norm bounds for
`M_{wrap pure}` and the remainders; (d) the same for the `η`-leaf part of level 2 (the repo's seed collision response).

### The `collisionRest` split (done): exact decomposition of the level-2 collision matrix of the `𝟙`-terminal

`roadmap/level_two_backtracking.lean`, sorry-free (`level_two_full_split`): for `i ≠ j`,

`(𝓛*_off 𝓛) M_pure [i,j] = M_{wrap pure}[i,j] + γ_{ij}·S_{ij} + squareOnlyRest[i,j] + circleRest[i,j]`

(`S_{ij} = M_pure[i,j] = Σ_a v_a[i]v_a[j]`, `γ_{ij} = 2Σ_a v_a[i]²v_a[j]²`), where, in closed form,
* `squareOnlyRest = Σ_a v_a[i]v_a[j]·Σ_{x≠y, x,y∉{i,j}} v_a[x]²v_a[y]²` (`squareOnlyRest_eq`): both sample labels coincide (the
  paper's diamond); leading coefficient `1` on `S_{ij}`, since `Σ_{x≠y} v_a[x]²v_a[y]² = ‖v_a‖⁴ − Σ v_a[x]⁴ ≈ 1`;
* `circleRest = 2 Σ_{z∉{i,j}} [(Σ_a v_a[i]²v_a[j]v_a[z])·S_{iz} + (Σ_a v_a[i]v_a[j]²v_a[z])·S_{jz}]` (`circleRest_eq`): the
  circle pair touches `{i,j}` in exactly one place (four patterns `(i,z),(z,i),(j,z),(z,j)`, `z∉{i,j}`).
Supporting exact lemmas: `sum_embedding_two` (embeddings `Fin 2 ↪ Fin d` as ordered pairs), `sum_touchOne`, `collisionRest_pairs`,
`collisionRest_split`.

Orders of magnitude (heuristic, plus `scripts/level_two_collision_experiment.py` at `d = 16, 24, 32`, `m = d²/4`, which is
noisy at these sizes): `γ_{ij}S_{ij} ≈ γ S_off` (fitted coefficient `0.49–0.55` vs `γ = 0.5`); `squareOnlyRest ≈ S_off` (`0.6–0.9`);
`circleRest`: replacing `v_a[i]²` by its mean `1/d` gives `(4/d) Σ_{z∉{i,j}} S_{iz}S_{zj}`, and excluding `z ∈ {i,j}` removes
exactly the large linear term `2(m/d)S_{ij}` of `(S²)_{ij}`, leaving `(4/d)(Δ²)_{ij}`, of operator norm `O(1)`, negligible against
the level scale `√d`. (The fitted coefficient of `circleRest` on `S_off` falls from `0.75` to `0.37`, consistent with `→ 0`.)
So the `𝟙`-sector contributes `1 + γ` times `M_pure` to `(𝓛*_off 𝓛) M_pure`, not `1 + 2γ`: the second `γ` of
`g₂ = X² − (1+2γ)X + γ²` has to come from the `η`-leaf sector (cross terms with `offdiagLift η`), which this file does not treat.
Still open: operator-norm bounds for `M_{wrap pure}`, `(γ_{ij}−γ)∘S`, `squareOnlyRest − S`, `circleRest`, and the leaf sector.

### The `η`-leaf sector of level 2, and what the numerics say about the architecture

**Exact (Lean, `level_two_backtracking.lean`):** `olc_three_way`, valid for *every* symmetric `X` with zero diagonal (so for the
`𝟙`-sector, the `η`-sector and their sum at once): for `c ≠ e`

`(𝓛*_off 𝓛) X [c,e] = γ_{ce} X[c,e] + Single(X)[c,e] + Disjoint(X)[c,e]`,

`Single(X) = Σ_r v_r[c]v_r[e] Σ_{z∉{c,e}} 2(v_r[c]v_r[z]X[c,z] + v_r[e]v_r[z]X[e,z])`, `Disjoint(X) = Σ_r v_r[c]v_r[e] Σ_{x≠y, x,y∉{c,e}} v_r[x]v_r[y]X[x,y]`.
`level_two_of_level_one` instantiates it at `X = W₁ = (𝓛*_off 𝓛) I`. This replaces the per-shape collision bookkeeping:
the `η`-leaf is not treated separately because `W₁ = M_pure + offdiagLift η` is handled as one matrix, and the shape-level
collisions (the leaf's own interior circle, its square) live inside `Disjoint(W₁)` and `W₁` itself.

**Numerics** (`scripts/level_two_threeway_experiment.py`, `m = d²/4`, `d = 40…110`):
`Half = γ_{ce}W₁ ≈ γ W₁` (`‖Half‖ ≈ γ‖W₁‖`); `‖Single‖ ≈ 5` bounded (`≈ (4/d)‖Δ‖²`); `Disjoint ≈ 0.93 S + 3.2 L_η + proper`,
with a proper remainder of norm `≈ 0.7‖W₁‖ ≈ √γ ‖W₁‖` (`7.7` at `d = 110`, `‖W₁‖ = 11.4`). (`S = offdiag Σ v vᵀ`, `L_η = offdiag Σ η v vᵀ`.)
(`scripts/level_two_cancellation_experiment.py`: the same bookkeeping against the proper wrap matrices
`M_{wrap pure}`, `M_{wrap leaf}`: `off(W₂) − P ≈ 1.55 S + 4.2 L_η`, `‖M_{wrap pure}‖ ≈ 0.75√d`.)

**Diagnostic, important.** The `S`-coefficient of `(𝓛*_off 𝓛)² I` is `1 + γ` (half-diamond `γ` + square collision `1`), while
`g₂(x) = x² − (1+2γ)x + γ²` subtracts `(1+2γ)`. The `η`-sector does **not** supply the missing `γ` (`E = OLC(L_η) ≈ 0.04 S + 1.8 L_η`,
the `S`-coefficient `→ 0` with `d`). Hence `offdiag g₂(𝓛*_off 𝓛) I ≈ proper − γ S + (≈2) L_η + O(1)`: a persistent `−γ S` of size
`γ‖S‖` that is not a proper graph matrix. So the levels `g_l(𝓛*_off 𝓛) I` of the identity attachment are **not** levelwise sums of
proper graph matrices, and the architecture "bound each level by the trace method" cannot work as stated for the `𝟙`-direction
(`S` is the image of `𝟙`, which is exactly the spike the paper moves into the rank-2 Woodbury term `B` and never expands). The sum
`Σ(−1)^l g_{l+1}` can still be `O(√d)` (numerically `‖P₁‖ ≈ 1.5√d`), because on the `S`-sector `𝓛*_off 𝓛` acts with eigenvalue
`≈ 1+γ`, inside the MP window, where the polynomial sums to `1/x`. A correct route must treat the `𝟙` sector by Woodbury
(`projection_woodbury.lean`: `X = 𝓛*A⁻¹𝟙`, `Y = 𝓛*A⁻¹η` with the *centered* Gram `A`) and expand only the centered `A⁻¹`,
or else sum the `S`-sector exactly. `scripts/identity_lift_linf_experiment.py` also rules out an `ℓ∞` shortcut
(`‖G_off⁻¹(𝟙+η) − c𝟙‖_∞ ≈ 8`, not small).

## How the paper treats the `𝟙` direction (TeX source, arXiv:2608.12415)

* It never attaches `𝟙` or `I`. The base object is the seed `Q_0 = −C_F·Proper(𝓡)`, `𝓡 = 𝓛*M⁻¹η`, `η = 𝓛(I) − 𝟙`
  (iterative_graph.tex:40–50): only the `h₂`-gadget `η` is attached to `A⁻¹`-paths. The identity enters the witnesses as `I`
  itself, and `𝓛(I − 𝓡) = 𝟙` holds by construction.
* Qapprox.tex ("Analysis of Base Matrix"): by HKPX23 prop. 4.1, `M⁻¹η = ((r+s)/(s²−ru))·A⁻¹η − ((u+s)/(s²−ru))·A⁻¹𝟙` (the repo's
  `calR_eq_joint_woodbury`). "The key is to observe that the second term is an `o_d(1)` error term", while the first is
  decomposed into proper backbone-dangling shapes. The coefficient of the `𝟙`-term is `(u+s)/D ≈ γ d/m ≈ 2/d`.
* The first term: `A⁻¹ = (1−γ)⁻¹ Σ(−1)^t q_t(A)`, `q_t(A) = Σ proper t-fold α/β concatenations + o(1)` (backtracking
  intersections give the `γ`-terms), attached to the backbone square with `η` at the bottom; "well-behaved" intersections
  (those where the `h₂` edge of the `A⁻¹`-path and of `η` share the end square) are linearized into proper shapes; the final
  coefficient of the length-`t` shape is `(1−2γ+γ²)/(1−γ)·(−1)^t·(1/(1−γ)) = (−1)^t`, giving `Var(Q_0) = C_F² γ/(1−γ)`.
* vertical.tex: for deviations at levels `i ≥ 1` the Woodbury update is `o_d(1)` and is ignored; its commented-out text says the
  `Q_0` case "warrants extra care because the low-rank component precisely aligns with `η_0`". The corrections are
  `corr(τ) = (1−γ)⁻¹(𝓛*w_τ − γ·M_τ)` with the `−γ·M_τ` kernel term explicit.
* scalar.tex: concentration of `r, s, u` is by closed walks of *floating components* (graph matrices with free square ends);
  there is no norm bound for `𝓛*A⁻¹𝟙` itself, and the diagonal/identity components are trimmed (iterative_graph.tex:9, 40).

So the `−γS` found in level 2 is the `𝟙` direction that the paper avoids by (a) attaching only `η`, (b) discarding the `A⁻¹𝟙` term
because its coefficient is `Θ(1/d)`: it needs only `‖offdiag 𝓛*A⁻¹𝟙‖ = o(d)`. The sharp projection gap needs
`‖offdiag 𝓛*A⁻¹𝟙‖ ≲ d^{1/2+ε}` (coefficient `D⁻¹u ≈ −(1−γ)·4/d` in `T`), i.e. the paper's `o(d)` slack sharpened to `d^{1/2+ε}`.
The repo's quantitative version of the paper's claim is `seed_identity_lift_bound` (`d^{6/7}`, i.e. `d^{−1/7}` after the `2/d`).

## Floating-leaf norm bound: where it stands

The floating-leaf levels are the repo's `stem l pure` matrices (`signedStem v pureShape l`; telescoping `stem_sum_residual` applies to the
`𝟙`-terminal for free). Level 0 is `offdiag S`, bounded by `wishart_edge` (`≲ √(d log d)`). Level 1 is `M_{wrap pure}`; by the exact
split of `level_two_backtracking.lean` it equals `Σ_r q_r v_r v_rᵀ` up to explicit pieces, with the leave-one-out weights
`q_r = v_rᵀ (offdiag Σ_{s≠r} v_s v_sᵀ) v_r` (a Gaussian quadratic form in `v_r` whose matrix is independent of `v_r`, mean `0`,
standard deviation `√2‖offS^{(−r)}‖_F/d ≈ √γ`). Its operator norm is `≈ 0.75√d` numerically.

Why it does not follow from what is available:
* **Frobenius** only gives `‖Σ q_r f_r‖_F ≈ √(γ m) ≈ 0.35 d`, a factor `√d` above the operator norm (the spectrum is delocalized).
* **Gaussian Lipschitz + net** (`gaussian_max_tail_local`): for a deterministic `B` the Lipschitz constant of
  `f_u = Σ_r (v_rᵀBv_r)(u·v_r)²` on the ball is `L ≈ √d`, giving deviations `L√d ≈ d`, again `√d` too large.
* **Matrix Bernstein** would give `√(d log d)` for a *deterministic* `B` (`‖Σ E X_r²‖ ≈ (m/d³)(2‖B‖_F² + 8‖B‖²) ≈ d/8`), but Mathlib has no
  matrix concentration inequality, and `B = offS^{(−r)}` is random (a martingale-type dependence, decoupled only by leave-one-out).
* **Trace method**: `E tr M^{2p}` with `p ~ 1/η` and sharp combinatorial counting gives `d^{1/2+η}`. The repo does this at `p = 8` for
  the ridge residual (`d^(−1/7)`); the sharp version is the roadmap's `collision_high_moment` (B1).
So the floating-leaf bound is exactly B1-type content (high moments of graph matrices with no `K^n` loss), not an easier statement.

## The canonical paper version: Corollary B.4 and Lemma 5.11

The reference text is now the November 3, 2026 version (https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/193.pdf). Its Corollary B.4 is the operator-norm bound on `Π^⊥I`
(it was absent from the earlier version). What it says and how it is proved:

* **Statement.** `Π^⊥I = (I − sR − Y)/(r+s)` with `Y = 𝓛*(A⁻¹𝟙) − (r+s−1)I`; then `‖Π^⊥I‖_sp = O(κ_D) = o(δ)`,
  `κ_D = d^(−1/4) + (D+1)ϑ^D`, `D = (loglog d)^a`, `δ = D^(−1/2)`. This is the exact Woodbury identity proved in
  `roadmap/schatten_minkowski.lean`, with `‖R‖_F² = O(d)`, `r = Θ(d)`, `s = O(1)`.
* **Lemma 5.11.** `‖Y‖_sp ≤ √d [Cq(D+1)]^(C(D+1)) + Cd(D+1)ϑ^D`, `q = ⌈(log d)^4⌉`. Proof: `Tr Y = 0`, `‖Y‖_F² ≤ 𝟙ᵀA⁻¹𝟙 = O(d²)`;
  truncate `A⁻¹` by `p_D(A) = (1−γ)⁻¹ Σ_{t≤D} (−1)^t q_t(A)` with error `τ_D ≤ C(D+1)ϑ^D` (Chebyshev bound on a thickened bulk
  interval, generating function at `z = −1`); expand `𝓛*(P_t(A)𝟙)` in graph matrices; `Off(Y)` by eq. (18); `diag(Y)` by
  `E Y_ii⁴ ≤ C‖Y‖_F⁴/d⁴` and a union bound (`≤ √d`, probability `1−O(1/d)`).
* **Eq. (18).** `E Tr(XXᵀ)^q ≤ d [Cqk]^(Ck) d^((w−e−1)/2·2q)` for injective shapes with connected distinct circle boundaries
  (factor assignment of §4.4: first/last appearance cost `√weight`, middle appearance `2q|V|`, Hermite edges `1/√d`, `2q/√d`).
  For a lifted path with `a` α- and `b` β-gadgets: `w = 4a+3b+4`, `e = 4a+4b+2`, `(w−e−1)/2 = (1−b)/2 ≤ 1/2`, so each term is `≲ √d`.
  This matches the `0.75√d` numerics for level 1. One case (both anchors contracting with the circles of the first α-gadget)
  is dismissed as "exactly offsetting"; that is the backtracking collision of `level_two_backtracking`.
* **Why it stops at `o(δ)`.** The tail `(D+1)ϑ^D` is polynomial in `d` only for `D ≍ log d` (`ϑ → √γ`); at fixed `D` it is a constant.
  At `D ≍ log d` and `k ≍ D`, `[Cqk]^(Ck) = exp(Θ(log d·loglog d))`. Lemma 4.22 (block value `poly(t,q)√γ^(t−1)/√d`, no per-vertex
  loss) is the sharp form but is stated for locally proper concatenations only.
* **Consequences for the roadmap.** (i) For constant depth `D` the paper gives `√d·polylog`, so `identity_levels_sharp` at fixed depth is
  paper content, at the price of the general injective-shape trace bound. (ii) Extending this particular graph count to `D ≍ log d` would require an improved estimate for the lifted path. The ridge-moment argument gives an independent proof of `projection_gap_near_optimal`. (iii) The paper treats `A⁻¹𝟙` directly (the `𝟙`-terminal
  lift), not by dropping it, so the floating-leaf shapes analyzed above are inside Lemma 5.11.
* **Unchecked.** Whether the `C√m·poly(t,q)/√d` cost of replacing `q_t(A)` by `P_t(A)` stays `d^(o(1))` at `t ≍ log d` (Lemma 4.3 is stated for `t ≤ d^δ`
  with an unspecified `poly(d)` error).
