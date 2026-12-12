# Archived Lean assignments for the ellipsoid CLT

**No agent assignments are needed for the CLT.** The [threshold theorem](../../roadmap/ellipsoid_clt.lean)
and [one-leg law](../../roadmap/ellipsoid_clt_proxy.lean) build without any
external proof drafts. The [proof inventory](critical-clt-missing-steps.md)
describes the final argument, including the directional score test.

The eight briefs below remain available for anyone reviewing earlier drafts.
Run `python3 scripts/clt_task.py` to list them. The helper preserves existing
drafts under `.lake/clt_tasks/`. These are optional exercises. The compiled
proofs do not import them.

## cap — Remove the initial cap on a good probe

Module: pilot_law
Read: prefixEnergy InSectionCone projectionEnergy stretchTrace

First step toward `InitialEnergyCLT`. Compare the two variational suprema at
zero stretch. The explicit RHS keeps the pilot file independent of the Haar module.
Prove each supremum equals the score at X via `IsGreatest.csSup_eq`.
For membership use hx and hx.1 respectively. For maximality apply hmax. See `ellipsoid_clt_pilot.lean` for `prefixValues_bounds` (private).
The next task is to verify the cap with high probability for the PSD projection
using an operator norm upper bound and trace lower bound. The uncapped CLT is separate.

```lean
theorem prefixEnergy_zero_of_capped_max {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (H X : Mat d) (hx : InSectionCone v 0 X)
    (hmax : ∀ Y : Mat d, Y.PosSemidef →
      2 * frobInner H Y - frobInner Y Y ≤ 2 * frobInner H X - frobInner X X) :
    prefixEnergy v 0 H = sSup {q : ℝ | ∃ Y : Mat d, Y.PosSemidef ∧
      q = 2 * frobInner H Y - frobInner Y Y} := by
```

## step — Sum uniform errors before stopping

Module: pilot_law
Read: PilotStepEstimate pilotCount

Fix the frequency and stopping rule in `PilotStepEstimate`. Let e be the
**integral** in that definition. Prove this reusable estimate first. Bound
the sum by the cardinality times the uniform bound, cancel d² for d positive
and squeeze. Later plug in the one-row expansion from §§5–7 of
`docs/signed-angular-sections.md`. The uniform bound is a sufficient condition.
If the error grows near the last step, keep the original summed target.

```lean
theorem pilot_error_of_uniform {m : ℕ → ℕ} (e : ℕ → ℕ → ℂ) (b : ℕ → ℝ)
    (hb : Tendsto b atTop (𝓝 0))
    (hm : ∀ᶠ d in atTop, m d ≤ d ^ 2)
    (he : ∀ᶠ d in atTop, ∀ l < pilotCount d (m d), ‖e d l‖ ≤ b d / (d : ℝ)^2) :
    Tendsto (fun d => ∑ l ∈ Finset.range (pilotCount d (m d)), ‖e d l‖) atTop (𝓝 0) := by
```

## spread — Normalize a strict separator

Module: last_block
Read: LastSeparator lastScore RegularWeight

Extract a separator and use one supplied trace-one witness to rule out zero
weights. Scale by √r divided by the ℓ¹ norm. Prove the score scales by this
positive constant using `Finset.mul_sum`. The empty slice needs a separate
argument. The remaining two weight bounds need the dual estimates in
`docs/signed-angular-dual.md`. Keep C independent of a in that later step.

```lean
theorem normalized_last_separator {d m : ℕ} {v : Fin m → Fin d → ℝ}
    (hr : 0 < lastBlockSize d) (hs : LastSeparator v)
    (hne : ∃ X, InSectionCone v (pilotCount d m) X ∧ X.trace = 1) :
    ∃ w : Fin m → ℝ, (∀ i : Fin m, i.val < pilotCount d m → w i = 0) ∧
      (∑ i, |w i|) = Real.sqrt (lastBlockSize d) ∧
      ∀ X, InSectionCone v (pilotCount d m) X → X.trace = 1 → 0 < lastScore v w X := by
```

## support — Transfer a strict score from a finite net

Module: last_block
Read: lastScore PilotSupport

The downstream task requires one good event uniform in the regular weight.
Prove a deterministic perturbation bound first. Expand the difference of sums,
factor each term, use the triangle inequality for a finite sum and sum the
coordinate bounds. Later choose a witness at each nearby net point with
negative margin strictly larger than this loss. The net size and probabilistic
margin need separate estimates from `docs/signed-angular-pilot.md` §5.

```lean
theorem lastScore_stability {d m : ℕ} (v : Fin m → Fin d → ℝ) (w w' : Fin m → ℝ)
    (X : Mat d) (B : ℝ)
    (h : ∀ i, |v i ⬝ᵥ (X *ᵥ v i) - (1 - 4 / (d : ℝ))| ≤ B) :
    |lastScore v w X - lastScore v w' X| ≤ (∑ i, |w i - w' i|) * B := by
```

## slices — Combine the coupled centers and score estimates

Module: last_block
Read: SliceApprox ThreeSliceTest

Fix one cloud and one weight vector for all three levels. At each x use
the first bound to transfer both sides of the second to the target center.
Unpack the existential witness and keep its score. Use `abs_le` and `linarith`.
Later the first input comes from `docs/signed-angular-coupling.md`, the second
from the common score construction in `docs/signed-angular-sharpness.md`.
Three unrelated weights cannot discharge this goal.

```lean
theorem threeSliceTest_of_coupling {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (w : Fin m → ℝ) (c : ℝ → ℝ) (h δ : ℝ)
    (hc : ∀ x ∈ ({-h, 0, h} : Set ℝ),
      |c x - (pilotSurplusRV v - (AngularCoefficient.correction (4+x) -
        AngularCoefficient.correction 4))| ≤ δ / 2)
    (hs : ∀ x ∈ ({-h, 0, h} : Set ℝ), SliceApprox (SlicePoint v w) x (c x) (δ / 2)) :
    ThreeSliceTest v h δ := by
```

## weights — Uniqueness in the Master Steiner theorem

Module: haar
Read: Degree IsIntrinsicLaw

Before `masterSteiner_weights`, prove just uniqueness. Subtract the two
generating functions on (0,1]. Build the real polynomial with coefficients
w j − w' j using monomials. Infinitely many roots force it to vanish.
Apply the coefficient map at j.val and simplify using Fin.val injectivity.
Keep degree zero. The mixture existence problem remains independent.

```lean
theorem intrinsicLaw_unique {d : ℕ} {t : ℝ} {w w' : Degree d → ℝ}
    (h : IsIntrinsicLaw d t w) (h' : IsIntrinsicLaw d t w') : w = w' := by
```

## reach — Shorten a feasible reach

Module: proxy
Read: gaussianMap reachSet

For `capacity_interval`, use X witnessing r and the convex combination
a X + (1−a) traceAxis. Show PSD, trace normalization and the equations by
linearity. Keep r = 0. Private lemmas `traceAxis_posSemidef` and `traceAxis_inner`
come later in the source. Use the two explicit inputs below. At integration
move the original target below the needed helpers. Closedness and an upper
bound give attainment. Strict positivity separately needs almost sure row rank.

```lean
theorem reachSet_scale {d m : ℕ} (z : ProxySample d m) {r a : ℝ}
    (hI : (traceAxis d).PosSemidef) (hi : frobInner (traceAxis d) (traceAxis d) = 1)
    (hr : r ∈ reachSet z) (ha : 0 ≤ a) (ha' : a ≤ 1) : a * r ∈ reachSet z := by
```

## diff — Factor the characteristic function once

Module: proxy
Read: ProxyGaussianLimit

Shared by `independent_crossing_limit` and `independent_normal_deconvolution`.
Use independence under negation, the Mathlib lemma
`IndepFun.charFun_map_fun_add_eq_mul`, and the characteristic function of
a negated variable. Check the exact signatures locally. Later convert CDF
limits to weak convergence, handling eventual measurability by changing
finitely many indices. For crossing use X−Y ≤ 0, variance u+v.
For deconvolution divide by the nonvanishing limiting Gaussian factor at −t,
giving mean a+b and variance u−v. Neither application needs joint laws across d.

```lean
theorem proxy_charFun_sub {d m : ℕ} {X Y : ProxySample d m → ℝ}
    (hx : AEMeasurable X (noiseLaw d m)) (hy : AEMeasurable Y (noiseLaw d m))
    (hi : IndepFun X Y (noiseLaw d m)) (t : ℝ) :
    charFun ((noiseLaw d m).map (fun z => X z - Y z)) t =
      charFun ((noiseLaw d m).map X) t * charFun ((noiseLaw d m).map Y) (-t) := by
```
