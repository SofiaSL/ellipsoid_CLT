import roadmap.critical_backtrack_obstruction
import roadmap.critical_horizontal_short_first
import roadmap.critical_remainder_first_centering
import roadmap.critical_backtrack_energy
import roadmap.critical
import proof.polynomial.vertical.thresholds
import roadmap.finite_forcing_energy
import roadmap.retained_cost_moment
import roadmap.restored_column_rate
import roadmap.critical_fluctuation_level_roots
import roadmap.angular_projection_gap
import roadmap.seed_pattern_moment
import roadmap.seed_tracefree
import roadmap.critical_chain_orthogonality
import roadmap.critical_mixed_leaf_covariance
import proof.seed.trace_bound

/-! # Roadmap: a window of width `d^(3/2+ε)`

**This file contains `sorry` on purpose.** It is not part of `EllipsoidFitting` or
`EllipsoidFittingProof`, is not built by default, and is not covered by `scripts/check_axioms.lean`.
Nothing in `main.lean` depends on it. It states what would have to be proved to show

    for every `ε > 0`: `m d ≤ d²/4 − d^(3/2+ε)` eventually  ⟹  `fitProb d (m d) → 1`,
    and `m d ≥ d²/4 + d^(3/2+ε)` eventually  ⟹  `fitProb d (m d) → 0`

under the open estimates in this roadmap. The unit-prefactor endpoint is
`roadmap.critical_window`. The current proof tasks and their dependencies are in
`docs/critical-window.md`.

## Why these statements

A window `d^(3/2+ε)` needs the relative activation gap `δ = K⁻³ = d^(−1/2+ε)`, so `K = ⌈d^κ⌉` with
`κ = 1/6 − ε/3` (part A). The budget rule `K^n / d^t = o(K⁻³) ⟺ (n+3)κ < t` then says that an error
of size `d^(−1/2)` must avoid any fixed positive power of `K` as `ε → 0`.
The working radius `seedRate ε d = d^(−1/2+ε/2)` fits strictly inside the slack.
The parts are:

* **A** parameters,
* **B** conditional per-level bounds and truncation. The constructions use the joint horizontal error.
* **C** the vertical estimate (C2); the sharp `Π^⊥ I` bound is `projection_gap_near_optimal` in part E,
* **D** assembly of the fitting direction,
* **E** the dual certificate: truncation, scalar calibration, energies, and assembly of the refutation.

The fitting direction is A–D; the refutation direction reuses B and C for the dual coefficients and
adds part E. Radii and
polylog exponents are placeholders where the true constants are not known: a statement here may
need to be adjusted when it is attacked, but each one is what the next step of the proof consumes.
-/

open Filter Topology Asymptotics MeasureTheory
open scoped Matrix.Norms.L2Operator Matrix BigOperators Classical ENNReal
namespace EllipsoidFitting.Roadmap

open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin RemainingScaffold
  OriginalEstimatesProof OriginalEstimatesProof.ActualMixedCollision ProjectedIdentityRotation
  VerticalRawEvaluation VerticalTailVariance CompressedLiftGram CompressedLiftGram.PolynomialDiagonal
  Quantitative.polynomialWitness

/-! ## A. Parameters -/

/-- The horizon radius of the linear propagation: `540008 (D+1) e² · collisionRadius`. -/
noncomputable def horizonRadius (ε : ℝ) (d : ℕ) : ℝ :=
  540008 * (((12 * degree ε d + 2 : ℕ) : ℝ) + 1) * Real.exp 2 * collisionRadius ε d

theorem collisionRadius_nonneg (ε : ℝ) (d : ℕ) : 0 ≤ collisionRadius ε d :=
  Real.rpow_nonneg (Nat.cast_nonneg _) _

theorem degree_tendsto {ε : ℝ} (hε' : ε < 1 / 2) : Tendsto (degree ε) atTop atTop :=
  tendsto_nat_ceil_atTop.comp ((tendsto_rpow_atTop (exponent_pos hε')).comp
    tendsto_natCast_atTop_atTop)

theorem horizonRadius_small {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) :
    horizonRadius ε =o[atTop] inverseDegreeCube (degree ε) := by
  apply IsBigO.trans_isLittleO (g := fun d => ((degree ε d : ℕ) : ℝ) ^ (-(3 + 6 * ε))) _
    (quadraticDegree.neg_power (degree_tendsto hε') (by linarith))
  apply IsBigO.of_bound (540008 * 15 * Real.exp 2)
  filter_upwards [(degree_tendsto hε').eventually_ge_atTop 1] with d hk
  have hkR : (1 : ℝ) ≤ degree ε d := by exact_mod_cast hk
  have hk0 : 0 < (degree ε d : ℝ) := by linarith
  have hD : (((12 * degree ε d + 2 : ℕ) : ℝ) + 1) ≤ 15 * (degree ε d : ℝ) := by push_cast; linarith
  have hpow : (degree ε d : ℝ) * (degree ε d : ℝ) ^ (-(4 + 6 * ε)) =
      (degree ε d : ℝ) ^ (-(3 + 6 * ε)) := by
    nth_rw 1 [← Real.rpow_one (degree ε d : ℝ)]
    rw [← Real.rpow_add hk0]
    congr 1; ring
  dsimp only [horizonRadius, collisionRadius]
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), ← hpow]
  calc
    _ ≤ 540008 * (15 * (degree ε d : ℝ)) * Real.exp 2 * (degree ε d : ℝ) ^ (-(4 + 6 * ε)) := by gcongr
    _ = _ := by ring

theorem exponent_mul_three (ε : ℝ) : 3 * exponent ε = 1 / 2 - ε := by unfold exponent; ring

theorem cube_rpow {ε : ℝ} {d : ℕ} (hd : 0 ≤ (d : ℝ)) :
    ((d : ℝ) ^ exponent ε) ^ 3 = (d : ℝ) ^ (1 / 2 - ε) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hd]
  congr 1
  push_cast
  rw [mul_comm, exponent_mul_three]

/-- The two-sided bound behind A1: `d^(−(1/2−ε)) / 8 ≤ K⁻³ ≤ d^(−(1/2−ε))`. -/
theorem slack_bounds {ε : ℝ} (hε' : ε < 1 / 2) (d : ℕ) (hd : 1 ≤ d) :
    inverseDegreeCube (degree ε) d ≤ (d : ℝ) ^ (-(1 / 2 - ε)) ∧
    (d : ℝ) ^ (-(1 / 2 - ε)) ≤ 8 * inverseDegreeCube (degree ε) d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨h1, h2⟩ := degree_bounds hε' hd
  have hx : 0 < (d : ℝ) ^ exponent ε := Real.rpow_pos_of_pos hd0 _
  have hk : (0 : ℝ) < degree ε d := hx.trans_le h1
  have e1 : inverseDegreeCube (degree ε) d = (((degree ε d : ℝ)) ^ 3)⁻¹ := by
    rw [inverseDegreeCube, Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_ofNat]
  have e2 : (d : ℝ) ^ (-(1 / 2 - ε)) = (((d : ℝ) ^ exponent ε) ^ 3)⁻¹ := by
    rw [cube_rpow hd0.le, Real.rpow_neg hd0.le]
  rw [e1, e2]
  constructor
  · exact inv_anti₀ (pow_pos hx 3) (pow_le_pow_left₀ hx.le h1 3)
  · have h8 : ((degree ε d : ℝ)) ^ 3 ≤ 8 * ((d : ℝ) ^ exponent ε) ^ 3 := by
      calc ((degree ε d : ℝ)) ^ 3 ≤ (2 * (d : ℝ) ^ exponent ε) ^ 3 :=
            pow_le_pow_left₀ hk.le h2 3
        _ = _ := by ring
    rw [show 8 * (((degree ε d : ℝ)) ^ 3)⁻¹ = (((degree ε d : ℝ)) ^ 3 / 8)⁻¹ by field_simp]
    exact inv_anti₀ (div_pos (pow_pos hk 3) (by norm_num)) (by linarith [h8])

/-- A1: the activation slack `K⁻³` is of order `d^(−(1/2 − ε))`, so the half-width `d²·K⁻³` is of
order `d^(3/2+ε)`. -/
theorem slack_theta {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) :
    inverseDegreeCube (degree ε) =Θ[atTop] fun d : ℕ => (d : ℝ) ^ (-(1 / 2 - ε)) := by
  constructor
  · refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 1] with d hd
    obtain ⟨h1, _⟩ := slack_bounds hε' d hd
    have hp : 0 ≤ inverseDegreeCube (degree ε) d := Real.rpow_nonneg (Nat.cast_nonneg _) _
    rw [Real.norm_of_nonneg hp, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _), one_mul]
    exact h1
  · refine IsBigO.of_bound 8 ?_
    filter_upwards [eventually_ge_atTop 1] with d hd
    obtain ⟨_, h2⟩ := slack_bounds hε' d hd
    have hp : 0 ≤ inverseDegreeCube (degree ε) d := Real.rpow_nonneg (Nat.cast_nonneg _) _
    rw [Real.norm_of_nonneg hp, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    exact h2

theorem half_width_theta {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) :
    (fun d : ℕ => (d : ℝ) ^ 2 * inverseDegreeCube (degree ε) d) =Θ[atTop]
      fun d : ℕ => (d : ℝ) ^ (3 / 2 + ε) := by
  have h := (isTheta_refl (fun d : ℕ => (d : ℝ) ^ 2) atTop).mul (slack_theta hε hε')
  have hg : (fun d : ℕ => (d : ℝ) ^ 2 * (d : ℝ) ^ (-(1 / 2 - ε))) =ᶠ[atTop]
      fun d : ℕ => (d : ℝ) ^ (3 / 2 + ε) := by
    filter_upwards [eventually_ge_atTop 1] with d hd
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
    rw [show ((d : ℝ) ^ 2) = (d : ℝ) ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hd0]
    congr 1
    ring
  exact h.trans_eventuallyEq hg

/-- A2: the budget rule at the new exponent, `polynomialDegree.pow_div_dimension` for `degree ε`.
At `κ = 1/6 − ε/3` it admits `n = 0` only with `t > 1/2 − ε`, which is why no `K^n` loss may
remain. -/
theorem pow_div_dimension {ε : ℝ} (hε' : ε < 1 / 2) (n : ℕ) {t : ℝ}
    (ht : ((n : ℝ) + 3) * exponent ε < t) :
    (fun d : ℕ => ((degree ε d : ℕ) : ℝ) ^ n / (d : ℝ) ^ t) =o[atTop]
      inverseDegreeCube (degree ε) := by
  apply isLittleO_of_tendsto'
  · exact (quadraticDegree.slack_pos (degree_tendsto hε')).mono fun _ hd hz => (hd.ne' hz).elim
  have ht' := (tendsto_rpow_neg_atTop (sub_pos.mpr ht)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have h := ht'.const_mul (2 ^ (n + 3) : ℝ)
  rw [mul_zero] at h
  apply squeeze_zero' _ _ h
  · exact Eventually.of_forall fun d => div_nonneg (by positivity)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with d hd
    have hdpos : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    change _ ≤ 2 ^ (n + 3) * (d : ℝ) ^ (-(t - ((n : ℝ) + 3) * exponent ε))
    rw [inverseDegreeCube, Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_ofNat, div_inv_eq_mul,
      div_mul_eq_mul_div, ← pow_add]
    calc
      _ ≤ (2 * (d : ℝ) ^ exponent ε) ^ (n + 3) / (d : ℝ) ^ t :=
        div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (Nat.cast_nonneg _) (degree_bounds hε' hd).2 _) (by positivity)
      _ = _ := by
        rw [mul_pow, ← Real.rpow_natCast ((d : ℝ) ^ exponent ε), ← Real.rpow_mul hdpos.le,
          mul_div_assoc, ← Real.rpow_sub hdpos]
        congr 2
        push_cast
        ring

/-- A3: the dimension is *not* bounded by a fixed power of the degree any more (`d = K^(1/κ)` with
`1/κ = 6/(1−2ε) → 6`), so the shortcut `d ≤ K^300` of `polynomialDegree.dimension_le_three_hundred`
is replaced by the exact comparison with the exponent `1/κ`. -/
theorem dimension_le_degree_pow {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) :
    ∀ᶠ d : ℕ in atTop, (d : ℝ) ≤ ((degree ε d : ℕ) : ℝ) ^ (1 / exponent ε) := by
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hκ := exponent_pos hε'
  calc (d : ℝ) = ((d : ℝ) ^ exponent ε) ^ (1 / exponent ε) := by
        rw [← Real.rpow_mul hd0, mul_one_div_cancel hκ.ne', Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg hd0 _) (degree_bounds hε' hd).1
        (by positivity)

/-- The absolute constant of the activation gap: `activationMass − 1 ≤ A₀/(2K+1)³`. -/
noncomputable def activationGapConstant : ℝ := 4 * 16386 ^ 2 + 8 * 16386 + 9

theorem activationGapConstant_div_eight : activationGapConstant / 8 = activationWindowConstant := by
  norm_num [activationGapConstant, activationWindowConstant]

/-- The activation mass is within a quarter of the window `4(A₀/8)·K⁻³` of `1`. -/
theorem activation_mass_le {K : ℕ} (hk : 1 ≤ K) :
    activationMass (fun x => (positiveLocalizedActivation K).eval x) ≤
      1 + 4 * (activationGapConstant / 8) * (((K : ℝ) ^ 3)⁻¹) / 4 := by
  have hmass := positiveLocalizedActivation_gap_le K
  change _ ≤ activationGapConstant / (2 * (K : ℝ) + 1) ^ 3 at hmass
  have hkR : (1 : ℝ) ≤ K := by exact_mod_cast hk
  have hsmall : activationGapConstant / (2 * (K : ℝ) + 1) ^ 3 ≤ (activationGapConstant / 8) / (K : ℝ) ^ 3 := by
    calc _ ≤ activationGapConstant / (2 * (K : ℝ)) ^ 3 := by
          gcongr
          · norm_num [activationGapConstant]
          · linarith
      _ = _ := by rw [mul_pow]; ring
  linarith only [hmass.trans hsmall,
    show (activationGapConstant / 8) / (K : ℝ) ^ 3 = (activationGapConstant / 8) * ((K : ℝ) ^ 3)⁻¹ by rfl]

/-- The activation is bounded below by `K⁻³/32` everywhere. -/
theorem activation_floor {K : ℕ} (hk : 1 ≤ K) (x : ℝ) :
    1 / 32 * ((K : ℝ) ^ 3)⁻¹ ≤ (positiveLocalizedActivation K).eval x := by
  apply le_trans _ (positiveLocalizedActivation_global_floor K x)
  have hkR : (1 : ℝ) ≤ K := by exact_mod_cast hk
  dsimp only [localizedFloor]
  have hpow := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 2 * (K : ℝ) + 1)
    (show 2 * (K : ℝ) + 1 ≤ 3 * K by linarith) 3
  have hK3 : 0 < (K : ℝ) ^ 3 := by positivity
  calc 1 / 32 * ((K : ℝ) ^ 3)⁻¹ = 1 / (32 * (K : ℝ) ^ 3) := by field_simp
    _ ≤ 1 / (2 * (K : ℝ) + 1) ^ 3 :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith only [hpow, hK3])

/-! ## The calibrated witness at the schedule `degree ε`

`inverseCubeWitness` builds the scalar witness (samples, floor, defect) for any schedule whose rounding
errors fit the inverse-cubic window. Since `degree_sq_div_sqrt` left the structure, nothing else in it
needs `κ < 1/10`: the defect needs `K⁸ ≪ d²` and the dimension `K³ ≪ d²`, both true for `κ < 1/4`. -/

/-- The hereditary cutoff constant of the witness, `16128 · (616 + 1)`: the truncation at tail exponent
`616` is what makes the boundary failure `≤ 1/d` (`evaluate_failure_le_inverse_dimension`), and it
implies the exponent `16` that `CalibratedWitness` records. -/
noncomputable def witnessCutoff : ℝ := 16128 * (616 + 1)

theorem witnessCutoff_pos : 0 < witnessCutoff := by norm_num [witnessCutoff]

/-- The hereditary truncation at exponent `616`, at every large degree. -/
theorem truncation_616 : ∀ᶠ K : ℕ in atTop, SharpenedTruncation K witnessCutoff 616 :=
  sharpened_hereditary_truncation_explicit (by norm_num : (0 : ℝ) ≤ 616)

/-- The same cutoff gives the weaker exponent `16` (copy of the polynomial case). -/
theorem truncation_sixteen_near : ∀ᶠ K : ℕ in atTop, SharpenedTruncation K witnessCutoff 16 := by
  filter_upwards [truncation_616, eventually_ge_atTop (1 : ℕ)] with K ht hk
  have he : (K : ℝ) ^ (-(616 : ℝ)) ≤ (K : ℝ) ^ (-(16 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk) (by norm_num)
  refine ⟨fun γ ha hb hc L => (ht.primal γ ha hb hc L).trans he,
    fun γ ha hb hc L => (ht.dual γ ha hb hc L).trans he, ?_, ?_⟩
  · intro d hd hmass
    obtain ⟨hlo, hhi⟩ := ht.primalMass d hd hmass
    exact ⟨le_trans (by gcongr) hlo, hhi⟩
  · intro γ ha hb hc
    obtain ⟨hlo, hhi⟩ := ht.dualMass γ ha hb hc
    exact ⟨le_trans (by gcongr) hlo, hhi⟩

/-- Half of the Chebyshev edge budget, as in `polynomialEdgeMargin`. -/
noncomputable def edgeMargin (ε : ℝ) (d : ℕ) : ℝ := 1 / (2 * (12 * (degree ε d : ℝ) + 2) ^ 2)

theorem witness_defect {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) :
    (fun d => witnessDefect witnessCutoff (degree ε d) d * (12 * degree ε d + 3 : ℝ) ^ 4)
      =o[atTop] inverseDegreeCube (degree ε) :=
  quadraticDegree.defect_fourth_of_rounding (by norm_num [witnessCutoff]) (degree_tendsto hε')
    (by
      simpa only [Real.rpow_two] using
        pow_div_dimension hε' 5 (t := 2) (by
          unfold exponent; push_cast; linarith))

theorem witness_comparison {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) : ∀ᶠ d : ℕ in atTop,
    let D := 12 * degree ε d + 2
    let e := edgeMargin ε d + witnessDefect witnessCutoff (degree ε d) d
    0 ≤ e ∧ e ≤ 1 / 8 ∧ (D : ℝ) ^ 2 * e ≤ 1 := by
  have ht := (witness_defect hε hε').trans_tendsto (quadraticDegree.slack_tendsto (degree_tendsto hε'))
  filter_upwards [ht.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2),
    (degree_tendsto hε').eventually_ge_atTop 1] with d h hk
  let x : ℝ := 12 * (degree ε d : ℝ) + 2
  let e := witnessDefect witnessCutoff (degree ε d) d
  have hx : 3 ≤ x := by
    dsimp [x]; linarith [show (1 : ℝ) ≤ degree ε d by exact_mod_cast hk]
  have he := quadraticDegree.defect_nonneg witnessCutoff (degree ε d) d
  have hpow : x ^ 2 ≤ (x + 1) ^ 4 := by
    nlinarith [sq_nonneg (x ^ 2 - 1), sq_nonneg x, pow_nonneg (by linarith : 0 ≤ x) 3]
  have hdef : x ^ 2 * e ≤ 1 / 2 := by
    refine (mul_le_mul_of_nonneg_right hpow he).trans ?_
    convert h using 1
    dsimp [x, e]
    ring
  have hmargin : x ^ 2 * (1 / (2 * x ^ 2)) = 1 / 2 := by
    field_simp [show x ≠ 0 by linarith]
  have hscale : x ^ 2 * (1 / (2 * x ^ 2) + e) ≤ 1 := by linarith only [hmargin, hdef]
  have hnonneg : 0 ≤ 1 / (2 * x ^ 2) + e := add_nonneg (by positivity) he
  dsimp only
  push_cast
  change 0 ≤ 1 / (2 * x ^ 2) + e ∧ 1 / (2 * x ^ 2) + e ≤ 1 / 8 ∧ x ^ 2 * (1 / (2 * x ^ 2) + e) ≤ 1
  refine ⟨hnonneg, ?_, hscale⟩
  nlinarith only [hscale, mul_le_mul_of_nonneg_right (show 8 ≤ x ^ 2 by nlinarith [sq_nonneg (x - 3)]) hnonneg]

/-- **The calibrated witness at the near-optimal schedule**: samples, spectral floor, window and
defect estimates, with `degree ε` as its degree schedule and slack `K⁻³`. -/
noncomputable def witness {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) :
    CalibratedWitness 0 (inverseDegreeCube (degree ε)) (edgeMargin ε) :=
  inverseCubeWitness witnessCutoff_pos truncation_sixteen_near (degree_tendsto hε')
    (by
      simpa only [pow_zero, Real.rpow_two] using
        pow_div_dimension hε' 0 (t := 2) (by
          unfold exponent; push_cast; linarith))
    (witness_defect hε hε') (witness_comparison hε hε')

/-! ## Item 4: the first-exit boundary at the schedule `degree ε`

The residual (first-exit) matrices of both witnesses are small, with failure probability `≤ 1/d`. This
is generic: `evaluate_failure_le_inverse_dimension` needs only `d ≤ K^300`, true here since
`d ≤ K^(1/κ)` and `1/κ ≤ 12` for `ε ≤ 1/4`. -/

theorem dimension_le_degree_300 {ε : ℝ} (hε' : ε < 1 / 2) (hε4 : ε ≤ 1 / 4) (d : ℕ) (hd : 1 ≤ d) :
    (d : ℝ) ≤ ((degree ε d : ℕ) : ℝ) ^ 300 := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hκ := exponent_pos hε'
  have hk1 : (1 : ℝ) ≤ degree ε d := by
    exact_mod_cast (show 1 ≤ degree ε d from by
      have := (Real.one_le_rpow (by exact_mod_cast hd : (1 : ℝ) ≤ d) hκ.le).trans (degree_bounds hε' hd).1
      exact_mod_cast this)
  calc (d : ℝ) = ((d : ℝ) ^ exponent ε) ^ (1 / exponent ε) := by
        rw [← Real.rpow_mul hd0, mul_one_div_cancel hκ.ne', Real.rpow_one]
    _ ≤ ((degree ε d : ℕ) : ℝ) ^ (1 / exponent ε) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hd0 _) (degree_bounds hε' hd).1 (by positivity)
    _ ≤ ((degree ε d : ℕ) : ℝ) ^ (300 : ℝ) := by
        apply Real.rpow_le_rpow_of_exponent_le hk1
        rw [div_le_iff₀ hκ]
        unfold exponent
        linarith
    _ = ((degree ε d : ℕ) : ℝ) ^ 300 := by norm_cast

/-- Item 4: the residual of the primal and dual first-exit expansions at the calibrated samples has
operator norm at most `K⁻⁸` except with probability `1/d`. -/
theorem witness_boundary_probability {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) (hε4 : ε ≤ 1 / 4) :
    let P := witness hε hε'
    (∀ᶠ d : ℕ in atTop, gaussianSample d (P.sampleMinus d) {v | ¬QFBound (evaluate v
      (residual (P.primalCoefficients d) (degree ε d) (P.arity d) (P.size d)))
        ((degree ε d : ℝ) ^ (-(8 : ℝ)))} ≤ ENNReal.ofReal (1 / (d : ℝ))) ∧
    (∀ᶠ d : ℕ in atTop, gaussianSample d (P.samplePlus d) {v | ¬QFBound (evaluate v
      (residual (P.dualCoefficients d) (degree ε d) (P.arity d) (P.size d)))
        ((degree ε d : ℝ) ^ (-(8 : ℝ)))} ≤ ENNReal.ofReal (1 / (d : ℝ))) := by
  intro P
  have ht : ∀ᶠ d : ℕ in atTop, SharpenedTruncation (P.degree d) P.cutoff 616 :=
    (degree_tendsto hε').eventually truncation_616
  have hpv := P.primal_certificate_of_truncation ht
  have hdv := P.dual_certificate_of_truncation ht
  constructor
  · filter_upwards [hpv, eventually_gt_atTop 0, (degree_tendsto hε').eventually_gt_atTop 0]
      with d hv hd hk
    exact evaluate_failure_le_inverse_dimension _ hd hk (dimension_le_degree_300 hε' hε4 d hd)
      (by change _ ≤ aspect d (P.sampleMinus d) / 2; unfold aspect; linarith only [show 2 * (P.sampleMinus d : ℝ) / (d : ℝ) ^ 2 =
        2 * ((P.sampleMinus d : ℝ) / (d : ℝ) ^ 2) by ring]) hv
  · filter_upwards [hdv, eventually_gt_atTop 0, (degree_tendsto hε').eventually_gt_atTop 0]
      with d hv hd hk
    exact evaluate_failure_le_inverse_dimension _ hd hk (dimension_le_degree_300 hε' hε4 d hd)
      (by change _ ≤ aspect d (P.samplePlus d) / 2; unfold aspect; linarith only [show 2 * (P.samplePlus d : ℝ) / (d : ℝ) ^ 2 =
        2 * ((P.samplePlus d : ℝ) / (d : ℝ) ^ 2) by ring]) hv

/-! ## Item 3: spectral edge and horizon at the schedule `degree ε`

The retained spectral edge and the activation horizon follow from the horizontal collisions (B3) and the
backtracking norm correction. The first is a copy of `polynomial_retained_edge_failure`; for the second
the existing `backtrack_correction_failure` uses `K^24/d = o(K⁻³)`, i.e. `κ < 1/27`, so at `κ = 1/6 − ε/3`
it is a **new estimate**, stated below and not proved. -/

theorem retained_edge_failure_near_optimal {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) (m : ℕ → ℕ)
    (f : ℕ → DerivationTree →₀ ℝ) :
    ∀ᶠ d : ℕ in atTop, gaussianSample d (m d) {v | ¬QFBound (evaluate v (f d))
      (2+edgeMargin ε d)} ≤ gaussianSample d (m d)
        {v | (d:ℝ) < ‖horizontalRecurrenceLevel (f d) (polynomialEscapeLength (degree ε) d) v‖} +
      gaussianSample d (m d) {v | ∃ s ∈ Finset.Ico 1 (polynomialEscapeLength (degree ε) d),
        collisionRadius ε d < ‖semicircleCollision (f d) s v‖} := by
  filter_upwards [(degree_tendsto hε').eventually_ge_atTop 28,
    polynomialEscapeLength_growth (degree ε)] with d hk hlength
  let k : ℝ := degree ε d
  let D := 12*k+2
  have hk28 : 28 ≤ k := by dsimp [k]; exact_mod_cast hk
  have hdp : 0 < D := by dsimp [D]; linarith
  have hroom : (1/(2*D))^2+collisionRadius ε d ≤ edgeMargin ε d := by
    have hkk : 0 < k := by linarith
    have hr4 : collisionRadius ε d ≤ (k^4)⁻¹ := by
      have h1 : collisionRadius ε d ≤ k ^ (-(4:ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      rwa [Real.rpow_neg hkk.le, Real.rpow_ofNat] at h1
    have hd' : D ≤ 14*k := by dsimp [D]; linarith
    have hds := pow_le_pow_left₀ hdp.le hd' 2
    have hk2 : (784:ℝ) ≤ k^2 := by nlinarith
    have hk4 : 4*D^2 ≤ k^4 := by
      have : k^4 = k^2*k^2 := by ring
      nlinarith [sq_nonneg k]
    have h1 : (k^4)⁻¹ ≤ 1/(4*D^2) := by
      rw [one_div]; exact inv_anti₀ (by positivity) hk4
    have h2 : (1/(2*D))^2 = 1/(4*D^2) := by field_simp; ring
    change (1/(2*D))^2 + collisionRadius ε d ≤ 1/(2*D^2)
    have h3 : 1/(4*D^2) + 1/(4*D^2) = 1/(2*D^2) := by field_simp; ring
    linarith
  apply (measure_mono ?_).trans (measure_union_le _ _)
  intro v hv
  by_cases ht : (d:ℝ) < ‖horizontalRecurrenceLevel (f d) (polynomialEscapeLength (degree ε) d) v‖
  · exact Or.inl ht
  · apply Or.inr
    by_contra hc
    apply hv
    exact retained_edge_of_terminal_chain (f d) v (by positivity : 0 < 1/(2*D))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _) hroom
      (fun s hs => le_of_not_gt (fun h => hc ⟨s, hs, h⟩)) ((le_of_not_gt ht).trans_lt hlength)

/-- The deterministic core of the spiked-Gram bound (`docs/projection-gap-attempt.md`): if `T` is bounded
below by `1/C` and `c₀` solves `T c₀ = b + r` with `r` small, then the solution of `T c = b` is within
`C‖r‖` of `c₀`. Applied to the Gram operator `G` of `v_r v_rᵀ`, `b_r = |v_r|²`, `c₀ = (d/m)·1`, it turns the
spike `G·1 ≈ (m/d)·b` into `‖G⁻¹b‖ ≤ ‖c₀‖ + C‖r‖ = O(1)`, although `‖b‖ ≈ d/2`. -/
theorem spiked_solution_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) {C : ℝ}
    (hT : ∀ x, ‖x‖ ≤ C * ‖T x‖) {c c₀ : E} {b r : F} (hc : T c = b) (h₀ : T c₀ = b + r) :
    ‖c‖ ≤ ‖c₀‖ + C * ‖r‖ := by
  have hdiff : T (c₀ - c) = r := by rw [map_sub, h₀, hc]; abel
  have h1 : ‖c₀ - c‖ ≤ C * ‖r‖ := by simpa [hdiff] using hT (c₀ - c)
  calc ‖c‖ = ‖c₀ - (c₀ - c)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖c₀‖ + ‖c₀ - c‖ := norm_sub_le _ _
    _ ≤ ‖c₀‖ + C * ‖r‖ := by linarith

/-- The centered Wishart matrix `Δ = Σ_r v_r v_rᵀ − (m/d)·I` of the sample. -/
noncomputable def wishartDelta {d m : ℕ} (v : Fin m → Fin d → ℝ) : Mat d :=
  liftMap v (1 : Fin m → ℝ) - ((m : ℝ) / d) • (1 : Mat d)

/-- `Δ = −(m/d)·wishartError`, so `‖Δ‖_F² = (m/d)²·wishartStatistic` (`wishartError_frob_eq`). -/
theorem frob_wishartDelta {d m : ℕ} (hd : 0 < d) (hm : m ≠ 0) (v : Fin m → Fin d → ℝ) :
    frobInner (wishartDelta v) (wishartDelta v) =
      ((m : ℝ) / d) ^ 2 * WishartProjection.wishartStatistic v := by
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have h : wishartDelta v = (-((m : ℝ) / d)) • WishartProjection.wishartError v := by
    ext a b
    simp only [wishartDelta, WishartProjection.wishartError, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul]
    field_simp
    ring
  rw [h, frobInner_smul_left, frobInner_comm, frobInner_smul_left,
    WishartProjection.wishartError_frob_eq hm]
  ring

/-- **Lemma (b) of the spiked-Gram bound, proved.** `‖Δ‖_F² ≤ 4096·m` except with probability
`1/(128 d²)`, for `d²/8 ≤ m ≤ d²`. This is far stronger than the `d^η·m` the plan needed: the existing
`wishartStatistic_tail_le` is a Chebyshev bound for the statistic `m⁻²·rowInnerSum`, and `Δ` is a
multiple of the Wishart error. -/
theorem wishartDelta_frob_tail {d m : ℕ} (hd : 0 < d) (hlow : (d : ℝ) ^ 2 / 8 ≤ m)
    (hup : (m : ℝ) ≤ (d : ℝ) ^ 2) :
    gaussianSample d m {v | 4096 * (m : ℝ) < frobInner (wishartDelta v) (wishartDelta v)} ≤
      ENNReal.ofReal (1 / (128 * (d : ℝ) ^ 2)) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hmpos : (0 : ℝ) < m := by nlinarith [sq_pos_of_pos hdR]
  have hm : m ≠ 0 := by exact_mod_cast hmpos.ne'
  refine le_trans (measure_mono ?_) (WishartProjection.wishartStatistic_tail_le hd hlow)
  intro v hv
  change 4096 * (m : ℝ) < frobInner (wishartDelta v) (wishartDelta v) at hv
  rw [frob_wishartDelta hd hm] at hv
  change 4096 < WishartProjection.wishartStatistic v
  by_contra hle
  have hle : WishartProjection.wishartStatistic v ≤ 4096 := not_lt.mp hle
  have h1 : ((m : ℝ) / d) ^ 2 * WishartProjection.wishartStatistic v ≤ ((m : ℝ) / d) ^ 2 * 4096 :=
    mul_le_mul_of_nonneg_left hle (sq_nonneg _)
  have h2 : ((m : ℝ) / d) ^ 2 ≤ m := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    nlinarith
  nlinarith

/-- `Δ = (1/d)·Σ_s centeredRow v s`. -/
theorem wishartDelta_eq_sum {d m : ℕ} (hd : 0 < d) (hm : m ≠ 0) (v : Fin m → Fin d → ℝ) :
    wishartDelta v = ((d : ℝ)⁻¹) • ∑ s : Fin m, WishartProjection.centeredRow v s := by
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have h : wishartDelta v = (-((m : ℝ) / d)) • WishartProjection.wishartError v := by
    ext a b
    simp only [wishartDelta, WishartProjection.wishartError, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul]
    field_simp
    ring
  rw [h, WishartProjection.wishartError_eq_centeredRow_sum hm, smul_smul]
  congr 1
  field_simp

/-- The quadratic form `v_rᵀ Δ v_r`. -/
noncomputable def quadForm {d m : ℕ} (v : Fin m → Fin d → ℝ) (r : Fin m) : ℝ :=
  ∑ a, ∑ b, v r a * wishartDelta v a b * v r b

/-- `v_rᵀΔv_r = d⁻²·Σ_s rowInner v r s + tr Δ/d`: the quadratic form is the row sum of the centered-row
Gram matrix plus a trace term. -/
theorem quadForm_eq {d m : ℕ} (hd : 0 < d) (hm : m ≠ 0) (v : Fin m → Fin d → ℝ) (r : Fin m) :
    quadForm v r = ((d : ℝ)⁻¹) ^ 2 * ∑ s, WishartProjection.rowInner v r s +
      (d : ℝ)⁻¹ * (wishartDelta v).trace := by
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hΔ : ∀ a b, wishartDelta v a b =
      (d : ℝ)⁻¹ * ∑ s : Fin m, WishartProjection.centeredRow v s a b := by
    intro a b
    rw [wishartDelta_eq_sum hd hm]
    simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  have hcr : ∀ a b, WishartProjection.centeredRow v r a b =
      (d : ℝ) * (v r a * v r b) - (if a = b then 1 else 0) := by
    intro a b
    simp only [WishartProjection.centeredRow, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul, Matrix.one_apply]
  have hrow : ∑ s, WishartProjection.rowInner v r s =
      ∑ a, ∑ b, WishartProjection.centeredRow v r a b * ((d : ℝ) * wishartDelta v a b) := by
    unfold WishartProjection.rowInner
    simp only [frobInner_eq_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.mul_sum, hΔ]
    field_simp
  have htr : (wishartDelta v).trace = ∑ a, wishartDelta v a a := by
    simp [Matrix.trace, Matrix.diag]
  have hq : ∑ a, ∑ b, WishartProjection.centeredRow v r a b * ((d : ℝ) * wishartDelta v a b) =
      (d : ℝ) * ((d : ℝ) * quadForm v r - (wishartDelta v).trace) := by
    have h1 : ∀ a b, WishartProjection.centeredRow v r a b * ((d : ℝ) * wishartDelta v a b) =
        (d : ℝ) * (d : ℝ) * (v r a * wishartDelta v a b * v r b) -
          (d : ℝ) * (if a = b then wishartDelta v a b else 0) := by
      intro a b
      rw [hcr]
      split_ifs <;> ring
    simp only [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ,
      if_true, quadForm, htr]
    ring
  rw [hrow, hq]
  field_simp
  ring

/-- `Σ_r (Σ_s ρ_rs)²` for the centered-row Gram matrix `ρ`. -/
noncomputable def rowSumSq {d m : ℕ} (v : Fin m → Fin d → ℝ) : ℝ :=
  ∑ r, (∑ s, WishartProjection.rowInner v r s) ^ 2

theorem rowSumSq_isPolyFn {d m : ℕ} : IsPolyFn (rowSumSq (d := d) (m := m)) := by
  unfold rowSumSq
  exact IsPolyFn.sum _ fun r _ => (IsPolyFn.sum _ fun s _ => WishartProjection.rowInner_isPolyFn r s).pow 2

/-- The exact mean of `rowSumSq`, from the four-row collision moments `integral_rowInner_mul`. -/
theorem integral_rowSumSq {d m : ℕ} (hd : d ≠ 0) :
    (∫ v : Fin m → Fin d → ℝ, rowSumSq v ∂gaussianSample d m) =
      (m : ℝ) * ((d : ℝ) ^ 2 + d) ^ 2 + 2 * d * (d + 1) * (m : ℝ) ^ 2 + 2 * d * (d + 1) * m +
        m * (WishartProjection.rowFourthMoment d - ((d : ℝ) ^ 2 + d) ^ 2 - 4 * d * (d + 1)) := by
  have he : ∀ v : Fin m → Fin d → ℝ, rowSumSq v =
      ∑ r, ∑ s, ∑ t, WishartProjection.rowInner v r s * WishartProjection.rowInner v r t := by
    intro v
    unfold rowSumSq
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [sq, Finset.sum_mul_sum]
  have hp : ∀ r s t : Fin m, IsPolyFn (fun v : Fin m → Fin d → ℝ =>
      WishartProjection.rowInner v r s * WishartProjection.rowInner v r t) := fun r s t =>
    (WishartProjection.rowInner_isPolyFn r s).mul (WishartProjection.rowInner_isPolyFn r t)
  simp_rw [he]
  rw [integral_finsetSum _ (fun r _ => integrable_finsetSum _ fun s _ =>
    integrable_finsetSum _ fun t _ => (hp r s t).integrable)]
  have h1 : ∀ r : Fin m, (∫ v : Fin m → Fin d → ℝ, ∑ s, ∑ t,
      WishartProjection.rowInner v r s * WishartProjection.rowInner v r t ∂gaussianSample d m) =
      ((d : ℝ) ^ 2 + d) ^ 2 + 2 * d * (d + 1) * m + 2 * d * (d + 1) +
        (WishartProjection.rowFourthMoment d - ((d : ℝ) ^ 2 + d) ^ 2 - 4 * d * (d + 1)) := by
    intro r
    rw [integral_finsetSum _ (fun s _ => integrable_finsetSum _ fun t _ => (hp r s t).integrable)]
    simp_rw [integral_finsetSum _ (fun t _ => (hp _ _ t).integrable),
      WishartProjection.integral_rowInner_mul hd]
    have hA : ∀ c : ℝ, (∑ x : Fin m, ∑ y : Fin m, if r = x ∧ r = y then c else 0) = c := by
      intro c; simp [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq']
    have hB : ∀ c : ℝ, (∑ x : Fin m, ∑ y : Fin m, if r = y ∧ x = r then c else 0) = c := by
      intro c; simp [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq']
    have hC : ∀ c : ℝ, (∑ x : Fin m, ∑ y : Fin m, if r = x ∧ x = r ∧ r = y then c else 0) = c := by
      intro c; simp [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq']
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, mul_ite, mul_one, mul_zero, hA, hB, hC,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp
    ring
  simp_rw [h1]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- `Σ_s tr(centeredRow_s)`. -/
noncomputable def centeredTraceSum {d m : ℕ} (v : Fin m → Fin d → ℝ) : ℝ :=
  ∑ s, ∑ a, WishartProjection.centeredRow v s a a

theorem trace_wishartDelta_eq {d m : ℕ} (hd : 0 < d) (hm : m ≠ 0) (v : Fin m → Fin d → ℝ) :
    (wishartDelta v).trace = (d : ℝ)⁻¹ * centeredTraceSum v := by
  rw [wishartDelta_eq_sum hd hm, centeredTraceSum, Matrix.trace]
  simp only [Matrix.diag, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  rw [← Finset.mul_sum, Finset.sum_comm]

theorem centeredTraceSum_isPolyFn {d m : ℕ} : IsPolyFn (centeredTraceSum (d := d) (m := m)) :=
  IsPolyFn.sum _ fun s _ => IsPolyFn.sum _ fun a _ => WishartProjection.centeredRow_entry_isPolyFn s a a

/-- `E (Σ_s tr cr_s)² = 2·d·m`: the centered rows are independent and
`E tr(cr_s)·tr(cr_t) = 2d·[s = t]` (`integral_centeredRow_entries_mul`). -/
theorem integral_centeredTraceSum_sq {d m : ℕ} (hd : 0 < d) :
    (∫ v : Fin m → Fin d → ℝ, (centeredTraceSum v) ^ 2 ∂gaussianSample d m) = 2 * d * m := by
  have hd' : d ≠ 0 := hd.ne'
  have he : ∀ v : Fin m → Fin d → ℝ, (centeredTraceSum v) ^ 2 =
      ∑ s, ∑ t, ∑ a, ∑ c, WishartProjection.centeredRow v s a a *
        WishartProjection.centeredRow v t c c := by
    intro v
    unfold centeredTraceSum
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_mul_sum]
  have hp : ∀ s t : Fin m, ∀ a c : Fin d, IsPolyFn (fun v : Fin m → Fin d → ℝ =>
      WishartProjection.centeredRow v s a a * WishartProjection.centeredRow v t c c) := fun s t a c =>
    (WishartProjection.centeredRow_entry_isPolyFn s a a).mul
      (WishartProjection.centeredRow_entry_isPolyFn t c c)
  simp_rw [he]
  rw [integral_finsetSum _ (fun s _ => integrable_finsetSum _ fun t _ =>
    integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun c _ => (hp s t a c).integrable)]
  have h1 : ∀ s : Fin m, (∫ v : Fin m → Fin d → ℝ, ∑ t, ∑ a, ∑ c,
      WishartProjection.centeredRow v s a a * WishartProjection.centeredRow v t c c
        ∂gaussianSample d m) = 2 * d := by
    intro s
    rw [integral_finsetSum _ (fun t _ => integrable_finsetSum _ fun a _ =>
      integrable_finsetSum _ fun c _ => (hp s t a c).integrable)]
    simp_rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ fun c _ => (hp _ _ a c).integrable),
      integral_finsetSum _ (fun c _ => (hp _ _ _ c).integrable),
      WishartProjection.integral_centeredRow_entries_mul hd']
    simp [WishartProjection.entryCovariance, GramRankOne.featureDelta, Finset.sum_ite_eq]
    have hh : ∀ x y : Fin d, ((if x = y then (if x = y then (1 : ℝ) else 0) else 0) +
        (if x = y then (if x = y then (1 : ℝ) else 0) else 0)) = 2 * (if x = y then (1 : ℝ) else 0) := by
      intro x y; split_ifs <;> norm_num
    simp only [hh, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  simp_rw [h1]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- `Σ_r (v_rᵀ Δ v_r)²`. -/
noncomputable def quadSum {d m : ℕ} (v : Fin m → Fin d → ℝ) : ℝ := ∑ r, (quadForm v r) ^ 2

/-- The pointwise bound `quadSum ≤ 2 d⁻⁴ (rowSumSq + m·(Σ tr cr)²)`, from `quadForm_eq`. -/
theorem quadSum_le {d m : ℕ} (hd : 0 < d) (hm : m ≠ 0) (v : Fin m → Fin d → ℝ) :
    quadSum v ≤ 2 * ((d : ℝ)⁻¹) ^ 4 * (rowSumSq v + m * (centeredTraceSum v) ^ 2) := by
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hq : ∀ r, quadForm v r = ((d : ℝ)⁻¹) ^ 2 *
      (∑ s, WishartProjection.rowInner v r s + centeredTraceSum v) := by
    intro r
    rw [quadForm_eq hd hm, trace_wishartDelta_eq hd hm]
    ring
  unfold quadSum rowSumSq
  have h1 : ∀ r, (quadForm v r) ^ 2 ≤ 2 * ((d : ℝ)⁻¹) ^ 4 *
      ((∑ s, WishartProjection.rowInner v r s) ^ 2 + (centeredTraceSum v) ^ 2) := by
    intro r
    rw [hq r]
    have := two_mul_le_add_sq (∑ s, WishartProjection.rowInner v r s) (centeredTraceSum v)
    nlinarith [sq_nonneg (∑ s, WishartProjection.rowInner v r s - centeredTraceSum v),
      pow_pos (inv_pos.mpr (Nat.cast_pos.mpr hd : (0 : ℝ) < d)) 4]
  calc ∑ r, (quadForm v r) ^ 2 ≤ ∑ r : Fin m, 2 * ((d : ℝ)⁻¹) ^ 4 *
        ((∑ s, WishartProjection.rowInner v r s) ^ 2 + (centeredTraceSum v) ^ 2) :=
      Finset.sum_le_sum fun r _ => h1 r
    _ = 2 * ((d : ℝ)⁻¹) ^ 4 * ((∑ r, (∑ s, WishartProjection.rowInner v r s) ^ 2) +
        m * (centeredTraceSum v) ^ 2) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      simp [Finset.sum_const]

/-- **Lemma (a′) of the spiked-Gram bound, proved.** `Σ_r (v_rᵀΔv_r)² ≤ t·m` except with probability
`452/t`, for `m ≤ d²`. (This replaces lemma (a), the operator-norm bound on `Y` for `x ⊥ 1`: only the
sum of squares of the specific quadratic forms is needed, and its mean is `O(m)`.) -/
theorem quadSum_tail {d m : ℕ} (hd : 0 < d) (hm : m ≠ 0) (hup : (m : ℝ) ≤ (d : ℝ) ^ 2) {t : ℝ}
    (ht : 0 < t) :
    gaussianSample d m {v | t * (m : ℝ) < quadSum v} ≤ ENNReal.ofReal (452 / t) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hmR : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  let μ := gaussianSample d m
  let U : (Fin m → Fin d → ℝ) → ℝ := fun v =>
    2 * ((d : ℝ)⁻¹) ^ 4 * (rowSumSq v + m * (centeredTraceSum v) ^ 2)
  have hUnn : ∀ v, 0 ≤ U v := fun v => by
    have : 0 ≤ rowSumSq v := Finset.sum_nonneg fun r _ => sq_nonneg _
    dsimp only [U]; positivity
  have hUint : Integrable U μ := by
    have hpoly : IsPolyFn U := by
      have h := (rowSumSq_isPolyFn (d := d) (m := m)).add
        ((IsPolyFn.const (m : ℝ)).mul ((centeredTraceSum_isPolyFn (d := d) (m := m)).pow 2))
      exact (IsPolyFn.const (2 * ((d : ℝ)⁻¹) ^ 4)).mul h
    exact hpoly.integrable
  have hEU : (∫ v, U v ∂μ) ≤ 452 * m := by
    have h1 : (∫ v, U v ∂μ) = 2 * ((d : ℝ)⁻¹) ^ 4 *
        ((∫ v, rowSumSq v ∂μ) + m * (∫ v, (centeredTraceSum v) ^ 2 ∂μ)) := by
      dsimp only [U]
      rw [integral_const_mul, integral_add, integral_const_mul]
      · exact (rowSumSq_isPolyFn).integrable
      · exact ((IsPolyFn.const (m : ℝ)).mul (centeredTraceSum_isPolyFn.pow 2)).integrable
    rw [h1, integral_rowSumSq hd.ne', integral_centeredTraceSum_sq hd]
    have hR4 : WishartProjection.rowFourthMoment d - ((d : ℝ) ^ 2 + d) ^ 2 - 4 * d * (d + 1) ≤
        212 * (d : ℝ) ^ 4 := by
      have := WishartProjection.rowFourthMoment_le hd
      nlinarith [sq_nonneg ((d : ℝ) ^ 2 + d), mul_pos hdR (add_pos hdR one_pos)]
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hinv : ((d : ℝ)⁻¹) ^ 4 * (d : ℝ) ^ 4 = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hdR.ne', one_pow]
    have hbound : (m : ℝ) * ((d : ℝ) ^ 2 + d) ^ 2 + 2 * d * (d + 1) * (m : ℝ) ^ 2 + 2 * d * (d + 1) * m +
        m * (WishartProjection.rowFourthMoment d - ((d : ℝ) ^ 2 + d) ^ 2 - 4 * d * (d + 1)) +
        m * (2 * d * m) ≤ 226 * (m : ℝ) * (d : ℝ) ^ 4 := by
      have h2 : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 4 := pow_le_pow_right₀ hd1 (by norm_num)
      have h3 : (d : ℝ) ^ 3 ≤ (d : ℝ) ^ 4 := pow_le_pow_right₀ hd1 (by norm_num)
      have h4 : (m : ℝ) * (m : ℝ) ≤ (m : ℝ) * (d : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hup hmR.le
      nlinarith [mul_le_mul_of_nonneg_left hR4 hmR.le, mul_nonneg hmR.le (sub_nonneg.mpr h2),
        mul_nonneg hmR.le (sub_nonneg.mpr h3), mul_nonneg hmR.le hdR.le, mul_nonneg hmR.le (sq_nonneg (d : ℝ)),
        mul_nonneg hmR.le (pow_nonneg hdR.le 3), mul_nonneg hmR.le (pow_nonneg hdR.le 4)]
    calc 2 * ((d : ℝ)⁻¹) ^ 4 * ((m : ℝ) * ((d : ℝ) ^ 2 + d) ^ 2 + 2 * d * (d + 1) * (m : ℝ) ^ 2 +
          2 * d * (d + 1) * m + m * (WishartProjection.rowFourthMoment d - ((d : ℝ) ^ 2 + d) ^ 2 -
            4 * d * (d + 1)) + m * (2 * d * m))
        ≤ 2 * ((d : ℝ)⁻¹) ^ 4 * (226 * (m : ℝ) * (d : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = 452 * m := by rw [show 2 * ((d : ℝ)⁻¹) ^ 4 * (226 * (m : ℝ) * (d : ℝ) ^ 4) =
            452 * m * (((d : ℝ)⁻¹) ^ 4 * (d : ℝ) ^ 4) by ring, hinv, mul_one]
  let E := {v | t * (m : ℝ) ≤ U v}
  have hsub : {v | t * (m : ℝ) < quadSum v} ⊆ E := fun v hv =>
    (le_of_lt hv).trans (quadSum_le hd hm v)
  have hmark : (t * (m : ℝ)) * μ.real E ≤ ∫ v, U v ∂μ :=
    mul_meas_ge_le_integral_of_nonneg (.of_forall hUnn) hUint _
  refine (measure_mono hsub).trans ((ofReal_measureReal (measure_ne_top μ E)).symm.le.trans
    (ENNReal.ofReal_le_ofReal ?_))
  rw [le_div_iff₀ ht]
  have hmt : 0 < t * (m : ℝ) := mul_pos ht hmR
  nlinarith [mul_nonneg hmt.le (measureReal_nonneg (μ := μ) (s := E))]

/-- `(G·(c·1))_r = c·(v_rᵀΔv_r + (m/d)|v_r|²)`: the Gram operator applied to a constant vector, with
`Σ_s (v_r·v_s)² = v_rᵀ S v_r` and `S = Σ_s v_s v_sᵀ = Δ + (m/d) I`. -/
theorem gram_mulVec_const {d m : ℕ} (v : Fin m → Fin d → ℝ) (c : ℝ) (r : Fin m) :
    (gramMatrix v *ᵥ fun _ => c) r =
      c * (quadForm v r + ((m : ℝ) / d) * (v r ⬝ᵥ v r)) := by
  have hS : ∀ a b : Fin d, wishartDelta v a b + ((m : ℝ) / d) * (if a = b then 1 else 0) =
      ∑ s, v s a * v s b := by
    intro a b
    simp [wishartDelta, liftMap_apply, Matrix.sum_apply, Matrix.one_apply, Matrix.vecMulVec_apply]
  have h1 : (gramMatrix v *ᵥ fun _ => c) r = c * ∑ s, (v r ⬝ᵥ v s) ^ 2 := by
    simp only [Matrix.mulVec, dotProduct, gramMatrix, Matrix.of_apply]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  have h2 : ∑ s, (v r ⬝ᵥ v s) ^ 2 = ∑ a, ∑ b, v r a * (∑ s, v s a * v s b) * v r b := by
    simp only [dotProduct, sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => by ring
  have h3 : ∑ a, ∑ b, v r a * (∑ s, v s a * v s b) * v r b =
      quadForm v r + ((m : ℝ) / d) * (v r ⬝ᵥ v r) := by
    simp only [← hS, quadForm, dotProduct, mul_add, add_mul, Finset.sum_add_distrib]
    congr 1
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp [Finset.sum_ite_eq]
    refine Finset.sum_congr rfl fun a _ => by ring
  rw [h1, h2, h3]

/-- **The spiked-Gram bound (deterministic part).** If `‖G⁻¹‖ ≤ 100` and `Σ_r (v_rᵀΔv_r)² ≤ t·m`, with
`d²/8 ≤ m`, then `‖G⁻¹b‖ ≤ 3 + 300√t` for `b_r = |v_r|²`, although `‖b‖ ≈ d/2`.

With `c₀ = (d/m)·1`, `G c₀ = b + r` and `r_r = (d/m)·v_rᵀΔv_r` (`gram_mulVec_const`), so
`c₀ − G⁻¹b = G⁻¹ r`; then `‖c₀‖² = d²/m ≤ 8` and `‖r‖² ≤ (d/m)² t m ≤ 8t`. -/
theorem spiked_gram_bound {d m : ℕ} (hd : 0 < d) (hlow : (d : ℝ) ^ 2 / 8 ≤ m)
    (v : Fin m → Fin d → ℝ) (hunit : IsUnit (gramMatrix v).det)
    (hinv : ‖(gramMatrix v)⁻¹‖ ≤ 100) {t : ℝ} (ht : 0 ≤ t) (hq : quadSum v ≤ t * m) :
    euclidean ((gramMatrix v)⁻¹ *ᵥ fun r => v r ⬝ᵥ v r) ≤ 3 + 300 * Real.sqrt t := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hmR : (0 : ℝ) < m := by nlinarith [sq_pos_of_pos hdR]
  set G := gramMatrix v with hG
  set b : Fin m → ℝ := fun r => v r ⬝ᵥ v r with hb
  set c₀ : Fin m → ℝ := fun _ => (d : ℝ) / m with hc₀
  set r : Fin m → ℝ := fun i => ((d : ℝ) / m) * quadForm v i with hr
  have hGc₀ : G *ᵥ c₀ = b + r := by
    ext i
    rw [hG, hc₀, gram_mulVec_const v ((d : ℝ) / m) i]
    simp only [Pi.add_apply, hb, hr]
    field_simp
    ring
  have hGinv : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv _ hunit
  have hinvG : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul _ hunit
  set c := G⁻¹ *ᵥ b with hc
  have hGc : G *ᵥ c = b := by rw [hc, Matrix.mulVec_mulVec, hGinv, Matrix.one_mulVec]
  have hdiff : c₀ - c = G⁻¹ *ᵥ r := by
    have : G *ᵥ (c₀ - c) = r := by rw [Matrix.mulVec_sub, hGc₀, hGc]; abel
    calc c₀ - c = (G⁻¹ * G) *ᵥ (c₀ - c) := by rw [hinvG, Matrix.one_mulVec]
      _ = G⁻¹ *ᵥ (G *ᵥ (c₀ - c)) := by rw [Matrix.mulVec_mulVec]
      _ = _ := by rw [this]
  -- sizes
  have hN₀ : c₀ ⬝ᵥ c₀ ≤ 8 := by
    simp only [hc₀, dotProduct, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : (m : ℝ) * ((d : ℝ) / m * ((d : ℝ) / m)) = (d : ℝ) ^ 2 / m := by field_simp
    rw [this, div_le_iff₀ hmR]
    nlinarith
  have hNr : r ⬝ᵥ r ≤ 8 * t := by
    have h1 : r ⬝ᵥ r = ((d : ℝ) / m) ^ 2 * quadSum v := by
      simp only [hr, dotProduct, quadSum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h1]
    calc ((d : ℝ) / m) ^ 2 * quadSum v ≤ ((d : ℝ) / m) ^ 2 * (t * m) :=
          mul_le_mul_of_nonneg_left hq (sq_nonneg _)
      _ = t * ((d : ℝ) ^ 2 / m) := by field_simp
      _ ≤ t * 8 := mul_le_mul_of_nonneg_left (by rw [div_le_iff₀ hmR]; nlinarith) ht
      _ = 8 * t := by ring
  have he₀ : euclidean c₀ ≤ 3 := by
    rw [← Real.sqrt_sq (euclidean_nonneg c₀), euclidean_sq]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
  have her : euclidean r ≤ 3 * Real.sqrt t := by
    rw [← Real.sqrt_sq (euclidean_nonneg r), euclidean_sq]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    calc r ⬝ᵥ r ≤ 8 * t := hNr
      _ ≤ (3 * Real.sqrt t) ^ 2 := by rw [mul_pow, Real.sq_sqrt ht]; nlinarith
  have hcdiff : euclidean (c₀ - c) ≤ 100 * euclidean r := by
    rw [hdiff]
    have hmain := CompressedLiftGram.dotProduct_mulVec_self_le_l2_opNorm G⁻¹ r
    rw [← Real.sqrt_sq (euclidean_nonneg (G⁻¹ *ᵥ r)), euclidean_sq]
    have h2 : ‖G⁻¹‖ ^ 2 ≤ 100 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hinv 2
    have : (G⁻¹ *ᵥ r) ⬝ᵥ (G⁻¹ *ᵥ r) ≤ (100 * euclidean r) ^ 2 := by
      calc _ ≤ ‖G⁻¹‖ ^ 2 * (r ⬝ᵥ r) := hmain
        _ ≤ 100 ^ 2 * (r ⬝ᵥ r) := mul_le_mul_of_nonneg_right h2 (by
            rw [← euclidean_sq]; exact sq_nonneg _)
        _ = (100 * euclidean r) ^ 2 := by rw [mul_pow, euclidean_sq]
    exact Real.sqrt_le_iff.mpr ⟨by positivity [euclidean_nonneg r], this⟩
  have htri : euclidean c ≤ euclidean c₀ + euclidean (c₀ - c) := by
    have : c = c₀ - (c₀ - c) := by abel
    calc euclidean c = euclidean (c₀ - (c₀ - c)) := by rw [← this]
      _ ≤ _ := by
        unfold euclidean
        rw [show WithLp.toLp 2 (c₀ - (c₀ - c)) = WithLp.toLp 2 c₀ - WithLp.toLp 2 (c₀ - c) from rfl]
        exact norm_sub_le _ _
  calc euclidean c ≤ euclidean c₀ + euclidean (c₀ - c) := htri
    _ ≤ 3 + 100 * (3 * Real.sqrt t) := add_le_add he₀ (hcdiff.trans (mul_le_mul_of_nonneg_left her (by norm_num)))
    _ = 3 + 300 * Real.sqrt t := by ring

/-! ## B. The horizontal estimate -/

/-- The coefficient family of the primal witness at the near-optimal degree. -/
noncomputable def primalFamily (ε : ℝ) (d : ℕ) : ℕ → ℝ := primalActivationCoefficients (degree ε d)

/-- The coefficient family of the dual witness: the same activation, rescaled by `ρ = (1−γ)/γ` at the
aspect `γ` of the sample sequence `m`. -/
noncomputable def dualFamily (ε : ℝ) (m : ℕ → ℕ) (d : ℕ) : ℕ → ℝ :=
  dualActivationCoefficients (degree ε d) (dualRatio (aspect d (m d)))

/-- The horizontal source of the near-optimal witness of the family `c`. -/
noncomputable def source (ε : ℝ) (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ) (d : ℕ) : FramedCombination :=
  properHorizontalPolynomial (activationCoefficients (degree ε d)) (12 * degree ε d + 2)
    (retainedWith ε c S d)

/-- The calibrated primal sample size at the near-optimal degree: the largest `m` with
`aspect · mass ≤ 1 − aspect`, rounded as in `quantitative/calibration`. -/
noncomputable def primalSample (ε : ℝ) (d : ℕ) : ℕ :=
  calibratedSampleSize (activationMass fun x => (positiveLocalizedActivation (degree ε d)).eval x) d

/-- The truncation tail exponent `M = 4/κ`, chosen so that `K^(−M) ≤ d⁻⁴`. -/
noncomputable def truncationExponent (ε : ℝ) : ℝ := 4 / exponent ε

/-- The hereditary cutoff constant `16128 (M + 1)` of `sharpened_hereditary_truncation_explicit`. -/
noncomputable def truncationConstant (ε : ℝ) : ℝ := 16128 * (truncationExponent ε + 1)

/-- The tree-size cutoff of the near-optimal witnesses. -/
noncomputable def cutoff (ε : ℝ) (d : ℕ) : ℕ :=
  localizedSizeCutoff (truncationConstant ε) (degree ε d)

theorem truncationExponent_nonneg {ε : ℝ} (hε' : ε < 1 / 2) : 0 ≤ truncationExponent ε :=
  div_nonneg (by norm_num) (exponent_pos hε').le

theorem truncationConstant_succ_pos {ε : ℝ} (hε' : ε < 1 / 2) : 0 ≤ truncationConstant ε + 1 := by
  unfold truncationConstant
  have := truncationExponent_nonneg hε'
  positivity

/-- The cutoff is at most a constant multiple of the degree. -/
theorem cutoff_le {ε : ℝ} (hε' : ε < 1 / 2) (d : ℕ) :
    (cutoff ε d : ℝ) ≤ (truncationConstant ε + 1) * (degree ε d : ℝ) := by
  have hC : 0 ≤ truncationConstant ε := by
    unfold truncationConstant
    have := truncationExponent_nonneg hε'
    positivity
  have h := (localizedSizeCutoff_bounds hC (degree ε d)).2
  rcases Nat.eq_zero_or_pos (degree ε d) with hk | hk
  · have : (cutoff ε d : ℝ) = 0 := by
      unfold cutoff; rw [hk]; simp [localizedSizeCutoff]
    rw [this]; simp [hk]
  · have hk1 : (1 : ℝ) ≤ degree ε d := by exact_mod_cast hk
    change (cutoff ε d : ℝ) ≤ _ at h
    nlinarith

/-- The hereditary truncation holds at every large degree, with a tail `K^(−M) ≤ d⁻⁴ ≤ 1/(6d)`. -/
theorem truncation_eventually {ε : ℝ} (hε' : ε < 1 / 2) :
    ∀ᶠ d : ℕ in atTop,
      SharpenedTruncation (degree ε d) (truncationConstant ε) (truncationExponent ε) ∧
      3 * ((degree ε d : ℕ) : ℝ) ^ (-truncationExponent ε) ≤ 1 / (2 * (d : ℝ)) := by
  have hM := truncationExponent_nonneg hε'
  have hκ := exponent_pos hε'
  filter_upwards [(degree_tendsto hε').eventually
      (sharpened_hereditary_truncation_explicit hM), eventually_ge_atTop 2] with d ht hd
  refine ⟨ht, ?_⟩
  have hd1 : 1 ≤ d := by omega
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨h1, _⟩ := degree_bounds hε' hd1
  have hx : 0 < (d : ℝ) ^ exponent ε := Real.rpow_pos_of_pos hd0 _
  have hK : ((degree ε d : ℕ) : ℝ) ^ (-truncationExponent ε) ≤ ((d : ℝ) ^ exponent ε) ^ (-truncationExponent ε) :=
    Real.rpow_le_rpow_of_nonpos hx h1 (by linarith)
  have hpow : ((d : ℝ) ^ exponent ε) ^ (-truncationExponent ε) = (d : ℝ) ^ (-4 : ℝ) := by
    rw [← Real.rpow_mul hd0.le]
    congr 1
    unfold truncationExponent
    field_simp
  have hd4 : (d : ℝ) ^ (-4 : ℝ) = ((d : ℝ) ^ 4)⁻¹ := by
    rw [Real.rpow_neg hd0.le]; norm_cast
  rw [hpow, hd4] at hK
  have : 3 * ((d : ℝ) ^ 4)⁻¹ ≤ 1 / (2 * (d : ℝ)) := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hd2 3, pow_pos hd0 3]
  linarith

/-- B4: first-exit truncation of the primal witness. A cutoff `S ≤ C·K` exists whose retained
expansion has leading variance in `[1 − 1/d, 1]` at the calibrated primal aspect, so that the omitted
part is negligible (`SharpenedTruncation`, `sharpened_hereditary_truncation_explicit`, with the tail
exponent `M = 4/κ`; the cutoff constant `16128 (M+1)` depends on `ε`). -/
theorem truncation_near_optimal {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) :
    ∃ (C : ℝ) (S : ℕ → ℕ), (∀ d, (S d : ℝ) ≤ C * (degree ε d : ℝ)) ∧
      ∀ᶠ d : ℕ in atTop,
        1 - 1 / (d : ℝ) ≤
          leadingVariance (aspect d (primalSample ε d)) (retainedWith ε (primalFamily ε) S d) ∧
        leadingVariance (aspect d (primalSample ε d)) (retainedWith ε (primalFamily ε) S d) ≤ 1 := by
  refine ⟨truncationConstant ε + 1, cutoff ε, cutoff_le hε', ?_⟩
  have hκ := exponent_pos hε'
  have hbig := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 5 / 6)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hbig2 := tendsto_natCast_atTop_atTop (R := ℝ)
  let Mx : ℝ := 1 + activationGapConstant / 8
  let c1 : ℝ := 4 * (truncationConstant ε + 1) * (2 + activationGapConstant / 8)
  filter_upwards [truncation_eventually hε', eventually_ge_atTop 1,
    hbig.eventually_ge_atTop (2 * c1), hbig2.eventually_ge_atTop (2 * (2 + activationGapConstant / 8))]
    with d ht hd1 hbg hd2
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hd1' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  obtain ⟨htrunc, htail⟩ := ht
  obtain ⟨hxK, hK2⟩ := degree_bounds hε' hd1
  have hxpos : 0 < (d : ℝ) ^ exponent ε := Real.rpow_pos_of_pos hd0 _
  have hk : 1 ≤ degree ε d := by
    have : (1 : ℝ) ≤ (degree ε d : ℝ) :=
      (Real.one_le_rpow hd1' hκ.le).trans hxK
    exact_mod_cast this
  have hkR : (1 : ℝ) ≤ degree ε d := by exact_mod_cast hk
  set A := activationMass fun x => (positiveLocalizedActivation (degree ε d)).eval x with hA
  have hAle : A ≤ Mx := by
    have h := activation_mass_le hk
    have hinv : (((degree ε d : ℕ) : ℝ) ^ 3)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_pow₀ hkR)
    have hg : 0 ≤ activationGapConstant / 8 := by norm_num [activationGapConstant]
    calc A ≤ _ := h
      _ ≤ 1 + 4 * (activationGapConstant / 8) * 1 / 4 := by gcongr
      _ = Mx := by simp only [Mx]; ring
  have hA1 : 0 ≤ A := by
    have := positiveLocalizedActivation_gap_nonneg (degree ε d); linarith
  have hmass : 2 * (1 + A) ≤ (d : ℝ) ^ 2 := by
    have : 2 * (1 + A) ≤ 2 * (2 + activationGapConstant / 8) := by simp only [Mx] at hAle; linarith
    nlinarith [hd2, hd1']
  have hmain := htrunc.primalMass d (by omega) hmass
  simp only at hmain
  obtain ⟨hlo, hhi⟩ := hmain
  refine ⟨?_, hhi⟩
  -- the rounding term is at most `1/(2d)`
  have hround : (cutoff ε d : ℝ) * (2 * (1 + A) / (d : ℝ) ^ 2) ≤ 1 / (2 * (d : ℝ)) := by
    have hS := cutoff_le hε' d
    have hCp := truncationConstant_succ_pos hε'
    have hS' : (cutoff ε d : ℝ) ≤ (truncationConstant ε + 1) * (2 * (d : ℝ) ^ exponent ε) :=
      hS.trans (mul_le_mul_of_nonneg_left hK2 hCp)
    have hx6 : (d : ℝ) ^ exponent ε ≤ (d : ℝ) ^ (1 / 6 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hd1' (by unfold exponent; linarith)
    have hnum : (cutoff ε d : ℝ) * (2 * (1 + A)) ≤ c1 * (d : ℝ) ^ (1 / 6 : ℝ) := by
      have h1 : (cutoff ε d : ℝ) ≤ (truncationConstant ε + 1) * (2 * (d : ℝ) ^ (1 / 6 : ℝ)) :=
        hS'.trans (mul_le_mul_of_nonneg_left (by gcongr) hCp)
      have h2 : 2 * (1 + A) ≤ 2 * (2 + activationGapConstant / 8) := by
        simp only [Mx] at hAle; linarith
      calc (cutoff ε d : ℝ) * (2 * (1 + A))
          ≤ ((truncationConstant ε + 1) * (2 * (d : ℝ) ^ (1 / 6 : ℝ))) *
              (2 * (2 + activationGapConstant / 8)) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = c1 * (d : ℝ) ^ (1 / 6 : ℝ) := by simp only [c1]; ring
    have h56 : (d : ℝ) ^ (5 / 6 : ℝ) * (d : ℝ) ^ (1 / 6 : ℝ) = d := by
      rw [← Real.rpow_add hd0]; norm_num
    have hbg' : 2 * c1 ≤ (d : ℝ) ^ (5 / 6 : ℝ) := hbg
    have hd2' : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
    rw [← mul_div_assoc, div_le_div_iff₀ hd2' (by positivity)]
    have hpos : 0 ≤ (d : ℝ) ^ (1 / 6 : ℝ) := Real.rpow_nonneg hd0.le _
    nlinarith [mul_le_mul_of_nonneg_right hbg' hpos, h56, hnum, hd0]
  have hrw : (retained (primalActivationCoefficients (degree ε d)) (degree ε d) (12 * degree ε d + 2)
      (cutoff ε d)) = retainedWith ε (primalFamily ε) (cutoff ε) d := rfl
  have hlo' : 1 - 3 * ((degree ε d : ℕ) : ℝ) ^ (-truncationExponent ε) -
      (cutoff ε d : ℝ) * (2 * (1 + A) / (d : ℝ) ^ 2) ≤
      leadingVariance (aspect d (primalSample ε d)) (retainedWith ε (primalFamily ε) (cutoff ε) d) := hlo
  have : 1 / (d : ℝ) = 1 / (2 * (d : ℝ)) + 1 / (2 * (d : ℝ)) := by field_simp; ring
  linarith [hlo', htail, hround]

/-- The former uniform collision-moment proposal, retained as an explicit
hypothesis for the Markov and union-bound calculations. At ε = 1/8 the
level-one sixteenth moment of the primal witness has a floor of order
d^(-7), whereas this proposal allows only d^(-17/2) times polylogs.
See roadmap/collision_moment_floor.lean. -/
def CollisionMomentBudget (ε : ℝ) (m S : ℕ → ℕ) (c : ℕ → ℕ → ℝ) : Prop :=
  ∀ p : ℕ, 1 ≤ p →
    ∃ B : ℝ, ∀ᶠ d : ℕ in atTop, ∀ s ∈ Finset.Ico 1 (levels ε d),
        ∫ v, (((randomCollisionPart (retainedWith ε c S d) s v) *
              (randomCollisionPart (retainedWith ε c S d) s v).transpose) ^ (2 * p)).trace
          ∂gaussianSample d (m d) ≤
        2 * (d : ℝ) ^ (-(1 / 4 : ℝ)) *
          (B * Real.log d ^ B * ((degree ε d : ℕ) : ℝ) ^ (-(4 + 12 * ε))) ^ (4 * (p - 1))

/-! ## The fourth-moment case at the current degree (proved)

The only instance of B1 that the existing proof reaches: `q = 2` at the degree `⌈d^(1/209)⌉` of
`main.lean`, where B1 reads `∫ tr((AAᵀ)²) ≤ 2·d^(−1/4)` (the factor `ρ^(2(q−2))` is `1`). It is proved
here from `native_fourth_bound`. The proof uses the profile volume bound `N ≤ d^(1/100)`
(`horizontalProfileVolume_bound`), which is exactly what fails at `K = d^(1/6)`. -/

section Current

open EllipsoidFitting.Graph.HorizontalPins EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

/-- **Proved.** At the current degree every level of the retained expansion has fourth trace moment
at most `2 d^(−1/4)`, at any sample size `m` with `d² ≤ 8m ≤ 8d²` and `2N ≤ m`. -/
theorem collision_fourth_moment_current (m : ℕ → ℕ) (c : ℕ → ℕ → ℝ)
    (hm : ∀ᶠ d : ℕ in atTop, d ^ 2 ≤ 8 * m d ∧ m d ≤ d ^ 2 ∧ 2 * horizontalProfileVolume d ≤ m d)
    (hc : ∀ᶠ d : ℕ in atTop, c d 1 = 0)
    (hv : ∀ᶠ d : ℕ in atTop, leadingVariance (aspect d (m d))
      (retained (c d) (polynomialDegree d) (12 * polynomialDegree d + 2) (polynomialWitness.size d)) ≤ 1)
    (hγ : ∀ᶠ d : ℕ in atTop, 0 ≤ aspect d (m d) ∧ (m d : ℝ) / (d : ℝ) ^ 2 ≤ aspect d (m d) / 2) :
    ∀ᶠ d : ℕ in atTop, 1 ≤ d ∧ ∀ s ∈ Finset.Ico 1 (polynomialEscapeLength polynomialDegree d),
      (∫ v : Fin (m d) → Fin d → ℝ,
        (((randomCollisionPart (retained (c d) (polynomialDegree d) (12 * polynomialDegree d + 2)
              (polynomialWitness.size d)) s v) *
          (randomCollisionPart (retained (c d) (polynomialDegree d) (12 * polynomialDegree d + 2)
              (polynomialWitness.size d)) s v).transpose) ^ 2).trace ∂gaussianSample d (m d)) ≤
        2 * (d : ℝ) ^ (-(1 / 4 : ℝ)) := by
  have hlarge := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [horizontalProfile_sample_dimensions, horizontalProfileVolume_bound,
      hlarge.eventually_ge_atTop ((2 : ℝ) ^ 440), hm, hc, hv, hγ] with d hd hvol hbig hm hc hv hγ
  refine ⟨hd.1, fun s hs => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by have := (Finset.mem_Ico.mp hs).1; omega : s ≠ 0)
  let f := retained (c d) (polynomialDegree d) (12 * polynomialDegree d + 2) (polynomialWitness.size d)
  have hmass : VerticalTailVariance.orderedMass (aspect d (m d)) f ≤ 1 := by
    rwa [retained_leadingVariance_eq _ _ _ _ hc] at hv
  have hlen : 2 * ((n + 1) * polynomialWitness.size d) + 1 ≤ horizontalProfileVolume d := by
    have hJ := (Finset.mem_Ico.mp hs).2
    unfold horizontalProfileVolume
    rw [Nat.mul_comm (n + 1) (polynomialWitness.size d), ← Nat.mul_assoc]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
  have key := collision_fourth_eq_wick_sum (d := d) (m := m d) f n
  refine key.le.trans ?_
  exact (Finset.sum_le_sum fun C _ => Finset.sum_le_sum fun X _ => le_abs_self _).trans
    (native_fourth_bound hd.1 hd.2.1 hm.1 hm.2.1 hm.2.2 hd.2.2.1 hvol hbig hγ.1 hγ.2 f
      (retained_support_proper _ _ _ _ hc) (retained_support_cost _ _ _ _) hmass hlen)

end Current

theorem aux_alg2 (q u D b : ℝ) (hq : 0 < q) (n : ℕ) :
    2 * D * (b * (q⁻¹ * u)) ^ n / (q⁻¹ / 2) ^ (n + 4) = 32 * q ^ 4 * D * (2 * b * u) ^ n := by
  have hq0 : q ≠ 0 := hq.ne'
  simp only [div_pow, mul_pow, inv_pow]
  field_simp
  ring

/-- The arithmetic of B2: a moment of order `4p` with `12εκ(p−1) ≥ A+7` gives failure probability
`d^(−A)`. With `q = K^(4+6ε)`, `u = K^(−6ε)` and `n = 4(p−1)` the ratio is
`32 q⁴ d^(−1/4) (2|B|(log d)^B u)^n`, with `q⁴ ≤ 2²⁸ d⁵` and `2|B|(log d)^B u ≤ d^(−3εκ)`. -/
theorem tail_arith {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) (B A : ℝ) (p : ℕ) (hp1 : 1 ≤ p)
    (hp : A + 7 ≤ 12 * ε * exponent ε * ((p : ℝ) - 1)) :
    ∀ᶠ d : ℕ in atTop,
      2 * (d : ℝ) ^ (-(1 / 4 : ℝ)) *
          (B * Real.log d ^ B * ((degree ε d : ℕ) : ℝ) ^ (-(4 + 12 * ε))) ^ (4 * (p - 1)) /
        (collisionRadius ε d / 2) ^ (4 * p) ≤ (d : ℝ) ^ (-A) := by
  have hκ := exponent_pos hε'
  have hκ6 : exponent ε ≤ 1 / 6 := by unfold exponent; linarith
  have hη : 0 < 3 * ε * exponent ε := by positivity
  have hlogB := ((isLittleO_log_rpow_rpow_atTop B hη).comp_tendsto
    tendsto_natCast_atTop_atTop).bound (show 0 < (2 * |B| + 1)⁻¹ by positivity)
  have hbig := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [hlogB, eventually_ge_atTop 1, hbig.eventually_ge_atTop ((2 : ℝ) ^ 33)]
    with d hL hd1 hd33
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hd1' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  obtain ⟨hxK, hK2⟩ := degree_bounds hε' hd1
  have hxpos : 0 < (d : ℝ) ^ exponent ε := Real.rpow_pos_of_pos hd0 _
  have hKpos : (0 : ℝ) < ((degree ε d : ℕ) : ℝ) := hxpos.trans_le hxK
  have hK1 : (1 : ℝ) ≤ ((degree ε d : ℕ) : ℝ) :=
    (Real.one_le_rpow hd1' hκ.le).trans hxK
  have hlog0 : 0 ≤ Real.log d := Real.log_nonneg hd1'
  have hLp0 : 0 ≤ Real.log d ^ B := Real.rpow_nonneg hlog0 _
  have hLp2 : 2 * |B| * Real.log d ^ B ≤ (d : ℝ) ^ (3 * ε * exponent ε) := by
    simp only [Function.comp_apply, Real.norm_of_nonneg hLp0,
      Real.norm_of_nonneg (Real.rpow_nonneg hd0.le _)] at hL
    have h1 : 2 * |B| * Real.log d ^ B ≤
        2 * |B| * ((2 * |B| + 1)⁻¹ * (d : ℝ) ^ (3 * ε * exponent ε)) :=
      mul_le_mul_of_nonneg_left hL (by positivity)
    have h2 : 2 * |B| * (2 * |B| + 1)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]; linarith [abs_nonneg B]
    calc _ ≤ _ := h1
      _ = (2 * |B| * (2 * |B| + 1)⁻¹) * (d : ℝ) ^ (3 * ε * exponent ε) := by ring
      _ ≤ 1 * (d : ℝ) ^ (3 * ε * exponent ε) :=
          mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hd0.le _)
      _ = _ := one_mul _
  set K : ℝ := ((degree ε d : ℕ) : ℝ) with hK
  set u : ℝ := K ^ (-(6 * ε)) with hu
  have hu0 : 0 ≤ u := Real.rpow_nonneg hKpos.le _
  have hule : u ≤ (d : ℝ) ^ (-(6 * ε * exponent ε)) := by
    calc u ≤ ((d : ℝ) ^ exponent ε) ^ (-(6 * ε)) :=
          Real.rpow_le_rpow_of_nonpos hxpos hxK (by linarith)
      _ = _ := by rw [← Real.rpow_mul hd0.le]; congr 1; ring
  have hw : 2 * |B| * Real.log d ^ B * u ≤ (d : ℝ) ^ (-(3 * ε * exponent ε)) := by
    calc _ ≤ (d : ℝ) ^ (3 * ε * exponent ε) * (d : ℝ) ^ (-(6 * ε * exponent ε)) :=
          mul_le_mul hLp2 hule hu0 (Real.rpow_nonneg hd0.le _)
      _ = _ := by rw [← Real.rpow_add hd0]; congr 1; ring
  set q : ℝ := K ^ (4 + 6 * ε) with hq
  have hqpos : 0 < q := Real.rpow_pos_of_pos hKpos _
  have hcol : collisionRadius ε d = q⁻¹ := by
    unfold collisionRadius
    rw [Real.rpow_neg hKpos.le]
  have hrho : K ^ (-(4 + 12 * ε)) = q⁻¹ * u := by
    rw [hq, hu, ← Real.rpow_neg hKpos.le, ← Real.rpow_add hKpos]; congr 1; ring
  have hn : 4 * p = 4 * (p - 1) + 4 := by omega
  have hev : Even (4 * (p - 1)) := ⟨2 * (p - 1), by omega⟩
  have hE : 2 * (d : ℝ) ^ (-(1 / 4 : ℝ)) *
        (B * Real.log d ^ B * K ^ (-(4 + 12 * ε))) ^ (4 * (p - 1)) /
        (collisionRadius ε d / 2) ^ (4 * p) =
      32 * q ^ 4 * (d : ℝ) ^ (-(1 / 4 : ℝ)) * (2 * |B| * Real.log d ^ B * u) ^ (4 * (p - 1)) := by
    rw [hcol, hrho, hn, show B * Real.log d ^ B * (q⁻¹ * u) = B * (Real.log d ^ B * (q⁻¹ * u)) by ring,
      ← Even.pow_abs hev (B * (Real.log d ^ B * (q⁻¹ * u))), abs_mul, abs_mul,
      abs_of_nonneg hLp0, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hqpos.le) hu0)]
    have h := aux_alg2 q u ((d : ℝ) ^ (-(1 / 4 : ℝ))) (|B| * Real.log d ^ B) hqpos (4 * (p - 1))
    rw [show 2 * |B| * Real.log d ^ B * u = 2 * (|B| * Real.log d ^ B) * u by ring]
    rw [show |B| * (Real.log d ^ B * (q⁻¹ * u)) = (|B| * Real.log d ^ B) * (q⁻¹ * u) by ring]
    exact h
  rw [hE]
  -- `q⁴ ≤ 2²⁸ d⁵`
  have hq7 : q ≤ K ^ 7 := by
    have : K ^ (4 + 6 * ε) ≤ K ^ (7 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hK1 (by linarith)
    rwa [show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
  have hq4 : q ^ 4 ≤ 2 ^ 28 * (d : ℝ) ^ (5 : ℝ) := by
    calc q ^ 4 ≤ (K ^ 7) ^ 4 := pow_le_pow_left₀ hqpos.le hq7 4
      _ = K ^ 28 := by ring
      _ ≤ (2 * (d : ℝ) ^ exponent ε) ^ 28 := pow_le_pow_left₀ hKpos.le hK2 28
      _ = 2 ^ 28 * (d : ℝ) ^ (28 * exponent ε) := by
          rw [mul_pow, ← Real.rpow_natCast ((d : ℝ) ^ exponent ε), ← Real.rpow_mul hd0.le]
          congr 2; push_cast; ring
      _ ≤ 2 ^ 28 * (d : ℝ) ^ (5 : ℝ) := by
          gcongr
          linarith
  have hwn : (2 * |B| * Real.log d ^ B * u) ^ (4 * (p - 1)) ≤
      (d : ℝ) ^ (-(3 * ε * exponent ε) * ((4 * (p - 1) : ℕ) : ℝ)) := by
    rw [Real.rpow_mul hd0.le, Real.rpow_natCast]
    exact pow_le_pow_left₀ (by positivity) hw _
  have hnr : ((4 * (p - 1) : ℕ) : ℝ) = 4 * ((p : ℝ) - 1) := by
    rw [Nat.cast_mul]; push_cast [Nat.cast_sub hp1]; ring
  rw [hnr] at hwn
  have hD : 0 ≤ (d : ℝ) ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg hd0.le _
  calc 32 * q ^ 4 * (d : ℝ) ^ (-(1 / 4 : ℝ)) * (2 * |B| * Real.log d ^ B * u) ^ (4 * (p - 1))
      ≤ 32 * (2 ^ 28 * (d : ℝ) ^ (5 : ℝ)) * (d : ℝ) ^ (-(1 / 4 : ℝ)) *
        (d : ℝ) ^ (-(3 * ε * exponent ε) * (4 * ((p : ℝ) - 1))) := by gcongr
    _ = 2 ^ 33 * (d : ℝ) ^ (5 + -(1 / 4 : ℝ) + -(3 * ε * exponent ε) * (4 * ((p : ℝ) - 1))) := by
        rw [Real.rpow_add hd0, Real.rpow_add hd0]; ring
    _ ≤ 2 ^ 33 * (d : ℝ) ^ (-A - 2) := by
        gcongr
        nlinarith [hp]
    _ ≤ (d : ℝ) * (d : ℝ) ^ (-A - 2) := by gcongr
    _ = (d : ℝ) ^ (-A - 1) := by
        calc (d : ℝ) * (d : ℝ) ^ (-A - 2) = (d : ℝ) ^ ((1 : ℝ) + (-A - 2)) := by
              rw [Real.rpow_add hd0, Real.rpow_one]
          _ = _ := by congr 1; ring
    _ ≤ (d : ℝ) ^ (-A) := Real.rpow_le_rpow_of_exponent_le hd1' (by linarith)

/-- Markov's inequality for the moment of order `4p` of one collision level. -/
theorem collision_markov (d m s p : ℕ) (hs : 1 ≤ s) (hp : 1 ≤ p) (f : DerivationTree →₀ ℝ)
    {r : ℝ} (hr : 0 < r) :
    gaussianSample d m {v | r < ‖randomCollisionPart f s v‖} ≤
      ENNReal.ofReal ((∫ v, (((randomCollisionPart f s v) * (randomCollisionPart f s v).transpose) ^ (2 * p)).trace
        ∂gaussianSample d m) / r ^ (4 * p)) := by
  let μ := gaussianSample d m
  let A := fun (v : Fin m → Fin d → ℝ) => randomCollisionPart f s v
  let T := fun v => ((A v * (A v).transpose) ^ (2 * p)).trace
  have hpoly (i j : Fin d) : IsPolyFn (fun v => A v i j) := by
    have hn := randomCollisionLevel_isPolyFn (d := d) (m := m) (n := s - 1) f false i j
    have hb := randomCollisionLevel_isPolyFn (d := d) (m := m) (n := s - 1) f true i j
    simpa only [A, randomCollisionPart, Matrix.add_apply, randomCollisionLevel, Bool.false_eq_true,
      ite_false, ite_true, show s - 1 + 1 = s by omega] using hn.add hb
  have hT : Integrable T μ := by
    apply (IsPolyFn.trace_pow (fun i j => ?_) (2 * p)).integrable
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact IsPolyFn.sum _ (fun k _ => (hpoly i k).mul (hpoly j k))
  have hpos (v : Fin m → Fin d → ℝ) : ‖A v‖ ^ (4 * p) ≤ T v :=
    norm_four_mul_le_trace_mul_transpose (A v) (q := p) (by omega)
  let E := {v | r ^ (4 * p) ≤ T v}
  have hsub : {v | r < ‖A v‖} ⊆ E := fun v hv =>
    (pow_le_pow_left₀ hr.le (le_of_lt hv) (4 * p)).trans (hpos v)
  have hmark : r ^ (4 * p) * μ.real E ≤ ∫ v, T v ∂μ :=
    mul_meas_ge_le_integral_of_nonneg
      (.of_forall fun v => (by positivity : 0 ≤ ‖A v‖ ^ (4 * p)).trans (hpos v)) hT _
  exact (measure_mono hsub).trans ((ofReal_measureReal (measure_ne_top μ E)).symm.le.trans
    (ENNReal.ofReal_le_ofReal ((le_div_iff₀ (by positivity)).mpr (by linarith only [hmark]))))

/-- B2: Markov at every level, from B1 at a fixed order `p ~ (A+5)/(2κ)`: the failure probability of
one level is `d^(−A)` for every `A`. -/
theorem collision_level_tail {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) (m : ℕ → ℕ)
    (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ) (hmoment : CollisionMomentBudget ε m S c)
    (A : ℝ) :
    ∀ᶠ d : ℕ in atTop, ∀ s ∈ Finset.Ico 1 (levels ε d),
      gaussianSample d (m d) {v | collisionRadius ε d / 2 <
        ‖randomCollisionPart (retainedWith ε c S d) s v‖} ≤ ENNReal.ofReal ((d : ℝ) ^ (-A)) := by
  have hκ := exponent_pos hε'
  let p : ℕ := ⌈(A + 7) / (12 * ε * exponent ε)⌉₊ + 2
  have hp1 : 1 ≤ p := by omega
  have hεκ : 0 < 12 * ε * exponent ε := by positivity
  have hp : A + 7 ≤ 12 * ε * exponent ε * ((p : ℝ) - 1) := by
    have h1 := Nat.le_ceil ((A + 7) / (12 * ε * exponent ε))
    have h2 : (A + 7) ≤ 12 * ε * exponent ε * (⌈(A + 7) / (12 * ε * exponent ε)⌉₊ : ℝ) := by
      rwa [div_le_iff₀ hεκ, mul_comm] at h1
    have : ((p : ℝ) - 1) ≥ (⌈(A + 7) / (12 * ε * exponent ε)⌉₊ : ℝ) := by
      simp only [p]; push_cast; linarith
    nlinarith
  obtain ⟨B, hB⟩ := hmoment p hp1
  filter_upwards [hB, tail_arith hε hε' B A p hp1 hp, eventually_ge_atTop 1,
    (degree_tendsto hε').eventually_ge_atTop 1] with d hmom hari hd hk
  intro s hs
  have hkpos : (0 : ℝ) < ((degree ε d : ℕ) : ℝ) := by exact_mod_cast hk
  have hr : 0 < collisionRadius ε d / 2 := by
    unfold collisionRadius; positivity
  refine (collision_markov d (m d) s p (Finset.mem_Ico.mp hs).1 hp1 _ hr).trans
    (ENNReal.ofReal_le_ofReal ?_)
  refine le_trans ?_ hari
  exact div_le_div_of_nonneg_right (hmom s hs) (by positivity)

private theorem levels_le_five_twentyfourths {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1/2)
    {d : ℕ} (hd1 : 1 ≤ d) : (levels ε d : ℝ) ≤ 10036*(d:ℝ)^(5/24:ℝ) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hd1' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hκ : exponent ε ≤ 1 / 6 := by unfold exponent; linarith
  have hK : (degree ε d : ℝ) ≤ 2 * (d : ℝ) ^ (1 / 6 : ℝ) :=
    (degree_bounds hε' hd1).2.trans (by gcongr)
  have hlog : Real.log ((d : ℝ) + 1) ≤ 48 * (d : ℝ) ^ (1 / 24 : ℝ) := by
    have h1 := Real.log_le_rpow_div (by positivity : (0 : ℝ) ≤ (d : ℝ) + 1) (by norm_num : (0 : ℝ) < 1 / 24)
    have h2 : ((d : ℝ) + 1) ^ (1 / 24 : ℝ) ≤ 2 * (d : ℝ) ^ (1 / 24 : ℝ) := by
      calc ((d : ℝ) + 1) ^ (1 / 24 : ℝ) ≤ (2 * (d : ℝ)) ^ (1 / 24 : ℝ) :=
            Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
        _ = 2 ^ (1 / 24 : ℝ) * (d : ℝ) ^ (1 / 24 : ℝ) := Real.mul_rpow (by norm_num) hd0.le
        _ ≤ 2 * (d : ℝ) ^ (1 / 24 : ℝ) := by
            gcongr
            calc (2 : ℝ) ^ (1 / 24 : ℝ) ≤ 2 ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 2 := Real.rpow_one 2
    calc Real.log ((d : ℝ) + 1) ≤ ((d : ℝ) + 1) ^ (1 / 24 : ℝ) / (1 / 24) := h1
      _ ≤ 2 * (d : ℝ) ^ (1 / 24 : ℝ) / (1 / 24) := by gcongr
      _ = 48 * (d : ℝ) ^ (1 / 24 : ℝ) := by ring
  have hx6 : 1 ≤ (d : ℝ) ^ (1 / 6 : ℝ) := Real.one_le_rpow hd1' (by norm_num)
  have hx12 : 1 ≤ (d : ℝ) ^ (1 / 24 : ℝ) := Real.one_le_rpow hd1' (by norm_num)
  have hJ := polynomialEscapeLength_le (degree ε) d
  have hprod : (d : ℝ) ^ (1 / 6 : ℝ) * (d : ℝ) ^ (1 / 24 : ℝ) = (d : ℝ) ^ (5 / 24 : ℝ) := by
    rw [← Real.rpow_add hd0]; norm_num
  calc ((polynomialEscapeLength (degree ε) d : ℕ) : ℝ)
      ≤ (12 * (degree ε d : ℝ) + 2) * (2 + 8 * Real.log ((d : ℝ) + 1)) := hJ
    _ ≤ (26 * (d : ℝ) ^ (1 / 6 : ℝ)) * (386 * (d : ℝ) ^ (1 / 24 : ℝ)) := by
        apply mul_le_mul <;> nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ (d : ℝ) + 1 by linarith)]
    _ = 10036 * (d : ℝ) ^ (5 / 24 : ℝ) := by rw [← hprod]; ring

/-- The sum of finite-correction second moments over all escape levels vanishes
even after the additional Cauchy–Schwarz factor from summing their norms. -/
theorem levels_fourth_div_tendsto_zero {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1/2) :
    Tendsto (fun d : ℕ => (levels ε d:ℝ)^4/d) atTop (𝓝 0) := by
  have ht := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/6)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (10036^4:ℝ)
  rw [mul_zero] at ht
  apply squeeze_zero' (.of_forall fun _ => by positivity) _ ht
  filter_upwards [eventually_ge_atTop (1:ℕ)] with d hd
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  calc
    _ ≤ (10036*(d:ℝ)^(5/24:ℝ))^4/d := by
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
        (levels_le_five_twentyfourths hε hε' hd) _) hd0.le
    _ = 10036^4*(d:ℝ)^(-(1/6):ℝ) := by
      rw [mul_pow,←Real.rpow_mul_natCast hd0.le,mul_div_assoc,
        show (d:ℝ)^((5/24:ℝ)*(4:ℕ))/(d:ℝ)=(d:ℝ)^(-(1/6):ℝ) by
          nth_rw 2 [←Real.rpow_one (d:ℝ)]; rw [←Real.rpow_sub hd0]; norm_num]

/-- The number of escape levels is eventually at most the dimension. -/
theorem levels_le_dimension {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1/2) :
    ∀ᶠ d : ℕ in atTop, (levels ε d : ℝ) ≤ d := by
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<19/24)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually_ge_atTop 10036,eventually_ge_atTop (1:ℕ)] with d h hd
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  change 10036 ≤ (d:ℝ)^(19/24:ℝ) at h
  calc
    _ ≤ _ := levels_le_five_twentyfourths hε hε' hd
    _ ≤ (d:ℝ)^(19/24:ℝ)*(d:ℝ)^(5/24:ℝ) :=
      mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hd0.le _)
    _ = d := by rw [← Real.rpow_add hd0]; norm_num

/-- B3: the horizontal estimate: all `J ≈ K log d` levels at once (a union bound costs only a factor
`J ≤ d`, absorbed by B2 at `A = 2`). The analogue of `HorizontalCollisionEstimate` at the new degree. -/
theorem horizontal_collision_near_optimal {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) (m : ℕ → ℕ)
    (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ) (hmoment : CollisionMomentBudget ε m S c) :
    Tendsto (fun d => gaussianSample d (m d) {v | ∃ s ∈ Finset.Ico 1 (levels ε d),
      collisionRadius ε d / 2 <
        ‖randomCollisionPart (retainedWith ε c S d) s v‖}) atTop (𝓝 0) := by
  have h0 : Tendsto (fun d : ℕ => (d : ℝ) ^ (-1 : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1)).comp tendsto_natCast_atTop_atTop
  have hone : Tendsto (fun d : ℕ => ENNReal.ofReal ((d : ℝ) ^ (-1 : ℝ))) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h0
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hone
  · exact Eventually.of_forall fun d => zero_le
  · filter_upwards [collision_level_tail hε hε' m c S hmoment 2, levels_le_dimension hε hε',
      eventually_ge_atTop 1] with d hlev hJ hd
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
    calc gaussianSample d (m d) {v | ∃ s ∈ Finset.Ico 1 (levels ε d),
          collisionRadius ε d / 2 < ‖randomCollisionPart (retainedWith ε c S d) s v‖}
        = gaussianSample d (m d) (⋃ s ∈ Finset.Ico 1 (levels ε d), {v | collisionRadius ε d / 2 <
            ‖randomCollisionPart (retainedWith ε c S d) s v‖}) := by
          congr 1; ext v; simp
      _ ≤ ∑ s ∈ Finset.Ico 1 (levels ε d), gaussianSample d (m d) {v | collisionRadius ε d / 2 <
            ‖randomCollisionPart (retainedWith ε c S d) s v‖} := measure_biUnion_finset_le _ _
      _ ≤ ∑ _s ∈ Finset.Ico 1 (levels ε d), ENNReal.ofReal ((d : ℝ) ^ (-2 : ℝ)) :=
          Finset.sum_le_sum fun s hs => hlev s hs
      _ = (Finset.Ico 1 (levels ε d)).card • ENNReal.ofReal ((d : ℝ) ^ (-2 : ℝ)) := by simp
      _ ≤ ENNReal.ofReal ((d : ℝ) ^ (-1 : ℝ)) := by
          rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          apply ENNReal.ofReal_le_ofReal
          have hcard : ((Finset.Ico 1 (levels ε d)).card : ℝ) ≤ d := by
            simp only [Nat.card_Ico]
            exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans hJ
          calc _ ≤ (d : ℝ) * (d : ℝ) ^ (-2 : ℝ) :=
                mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg hd0.le _)
            _ = (d : ℝ) ^ ((1 : ℝ) + (-2)) := by rw [Real.rpow_add hd0, Real.rpow_one]
            _ = (d : ℝ) ^ (-1 : ℝ) := by norm_num

/- The unrestricted backtracking assertion is refuted by
`not_backtrack_correction_near_optimal` in `critical_backtrack_obstruction`. -/

/-- The random-sector and finite-label estimates together control the
semicircle collision. The finite-label bound is an explicit premise. -/
theorem raw_collisions_near_optimal {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) {m : ℕ → ℕ}
    {c : ℕ → ℕ → ℝ} (S : ℕ → ℕ) (C : ℝ) (hS : ∀ d, (S d : ℝ) ≤ C * (degree ε d : ℝ))
    (hcoll : Tendsto (fun d => gaussianSample d (m d) {v | ∃ s ∈ Finset.Ico 1 (levels ε d),
      collisionRadius ε d / 2 <
        ‖randomCollisionPart (retainedWith ε c S d) s v‖}) atTop (𝓝 0))
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (hc : ∀ᶠ d : ℕ in atTop, c d 1 = 0)
    (hv : ∀ᶠ d : ℕ in atTop, 1 - 1 / (d : ℝ) ≤ leadingVariance (aspect d (m d)) (retainedWith ε c S d) ∧
      leadingVariance (aspect d (m d)) (retainedWith ε c S d) ≤ 1)
    (hnorm : Tendsto (fun d => gaussianSample d (m d) {v | ∃ s ∈ Finset.Ico 1 (levels ε d),
      collisionRadius ε d / 4 <
        ‖backtrackNormCorrection (retainedWith ε c S d) s v‖}) atTop (𝓝 0)) :
    Tendsto (fun d => gaussianSample d (m d) {v | ∃ s ∈ Finset.Ico 1 (levels ε d),
      collisionRadius ε d <
        ‖semicircleCollision (retainedWith ε c S d) s v‖}) atTop (𝓝 0) := by
  apply failure_tendsto_zero_of_le_add hcoll hnorm
  apply Eventually.of_forall
  intro d
  apply (measure_mono ?_).trans (measure_union_le _ _)
  rintro v ⟨s, hs, hbad⟩
  by_cases hr : collisionRadius ε d / 2 <
      ‖randomCollisionPart (retainedWith ε c S d) s v‖
  · exact Or.inl ⟨s, hs, hr⟩
  · apply Or.inr
    refine ⟨s, hs, ?_⟩
    have he := semicircleCollision_eq_three_sectors (retainedWith ε c S d) (Finset.mem_Ico.mp hs).1 v
    change semicircleCollision (retainedWith ε c S d) s v =
      randomCollisionPart (retainedWith ε c S d) s v +
        backtrackNormCorrection (retainedWith ε c S d) s v at he
    rw [he] at hbad
    change collisionRadius ε d / 4 <
      ‖backtrackNormCorrection (retainedWith ε c S d) s v‖
    have hr0 : 0 ≤ collisionRadius ε d :=
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hquarter : collisionRadius ε d / 4 ≤
        collisionRadius ε d / 2 := by linarith only [hr0]
    by_contra! hsmall
    exact hbad.not_ge ((norm_add_le _ _).trans ((add_le_add (le_of_not_gt hr)
      (hsmall.trans hquarter)).trans_eq (by ring)))

theorem edgeMargin_budget {ε : ℝ} (d : ℕ) : 0 ≤ edgeMargin ε d ∧ edgeMargin ε d ≤ 1 ∧
    ((12 * degree ε d + 2 : ℕ) : ℝ) ^ 2 * edgeMargin ε d ≤ 1 := by
  have hx : 2 ≤ 12 * (degree ε d : ℝ) + 2 := by linarith only [Nat.cast_nonneg (α := ℝ) (degree ε d)]
  unfold edgeMargin
  push_cast
  refine ⟨by positivity, (div_le_one (by positivity)).mpr
    (by nlinarith [sq_nonneg (12 * (degree ε d : ℝ))]), ?_⟩
  rw [mul_one_div, div_le_one (by positivity)]
  nlinarith [sq_nonneg (12 * (degree ε d : ℝ) + 2)]

/-- The activation horizon follows from the spectral edge and the collisions at radius `collisionRadius`
(the existing `activation_horizon_failure_le_collision_failure` is parametric in the radius). -/
theorem horizon_failure_near_optimal {ε : ℝ} (m : ℕ → ℕ) (f : ℕ → DerivationTree →₀ ℝ)
    (hQ : Tendsto (fun d => gaussianSample d (m d) {v | ¬QFBound
      (evaluate v (f d)) (2 + edgeMargin ε d)}) atTop (𝓝 0))
    (hc : Tendsto (fun d => gaussianSample d (m d) {v | ∃ s ∈ Finset.Ico 1 (12 * degree ε d + 2),
      collisionRadius ε d < ‖semicircleCollision (f d) s v‖}) atTop (𝓝 0)) :
    Tendsto (fun d => gaussianSample d (m d) {v | ¬QFBound
      (horizonErr (activationCoefficients (degree ε d) 0) (positiveLocalizedActivation (degree ε d))
        (evaluate v (f d)) (evaluateFramed v (properHorizontalPolynomial
          (activationCoefficients (degree ε d)) (12 * degree ε d + 2) (f d))))
      (horizonRadius ε d)}) atTop (𝓝 0) := by
  have hupper := hQ.add hc
  simp only [zero_add] at hupper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun _ => zero_le)
  refine Eventually.of_forall fun d => ?_
  have hd := edgeMargin_budget (ε := ε) d
  exact activation_horizon_failure_le_collision_failure d (m d) (degree ε d) (f d)
    hd.1 hd.2.1 hd.2.2 (collisionRadius_nonneg ε d)

/-- The terminal recurrence level of the retained expansion has norm at most `d`, except with
probability `2/d`. -/
theorem terminal_failure_near_optimal {ε : ℝ} {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (S : ℕ → ℕ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (hc : ∀ᶠ d : ℕ in atTop, c d 1 = 0)
    (hv : ∀ᶠ d : ℕ in atTop, 1 - 1 / (d : ℝ) ≤ leadingVariance (aspect d (m d)) (retainedWith ε c S d) ∧
      leadingVariance (aspect d (m d)) (retainedWith ε c S d) ≤ 1) :
    Tendsto (fun d => gaussianSample d (m d) {v |
      (d : ℝ) < ‖horizontalRecurrenceLevel (retainedWith ε c S d) (levels ε d) v‖}) atTop (𝓝 0) := by
  have ht : Tendsto (fun d : ℕ => 2 / (d : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ht) (.of_forall fun _ => zero_le)
  filter_upwards [eventually_gt_atTop (0 : ℕ), ha.aspect_range, hc, hv] with d hd hg h₁ hvar
  have hj : 2 ≤ levels ε d :=
    le_trans (by omega : 2 ≤ 12 * degree ε d + 2) (polynomialEscapeLength_ge (degree ε) d)
  simp_rw [horizontalRecurrenceLevel_pos _ (by omega : 0 < levels ε d)]
  exact TerminalChain.retained_terminal_norm_failure hd (by linarith only [hg.1])
    (by unfold aspect; apply le_of_eq; ring) _ _ _ _ h₁ hvar.2 _ hj

/-- A collision event at all `J` levels contains the same event at the first `12K+2` levels. -/
theorem short_collision_near_optimal {ε : ℝ} {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} {S : ℕ → ℕ}
    (hraw : Tendsto (fun d => gaussianSample d (m d) {v | ∃ s ∈ Finset.Ico 1 (levels ε d),
      collisionRadius ε d <
        ‖semicircleCollision (retainedWith ε c S d) s v‖}) atTop (𝓝 0)) :
    Tendsto (fun d => gaussianSample d (m d) {v | ∃ s ∈ Finset.Ico 1 (12 * degree ε d + 2),
      collisionRadius ε d <
        ‖semicircleCollision (retainedWith ε c S d) s v‖}) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hraw (.of_forall fun _ => zero_le)
  exact .of_forall fun d => measure_mono fun v ⟨s, hs, h⟩ =>
    ⟨s, Finset.Ico_subset_Ico_right (polynomialEscapeLength_ge (degree ε) d) hs, h⟩

/-- **Item 3.** The spectral edge and the activation horizon of the retained expansion at the schedule
`degree ε`, from the horizontal collisions alone (copy of `retained_spectral_and_horizon`). -/
theorem retained_spectral_and_horizon_near_optimal {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (S : ℕ → ℕ) (C : ℝ) (hS : ∀ d, (S d : ℝ) ≤ C * (degree ε d : ℝ))
    (hcoll : Tendsto (fun d => gaussianSample d (m d) {v | ∃ s ∈ Finset.Ico 1 (levels ε d),
      collisionRadius ε d / 2 <
        ‖randomCollisionPart (retainedWith ε c S d) s v‖}) atTop (𝓝 0))
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (hc : ∀ᶠ d : ℕ in atTop, c d 1 = 0)
    (hv : ∀ᶠ d : ℕ in atTop, 1 - 1 / (d : ℝ) ≤ leadingVariance (aspect d (m d)) (retainedWith ε c S d) ∧
      leadingVariance (aspect d (m d)) (retainedWith ε c S d) ≤ 1)
    (hnorm : Tendsto (fun d => gaussianSample d (m d) {v | ∃ s ∈ Finset.Ico 1 (levels ε d),
      collisionRadius ε d / 4 <
        ‖backtrackNormCorrection (retainedWith ε c S d) s v‖}) atTop (𝓝 0)) :
    Tendsto (fun d => gaussianSample d (m d)
        {v | ¬QFBound (evaluate v (retainedWith ε c S d)) (2 + edgeMargin ε d)}) atTop (𝓝 0) ∧
      Tendsto (fun d => gaussianSample d (m d) {v | ¬QFBound
        (horizonErr (activationCoefficients (degree ε d) 0)
          (positiveLocalizedActivation (degree ε d))
          (evaluate v (retainedWith ε c S d)) (evaluateFramed v (source ε c S d)))
        (horizonRadius ε d)}) atTop (𝓝 0) := by
  have hraw := raw_collisions_near_optimal hε hε' S C hS hcoll ha hc hv hnorm
  have hshort := short_collision_near_optimal (ε := ε) hraw
  have hterm := terminal_failure_near_optimal (ε := ε) S ha hc hv
  have hedgeFailure := failure_tendsto_zero_of_le_add hterm hraw
    (retained_edge_failure_near_optimal hε hε' m (fun d => retainedWith ε c S d))
  have hhor := horizon_failure_near_optimal m (fun d => retainedWith ε c S d) hedgeFailure hshort
  exact ⟨hedgeFailure, hhor⟩

/-! ## The affine seed at the schedule `degree ε`

`seedError v K = verticalSeed v K − calR v` splits (`seedError_long_identity`, a private lemma of
`proof/polynomial/seed`) into five parts at the logarithmic cap `T = 1280 log d`: the tail of the seed
between `T` and `K` (the only part that sees the degree), the collision response, the inverse-polynomial
error, the projected diagonal and the coordinate diagonal. The production seed radius `d^(−1/60)`
is too weak for the window `K⁻³ = d^(−(1/2−ε))`: here the target is `d^(−(1/2−ε/2))`. The tail, the
inverse error and the coordinate diagonal reach it with the existing arguments; the collision response
and the projected diagonal need **new estimates** (the latter is limited to `d^(−1/56)` by
`diagonal_correction_of_estimates_at_rate`). -/

/-- The seed rate `r(d) = d^(−(1/2 − ε/2))`: `o(K⁻³)`. -/
noncomputable def seedRate (ε : ℝ) (d : ℕ) : ℝ := (d : ℝ) ^ (-(1 / 2 - ε / 2))

theorem seedRate_small {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) :
    seedRate ε =o[atTop] inverseDegreeCube (degree ε) := by
  have hθ := (slack_theta hε hε').symm
  refine IsLittleO.trans_isBigO ?_ hθ.isBigO
  apply isLittleO_of_tendsto'
  · filter_upwards [eventually_gt_atTop 0] with d hd h0
    exact absurd h0 (Real.rpow_pos_of_pos (by exact_mod_cast hd) _).ne'
  · have : Tendsto (fun d : ℕ => (d : ℝ) ^ (-(ε / 2))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by positivity : 0 < ε / 2)).comp tendsto_natCast_atTop_atTop
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with d hd
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
    unfold seedRate
    rw [← Real.rpow_sub hd0]; congr 1; ring

/-- The logarithmic comparison cap is eventually between the second-moment cutoff and the degree. -/
theorem eventually_cap_near_optimal {ε : ℝ} (hε' : ε < 1 / 2) {κ : ℝ} (hκ : 64 ≤ κ) :
    ∀ᶠ d : ℕ in atTop, let T := ⌈κ * Real.log (d : ℝ)⌉₊
      48 * Real.log (d : ℝ) ≤ ((T - 2 : ℕ) : ℝ) ∧ 2 ≤ T ∧ T ≤ degree ε d := by
  have ht := (isLittleO_log_rpow_atTop (exponent_pos hε')).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hκp : 0 < κ := by linarith
  filter_upwards [ht.bound (inv_pos.mpr hκp), tendsto_log_dimension.eventually_ge_atTop 1,
    eventually_ge_atTop (1 : ℕ)] with d hb hlog hd
  have hlog0 : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd)
  change ‖Real.log (d : ℝ)‖ ≤ κ⁻¹ * ‖(d : ℝ) ^ exponent ε‖ at hb
  rw [Real.norm_of_nonneg hlog0, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hb
  change 1 ≤ Real.log (d : ℝ) at hlog
  let T := ⌈κ * Real.log (d : ℝ)⌉₊
  have hT : κ * Real.log (d : ℝ) ≤ (T : ℝ) := Nat.le_ceil _
  have hl : 64 * Real.log (d : ℝ) ≤ (T : ℝ) := (mul_le_mul_of_nonneg_right hκ hlog0).trans hT
  have h2 : 2 ≤ T := by exact_mod_cast (show (2 : ℝ) ≤ T by linarith)
  refine ⟨?_, h2, Nat.ceil_mono ?_⟩
  · change _ ≤ ((T - 2 : ℕ) : ℝ)
    rw [Nat.cast_sub h2]
    norm_num
    linarith
  · rwa [← le_inv_mul_iff₀ hκp]

/-- Copy of the private `proper_sub_raw` of `graph/polynomial/path_tail`. -/
theorem proper_sub_raw_near {V : Type*} [AddCommGroup V] [Module ℝ V] {γ : ℝ}
    (hγ : γ ≠ 1) {L M : ℕ} (hlm : L+2 ≤ M) (x : ℕ → V) :
    (∑ l ∈ Finset.range (M+1), x l) -
        ∑ l ∈ Finset.range (L+2+1), rawPathCutMultiplier γ (L+2) l • x l =
      ∑ l ∈ Finset.Ico L (M+1), (1 - rawPathCutMultiplier γ (L+2) l) • x l := by
  have hz (l : ℕ) (hl : L+2 < l) : rawPathCutMultiplier γ (L+2) l = 0 := by
    have hk (k : Kind) : ¬ l+k.deleted ≤ L+2 := by omega
    simp only [rawPathCutMultiplier, ite_eq_right (hk _), Finset.sum_const_zero]
  have hpad : (∑ l ∈ Finset.range (L+2+1), rawPathCutMultiplier γ (L+2) l • x l) =
      ∑ l ∈ Finset.range (M+1), rawPathCutMultiplier γ (L+2) l • x l := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro l _ hl
    rw [hz l (by simp only [Finset.mem_range] at hl; omega), zero_smul]
  rw [hpad, ← Finset.sum_sub_distrib]
  simp_rw [sub_smul, one_smul]
  symm
  apply Finset.sum_subset
  · exact fun l hl => Finset.mem_range.mpr (Finset.mem_Ico.mp hl).2
  · intro l hl hnot
    have h1 := Finset.mem_range.mp hl
    have h2 : l < L := by simp only [Finset.mem_Ico, not_and, not_lt] at hnot; omega
    rw [rawPathCutMultiplier_eq_one γ hγ (by omega), one_smul, sub_self]

/-- The tail of the seed between the logarithmic cap and the degree (copy of
`polynomial_seed_cap_failure`; only `T ≤ K` is used about the degree). -/
theorem seed_tail_near_optimal {ε : ℝ} (hε' : ε < 1 / 2) {κ : ℝ} (hκ : 64 ≤ κ) :
    ∀ᶠ d : ℕ in atTop, ∀ {m : ℕ} {γ : ℝ}, (m : ℝ)/(d : ℝ)^2 ≤ 3/8 →
      0 ≤ γ → γ ≤ 3/4 →
      gaussianSample d m {v | ¬ QFBound (verticalSeed v (degree ε d) -
          rawSeedLeading v γ ⌈κ*Real.log (d : ℝ)⌉₊) ((d:ℝ)^(-2 : ℝ))} ≤
        ENNReal.ofReal ((d : ℝ)^(-2 : ℝ)) := by
  filter_upwards [eventually_cap_near_optimal hε' hκ, eventually_ge_atTop (8 : ℕ)]
    with d hcap hd m γ hratio hγ hu
  let T := ⌈κ*Real.log (d : ℝ)⌉₊
  have ht : T-2+2 = T := Nat.sub_add_cancel hcap.2.1
  let c := fun l => 1-rawPathCutMultiplier γ T l
  have he (v : Fin m → Fin d → ℝ) : verticalSeed v (degree ε d) -
      rawSeedLeading v γ T = ∑ l ∈ Finset.Ico (T-2) (degree ε d+1), c l • seedLevel v l := by
    have hh := proper_sub_raw_near (by linarith : γ ≠ 1)
      (show T-2+2 ≤ degree ε d by rw [ht]; exact hcap.2.2) (seedLevel v)
    rw [ht] at hh
    rw [verticalSeed_eq_sum, rawSeedLeading]
    exact hh
  change gaussianSample d m {v | ¬QFBound (verticalSeed v _ - rawSeedLeading v γ T) _} ≤ _
  simp_rw [he]
  have hc (l : ℕ) : |c l| ≤ 64 :=
    (abs_sub _ _).trans (by
      rw [abs_one]
      linarith only [VeryLongSeedTail.rawPathCutMultiplier_abs_le hγ hu T l])
  simpa only [show (-2 : ℝ) = -(2 : ℝ) by norm_num,
    Real.rpow_neg (Nat.cast_nonneg d), Real.rpow_ofNat, inv_pow] using
    VeryLongSeedTail.seed_path_failure_long hd hratio c (fun l _ => hc l) hcap.1

/-- The coordinate diagonal of the affine seed has radius `O(d^(−(1/2−η)))`: the existing rotation bound
has radius `(16 q + 1)·√(10¹² d)/d` with the trace order `q = o(log³ d)`, so `q ≤ d^η`. This improves
the `d^(−1/4)` that `polynomial_seed_diagonal` records to the true order. -/
theorem seed_diagonal_sharp {ε₀ : ℝ} {a : ℕ} {m : ℕ → ℕ} {γ : ℕ → ℝ} {η : ℝ} (hη : 0 < η)
    (h : AdmissibleFamily ε₀ a m γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop,
      gaussianSample d (m d) {v | SeedWindowGood (γ d) v ∧ ¬QFBound
        (diagPart (calR v)) (C * (d : ℝ) ^ (-(1 / 2 - η)))} ≤ smallFailure d := by
  refine ⟨17 * 10 ^ 6, by norm_num, ?_⟩
  have hlog : (fun d : ℕ => (Real.log (d : ℝ)) ^ 3) =o[atTop] (fun d : ℕ => (d : ℝ) ^ η) := by
    simpa only [Function.comp_def, Real.rpow_ofNat] using
      (isLittleO_log_rpow_rpow_atTop (3 : ℝ) hη).comp_tendsto (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [seed_diagonal_at_rotation_radius h,
    ((sharpenedTraceOrder_isLittleO_log_cube ε₀).trans hlog).bound zero_lt_one,
    eventually_ge_atTop (1 : ℕ)] with d hp hq hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hr : 1 ≤ (d : ℝ) ^ η := Real.one_le_rpow hd1 hη.le
  have hq' : (sharpenedTraceOrder ε₀ d : ℝ) ≤ (d : ℝ) ^ η := by
    simpa only [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg
      (Real.rpow_nonneg hd0.le _), one_mul] using hq
  have hsmall : (16 * (sharpenedTraceOrder ε₀ d : ℝ) + 1) * Real.sqrt ((10 ^ 12 : ℝ) * d) / (d : ℝ)
      ≤ 17 * 10 ^ 6 * (d : ℝ) ^ (-(1 / 2 - η)) := by
    rw [Real.sqrt_mul (by norm_num), show Real.sqrt (10 ^ 12 : ℝ) = 10 ^ 6 by norm_num,
      Real.sqrt_eq_rpow]
    calc
      _ ≤ (17 * (d : ℝ) ^ η) * (10 ^ 6 * (d : ℝ) ^ (1 / 2 : ℝ)) / (d : ℝ) := by gcongr; linarith
      _ = 17 * 10 ^ 6 * (d : ℝ) ^ (-(1 / 2 - η)) := by
        rw [show -(1 / 2 - η) = (η + 1 / 2) - 1 by ring, Real.rpow_sub hd0, Real.rpow_one,
          Real.rpow_add hd0]
        ring
  apply (measure_mono ?_).trans (hp.trans ?_)
  · intro v hv
    exact ⟨hv.1, fun hg => hv.2 (hg.mono hsmall)⟩
  · exact (mul_le_mul_of_nonneg_right (by norm_num : (1 / 4 : ENNReal) ≤ 1) zero_le).trans_eq (one_mul _)

/-- A radial target for the seed trace. With `w` the angular inverse applied to `1`, its
squared length is `O(s)` on the gates below. A bound of size `(s/d) d^θ` on the weighted
radial deviation therefore gives `|Tr calR| = O(d^θ)`. -/
theorem seed_trace_of_radial_sum {d s : ℕ} (hd : 0 < d) (hs : 0 < s) (v : Fin s → Fin d → ℝ)
    {z : ℝ} (hz : 1/4 ≤ z) (hu : z ≤ 3/4) (hseed : SeedWindowGood z v)
    (hrow : ∀ i, |v i ⬝ᵥ v i - 1| ≤ 1/2) {r : ℝ}
    (hr : |angularWeight v ⬝ᵥ radialDeviation v| ≤ (s : ℝ) / d * r) :
    |(calR v).trace| ≤ 16*r := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
  have hn (i : Fin s) : v i ⬝ᵥ v i ≠ 0 := by linarith [(abs_le.mp (hrow i)).1]
  have he := trace_calR_polar hd.ne' v hz hu hseed.1 hn
  change (calR v).trace * ((d : ℝ) + (fun _ => (1 : ℝ)) ⬝ᵥ angularWeight v) =
    d * (angularWeight v ⬝ᵥ radialDeviation v) at he
  have hden : (s : ℝ)/16 ≤ (d : ℝ) + (fun _ => (1 : ℝ)) ⬝ᵥ angularWeight v := by
    simp only [dotProduct, one_mul]
    linarith [(angularWeight_bounds hd.ne' v hz hu hseed.1 hrow).2]
  have hden0 := lt_of_lt_of_le (show 0 < (s : ℝ)/16 by positivity) hden
  have h := congrArg abs he
  rw [abs_mul,abs_of_pos hden0,abs_mul,abs_of_pos hdR] at h
  have hb : |(calR v).trace| * ((s : ℝ)/16) ≤ s*r := calc
    _ ≤ |(calR v).trace| * ((d : ℝ) + (fun _ => (1 : ℝ)) ⬝ᵥ angularWeight v) :=
      mul_le_mul_of_nonneg_left hden (abs_nonneg _)
    _ = _ := h
    _ ≤ (d : ℝ) * ((s : ℝ)/d*r) := mul_le_mul_of_nonneg_left hr hdR.le
    _ = _ := by field_simp
  apply (mul_le_mul_iff_left₀ hsR).mp
  nlinarith only [hb]

namespace SeedTraceAttempt
open EllipsoidFitting.Graph.OriginalEstimatesProof CompressedLiftGram GramRankOne MPInverse Matrix ProbabilityTheory

/-- The row-norm gate at radius `d^(-1/2+δ)` fails with probability at most `d⁻²/64`. -/
theorem rowNorm_gate_failure_le {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ d : ℕ in atTop, ∀ s : ℕ, s ≤ d ^ 2 →
      gaussianSample d s {v | ∃ a, (d : ℝ) ^ (-1 / 2 + δ : ℝ) < |v a ⬝ᵥ v a - 1|} ≤
        (1 / 64 : ℝ≥0∞) * smallFailure d := by
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = ⌈3 / δ⌉₊ := ⟨_, rfl⟩
  have hq3 : 3 / δ ≤ q := by rw [hq]; exact Nat.le_ceil _
  have hqδ : 6 ≤ 2 * (q : ℝ) * δ := by
    have := (div_le_iff₀ hδ).mp hq3
    linarith
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = ((4 * q : ℕ) : ℝ) ^ (2 * q) := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  filter_upwards [eventually_ge_atTop (⌈64 * C⌉₊ + 1)] with d hd s hs
  have hd0 : 0 < d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd0
  have hdC : 64 * C ≤ d := by
    have h1 := Nat.le_ceil (64 * C)
    have h2 : ((⌈64 * C⌉₊ : ℕ) : ℝ) ≤ d := by exact_mod_cast (Nat.le_succ _).trans hd
    linarith
  set t : ℝ := (d : ℝ) ^ (-1 / 2 + δ : ℝ) with ht_def
  have ht : 0 < t := Real.rpow_pos_of_pos hdR _
  have ht2q : t ^ (2 * q) = (d : ℝ) ^ ((-1 / 2 + δ) * (2 * q : ℕ)) := by
    rw [ht_def, Real.rpow_mul_natCast hdR.le]
  -- per-row bound
  have hrow : ∀ a : Fin s,
      gaussianSample d s {v | t < |v a ⬝ᵥ v a - 1|} ≤ ENNReal.ofReal (C * (d : ℝ) ^ (-6 : ℝ)) := by
    intro a
    have h := H2RowNorm.fluctuation_tail_le (m := s) q hd0 a ht
    have hset : {v : Fin s → Fin d → ℝ | t < |H2RowNorm.fluctuation v a|} =
        {v | t < |v a ⬝ᵥ v a - 1|} := by
      simp only [H2RowNorm.fluctuation_eq_norm_sub_one hd0]
    rw [hset] at h
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← hC, ht2q, div_le_iff₀ (Real.rpow_pos_of_pos hdR _)]
    have hinv : ((d : ℝ)⁻¹) ^ q = (d : ℝ) ^ (-(q : ℝ)) := by
      rw [Real.rpow_neg hdR.le, Real.rpow_natCast, inv_pow]
    rw [hinv, mul_assoc, ← Real.rpow_add hdR]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hd1 ?_) hC0
    push_cast
    nlinarith
  have hunion : {v : Fin s → Fin d → ℝ | ∃ a, t < |v a ⬝ᵥ v a - 1|} =
      ⋃ a : Fin s, {v | t < |v a ⬝ᵥ v a - 1|} := by
    ext v
    simp
  have hreal : (s : ℝ) * (C * (d : ℝ) ^ (-6 : ℝ)) ≤ 1 / 64 * (d : ℝ) ^ (-2 : ℝ) := by
    have hs' : (s : ℝ) ≤ (d : ℝ) ^ 2 := by exact_mod_cast hs
    have h6 : (d : ℝ) ^ (-6 : ℝ) = ((d : ℝ) ^ 6)⁻¹ := by
      rw [show (-6 : ℝ) = -((6 : ℕ) : ℝ) by norm_num, Real.rpow_neg hdR.le, Real.rpow_natCast]
    have h2 : (d : ℝ) ^ (-2 : ℝ) = ((d : ℝ) ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hdR.le, Real.rpow_natCast]
    rw [h6, h2]
    calc (s : ℝ) * (C * ((d : ℝ) ^ 6)⁻¹) ≤ (d : ℝ) ^ 2 * (C * ((d : ℝ) ^ 6)⁻¹) :=
          mul_le_mul_of_nonneg_right hs' (by positivity)
      _ = C / (d : ℝ) ^ 4 := by field_simp
      _ ≤ ((d : ℝ) / 64) / (d : ℝ) ^ 4 :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ ≤ 1 / 64 * ((d : ℝ) ^ 2)⁻¹ := by
          have : ((d : ℝ) / 64) / (d : ℝ) ^ 4 = 1 / 64 * ((d : ℝ) ^ 3)⁻¹ := by field_simp
          rw [this]
          gcongr
          norm_num
  rw [hunion]
  calc gaussianSample d s (⋃ a : Fin s, {v | t < |v a ⬝ᵥ v a - 1|})
      ≤ ∑ a : Fin s, gaussianSample d s {v | t < |v a ⬝ᵥ v a - 1|} :=
        measure_iUnion_fintype_le _ _
    _ ≤ ∑ _a : Fin s, ENNReal.ofReal (C * (d : ℝ) ^ (-6 : ℝ)) :=
        Finset.sum_le_sum fun a _ => hrow a
    _ = ENNReal.ofReal ((s : ℝ) * (C * (d : ℝ) ^ (-6 : ℝ))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (1 / 64 * (d : ℝ) ^ (-2 : ℝ)) := ENNReal.ofReal_le_ofReal hreal
    _ = (1 / 64 : ℝ≥0∞) * smallFailure d := by
        rw [smallFailure, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num),
          ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

/-- Markov's inequality on the fourth moment of a weighted sum of row fluctuations. -/
theorem weighted_fluctuation_tail_le {d s : ℕ} (hd : 0 < d) (w : Fin s → ℝ) {t : ℝ}
    (ht : 0 < t) :
    gaussianSample d s {v | t < |∑ a, w a * (v a ⬝ᵥ v a - 1)|} ≤
      ENNReal.ofReal (5000 * (∑ a, w a ^ 2) ^ 2 / (d : ℝ) ^ 2 / t ^ 4) := by
  have hT : 0 < t ^ 4 := pow_pos ht 4
  have hfun : (fun v : Fin s → Fin d → ℝ => (∑ a, w a * (v a ⬝ᵥ v a - 1)) ^ 4) =
      fun v => (∑ a, w a * H2RowNorm.fluctuation v a) ^ 4 := by
    funext v
    simp only [H2RowNorm.fluctuation_eq_norm_sub_one hd]
  have hpoly : IsPolyFn (fun v : Fin s → Fin d → ℝ => (∑ a, w a * (v a ⬝ᵥ v a - 1)) ^ 4) := by
    rw [hfun]
    exact (IsPolyFn.sum Finset.univ (fun a _ =>
      (H2RowNorm.fluctuation_isPolyFn a).smul (w a))).pow 4
  have hi := hpoly.integrable.div_const (t ^ 4)
  have hn : 0 ≤ᵐ[gaussianSample d s]
      (fun v => (∑ a, w a * (v a ⬝ᵥ v a - 1)) ^ 4 / t ^ 4) :=
    Filter.Eventually.of_forall (fun v => div_nonneg (by positivity) hT.le)
  calc _ ≤ ENNReal.ofReal (∫ v, (∑ a, w a * (v a ⬝ᵥ v a - 1)) ^ 4 / t ^ 4
        ∂gaussianSample d s) :=
      hi.measure_le_integral hn (fun v hv => by
        have hv' : t < |∑ a, w a * (v a ⬝ᵥ v a - 1)| := hv
        rw [le_div_iff₀ hT, one_mul,
          ← (by decide : Even 4).pow_abs (∑ a, w a * (v a ⬝ᵥ v a - 1))]
        exact pow_le_pow_left₀ ht.le hv'.le 4)
    _ ≤ _ := by
      rw [integral_div]
      exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
        (integral_weighted_fluctuation_fourth_le hd w) hT.le)

/-- On the gates, a trace above `25600 T` forces the weighted row fluctuation above `800 T s / d`,
where `d ρ² ≤ T` for the row-norm gate radius `ρ`. -/
theorem weighted_fluctuation_large_of_trace {d s : ℕ} (hd : 1 ≤ d)
    (v : Fin s → Fin d → ℝ) {z : ℝ} (hz : 1 / 4 ≤ z) (hz1 : z ≤ 3 / 4)
    (hB : QFBound (traceFreeGram v - (1 + z) • (1 : Mat s)) (2 * Real.sqrt z * (1001 / 1000 : ℝ)))
    {ρ T : ℝ} (hρ0 : 0 ≤ ρ) (hη : ∀ a, |v a ⬝ᵥ v a - 1| ≤ ρ) (hhalf : ρ ≤ 1 / 2)
    (hT : (d : ℝ) * ρ ^ 2 ≤ T) (hs : 0 < s)
    (htr : 25600 * T < |(calR v).trace|) :
    (∑ a, angularWeight v a ^ 2) ≤ 160000 * s ∧
      800 * T * s / d < |∑ a, angularWeight v a * (v a ⬝ᵥ v a - 1)| := by
  have hd0 : d ≠ 0 := by omega
  have hη2 : ∀ a, |v a ⬝ᵥ v a - 1| ≤ 1 / 2 := fun a => (hη a).trans hhalf
  have hW := (angularWeight_bounds hd0 v hz hz1 hB hη2).1
  refine ⟨hW, ?_⟩
  have hTr := trace_calR_le_of_gates hd0 v hz hz1 hB hη2 hs
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hW0 : 0 ≤ ∑ a, angularWeight v a ^ 2 := Finset.sum_nonneg (fun a _ => sq_nonneg _)
  have hQ0 : 0 ≤ ∑ a, (v a ⬝ᵥ v a - 1) ^ 4 := Finset.sum_nonneg (fun a _ => by positivity)
  have hQ : ∑ a, (v a ⬝ᵥ v a - 1) ^ 4 ≤ s * ρ ^ 4 := by
    calc ∑ a, (v a ⬝ᵥ v a - 1) ^ 4 ≤ ∑ _a : Fin s, ρ ^ 4 :=
          Finset.sum_le_sum (fun a _ => by
            rw [← (by decide : Even 4).pow_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hη a) 4)
      _ = s * ρ ^ 4 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hP : Real.sqrt (∑ a, angularWeight v a ^ 2) * Real.sqrt (∑ a, (v a ⬝ᵥ v a - 1) ^ 4) ≤
      400 * s * ρ ^ 2 := by
    rw [← Real.sqrt_mul hW0]
    calc Real.sqrt ((∑ a, angularWeight v a ^ 2) * ∑ a, (v a ⬝ᵥ v a - 1) ^ 4)
        ≤ Real.sqrt ((400 * s * ρ ^ 2) ^ 2) := by
          apply Real.sqrt_le_sqrt
          calc (∑ a, angularWeight v a ^ 2) * ∑ a, (v a ⬝ᵥ v a - 1) ^ 4
              ≤ (160000 * s) * (s * ρ ^ 4) :=
                mul_le_mul hW hQ hQ0 (by positivity)
            _ = (400 * s * ρ ^ 2) ^ 2 := by ring
      _ = 400 * s * ρ ^ 2 := Real.sqrt_sq (by positivity)
  have h1 : |(calR v).trace| ≤ 16 * d / s * |∑ a, angularWeight v a * (v a ⬝ᵥ v a - 1)| +
      12800 * T := by
    calc |(calR v).trace|
        ≤ 16 * d / s * (|∑ a, angularWeight v a * (v a ⬝ᵥ v a - 1)| +
          2 * Real.sqrt (∑ a, angularWeight v a ^ 2) *
            Real.sqrt (∑ a, (v a ⬝ᵥ v a - 1) ^ 4)) := hTr
      _ = 16 * d / s * |∑ a, angularWeight v a * (v a ⬝ᵥ v a - 1)| +
          32 * d / s * (Real.sqrt (∑ a, angularWeight v a ^ 2) *
            Real.sqrt (∑ a, (v a ⬝ᵥ v a - 1) ^ 4)) := by ring
      _ ≤ 16 * d / s * |∑ a, angularWeight v a * (v a ⬝ᵥ v a - 1)| +
          32 * d / s * (400 * s * ρ ^ 2) := by
          gcongr
      _ = 16 * d / s * |∑ a, angularWeight v a * (v a ⬝ᵥ v a - 1)| +
          12800 * ((d : ℝ) * ρ ^ 2) := by
          field_simp
          ring
      _ ≤ 16 * d / s * |∑ a, angularWeight v a * (v a ⬝ᵥ v a - 1)| + 12800 * T := by
          gcongr
  have h2 : 12800 * T * s <
      16 * d / s * |∑ a, angularWeight v a * (v a ⬝ᵥ v a - 1)| * s :=
    mul_lt_mul_of_pos_right (by linarith) hsR
  have h3 : 16 * d / s * |∑ a, angularWeight v a * (v a ⬝ᵥ v a - 1)| * s =
      16 * d * |∑ a, angularWeight v a * (v a ⬝ᵥ v a - 1)| := by
    field_simp
  rw [div_lt_iff₀ hdpos]
  linarith

/-- Arithmetic of the section bound for `t = 800 T s / d` with `T⁴ ≥ 1280000`. -/
theorem section_bound_arith {d s T : ℝ} (hd : 1 ≤ d) (hTpos : 0 < T) (hs : d ^ 2 / 8 ≤ s) (hT : 1280000 ≤ T ^ 4)
    {W : ℝ} (hW0 : 0 ≤ W) (hW : W ≤ 160000 * s) :
    5000 * W ^ 2 / d ^ 2 / (800 * T * s / d) ^ 4 ≤ d ^ (-2 : ℝ) / 64 := by
  have hdpos : 0 < d := by linarith
  have hspos : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hd4 : d ^ 4 ≤ 64 * s ^ 2 := by
    have h8 : d ^ 2 ≤ 8 * s := by linarith
    calc d ^ 4 = (d ^ 2) ^ 2 := by ring
      _ ≤ (8 * s) ^ 2 := pow_le_pow_left₀ (by positivity) h8 2
      _ = 64 * s ^ 2 := by ring
  have hW2 : W ^ 2 ≤ (160000 * s) ^ 2 := pow_le_pow_left₀ hW0 hW 2
  have key : 320000 * W ^ 2 * d ^ 4 ≤ (800 * T * s) ^ 4 := by
    calc 320000 * W ^ 2 * d ^ 4 ≤ 320000 * (160000 * s) ^ 2 * (64 * s ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hW2 (by norm_num)) hd4 (by positivity)
            (by positivity)
      _ = 800 ^ 4 * 1280000 * s ^ 4 := by ring
      _ ≤ 800 ^ 4 * T ^ 4 * s ^ 4 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT (by norm_num))
            (by positivity)
      _ = (800 * T * s) ^ 4 := by ring
  have hL : 5000 * W ^ 2 / d ^ 2 / (800 * T * s / d) ^ 4 =
      5000 * W ^ 2 * d ^ 2 / (800 * T * s) ^ 4 := by
    rw [div_pow]
    field_simp
  have hR : d ^ (-2 : ℝ) / 64 = 1 / (64 * d ^ 2) := by
    rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hdpos.le, Real.rpow_two]
    field_simp
  rw [hL, hR, div_le_div_iff₀ (by positivity) (by positivity)]
  calc 5000 * W ^ 2 * d ^ 2 * (64 * d ^ 2) = 320000 * W ^ 2 * d ^ 4 := by ring
    _ ≤ (800 * T * s) ^ 4 := key
    _ = 1 * (800 * T * s) ^ 4 := by ring

end SeedTraceAttempt
open SeedTraceAttempt

section SeedDiagonal
open EllipsoidFitting.Graph.OriginalEstimatesProof CompressedLiftGram GramRankOne MPInverse Matrix ProbabilityTheory

variable {ε₀ : ℝ} {a : ℕ} {m : ℕ → ℕ} {γ : ℕ → ℝ} {θ : ℝ}
  (hθ : 0 < θ) (h : AdmissibleFamily ε₀ a m γ)
include hθ h

/-- Concentrate the seed trace to subpolynomial size: on the row-norm gate the trace is controlled by
the angular weights paired with the radial deviations; conditioning on the angular weights uses
`indepFun_unitRows_sqNorms`, and the fourth moment gives failure `O(d^(-2-4θ))`.

Paper: seed trace estimate (Section on the seed diagonal; polynomial-window version
`eventually_trace_calR_bound`). -/
theorem seed_trace_subpolynomial : ∃ A : ℝ, 0 < A ∧ ∀ᶠ d : ℕ in atTop,
    gaussianSample d (m d) {v | SeedWindowGood (γ d) v ∧ OffdiagWindowGood (γ d) v ∧
      A*(d : ℝ)^θ < |(calR v).trace|} ≤ (1/4 : ENNReal)*smallFailure d := by
  refine ⟨25600, by norm_num, ?_⟩
  obtain ⟨θ0, hθ0⟩ : ∃ θ0 : ℝ, θ0 = min θ (1 / 8) := ⟨_, rfl⟩
  have hθ0pos : 0 < θ0 := by rw [hθ0]; exact lt_min hθ (by norm_num)
  have hθ0le : θ0 ≤ θ := by rw [hθ0]; exact min_le_left _ _
  have hθ0le8 : θ0 ≤ 1 / 8 := by rw [hθ0]; exact min_le_right _ _
  have hT4 : ∀ᶠ d : ℕ in atTop, (1280000 : ℝ) ≤ ((d : ℝ) ^ θ0) ^ 4 := by
    have := ((tendsto_rpow_atTop (by positivity : 0 < 4 * θ0)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop 1280000
    filter_upwards [this, eventually_ge_atTop 1] with d hd1 hd0
    have hdpos : (0 : ℝ) < d := by exact_mod_cast hd0
    rw [← Real.rpow_mul_natCast hdpos.le]
    simpa [mul_comm] using hd1
  filter_upwards [h.calibrated, h.aspect_range, rowNorm_gate_failure_le (δ := θ0 / 2)
    (by positivity), hT4, eventually_ge_atTop 16] with d hcal hwindow hgate hT4d hd
  have hd1 : 1 ≤ d := by omega
  have hdR : (16 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hd2 : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
  have hcal' : 2 * ((m d : ℝ) / (d : ℝ) ^ 2) = γ d := by
    rw [hcal, aspect]
    ring
  have hsl : (d : ℝ) ^ 2 / 8 ≤ m d := by
    have h1 : (1 : ℝ) / 8 ≤ (m d : ℝ) / (d : ℝ) ^ 2 := by linarith [hwindow.1]
    rw [le_div_iff₀ hd2] at h1
    linarith
  have hsu : (m d : ℝ) ≤ (d : ℝ) ^ 2 := by
    have h1 : (m d : ℝ) / (d : ℝ) ^ 2 ≤ 3 / 8 := by linarith [hwindow.2]
    rw [div_le_iff₀ hd2] at h1
    linarith
  have hsN : m d ≤ d ^ 2 := by exact_mod_cast hsu
  have hsR : (0 : ℝ) < m d := lt_of_lt_of_le (by positivity) hsl
  have hspos : 0 < m d := by exact_mod_cast hsR
  -- the gate radius
  set ρ : ℝ := (d : ℝ) ^ (-1 / 2 + θ0 / 2 : ℝ) with hρ
  have hρ0 : 0 ≤ ρ := Real.rpow_nonneg hdpos.le _
  have h2le : (2 : ℝ) ≤ (d : ℝ) ^ (1 / 4 : ℝ) := by
    have h16 : (2 : ℝ) ^ (4 : ℝ) = 16 := by norm_num
    calc (2 : ℝ) = ((2 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_mul (by norm_num)]
          norm_num
      _ ≤ (d : ℝ) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (by positivity) (by rw [h16]; linarith) (by norm_num)
  have hhalf : ρ ≤ 1 / 2 := by
    calc ρ ≤ (d : ℝ) ^ (-(1 / 4) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd1) (by linarith)
      _ = ((d : ℝ) ^ (1 / 4 : ℝ))⁻¹ := Real.rpow_neg hdpos.le _
      _ ≤ 1 / 2 := by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) h2le
  have hdρ : (d : ℝ) * ρ ^ 2 = (d : ℝ) ^ θ0 := by
    calc (d : ℝ) * ρ ^ 2 = (d : ℝ) ^ (1 : ℝ) * (d : ℝ) ^ ((-1 / 2 + θ0 / 2 : ℝ) * (2 : ℕ)) := by
          rw [Real.rpow_one, hρ, Real.rpow_mul_natCast hdpos.le]
      _ = (d : ℝ) ^ (1 + (-1 / 2 + θ0 / 2 : ℝ) * (2 : ℕ)) := by rw [Real.rpow_add hdpos]
      _ = (d : ℝ) ^ θ0 := by congr 1; push_cast; ring
  set T : ℝ := (d : ℝ) ^ θ0 with hT
  have hTpos : 0 < T := Real.rpow_pos_of_pos hdpos _
  have hTθ : T ≤ (d : ℝ) ^ θ :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd1) hθ0le
  -- the events
  let t : ℝ := 800 * T * (m d : ℝ) / d
  have ht : 0 < t := div_pos (mul_pos (mul_pos (by norm_num) hTpos) hsR) hdpos
  let F : (Fin (m d) → Fin d → ℝ) → Fin (m d) → ℝ := fun θ =>
    (traceFreeGram θ)⁻¹ *ᵥ fun _ => 1
  have hF : Measurable F := measurable_traceFreeGram_inv_mulVec_one
  let A : Set (Fin (m d) → Fin d → ℝ) := {θ | ∑ a, F θ a ^ 2 ≤ 160000 * (m d : ℝ)}
  let S : Set ((Fin (m d) → Fin d → ℝ) × (Fin (m d) → ℝ)) :=
    {p | t < |∑ a, F p.1 a * (p.2 a - 1)|}
  let G : Set (Fin (m d) → Fin d → ℝ) := {v | ∃ a, ρ < |v a ⬝ᵥ v a - 1|}
  let E : Set (Fin (m d) → Fin d → ℝ) := {v | unitRows v ∈ A ∧ (unitRows v, sqNorms v) ∈ S}
  have hA : MeasurableSet A :=
    measurableSet_le (Finset.measurable_sum _ (fun a _ =>
      ((measurable_pi_apply a).comp hF).pow_const 2)) measurable_const
  have hS : MeasurableSet S :=
    measurableSet_lt measurable_const (Finset.measurable_sum _ (fun a _ =>
      ((measurable_pi_apply a).comp (hF.comp measurable_fst)).mul
        (((measurable_pi_apply a).comp measurable_snd).sub measurable_const))).abs
  have hsub : {v : Fin (m d) → Fin d → ℝ | SeedWindowGood (γ d) v ∧
      OffdiagWindowGood (γ d) v ∧ 25600 * (d : ℝ) ^ θ < |(calR v).trace|} ⊆ G ∪ E := by
    rintro v ⟨hg, -, htr⟩
    by_cases hG : v ∈ G
    · exact Or.inl hG
    · right
      have hη : ∀ a, |v a ⬝ᵥ v a - 1| ≤ ρ := by
        intro a
        by_contra hlt
        exact hG ⟨a, not_le.mp hlt⟩
      obtain ⟨h1, h2⟩ := weighted_fluctuation_large_of_trace hd1 v hwindow.1 hwindow.2 hg.1 hρ0 hη
        hhalf hdρ.le hspos (lt_of_le_of_lt (by gcongr) htr)
      exact ⟨h1, h2⟩
  have hGμ : gaussianSample d (m d) G ≤ (1 / 64 : ℝ≥0∞) * smallFailure d := hgate (m d) hsN
  have hEμ : gaussianSample d (m d) E ≤ ENNReal.ofReal ((d : ℝ) ^ (-2 : ℝ) / 64) := by
    refine measure_le_of_indepFun_section measurable_unitRows measurable_sqNorms
      (indepFun_unitRows_sqNorms (by omega)) hA hS ?_
    intro θ hθ
    have hW : ∑ a, F θ a ^ 2 ≤ 160000 * (m d : ℝ) := hθ
    have hW0 : 0 ≤ ∑ a, F θ a ^ 2 := Finset.sum_nonneg (fun a _ => sq_nonneg _)
    change gaussianSample d (m d) {v | t < |∑ a, F θ a * (v a ⬝ᵥ v a - 1)|} ≤ _
    exact (weighted_fluctuation_tail_le (by omega) (F θ) ht).trans
      (ENNReal.ofReal_le_ofReal
        (section_bound_arith (by linarith) hTpos hsl hT4d hW0 hW))
  have hfail : (1 / 64 : ℝ≥0∞) * smallFailure d + ENNReal.ofReal ((d : ℝ) ^ (-2 : ℝ) / 64) =
      (1 / 32 : ℝ≥0∞) * smallFailure d := by
    have h64 : (1 / 64 : ℝ≥0∞) = ENNReal.ofReal (1 / 64 : ℝ) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num
    have h32 : (1 / 32 : ℝ≥0∞) = ENNReal.ofReal (1 / 32 : ℝ) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num
    unfold smallFailure
    rw [h64, h32, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  calc gaussianSample d (m d) {v | SeedWindowGood (γ d) v ∧ OffdiagWindowGood (γ d) v ∧
        25600 * (d : ℝ) ^ θ < |(calR v).trace|}
      ≤ gaussianSample d (m d) (G ∪ E) := measure_mono hsub
    _ ≤ gaussianSample d (m d) G + gaussianSample d (m d) E := measure_union_le _ _
    _ ≤ (1 / 64 : ℝ≥0∞) * smallFailure d + ENNReal.ofReal ((d : ℝ) ^ (-2 : ℝ) / 64) :=
        add_le_add hGμ hEμ
    _ = (1 / 32 : ℝ≥0∞) * smallFailure d := hfail
    _ ≤ (1 / 4 : ℝ≥0∞) * smallFailure d := by
        gcongr
        norm_num

end SeedDiagonal

/-- In the exact diagonal split, allocate `η/2` each to the seed trace and the identity lift,
and `η` to the trace-free channel. Their three failure budgets sum to `smallFailure`. -/
theorem seed_projected_diagonal_sharp {ε₀ : ℝ} {a : ℕ} {m : ℕ → ℕ} {γ : ℕ → ℝ} {η : ℝ} (hη : 0 < η)
    (h : AdmissibleFamily ε₀ a m γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop,
      gaussianSample d (m d) {v | SeedWindowGood (γ d) v ∧ OffdiagWindowGood (γ d) v ∧
        ¬QFBound (offdiagInverseProjection v (diagonalPart (calR v)))
          (C * (d : ℝ) ^ (-(1 / 2 - η)))} ≤ smallFailure d := by
  obtain ⟨A,hA,htr⟩ := seed_trace_subpolynomial (half_pos hη) h
  obtain ⟨B,hB,hid⟩ := SeedIdentity.seed_identity_lift (half_pos hη) h
  obtain ⟨F,hF,hfree⟩ := SeedTracefree.seed_tracefree_lift hη h
  refine ⟨A*B+F, by positivity, ?_⟩
  filter_upwards [htr,hid,hfree,eventually_gt_atTop (0 : ℕ)] with d htr hid hfree hd
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hsub : {v | SeedWindowGood (γ d) v ∧ OffdiagWindowGood (γ d) v ∧ ¬ QFBound
      (offdiagInverseProjection v (diagonalPart (calR v))) ((A*B+F)*(d : ℝ)^(-(1/2-η)))} ⊆
      ({v | SeedWindowGood (γ d) v ∧ OffdiagWindowGood (γ d) v ∧ A*(d : ℝ)^(η/2) < |(calR v).trace|} ∪
        {v | SeedWindowGood (γ d) v ∧ OffdiagWindowGood (γ d) v ∧ ¬ QFBound
          (offdiagInverseProjection v (1 : Mat d)) (B*(d : ℝ)^(1/2+η/2))}) ∪
        {v : Fin (m d) → Fin d → ℝ | SeedWindowGood (γ d) v ∧ OffdiagWindowGood (γ d) v ∧ ¬ QFBound
          (offdiagInverseProjection v (calRTraceFreeDiagonal v)) (F*(d : ℝ)^(-(1/2-η)))} := by
    rintro v ⟨hs,ho,hbad⟩
    by_cases ht : A*(d : ℝ)^(η/2) < |(calR v).trace|
    · exact Or.inl (Or.inl ⟨hs,ho,ht⟩)
    by_cases hi : QFBound (offdiagInverseProjection v (1 : Mat d)) (B*(d : ℝ)^(1/2+η/2))
    swap
    · exact Or.inl (Or.inr ⟨hs,ho,hi⟩)
    refine Or.inr ⟨hs,ho,fun hf => hbad ?_⟩
    rw [diagonal_correction_split]
    apply ((hi.smul ((calR v).trace / d)).add hf).mono
    rw [abs_div,abs_of_pos hdR]
    have hb := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (not_lt.mp ht) hdR.le)
      (show 0 ≤ B*(d : ℝ)^(1/2+η/2) by positivity)
    have he : (d : ℝ)^(η/2)*(d : ℝ)^(1/2+η/2)/d = (d : ℝ)^(-(1/2-η)) := by
      rw [←Real.rpow_add hdR, show -(1/2-η) = (η/2+(1/2+η/2))-1 by ring, Real.rpow_sub hdR,
        Real.rpow_one]
    calc _ ≤ A*(d : ℝ)^(η/2)/d*(B*(d : ℝ)^(1/2+η/2)) + F*(d : ℝ)^(-(1/2-η)) := add_le_add hb le_rfl
      _ = _ := by rw [← he]; ring
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add (measure_union_le _ _) le_rfl).trans
    ((add_le_add (add_le_add htr hid) hfree).trans ?_)))
  have hbudget : (1/4 : ENNReal) + 1/4 + 1/2 = 1 := by
    have h4 : ENNReal.ofReal (1/4 : ℝ) = (1/4 : ENNReal) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
    have h2 : ENNReal.ofReal (1/2 : ℝ) = (1/2 : ENNReal) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
    rw [←h4, ←h2, ←ENNReal.ofReal_add (by positivity) (by positivity),
      ←ENNReal.ofReal_add (by positivity) (by positivity)]
    norm_num
  rw [←add_mul, ←add_mul, hbudget, one_mul]

/-- Copy of the private `seedError_long_identity` of `proof/polynomial/seed`. -/
theorem seedError_long_identity_near {d s : ℕ} (v : Fin s → Fin d → ℝ)
    (z : ℝ) (K T : ℕ) (hG : IsUnit (offdiagGram v).det) (hM : IsUnit (gramMatrix v).det) :
    seedError v K = (verticalSeed v K - rawSeedLeading v z T) +
      seedCollisionResponse v z T +
      offdiagLift v ((Polynomial.aeval (offdiagGram v) (seedRawInversePolynomial z T) -
        (offdiagGram v)⁻¹) *ᵥ eta v) + offdiagInverseProjection v (diagonalPart (calR v)) -
      diagPart (calR v) := by
  have hOD := offDiagPart_calR_eq v hG hM
  have he : offdiagLift v ((offdiagGram v)⁻¹ *ᵥ eta v) =
      (calR v - diagPart (calR v)) + offdiagInverseProjection v (diagonalPart (calR v)) := by
    rw [← sub_add_cancel (offdiagLift v ((offdiagGram v)⁻¹ *ᵥ eta v))
      (offdiagInverseProjection v (diagonalPart (calR v))), ← hOD]
    rfl
  rw [seedError, seedCollisionResponse, Matrix.sub_mulVec, map_sub, he]
  abel

/-- **The affine seed at the schedule `degree ε`**, with radius `C·d^(−(1/2−ε/2)) = o(K⁻³)`: the
existing assembly of `polynomial_seed_error` with the two new estimates above. -/
theorem seed_error_near_optimal {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) {m : ℕ → ℕ} {γ : ℕ → ℝ}
    (h : AdmissibleFamily 0 1 m γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop,
      gaussianSample d (m d) {v | ¬QFBound (seedError v (degree ε d)) (C * seedRate ε d)} ≤
        8 * smallFailure d := by
  obtain ⟨B, hB, hproj⟩ := seed_projected_diagonal_sharp (η := ε / 2) (by positivity) h
  obtain ⟨E, hE, hdiag⟩ := seed_diagonal_sharp (η := ε / 2) (by positivity) h
  obtain ⟨A, hA, hcoll⟩ := RemainingScaffold.seed_collision_response_log_cap_rate h 1280 le_rfl (η := ε / 2) (by positivity)
  obtain ⟨F, hF, hinv⟩ := eventually_seed_polynomial_error_le h 1280 le_rfl
  refine ⟨1+A+F+B+E, by positivity, ?_⟩
  filter_upwards [seed_tail_near_optimal hε' (κ := 1280) (by norm_num),
    hproj, hdiag, hcoll, hinv, seed_window_good_failure h, eventually_offdiagWindow_failure_le h,
    h.aspect_range, h.calibrated, eventually_ge_atTop (1 : ℕ)]
    with d htail hp hdg hc hi hs ho hasp hcal hd
  let μ := gaussianSample d (m d)
  let z := γ d
  let T := ⌈1280*Real.log (d:ℝ)⌉₊
  let r := seedRate ε d
  let u := (d:ℝ)^(-2 : ℝ)
  let S := {v : Fin (m d) → Fin d → ℝ | ¬ SeedWindowGood z v}
  let O := {v : Fin (m d) → Fin d → ℝ | ¬ OffdiagWindowGood z v}
  let D := {v : Fin (m d) → Fin d → ℝ | SeedWindowGood z v ∧ ¬ QFBound (diagPart (calR v)) (E*r)}
  let P := {v : Fin (m d) → Fin d → ℝ | SeedWindowGood z v ∧ OffdiagWindowGood z v ∧
    ¬ QFBound (offdiagInverseProjection v (diagonalPart (calR v))) (B*r)}
  let V := {v : Fin (m d) → Fin d → ℝ | SeedWindowGood z v ∧ OffdiagWindowGood z v ∧
    ¬ QFBound (seedCollisionResponse v z T) (A*r)}
  let U := {v : Fin (m d) → Fin d → ℝ | ¬ QFBound
    (verticalSeed v (degree ε d) - rawSeedLeading v z T) u}
  have hu : u ≤ r := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd) (by linarith)
  have hz : 0 ≤ z := by dsimp [z]; linarith [hasp.1]
  have hratio : (m d : ℝ)/(d:ℝ)^2 ≤ 3/8 := by
    rw [hcal, aspect] at hasp
    linarith only [hasp.2, show 2*(m d:ℝ)/(d:ℝ)^2 = 2*((m d:ℝ)/(d:ℝ)^2) by ring]
  have hU : μ U ≤ smallFailure d := htail hratio hz hasp.2
  have hbad : {v : Fin (m d) → Fin d → ℝ | ¬ QFBound (seedError v (degree ε d))
      ((1+A+F+B+E)*r)} ⊆ S ∪ (O ∪ (D ∪ (P ∪ (V ∪ U)))) := by
    intro v hv
    by_contra hn
    simp only [Set.mem_union, not_or] at hn
    obtain ⟨hS,hO,hD,hP,hV,hU⟩ := hn
    have hsw : SeedWindowGood z v := by simpa [S] using hS
    have how : OffdiagWindowGood z v := by simpa [O] using hO
    have hb := not_not.mp (fun hx => hP ⟨hsw, how, hx⟩)
    have ha := not_not.mp (fun hx => hV ⟨hsw, how, hx⟩)
    have he := not_not.mp (fun hx => hD ⟨hsw, hx⟩)
    have ht := not_not.mp hU
    have hfi := hi 0 v hsw how
    rw [MPInverse.mpLongInverseCap, max_eq_right (Nat.zero_le _)] at hfi
    apply hv
    rw [seedError_long_identity_near v z _ T
      (MPInverse.isUnit_det_of_mp_window hasp.1 hasp.2 how)
      (GramRankOne.gramMatrix_inverse_of_offdiag_window v hasp.1 hasp.2 how).1]
    apply ((((ht.mono hu).add ha).add (hfi.mono (mul_le_mul_of_nonneg_left hu hF.le))).add hb).sub he |>.mono
    ring_nf
    exact le_rfl
  have hs' : μ S ≤ smallFailure d := hs.trans (mul_le_of_le_one_left zero_le (by norm_num))
  have ho' : μ O ≤ smallFailure d := ho.trans (mul_le_of_le_one_left zero_le (by norm_num))
  have hv' : μ V ≤ smallFailure d := hc.trans (mul_le_of_le_one_left zero_le (by
    apply (ENNReal.div_le_iff (by norm_num) (by norm_num)).mpr
    norm_num))
  calc
    _ ≤ μ (S ∪ (O ∪ (D ∪ (P ∪ (V ∪ U))))) := measure_mono hbad
    _ ≤ μ S + (μ O + (μ D + (μ P + (μ V + μ U)))) :=
      (measure_union_le _ _).trans (add_le_add_right ((measure_union_le _ _).trans (add_le_add_right
        ((measure_union_le _ _).trans (add_le_add_right ((measure_union_le _ _).trans
          (add_le_add_right (measure_union_le _ _) _)) _)) _)) _)
    _ ≤ _ := (add_le_add hs' (add_le_add ho' (add_le_add hdg
      (add_le_add hp (add_le_add hv' hU))))).trans (by
        have hh : (6:ENNReal) ≤ 8 := by norm_num
        convert mul_le_mul_of_nonneg_right hh (show (0:ENNReal) ≤ smallFailure d from zero_le) using 1
        ring)

/-! ## The vertical reduction at the schedule `degree ε` -/

/-- `512·A·d⁻²` is below `K⁻⁸`: since `K⁸ ≤ 256·d^(4/3)` (`κ ≤ 1/6`) and `d^(2/3)` grows. -/
theorem eventually_radius_near {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) {A : ℝ} (hA : 0 < A) :
    ∀ᶠ d : ℕ in atTop, 512 * A * (d : ℝ)⁻¹ ^ 2 ≤ inverseDegreeEighth (degree ε) d := by
  have hbig := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (1 : ℕ), (degree_tendsto hε').eventually_gt_atTop 0,
    hbig.eventually_ge_atTop (131072 * A)] with d hd hk hda
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := zero_lt_one.trans_le hdR
  have hkR : (0 : ℝ) < degree ε d := by exact_mod_cast hk
  have hκ6 : exponent ε ≤ 1 / 6 := by unfold exponent; linarith
  have h8 : (degree ε d : ℝ) ^ 8 ≤ 256 * (d : ℝ) ^ (4 / 3 : ℝ) := by
    calc
      _ ≤ (2 * (d : ℝ) ^ exponent ε) ^ 8 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (degree_bounds hε' hd).2 _
      _ = 256 * (d : ℝ) ^ ((8 : ℝ) * exponent ε) := by
        rw [mul_pow, ← Real.rpow_ofNat ((d : ℝ) ^ exponent ε), ← Real.rpow_mul hdpos.le]
        rw [mul_comm (exponent ε)]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hdR (by linarith)) (by norm_num)
  change _ ≤ (degree ε d : ℝ) ^ (-(8 : ℝ))
  rw [Real.rpow_neg hkR.le, Real.rpow_ofNat, ← one_div ((degree ε d : ℝ) ^ 8)]
  apply (le_div_iff₀ (pow_pos hkR _)).mpr
  have h43 : (d : ℝ) ^ (4 / 3 : ℝ) = (d : ℝ) ^ (2 : ℝ) * (d : ℝ) ^ (-(2 / 3 : ℝ)) := by
    rw [← Real.rpow_add hdpos]; norm_num
  have hd2 : (d : ℝ) ^ (2 : ℝ) = (d : ℝ) ^ 2 := by norm_cast
  have hneg : (d : ℝ) ^ (-(2 / 3 : ℝ)) = ((d : ℝ) ^ (2 / 3 : ℝ))⁻¹ := Real.rpow_neg hdpos.le _
  have hp23 : 0 < (d : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hdpos _
  calc
    _ ≤ 512 * A * (d : ℝ)⁻¹ ^ 2 * (256 * (d : ℝ) ^ (4 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left h8 (by positivity)
    _ = 131072 * A / (d : ℝ) ^ (2 / 3 : ℝ) := by
        rw [h43, hd2, hneg]; field_simp; ring
    _ ≤ 1 := (div_le_one hp23).mpr hda

/-- The signed cap difference of seed and vertical lift fits the witness margin (copy of
`polynomial_cap_failure`). -/
theorem cap_failure_near_optimal {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) {κ A : ℝ} (hκ : 64 ≤ κ) (hA : 0 < A) :
    ∀ᶠ d : ℕ in atTop, ∀ {m D : ℕ} {γ : ℝ},
      (m : ℝ)/(d : ℝ)^2 ≤ γ/2 → 0 ≤ γ → γ ≤ 3/4 →
      ∀ (b : ℕ → ℝ), b 1 = 0 → ∀ f : DerivationTree →₀ ℝ,
      (∀ t ∈ f.support, Cactus.Proper t) → orderedMass γ f ≤ 1 →
      (∑ j : Fin (D+1), b j.val^2) ≤ A^2 →
      let H := properHorizontalPolynomial b D f
      let T := ⌈κ * Real.log (d : ℝ)⌉₊
      gaussianSample d m {v | ¬ QFBound
        ((b 0 • verticalSeed v (degree ε d) + properVerticalLift v (degree ε d) H) -
          (b 0 • rawSeedLeading v γ T + rawVerticalLeading v γ T H))
          (inverseDegreeEighth (degree ε) d)} ≤ ENNReal.ofReal ((d : ℝ)⁻¹^2) := by
  filter_upwards [eventually_cap_near_optimal hε' hκ, eventually_radius_near hε hε' hA, eventually_gt_atTop (0 : ℕ)]
    with d hcap hr hd m D γ hratio hγ hu b hb f hf hmass hcoeff
  let T := ⌈κ * Real.log (d : ℝ)⌉₊
  have ht : T-2+2 = T := Nat.sub_add_cancel hcap.2.1
  have hp := PolynomialPathTail.proper_sub_raw_failure hd hratio hγ hu b hb f hf hmass hA hcoeff hcap.1
    (show T-2+2 ≤ degree ε d by rw [ht]; exact hcap.2.2)
  change gaussianSample d m {v | ¬ QFBound _ _} ≤ _ at hp ⊢
  change gaussianSample d m {v | ¬ QFBound
    ((b 0 • verticalSeed v (degree ε d) + properVerticalLift v (degree ε d) _) -
      (b 0 • rawSeedLeading v γ (T-2+2) + rawVerticalLeading v γ (T-2+2) _)) _} ≤ _ at hp
  rw [ht] at hp
  refine (measure_mono ?_).trans hp
  intro v hv hsmall
  exact hv (hsmall.mono hr)

/-- For the retained source the long root paths are negligible on the scale `K⁻⁸` (copy of
`vertical_cap_probability` at the schedule `degree ε`). -/
theorem vertical_cap_probability_near_optimal {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) (m : ℕ → ℕ)
    (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ)
    (hγ : ∀ᶠ d : ℕ in atTop, 0 ≤ aspect d (m d) ∧ aspect d (m d) ≤ 3 / 4)
    (hc : ∀ᶠ d : ℕ in atTop, c d 1 = 0)
    (hv : ∀ᶠ d : ℕ in atTop, leadingVariance (aspect d (m d)) (retainedWith ε c S d) ≤ 1) :
    ∀ᶠ d : ℕ in atTop, gaussianSample d (m d) {v | ¬QFBound
      (verticalError v (aspect d (m d)) (degree ε d) (source ε c S d) -
        rawVerticalError v (aspect d (m d)) (source ε c S d))
      (inverseDegreeEighth (degree ε) d)} ≤ ENNReal.ofReal ((d : ℝ)⁻¹ ^ 2) := by
  have hm := (positiveLocalizedActivation_mass_tendsto.comp (degree_tendsto hε')
    ).eventually_le_const (by norm_num : (1 : ℝ) < 4)
  filter_upwards [cap_failure_near_optimal hε hε' (κ := 1280) (A := 2)
    (by norm_num) (by norm_num), hγ, hc, hv, hm] with d hcap hg h1 hvar hmass
  let f := retainedWith ε c S d
  let b := activationCoefficients (degree ε d)
  have he : (m d : ℝ) / (d : ℝ) ^ 2 ≤ aspect d (m d) / 2 := by
    unfold aspect; apply le_of_eq; ring
  have hw : orderedMass (aspect d (m d)) f ≤ 1 := by
    rwa [show leadingVariance (aspect d (m d)) f = orderedMass (aspect d (m d)) f from
      retained_leadingVariance_eq _ _ _ _ h1 _] at hvar
  have hsum : ∑ j : Fin (12 * degree ε d + 2 + 1), nonconstantCoefficients b j.val ^ 2 ≤ (2 : ℝ) ^ 2 := by
    apply (nonconstant_square_sum_le _ _).trans
    change ∑ j : Fin (12 * degree ε d + 2 + 1), activationCoefficients (degree ε d) j.val ^ 2 ≤ _
    rw [← show (∑ j : Fin (12 * degree ε d + 2 + 1), primalActivationCoefficients (degree ε d) j.val ^ 2) =
      (∑ j : Fin (12 * degree ε d + 2 + 1), activationCoefficients (degree ε d) j.val ^ 2) by
        simp only [primalActivationCoefficients, neg_sq], primalActivationCoefficients_mass]
    rw [show (2 : ℝ) ^ 2 = 4 by norm_num]
    exact hmass
  have h := hcap he hg.1 hg.2 (nonconstantCoefficients b) (by simp [b]) f
    (retained_support_proper _ _ _ _ h1) hw hsum
  simpa only [nonconstantCoefficients_zero, zero_smul, zero_add, nonconstant_horizontal,
    source, rawVerticalError, verticalError, add_sub_add_right_eq_sub, f, b] using h

section VerticalReduction

open HorizontalMPEvolution VerticalLongFiniteCoefficients MPInverse WrapTelescope MPForcedRecurrence

local notation "T" => (fun d : ℕ => ⌈1280 * Real.log (d : ℝ)⌉₊)

/-- The inverse-polynomial and terminal correction costs `O(K/d)` at the
near-critical schedule. Its failure probability has the same order. -/
noncomputable def nearInverseRadius (ε : ℝ) (d : ℕ) : ℝ :=
  400000000 * ((degree ε d : ℝ) / (d : ℝ))

private theorem near_source_qf_failure {ε : ℝ} (S : ℕ → ℕ) {d m : ℕ} (hd : 0 < d) (hk : 1 ≤ degree ε d)
    (c : ℕ → ℕ → ℝ) (hc : c d 1=0)
    (hv : leadingVariance (aspect d m)
      (retained (c d) (degree ε d) (12*degree ε d+2) (S d)) ≤ 1) :
    gaussianSample d m {v | ¬QFBound (evaluateFramed v (source ε c S d))
      (75*(degree ε d:ℝ)*(d:ℝ))} ≤ ENNReal.ofReal (30*((degree ε d:ℝ)/(d:ℝ))) := by
  let D := 12*degree ε d+2
  let f := retained (c d) (degree ε d) D (S d)
  let s := Finset.univ.filter (fun j : Fin (D+1) => 2 ≤ j.val)
  let bad := fun j : Fin (D+1) => {v : Fin m → Fin d → ℝ |
    (d:ℝ) < ‖evaluateFramed v (properHorizontalChain f j.val)‖}
  have hcard : (s.card : ℝ) ≤ 15*(degree ε d:ℝ) := by
    have hs : s.card ≤ D+1 := by simpa only [Finset.card_univ, Fintype.card_fin] using
      (Finset.card_le_card (Finset.filter_subset _ (Finset.univ : Finset (Fin (D+1)))))
    have hs' : (s.card:ℝ) ≤ (D+1:ℕ) := by exact_mod_cast hs
    dsimp [D] at hs'
    push_cast at hs'
    linarith only [hs', show (1:ℝ) ≤ degree ε d by exact_mod_cast hk]
  have hsub : {v : Fin m → Fin d → ℝ | ¬QFBound (evaluateFramed v (source ε c S d))
      (75*(degree ε d:ℝ)*(d:ℝ))} ⊆ ⋃ j ∈ s, bad j := by
    intro v hv'
    by_contra hn
    apply hv'
    rw [source, evaluate_properHorizontalPolynomial]
    apply (QFBound.sum s (e := fun _ => 5*(d:ℝ)) ?_).mono
    · simp only [Finset.sum_const, nsmul_eq_mul]
      nlinarith only [mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg (α:=ℝ) d)]
    · intro j hj
      have hn' : ‖evaluateFramed v (properHorizontalChain f j.val)‖ ≤ d :=
        le_of_not_gt (fun h => hn (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hj, h⟩⟩))
      have h := RemainingScaffold.RadialCoefficientTransfer.qfBound_of_symmetric_operatorNorm
        (evaluateFramed_horizontal_isSymm f j.val v) hn'
      exact (h.smul _).mono (mul_le_mul_of_nonneg_right (activationCoefficients_abs_le _ _) (Nat.cast_nonneg d))
  have hγ : 0 ≤ aspect d m := by unfold aspect; positivity
  have he : (m:ℝ)/(d:ℝ)^2 ≤ aspect d m/2 := by unfold aspect; apply le_of_eq; ring
  calc
    _ ≤ ∑ j ∈ s, gaussianSample d m (bad j) := (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ _j ∈ s, ENNReal.ofReal (2/(d:ℝ)) := by
      apply Finset.sum_le_sum
      intro j hj
      exact TerminalChain.retained_terminal_norm_failure hd hγ he _ _ _ _ hc hv _ (Finset.mem_filter.mp hj).2
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      have h := mul_le_mul_of_nonneg_right hcard (show 0 ≤ 2/(d:ℝ) by positivity)
      linarith only [h, show 15*(degree ε d:ℝ)*(2/(d:ℝ)) = 30*((degree ε d:ℝ)/(d:ℝ)) by ring]

private theorem near_source_rows {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1/2)
    (S : ℕ → ℕ) (C₀ : ℝ) (hS₀ : ∀ d, (S d : ℝ) ≤ C₀ * (degree ε d : ℝ)) {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (hγ : ∀ᶠ d in atTop, 1/4 ≤ aspect d (m d)) :
    ∀ᶠ d in atTop, ∀ q ∈ (source ε c S d).support, q.squares+T d ≤ m d := by
  let C := 45*(|C₀|+1)
  have hC : 0 < C := by dsimp [C]; positivity
  have hlim := (pow_div_dimension hε' 2 (t:=1) (by unfold exponent; push_cast; linarith)).trans_tendsto
    (quadraticDegree.slack_tendsto (degree_tendsto hε'))
  filter_upwards [hlim.eventually_le_const (inv_pos.mpr hC), hγ,
    (degree_tendsto hε').eventually_ge_atTop 1, eventually_ge_atTop (20000:ℕ)] with d hK hg hk hd q hq
  have hdR : (20000:ℝ) ≤ d := by exact_mod_cast hd
  have hdp : 0 < (d:ℝ) := by linarith
  have hk1 : (1:ℝ) ≤ degree ε d := by exact_mod_cast hk
  rw [Real.rpow_one] at hK
  have hKd : C*(degree ε d:ℝ)^2 ≤ d := by
    have hh := (div_le_iff₀ hdp).mp hK
    have hr := mul_le_mul_of_nonneg_left hh hC.le
    rwa [← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul] at hr
  have hS : (S d : ℝ) ≤ (|C₀| + 1) * (degree ε d : ℝ) :=
    (hS₀ d).trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C₀]) (Nat.cast_nonneg _))
  have hD : (12*(degree ε d:ℝ)+2) ≤ 15*(degree ε d:ℝ) := by linarith
  have hv := properHorizontalPolynomial_support_vertexCount _ _ _ _ (retained_support_cost _ _ _ _) q hq
  have hsq : q.squares ≤ 3*((12*degree ε d+2)*S d)+1 :=
    (Nat.le_add_right q.squares q.toShape.circles).trans hv
  have hsq' : (q.squares:ℝ) ≤ (3*((12*degree ε d+2)*S d)+1 : ℕ) := by exact_mod_cast hsq
  push_cast at hsq'
  have hb := mul_le_mul hD hS (Nat.cast_nonneg _) (by positivity)
  have hqr : (q.squares:ℝ) ≤ (d:ℝ)+1 := by
    dsimp only [C] at hKd
    nlinarith only [hKd, hb, hsq']
  have hlog : 0 ≤ Real.log (d:ℝ) := Real.log_nonneg (by linarith)
  have hceil := (Nat.ceil_lt_add_one (show 0 ≤ 1280*Real.log (d:ℝ) by positivity)).le
  have hT : (T d:ℝ) ≤ 1280*(d:ℝ)+1 := by linarith only [hceil, Real.log_le_sub_one_of_pos hdp]
  unfold aspect at hg
  have hm := (le_div_iff₀ (sq_pos_of_pos hdp)).mp hg
  have hrows : (q.squares:ℝ) + (T d:ℝ) ≤ m d := by
    nlinarith only [hm,hqr,hT,hdR,mul_nonneg (by linarith : 0 ≤ (d:ℝ)-20000) hdp.le]
  exact_mod_cast hrows

/-- The inverse and terminal estimate at the logarithmic cap. -/
theorem vertical_inverse_near_optimal {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1/2)
    (S₀ : ℕ → ℕ) (C : ℝ) (hS₀ : ∀ d, (S₀ d : ℝ) ≤ C * (degree ε d : ℝ)) {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (hc : ∀ᶠ d in atTop, c d 1=0)
    (hv : ∀ᶠ d in atTop, leadingVariance (aspect d (m d))
      (retained (c d) (degree ε d) (12*degree ε d+2) (S₀ d)) ≤ 1) :
    ∀ᶠ d in atTop, gaussianSample d (m d) {v | ¬QFBound
      (rawVerticalError v (aspect d (m d)) (source ε c S₀ d) -
        verticalSignedCollisionError v (aspect d (m d)) (source ε c S₀ d))
      (nearInverseRadius ε d)} ≤ ENNReal.ofReal (31*((degree ε d:ℝ)/(d:ℝ))) := by
  filter_upwards [eventually_offdiagActualVerticalWitness_failure_le 1280 (by norm_num),
    ha.aspect_range, near_source_rows hε hε' S₀ C hS₀ c (ha.aspect_range.mono fun _ h => h.1), hc, hv,
    eventually_ge_atTop (1 : ℕ), (degree_tendsto hε').eventually_ge_atTop 1,
    tendsto_log_dimension.eventually_ge_atTop 1] with d htail hγ hrow hc hv hd hk hlog
  let H := source ε c S₀ d
  let γ := aspect d (m d)
  let R : ℝ := 75*(degree ε d:ℝ)*(d:ℝ)
  let L := T d-2
  let S := {v : Fin (m d) → Fin d → ℝ | ¬QFBound (evaluateFramed v H) R}
  let A := {v : Fin (m d) → Fin d → ℝ | QFBound (evaluateFramed v H) R ∧ ¬QFBound
    (offdiagActualVerticalWitness v γ L (evaluateFramed v H)+corrPrimal v γ (evaluateFramed v H))
    (4000000*(1+R)/(d:ℝ)^2)}
  have hh : (2:ℝ) ≤ T d := (by linarith only [hlog] : (2:ℝ) ≤ 1280*Real.log (d:ℝ)) |>.trans (Nat.le_ceil _)
  have hT : 2 ≤ T d := by exact_mod_cast hh
  have hL : L+2 = T d := Nat.sub_add_cancel hT
  have hcal : (m d:ℝ)/(d:ℝ)^2 = γ/2 := by dsimp [γ,aspect]; ring
  have hH : H ∈ horizontalSpace := properHorizontalPolynomial_mem_horizontalSpace _ _ _
    (retained_support_proper _ _ _ _ hc)
  have hp (v : Fin (m d) → Fin d → ℝ) :
      rawVerticalError v γ H - verticalSignedCollisionError v γ H =
      offdiagActualVerticalWitness v γ L (evaluateFramed v H)+corrPrimal v γ (evaluateFramed v H) := by
    have he := rawVerticalLeading_sub_offdiagActualVerticalWitness H v
      (show γ ≠ 1 by change aspect d (m d) ≠ 1; linarith only [hγ.2]) hH hcal L
      (fun q hq => by rw [hL]; exact hrow _ hq)
    rw [hL] at he
    dsimp only [rawVerticalError,verticalSignedCollisionError]
    linear_combination (norm := module) he
  have hd1 : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hk1 : 1 ≤ (degree ε d:ℝ) := by exact_mod_cast hk
  have hdp : 0 < (d:ℝ) := by linarith
  have hR : 4000000*(1+R)/(d:ℝ)^2 ≤ nearInverseRadius ε d := by
    unfold nearInverseRadius
    dsimp only [R]
    field_simp
    nlinarith only [one_le_mul_of_one_le_of_one_le hk1 hd1]
  have hsub : {v : Fin (m d) → Fin d → ℝ | ¬QFBound (rawVerticalError v γ H -
      verticalSignedCollisionError v γ H) (nearInverseRadius ε d)} ⊆ S ∪ A := by
    intro v hbad
    by_cases hs : QFBound (evaluateFramed v H) R
    · exact Or.inr ⟨hs, fun hg => hbad (by rw [hp]; exact hg.mono hR)⟩
    · exact Or.inl hs
  have hS := near_source_qf_failure S₀ hd hk c hc hv
  have hA : gaussianSample d (m d) A ≤ ENNReal.ofReal (3/(8*(d:ℝ)^2)) := by
    have he := htail (m d) 0 γ R (fun v => evaluateFramed v H) (by rw [hcal]; ring)
      hγ.1 hγ.2 (by dsimp [R]; positivity)
    simpa only [A, L, mpLongInverseCap, Nat.zero_max] using he
  apply ((measure_mono hsub).trans (measure_union_le S A)).trans ((add_le_add hS hA).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  field_simp
  nlinarith only [one_le_mul_of_one_le_of_one_le hk1 hd1]

/-- The finite exclusion factors are valid throughout the logarithmic cap for every
linearly bounded size schedule. -/
private theorem near_finite_dimensions {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2)
    (S : ℕ → ℕ) (C : ℝ) (hS : ∀ d, (S d : ℝ) ≤ C * (degree ε d : ℝ)) :
    ∀ᶠ d : ℕ in atTop, 3*(12*degree ε d+2)*(S d+1)+1+3*(T d+2)+1 ≤ d := by
  let A := 60*(|C|+1)
  have hA : 0 < A := by dsimp [A]; positivity
  have hlim := (pow_div_dimension hε' 2 (t:=1) (by unfold exponent; push_cast; linarith)).trans_tendsto
    (quadraticDegree.slack_tendsto (degree_tendsto hε'))
  filter_upwards [hlim.eventually_le_const (inv_pos.mpr hA),eventually_cap_near_optimal hε' (κ:=1280) (by norm_num),
    (degree_tendsto hε').eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ)] with d hsmall hcap hk hd
  let k : ℝ := degree ε d
  have hk1 : 1≤ k := by dsimp [k]; exact_mod_cast hk
  have hd0 : (0:ℝ)< d := by exact_mod_cast hd
  rw [Real.rpow_one] at hsmall
  have hKd : A*k^2 ≤ d := by
    have h := mul_le_mul_of_nonneg_left ((div_le_iff₀ hd0).mp hsmall) hA.le
    rwa [←mul_assoc, mul_inv_cancel₀ hA.ne',one_mul] at h
  have hT : (T d:ℝ) ≤ k := by dsimp only [k]; exact_mod_cast hcap.2.2
  have hD : 12*k+2 ≤ 14*k := by linarith
  have hS1 : (S d:ℝ)+1 ≤ (|C|+1)*k := by
    have h := mul_le_mul_of_nonneg_right (le_abs_self C) (show 0≤ k by dsimp [k]; positivity)
    have hSd : (S d:ℝ) ≤ C*k := hS d
    nlinarith only [hSd,h,hk1]
  have hmul := mul_le_mul hD hS1 (show 0 ≤ (S d:ℝ)+1 by positivity) (by positivity : 0 ≤ 14*k)
  have hbudget : 3*(12*k+2)*((S d:ℝ)+1)+1+3*((T d:ℝ)+2)+1 ≤ A*k^2 := by
    dsimp [A]
    nlinarith only [hmul,hT,hk1,mul_nonneg (abs_nonneg C) (sq_nonneg k),
      le_self_pow₀ hk1 (by decide : 2 ≠ 0)]
  dsimp only [k] at hbudget hKd
  exact_mod_cast hbudget.trans hKd

/-- A bounded second cost moment of the retained tree law makes finite-label forcing
smaller than the inverse-cube slack, at the same radius as the seed error. -/
theorem near_finite_forcing {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) {m : ℕ → ℕ}
    (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ) (C : ℝ) (hS : ∀ d, (S d : ℝ) ≤ C * (degree ε d : ℝ))
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (hc : ∀ᶠ d : ℕ in atTop, c d 1 = 0)
    (hv : ∀ᶠ d : ℕ in atTop, leadingVariance (aspect d (m d)) (retainedWith ε c S d) ≤ 1)
    {B : ℝ} (hB : 0 ≤ B) (hM : ∀ᶠ d : ℕ in atTop,
      FiniteForcing.costMoment (aspect d (m d)) (retainedWith ε c S d) ≤ B) :
    ∃ f : ℕ → ℝ, f =o[atTop] inverseDegreeCube (degree ε) ∧
      GaussianSampleGood (m := m) (fun d v =>
        QFBound (finiteCoefficientRawResponse (source ε c S d) v (aspect d (m d)) (T d)) (f d)) := by
  refine ⟨seedRate ε, seedRate_small hε hε', ?_⟩
  apply FiniteForcing.response_good hε ha (degree ε) S (retainedWith ε c S) hB _ (near_finite_dimensions hε hε' S C hS)
  filter_upwards [hc,hv,hM] with d hc hv hM
  unfold retainedWith at hv
  rw [retained_leadingVariance_eq _ _ _ _ hc] at hv
  exact ⟨retained_support_proper _ _ _ _ hc,retained_support_cost _ _ _ _,hv,hM⟩

open WishartProjection

/-- At the nonlinear arities the reciprocal-square weights sum to at most one. -/
private theorem reciprocal_mode_budget (D : ℕ) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin (D+1) => 2 ≤ j.val),
      ((j.val : ℝ)^2)⁻¹ ≤ 1 := by
  rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range
    (fun j : ℕ => if 2 ≤ j then ((j : ℝ)^2)⁻¹ else 0), ← Finset.sum_filter]
  have he : (Finset.range (D+1)).filter (fun j => 2 ≤ j) = Finset.Ioo 1 (D+1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioo]
    omega
  rw [he]
  exact (sum_Ioo_inv_sq_le (α := ℝ) 1 (D+1)).trans (by norm_num)

/-- The coefficient-weighted source has Frobenius energy at most 32d. Each
matrix entry is estimated by Cauchy–Schwarz with weights 1/j, and the sum
of j² times the squared activation coefficients is at most 16. -/
theorem near_source_energy {d m K : ℕ} (hd : 0 < d) {γ : ℝ} (hγ : 0 ≤ γ)
    (hcal : (m : ℝ)/(d : ℝ)^2 ≤ γ/2) (f : DerivationTree →₀ ℝ)
    (hf : ∀ t ∈ f.support, Cactus.Proper t) (hm : orderedMass γ f ≤ 1) :
    let H := properHorizontalPolynomial (activationCoefficients K) (12*K+2) f
    (∫ v : Fin m → Fin d → ℝ, frobInner (evaluateFramed v H) (evaluateFramed v H)
        ∂gaussianSample d m) ≤ 32 * d := by
  let D := 12*K+2
  let s := Finset.univ.filter (fun j : Fin (D+1) => 2 ≤ j.val)
  let X := fun j (v : Fin m → Fin d → ℝ) => evaluateFramed v (properHorizontalChain f j)
  let E := fun j v => frobInner (X j v) (X j v)
  let b := activationCoefficients K
  let w := fun j : Fin (D+1) => (j.val : ℝ)^2 * b j.val^2
  have hw := activation_nonlinear_energy K (12*K+1)
  rw [show 2+(12*K+1) = D+1 by dsimp [D]; omega] at hw
  have hw16 : ∑ j ∈ s, w j ≤ 16 := hw
  have hi (j : ℕ) : Integrable (E j) (gaussianSample d m) := by
    simp only [E, X, frobInner_eq_sum, ←sq]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun a _ =>
      ((evaluateFramed_isPolyFn _ i a).pow 2).integrable
  have hM (j : Fin (D+1)) (hj : j ∈ s) : ∫ v, E j.val v ∂gaussianSample d m ≤ 2*d := by
    have he := TerminalChain.chain_energy_le hd hγ hcal f hf j.val (Finset.mem_filter.mp hj).2
    have hnon : 0 ≤ orderedMass γ f := Finset.sum_nonneg fun _ _ => by positivity
    apply (div_le_iff₀ (by exact_mod_cast hd : 0 < (d : ℝ))).mp
    exact he.trans (by linarith only [pow_le_one₀ hnon hm (n:=j.val)])
  let U := fun v => ∑ j ∈ s, w j * E j.val v
  have hU : Integrable U (gaussianSample d m) := integrable_finsetSum _ fun j _ => (hi _).const_mul _
  apply (integral_mono_of_nonneg (.of_forall fun _ => frobInner_self_nonneg _) hU
    (.of_forall (fun v => ?_))).trans
  · rw [show (∫ v, U v ∂gaussianSample d m) = ∑ j ∈ s, w j * ∫ v, E j.val v ∂gaussianSample d m by
          simp only [U, integral_finsetSum _ (fun j _ => (hi j.val).const_mul (w j)), integral_const_mul]]
    calc
      _ ≤ ∑ j ∈ s, w j * (2*d) := Finset.sum_le_sum fun j hj =>
        mul_le_mul_of_nonneg_left (hM j hj) (by dsimp [w]; positivity)
      _ = (∑ j ∈ s, w j) * (2*d) := by rw [Finset.sum_mul]
      _ ≤ 16 * (2 * (d : ℝ)) := by gcongr
      _ = _ := by ring
  · have hpoint (a t : Fin d) : (∑ j ∈ s, b j.val * X j.val v a t)^2 ≤
        ∑ j ∈ s, w j * (X j.val v a t)^2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun j => (j.val : ℝ)⁻¹)
        (fun j => (j.val : ℝ) * b j.val * X j.val v a t)
      have hl : (∑ j ∈ s, (j.val : ℝ)⁻¹ * ((j.val : ℝ) * b j.val * X j.val v a t)) =
          ∑ j ∈ s, b j.val * X j.val v a t := by
        apply Finset.sum_congr rfl
        intro j hj
        have hj' := (Finset.mem_filter.mp hj).2
        field_simp [show (j.val : ℝ) ≠ 0 by exact_mod_cast (by omega : j.val ≠ 0)]
      rw [hl] at h
      simp only [inv_pow, mul_pow] at h
      exact h.trans ((mul_le_mul_of_nonneg_right (reciprocal_mode_budget D)
        (Finset.sum_nonneg fun _ _ => by positivity)).trans_eq (by simp [w]))
    change frobInner (evaluateFramed v (properHorizontalPolynomial b D f)) (evaluateFramed v (properHorizontalPolynomial b D f)) ≤ _
    simp only [evaluate_properHorizontalPolynomial, frobInner_eq_sum, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, ←sq]
    apply (Finset.sum_le_sum (fun a _ => Finset.sum_le_sum fun t _ => hpoint a t)).trans_eq
    simp only [U, E, frobInner_eq_sum, ←sq, Finset.mul_sum]
    calc
      _ = ∑ a : Fin d, ∑ j ∈ s, ∑ t : Fin d, w j * X j.val v a t ^ 2 := by
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.sum_comm]
      _ = _ := by rw [Finset.sum_comm]

private theorem near_raw_trace_identity {d m : ℕ} (v : Fin m → Fin d → ℝ) (γ : ℝ) (H : FramedCombination) :
    (rawVerticalError v γ H).trace = -(1-γ)⁻¹ * (projS v (evaluateFramed v H)).trace := by
  have ht : ((rawVerticalLeading v γ ⌈1280*Real.log (d:ℝ)⌉₊) H).trace=0 := by
    simp only [rawVerticalLeading, LinearMap.sum_apply, LinearMap.smul_apply,
      verticalLevel, Finsupp.linearCombination_apply, Finsupp.sum, Matrix.trace_sum,
      Matrix.trace_smul, smul_eq_mul]
    simp [Matrix.trace, Matrix.diag, FramedShape.matrix_diag_eq_zero]
  simp only [rawVerticalError, Matrix.trace_add, ht, zero_add, corrPrimal, LinearMap.smul_apply,
    LinearMap.sub_apply, LinearMap.id_apply, Matrix.trace_smul, Matrix.trace_sub, smul_eq_mul,
    VerticalMPCollision.evaluateFramed_trace_eq_zero, mul_zero, zero_sub, mul_neg, neg_mul]

private theorem near_raw_trace_sq_le {d m : ℕ} (v : Fin m → Fin d → ℝ) (hm : m≠0)
    {γ : ℝ} (hu : γ ≤ 3/4) (H : FramedCombination) (hw : wishartStatistic v ≤ 4096) :
    (rawVerticalError v γ H).trace^2 ≤
      65536*frobInner (evaluateFramed v H) (evaluateFramed v H) := by
  rw [near_raw_trace_identity]
  by_cases hM : IsUnit (gramMatrix v).det
  · let X := evaluateFramed v H
    have hpair : (projS v X).trace = -frobInner (projPerp v 1) X := by
      have hT := VerticalMPCollision.evaluateFramed_trace_eq_zero v H
      have hh := frobInner_projS_comm v hM (1 : Mat d) X
      rw [frobInner_one_left] at hh
      rw [←hh, projPerp_apply, frobInner_comm (1 - projS v 1) X, frobInner_sub_right,
        frobInner_comm X 1, frobInner_one_left, show X.trace = 0 from hT,
        frobInner_comm X _, zero_sub, neg_neg]
    rw [hpair, neg_mul_neg, mul_pow]
    have hi : (1-γ)⁻¹ ≤ 4 := by rw [←one_div, div_le_iff₀ (by linarith)]; linarith
    apply mul_le_mul (pow_le_pow_left₀ (inv_nonneg.mpr (by linarith)) hi 2)
      ((frobInner_sq_le_self_mul_self _ _).trans (mul_le_mul_of_nonneg_right
        ((frob_projected_identity_le_wishartStatistic hm v hM).trans hw) (frobInner_self_nonneg _)))
      (sq_nonneg _) (by norm_num) |>.trans_eq
    ring
  · rw [projS_apply, Matrix.nonsing_inv_apply_not_isUnit _ hM, Matrix.zero_mulVec, map_zero,
      Matrix.trace_zero, mul_zero, zero_pow (by decide)]
    exact mul_nonneg (by norm_num) (frobInner_self_nonneg _)

/-- The normalized raw trace has radius `d^(-1/2+ε/2)` with vanishing
failure probability, uniformly over the retained-size schedule. -/
theorem near_raw_trace {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) {m : ℕ → ℕ}
    (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (hc : ∀ᶠ d : ℕ in atTop, c d 1 = 0)
    (hv : ∀ᶠ d : ℕ in atTop, leadingVariance (aspect d (m d)) (retainedWith ε c S d) ≤ 1) :
    ∃ t : ℕ → ℝ, t =o[atTop] inverseDegreeCube (degree ε) ∧
      GaussianSampleGood (m := m) (fun d v =>
        |(rawVerticalError v (aspect d (m d)) (source ε c S d)).trace / d| ≤ t d) := by
  refine ⟨seedRate ε, seedRate_small hε hε', ?_⟩
  have hz (a : ℝ) (ha : 0 < a) : Tendsto (fun d : ℕ => (d : ℝ)^(-a)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop ha).comp tendsto_natCast_atTop_atTop
  have hzero := ((hz 2 (by norm_num)).add ((hz ε hε).const_mul (65536 * 32)))
  unfold GaussianSampleGood
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [mul_zero, add_zero, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hzero)
    (.of_forall fun _ => zero_le)
  filter_upwards [ha.aspect_range, hc, hv, eventually_ge_atTop (1 : ℕ)]
    with d hg hc hv hd
  let γ := aspect d (m d)
  let H := source ε c S d
  let μ := gaussianSample d (m d)
  let E := fun v : Fin (m d) → Fin d → ℝ => frobInner (evaluateFramed v H) (evaluateFramed v H)
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hr : 0 < seedRate ε d := Real.rpow_pos_of_pos hd' _
  have hcal : (m d : ℝ)/(d : ℝ)^2 ≤ γ/2 := by unfold γ aspect; apply le_of_eq; ring
  have hm : (d : ℝ)^2/8 ≤ m d := by
    have h := (le_div_iff₀ (sq_pos_of_pos hd')).mp hg.1
    linarith only [h]
  have hmn : m d ≠ 0 := Nat.ne_of_gt (by exact_mod_cast (lt_of_lt_of_le (by positivity) hm : (0:ℝ) < m d))
  have hmass := hv
  unfold retainedWith at hmass
  rw [retained_leadingVariance_eq _ _ _ _ hc] at hmass
  have hE : ∫ v, E v ∂μ ≤ 32*d :=
    near_source_energy hd (by dsimp [γ,aspect]; positivity) hcal _
      (retained_support_proper _ _ _ _ hc) hmass
  have hI : Integrable E μ := by
    simp only [E, frobInner_eq_sum, ←sq]
    exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ =>
      ((evaluateFramed_isPolyFn H i j).pow 2).integrable))
  let R := ((d:ℝ)*seedRate ε d)^2
  let W := {v : Fin (m d) → Fin d → ℝ | 4096 < wishartStatistic v}
  let A := {v : Fin (m d) → Fin d → ℝ | R < 65536*E v}
  have hR : 0 < R := by dsimp only [R]; positivity
  have hA : μ A ≤ ENNReal.ofReal (65536*(32*d)/R) := by
    have he := ((hI.const_mul 65536).div_const R).measure_le_integral
      (Eventually.of_forall fun v => div_nonneg (mul_nonneg (by norm_num) (frobInner_self_nonneg _)) hR.le)
      (s := A) (fun v h => (le_div_iff₀ hR).mpr (by simpa only [one_mul] using h.le))
    apply he.trans
    rw [integral_div, integral_const_mul]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hE (by norm_num)) hR.le)
  have hsub : {v | seedRate ε d < |(rawVerticalError v γ H).trace/d|} ⊆ W ∪ A := by
    intro v h
    by_cases hw : v ∈ W
    · exact Or.inl hw
    · right
      change R < 65536*E v
      have hs := near_raw_trace_sq_le v hmn hg.2 H (le_of_not_gt hw)
      apply lt_of_lt_of_le _ hs
      change ((d:ℝ)*seedRate ε d)^2 < _
      rw [←sq_abs (rawVerticalError v γ H).trace]
      apply (sq_lt_sq₀ (mul_nonneg hd'.le hr.le) (abs_nonneg _)).mpr
      rw [mul_comm]
      apply (lt_div_iff₀ hd').mp
      simpa only [Set.mem_ofPred_eq, abs_div, abs_of_pos hd'] using h
  have hW := wishartStatistic_tail_le (by omega : 0 < d) hm
  simp only [not_le]
  apply ((measure_mono hsub).trans (measure_union_le W A)).trans ((add_le_add hW hA).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  change 1/(128*(d:ℝ)^2) + 65536*(32*d)/((d:ℝ)*seedRate ε d)^2 ≤
    (d:ℝ)^(-(2:ℝ)) + (65536*32)*(d:ℝ)^(-ε)
  have hpow : (d : ℝ) * (seedRate ε d)^2 = (d : ℝ)^ε := by
    unfold seedRate
    rw [← Real.rpow_natCast ((d : ℝ)^_) 2, ← Real.rpow_mul hd'.le]
    nth_rw 1 [← Real.rpow_one (d : ℝ)]
    rw [← Real.rpow_add hd']
    congr 1
    push_cast
    ring
  apply add_le_add
  · rw [Real.rpow_neg hd'.le, Real.rpow_two, ← one_div]
    gcongr
    nlinarith only [sq_nonneg (d : ℝ)]
  · rw [Real.rpow_neg hd'.le, ← hpow, mul_pow]
    apply le_of_eq
    field_simp

/-- The raw error is controlled by its trace-free remainder, finite-label forcing,
its normalized trace, and the inverse approximation. -/
theorem vertical_reduction_near_optimal {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) {m : ℕ → ℕ}
    (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ) (C : ℝ) (hS : ∀ d, (S d : ℝ) ≤ C * (degree ε d : ℝ))
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (hc : ∀ᶠ d : ℕ in atTop, c d 1 = 0)
    (hv : ∀ᶠ d : ℕ in atTop, leadingVariance (aspect d (m d)) (retainedWith ε c S d) ≤ 1)
    {B : ℝ} (hB : 0 ≤ B) (hM : ∀ᶠ d : ℕ in atTop,
      FiniteForcing.costMoment (aspect d (m d)) (retainedWith ε c S d) ≤ B) :
    ∃ ρ : ℕ → ℝ, ρ =o[atTop] inverseDegreeCube (degree ε) ∧
      ∀ r : ℕ → ℝ,
        Tendsto (fun d => gaussianSample d (m d) {v | ¬QFBound
          (verticalTraceFreeRemainder v (aspect d (m d)) (source ε c S d)) (r d)}) atTop (𝓝 0) →
        Tendsto (fun d => gaussianSample d (m d) {v | ¬QFBound
          (rawVerticalError v (aspect d (m d)) (source ε c S d)) (r d + ρ d)}) atTop (𝓝 0) := by
  obtain ⟨f, hf, hF⟩ := near_finite_forcing hε hε' c S C hS ha hc hv hB hM
  obtain ⟨t, ht, hT⟩ := near_raw_trace hε hε' c S ha hc hv
  have hi : (fun d : ℕ => (degree ε d : ℝ) / (d : ℝ)) =o[atTop] inverseDegreeCube (degree ε) := by
    simpa only [pow_one, Real.rpow_one] using pow_div_dimension hε' 1 (t := 1)
      (by unfold exponent; push_cast; linarith)
  have hi' : nearInverseRadius ε =o[atTop] inverseDegreeCube (degree ε) := hi.const_mul_left _
  have hgood : GaussianSampleGood (m := m) (fun d v => QFBound
      (rawVerticalError v (aspect d (m d)) (source ε c S d) -
       verticalSignedCollisionError v (aspect d (m d)) (source ε c S d))
      (nearInverseRadius ε d)) := by
    have hlim := (hi.trans_tendsto (quadraticDegree.slack_tendsto (degree_tendsto hε'))).const_mul 31
    unfold GaussianSampleGood
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hlim)
      (.of_forall fun _ => zero_le)
    exact vertical_inverse_near_optimal hε hε' S C hS c ha hc hv
  refine ⟨fun d => 2 * f d + t d + 2 * nearInverseRadius ε d,
    ((hf.const_mul_left 2).add ht).add (hi'.const_mul_left 2), ?_⟩
  intro r hr
  change GaussianSampleGood (m := m) (fun d v => QFBound _ _) at hr ⊢
  apply (((hr.and hF).and hT).and hgood).mono
  filter_upwards [hc, eventually_ge_atTop (1 : ℕ)] with d h1 hd v hg
  let H := source ε c S d
  let γ := aspect d (m d)
  let A := rawVerticalError v γ H
  let B := verticalSignedCollisionError v γ H
  let F := finiteCoefficientRawResponse H v γ (T d)
  let R := verticalTraceFreeRemainder v γ H
  have hH : H ∈ horizontalSpace := properHorizontalPolynomial_mem_horizontalSpace _ _ _
    (retained_support_proper _ _ _ _ h1)
  have splitB : verticalTraceFreePart B = R + verticalTraceFreePart F := by
    dsimp only [R, B, F, verticalTraceFreeRemainder, verticalSignedCollisionError, verticalTraceFreePart]
    rw [actual_horizontalRawMPError_eq_finite_add_remainder H hH]
    simp only [Matrix.trace_sub, Matrix.trace_add, sub_div, add_div, sub_smul, add_smul]
    abel
  have hI : QFBound (1 : Mat d) 1 := by
    refine ⟨Matrix.isSymm_one, fun x => ?_⟩
    have hx : 0 ≤ x ⬝ᵥ x := by simpa using dotProduct_star_self_nonneg x
    simp [abs_of_nonneg hx]
  have hR : QFBound R (r d) := hg.1.1.1
  have hB : QFBound (verticalTraceFreePart B) (r d + 2*f d) := by
    rw [splitB]
    exact hR.add (verticalTraceFreePart_qf hd hg.1.1.2)
  have hscalar : QFBound ((A.trace/d) • (1 : Mat d)) (t d) := by
    apply (hI.smul _).mono
    simpa only [mul_one] using hg.1.2
  have hDiff := verticalTraceFreePart_qf hd hg.2
  change QFBound (verticalTraceFreePart (A-B)) _ at hDiff
  rw [verticalTraceFreePart_sub] at hDiff
  have hsum := ((hDiff.add hB).add hscalar)
  rw [sub_add_cancel] at hsum
  change QFBound (A - _ + _) _ at hsum
  rw [sub_add_cancel] at hsum
  exact hsum.mono (le_of_eq (by ring))

end VerticalReduction

/-- **The vertical error at the schedule `degree ε`.** If the trace-free remainder has radius `r`, the
vertical error of the proper vertical map has radius `r + ρ + K⁻⁸`, with `ρ = o(K⁻³)` from the reduction:
the cap difference (proved above) plus the reduction (new). This is the quantity the construction
(`ConstructionControl.vertical`) asks for. -/
theorem vertical_error_near_optimal {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) {m : ℕ → ℕ}
    (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ) (C : ℝ) (hS : ∀ d, (S d : ℝ) ≤ C * (degree ε d : ℝ))
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (hc : ∀ᶠ d : ℕ in atTop, c d 1 = 0)
    (hv : ∀ᶠ d : ℕ in atTop, leadingVariance (aspect d (m d)) (retainedWith ε c S d) ≤ 1)
    {B : ℝ} (hB : 0 ≤ B) (hM : ∀ᶠ d : ℕ in atTop,
      FiniteForcing.costMoment (aspect d (m d)) (retainedWith ε c S d) ≤ B) :
    ∃ ρ : ℕ → ℝ, ρ =o[atTop] inverseDegreeCube (degree ε) ∧
      ∀ r : ℕ → ℝ,
        Tendsto (fun d => gaussianSample d (m d) {v | ¬QFBound
          (verticalTraceFreeRemainder v (aspect d (m d)) (source ε c S d)) (r d)}) atTop (𝓝 0) →
        Tendsto (fun d => gaussianSample d (m d) {v | ¬QFBound
          (verticalError v (aspect d (m d)) (degree ε d) (source ε c S d))
          (inverseDegreeEighth (degree ε) d + (r d + ρ d))}) atTop (𝓝 0) := by
  obtain ⟨ρ, hρ, hred⟩ := vertical_reduction_near_optimal hε hε' c S C hS ha hc hv hB hM
  refine ⟨ρ, hρ, fun r hr => ?_⟩
  have hraw := hred r hr
  have hzero : Tendsto smallFailure atTop (𝓝 0) := by
    change Tendsto (fun d : ℕ => ENNReal.ofReal ((d : ℝ) ^ (-2 : ℝ))) atTop (𝓝 0)
    have ht : Tendsto (fun d : ℕ => (d : ℝ) ^ (-2 : ℝ)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop
    simpa only [smallFailure, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ht
  have hcap := vertical_cap_probability_near_optimal hε hε' m c S
    (ha.aspect_range.mono fun _ h => ⟨by linarith only [h.1], h.2⟩) hc hv
  apply failure_tendsto_zero_of_le_add hzero hraw
  filter_upwards [hcap] with d h
  let R := fun v : Fin (m d) → Fin d → ℝ => rawVerticalError v (aspect d (m d)) (source ε c S d)
  let V := fun v : Fin (m d) → Fin d → ℝ =>
    verticalError v (aspect d (m d)) (degree ε d) (source ε c S d)
  have hsub : {v | ¬QFBound (V v) (inverseDegreeEighth (degree ε) d + (r d + ρ d))} ⊆
      {v | ¬QFBound (V v - R v) (inverseDegreeEighth (degree ε) d)} ∪
        {v | ¬QFBound (R v) (r d + ρ d)} := by
    intro v hv
    by_cases hd : QFBound (V v - R v) (inverseDegreeEighth (degree ε) d)
    · exact Or.inr (fun hr => hv (by simpa only [sub_add_cancel] using hd.add hr))
    · exact Or.inl hd
  apply (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add ?_ le_rfl))
  simpa only [smallFailure, Real.rpow_neg (Nat.cast_nonneg d), Real.rpow_two, inv_pow] using h

/-! ## C. The vertical estimate -/

/-- The vertical estimate at the near-optimal degree: a deterministic radius `o(K⁻³)` for the
trace-free remainder of the correction. -/
structure VerticalEstimate (ε : ℝ) (m : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ) where
  verticalRadius : ℕ → ℝ
  vertical_small : verticalRadius =o[atTop] inverseDegreeCube (degree ε)
  vertical : Tendsto (fun d => gaussianSample d (m d) {v | ¬QFBound
    (verticalTraceFreeRemainder v (aspect d (m d)) (source ε c S d)) (verticalRadius d)})
    atTop (𝓝 0)

/-- Membership in the two actual calibrated families at this schedule. -/
def IsCalibratedHorizontalFamily {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1/2)
    (m : ℕ → ℕ) (c : ℕ → ℕ → ℝ) : Prop :=
  let P := witness hε hε'
  (m = P.sampleMinus ∧ c = P.primalCoefficients) ∨ (m = P.samplePlus ∧ c = P.dualCoefficients)

section VerticalChannels

open HorizontalMPEvolution VerticalLongFiniteCoefficients MPForcedRecurrence
  RemainingScaffold.VerticalLong.SingleHitDefect NonrootSourceSurrogate

local notation "T" => (fun d : ℕ => ⌈1280 * Real.log (d : ℝ)⌉₊)

/-- The centered signed convolution after retaining its derivative receiver and its projected
created kernel. These two leading responses can cancel terms of the projected diagonal. -/
noncomputable def centeredCollisionResidual {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (H : FramedCombination) : Mat d :=
  verticalTraceFreePart (rawPrimitiveConvolution v γ
    (forcingPrimitive (-horizontalPositiveInitialCollision H v) (collisionRemainderForcing H v)) (T d) -
    (derivativeInverseReceiver H v + (1 / (1-γ)) • principalSignedCreatedKernel H v (T d)))

/-- The error of the two-step diagonal trial against the actual inverse lift. -/
noncomputable def projectedTrialResidual {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (H : FramedCombination) : Mat d :=
  verticalTraceFreePart ((1-γ)⁻¹ • verticalDiagonalTrial v γ H -
    (1-γ)⁻¹ • projPerp v (offdiagInverseLiftDiagonal v (evaluateFramed v H)))

/-- The coefficient left on the trace-free projected identity after subtracting the average
receiver. The radial correction and trial feedback use the same sample weights. -/
noncomputable def verticalFeedbackCoefficient {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (H : FramedCombination) : ℝ :=
  let p := verticalDiagonalPolynomial (d := d) γ
  let w := directSourceWeight H p v
  (1-γ)⁻¹ * (sourceScalar v (trialWeights v γ p w) -
    (sourceScalar v w - ((1 : Fin m → ℝ) ⬝ᵥ w)/(d : ℝ)))

/-- Exact decomposition on the original sample, including its common scalar feedback. -/
theorem vertical_remainder_channels {d m : ℕ} (v : Fin m → Fin d → ℝ) (γ : ℝ)
    (H : FramedCombination) :
    verticalTraceFreeRemainder v γ H =
      (centeredCollisionResidual v γ H + projectedTrialResidual v γ H) +
      (verticalTraceFreePart ((1-γ)⁻¹ • signedCreatedField H v (T d)) +
        verticalConstraintRemainder v γ H) + verticalFeedbackCoefficient v γ H • traceFreeIdentity v := by
  have hadd (X Y : Mat d) : verticalTraceFreePart (X + Y) =
      verticalTraceFreePart X + verticalTraceFreePart Y := by
    simp only [verticalTraceFreePart, Matrix.trace_add, add_div, add_smul]; abel
  have hfront : verticalTraceFreeRemainder v γ H - verticalReceiverRemainder v γ H =
      centeredCollisionResidual v γ H + projectedTrialResidual v γ H := by
    change verticalTraceFreePart (_ - _) - verticalTraceFreePart (_ - _) = _
    unfold centeredCollisionResidual projectedTrialResidual
    rw [← verticalTraceFreePart_sub, ← hadd]
    congr 1
    abel
  have hmid := receiver_sub_average_receiver v γ H
  have htail := average_sub_constraint v γ H
  have hcoef : verticalFeedbackTerm v γ H - verticalRadialTerm v γ H =
      verticalFeedbackCoefficient v γ H • traceFreeIdentity v := by
    unfold verticalFeedbackTerm verticalRadialTerm verticalFeedbackCoefficient directSourceWeight
    dsimp only
    rw [← sub_smul]
    congr 1
    ring
  rw [hcoef] at hmid
  linear_combination (norm := abel) hfront + hmid + htail

/-- The coupled collision and restored-column constraint, evaluated on the original sample.
Its only explicit projection is the identity with the mean sample weight. -/
noncomputable def restoredCollisionResidual {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (H : FramedCombination) (U : ℝ) : Mat d :=
  let p := verticalDiagonalPolynomial (d:=d) γ
  let w := directSourceWeight H p v
  verticalTraceFreePart (rawPrimitiveConvolution v γ
    (forcingPrimitive (-horizontalPositiveInitialCollision H v) (collisionRemainderForcing H v)) (T d) +
    (1-γ)⁻¹ • (offdiagLift v (trialWeights v γ p w) - RestoredColumn.restoredDiagonal v γ H U -
      (((1 : Fin m → ℝ) ⬝ᵥ w)/(d:ℝ)) • projPerp v (1 : Mat d)))

/-- The derivative receiver and the entire signed-created field cancel on each sample. -/
theorem restoredCollisionResidual_eq {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (H : FramedCombination) (U : ℝ) :
    restoredCollisionResidual v γ H U = (centeredCollisionResidual v γ H +
      verticalTraceFreePart ((1-γ)⁻¹ • signedCreatedField H v (T d))) +
      RestoredColumn.constraintRemainder v γ H U := by
  have hadd (X Y : Mat d) : verticalTraceFreePart (X + Y) =
      verticalTraceFreePart X + verticalTraceFreePart Y := by
    simp only [verticalTraceFreePart, Matrix.trace_add, add_div, add_smul]; abel
  unfold restoredCollisionResidual centeredCollisionResidual RestoredColumn.constraintRemainder
  rw [←hadd,←hadd]
  congr 1
  unfold derivativeInverseReceiver principalSignedCreatedKernel signedCreatedField directSourceWeight
  simp only [LinearMap.sub_apply,LinearMap.id_apply,constraintImage_apply,Matrix.mulVec_sub,Matrix.mulVec_smul,
    map_add,map_sub,map_smul,one_div,smul_sub]
  apply congrArg verticalTraceFreePart
  module

/-- An operator estimate at scale `d^(-1/2+ε/2)` for a specified source response. -/
def VerticalChannelBound (ε : ℝ) (m : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ)
    (F : {d s : ℕ} → (Fin s → Fin d → ℝ) → ℝ → FramedCombination → Mat d) : Prop :=
  GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
    QFBound (F v (aspect d (m d)) (source ε c S d)) (seedRate ε d))

open Polynomial Matrix GramRankOne MPInverse ProjectedIdentityFeedback

/-- The two-step trial has scalar feedback of order k³ on the energy gates. -/
private theorem trial_scalar_on_gates {d m k₀ : ℕ} (hd : 2≤ d) (hk : 1≤ k₀) (hm : m≤ d^2) (v : Fin m → Fin d → ℝ)
    (H : FramedCombination) {γ : ℝ} (hγ : 1/4≤γ) (hγ' : γ≤3/4) (hG : feedbackWindow γ v)
    (hJ : ‖H2Covariance.h2Gram v‖≤2) (hD : ‖centeredPolynomialKernel v γ (verticalDiagonalPolynomial (d:=d) γ)‖≤1)
    (hE : frobInner (evaluateFramed v H) (evaluateFramed v H) ≤ (d:ℝ)*(k₀:ℝ)^4)
    (hP : ‖(offdiagGram v)⁻¹-aeval (offdiagGram v) (verticalDiagonalPolynomial (d:=d) γ)‖ ≤ ((d:ℝ)⁻¹)^2)
    (hdiag : traceFreeIdentityDiagonal v ⬝ᵥ traceFreeIdentityDiagonal v ≤ (1024*(k₀:ℝ))^2/(d:ℝ)) :
    let p := verticalDiagonalPolynomial (d:=d) γ
    let w := directSourceWeight H p v
    |sourceScalar v (trialWeights v γ p w)| ≤ ((3*120801*1024+9)*808) * (k₀:ℝ)^3 := by
  let k : ℝ := k₀
  let p := verticalDiagonalPolynomial (d:=d) γ
  let w := aeval (offdiagGram v) p *ᵥ constraintMap v (evaluateFramed v H)
  let u := (traceFreeDiagonalCoordinates v)ᵀ *ᵥ w
  let D := centeredPolynomialKernel v γ p
  let q := trialCoordinates v γ p w
  let B := 808*(Real.sqrt d*k^2)
  let L : ℝ := 3*120801*1024
  have hk' : 1≤ k := by dsimp only [k];exact_mod_cast hk
  have hk0 := zero_lt_one.trans_le hk'
  have hd' : 1≤(d:ℝ) := by exact_mod_cast (show 1≤ d by omega)
  have hd0 := zero_lt_one.trans_le hd'
  have hB : 0≤ B := by dsimp only [B];positivity
  have hu : euclidean u ≤ 404*(Real.sqrt d*k^2) :=
    (diagonal_trial_source_gates (by omega) v hγ hγ' H hG hJ hP (by positivity)
      (by simpa only [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),←pow_mul] using hE)).2.2.1
  have hr0 : 0≤1-γ := by linarith
  have hr1 : 1-γ≤1 := by linarith
  have hq : euclidean q ≤ B := by
    apply (euclidean_sub ((1-γ) • u) ((1-γ)^2 • (D *ᵥ u))).trans
    rw [euclidean_smul,euclidean_smul,abs_of_nonneg hr0,abs_of_nonneg (sq_nonneg _)]
    have he := (euclidean_mulVec D u).trans (mul_le_mul hD hu (euclidean_nonneg _) zero_le_one)
    have h₁ := mul_le_mul hr1 hu (euclidean_nonneg _) zero_le_one
    have h₂ := mul_le_mul (pow_le_one₀ hr0 hr1 (n:=2)) he (euclidean_nonneg _) zero_le_one
    dsimp only [B]
    linarith only [h₁,h₂]
  have he : q ⬝ᵥ q ≤ 9*B^2 := by
    rw [←euclidean_sq]
    exact (pow_le_pow_left₀ (euclidean_nonneg _) hq 2).trans (by nlinarith only [sq_nonneg B])
  have hI := identityFeedbackScalar_abs_le_of_diagonal_energy (by omega) hm v hγ hγ' hG hJ (k₀) q hB hdiag he
  have hS := (polynomialFeedback_abs_le_inverse_add_tail_of_h2 hd hm v hJ hB p hP q he).trans (add_le_add hI (le_refl _))
  have hdim : (d:ℝ)^(-(1/2):ℝ)*Real.sqrt d=1 := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_add hd0,neg_add_cancel,Real.rpow_zero]
  have hδ : ((d:ℝ)⁻¹)^2 ≤ (d:ℝ)^(-(1/2):ℝ) := by
    rw [←Real.rpow_neg_one,←Real.rpow_ofNat ((d:ℝ)^(-1:ℝ)),←Real.rpow_mul hd0.le]
    exact Real.rpow_le_rpow_of_exponent_le hd' (by norm_num)
  rw [show (-(1/2):ℝ) = -1/2 by norm_num] at hdim hδ
  have hS' : |sourceScalar v (trialWeights v γ p w)| ≤ (L+9)*808*k^3 := by
    apply hS.trans
    change L*k*(d:ℝ)^(-1/2:ℝ)*B+9*((d:ℝ)⁻¹)^2*B ≤ _
    calc
      _ ≤ L*k*(d:ℝ)^(-1/2:ℝ)*B+9*(d:ℝ)^(-1/2:ℝ)*B := by gcongr
      _ = L*808*k^3+9*808*k^2 := by dsimp only [B];linear_combination (L*808*k^3+9*808*k^2)*hdim
      _ ≤ _ := by nlinarith only [pow_le_pow_right₀ hk' (by decide : 2≤3)]
  exact hS'

/-- Removing the mean weight leaves the radial fluctuation, of order k². -/
private theorem radial_scalar_on_gates {d m k₀ : ℕ} (hd : 1≤ d) (v : Fin m → Fin d → ℝ)
    (H : FramedCombination) {γ : ℝ} (hγ : 1/4≤γ) (hγ' : γ≤3/4) (hG : feedbackWindow γ v)
    (hJ : ‖H2Covariance.h2Gram v‖≤2)
    (hE : frobInner (evaluateFramed v H) (evaluateFramed v H) ≤ (d:ℝ)*(k₀:ℝ)^4)
    (hP : ‖(offdiagGram v)⁻¹-aeval (offdiagGram v) (verticalDiagonalPolynomial (d:=d) γ)‖ ≤ ((d:ℝ)⁻¹)^2)
    : let w := directSourceWeight H (verticalDiagonalPolynomial (d := d) γ) v
      |sourceScalar v w - ((1 : Fin m → ℝ) ⬝ᵥ w)/d| ≤ 404*(k₀:ℝ)^2 := by
  let w := aeval (offdiagGram v) (verticalDiagonalPolynomial (d:=d) γ) *ᵥ constraintMap v (evaluateFramed v H)
  have hdp : (0:ℝ)< d := by exact_mod_cast hd
  have hw : euclidean w ≤ 202*(Real.sqrt d*(k₀:ℝ)^2) :=
    (diagonal_trial_source_gates hd v hγ hγ' H hG hJ hP (by positivity)
      (by simpa only [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),←pow_mul] using hE)).2.2.2
  have hη := scaffold_eta_energy_le_of_h2 (by omega) v hJ
  have hcs : (eta v ⬝ᵥ w)^2 ≤ (eta v ⬝ᵥ eta v)*(w ⬝ᵥ w) := by
    simpa only [dotProduct,pow_two] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m)) (eta v) w
  have hws := pow_le_pow_left₀ (euclidean_nonneg _) hw 2
  rw [euclidean_sq] at hws
  have hp := hcs.trans (mul_le_mul hη hws (by rw [←euclidean_sq];positivity) (by positivity))
  simp only [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),←pow_mul] at hp
  have hscalar : |sourceScalar v w-((1 : Fin m → ℝ) ⬝ᵥ w)/(d:ℝ)| ≤ 404*(k₀:ℝ)^2 := by
    rw [sourceScalar_apply,sampleNormVector,add_dotProduct,add_div]
    change |((1 : Fin m → ℝ) ⬝ᵥ w)/(d:ℝ)+(eta v ⬝ᵥ w)/(d:ℝ)-((1 : Fin m → ℝ) ⬝ᵥ w)/(d:ℝ)|≤_
    rw [add_sub_cancel_left]
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs,div_pow,div_le_iff₀ (sq_pos_of_pos hdp)]
    apply hp.trans
    calc
      _ = (2*202^2)*((d:ℝ)^2*(k₀:ℝ)^4) := by ring
      _ ≤ 404^2*((d:ℝ)^2*(k₀:ℝ)^4) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = _ := by ring
  exact hscalar

/-- A free energy cutoff for the retained horizontal source. Only divergence
of k is needed to pay the 32d second moment at radius d k⁴. -/
private theorem source_energy_good_at {ε : ℝ} {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ) (S k : ℕ → ℕ)
    (hk : Tendsto k atTop atTop) (hc : ∀ᶠ d : ℕ in atTop, c d 1 = 0)
    (hv : ∀ᶠ d : ℕ in atTop, leadingVariance (aspect d (m d)) (retainedWith ε c S d) ≤ 1) :
    GaussianSampleGood (m := m) (fun d v =>
      let X := evaluateFramed v (source ε c S d)
      frobInner X X ≤ (d:ℝ)*(k d:ℝ)^4) := by
  have hlim := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<4)).comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hk)).const_mul 32
  have hrate : Tendsto (fun d => ENNReal.ofReal (32/(k d:ℝ)^4)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_ofNat,
      div_eq_mul_inv, mul_zero, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hlim
  apply feedback_good_of_rate hrate
  filter_upwards [hv, hc, hk.eventually_ge_atTop 1, eventually_ge_atTop (1:ℕ)] with d hv hc hk hd
  let H := source ε c S d
  let E := fun v : Fin (m d) → Fin d → ℝ =>
    frobInner (evaluateFramed v H) (evaluateFramed v H)
  let R := (d : ℝ) * (k d : ℝ)^4
  have hr : 0 < R := by dsimp [R]; positivity
  have hI : Integrable E (gaussianSample d (m d)) := by
    simp only [E, frobInner_eq_sum, ←sq]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      ((evaluateFramed_isPolyFn H i j).pow 2).integrable
  unfold retainedWith at hv
  rw [retained_leadingVariance_eq _ _ _ _ hc] at hv
  have hE : ∫ v, E v ∂gaussianSample d (m d) ≤ 32*d :=
    near_source_energy hd (by unfold aspect; positivity) (by unfold aspect; apply le_of_eq; ring)
      _ (retained_support_proper _ _ _ _ hc) hv
  have hprob := (hI.div_const R).measure_le_integral
    (.of_forall (fun v => div_nonneg (frobInner_self_nonneg _) hr.le))
    (s := {v | ¬ E v ≤ R}) (fun v h => (le_div_iff₀ hr).mpr (by simpa using (lt_of_not_ge h).le))
  apply hprob.trans
  rw [integral_div]
  apply ENNReal.ofReal_le_ofReal
  refine (div_le_div_of_nonneg_right hE hr.le).trans_eq ?_
  dsimp [R]
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  field_simp

private theorem diagonal_energy_good_at {m : ℕ → ℕ} (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      feedbackWindow (aspect d (m d)) v → traceFreeIdentityDiagonal v ⬝ᵥ traceFreeIdentityDiagonal v ≤
        (1024*(k d:ℝ))^2/(d:ℝ)) := by
  have hgeom := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/16) (by norm_num)).comp hk
  have hh := (feedback_rate_square 128).add (ENNReal.tendsto_ofReal hgeom)
  simp only [ENNReal.ofReal_zero,add_zero] at hh
  apply feedback_good_of_rate hh
  filter_upwards [feedback_dimensions ha,ha.aspect_range,eventually_ge_atTop (1:ℕ),
    hk.eventually_ge_atTop 1] with d hdim hg hd hk
  have hb := identityDiagonalEnergy_failure_on_window_le (m:=m d) hd hdim.1 (k d) hk hg.1 hg.2
  simpa only [not_imp,not_le,feedbackWindow,one_div,inv_pow,Function.comp_apply] using hb

/-- Three source-independent gates for the Gram spectrum and the two-step
diagonal trial. -/
private theorem near_trial_gates {m : ℕ → ℕ}
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) :
    GaussianSampleGood (m := m) (fun d v =>
      let γ := aspect d (m d)
      feedbackWindow γ v ∧ ‖H2Covariance.h2Gram v‖ ≤ 2 ∧
      ‖centeredPolynomialKernel v γ (verticalDiagonalPolynomial (d := d) γ)‖ ≤ 1) := by
  have hcal (d : ℕ) : 2*((m d:ℝ)/(d:ℝ)^2)=aspect d (m d) := by unfold aspect; ring
  apply GaussianSampleGood.and
  · apply feedback_good_of_rate (feedback_rate_square 4)
    filter_upwards [eventually_offdiagGram_window_failure_le,ha.aspect_range] with d h hg
    exact h _ _ (hcal d) hg.1 hg.2
  apply GaussianSampleGood.and
  · apply feedback_good_of_rate (feedback_rate_square 16)
    filter_upwards [H2Covariance.eventually_h2Gram_norm_failure_le,ha.aspect_range] with d h hg
    simpa only [not_le] using h _ _ (hcal d) (by linarith only [hg.1]) hg.2
  · apply (feedback_centered_kernel_gate ha).mono
    filter_upwards [eventually_ge_atTop (1:ℕ)] with d hd v h
    exact h.trans (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hd) (by norm_num))

open private diagonal_trial_of_gates from proof.polynomial.vertical.diagonal_response

private theorem schur_kernel_rate {a : ℝ} (ha : 0 < a) :
    ∀ᶠ d : ℕ in atTop,
      schurPaddedFixedCenteredInverseRadius*(sharpenedTraceOrder 0 d:ℝ)^2*(d:ℝ)^(-1/2:ℝ)
        ≤ (d:ℝ)^(-1/2+a:ℝ) := by
  let C := schurPaddedFixedCenteredInverseRadius
  have hlog := ((isLittleO_log_rpow_rpow_atTop (6:ℝ) ha).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul |C|
  rw [mul_zero] at hlog
  filter_upwards [(sharpenedTraceOrder_isLittleO_log_cube 0).def zero_lt_one,
    hlog.eventually_le_const (by norm_num : (0:ℝ)<1),eventually_ge_atTop (1:ℕ)] with d hq hlog hd
  have hd' : 1≤(d:ℝ) := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd'
  have hq' : (sharpenedTraceOrder 0 d:ℝ) ≤ Real.log (d:ℝ)^3 := by
    simpa only [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg (pow_nonneg (Real.log_nonneg hd') 3),one_mul] using hq
  have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) hq' 2
  have hC : |C| *(Real.log (d:ℝ)^6) ≤ (d:ℝ)^a := by
    have hh : |C| * (Real.log (d:ℝ)^6)/(d:ℝ)^a ≤ 1 := by
      simpa only [Function.comp_apply,Real.rpow_ofNat,mul_div_assoc] using hlog
    simpa only [one_mul] using (div_le_iff₀ (Real.rpow_pos_of_pos hd0 _)).mp hh
  calc
    _ ≤ (|C| *(Real.log (d:ℝ)^6))*(d:ℝ)^(-1/2:ℝ) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul (le_abs_self C) (by simpa only [←pow_mul] using hpow) (sq_nonneg _) (abs_nonneg _)
    _ ≤ (d:ℝ)^a*(d:ℝ)^(-1/2:ℝ) := mul_le_mul_of_nonneg_right hC (by positivity)
    _ = _ := by rw [←Real.rpow_add hd0]; congr 1; ring


private theorem near_schur_kernel_gate {a : ℝ} (ha' : 0 < a) {m : ℕ → ℕ}
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ‖centeredPolynomialKernel v (aspect d (m d)) (verticalDiagonalPolynomial (d:=d) (aspect d (m d)))‖
        ≤ (d : ℝ)^(-1/2+a)) := by
  apply feedback_good_of_rate (feedback_rate_square 4)
  have hlog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 7
  filter_upwards [eventually_schurPaddedFixedCenteredInverse_failure_le 0 1280 (by norm_num),ha.aspect_range,
    feedback_dimensions ha,schur_kernel_rate ha',hlog] with d h hg hdim hrate hlog
  apply (measure_mono (fun v hh => ?_)).trans (h (m d) 0 0 _ hdim.2.2 (by unfold aspect;ring) hg.1 hg.2
    (by simpa only [rawVertexBudget,Nat.zero_add,Nat.mul_zero,Nat.cast_ofNat,Function.comp_apply] using hlog))
  simpa only [Set.mem_ofPred_eq,centeredPolynomialKernel,verticalDiagonalPolynomial,mpLongInverseCap,Nat.zero_max]
    using lt_of_le_of_lt hrate (lt_of_not_ge hh)

private theorem near_projected_inverse_gate {m : ℕ → ℕ} (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (H : ℕ → FramedCombination) (R : ℕ → ℝ) (hR : ∀ d, 0 ≤ R d) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      QFBound (evaluateFramed v (H d)) (R d) →
      QFBound (projPerp v (offdiagPolynomialLiftDiagonal v (verticalDiagonalPolynomial (d:=d) (aspect d (m d))) (evaluateFramed v (H d))) -
        projPerp v (offdiagInverseLiftDiagonal v (evaluateFramed v (H d)))) (51232 * (1+R d)/(d:ℝ)^4)) := by
  have h := feedback_rate_square (8/3)
  apply feedback_good_of_rate h
  filter_upwards [eventually_projectedOffdiagPolynomialDiagonal_sub_two_failure_le_calibrated 1280 (by norm_num),
    ha.aspect_range] with d hh hg
  refine (measure_mono (fun v hv => ?_)).trans ((hh (m d) 0 _ (R d) (fun v => evaluateFramed v (H d))
    (by unfold aspect; ring) hg.1 hg.2 (hR d)).trans ?_)
  · simpa only [not_imp,verticalDiagonalPolynomial,mpLongInverseCap,Nat.zero_max] using hv
  · apply ENNReal.ofReal_le_ofReal
    by_cases hd : (d:ℝ)=0
    · simp [hd]
    · field_simp; norm_num

variable {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1/2) (m : ℕ → ℕ)
  (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
  (c : ℕ → ℕ → ℝ) (hc : ∀ᶠ d : ℕ in atTop, c d 1 = 0) (S : ℕ → ℕ) (C : ℝ)
  (hS : ∀ d, (S d : ℝ) ≤ C * (degree ε d : ℝ))
  (hv : ∀ᶠ d : ℕ in atTop, leadingVariance (aspect d (m d)) (retainedWith ε c S d) ≤ 1)
include hε hε' ha hc hS hv

/-- Estimate the signed forcing at the logarithmic cap after retaining the two leading responses. -/
def CenteredCollisionEstimate : Prop :=
  VerticalChannelBound ε m c S centeredCollisionResidual

/-- Control the two-step Schur trial for the diagonal of the true inverse lift. -/
theorem projected_trial_near_optimal :
    VerticalChannelBound ε m c S projectedTrialResidual := by
  let a := ε/32
  have ha' : 0 < a := by dsimp [a]; positivity
  let k := fun d : ℕ => ⌈(d : ℝ)^a⌉₊
  let U := fun d : ℕ => (d:ℝ)^(1/2+3*a)
  have hk : Tendsto k atTop atTop := tendsto_nat_ceil_atTop.comp
    ((tendsto_rpow_atTop ha').comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have hl := (tendsto_rpow_atTop ha').comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hlarge := (tendsto_rpow_atTop (show 0 < ε/2 - 5*a by dsimp [a]; linarith)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply ((((near_trial_gates ha).and (near_schur_kernel_gate ha' ha)).and
    (source_energy_good_at c S k hk hc hv)).and (near_projected_inverse_gate ha (source ε c S) U
      (fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _))).mono
  filter_upwards [ha.aspect_range,hc,hl.eventually_ge_atTop 4,hlarge.eventually_ge_atTop 2000000,
    eventually_ge_atTop (1:ℕ),SourceSchurBudget.eventually_inverse_sub_two_norm_le_inverse_square 1280 (by norm_num)]
    with d hg h1 hk4 hbig hd hP v h
  let γ := aspect d (m d)
  let p := verticalDiagonalPolynomial (d:=d) γ
  let H := source ε c S d
  let b := (d:ℝ)^(-1/2+a)
  let B := 51232*(1+U d)/(d:ℝ)^4
  obtain ⟨⟨⟨⟨hG,hJ,_⟩,hD⟩,hE⟩,hI⟩ := h
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd1
  change 4 ≤ (d:ℝ)^a at hk4
  change 2000000 ≤ (d:ℝ)^(ε/2-5*a) at hbig
  have hkr : (k d : ℝ) ≤ 2*(d:ℝ)^a :=
    (Nat.ceil_lt_add_one (Real.rpow_nonneg hd0.le _)).le.trans (by linarith only [hk4])
  have hU1 : 1 ≤ U d := Real.one_le_rpow hd1 (by dsimp only [a]; linarith)
  have hU := zero_le_one.trans hU1
  have he : frobInner (evaluateFramed v H) (evaluateFramed v H) ≤ (U d)^2 := by
    refine hE.trans ?_
    have hroot : Real.sqrt d * (k d:ℝ)^2 ≤ U d := calc
      _ ≤ Real.sqrt d * (2*(d:ℝ)^a)^2 := by gcongr
      _ = Real.sqrt d * (4*((d:ℝ)^a)^2) := by ring
      _ ≤ Real.sqrt d * ((d:ℝ)^a*((d:ℝ)^a)^2) := by gcongr
      _ = U d := by
        rw [Real.sqrt_eq_rpow, ←Real.rpow_ofNat ((d:ℝ)^a),←Real.rpow_mul hd0.le,
          ←Real.rpow_add hd0,←Real.rpow_add hd0]
        dsimp [U]; congr 1; ring
    simpa only [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),←pow_mul] using
      pow_le_pow_left₀ (by positivity) hroot 2
  have hSour : H ∈ horizontalSpace := properHorizontalPolynomial_mem_horizontalSpace _ _ _
    (retained_support_proper _ _ _ _ h1)
  have hInv := hI (QFBound_of_frobInner_self_le
    (VerticalMPCollision.evaluateFramed_horizontalSpace_isSymm v H hSour) hU he)
  have hp : ‖(offdiagGram v)⁻¹ - aeval (offdiagGram v) p‖ ≤ ((d : ℝ)⁻¹)^2 := by
    simpa only [p, γ, verticalDiagonalPolynomial,mpLongInverseCap,Nat.zero_max] using
      hP (m d) 0 _ v hg.1 hg.2 hG
  have hb : b ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hd1 (by dsimp [a]; linarith)
  have ht := diagonal_trial_of_gates hd v hg.1 hg.2 H hG hJ hp hD hb hU he
  have hfac : |(1-γ)⁻¹| ≤ 4 := by
    rw [abs_inv, abs_of_pos (by dsimp [γ]; linarith only [hg.2] : 0 < 1-γ), ←one_div,
      div_le_iff₀ (by dsimp [γ]; linarith only [hg.2])]
    dsimp [γ]; linarith only [hg.2]
  have hchange : projectedTrialResidual v γ H =
      (verticalPolynomialDiagonalRemainder v γ H - verticalDiagonalTrialRemainder v γ H) +
      verticalTraceFreePart ((1-γ)⁻¹ • (projPerp v (offdiagPolynomialLiftDiagonal v p (evaluateFramed v H)) -
        projPerp v (offdiagInverseLiftDiagonal v (evaluateFramed v H)))) := by
    unfold projectedTrialResidual verticalPolynomialDiagonalRemainder verticalDiagonalTrialRemainder
    rw [←verticalTraceFreePart_sub, smul_sub]
    repeat rw [verticalTraceFreePart_sub]
    dsimp only [p]
    abel
  rw [hchange]
  refine (ht.add (verticalTraceFreePart_qf hd (hInv.smul ((1-γ)⁻¹)))).mono ?_
  have hb0 : 0 ≤ b := Real.rpow_nonneg hd0.le _
  have hi2 : ((d:ℝ)⁻¹)^2 ≤ b^2 := by
    apply pow_le_pow_left₀ (by positivity)
    rw [←Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hd1 (by linarith)
  have hBI : B ≤ 102464*(b^2 * U d) := by
    calc
      _ ≤ 102464*U d/(d:ℝ)^4 := by dsimp only [B]; apply div_le_div_of_nonneg_right _ (by positivity); linarith only [hU1]
      _ ≤ 102464*U d/(d:ℝ)^2 := by exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ hd1 (by decide : 2 ≤ 4))
      _ = 102464*((d:ℝ)⁻¹)^2*U d := by rw [inv_pow]; ring
      _ ≤ _ := by rw [←mul_assoc]; gcongr
  have hpow : b^2 * U d = (d:ℝ)^(-1/2+5*a) := by
    dsimp [b,U]
    rw [←Real.rpow_ofNat ((d:ℝ)^(-1/2+a)),←Real.rpow_mul hd0.le,←Real.rpow_add hd0]
    congr 1; ring
  change 3232*(b^2+160*((d:ℝ)⁻¹)^2)*U d + 2*(|(1-γ)⁻¹| * B) ≤ _
  calc
    _ ≤ 3232*(b^2+160*b^2)*U d + 2*(4*(102464*(b^2*U d))) := by
      gcongr <;> first | exact hfac | dsimp [B]; positivity
    _ ≤ 2000000*(b^2*U d) := by nlinarith only [mul_nonneg (sq_nonneg b) hU]
    _ ≤ (d:ℝ)^(ε/2-5*a)*(d:ℝ)^(-1/2+5*a) := by rw [hpow]; gcongr
    _ = seedRate ε d := by rw [←Real.rpow_add hd0]; unfold seedRate; congr 1; ring

omit hε hε' hS hv in
/-- One deterministic finite marked-pairing bound suffices for the signed creation channel.
The trace order can be chosen separately for each exponent. -/
theorem signed_created_of_marked_sum {p : ℕ} (hp : 0 < p) (hpa : 1 < (ε/4)*(2*p:ℕ))
    (hm : ∀ᶠ d : ℕ in atTop, CreatedTrace.markedSum (source ε c S d) (T d) (2*p) d (m d) ≤
      (d:ℝ)*((d:ℝ)^(-1/2+ε/4))^(2*p)) :
    VerticalChannelBound ε m c S
      (fun {d _} v γ H => verticalTraceFreePart ((1-γ)⁻¹ • signedCreatedField H v (T d))) := by
  have hproper : ∀ᶠ d : ℕ in atTop, source ε c S d ∈ horizontalSpace :=
    hc.mono fun d h => properHorizontalPolynomial_mem_horizontalSpace _ _ _ (retained_support_proper _ _ _ _ h)
  simpa only [VerticalChannelBound,seedRate,show -(1/2-ε/2) = -1/2+2*(ε/4) by ring] using
    CreatedTrace.good_of_marked_sum (source ε c S) T hproper ha hp hpa hm

/-- Control the centered signed field from a newly created coordinate before its Gram projection. -/
def SignedCreatedEstimate : Prop :=
  VerticalChannelBound ε m c S
    (fun {d _} v γ H => verticalTraceFreePart ((1-γ)⁻¹ • signedCreatedField H v (T d)))

/-- The dependent constraint after each physical-column test subtracts the capped sample
weights computed without that column. The source and size are the calibrated ones. -/
def RestoredConstraintEstimate : Prop :=
  GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
    QFBound (RestoredColumn.constraintRemainder v (aspect d (m d)) (source ε c S d)
      ((d:ℝ)^(1/2+ε/16))) (seedRate ε d / 2))

omit hε' hc hS hv in
/-- The independent parts of the restored columns cost at most half the working radius. -/
theorem constraint_difference_near_optimal :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) => QFBound
      (verticalConstraintRemainder v (aspect d (m d)) (source ε c S d) -
        RestoredColumn.constraintRemainder v (aspect d (m d)) (source ε c S d) ((d:ℝ)^(1/2+ε/16)))
      (seedRate ε d/2)) := by
  let a := ε/16
  have hap : 0 < a := by dsimp [a]; positivity
  have hh := RestoredColumn.constraint_difference_good (source ε c S) ha hap
    (near_schur_kernel_gate hap ha)
  have ht := (tendsto_rpow_atTop (show 0 < ε/2-3*a by dsimp [a]; linarith)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply hh.mono
  filter_upwards [eventually_ge_atTop (1:ℕ),ht.eventually_ge_atTop 64] with d hd hbig v h
  change 64 ≤ (d:ℝ)^(ε/2-3*a) at hbig
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  have he : (d:ℝ)^(ε/2-3*a)*(d:ℝ)^(-1/2+3*a) = seedRate ε d := by
    rw [←Real.rpow_add hd0]; unfold seedRate; congr 1; ring
  have hle := mul_le_mul_of_nonneg_right hbig (Real.rpow_nonneg hd0.le (-1/2+3*a))
  rw [he] at hle
  exact h.mono (by linarith only [hle])

omit hε' hc hS hv in
/-- The constraint follows from the restored weight change. -/
theorem constraint_response_near_optimal (hr : RestoredConstraintEstimate (ε:=ε) m c S) :
    VerticalChannelBound ε m c S verticalConstraintRemainder := by
  apply ((constraint_difference_near_optimal hε m ha c S).and hr).mono
  exact Eventually.of_forall fun d v h => by
    have eq := h.1.add h.2
    rw [sub_add_cancel] at eq
    exact eq.mono (by linarith)

/-- The scalar trial feedback, including its radial correction, costs at most `d^(ε/4)` with
high probability. This is the growth estimate needed in addition to the angular path bound. -/
theorem feedback_coefficient_near_optimal : GaussianSampleGood
    (fun d (v : Fin (m d) → Fin d → ℝ) =>
      |verticalFeedbackCoefficient v (aspect d (m d)) (source ε c S d)| ≤ (d : ℝ) ^ (ε/4)) := by
  let a := ε/32
  have ha' : 0 < a := by dsimp [a]; positivity
  let k := fun d : ℕ => ⌈(d : ℝ)^a⌉₊
  have hk : Tendsto k atTop atTop := tendsto_nat_ceil_atTop.comp
    ((tendsto_rpow_atTop ha').comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  let B : ℝ := 4 * ((3*120801*1024+9)*808+404)
  have hB : 0 < B := by norm_num [B]
  have hbig := (tendsto_rpow_atTop (show 0 < ε/4 - 3*a by dsimp [a]; linarith)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply (((near_trial_gates ha).and (diagonal_energy_good_at k hk ha)).and
    (source_energy_good_at c S k hk hc hv)).mono
  filter_upwards [ha.aspect_range, feedback_dimensions ha, hk.eventually_ge_atTop 1,
    hbig.eventually_ge_atTop (8*B), eventually_ge_atTop (2:ℕ),
    SourceSchurBudget.eventually_inverse_sub_two_norm_le_inverse_square 1280 (by norm_num)]
      with d hg hm hk1 hlarge hd hP v h
  let γ := aspect d (m d)
  let p := verticalDiagonalPolynomial (d:=d) γ
  let H := source ε c S d
  let w := directSourceWeight H p v
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hd0 := zero_lt_one.trans_le hd1
  have hkR : (1 : ℝ) ≤ k d := by exact_mod_cast hk1
  obtain ⟨⟨⟨hG,hJ,hD⟩,hy⟩,hE⟩ := h
  have hp : ‖(offdiagGram v)⁻¹ - aeval (offdiagGram v) p‖ ≤ ((d : ℝ)⁻¹)^2 := by
    simpa only [p, γ, verticalDiagonalPolynomial,mpLongInverseCap,Nat.zero_max] using
      hP (m d) 0 _ v hg.1 hg.2 hG
  have htrial := trial_scalar_on_gates hd hk1 hm.2.1 v H hg.1 hg.2 hG hJ hD hE hp (hy hG)
  have hrad := radial_scalar_on_gates (by omega : 1 ≤ d) v H hg.1 hg.2 hG hJ hE hp
  have hfac : |(1-γ)⁻¹| ≤ 4 := by
    rw [abs_inv, abs_of_pos (by dsimp [γ]; linarith only [hg.2] : 0 < 1-γ), ←one_div,
      div_le_iff₀ (by dsimp [γ]; linarith only [hg.2])]
    dsimp [γ]; linarith only [hg.2]
  change |(1-γ)⁻¹ * (sourceScalar v (trialWeights v γ p w) -
      (sourceScalar v w - ((1 : Fin (m d) → ℝ) ⬝ᵥ w)/d))| ≤ _
  rw [abs_mul]
  have hcost : |sourceScalar v (trialWeights v γ p w) -
      (sourceScalar v w - ((1 : Fin (m d) → ℝ) ⬝ᵥ w)/d)| ≤
      (((3*120801*1024+9)*808)+404)*(k d:ℝ)^3 := by
    apply (abs_sub _ _).trans
    refine (add_le_add htrial hrad).trans ?_
    nlinarith only [pow_le_pow_right₀ hkR (by decide : 2 ≤ 3)]
  refine (mul_le_mul hfac hcost (abs_nonneg _) (by norm_num)).trans ?_
  change 8*B ≤ (d : ℝ)^(ε/4-3*a) at hlarge
  have hr1 := Real.one_le_rpow hd1 ha'.le
  have hkr : (k d : ℝ) ≤ 2 * (d : ℝ)^a :=
    (Nat.ceil_lt_add_one (Real.rpow_nonneg hd0.le _)).le.trans (by linarith)
  calc
    _ = B * (k d:ℝ)^3 := by dsimp [B]; ring
    _ ≤ B * (2 * (d:ℝ)^a)^3 := by gcongr
    _ = (8*B)*(d:ℝ)^(3*a) := by
      rw [mul_pow, mul_comm (3:ℝ) a, Real.rpow_mul hd0.le, Real.rpow_ofNat]
      ring
    _ ≤ (d:ℝ)^(ε/4-3*a)*(d:ℝ)^(3*a) := by gcongr
    _ = (d:ℝ)^(ε/4) := by rw [← Real.rpow_add hd0]; congr 1; ring

/-- A single coupled observable at any radius inside the activation slack suffices for the
vertical estimate. The Gaussian column pin, the Schur trial, and the scalar feedback are proved. -/
theorem vertical_near_optimal_of_restored_collision {r : ℕ → ℝ}
    (hr : r =o[atTop] inverseDegreeCube (degree ε))
    (hjoint : GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      QFBound (restoredCollisionResidual v (aspect d (m d)) (source ε c S d)
        ((d:ℝ)^(1/2+ε/16))) (r d))) : Nonempty (VerticalEstimate ε m c S) := by
  have h2 := projected_trial_near_optimal hε hε' m ha c hc S C hS hv
  have h4 := constraint_difference_near_optimal hε m ha c S
  have hf := feedback_coefficient_near_optimal hε hε' m ha c hc S C hS hv
  have hp := AngularProjection.angular_projection_rate ha (show 0 < ε/4 by positivity)
  refine ⟨⟨fun d => r d + 540674 * seedRate ε d, hr.add ((seedRate_small hε hε').const_mul_left _), ?_⟩⟩
  apply (((hjoint.and h4).and h2).and (hf.and hp)).mono
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with d hd v h
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  obtain ⟨⟨⟨hj,h4⟩,h2⟩,hf,hp⟩ := h
  have htf : QFBound (traceFreeIdentity v) (2 * (270336 * (d : ℝ)^(-(1/2) + ε/4))) :=
    verticalTraceFreePart_qf hd hp
  have hprod := (htf.smul (verticalFeedbackCoefficient v (aspect d (m d)) (source ε c S d))).mono
    (mul_le_mul_of_nonneg_right hf (by positivity))
  have he : (d : ℝ)^(ε/4) * (2 * (270336 * (d : ℝ)^(-(1/2) + ε/4))) =
      540672 * seedRate ε d := by
    unfold seedRate
    rw [show -(1/2 - ε/2) = ε/4 + (-(1/2) + ε/4) by ring,
      Real.rpow_add hdR (ε/4) (-(1/2) + ε/4)]
    ring
  rw [he] at hprod
  let γ := aspect d (m d)
  let H := source ε c S d
  let U := (d:ℝ)^(1/2+ε/16)
  have heq : verticalTraceFreeRemainder v γ H =
      ((restoredCollisionResidual v γ H U +
        (verticalConstraintRemainder v γ H - RestoredColumn.constraintRemainder v γ H U)) +
        projectedTrialResidual v γ H) + verticalFeedbackCoefficient v γ H • traceFreeIdentity v := by
    rw [vertical_remainder_channels,restoredCollisionResidual_eq]
    abel
  rw [heq]
  have hr0 : 0 ≤ seedRate ε d := Real.rpow_nonneg hdR.le _
  exact (((hj.add h4).add h2).add hprod).mono (by linarith only [hr0])

/-- Independent bounds on the centered collision, signed field and restored weights are an
alternative sufficient route to the coupled estimate. -/
theorem vertical_near_optimal_of_separate (h1 : CenteredCollisionEstimate (ε:=ε) m c S)
    (h3 : SignedCreatedEstimate (ε:=ε) m c S) (h4 : RestoredConstraintEstimate (ε:=ε) m c S) :
    Nonempty (VerticalEstimate ε m c S) := by
  apply vertical_near_optimal_of_restored_collision hε hε' m ha c hc S C hS hv
    (r := fun d => 3*seedRate ε d) ((seedRate_small hε hε').const_mul_left _)
  apply ((h1.and h3).and h4).mono
  exact Eventually.of_forall fun d v h => by
    rw [restoredCollisionResidual_eq]
    have hn : 0 ≤ seedRate ε d := Real.rpow_nonneg (Nat.cast_nonneg _) _
    exact ((h.1.1.add h.1.2).add h.2).mono (by linarith only [hn])

omit ha hc hS hv in
/-- The coupled, restored-column collision at each of the two calibrated samples. Any
deterministic radius smaller than the activation slack suffices. -/
theorem calibrated_restored_collision (hε4 : ε ≤ 1/4)
    (hmc : IsCalibratedHorizontalFamily hε hε' m c) :
    ∃ r : ℕ → ℝ, r =o[atTop] inverseDegreeCube (degree ε) ∧
      GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) => QFBound
        (restoredCollisionResidual v (aspect d (m d)) (source ε c (witness hε hε').size d)
          ((d:ℝ)^(1/2+ε/16))) (r d)) := by sorry

/-- The calibrated coupled observable supplies the remaining vertical estimate. -/
theorem vertical_near_optimal (hε4 : ε ≤ 1/4)
    (hmc : IsCalibratedHorizontalFamily hε hε' m c) (hsize : S = (witness hε hε').size) :
    Nonempty (VerticalEstimate ε m c S) := by
  obtain ⟨r,hr,hj⟩ := calibrated_restored_collision hε hε' m c hε4 hmc
  exact vertical_near_optimal_of_restored_collision hε hε' m ha c hc S C hS hv hr
    (by simpa only [hsize] using hj)

end VerticalChannels

/-! ## D. Assembly -/

/-- The size cutoff is at most `(C+1)·K`. -/
theorem localizedSizeCutoff_le_mul {C : ℝ} (hC : 0 ≤ C) (K : ℕ) :
    (localizedSizeCutoff C K : ℝ) ≤ (C + 1) * K := by
  have h := (localizedSizeCutoff_bounds hC K).2
  rcases Nat.eq_zero_or_pos K with hk | hk
  · subst hk; simp [localizedSizeCutoff]
  · have hk1 : (1 : ℝ) ≤ K := by exact_mod_cast hk
    nlinarith

/-- The rounding term of the leading variance is at most `1/(2d)`: `S ≤ (C+1)K`, `1 + A` is bounded and
`K ≤ 2d^(1/6)` while `d²` is the denominator. -/
theorem rounding_le {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) {Cc : ℝ} (hCc : 0 ≤ Cc) :
    ∀ᶠ d : ℕ in atTop,
      (localizedSizeCutoff Cc (degree ε d) : ℝ) *
        (2 * (1 + activationMass fun x => (positiveLocalizedActivation (degree ε d)).eval x) /
          (d : ℝ) ^ 2) ≤ 1 / (2 * (d : ℝ)) := by
  have hκ := exponent_pos hε'
  have hbig := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 5 / 6)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  let c1 : ℝ := 4 * (Cc + 1) * (2 + activationGapConstant / 8)
  filter_upwards [eventually_ge_atTop 1, hbig.eventually_ge_atTop (2 * c1)] with d hd1 hbg
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hd1' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  obtain ⟨hxK, hK2⟩ := degree_bounds hε' hd1
  have hk : 1 ≤ degree ε d := by
    have : (1 : ℝ) ≤ (degree ε d : ℝ) := (Real.one_le_rpow hd1' hκ.le).trans hxK
    exact_mod_cast this
  have hkR : (1 : ℝ) ≤ degree ε d := by exact_mod_cast hk
  set A := activationMass fun x => (positiveLocalizedActivation (degree ε d)).eval x with hA
  have hAle : A ≤ 1 + activationGapConstant / 8 := by
    have h := activation_mass_le hk
    have hinv : (((degree ε d : ℕ) : ℝ) ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hkR)
    have hg : 0 ≤ activationGapConstant / 8 := by norm_num [activationGapConstant]
    calc A ≤ _ := h
      _ ≤ 1 + 4 * (activationGapConstant / 8) * 1 / 4 := by gcongr
      _ = _ := by ring
  have hA1 : 0 ≤ A := by
    have := positiveLocalizedActivation_gap_nonneg (degree ε d); linarith
  have hκ6 : exponent ε ≤ 1 / 6 := by unfold exponent; linarith
  have hS := localizedSizeCutoff_le_mul hCc (degree ε d)
  have hCp : 0 ≤ Cc + 1 := by linarith
  have hx6 : (d : ℝ) ^ exponent ε ≤ (d : ℝ) ^ (1 / 6 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hd1' hκ6
  have h1 : (localizedSizeCutoff Cc (degree ε d) : ℝ) ≤ (Cc + 1) * (2 * (d : ℝ) ^ (1 / 6 : ℝ)) :=
    hS.trans (mul_le_mul_of_nonneg_left (hK2.trans (by gcongr)) hCp)
  have h2 : 2 * (1 + A) ≤ 2 * (2 + activationGapConstant / 8) := by linarith
  have hnum : (localizedSizeCutoff Cc (degree ε d) : ℝ) * (2 * (1 + A)) ≤ c1 * (d : ℝ) ^ (1 / 6 : ℝ) :=
    calc _ ≤ ((Cc + 1) * (2 * (d : ℝ) ^ (1 / 6 : ℝ))) * (2 * (2 + activationGapConstant / 8)) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = c1 * (d : ℝ) ^ (1 / 6 : ℝ) := by simp only [c1]; ring
  have h56 : (d : ℝ) ^ (5 / 6 : ℝ) * (d : ℝ) ^ (1 / 6 : ℝ) = d := by
    rw [← Real.rpow_add hd0]; norm_num
  have hbg' : 2 * c1 ≤ (d : ℝ) ^ (5 / 6 : ℝ) := hbg
  have hd2' : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
  rw [← mul_div_assoc, div_le_div_iff₀ hd2' (by positivity)]
  have hpos : 0 ≤ (d : ℝ) ^ (1 / 6 : ℝ) := Real.rpow_nonneg hd0.le _
  nlinarith [mul_le_mul_of_nonneg_right hbg' hpos, h56, hnum, hd0]

/-- The size cutoff of the witness is at most `(C+1)·K`. -/
theorem witness_size_le {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) (d : ℕ) :
    (((witness hε hε').size d : ℕ) : ℝ) ≤ (witnessCutoff + 1) * (degree ε d : ℝ) :=
  localizedSizeCutoff_le_mul witnessCutoff_pos.le _

/-- The truncation tail `3·K^(−616)` is at most `1/(2d)`: `K^(−616) ≤ d^(−616κ)` and `616κ ≥ 1`. -/
theorem tail_616 {ε : ℝ} (hε' : ε < 1 / 2) (hε4 : ε ≤ 1 / 4) :
    ∀ᶠ d : ℕ in atTop, 3 * ((degree ε d : ℕ) : ℝ) ^ (-(616 : ℝ)) ≤ 1 / (2 * (d : ℝ)) := by
  have hκ := exponent_pos hε'
  filter_upwards [eventually_ge_atTop 6] with d hd
  have hd1 : 1 ≤ d := by omega
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hd2 : (6 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨h1, _⟩ := degree_bounds hε' hd1
  have hx : 0 < (d : ℝ) ^ exponent ε := Real.rpow_pos_of_pos hd0 _
  have hK : ((degree ε d : ℕ) : ℝ) ^ (-(616 : ℝ)) ≤ ((d : ℝ) ^ exponent ε) ^ (-(616 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hx h1 (by norm_num)
  have hpow : ((d : ℝ) ^ exponent ε) ^ (-(616 : ℝ)) = (d : ℝ) ^ (-(616 * exponent ε)) := by
    rw [← Real.rpow_mul hd0.le]; congr 1; ring
  have hle : (d : ℝ) ^ (-(616 * exponent ε)) ≤ (d : ℝ) ^ (-(2 : ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    unfold exponent; linarith
  have h2 : (d : ℝ) ^ (-(2 : ℝ)) = ((d : ℝ) ^ 2)⁻¹ := by
    rw [Real.rpow_neg hd0.le]; norm_cast
  rw [hpow] at hK
  have : 3 * ((d : ℝ) ^ 2)⁻¹ ≤ 1 / (2 * (d : ℝ)) := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  calc 3 * ((degree ε d : ℕ) : ℝ) ^ (-(616 : ℝ)) ≤ 3 * ((d : ℝ) ^ 2)⁻¹ := by
        rw [← h2]; exact mul_le_mul_of_nonneg_left (hK.trans hle) (by norm_num)
    _ ≤ _ := this

/-- The retained primal expansion of the witness has leading variance in `[1 − 1/d, 1]` at the calibrated
primal sample (truncation at tail exponent `616`). -/
theorem witness_primal_variance {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) (hε4 : ε ≤ 1 / 4) :
    let P := witness hε hε'
    ∀ᶠ d : ℕ in atTop,
      1 - 1 / (d : ℝ) ≤ leadingVariance (aspect d (P.sampleMinus d))
        (retained (P.primalCoefficients d) (degree ε d) (12 * degree ε d + 2) (P.size d)) ∧
      leadingVariance (aspect d (P.sampleMinus d))
        (retained (P.primalCoefficients d) (degree ε d) (12 * degree ε d + 2) (P.size d)) ≤ 1 := by
  intro P
  have hκ := exponent_pos hε'
  have hAmass : ∀ᶠ d : ℕ in atTop,
      2 * (1 + activationMass fun x => (positiveLocalizedActivation (degree ε d)).eval x) ≤ (d : ℝ) ^ 2 := by
    have hbig := tendsto_natCast_atTop_atTop (R := ℝ)
    filter_upwards [hbig.eventually_ge_atTop (2 * (2 + activationGapConstant / 8)),
      (degree_tendsto hε').eventually_ge_atTop 1, eventually_ge_atTop 1] with d hd hk hd1
    have hkR : (1 : ℝ) ≤ degree ε d := by exact_mod_cast hk
    have h := activation_mass_le hk
    have hinv : (((degree ε d : ℕ) : ℝ) ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hkR)
    have hg : 0 ≤ activationGapConstant / 8 := by norm_num [activationGapConstant]
    have hA : activationMass (fun x => (positiveLocalizedActivation (degree ε d)).eval x) ≤
        1 + activationGapConstant / 8 := by
      calc _ ≤ _ := h
        _ ≤ 1 + 4 * (activationGapConstant / 8) * 1 / 4 := by gcongr
        _ = _ := by ring
    have hd1' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    nlinarith
  have ht : ∀ᶠ d in atTop, SharpenedTruncation (P.degree d) P.cutoff 616 :=
    (degree_tendsto hε').eventually truncation_616
  filter_upwards [ht, hAmass, tail_616 hε' hε4, rounding_le hε hε' witnessCutoff_pos.le,
    eventually_gt_atTop 0] with d htr hm htail hround hd
  obtain ⟨hlo, hhi⟩ := htr.primalMass d hd hm
  refine ⟨?_, hhi⟩
  have hsplit : 1 / (d : ℝ) = 1 / (2 * (d : ℝ)) + 1 / (2 * (d : ℝ)) := by
    have : (d : ℝ) ≠ 0 := by positivity
    field_simp; ring
  have hlo' : 1 - 3 * ((degree ε d : ℕ) : ℝ) ^ (-(616 : ℝ)) -
      (localizedSizeCutoff witnessCutoff (degree ε d) : ℝ) *
        (2 * (1 + activationMass fun x => (positiveLocalizedActivation (degree ε d)).eval x) /
          (d : ℝ) ^ 2) ≤
      leadingVariance (aspect d (P.sampleMinus d))
        (retained (P.primalCoefficients d) (degree ε d) (12 * degree ε d + 2) (P.size d)) := hlo
  linarith [hlo', htail, hround, hsplit]

/-- The retained dual expansion of the witness has leading variance in `[1 − 1/d, 1]` at the upper
sample (`dualMass` at tail exponent `616`). -/
theorem witness_dual_variance {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) (hε4 : ε ≤ 1 / 4) :
    let P := witness hε hε'
    ∀ᶠ d : ℕ in atTop,
      1 - 1 / (d : ℝ) ≤ leadingVariance (aspect d (P.samplePlus d))
        (retained (P.dualCoefficients d) (degree ε d) (12 * degree ε d + 2) (P.size d)) ∧
      leadingVariance (aspect d (P.samplePlus d))
        (retained (P.dualCoefficients d) (degree ε d) (12 * degree ε d + 2) (P.size d)) ≤ 1 := by
  intro P
  have ht : ∀ᶠ d in atTop, SharpenedTruncation (P.degree d) P.cutoff 616 :=
    (degree_tendsto hε').eventually truncation_616
  filter_upwards [ht, P.eventually_scalar_parameters, tail_616 hε' hε4, eventually_gt_atTop 0]
    with d htr hs htail hd
  obtain ⟨hlo, hhi⟩ := htr.dualMass (P.aspectPlus d) (by linarith [hs.2.2.1.1]) hs.2.2.1.2
    hs.2.2.2.2.2.1
  refine ⟨?_, hhi⟩
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hle : 1 / (2 * (d : ℝ)) ≤ 1 / (d : ℝ) := one_div_le_one_div_of_le hd0 (by linarith)
  have hlo' : 1 - 3 * ((degree ε d : ℕ) : ℝ) ^ (-(616 : ℝ)) ≤
      leadingVariance (aspect d (P.samplePlus d))
        (retained (P.dualCoefficients d) (degree ε d) (12 * degree ε d + 2) (P.size d)) := hlo
  linarith

/-- The width of the witness window is `4·C`, `C = activationWindowConstant`. -/
theorem witness_width {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) :
    (witness hε hε').width = 4 * activationWindowConstant := by
  change 4 * (((4 * 16386 ^ 2 + 8 * 16386 + 9) / 8 : ℝ)) = _
  norm_num [activationWindowConstant]

/-- The two horizontal observables consumed by construction control. The
activation acts on the entire retained matrix, so a proof can combine
collision levels before taking an operator norm. -/
def HorizontalWitnessControl (ε : ℝ) (m S : ℕ → ℕ) (c : ℕ → ℕ → ℝ) : Prop :=
  GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
    QFBound (evaluate v (retainedWith ε c S d)) (2 + edgeMargin ε d)) ∧
  ∃ r : ℕ → ℝ, r =o[atTop] inverseDegreeCube (degree ε) ∧
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) => QFBound
      (horizonErr (activationCoefficients (degree ε d) 0)
        (positiveLocalizedActivation (degree ε d))
        (evaluate v (retainedWith ε c S d)) (evaluateFramed v (source ε c S d))) (r d))

/-- Exact signed Chebyshev propagation, separating the first collision from the rest
without interchanging factors in any matrix product. -/
theorem activation_horizon_signed_split {d m : ℕ} (K : ℕ) (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) :
    horizonErr (activationCoefficients K 0) (positiveLocalizedActivation K)
      (evaluate v f) (evaluateFramed v (properHorizontalPolynomial (activationCoefficients K)
        (12*K+2) f)) =
      Polynomial.aeval (evaluate v f) (firstCollisionPropagator K) * semicircleCollision f 1 v +
        laterCollisionSum K f v := by
  rw [positiveLocalizedActivation_eq_variancePolynomial, horizonErr_variancePolynomial v _
    (activationCoefficients_one K)]
  unfold firstCollisionPropagator laterCollisionSum
  rw [map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have hj2 : 2 ≤ j.val := (Finset.mem_filter.mp hj).2
  change _ • semicircleError f j.val v = _
  rw [semicircleError_eq_collision_sum f (by omega)]
  rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem (show 1 ∈ Finset.Ico 1 j.val from Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)]
  have hset : Finset.Ico 1 j.val \ {1} = Finset.Ico 2 j.val := by
    ext s; simp only [Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_singleton]; omega
  rw [hset, smul_add, map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    Matrix.one_mul, smul_mul_assoc]
  rfl

/-- The compensated random collisions from the second location to the escape
depth share a fixed total norm budget. -/
theorem calibrated_escape_random_tail {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hs : ε ≤ 1/4) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (hmc : IsCalibratedHorizontalFamily hε hu m c) :
    let S := (witness hε hu).size
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ∑ s ∈ Finset.Ico 2 (levels ε d),
        ‖randomCollisionPart (retainedWith ε c S d) s v‖ ≤ 1/8) := by
  sorry

/-- The signed first-collision multiplier stays bounded by exp(2) on the
enlarged edge, which fits any positive power of the dimension eventually. -/
theorem firstCollisionPropagator_small {ε : ℝ} (hε : 0 < ε) (_hu : ε < 1/2) :
    ∀ᶠ d : ℕ in atTop, ∀ x ∈ Set.Icc (-(2 + edgeMargin ε d)) (2 + edgeMargin ε d),
      |(firstCollisionPropagator (degree ε d)).eval x| ≤ (d:ℝ)^(ε/4) := by
  have hg := (tendsto_rpow_atTop (show 0 < ε/4 by positivity)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hg.eventually_ge_atTop (Real.exp 2)] with d hd x hx
  obtain ⟨hτ, hu, hs⟩ := edgeMargin_budget (ε := ε) d
  exact (firstCollisionPropagator_edge _ hτ hu hs (abs_le.mpr hx)).trans hd

private theorem calibrated_backtrack_inputs {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hs : ε ≤ 1/4) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (hmc : IsCalibratedHorizontalFamily hε hu m c) :
    let S := (witness hε hu).size
    ∀ᶠ d : ℕ in atTop, 0 < d ∧ d ≤ m d ∧ c d 1 = 0 ∧
      1-1/(d:ℝ) ≤ leadingVariance (aspect d (m d)) (retainedWith ε c S d) ∧
      leadingVariance (aspect d (m d)) (retainedWith ε c S d) ≤ 1 ∧
      FiniteForcing.costMoment (aspect d (m d)) (retainedWith ε c S d) ≤ 300000000 := by
  intro S
  let P := witness hε hu
  have hdim {n : ℕ → ℕ} (ha : AdmissibleFamily 0 1 n (fun d => aspect d (n d))) :
      ∀ᶠ d in atTop, 0 < d ∧ d ≤ n d := by
    filter_upwards [feedback_dimensions ha,eventually_ge_atTop (8:ℕ)] with d hm hd
    have hd8 : (8:ℝ) ≤ d := by exact_mod_cast hd
    exact ⟨by omega, by exact_mod_cast (show (d:ℝ) ≤ n d by
      nlinarith only [hm.1,hd8,sq_nonneg ((d:ℝ)-8)])⟩
  have hM := RetainedCost.calibrated_second_cost P.toWitnessGeometry
  rcases hmc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · filter_upwards [hdim P.endpointPrimalAdmissible,witness_primal_variance hε hu hs,
      P.eventually_primal_coefficients,hM] with d hd hv hc hcost
    exact ⟨hd.1,hd.2,hc.1,hv.1,hv.2,hcost.1⟩
  · filter_upwards [hdim P.endpointDualAdmissible,witness_dual_variance hε hu hs,
      P.eventually_dual_coefficients,hM] with d hd hv hc hcost
    exact ⟨hd.1,hd.2,hc.1,hv.1,hv.2,hcost.2⟩

/-- For either calibrated witness, deleting any fixed row changes the signed
horizontal source by squared Frobenius energy at most a constant times d/m. -/
theorem calibrated_deleted_source_energy {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hs : ε ≤ 1/4) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (hmc : IsCalibratedHorizontalFamily hε hu m c) :
    let S := (witness hε hu).size
    ∀ᶠ d : ℕ in atTop, ∀ n : ℕ, m d = n+1 → ∀ r : Fin (n+1),
      let H := source ε c S d
      let Δ := fun v : Fin (n+1) → Fin d → ℝ => evaluateFramed v H -
        evaluateFramed (FreshQuadraticGate.deleteRow r v) H
      (∫ v, frobInner (Δ v) (Δ v) ∂gaussianSample d (n+1)) ≤ 4800000000*d/((n+1:ℕ):ℝ) := by
  intro S
  filter_upwards [calibrated_backtrack_inputs hε hu hs hmc] with d ⟨hd,_,hc,_,hV,hM⟩ n hn r
  rw [hn] at hV hM
  have hb := ChainEnergy.deleted_source_energy hd r (γ:=aspect d (n+1)) (by unfold aspect; positivity)
    (by unfold aspect; ring) (c d) (degree ε d) (12*degree ε d+2) (S d) (degree ε d) hc hV
  apply (le_div_iff₀ (show 0 < ((n+1:ℕ):ℝ) by positivity)).mpr
  rw [mul_comm]
  apply hb.trans
  change FiniteForcing.costMoment _ (retained _ _ _ _) ≤ _ at hM
  exact (mul_le_mul_of_nonneg_left hM (show 0 ≤ 16*(d:ℝ) by positivity)).trans_eq (by ring)

/-- The full finite backtrack has a common O(s²/d) Frobenius energy bound
at every positive location, on either calibrated sample schedule. -/
theorem calibrated_backtrack_energy {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hs : ε ≤ 1/4) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (hmc : IsCalibratedHorizontalFamily hε hu m c) :
    let S := (witness hε hu).size
    let M : ℝ := 300000000
    ∀ᶠ d : ℕ in atTop, ∀ s : ℕ, 0 < s →
      (∫ v : Fin (m d) → Fin d → ℝ, (backtrackNormCorrection (retainedWith ε c S d) s v ^ 2).trace
        ∂gaussianSample d (m d)) ≤ (2*(1+12*M)^2*(1+M))*(s:ℝ)^2/d := by
  intro S M
  filter_upwards [calibrated_backtrack_inputs hε hu hs hmc] with d ⟨hd,hm,hc,hv,hv',hM⟩ s hsp
  exact Backtrack.level_energy hd hm (by unfold aspect; positivity) (by unfold aspect; ring)
    (c d) (degree ε d) (12*degree ε d+2) (S d) hc hsp hv hv' hM

/-- All finite-label backtracks together fit one quarter of the escape budget
through the full terminal depth on both calibrated schedules. -/
theorem calibrated_backtrack_escape {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hs : ε ≤ 1/4) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (hmc : IsCalibratedHorizontalFamily hε hu m c) :
    let S := (witness hε hu).size
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ∑ s ∈ Finset.Ico 1 (levels ε d), ‖backtrackNormCorrection (retainedWith ε c S d) s v‖ ≤ 1/4) := by
  intro S
  have hm := (calibrated_backtrack_inputs hε hu hs hmc).mono fun _ h => h.1.trans_le h.2.1
  apply BacktrackEscape.aggregate_good _ hm (C:=2*(1+12*(300000000:ℝ))^2*(1+300000000))
    (by positivity) (levels_fourth_div_tendsto_zero hε hu)
  filter_upwards [calibrated_backtrack_energy hε hu hs hmc] with d h s hs'
  exact h s (Finset.mem_Ico.mp hs').1

/-- At level one, the entire finite-label bias is bounded by a dimension-independent
constant divided by d on both calibrated schedules. -/
theorem calibrated_first_bias_inverse_dimension {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hs : ε ≤ 1/4) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (hmc : IsCalibratedHorizontalFamily hε hu m c) :
    let S := (witness hε hu).size
    ∀ᶠ d : ℕ in atTop, ∀ v : Fin (m d) → Fin d → ℝ,
      ‖backtrackNormCorrection (retainedWith ε c S d) 1 v‖ ≤ (1+7*300000000)/(d:ℝ) := by
  intro S
  filter_upwards [calibrated_backtrack_inputs hε hu hs hmc] with d ⟨hd,hm,hc,hv,hv',hM⟩ v
  haveI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  rw [backtrackNormCorrection_one_eq_scalar hd (hd.trans_le hm) (γ:=aspect d (m d)) (by unfold aspect; ring),
    norm_smul,norm_one,mul_one,Real.norm_eq_abs]
  have he := Backtrack.coefficient_loss hd hm (by unfold aspect; positivity) (c d)
    (degree ε d) (12*degree ε d+2) (S d) hc 0 1 hv hv'
  apply he.trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg d))
  norm_num
  change FiniteForcing.costMoment _ (retained _ _ _ _) ≤ _ at hM
  linarith only [hM]

/-- The finite-label first collision fits half of the inverse-square-root budget. -/
theorem calibrated_first_collision_bias {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hs : ε ≤ 1/4) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (hmc : IsCalibratedHorizontalFamily hε hu m c) :
    let S := (witness hε hu).size
    ∀ᶠ d : ℕ in atTop, ∀ v : Fin (m d) → Fin d → ℝ,
      ‖backtrackNormCorrection (retainedWith ε c S d) 1 v‖ ≤ (d:ℝ)^(-(1/2):ℝ)/2 := by
  intro S
  have hg := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [calibrated_first_bias_inverse_dimension hε hu hs hmc,
    hg.eventually_ge_atTop (2*(1+7*300000000)),eventually_gt_atTop (0:ℕ)] with d hb hh hd v
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  apply (hb v).trans ((div_le_iff₀ hd').mpr ?_)
  change 2*(1+7*300000000) ≤ (d:ℝ)^(1/2:ℝ) at hh
  have he : (d:ℝ)^(-(1/2):ℝ)*(d:ℝ) = (d:ℝ)^(1/2:ℝ) := by
    convert (Real.rpow_add hd' (-(1/2):ℝ) 1).symm using 1 <;> norm_num
  linarith only [hh,he]

/-- The remaining random first collision sums exactly the ordered pairs with at least
one tree larger than the diverging cutoff. -/
theorem calibrated_first_long_pairs {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hs : ε ≤ 1/4) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (hmc : IsCalibratedHorizontalFamily hε hu m c) :
    let S := (witness hε hu).size
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ‖ShortCollision.firstLongPairs (ShortCollision.firstCutoff d) (retainedWith ε c S d) v‖
        ≤ (d:ℝ)^(-(1/2:ℝ)+ε/4)/4) := by
  sorry

/-- The short pairs have an unconditional operator tail on both calibrations. -/
theorem calibrated_first_random_of_long {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (hmc : IsCalibratedHorizontalFamily hε hu m c)
    (hL : let S := (witness hε hu).size
      GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
        ‖ShortCollision.firstLongPairs (ShortCollision.firstCutoff d) (retainedWith ε c S d) v‖
          ≤ (d:ℝ)^(-(1/2:ℝ)+ε/4)/4)) :
    let S := (witness hε hu).size
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ‖randomCollisionPart (retainedWith ε c S d) 1 v‖ ≤ (d:ℝ)^(-(1/2:ℝ)+ε/4)/2) := by
  intro S
  let P := witness hε hu
  have hinputs : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) ∧
      ∀ᶠ d : ℕ in atTop, ∀ j, |c d j| ≤ 5 := by
    rcases hmc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨P.endpointPrimalAdmissible,P.eventually_primal_coefficients.mono fun _ h => h.2⟩
    · exact ⟨P.endpointDualAdmissible,P.eventually_dual_coefficients.mono fun _ h => h.2⟩
  apply ShortCollision.first_good_of_long (by positivity : 0<ε/4) _ _ _ hL
  · filter_upwards [feedback_dimensions hinputs.1,eventually_ge_atTop (1:ℕ)] with d h hd
    apply (div_le_iff₀ (by exact_mod_cast (show 0< d^2 by positivity))).mpr
    exact_mod_cast (show m d≤1*d^2 by simpa using h.2.1)
  · filter_upwards [hinputs.2] with d h t ht
    exact retained_coefficient_abs_le _ _ _ _ h t ht

/-- The remaining fluctuation at the first step is the compensated random collision. -/
theorem calibrated_first_random_collision {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hs : ε ≤ 1/4) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (hmc : IsCalibratedHorizontalFamily hε hu m c) :
    let S := (witness hε hu).size
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ‖randomCollisionPart (retainedWith ε c S d) 1 v‖ ≤ (d:ℝ)^(-(1/2)+ε/4)/2) := by
  exact calibrated_first_random_of_long hε hu hmc (calibrated_first_long_pairs hε hu hs hmc)

/-- The level-one collision estimate permits the inverse-square-root fluctuation. -/
theorem calibrated_first_collision {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1/2)
    (hε4 : ε ≤ 1/4) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (hmc : IsCalibratedHorizontalFamily hε hε' m c) :
    let S := (witness hε hε').size
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ‖semicircleCollision (retainedWith ε c S d) 1 v‖ ≤ (d:ℝ)^(-(1/2) + ε/4)) := by
  intro S
  apply (calibrated_first_random_collision hε hε' hε4 hmc).mono
  filter_upwards [calibrated_first_collision_bias hε hε' hε4 hmc, eventually_ge_atTop (1:ℕ)] with d hb hd v hv
  have he := semicircleCollision_eq_three_sectors (retainedWith ε c S d) (by decide : 0 < 1) v
  change _ = randomCollisionPart _ 1 v + backtrackNormCorrection _ 1 v at he
  rw [he]
  have hpow := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ d by exact_mod_cast hd)
    (show -(1/2:ℝ) ≤ -(1/2)+ε/4 by linarith)
  exact (norm_add_le _ _).trans (by linarith only [hv,hb v,hpow])

/-- Estimate the signed tail over activation modes and collision locations together.
This is the remaining probabilistic cancellation estimate. -/
theorem calibrated_later_collisions {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1/2)
    (hε4 : ε ≤ 1/4) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (hmc : IsCalibratedHorizontalFamily hε hε' m c) :
    let S := (witness hε hε').size
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ‖laterCollisionSum (degree ε d) (retainedWith ε c S d) v‖ ≤ seedRate ε d) := by
  sorry

private theorem calibrated_escape_edge {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1/2)
    (hε4 : ε ≤ 1/4) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (hmc : IsCalibratedHorizontalFamily hε hε' m c) :
    let S := (witness hε hε').size
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      QFBound (evaluate v (retainedWith ε c S d)) (2 + edgeMargin ε d)) := by
  intro S
  let P := witness hε hε'
  have hdata : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) ∧
      (∀ᶠ d in atTop, c d 1 = 0) ∧ (∀ᶠ d in atTop,
      leadingVariance (aspect d (m d)) (retainedWith ε c S d) ≤ 1) := by
    rcases hmc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨P.endpointPrimalAdmissible, P.eventually_primal_coefficients.mono (fun _ h => h.1),
        P.eventually_primal_variance.mono (fun _ h => h.2)⟩
    · exact ⟨P.endpointDualAdmissible, P.eventually_dual_coefficients.mono (fun _ h => h.1),
        P.eventually_dual_variance.mono (fun _ h => h.2)⟩
  have hterm : GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ‖horizontalRecurrenceLevel (retainedWith ε c S d) (levels ε d) v‖ ≤ d) := by
    apply feedback_good_of_rate (r := fun d => ENNReal.ofReal (2 / (d:ℝ)))
    · have ht : Tendsto (fun d : ℕ => 2 / (d:ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using ENNReal.tendsto_ofReal ht
    filter_upwards [eventually_gt_atTop (0:ℕ), hdata.1.aspect_range, hdata.2.1, hdata.2.2]
      with d hd hg hc hv
    have hj : 2 ≤ levels ε d := le_trans (by omega) (polynomialEscapeLength_ge (degree ε) d)
    simp_rw [not_le, horizontalRecurrenceLevel_pos _ (by omega : 0 < levels ε d)]
    exact TerminalChain.retained_terminal_norm_failure hd (by linarith only [hg.1])
      (by unfold aspect; apply le_of_eq; ring) _ _ _ _ hc hv _ hj
  have hsmall := ((tendsto_rpow_neg_atTop (show 0 < 1/2-ε/4 by linarith)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_le_const (by norm_num : (0:ℝ)<1/4)
  apply (((hterm.and (calibrated_backtrack_escape hε hε' hε4 hmc)).and
    (calibrated_first_random_collision hε hε' hε4 hmc)).and (calibrated_escape_random_tail hε hε' hε4 hmc)).mono
  filter_upwards [polynomialEscapeLength_growth (degree ε),hsmall] with d hd hsm v hv
  let f := retainedWith ε c S d
  let J := levels ε d
  let D := 12*(degree ε d : ℝ)+2
  have hD : 2 ≤ D := by dsimp [D]; linarith only [Nat.cast_nonneg (α:=ℝ) (degree ε d)]
  have hD0 : 0 < D := by linarith
  have hJ : 2 ≤ J := le_trans (by omega) (polynomialEscapeLength_ge (degree ε) d)
  have hfirst : ‖randomCollisionPart f 1 v‖ ≤ 1/8 := by
    have hh := hv.1.2
    change ‖randomCollisionPart f 1 v‖ ≤ (d:ℝ)^(-(1/2)+ε/4)/2 at hh
    change (d:ℝ)^(-(1/2-ε/4)) ≤ 1/4 at hsm
    rw [neg_sub,sub_eq_neg_add] at hsm
    linarith only [hh,hsm]
  have hsum : ∑ s ∈ Finset.Ico 1 J, ‖randomCollisionPart f s v‖ ≤ 1/4 := by
    rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem (show 1 ∈ Finset.Ico 1 J from
      Finset.mem_Ico.mpr ⟨le_rfl,by omega⟩)]
    have hset : Finset.Ico 1 J \ {1} = Finset.Ico 2 J := by
      ext s; simp only [Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_singleton]; omega
    rw [hset]
    linarith only [hfirst,hv.2]
  apply retained_edge_of_collision_sum f v (b:=1/(2*D)) (by positivity)
    ((div_le_iff₀ (by positivity)).mpr (by linarith)) _ hJ _ (hv.1.1.1.trans_lt hd)
  · change (1/(2*D))^2 ≤ 1/(2*D^2)
    field_simp
    nlinarith only [sq_nonneg D]
  · have he : ∑ s ∈ Finset.Ico 1 J, ‖semicircleCollision f s v‖ ≤
        ∑ s ∈ Finset.Ico 1 J, (‖randomCollisionPart f s v‖ + ‖backtrackNormCorrection f s v‖) := by
        apply Finset.sum_le_sum
        intro s hs
        have he := semicircleCollision_eq_three_sectors f (Finset.mem_Ico.mp hs).1 v
        change semicircleCollision f s v = randomCollisionPart f s v + backtrackNormCorrection f s v at he
        rw [he]
        exact norm_add_le _ _
    rw [Finset.sum_add_distrib] at he
    linarith only [he,hsum,hv.1.1.2]

private theorem horizontal_control_signed {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1/2)
    (hε4 : ε ≤ 1/4) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (hmc : IsCalibratedHorizontalFamily hε hε' m c) :
    HorizontalWitnessControl ε m (witness hε hε').size c := by
  let S := (witness hε hε').size
  have hEdge := calibrated_escape_edge hε hε' hε4 hmc
  have hr := seedRate_small hε hε'
  refine ⟨hEdge, fun d => seedRate ε d + seedRate ε d, hr.add hr, ?_⟩
  apply ((hEdge.and (calibrated_first_collision hε hε' hε4 hmc)).and
    (calibrated_later_collisions hε hε' hε4 hmc)).mono
  filter_upwards [firstCollisionPropagator_small hε hε', eventually_ge_atTop (1:ℕ)] with d hp hd v hv
  let K := degree ε d
  let f := retainedWith ε c S d
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  have hker := norm_aeval_le_of_QFBound hv.1.1 (firstCollisionPropagator K)
    (Real.rpow_nonneg hd0.le _) hp
  have hnorm := (norm_mul_le _ _).trans (mul_le_mul hker hv.1.2 (norm_nonneg _) (Real.rpow_nonneg hd0.le _))
  have hrpow : (d:ℝ)^(ε/4) * (d:ℝ)^(-(1/2)+ε/4) = seedRate ε d := by
    rw [← Real.rpow_add hd0]; unfold seedRate; congr 1; ring
  rw [hrpow] at hnorm
  change QFBound (horizonErr _ _ (evaluate v f)
    (evaluateFramed v (properHorizontalPolynomial (activationCoefficients K) (12*K+2) f))) _
  apply RadialCoefficientTransfer.qfBound_of_symmetric_operatorNorm
  · rw [positiveLocalizedActivation_eq_variancePolynomial, horizonErr_variancePolynomial v _
      (activationCoefficients_one K)]
    rw [Matrix.IsSymm, Matrix.transpose_sum]
    apply Finset.sum_congr rfl
    intro j hj
    exact ((semicircleError_isSymm f j.val v).smul _).eq
  · rw [activation_horizon_signed_split]
    exact (norm_add_le _ _).trans (add_le_add hnorm hv.2)

/-- The edge gate and signed horizon estimates give both calibrated controls. -/
theorem calibrated_horizontal_control {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1/2) (hε4 : ε ≤ 1/4) :
    let P := witness hε hε'
    HorizontalWitnessControl ε P.sampleMinus P.size P.primalCoefficients ∧
      HorizontalWitnessControl ε P.samplePlus P.size P.dualCoefficients := by
  exact ⟨horizontal_control_signed hε hε' hε4 (Or.inl ⟨rfl, rfl⟩),
    horizontal_control_signed hε hε' hε4 (Or.inr ⟨rfl, rfl⟩)⟩

/-- The vertical estimate specialized to either calibrated family. -/
theorem calibrated_vertical_estimate {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hs : ε ≤ 1/4)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (hmc : IsCalibratedHorizontalFamily hε hu m c) :
    Nonempty (VerticalEstimate ε m c (witness hε hu).size) := by
  let P := witness hε hu
  have hdata : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) ∧
      (∀ᶠ d in atTop, c d 1 = 0) ∧
      (∀ᶠ d in atTop, leadingVariance (aspect d (m d)) (retainedWith ε c P.size d) ≤ 1) := by
    rcases hmc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨P.endpointPrimalAdmissible, P.eventually_primal_coefficients.mono (fun _ h => h.1),
        (witness_primal_variance hε hu hs).mono (fun _ h => h.2)⟩
    · exact ⟨P.endpointDualAdmissible, P.eventually_dual_coefficients.mono (fun _ h => h.1),
        (witness_dual_variance hε hu hs).mono (fun _ h => h.2)⟩
  exact vertical_near_optimal hε hu m hdata.1 c hdata.2.1 P.size (witnessCutoff+1)
    (witness_size_le hε hu) hdata.2.2 hs hmc rfl

/-- Construct the primal witness from its horizontal and vertical estimates. -/
theorem primal_construction_of_controls {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) (hε4 : ε ≤ 1 / 4)
    (horizontal : let P := witness hε hε'
      HorizontalWitnessControl ε P.sampleMinus P.size P.primalCoefficients)
    (vertical : let P := witness hε hε'
      Nonempty (VerticalEstimate ε P.sampleMinus P.primalCoefficients P.size)) :
    let P := witness hε hε'
    Nonempty (ConstructionControl 0 P.sampleMinus P.degree P.size P.aspectMinus P.primalCoefficients
      (inverseDegreeCube (degree ε)) (edgeMargin ε)) := by
  intro P
  have ha : AdmissibleFamily 0 1 P.sampleMinus (fun d => aspect d (P.sampleMinus d)) :=
    P.endpointPrimalAdmissible
  have hc : ∀ᶠ d : ℕ in atTop, P.primalCoefficients d 1 = 0 :=
    P.eventually_primal_coefficients.mono fun _ h => h.1
  have hv := witness_primal_variance hε hε' hε4
  have hv1 : ∀ᶠ d : ℕ in atTop, leadingVariance (aspect d (P.sampleMinus d))
      (retainedWith ε P.primalCoefficients P.size d) ≤ 1 := hv.mono fun _ h => h.2
  have hS : ∀ d, ((P.size d : ℕ) : ℝ) ≤ (witnessCutoff + 1) * (degree ε d : ℝ) :=
    witness_size_le hε hε'
  obtain ⟨hedge, rH, hrH, hhor⟩ := horizontal
  obtain ⟨Cs, hCs, hseed⟩ := seed_error_near_optimal hε hε' ha
  obtain ⟨V⟩ := vertical
  obtain ⟨ρ, hρ, hvert⟩ := vertical_error_near_optimal hε hε' P.primalCoefficients P.size
    (witnessCutoff + 1) hS ha hc hv1 (by norm_num : (0:ℝ) ≤ 300000000)
    ((RetainedCost.calibrated_second_cost P.toWitnessGeometry).mono fun _ h => h.1)
  have hzero : Tendsto smallFailure atTop (𝓝 0) := by
    change Tendsto (fun d : ℕ => ENNReal.ofReal ((d : ℝ) ^ (-2 : ℝ))) atTop (𝓝 0)
    have ht : Tendsto (fun d : ℕ => (d : ℝ) ^ (-2 : ℝ)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop
    simpa only [smallFailure, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ht
  have h8 : Tendsto (fun d => (8 : ENNReal) * smallFailure d) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := (8 : ENNReal)) hzero (by simp)
  have hneg : inverseDegreeEighth (degree ε) =o[atTop] inverseDegreeCube (degree ε) :=
    quadraticDegree.neg_power (degree_tendsto hε') (by norm_num : (3 : ℝ) < 8)
  exact ⟨{
    horizonRadius := rH
    seedRadius := fun d => Cs * seedRate ε d
    verticalRadius := fun d => inverseDegreeEighth (degree ε) d + (V.verticalRadius d + ρ d)
    boundaryRadius := inverseDegreeEighth (degree ε)
    horizon_small := hrH
    seed_small := (seedRate_small hε hε').const_mul_left Cs
    vertical_small := hneg.add (V.vertical_small.add hρ)
    boundary_small := hneg
    spectral := hedge
    horizon := hhor
    seed := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h8
      (.of_forall fun _ => zero_le) hseed
    vertical := hvert V.verticalRadius V.vertical
    boundary := tendsto_zero_of_inverse_dimension (witness_boundary_probability hε hε' hε4).1 }⟩

/-- Assemble the calibrated primal construction for the critical-window roadmap. -/
theorem primal_construction {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) (hε4 : ε ≤ 1 / 4) :
    let P := witness hε hε'
    Nonempty (ConstructionControl 0 P.sampleMinus P.degree P.size P.aspectMinus P.primalCoefficients
      (inverseDegreeCube (degree ε)) (edgeMargin ε)) :=
  primal_construction_of_controls hε hε' hε4
    (calibrated_horizontal_control hε hε' hε4).1
    (calibrated_vertical_estimate hε hε' hε4 (Or.inl ⟨rfl,rfl⟩))

/-- **D1.** At the schedule `degree ε` the fitting probability tends to one for every sample sequence
below `(1 − 4C·K⁻³)·d²/4`. This is `calibrated_primal_threshold` applied to the control above. -/
theorem positive_of_construction {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) (hε4 : ε ≤ 1 / 4) :
    ∀ m : ℕ → ℕ, (∀ᶠ d : ℕ in atTop, (m d : ℝ) ≤
        (1 - 4 * activationWindowConstant * inverseDegreeCube (degree ε) d) * (d : ℝ) ^ 2 / 4) →
      Tendsto (fun d => fitProb d (m d)) atTop (𝓝 1) := by
  obtain ⟨CP⟩ := primal_construction hε hε' hε4
  intro m hm
  refine calibrated_primal_threshold (witness hε hε') CP m ?_
  rw [witness_width hε hε']
  exact hm

/-- D2: monotonicity transfers the calibrated sample sizes to every sequence below them. -/
theorem threshold_of_calibrated {W : ℕ → ℝ} {m₀ : ℕ → ℕ}
    (h₀ : ∀ᶠ d : ℕ in atTop, (d : ℝ) ^ 2 / 4 - W d ≤ m₀ d)
    (hfit : Tendsto (fun d => fitProb d (m₀ d)) atTop (𝓝 1)) (m : ℕ → ℕ)
    (hm : ∀ᶠ d : ℕ in atTop, (m d : ℝ) ≤ (d : ℝ) ^ 2 / 4 - W d) :
    Tendsto (fun d => fitProb d (m d)) atTop (𝓝 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hfit tendsto_const_nhds
  · filter_upwards [h₀, hm] with d h₀ hm
    exact fitProb_antitone d (by exact_mod_cast hm.trans h₀)
  · exact Eventually.of_forall fun d => fitProb_le_one d (m d)

/-- A window `C·d^(3/2+ε/2)` is eventually below `d^(3/2+ε)`: the constant `C` of the construction is
absorbed by halving `ε`, which is why the calibrated statements use the exponent `ε/2`. -/
theorem window_absorb {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop,
      activationWindowConstant * (d : ℝ) ^ (3 / 2 + ε / 2) ≤ (d : ℝ) ^ (3 / 2 + ε) := by
  have hbig := (tendsto_rpow_atTop (by positivity : 0 < ε / 2)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hbig.eventually_ge_atTop activationWindowConstant, eventually_ge_atTop 1] with d hd hd1
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have h := mul_le_mul_of_nonneg_left hd (Real.rpow_nonneg hd0.le (3 / 2 + ε / 2))
  calc activationWindowConstant * (d : ℝ) ^ (3 / 2 + ε / 2)
      = (d : ℝ) ^ (3 / 2 + ε / 2) * activationWindowConstant := mul_comm _ _
    _ ≤ (d : ℝ) ^ (3 / 2 + ε / 2) * (d : ℝ) ^ (ε / 2) := h
    _ = (d : ℝ) ^ (3 / 2 + ε) := by rw [← Real.rpow_add hd0]; congr 1; ring

/-- **The goal.** For every `0 < ε < 1/2`: below `d²/4 − d^(3/2+ε)` independent Gaussian points lie on
a common centered ellipsoid with probability tending to one. From D1 at the schedule `degree (ε/2)`: the
window `4C·K⁻³·d²/4 ≤ C·d^(3/2+ε/2)` is absorbed into `d^(3/2+ε)`. -/
theorem near_optimal_threshold_positive {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) :
    ∀ m : ℕ → ℕ,
      (∀ᶠ d : ℕ in atTop, (m d : ℝ) ≤ (d : ℝ) ^ 2 / 4 - (d : ℝ) ^ (3 / 2 + ε)) →
      Tendsto (fun d => fitProb d (m d)) atTop (𝓝 1) := by
  intro m hm
  refine positive_of_construction (ε := ε / 2) (by positivity) (by linarith) (by linarith) m ?_
  filter_upwards [hm, window_absorb hε, eventually_ge_atTop 1] with d hd hw hd1
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hδ := (slack_bounds (ε := ε / 2) (by linarith) d hd1).1
  have hdd : (d : ℝ) ^ (-(1 / 2 - ε / 2)) * (d : ℝ) ^ 2 = (d : ℝ) ^ (3 / 2 + ε / 2) := by
    rw [show ((d : ℝ) ^ 2) = (d : ℝ) ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hd0]; congr 1; ring
  have h1 : inverseDegreeCube (degree (ε / 2)) d * (d : ℝ) ^ 2 ≤ (d : ℝ) ^ (3 / 2 + ε / 2) := by
    rw [← hdd]; exact mul_le_mul_of_nonneg_right hδ (by positivity)
  have hC : (0 : ℝ) ≤ activationWindowConstant := by norm_num [activationWindowConstant]
  have h2 := mul_le_mul_of_nonneg_left h1 hC
  nlinarith [h2, hw, hd]

/-! ## E. The dual certificate

The refutation direction uses the dual half of `calibrated_horizontal_control`,
the vertical estimate C2 and the projected-identity radius from
`projection_gap_near_optimal`. The remaining inputs are the truncation, the scalar
calibration of the sample size, and the objective, which is controlled by empirical energies.
`docs/limits.md` §3 shows that the radius of the projection gap cannot be below `1/(25√d)`, so the dual window cannot
be narrower than `d^(3/2)` for a certificate of this shape; `d^(3/2+ε)` leaves the room `d^ε`. -/

/-- E1: first-exit truncation of the dual witness, for any sample sequence `m` with aspect in
`(0, 3/4]` and `ρ A ≤ 1` (as E2 provides): `dualMass` of `SharpenedTruncation` at the same cutoff
as B4. -/
theorem dual_truncation_near_optimal {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) (m : ℕ → ℕ)
    (hγ : ∀ᶠ d : ℕ in atTop, 0 < aspect d (m d) ∧ aspect d (m d) ≤ 3 / 4)
    (hcrit : ∀ᶠ d : ℕ in atTop, dualRatio (aspect d (m d)) *
      activationMass (fun x => (positiveLocalizedActivation (degree ε d)).eval x) ≤ 1) :
    ∃ (C : ℝ) (S : ℕ → ℕ), (∀ d, (S d : ℝ) ≤ C * (degree ε d : ℝ)) ∧
      ∀ᶠ d : ℕ in atTop,
        1 - 1 / (d : ℝ) ≤ leadingVariance (aspect d (m d)) (retainedWith ε (dualFamily ε m) S d) ∧
        leadingVariance (aspect d (m d)) (retainedWith ε (dualFamily ε m) S d) ≤ 1 := by
  refine ⟨truncationConstant ε + 1, cutoff ε, cutoff_le hε', ?_⟩
  filter_upwards [truncation_eventually hε', hγ, hcrit, eventually_ge_atTop 1] with d ht hg hc hd1
  obtain ⟨htrunc, htail⟩ := ht
  obtain ⟨hlo, hhi⟩ := htrunc.dualMass (aspect d (m d)) hg.1 hg.2 hc
  refine ⟨?_, hhi⟩
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have : 1 / (2 * (d : ℝ)) ≤ 1 / (d : ℝ) := by
    apply one_div_le_one_div_of_le hd0; linarith
  have hlo' : 1 - 3 * ((degree ε d : ℕ) : ℝ) ^ (-truncationExponent ε) ≤
      leadingVariance (aspect d (m d)) (retainedWith ε (dualFamily ε m) (cutoff ε) d) := hlo
  linarith

/-- E2: scalar calibration of the dual sample size. There are integer sample sizes `m₁ d ≤
d²/4 + C·d^(3/2+ε)` (`C = activationWindowConstant`), with aspect in `(1/2, 3/4]`, at which the dual
ratio `ρ = (1−γ)/γ`, the activation mass `A` and the constant coefficient `C₀ ≥ 1/2` satisfy the
subcriticality `ρ A ≤ 1` and the gap `ρ (1 + δ/400) ≤ c_R(ρ, C₀, A)` of `quantitative/witness_geometry`,
with `δ = K⁻³`. The proof is `witnessCalibration_of_gap` at the degree schedule `degree ε`. -/
theorem dual_calibrated_sample {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) :
    ∃ m₁ : ℕ → ℕ,
      (∀ᶠ d : ℕ in atTop,
        (m₁ d : ℝ) ≤ (d : ℝ) ^ 2 / 4 + activationWindowConstant * (d : ℝ) ^ (3 / 2 + ε)) ∧
      (∀ᶠ d : ℕ in atTop, aspect d (m₁ d) ∈ Set.Ioc (1 / 2 : ℝ) (3 / 4)) ∧
      ∀ᶠ d : ℕ in atTop,
        1 / 2 ≤ activationCoefficients (degree ε d) 0 ∧
        dualRatio (aspect d (m₁ d)) *
            activationMass (fun x => (positiveLocalizedActivation (degree ε d)).eval x) ≤ 1 ∧
        dualRatio (aspect d (m₁ d)) * (1 + inverseDegreeCube (degree ε) d / 400) ≤
          cR (dualRatio (aspect d (m₁ d))) (activationCoefficients (degree ε d) 0)
            (activationMass (fun x => (positiveLocalizedActivation (degree ε d)).eval x)) := by
  have hK := degree_tendsto hε'
  let δ : ℕ → ℝ := inverseDegreeCube (degree ε)
  let w : ℝ := 4 * (activationGapConstant / 8)
  have hw : 0 < w := by norm_num [w, activationGapConstant]
  let window : ℕ → ℝ := fun d => w * δ d
  let m₁ : ℕ → ℕ := fun d => dualCalibratedSampleSize (window d) d
  have hδ0 := quadraticDegree.slack_pos hK
  have hδt := quadraticDegree.slack_tendsto hK
  -- δ d² is large: δ ≥ d^(-(1/2-ε))/8 and d^(3/2+ε) → ∞
  have hround : ∀ᶠ d : ℕ in atTop, 8 ≤ window d * (d : ℝ) ^ 2 := by
    have hbig := (tendsto_rpow_atTop (by positivity : 0 < 3 / 2 + ε)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    filter_upwards [hbig.eventually_ge_atTop (64 / w), eventually_ge_atTop 1] with d hd hd1
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
    have h8 := (slack_bounds hε' d hd1).2
    have hdd : (d : ℝ) ^ (-(1 / 2 - ε)) * (d : ℝ) ^ 2 = (d : ℝ) ^ (3 / 2 + ε) := by
      rw [show ((d : ℝ) ^ 2) = (d : ℝ) ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hd0]; congr 1; ring
    have hd' : 64 / w ≤ (d : ℝ) ^ (3 / 2 + ε) := hd
    have hd2 : 0 ≤ (d : ℝ) ^ 2 := by positivity
    have : w * ((d : ℝ) ^ (-(1 / 2 - ε)) * (d : ℝ) ^ 2) ≤ w * (8 * δ d) * (d : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_right h8 hd2
      nlinarith [hw]
    rw [hdd] at this
    have h64 : 64 ≤ w * (d : ℝ) ^ (3 / 2 + ε) := by
      rw [div_le_iff₀ hw] at hd'; linarith
    change 8 ≤ w * δ d * (d : ℝ) ^ 2
    nlinarith [this, h64]
  have hcal : ∀ᶠ d : ℕ in atTop, WitnessCalibration (δ d) (window d) 0 (1 / 32) (degree ε d) d (m₁ d) := by
    filter_upwards [hδ0, eventually_ge_atTop 3, (hδt.const_mul w).eventually_le_const
      (by norm_num : w * 0 < 1 / 2), hround, hK.eventually_ge_atTop 1,
      hK.eventually positiveLocalizedOffspringCoefficients_zero_eventually_half] with d hδ hd hwin hr hk hzero
    have hwide : δ d ≤ window d := le_mul_of_one_le_left hδ.le (by norm_num [w, activationGapConstant])
    refine witnessCalibration_of_gap hd hδ hwide hwin hr ?_ hzero ?_
    · have h := activation_mass_le hk
      have hδeq : δ d = (((degree ε d : ℕ) : ℝ) ^ 3)⁻¹ := by
        dsimp [δ, inverseDegreeCube]; rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_ofNat]
      change _ ≤ 1 + w * δ d / 4
      rw [hδeq]
      exact h
    · intro x _
      have h := activation_floor hk x
      have hδeq : δ d = (((degree ε d : ℕ) : ℝ) ^ 3)⁻¹ := by
        dsimp [δ, inverseDegreeCube]; rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_ofNat]
      rw [hδeq]
      exact h
  have hall : ∀ᶠ d : ℕ in atTop,
      (m₁ d : ℝ) ≤ (d : ℝ) ^ 2 / 4 + activationWindowConstant * (d : ℝ) ^ (3 / 2 + ε) ∧
      aspect d (m₁ d) ∈ Set.Ioc (1 / 2 : ℝ) (3 / 4) ∧
      (1 / 2 ≤ activationCoefficients (degree ε d) 0 ∧
        dualRatio (aspect d (m₁ d)) *
            activationMass (fun x => (positiveLocalizedActivation (degree ε d)).eval x) ≤ 1 ∧
        dualRatio (aspect d (m₁ d)) * (1 + inverseDegreeCube (degree ε) d / 400) ≤
          cR (dualRatio (aspect d (m₁ d))) (activationCoefficients (degree ε d) 0)
            (activationMass (fun x => (positiveLocalizedActivation (degree ε d)).eval x))) := by
    filter_upwards [hcal, hδ0, eventually_ge_atTop 3, (hδt.const_mul w).eventually_le_const
      (by norm_num : w * 0 < 1 / 2), hround, hK.eventually_ge_atTop 1,
      hK.eventually positiveLocalizedOffspringCoefficients_zero_eventually_half,
      eventually_ge_atTop 1] with d hc hδ hd hwin hr hk hzero hd1
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
    have hwpos : 0 < window d := mul_pos hw hδ
    have hmass : activationMass (fun x => (positiveLocalizedActivation (degree ε d)).eval x) ≤
        1 + window d / 4 := by
      have h := activation_mass_le hk
      have hδeq : δ d = (((degree ε d : ℕ) : ℝ) ^ 3)⁻¹ := by
        dsimp [δ, inverseDegreeCube]; rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_ofNat]
      change _ ≤ 1 + w * δ d / 4
      rw [hδeq]; exact h
    have hb := (dualCalibratedSampleSize_bounds hwpos.le hr).2
    have hgap := dualCalibratedSampleSize_gap (by omega : 0 < d) hwpos hwin hr hmass
    dsimp only [WitnessCalibration] at hc
    obtain ⟨_, _, _, _, hplus, hfactor, _, _⟩ := hc
    have hρA : dualRatio (aspect d (m₁ d)) *
        activationMass (fun x => (positiveLocalizedActivation (degree ε d)).eval x) ≤ 1 := by
      change window d / 4 ≤ 1 - dualRatio (aspect d (dualCalibratedSampleSize (window d) d)) * _ at hgap
      change dualRatio (aspect d (dualCalibratedSampleSize (window d) d)) * _ ≤ 1
      linarith
    refine ⟨?_, hplus, ?_, hρA, hfactor⟩
    · have hδle := (slack_bounds hε' d hd1).1
      have hdd : (d : ℝ) ^ (-(1 / 2 - ε)) * (d : ℝ) ^ 2 = (d : ℝ) ^ (3 / 2 + ε) := by
        rw [show ((d : ℝ) ^ 2) = (d : ℝ) ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hd0]; congr 1; ring
      have h1 : δ d * (d : ℝ) ^ 2 ≤ (d : ℝ) ^ (3 / 2 + ε) := by
        rw [← hdd]; exact mul_le_mul_of_nonneg_right hδle (by positivity)
      have hC : w / 4 = activationWindowConstant := by
        rw [← activationGapConstant_div_eight]; norm_num [w]
      calc (m₁ d : ℝ) ≤ (1 + window d) * (d : ℝ) ^ 2 / 4 := hb
        _ = (d : ℝ) ^ 2 / 4 + (w / 4) * (δ d * (d : ℝ) ^ 2) := by simp only [window]; ring
        _ ≤ _ := by
          rw [hC]
          have hCnn : (0 : ℝ) ≤ activationWindowConstant := by norm_num [activationWindowConstant]
          exact add_le_add_right (mul_le_mul_of_nonneg_left h1 hCnn) _
    · exact hzero
  exact ⟨m₁, hall.mono fun d h => h.1, hall.mono fun d h => h.2.1, hall.mono fun d h => h.2.2⟩

/-- E3: the scalar margin of the dual objective: with `e, t ≤ δ/10^7` the objective
`C² c (1 + 2δ/10⁴)` stays strictly below `1 − ρ(A − C²) − 3e − 8t`. This is
`polynomialWitness.dual_energy_margin` at the new degree; it is pure real arithmetic from the
conclusions of E2, which are its hypotheses. -/
theorem dual_energy_margin_near_optimal {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) {m₁ : ℕ → ℕ}
    (hwin : ∀ᶠ d : ℕ in atTop, aspect d (m₁ d) ∈ Set.Ioc (1 / 2 : ℝ) (3 / 4))
    (hcal : ∀ᶠ d : ℕ in atTop,
        1 / 2 ≤ activationCoefficients (degree ε d) 0 ∧
        dualRatio (aspect d (m₁ d)) *
            activationMass (fun x => (positiveLocalizedActivation (degree ε d)).eval x) ≤ 1 ∧
        dualRatio (aspect d (m₁ d)) * (1 + inverseDegreeCube (degree ε) d / 400) ≤
          cR (dualRatio (aspect d (m₁ d))) (activationCoefficients (degree ε d) 0)
            (activationMass (fun x => (positiveLocalizedActivation (degree ε d)).eval x))) :
    ∀ᶠ d : ℕ in atTop, ∀ e t : ℝ,
      e ≤ inverseDegreeCube (degree ε) d / 10 ^ 7 → t ≤ inverseDegreeCube (degree ε) d / 10 ^ 7 →
      let γ := aspect d (m₁ d)
      let C := activationCoefficients (degree ε d) 0
      let A := activationMass (fun x => (positiveLocalizedActivation (degree ε d)).eval x)
      let c := cR (dualRatio γ) C A
      let δ := inverseDegreeCube (degree ε) d
      C ^ 2 * c * (1 + 2 * (δ / 10000)) < 1 - dualRatio γ * (A - C ^ 2) - 3 * e - 8 * t := by
  filter_upwards [hwin, hcal, quadraticDegree.slack_pos (degree_tendsto hε')] with d hw hc hδ
  intro e t he ht
  obtain ⟨hC, hcrit, hgap⟩ := hc
  let γ := aspect d (m₁ d)
  let C := activationCoefficients (degree ε d) 0
  let A := activationMass (fun x => (positiveLocalizedActivation (degree ε d)).eval x)
  let c := cR (dualRatio γ) C A
  let ρ := dualRatio γ
  let δ := inverseDegreeCube (degree ε) d
  have hγ : 0 < γ := by linarith only [hw.1]
  have hγ1 : γ ≤ 3 / 4 := hw.2
  have hρ : 0 < ρ := dualRatio_pos hγ (by linarith only [hγ1])
  have hρ3 : 1 / 3 ≤ ρ := by
    change 1 / 3 ≤ (1 - γ) / γ
    rw [le_div_iff₀ hγ]
    linarith only [hγ1]
  have hC2 : 1 / 4 ≤ C ^ 2 := by
    nlinarith only [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hC 2]
  have hc : 1 / 3 ≤ c := by
    apply hρ3.trans (le_trans _ hgap)
    exact le_mul_of_one_le_right hρ.le (by change 0 < δ at hδ; linarith)
  have hB := mul_le_mul hC2 hc (by norm_num : (0 : ℝ) ≤ 1 / 3) (sq_nonneg _)
  have hC0 : C ≠ 0 := by linarith only [hC]
  have hmass := (eq_div_iff (pow_ne_zero 2 hC0)).mp (cR_sq hρ.le hcrit (C := C))
  change c ^ 2 * C ^ 2 = ρ * (1 - ρ * (A - C ^ 2)) at hmass
  have hfactor : 1 - ρ * (A - C ^ 2) = C ^ 2 * c * (c / ρ) := by
    field_simp [hρ.ne']
    linarith only [hmass]
  have hcρ : 1 + δ / 400 ≤ c / ρ := (le_div_iff₀ hρ).mpr (by linarith only [hgap])
  have hpay := mul_le_mul_of_nonneg_left hcρ (by linarith only [hB] : 0 ≤ C ^ 2 * c)
  change C ^ 2 * c * (1 + 2 * (δ / 10000)) < 1 - ρ * (A - C ^ 2) - 3 * e - 8 * t
  change e ≤ δ / 10 ^ 7 at he
  change t ≤ δ / 10 ^ 7 at ht
  change 0 < δ at hδ
  rw [hfactor]
  nlinarith only [hpay, mul_le_mul_of_nonneg_right hB hδ.le, he, ht, hδ]

/-- A scalar score on the calibrated upper sample. The two nonlinear tests sum
with the signed activation weights before squaring the result. -/
noncomputable def dualGramScore {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1/2)
    (t : CriticalGram.Test) (d : ℕ) (v : Fin ((witness hε hε').samplePlus d) → Fin d → ℝ) : ℝ :=
  let P := witness hε hε'
  CriticalGram.score (retainedWith ε P.dualCoefficients P.size d) v (degree ε d) t

/-- An ordinary second moment at the stated rate implies the clipped one.
Paper: monotonicity of clipping. -/
theorem clipped_of_second_moment {n : ℕ → ℕ} {η : ℝ}
    {X : (d : ℕ) → (Fin (n d) → Fin d → ℝ) → ℝ} (hp : ∀ d, IsPolyFn (X d))
    (h : ∀ᶠ d : ℕ in atTop, (∫ v, (X d v)^2 ∂gaussianSample d (n d)) ≤ (d : ℝ)^(1+η)) :
    CriticalGram.ClippedSecondMoment η X := by
  filter_upwards [h] with d hd
  refine le_trans (integral_mono_of_nonneg (.of_forall fun v => le_min (sq_nonneg _) (sq_nonneg _))
    ((hp d).pow 2).integrable (.of_forall fun v => min_le_left _ _)) hd

/-- One signed sum of traces, over the nonlinear activation modes. -/
theorem mixed_collision_trace_moment {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hs : ε ≤ 1/4) :
    CriticalGram.ClippedSecondMoment (ε/2) (dualGramScore hε hu .mixed) := by
  sorry

/-- All the finite-label and rounding bias in the calibrated nonlinear
Gram score is bounded by an absolute constant. -/
theorem nonlinear_gram_mean {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hs : ε ≤ 1/4) :
    ∀ᶠ d : ℕ in atTop,
      |∫ v, dualGramScore hε hu .nonlinear d v ∂gaussianSample d ((witness hε hu).samplePlus d)| ≤
        16*(1+10*300000000) := by
  let P := witness hε hu
  filter_upwards [witness_dual_variance hε hu hs,RetainedCost.calibrated_second_cost P.toWitnessGeometry,
    P.eventually_dual_coefficients,feedback_dimensions P.endpointDualAdmissible,eventually_ge_atTop (8:ℕ)]
    with d hv hM hc hdim hd
  have hd8 : (8:ℝ) ≤ d := by exact_mod_cast hd
  have hm : d ≤ P.samplePlus d := by exact_mod_cast (show (d:ℝ) ≤ P.samplePlus d by
    nlinarith only [hdim.1,hd8,sq_nonneg ((d:ℝ)-8)])
  have he := ChainEnergy.quadratic_mean (m:=P.samplePlus d) (by omega : 0 < d) hm
    (γ:=aspect d (P.samplePlus d)) (by unfold aspect; positivity)
    (by unfold aspect; ring) (P.dualCoefficients d) (degree ε d) (12*degree ε d+2) (P.size d)
    (degree ε d) hc.1 hv.1 hv.2
  apply he.trans
  have h : FiniteForcing.costMoment (aspect d (P.samplePlus d))
      (retainedWith ε P.dualCoefficients P.size d) ≤ 300000000 := hM.2
  unfold retainedWith at h
  linarith only [h]

/-- Subtracting the exact Gaussian mean removes all disconnected contributions
before testing the nonlinear score. -/
def NonlinearGramFluctuation {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2) : Prop :=
  ∀ᶠ d : ℕ in atTop,
    let μ := gaussianSample d ((witness hε hu).samplePlus d)
    let X := dualGramScore hε hu .nonlinear d
    (∫ v, min ((X v-∫ w, X w ∂μ)^2) ((d:ℝ)^2) ∂μ) ≤ (d:ℝ)^(1+ε/2)/4

/-- The remaining nonlinear estimate concerns fluctuations about the exact
Gaussian mean of the signed Gram score. -/
theorem nonlinear_gram_fluctuation {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hs : ε ≤ 1/4) :
    NonlinearGramFluctuation hε hu := by
  sorry

/-- The centered fluctuation and the finite-label mean bound give the full
clipped second moment at the requested exponent. -/
theorem nonlinear_gram_defect_moment {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hs : ε ≤ 1/4) :
    CriticalGram.ClippedSecondMoment (ε/2) (dualGramScore hε hu .nonlinear) := by
  exact ChainEnergy.clipped_of_centered
    (fun _ => by unfold dualGramScore; exact CriticalGram.score_poly _ _ _) (by positivity)
    (nonlinear_gram_mean hε hu hs) (nonlinear_gram_fluctuation hε hu hs)

/-- The level-one operator estimate controls the linear Gram score by summing its
diagonal. This uses the same calibrated event as the horizontal construction. -/
theorem dual_linear_score_good {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hs : ε ≤ 1/4) :
    GaussianSampleGood (fun d v => |dualGramScore hε hu .linear d v| ≤ (d:ℝ)^(1/2+ε/2)) := by
  let P := witness hε hu
  apply (calibrated_first_collision hε hu hs (m := P.samplePlus) (c := P.dualCoefficients)
    (Or.inr ⟨rfl,rfl⟩)).mono
  filter_upwards [eventually_ge_atTop (1:ℕ)] with d hd v h
  let f := retainedWith ε P.dualCoefficients P.size d
  have hsym : (semicircleCollision f 1 v).IsSymm := by
    rw [semicircleCollision_one]
    exact (((evaluate_isSymm f v).pow 2).sub (evaluateFramed_horizontal_isSymm f 2 v)).sub Matrix.isSymm_one
  have htr := MiddleTailSourceVariance.abs_trace_le_of_qfBound
    (RadialCoefficientTransfer.qfBound_of_symmetric_operatorNorm hsym h)
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd1
  change |(semicircleCollision f 1 v).trace| ≤ _
  apply htr.trans
  calc
    (d:ℝ)*(d:ℝ)^(-(1/2)+ε/4) = (d:ℝ)^(1+(-(1/2)+ε/4)) := by
      rw [Real.rpow_add hd0 1 _, Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hd1 (by linarith)

/-- The remaining nonlinear concentration estimate can be replaced by a sum
of squared changes under deletion of one row, after an upper cutoff at d. -/
theorem dual_nonlinear_upper_of_row_deletions {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hs : ε ≤ 1/4)
    (hrows : let P := witness hε hu
      ∀ᶠ d : ℕ in atTop, ChainEnergy.deletedSquareCost d (retainedWith ε P.dualCoefficients P.size d)
        (degree ε d) (P.samplePlus d) ≤ (d:ℝ)^(1+ε/2)) :
    GaussianSampleGood (fun d v => dualGramScore hε hu .nonlinear d v ≤ (d:ℝ)^(1/2+ε/2)) := by
  let P := witness hε hu
  apply ChainEnergy.upper_good_of_deleted_cost P.dualCoefficients (degree ε) (fun d => 12*degree ε d+2)
    P.size (degree ε) (half_pos hε) (by linarith) _ hrows
  filter_upwards [witness_dual_variance hε hu hs,P.eventually_dual_coefficients,
    feedback_dimensions P.endpointDualAdmissible,eventually_ge_atTop (8:ℕ)] with d hv hc hdim hd
  have hd8 : (8:ℝ) ≤ d := by exact_mod_cast hd
  exact ⟨by exact_mod_cast (show (d:ℝ) ≤ P.samplePlus d by nlinarith only [hdim.1,hd8,sq_nonneg ((d:ℝ)-8)]),hc.1,hv.2⟩

/-- The three empirical inequalities used by the upper certificate. -/
def DualEmpiricalEnergies {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2) : Prop :=
    let P := witness hε hu
    ∃ r : ℕ → ℝ, r =o[atTop] inverseDegreeCube (degree ε) ∧
      GaussianSampleGood (fun d (v : Fin (P.samplePlus d) → Fin d → ℝ) =>
        let W := evaluate v (retainedWith ε P.dualCoefficients P.size d)
        let H := dualHorizontalMatrix v (activationCoefficients (degree ε d)) (P.dualCoefficients d)
          (degree ε d) (12 * degree ε d + 2) (P.size d)
        (1 - r d) * d ≤ frobInner W W ∧
        frobInner H H ≤ (activationMass (fun x => (positiveLocalizedActivation (degree ε d)).eval x) -
          activationCoefficients (degree ε d) 0 ^ 2 + r d) * d ∧
        |frobInner W H| ≤ r d * d)

/-- Any joint high-probability bound on the three scores at the working radius
gives the empirical inequalities used in the upper certificate. -/
theorem dual_empirical_energies_of_scores {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hgood : GaussianSampleGood (fun d v =>
      |dualGramScore hε hu .linear d v| ≤ (d:ℝ)^(1/2+ε/2) ∧
      |dualGramScore hε hu .mixed d v| ≤ (d:ℝ)^(1/2+ε/2) ∧
      dualGramScore hε hu .nonlinear d v ≤ (d:ℝ)^(1/2+ε/2))) :
    DualEmpiricalEnergies hε hu := by
  let P := witness hε hu
  let η := ε/2
  refine ⟨seedRate ε, seedRate_small hε hu, hgood.mono ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with d hd v h
  let K := degree ε d
  let f := retainedWith ε P.dualCoefficients P.size d
  let H := evaluateFramed v (properHorizontalPolynomial (activationCoefficients K) (12*K+2) f)
  let W := evaluate v f
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  have scale : (d:ℝ)^(1/2+η) = seedRate ε d * d := by
    unfold seedRate
    have hx := Real.rpow_add hd0 (-(1/2-ε/2)) 1
    rw [Real.rpow_one] at hx
    rw [← hx]
    congr 1
    dsimp [η]
    ring
  obtain ⟨hw, hm, hq⟩ := h
  change |(semicircleCollision f 1 v).trace| ≤ _ at hw
  change |CriticalGram.mixedTrace f v K| ≤ _ at hm
  change CriticalGram.quadraticDefect f v K ≤ _ at hq
  rw [scale] at hw hm hq
  have lin := CriticalGram.first_row f v 0
  simp only [CriticalGram.defect, Nat.zero_add, horizontalRecurrenceLevel_one, ite_true] at lin
  change frobInner W W - (d:ℝ) = (semicircleCollision f 1 v).trace at lin
  rw [← lin] at hw
  have mix := CriticalGram.mixed_eq f v K
  have quad := CriticalGram.quadratic_eq f v K
  have mass := mul_le_mul_of_nonneg_left (nonlinear_activation_mass_le K) hd0.le
  change (d:ℝ) * (∑ j ∈ CriticalGram.modes K, (activationCoefficients K j.val)^2) ≤ _ at mass
  change (1-seedRate ε d)*d ≤ frobInner W W ∧ frobInner H H ≤ _ ∧ |frobInner W H| ≤ _
  refine ⟨by linarith only [(abs_le.mp hw).1], ?_, by simpa only [← mix] using hm⟩
  linarith only [quad,hq,mass]

/-- Only the upper tail of the nonlinear score enters the empirical energy tests. -/
theorem dual_empirical_energies_of_upper {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hs : ε ≤ 1/4)
    (hupper : GaussianSampleGood (fun d v => dualGramScore hε hu .nonlinear d v ≤ (d:ℝ)^(1/2+ε/2))) :
    DualEmpiricalEnergies hε hu := by
  have hmixed := CriticalGram.good_of_clippedSecondMoment (X := dualGramScore hε hu .mixed)
    (half_pos hε) (by linarith) (fun _ => by unfold dualGramScore; exact CriticalGram.score_poly _ _ _)
    (mixed_collision_trace_moment hε hu hs)
  exact dual_empirical_energies_of_scores hε hu ((dual_linear_score_good hε hu hs).and (hmixed.and hupper))

/-- The calibrated nonlinear clipped moment supplies the one-sided energy test. -/
theorem dual_empirical_energies_near_optimal {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hs : ε ≤ 1/4) :
    let P := witness hε hu
    ∃ r : ℕ → ℝ, r =o[atTop] inverseDegreeCube (degree ε) ∧
      GaussianSampleGood (fun d (v : Fin (P.samplePlus d) → Fin d → ℝ) =>
        let W := evaluate v (retainedWith ε P.dualCoefficients P.size d)
        let H := dualHorizontalMatrix v (activationCoefficients (degree ε d)) (P.dualCoefficients d)
          (degree ε d) (12 * degree ε d + 2) (P.size d)
        (1 - r d) * d ≤ frobInner W W ∧
        frobInner H H ≤ (activationMass (fun x => (positiveLocalizedActivation (degree ε d)).eval x) -
          activationCoefficients (degree ε d) 0 ^ 2 + r d) * d ∧
        |frobInner W H| ≤ r d * d) := by
  apply dual_empirical_energies_of_upper hε hu hs
  have h := CriticalGram.good_of_clippedSecondMoment (X := dualGramScore hε hu .nonlinear)
    (half_pos hε) (by linarith) (fun _ => by unfold dualGramScore; exact CriticalGram.score_poly _ _ _)
    (nonlinear_gram_defect_moment hε hu hs)
  exact h.mono (.of_forall fun d v hv => (le_abs_self _).trans hv)

/-- Radii that are `o(δ)` are eventually at most `a·δ`. -/
theorem eventually_radius_le_near {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) {a : ℝ} (ha : 0 < a)
    {r : ℕ → ℝ} (hr : r =o[atTop] inverseDegreeCube (degree ε)) :
    ∀ᶠ d : ℕ in atTop, r d ≤ a * inverseDegreeCube (degree ε) d := by
  filter_upwards [hr.def ha, quadraticDegree.slack_pos (degree_tendsto hε')] with d h hd
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hd.le] at h
  exact (le_abs_self _).trans h

/-- Construct the dual witness from its horizontal and vertical estimates. -/
theorem dual_construction_of_controls {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) (hε4 : ε ≤ 1 / 4)
    (horizontal : let P := witness hε hε'
      HorizontalWitnessControl ε P.samplePlus P.size P.dualCoefficients)
    (vertical : let P := witness hε hε'
      Nonempty (VerticalEstimate ε P.samplePlus P.dualCoefficients P.size)) :
    let P := witness hε hε'
    Nonempty (ConstructionControl 0 P.samplePlus P.degree P.size P.aspectPlus P.dualCoefficients
      (inverseDegreeCube (degree ε)) (edgeMargin ε)) := by
  intro P
  have ha : AdmissibleFamily 0 1 P.samplePlus (fun d => aspect d (P.samplePlus d)) :=
    P.endpointDualAdmissible
  have hc : ∀ᶠ d : ℕ in atTop, P.dualCoefficients d 1 = 0 :=
    P.eventually_dual_coefficients.mono fun _ h => h.1
  have hv := witness_dual_variance hε hε' hε4
  have hv1 : ∀ᶠ d : ℕ in atTop, leadingVariance (aspect d (P.samplePlus d))
      (retainedWith ε P.dualCoefficients P.size d) ≤ 1 := hv.mono fun _ h => h.2
  have hS : ∀ d, ((P.size d : ℕ) : ℝ) ≤ (witnessCutoff + 1) * (degree ε d : ℝ) :=
    witness_size_le hε hε'
  obtain ⟨hedge, rH, hrH, hhor⟩ := horizontal
  obtain ⟨Cs, hCs, hseed⟩ := seed_error_near_optimal hε hε' ha
  obtain ⟨V⟩ := vertical
  obtain ⟨ρ, hρ, hvert⟩ := vertical_error_near_optimal hε hε' P.dualCoefficients P.size
    (witnessCutoff + 1) hS ha hc hv1 (by norm_num : (0:ℝ) ≤ 300000000)
    ((RetainedCost.calibrated_second_cost P.toWitnessGeometry).mono fun _ h => h.2)
  have hzero : Tendsto smallFailure atTop (𝓝 0) := by
    change Tendsto (fun d : ℕ => ENNReal.ofReal ((d : ℝ) ^ (-2 : ℝ))) atTop (𝓝 0)
    have ht : Tendsto (fun d : ℕ => (d : ℝ) ^ (-2 : ℝ)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop
    simpa only [smallFailure, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ht
  have h8 : Tendsto (fun d => (8 : ENNReal) * smallFailure d) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := (8 : ENNReal)) hzero (by simp)
  have hneg : inverseDegreeEighth (degree ε) =o[atTop] inverseDegreeCube (degree ε) :=
    quadraticDegree.neg_power (degree_tendsto hε') (by norm_num : (3 : ℝ) < 8)
  exact ⟨{
    horizonRadius := rH
    seedRadius := fun d => Cs * seedRate ε d
    verticalRadius := fun d => inverseDegreeEighth (degree ε) d + (V.verticalRadius d + ρ d)
    boundaryRadius := inverseDegreeEighth (degree ε)
    horizon_small := hrH
    seed_small := (seedRate_small hε hε').const_mul_left Cs
    vertical_small := hneg.add (V.vertical_small.add hρ)
    boundary_small := hneg
    spectral := hedge
    horizon := hhor
    seed := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h8
      (.of_forall fun _ => zero_le) hseed
    vertical := hvert V.verticalRadius V.vertical
    boundary := tendsto_zero_of_inverse_dimension (witness_boundary_probability hε hε' hε4).2 }⟩

/-- Assemble the calibrated dual construction for the critical-window roadmap. -/
theorem dual_construction {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) (hε4 : ε ≤ 1 / 4) :
    let P := witness hε hε'
    Nonempty (ConstructionControl 0 P.samplePlus P.degree P.size P.aspectPlus P.dualCoefficients
      (inverseDegreeCube (degree ε)) (edgeMargin ε)) :=
  dual_construction_of_controls hε hε' hε4
    (calibrated_horizontal_control hε hε' hε4).2
    (calibrated_vertical_estimate hε hε' hε4 (Or.inr ⟨rfl,rfl⟩))

/-- The centered polynomial path moment estimate gives a projection radius of
order `d^(-1/2+ε/2)` at the upper sample. The extra `ε/2` makes this
little-o of the activation gap.

Paper: Corollary B.4 (projection gap at the paper's degree schedule). -/
theorem projection_gap_near_optimal {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) :
    ∃ R : ℕ → ℝ, R =o[atTop] inverseDegreeCube (degree ε) ∧
      Tendsto (fun d => gaussianSample d ((witness hε hε').samplePlus d)
        {v | ¬QFBound (projPerp v 1) (R d)}) atTop (𝓝 0) := by
  let η := ε / 2
  have hη : 0 < η := half_pos hε
  refine ⟨fun d => 270336 * (d : ℝ) ^ (-(1/2) + η), ?_,
    AngularProjection.angular_projection_rate (witness hε hε').endpointDualAdmissible hη⟩
  rw [show -(1/2 : ℝ) + η = -(1/2 - ε/2) by dsimp [η]; ring]
  exact (seedRate_small hε hε').const_mul_left _

/-- The trace of the affine seed `calR` is at most `δ·d/10⁴` at the upper sample. **Proved** from
`eventually_trace_calR_bound` (`|Tr calR| ≤ C d^(1/8)`): that bound is on the trace itself, and
`δ·d ≥ d^(1/2+ε)/8` dwarfs `d^(1/8)`. (I had mistaken it for a bound on `Tr calR / d`.) -/
theorem calR_trace_near_optimal {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) :
    Tendsto (fun d => gaussianSample d ((witness hε hε').samplePlus d)
      {v | ¬ |(calR v).trace| ≤ inverseDegreeCube (degree ε) d / 10000 * (d : ℝ)}) atTop (𝓝 0) := by
  let m := (witness hε hε').samplePlus
  let γ := (witness hε hε').aspectPlus
  obtain ⟨C, hC, htrace⟩ := eventually_trace_calR_bound (witness hε hε').endpointDualAdmissible
  have hbig := (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 3 / 8 + ε)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hsc : ∀ᶠ d : ℕ in atTop,
      C * (d : ℝ) ^ (1 / 8 : ℝ) ≤ inverseDegreeCube (degree ε) d / 10000 * (d : ℝ) := by
    filter_upwards [hbig.eventually_ge_atTop (8 * 10 ^ 4 * C), eventually_ge_atTop 1] with d hd hd1
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
    have hδ := (slack_bounds hε' d hd1).2
    have hd' : 8 * 10 ^ 4 * C ≤ (d : ℝ) ^ (3 / 8 + ε) := hd
    have hexp : (d : ℝ) ^ (-(1 / 2 - ε)) * (d : ℝ) = (d : ℝ) ^ (1 / 8 : ℝ) * (d : ℝ) ^ (3 / 8 + ε) :=
      calc (d : ℝ) ^ (-(1 / 2 - ε)) * (d : ℝ) = (d : ℝ) ^ (-(1 / 2 - ε)) * (d : ℝ) ^ (1 : ℝ) := by
            rw [Real.rpow_one]
        _ = (d : ℝ) ^ (-(1 / 2 - ε) + 1) := (Real.rpow_add hd0 _ _).symm
        _ = (d : ℝ) ^ (1 / 8 + (3 / 8 + ε)) := by congr 1; ring
        _ = _ := Real.rpow_add hd0 _ _
    have hp : 0 ≤ (d : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_nonneg hd0.le _
    have h1 : (d : ℝ) ^ (-(1 / 2 - ε)) * (d : ℝ) ≤ 8 * (inverseDegreeCube (degree ε) d * (d : ℝ)) := by
      nlinarith [mul_le_mul_of_nonneg_right hδ hd0.le]
    nlinarith [mul_le_mul_of_nonneg_left hd' hp, hexp, h1]
  apply tendsto_zero_of_inverse_dimension
  filter_upwards [htrace, hsc, seed_window_good_failure (witness hε hε').endpointDualAdmissible,
    eventually_offdiagWindow_failure_le (witness hε hε').endpointDualAdmissible,
    eventually_ge_atTop (1 : ℕ)] with d ht hs hseed hoff hd
  let S := {v : Fin (m d) → Fin d → ℝ | ¬SeedWindowGood (γ d) v}
  let O := {v : Fin (m d) → Fin d → ℝ | ¬OffdiagWindowGood (γ d) v}
  let T := {v : Fin (m d) → Fin d → ℝ | SeedWindowGood (γ d) v ∧
    OffdiagWindowGood (γ d) v ∧ C*(d : ℝ)^(1/8 : ℝ) < |(calR v).trace|}
  have hsub : {v : Fin (m d) → Fin d → ℝ | ¬ |(calR v).trace| ≤ inverseDegreeCube (degree ε) d / 10000 * (d : ℝ)}
      ⊆ S ∪ (O ∪ T) := by
    intro v hv
    by_cases h₁ : SeedWindowGood (γ d) v
    · by_cases h₂ : OffdiagWindowGood (γ d) v
      · exact Or.inr (Or.inr ⟨h₁, h₂, lt_of_le_of_lt hs (lt_of_not_ge hv)⟩)
      · exact Or.inr (Or.inl h₂)
    · exact Or.inl h₁
  calc
    _ ≤ gaussianSample d (m d) S + (gaussianSample d (m d) O + gaussianSample d (m d) T) :=
      (measure_mono hsub).trans ((measure_union_le _ _).trans
        (add_le_add (le_refl _) (measure_union_le _ _)))
    _ ≤ (1/4 : ENNReal)*smallFailure d + ((1/32 : ENNReal)*smallFailure d +
          (1/32 : ENNReal)*smallFailure d) := add_le_add hseed (add_le_add hoff ht)
    _ ≤ smallFailure d := by
      rw [← add_mul, ← add_mul]
      have hh : (1/4 : ENNReal)+(1/32+1/32) ≤ 1 := by
        have h₄ : ENNReal.ofReal (1/4 : ℝ) = 1/4 := by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
        have h₃₂ : ENNReal.ofReal (1/32 : ℝ) = 1/32 := by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
        rw [← h₄, ← h₃₂, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
          ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by norm_num)
      exact (mul_le_mul_of_nonneg_right hh zero_le).trans_eq (one_mul _)
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      change (d : ℝ)^(-(2 : ℝ)) ≤ 1 / (d : ℝ)
      simpa only [Real.rpow_neg (Nat.cast_nonneg d), Real.rpow_one, one_div] using
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd : (1 : ℝ) ≤ d)
          (by norm_num : -(2 : ℝ) ≤ -1))

/-- The trace of the dual certificate from a **Frobenius** bound on `H` instead of the operator-norm
radius: `|tr Z| ≤ 512 √d` when `‖H‖_F² ≤ 4d`. (`scaffold_dualZ_trace_bound` bounds `‖H‖_F² ≤ d r²` with
`r = B K²`, which is what forced `κ < 1/10`.) -/
theorem dualZ_trace_bound_frob {d m : ℕ}
    (hd : 0 < d) (hm : m ≠ 0) (v : Fin m → Fin d → ℝ)
    (hM : IsUnit (gramMatrix v).det)
    (hW : WishartProjection.wishartStatistic v ≤ 4096)
    (H : Mat d) (htr : H.trace = 0) {γ C : ℝ} (hHf : frobInner H H ≤ 4 * (d : ℝ))
    (hγ : 1 / 2 ≤ γ) (hC : 1 / 2 ≤ C) :
    |(dualZ v γ C H).trace| ≤ 512 * Real.sqrt (d : ℝ) := by
  have hdR : (0 : ℝ) ≤ d := by exact_mod_cast hd.le
  let E : Mat d := projPerp v (1 : Mat d)
  have hEf : frobInner E E ≤ 4096 :=
    (WishartProjection.frob_projected_identity_le_wishartStatistic hm v hM).trans hW
  have hpairSq : (frobInner E H) ^ 2 ≤ 4096 * (4 * (d : ℝ)) :=
    (CompressedLiftGram.frobInner_sq_le_self_mul_self E H).trans
      (mul_le_mul hEf hHf (frobInner_self_nonneg H) (by norm_num))
  have hpair : |frobInner E H| ≤ 128 * Real.sqrt (d : ℝ) := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs]
    calc
      _ ≤ 4096 * (4 * (d : ℝ)) := hpairSq
      _ = (128 * Real.sqrt (d : ℝ)) ^ 2 := by rw [mul_pow, Real.sq_sqrt hdR]; ring
  have htrace : (projS v H).trace = -frobInner E H := by
    have h := congrArg (fun X : Mat d => frobInner X H) (projS_add_projPerp v (1 : Mat d))
    simp only [frobInner_add_left, frobInner_projS_comm v hM, frobInner_one_left, htr] at h
    change (projS v H).trace + frobInner E H = 0 at h
    linarith only [h]
  have hprod : (1 / 4 : ℝ) ≤ γ * C := by
    calc _ = (1 / 2 : ℝ) * (1 / 2) := by norm_num
      _ ≤ γ * C := mul_le_mul hγ hC (by norm_num) (by linarith)
  have hprodpos : 0 < γ * C := lt_of_lt_of_le (by norm_num) hprod
  have hscale : |(γ * C)⁻¹| ≤ 4 := by
    rw [abs_of_nonneg (inv_nonneg.mpr hprodpos.le), inv_eq_one_div]
    apply (div_le_iff₀ hprodpos).mpr
    nlinarith only [hprod]
  calc |(dualZ v γ C H).trace| = |(γ * C)⁻¹| * |frobInner E H| := by
        rw [dualZ, Matrix.trace_smul, smul_eq_mul, abs_mul, htrace, abs_neg]
    _ ≤ 4 * (128 * Real.sqrt (d : ℝ)) := mul_le_mul hscale hpair (abs_nonneg _) (by norm_num)
    _ = 512 * Real.sqrt (d : ℝ) := by ring

/-- The dual trace and the raw vertical trace come from the same projected horizontal
source. Their scalar ratio stays bounded on the upper witness. -/
theorem calibrated_dual_trace_small {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2) :
    let P := witness hε hu
    ∃ r : ℕ → ℝ, r =o[atTop] inverseDegreeCube (degree ε) ∧
      GaussianSampleGood (fun d (v : Fin (P.samplePlus d) → Fin d → ℝ) =>
        |(calibratedDualZ P d v).trace / d| ≤ r d) := by
  intro P
  obtain ⟨t, ht, hraw⟩ := near_raw_trace (ε := ε) hε hu P.dualCoefficients P.size
    P.endpointDualAdmissible (P.eventually_dual_coefficients.mono fun _ h => h.1)
    (P.eventually_dual_variance.mono fun _ h => h.2)
  refine ⟨fun d => 4 * t d, ht.const_mul_left 4, hraw.mono ?_⟩
  filter_upwards [P.eventually_scalar_parameters] with d hs v h
  let γ := P.aspectPlus d
  let C := P.constant d
  let H := source ε P.dualCoefficients P.size d
  have hlo : 1/2 < γ := hs.2.2.1.1
  have hhi : γ ≤ 3/4 := hs.2.2.1.2
  have hC : 1/2 ≤ C := hs.2.2.2.2.2.2.1
  have hden : (1/4 : ℝ) ≤ γ*C :=
    (by norm_num : (1/4:ℝ) = 1/2 * (1/2)).trans_le
      (mul_le_mul hlo.le hC (by norm_num) (by linarith))
  have hγC : 0 < γ*C := lt_of_lt_of_le (by norm_num) hden
  have hratio : |-(1-γ)/(γ*C)| ≤ 4 := by
    rw [abs_div, abs_neg, abs_of_nonneg (by linarith : 0 ≤ 1-γ), abs_of_pos hγC,
      div_le_iff₀ hγC]
    linarith
  have heq : (calibratedDualZ P d v).trace =
      (-(1-γ)/(γ*C)) * (rawVerticalError v γ H).trace := by
    change (dualZ v γ C (evaluateFramed v H)).trace = _
    rw [near_raw_trace_identity, dualZ, Matrix.trace_smul, smul_eq_mul]
    field_simp [hγC.ne', show 1-γ ≠ 0 by linarith]
  change |(rawVerticalError v γ H).trace / d| ≤ t d at h
  rw [heq, mul_div_assoc, abs_mul]
  exact (mul_le_mul_of_nonneg_right hratio (abs_nonneg _)).trans
    (mul_le_mul_of_nonneg_left h (by norm_num))

/-- The projected dual trace fits the certificate budget for every positive internal
slack. The bound uses only the second moment of the retained horizontal source. -/
theorem dual_trace_near_optimal {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) (_hε4 : ε ≤ 1 / 4) :
    Tendsto (fun d => gaussianSample d ((witness hε hε').samplePlus d)
      {v | ¬ |(calibratedDualZ (witness hε hε') d v).trace| ≤
        inverseDegreeCube (degree ε) d / 10000 * (d : ℝ)}) atTop (𝓝 0) := by
  obtain ⟨r, hr, htr⟩ := calibrated_dual_trace_small hε hε'
  apply htr.mono
  filter_upwards [eventually_radius_le_near hε hε' (a := 1/10000) (by norm_num) hr,
    eventually_ge_atTop (1:ℕ)] with d hbudget hd v h
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  rw [abs_div, abs_of_pos hd'] at h
  exact (div_le_iff₀ hd').mp (h.trans (by simpa only [one_div, div_eq_inv_mul, mul_one] using hbudget))

/-- At the upper calibrated sample the dual construction and the three empirical
energy inequalities suffice to refute a fit with probability tending to one. -/
theorem dual_refutation_of_control_and_energies {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1/2) (hε4 : ε ≤ 1/4)
    (hcontrol : let P := witness hε hε'
      Nonempty (ConstructionControl 0 P.samplePlus P.degree P.size P.aspectPlus P.dualCoefficients
        (inverseDegreeCube (degree ε)) (edgeMargin ε)))
    (henergy : DualEmpiricalEnergies hε hε') :
    Tendsto (fun d => fitProb d ((witness hε hε').samplePlus d)) atTop (𝓝 0) := by
  obtain ⟨CD⟩ := hcontrol
  let P := witness hε hε'
  have hscal := P.eventually_scalar_parameters
  let δ := inverseDegreeCube (degree ε)
  let W := fun d (v : Fin (P.samplePlus d) → Fin d → ℝ) => evaluate v (P.dualExpansion d)
  let H := calibratedDualHorizontal P
  let B := fun d (v : Fin (P.samplePlus d) → Fin d → ℝ) =>
    evaluate v (residual (P.dualCoefficients d) (P.degree d) (P.arity d) (P.size d))
  let J := fun d (v : Fin (P.samplePlus d) → Fin d → ℝ) => dualStepError v (P.aspectPlus d)
    (P.constant d) (P.dualFactor d) (H d v) (P.dualCoefficients d) (P.degree d) (P.arity d) (P.size d)
  obtain ⟨u,hu0,hus,hu⟩ := calibrated_dual_step_error_control P CD
  obtain ⟨R,hRs,hR⟩ := projection_gap_near_optimal hε hε'
  obtain ⟨rE, hrE, hE4⟩ := henergy
  let t := fun d => u d + |CD.boundaryRadius d|
  have hbs : (fun d => |CD.boundaryRadius d|) =o[atTop] δ := by simpa only [Real.norm_eq_abs] using CD.boundary_small.norm_left
  have hts : t =o[atTop] δ := hus.add hbs
  have hbudget := eventually_radius_le_near hε hε' P.floor_pos (((CD.horizon_small.add hus).add CD.boundary_small).add
    (bounded_mul_isLittleO δ P.eventually_constant_abs hRs))
  have hm : ∀ᶠ d in atTop, (P.samplePlus d : ℝ) ≤ (1+P.width*δ d)*(d:ℝ)^2/4 := P.parameters.mono fun _ h => h.2.2.2.2.1
  have hw : Tendsto (fun d => P.width*δ d) atTop (𝓝 0) := by simpa only [mul_zero] using P.slack_tendsto.const_mul P.width
  have hunit : GaussianSampleGood (fun d (v : Fin (P.samplePlus d) → Fin d → ℝ) => IsUnit (gramMatrix v).det) :=
    tendsto_gaussianSample_gram_singular_of_le hw hm
  have hspec : GaussianSampleGood (fun d (v : Fin (P.samplePlus d) → Fin d → ℝ) =>
    QFBound (W d v) (2+edgeMargin ε d)) := CD.spectral
  have hhor : GaussianSampleGood (fun d (v : Fin (P.samplePlus d) → Fin d → ℝ) =>
    QFBound (horizonErr (P.constant d) (P.polynomial d) (W d v) (H d v)) (CD.horizonRadius d)) := CD.horizon
  have hstep : GaussianSampleGood (fun d (v : Fin (P.samplePlus d) → Fin d → ℝ) =>
    QFBound (J d v) (u d)) := hu
  have hres : GaussianSampleGood (fun d (v : Fin (P.samplePlus d) → Fin d → ℝ) =>
    QFBound (B d v) (CD.boundaryRadius d)) := CD.boundary
  have hgap : GaussianSampleGood (fun d (v : Fin (P.samplePlus d) → Fin d → ℝ) =>
    QFBound (projPerp v 1) (R d)) := hR
  have htr : GaussianSampleGood (fun d (v : Fin (P.samplePlus d) → Fin d → ℝ) =>
    |(calR v).trace| ≤ δ d/10000*(d:ℝ)) := calR_trace_near_optimal hε hε'
  have htz : GaussianSampleGood (fun d (v : Fin (P.samplePlus d) → Fin d → ℝ) =>
    |(calibratedDualZ P d v).trace| ≤ δ d/10000*(d:ℝ)) := dual_trace_near_optimal hε hε' hε4
  have hgood := (hunit.and hspec).and ((hhor.and hstep).and ((hres.and hgap).and ((htr.and htz).and hE4)))
  have hnofit : GaussianSampleGood (fun d (v : Fin (P.samplePlus d) → Fin d → ℝ) => ¬ HasEllipsoidFit v) := by
    apply hgood.mono
    filter_upwards [P.parameters, P.eventually_scalar_parameters, P.slack_pos, hbudget,
      eventually_radius_le_near hε hε' (a:=1/10^7) (by norm_num) hrE,
      eventually_radius_le_near hε hε' (a:=1/10^7) (by norm_num) hts, dual_energy_margin_near_optimal hε hε' (m₁ := P.samplePlus) (hscal.mono fun _ h => h.2.2.1) (hscal.mono fun d h => ⟨h.2.2.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1⟩),
      (positiveLocalizedActivation_mass_tendsto.comp (degree_tendsto hε')).eventually_le_const (by norm_num : (1:ℝ)<2),
      P.slack_tendsto.eventually_le_const zero_lt_one, eventually_gt_atTop (0:ℕ)] with d hp hs hδ hb he ht hmargin hmass hδ1 hd v hv
    obtain ⟨⟨hunit,hW⟩,⟨hh,hj⟩,⟨hbdy,hgap⟩,⟨htr,htz⟩,hww,hHH,hwh⟩ := hv
    let γ := P.aspectPlus d
    let C := P.constant d
    let c := P.dualFactor d
    have hγ : 1/2 ≤ γ := hs.2.2.1.1.le
    have hγ1 : γ < 1 := by change P.aspectPlus d < 1; linarith only [hs.2.2.1.2]
    have hC : 0 < C := by change 0 < P.constant d; linarith only [hs.2.2.2.2.2.2.1]
    have hρ := hs.2.2.2.1
    have hc : 0 < c := lt_of_lt_of_le (mul_pos hρ (by linarith only [hδ] : 0 < 1+δ d/400)) hs.2.2.2.2.2.2.2.2.1
    have hc1 : |c-1| ≤ 1 := abs_le.mpr ⟨by linarith only [hc], by change P.dualFactor d - 1 ≤ 1; linarith only [hs.2.2.2.2.2.2.2.2.2]⟩
    have hpsd := dualWitness_posSemidef v hC (P.polynomial d) (H d v) (P.dualCoefficients d)
      (P.degree d) (P.arity d) (P.size d) hW hp.2.2.2.2.2.2.2.2 hh hj hbdy hgap hb
    rw [dualWitness_eq_dualZ _ (by linarith only [hγ] : γ ≠ 0) hC.ne'] at hpsd
    have heq : W d v - ((C*c) • calR v + corrDual v γ (H d v)) = J d v - B d v := by
      change _ = (evaluate v (step _ _ _ _) - (C*c) • calR v - corrDual v γ (H d v)) - _
      dsimp only [W,B]
      rw [←evaluate_residual]
      change evaluate v (retained _ _ _ _) - _ = _
      abel
    have hstep' : QFBound (W d v - ((C*c) • calR v + corrDual v γ (H d v))) (t d) := by
      rw [heq]; exact hj.sub (hbdy.mono (le_abs_self _))
    have hedge : edgeMargin ε d ≤ 1 := (edgeMargin_budget d).2.1
    have herr : rE d ≤ δ d/10^7 := by linarith only [he]
    have hterr : t d ≤ δ d/10^7 := by linarith only [ht]
    have herr1 : rE d ≤ 1 := by
      change δ d ≤ 1 at hδ1
      linarith only [herr,hδ1]
    change P.mass d ≤ 2 at hmass
    have hH4 := hHH.trans (mul_le_mul_of_nonneg_right
      (by linarith only [hmass,herr1,sq_nonneg C] : P.mass d-C^2+rE d ≤ 4) (Nat.cast_nonneg d))
    exact dual_refutes_of_energy v hd hunit (H d v) (W d v) hγ hγ1 hC hc hc1
      (add_nonneg (hu0 _) (abs_nonneg _)) hpsd htr htz (hW.mono (by linarith only [hedge]))
      hstep' hww hHH hH4 hwh (hmargin _ _ herr hterr)
  simpa only [GaussianSampleGood, not_not, fitProb] using hnofit

/-- Refutation on the upper calibrated sample using the roadmap collision estimates. -/
theorem dual_refutation_near_optimal {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) (hε4 : ε ≤ 1 / 4) :
    Tendsto (fun d => fitProb d ((witness hε hε').samplePlus d)) atTop (𝓝 0) :=
  dual_refutation_of_control_and_energies hε hε' hε4 (dual_construction hε hε' hε4)
    (dual_empirical_energies_near_optimal hε hε' hε4)

/-- The upper sample is at most `d²/4 + C·d^(3/2+ε)`. -/
theorem samplePlus_le {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) :
    ∀ᶠ d : ℕ in atTop, (((witness hε hε').samplePlus d : ℕ) : ℝ) ≤
      (d : ℝ) ^ 2 / 4 + activationWindowConstant * (d : ℝ) ^ (3 / 2 + ε) := by
  filter_upwards [(witness hε hε').parameters, eventually_ge_atTop 1] with d hp hd1
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hm : (((witness hε hε').samplePlus d : ℕ) : ℝ) ≤
      (1 + (witness hε hε').width * inverseDegreeCube (degree ε) d) * (d : ℝ) ^ 2 / 4 := hp.2.2.2.2.1
  rw [witness_width hε hε'] at hm
  have hδ := (slack_bounds hε' d hd1).1
  have hdd : (d : ℝ) ^ (-(1 / 2 - ε)) * (d : ℝ) ^ 2 = (d : ℝ) ^ (3 / 2 + ε) := by
    rw [show ((d : ℝ) ^ 2) = (d : ℝ) ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hd0]; congr 1; ring
  have h1 : inverseDegreeCube (degree ε) d * (d : ℝ) ^ 2 ≤ (d : ℝ) ^ (3 / 2 + ε) := by
    rw [← hdd]; exact mul_le_mul_of_nonneg_right hδ (by positivity)
  have hC : (0 : ℝ) ≤ activationWindowConstant := by norm_num [activationWindowConstant]
  nlinarith [mul_le_mul_of_nonneg_left h1 hC]

/-- E7: monotonicity transfers the calibrated sample to every sequence above it. -/
theorem negative_of_calibrated {W : ℕ → ℝ} {m₁ : ℕ → ℕ}
    (h₁ : ∀ᶠ d : ℕ in atTop, (m₁ d : ℝ) ≤ (d : ℝ) ^ 2 / 4 + W d)
    (hfit : Tendsto (fun d => fitProb d (m₁ d)) atTop (𝓝 0)) (m : ℕ → ℕ)
    (hm : ∀ᶠ d : ℕ in atTop, (d : ℝ) ^ 2 / 4 + W d ≤ m d) :
    Tendsto (fun d => fitProb d (m d)) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hfit
  · exact Eventually.of_forall fun d => zero_le
  · filter_upwards [h₁, hm] with d h₁ hm
    exact fitProb_antitone d (by exact_mod_cast h₁.trans hm)

/-- **The dual goal.** For every `0 < ε < 1/2`: above `d²/4 + d^(3/2+ε)` independent Gaussian points
lie on a common centered ellipsoid with probability tending to zero. From E6 at the schedule
`degree (ε/2)` and monotonicity. -/
theorem near_optimal_threshold_negative {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) :
    ∀ m : ℕ → ℕ,
      (∀ᶠ d : ℕ in atTop, (d : ℝ) ^ 2 / 4 + (d : ℝ) ^ (3 / 2 + ε) ≤ m d) →
      Tendsto (fun d => fitProb d (m d)) atTop (𝓝 0) := by
  intro m hm
  have hε2 : 0 < ε / 2 := by positivity
  have hε2' : ε / 2 < 1 / 2 := by linarith
  refine negative_of_calibrated (W := fun d => (d : ℝ) ^ (3 / 2 + ε))
    (m₁ := (witness hε2 hε2').samplePlus) ?_
    (dual_refutation_near_optimal hε2 hε2' (by linarith)) m hm
  filter_upwards [samplePlus_le hε2 hε2', window_absorb hε] with d h hw
  linarith

theorem dimension_le_degree_300_of_exponent {ε : ℝ} (hε' : ε < 1 / 2) (hsize : 1 ≤ 300*exponent ε) (d : ℕ) (hd : 1 ≤ d) :
    (d : ℝ) ≤ ((degree ε d : ℕ) : ℝ) ^ 300 := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hκ := exponent_pos hε'
  have hk1 : (1 : ℝ) ≤ degree ε d := by
    exact_mod_cast (show 1 ≤ degree ε d from by
      have := (Real.one_le_rpow (by exact_mod_cast hd : (1 : ℝ) ≤ d) hκ.le).trans (degree_bounds hε' hd).1
      exact_mod_cast this)
  calc (d : ℝ) = ((d : ℝ) ^ exponent ε) ^ (1 / exponent ε) := by
        rw [← Real.rpow_mul hd0, mul_one_div_cancel hκ.ne', Real.rpow_one]
    _ ≤ ((degree ε d : ℕ) : ℝ) ^ (1 / exponent ε) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hd0 _) (degree_bounds hε' hd).1 (by positivity)
    _ ≤ ((degree ε d : ℕ) : ℝ) ^ (300 : ℝ) := by
        apply Real.rpow_le_rpow_of_exponent_le hk1
        rw [div_le_iff₀ hκ]
        linarith only [hsize]
    _ = ((degree ε d : ℕ) : ℝ) ^ 300 := by norm_cast

/-- Item 4: the residual of the primal and dual first-exit expansions at the calibrated samples has
operator norm at most `K⁻⁸` except with probability `1/d`. -/
theorem witness_boundary_probability_of_degree {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) (hsize : 1 ≤ 300*exponent ε) :
    let P := witness hε hε'
    (∀ᶠ d : ℕ in atTop, gaussianSample d (P.sampleMinus d) {v | ¬QFBound (evaluate v
      (residual (P.primalCoefficients d) (degree ε d) (P.arity d) (P.size d)))
        ((degree ε d : ℝ) ^ (-(8 : ℝ)))} ≤ ENNReal.ofReal (1 / (d : ℝ))) ∧
    (∀ᶠ d : ℕ in atTop, gaussianSample d (P.samplePlus d) {v | ¬QFBound (evaluate v
      (residual (P.dualCoefficients d) (degree ε d) (P.arity d) (P.size d)))
        ((degree ε d : ℝ) ^ (-(8 : ℝ)))} ≤ ENNReal.ofReal (1 / (d : ℝ))) := by
  intro P
  have ht : ∀ᶠ d : ℕ in atTop, SharpenedTruncation (P.degree d) P.cutoff 616 :=
    (degree_tendsto hε').eventually truncation_616
  have hpv := P.primal_certificate_of_truncation ht
  have hdv := P.dual_certificate_of_truncation ht
  constructor
  · filter_upwards [hpv, eventually_gt_atTop 0, (degree_tendsto hε').eventually_gt_atTop 0]
      with d hv hd hk
    exact evaluate_failure_le_inverse_dimension _ hd hk (dimension_le_degree_300_of_exponent hε' hsize d hd)
      (by change _ ≤ aspect d (P.sampleMinus d) / 2; unfold aspect; linarith only [show 2 * (P.sampleMinus d : ℝ) / (d : ℝ) ^ 2 =
        2 * ((P.sampleMinus d : ℝ) / (d : ℝ) ^ 2) by ring]) hv
  · filter_upwards [hdv, eventually_gt_atTop 0, (degree_tendsto hε').eventually_gt_atTop 0]
      with d hv hd hk
    exact evaluate_failure_le_inverse_dimension _ hd hk (dimension_le_degree_300_of_exponent hε' hsize d hd)
      (by change _ ≤ aspect d (P.samplePlus d) / 2; unfold aspect; linarith only [show 2 * (P.samplePlus d : ℝ) / (d : ℝ) ^ 2 =
        2 * ((P.samplePlus d : ℝ) / (d : ℝ) ^ 2) by ring]) hv

/-- Construct the primal witness from its horizontal and vertical estimates. -/
theorem primal_construction_of_controls_at_degree {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) (hsize : 1 ≤ 300*exponent ε)
    (horizontal : let P := witness hε hε'
      HorizontalWitnessControl ε P.sampleMinus P.size P.primalCoefficients)
    (vertical : let P := witness hε hε'
      Nonempty (VerticalEstimate ε P.sampleMinus P.primalCoefficients P.size)) :
    let P := witness hε hε'
    Nonempty (ConstructionControl 0 P.sampleMinus P.degree P.size P.aspectMinus P.primalCoefficients
      (inverseDegreeCube (degree ε)) (edgeMargin ε)) := by
  intro P
  have ha : AdmissibleFamily 0 1 P.sampleMinus (fun d => aspect d (P.sampleMinus d)) :=
    P.endpointPrimalAdmissible
  have hc : ∀ᶠ d : ℕ in atTop, P.primalCoefficients d 1 = 0 :=
    P.eventually_primal_coefficients.mono fun _ h => h.1
  have hv1 : ∀ᶠ d : ℕ in atTop, leadingVariance (aspect d (P.sampleMinus d))
      (retainedWith ε P.primalCoefficients P.size d) ≤ 1 := P.eventually_primal_variance.mono fun _ h => h.2
  have hS : ∀ d, ((P.size d : ℕ) : ℝ) ≤ (witnessCutoff + 1) * (degree ε d : ℝ) :=
    witness_size_le hε hε'
  obtain ⟨hedge, rH, hrH, hhor⟩ := horizontal
  obtain ⟨Cs, hCs, hseed⟩ := seed_error_near_optimal hε hε' ha
  obtain ⟨V⟩ := vertical
  obtain ⟨ρ, hρ, hvert⟩ := vertical_error_near_optimal hε hε' P.primalCoefficients P.size
    (witnessCutoff + 1) hS ha hc hv1 (by norm_num : (0:ℝ) ≤ 300000000)
    ((RetainedCost.calibrated_second_cost P.toWitnessGeometry).mono fun _ h => h.1)
  have hzero : Tendsto smallFailure atTop (𝓝 0) := by
    change Tendsto (fun d : ℕ => ENNReal.ofReal ((d : ℝ) ^ (-2 : ℝ))) atTop (𝓝 0)
    have ht : Tendsto (fun d : ℕ => (d : ℝ) ^ (-2 : ℝ)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop
    simpa only [smallFailure, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ht
  have h8 : Tendsto (fun d => (8 : ENNReal) * smallFailure d) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := (8 : ENNReal)) hzero (by simp)
  have hneg : inverseDegreeEighth (degree ε) =o[atTop] inverseDegreeCube (degree ε) :=
    quadraticDegree.neg_power (degree_tendsto hε') (by norm_num : (3 : ℝ) < 8)
  exact ⟨{
    horizonRadius := rH
    seedRadius := fun d => Cs * seedRate ε d
    verticalRadius := fun d => inverseDegreeEighth (degree ε) d + (V.verticalRadius d + ρ d)
    boundaryRadius := inverseDegreeEighth (degree ε)
    horizon_small := hrH
    seed_small := (seedRate_small hε hε').const_mul_left Cs
    vertical_small := hneg.add (V.vertical_small.add hρ)
    boundary_small := hneg
    spectral := hedge
    horizon := hhor
    seed := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h8
      (.of_forall fun _ => zero_le) hseed
    vertical := hvert V.verticalRadius V.vertical
    boundary := tendsto_zero_of_inverse_dimension (witness_boundary_probability_of_degree hε hε' hsize).1 }⟩

/-- Construct the dual witness from its horizontal and vertical estimates. -/
theorem dual_construction_of_controls_at_degree {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) (hsize : 1 ≤ 300*exponent ε)
    (horizontal : let P := witness hε hε'
      HorizontalWitnessControl ε P.samplePlus P.size P.dualCoefficients)
    (vertical : let P := witness hε hε'
      Nonempty (VerticalEstimate ε P.samplePlus P.dualCoefficients P.size)) :
    let P := witness hε hε'
    Nonempty (ConstructionControl 0 P.samplePlus P.degree P.size P.aspectPlus P.dualCoefficients
      (inverseDegreeCube (degree ε)) (edgeMargin ε)) := by
  intro P
  have ha : AdmissibleFamily 0 1 P.samplePlus (fun d => aspect d (P.samplePlus d)) :=
    P.endpointDualAdmissible
  have hc : ∀ᶠ d : ℕ in atTop, P.dualCoefficients d 1 = 0 :=
    P.eventually_dual_coefficients.mono fun _ h => h.1
  have hv1 : ∀ᶠ d : ℕ in atTop, leadingVariance (aspect d (P.samplePlus d))
      (retainedWith ε P.dualCoefficients P.size d) ≤ 1 := P.eventually_dual_variance.mono fun _ h => h.2
  have hS : ∀ d, ((P.size d : ℕ) : ℝ) ≤ (witnessCutoff + 1) * (degree ε d : ℝ) :=
    witness_size_le hε hε'
  obtain ⟨hedge, rH, hrH, hhor⟩ := horizontal
  obtain ⟨Cs, hCs, hseed⟩ := seed_error_near_optimal hε hε' ha
  obtain ⟨V⟩ := vertical
  obtain ⟨ρ, hρ, hvert⟩ := vertical_error_near_optimal hε hε' P.dualCoefficients P.size
    (witnessCutoff + 1) hS ha hc hv1 (by norm_num : (0:ℝ) ≤ 300000000)
    ((RetainedCost.calibrated_second_cost P.toWitnessGeometry).mono fun _ h => h.2)
  have hzero : Tendsto smallFailure atTop (𝓝 0) := by
    change Tendsto (fun d : ℕ => ENNReal.ofReal ((d : ℝ) ^ (-2 : ℝ))) atTop (𝓝 0)
    have ht : Tendsto (fun d : ℕ => (d : ℝ) ^ (-2 : ℝ)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop
    simpa only [smallFailure, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ht
  have h8 : Tendsto (fun d => (8 : ENNReal) * smallFailure d) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := (8 : ENNReal)) hzero (by simp)
  have hneg : inverseDegreeEighth (degree ε) =o[atTop] inverseDegreeCube (degree ε) :=
    quadraticDegree.neg_power (degree_tendsto hε') (by norm_num : (3 : ℝ) < 8)
  exact ⟨{
    horizonRadius := rH
    seedRadius := fun d => Cs * seedRate ε d
    verticalRadius := fun d => inverseDegreeEighth (degree ε) d + (V.verticalRadius d + ρ d)
    boundaryRadius := inverseDegreeEighth (degree ε)
    horizon_small := hrH
    seed_small := (seedRate_small hε hε').const_mul_left Cs
    vertical_small := hneg.add (V.vertical_small.add hρ)
    boundary_small := hneg
    spectral := hedge
    horizon := hhor
    seed := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h8
      (.of_forall fun _ => zero_le) hseed
    vertical := hvert V.verticalRadius V.vertical
    boundary := tendsto_zero_of_inverse_dimension (witness_boundary_probability_of_degree hε hε' hsize).2 }⟩

/-- The projected dual trace fits the certificate budget for every positive internal
slack. The bound uses only the second moment of the retained horizontal source. -/
theorem dual_trace_of_positive_slack {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) :
    Tendsto (fun d => gaussianSample d ((witness hε hε').samplePlus d)
      {v | ¬ |(calibratedDualZ (witness hε hε') d v).trace| ≤
        inverseDegreeCube (degree ε) d / 10000 * (d : ℝ)}) atTop (𝓝 0) := by
  obtain ⟨r, hr, htr⟩ := calibrated_dual_trace_small hε hε'
  apply htr.mono
  filter_upwards [eventually_radius_le_near hε hε' (a := 1/10000) (by norm_num) hr,
    eventually_ge_atTop (1:ℕ)] with d hbudget hd v h
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  rw [abs_div, abs_of_pos hd'] at h
  exact (div_le_iff₀ hd').mp (h.trans (by simpa only [one_div, div_eq_inv_mul, mul_one] using hbudget))

/-- At the upper calibrated sample the dual construction and the three empirical
energy inequalities suffice to refute a fit with probability tending to one. -/
theorem dual_refutation_of_control_and_energies_at_slack {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1/2)
    (hcontrol : let P := witness hε hε'
      Nonempty (ConstructionControl 0 P.samplePlus P.degree P.size P.aspectPlus P.dualCoefficients
        (inverseDegreeCube (degree ε)) (edgeMargin ε)))
    (henergy : DualEmpiricalEnergies hε hε') :
    Tendsto (fun d => fitProb d ((witness hε hε').samplePlus d)) atTop (𝓝 0) := by
  obtain ⟨CD⟩ := hcontrol
  let P := witness hε hε'
  have hscal := P.eventually_scalar_parameters
  let δ := inverseDegreeCube (degree ε)
  let W := fun d (v : Fin (P.samplePlus d) → Fin d → ℝ) => evaluate v (P.dualExpansion d)
  let H := calibratedDualHorizontal P
  let B := fun d (v : Fin (P.samplePlus d) → Fin d → ℝ) =>
    evaluate v (residual (P.dualCoefficients d) (P.degree d) (P.arity d) (P.size d))
  let J := fun d (v : Fin (P.samplePlus d) → Fin d → ℝ) => dualStepError v (P.aspectPlus d)
    (P.constant d) (P.dualFactor d) (H d v) (P.dualCoefficients d) (P.degree d) (P.arity d) (P.size d)
  obtain ⟨u,hu0,hus,hu⟩ := calibrated_dual_step_error_control P CD
  obtain ⟨R,hRs,hR⟩ := projection_gap_near_optimal hε hε'
  obtain ⟨rE, hrE, hE4⟩ := henergy
  let t := fun d => u d + |CD.boundaryRadius d|
  have hbs : (fun d => |CD.boundaryRadius d|) =o[atTop] δ := by simpa only [Real.norm_eq_abs] using CD.boundary_small.norm_left
  have hts : t =o[atTop] δ := hus.add hbs
  have hbudget := eventually_radius_le_near hε hε' P.floor_pos (((CD.horizon_small.add hus).add CD.boundary_small).add
    (bounded_mul_isLittleO δ P.eventually_constant_abs hRs))
  have hm : ∀ᶠ d in atTop, (P.samplePlus d : ℝ) ≤ (1+P.width*δ d)*(d:ℝ)^2/4 := P.parameters.mono fun _ h => h.2.2.2.2.1
  have hw : Tendsto (fun d => P.width*δ d) atTop (𝓝 0) := by simpa only [mul_zero] using P.slack_tendsto.const_mul P.width
  have hunit : GaussianSampleGood (fun d (v : Fin (P.samplePlus d) → Fin d → ℝ) => IsUnit (gramMatrix v).det) :=
    tendsto_gaussianSample_gram_singular_of_le hw hm
  have hspec : GaussianSampleGood (fun d (v : Fin (P.samplePlus d) → Fin d → ℝ) =>
    QFBound (W d v) (2+edgeMargin ε d)) := CD.spectral
  have hhor : GaussianSampleGood (fun d (v : Fin (P.samplePlus d) → Fin d → ℝ) =>
    QFBound (horizonErr (P.constant d) (P.polynomial d) (W d v) (H d v)) (CD.horizonRadius d)) := CD.horizon
  have hstep : GaussianSampleGood (fun d (v : Fin (P.samplePlus d) → Fin d → ℝ) =>
    QFBound (J d v) (u d)) := hu
  have hres : GaussianSampleGood (fun d (v : Fin (P.samplePlus d) → Fin d → ℝ) =>
    QFBound (B d v) (CD.boundaryRadius d)) := CD.boundary
  have hgap : GaussianSampleGood (fun d (v : Fin (P.samplePlus d) → Fin d → ℝ) =>
    QFBound (projPerp v 1) (R d)) := hR
  have htr : GaussianSampleGood (fun d (v : Fin (P.samplePlus d) → Fin d → ℝ) =>
    |(calR v).trace| ≤ δ d/10000*(d:ℝ)) := calR_trace_near_optimal hε hε'
  have htz : GaussianSampleGood (fun d (v : Fin (P.samplePlus d) → Fin d → ℝ) =>
    |(calibratedDualZ P d v).trace| ≤ δ d/10000*(d:ℝ)) := dual_trace_of_positive_slack hε hε'
  have hgood := (hunit.and hspec).and ((hhor.and hstep).and ((hres.and hgap).and ((htr.and htz).and hE4)))
  have hnofit : GaussianSampleGood (fun d (v : Fin (P.samplePlus d) → Fin d → ℝ) => ¬ HasEllipsoidFit v) := by
    apply hgood.mono
    filter_upwards [P.parameters, P.eventually_scalar_parameters, P.slack_pos, hbudget,
      eventually_radius_le_near hε hε' (a:=1/10^7) (by norm_num) hrE,
      eventually_radius_le_near hε hε' (a:=1/10^7) (by norm_num) hts, dual_energy_margin_near_optimal hε hε' (m₁ := P.samplePlus) (hscal.mono fun _ h => h.2.2.1) (hscal.mono fun d h => ⟨h.2.2.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1⟩),
      (positiveLocalizedActivation_mass_tendsto.comp (degree_tendsto hε')).eventually_le_const (by norm_num : (1:ℝ)<2),
      P.slack_tendsto.eventually_le_const zero_lt_one, eventually_gt_atTop (0:ℕ)] with d hp hs hδ hb he ht hmargin hmass hδ1 hd v hv
    obtain ⟨⟨hunit,hW⟩,⟨hh,hj⟩,⟨hbdy,hgap⟩,⟨htr,htz⟩,hww,hHH,hwh⟩ := hv
    let γ := P.aspectPlus d
    let C := P.constant d
    let c := P.dualFactor d
    have hγ : 1/2 ≤ γ := hs.2.2.1.1.le
    have hγ1 : γ < 1 := by change P.aspectPlus d < 1; linarith only [hs.2.2.1.2]
    have hC : 0 < C := by change 0 < P.constant d; linarith only [hs.2.2.2.2.2.2.1]
    have hρ := hs.2.2.2.1
    have hc : 0 < c := lt_of_lt_of_le (mul_pos hρ (by linarith only [hδ] : 0 < 1+δ d/400)) hs.2.2.2.2.2.2.2.2.1
    have hc1 : |c-1| ≤ 1 := abs_le.mpr ⟨by linarith only [hc], by change P.dualFactor d - 1 ≤ 1; linarith only [hs.2.2.2.2.2.2.2.2.2]⟩
    have hpsd := dualWitness_posSemidef v hC (P.polynomial d) (H d v) (P.dualCoefficients d)
      (P.degree d) (P.arity d) (P.size d) hW hp.2.2.2.2.2.2.2.2 hh hj hbdy hgap hb
    rw [dualWitness_eq_dualZ _ (by linarith only [hγ] : γ ≠ 0) hC.ne'] at hpsd
    have heq : W d v - ((C*c) • calR v + corrDual v γ (H d v)) = J d v - B d v := by
      change _ = (evaluate v (step _ _ _ _) - (C*c) • calR v - corrDual v γ (H d v)) - _
      dsimp only [W,B]
      rw [←evaluate_residual]
      change evaluate v (retained _ _ _ _) - _ = _
      abel
    have hstep' : QFBound (W d v - ((C*c) • calR v + corrDual v γ (H d v))) (t d) := by
      rw [heq]; exact hj.sub (hbdy.mono (le_abs_self _))
    have hedge : edgeMargin ε d ≤ 1 := (edgeMargin_budget d).2.1
    have herr : rE d ≤ δ d/10^7 := by linarith only [he]
    have hterr : t d ≤ δ d/10^7 := by linarith only [ht]
    have herr1 : rE d ≤ 1 := by
      change δ d ≤ 1 at hδ1
      linarith only [herr,hδ1]
    change P.mass d ≤ 2 at hmass
    have hH4 := hHH.trans (mul_le_mul_of_nonneg_right
      (by linarith only [hmass,herr1,sq_nonneg C] : P.mass d-C^2+rE d ≤ 4) (Nat.cast_nonneg d))
    exact dual_refutes_of_energy v hd hunit (H d v) (W d v) hγ hγ1 hC hc hc1
      (add_nonneg (hu0 _) (abs_nonneg _)) hpsd htr htz (hW.mono (by linarith only [hedge]))
      hstep' hww hHH hH4 hwh (hmargin _ _ herr hterr)
  simpa only [GaussianSampleGood, not_not, fitProb] using hnofit

/-- Gram scores at any common radius negligible compared with the activation slack
give the three empirical energy inequalities. -/
theorem dual_empirical_energies_of_score_radius {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {r : ℕ → ℝ} (hr : r =o[atTop] inverseDegreeCube (degree ε))
    (hgood : GaussianSampleGood (fun d v =>
      |dualGramScore hε hu .linear d v| ≤ r d * d ∧
      |dualGramScore hε hu .mixed d v| ≤ r d * d ∧
      dualGramScore hε hu .nonlinear d v ≤ r d * d)) :
    DualEmpiricalEnergies hε hu := by
  let P := witness hε hu
  refine ⟨r, hr, hgood.mono ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with d hd v h
  let K := degree ε d
  let f := retainedWith ε P.dualCoefficients P.size d
  let H := evaluateFramed v (properHorizontalPolynomial (activationCoefficients K) (12*K+2) f)
  let W := evaluate v f
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  obtain ⟨hw, hm, hq⟩ := h
  change |(semicircleCollision f 1 v).trace| ≤ _ at hw
  change |CriticalGram.mixedTrace f v K| ≤ _ at hm
  change CriticalGram.quadraticDefect f v K ≤ _ at hq
  have lin := CriticalGram.first_row f v 0
  simp only [CriticalGram.defect, Nat.zero_add, horizontalRecurrenceLevel_one, ite_true] at lin
  change frobInner W W - (d:ℝ) = (semicircleCollision f 1 v).trace at lin
  rw [← lin] at hw
  have mix := CriticalGram.mixed_eq f v K
  have quad := CriticalGram.quadratic_eq f v K
  have mass := mul_le_mul_of_nonneg_left (nonlinear_activation_mass_le K) hd0.le
  change (d:ℝ) * (∑ j ∈ CriticalGram.modes K, (activationCoefficients K j.val)^2) ≤ _ at mass
  change (1-r d)*d ≤ frobInner W W ∧ frobInner H H ≤ _ ∧ |frobInner W H| ≤ _
  refine ⟨by linarith only [(abs_le.mp hw).1], ?_, by simpa only [← mix] using hm⟩
  linarith only [quad,hq,mass]

end EllipsoidFitting.Roadmap
