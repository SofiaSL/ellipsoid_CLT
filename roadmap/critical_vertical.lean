import roadmap.critical_vertical_polynomial
import roadmap.angular_projection_gap

/-!
# Critical vertical

This module collects the following parts, each in its own section:

- `critical_vertical_diagonal`: Coordinate diagonal of the rank-one feedback in the critical vertical polynomial.
- `critical_vertical_angular_mean`: The angular part of the scalar multiplying the critical vertical feedback.
-/

/-! ## `critical_vertical_diagonal` -/

section

/-! Coordinate diagonal of the rank-one feedback in the critical vertical polynomial. -/

open Filter Topology MeasureTheory Matrix Polynomial Asymptotics
open scoped BigOperators Classical Matrix.Norms.L2Operator

namespace EllipsoidFitting.Roadmap.VerticalPolynomial

open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof RemainingScaffold
  Quantitative.polynomialWitness GramRankOne MPInverse CompressedLiftGram ProjectedIdentityFeedback
  CompressedLiftGram.PolynomialDiagonal AngularProjection ProjectedIdentityRotation

open private clippedPath_measurable from roadmap.angular_projection_gap
open EllipsoidFitting.Roadmap.AngularProjection (centeredPath_isSymm)
open private near_trial_gates source_energy_good_at from roadmap.critical_window_construction
open private mean_le_energy inverse_gates from roadmap.critical_vertical_polynomial

variable {d m : ℕ}

private theorem clipped_rotate (hd : d ≠ 0) (γ : ℝ) (L : ℕ) (U : Rotation d)
    (v : Fin m → Fin d → ℝ) :
    clippedPath (rotateSample U v) γ L = conjugate U (clippedPath v γ L) := by
  by_cases h : spectralGate v γ
  · have h' : spectralGate (rotateSample U v) γ := by
      simpa only [spectralGate, traceFreeGram_rotate hd] using h
    simp only [clippedPath, ite_eq_left h, ite_eq_left h', centeredPath, verticalTraceFreePart,
      traceFreeGram_rotate hd, sampleNormVector_rotate, liftMap_rotate,
      trace_conjugate, conjugate_sub, conjugate_smul, conjugate_one]
  · have h' : ¬spectralGate (rotateSample U v) γ := by
      simpa only [spectralGate, traceFreeGram_rotate hd] using h
    simp only [clippedPath, ite_eq_right h, ite_eq_right h', conjugate_zero]

private theorem clipped_symm (γ : ℝ) (L : ℕ) (v : Fin m → Fin d → ℝ) :
    (clippedPath v γ L).IsSymm := by
  by_cases h : spectralGate v γ
  · simpa only [clippedPath, ite_eq_left h] using centeredPath_isSymm v γ L
  · simp only [clippedPath, ite_eq_right h, Matrix.isSymm_zero]

private theorem clipped_trace (hd : d ≠ 0) (γ : ℝ) (L : ℕ) (v : Fin m → Fin d → ℝ) :
    (clippedPath v γ L).trace = 0 := by
  by_cases h : spectralGate v γ
  · simp only [clippedPath, ite_eq_left h, centeredPath, verticalTraceFreePart, Matrix.trace_sub,
      Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
      div_mul_cancel₀ _ (show (d:ℝ) ≠ 0 from Nat.cast_ne_zero.mpr hd), sub_self]
  · simp only [clippedPath, ite_eq_right h, Matrix.trace_zero]

private theorem clipped_frob_good {m : ℕ → ℕ}
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) :
    ∀ᶠ d : ℕ in atTop, ∀ v : Fin (m d) → Fin d → ℝ,
      let F := clippedPath v (aspect d (m d)) (mpLongInverseCap 1280 d 0)
      frobInner F F ≤ (600*(d:ℝ))^2 := by
  filter_upwards [clippedPath_trace_two_le_pointwise ha] with d h v
  let F := clippedPath v (aspect d (m d)) (mpLongInverseCap 1280 d 0)
  have hs : F.IsSymm := clipped_symm _ _ _
  change frobInner F F ≤ _
  rw [frobInner, hs.eq, ←pow_two]
  exact (h v).trans (by nlinarith only [sq_nonneg (d:ℝ)])

/-- Each diagonal entry has bounded even moments at the logarithmic MP cutoff.
The bound is uniform in the dimension and in the tested coordinate. -/
theorem clipped_path_diagonal_moment {m : ℕ → ℕ}
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) :
    ∀ᶠ d : ℕ in atTop, ∀ (i : Fin d) (q : ℕ),
      (∫ v : Fin (m d) → Fin d → ℝ,
        (clippedPath v (aspect d (m d)) (mpLongInverseCap 1280 d 0) i i)^(2*q)
          ∂gaussianSample d (m d)) ≤ (2400*(q:ℝ))^(2*q) := by
  filter_upwards [clipped_frob_good ha, eventually_ge_atTop (1:ℕ)] with d hf hd i q
  let γ := aspect d (m d)
  let L := mpLongInverseCap 1280 d 0
  have hm := clippedPath_measurable (m:=m d) hd γ L
  apply (scaffold_rotation_diagonal_moment_le (fun v => clippedPath v γ L)
    (fun a b => (measurable_pi_apply b).comp ((measurable_pi_apply a).comp hm))
    (clipped_symm γ L) (clipped_trace (by omega) γ L) (clipped_rotate (by omega) γ L)
    (sq_nonneg _) hf i q).trans_eq
  rw [pow_mul]
  congr 1
  field_simp [show (d:ℝ) ≠ 0 by exact_mod_cast (by omega : d ≠ 0)]
  ring


/-- All even trace moments of the diagonal feedback after capping its scalar
at `U` and restricting the angular path to its MP window. The sum is the
even trace of the diagonal matrix, with its scalar and path on the same sample. -/
theorem capped_rank_one_diagonal_trace_moment {m : ℕ → ℕ}
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) :
    ∀ᶠ d : ℕ in atTop, ∀ (H : FramedCombination) (U : ℝ), 0 ≤ U → ∀ q : ℕ,
      let γ := aspect d (m d)
      let L := mpLongInverseCap 1280 d 0
      (∫ v : Fin (m d) → Fin d → ℝ, ∑ i : Fin d,
        ((min |meanCoefficient v γ H| U / (d:ℝ)) * clippedPath v γ L i i)^(2*q)
        ∂gaussianSample d (m d)) ≤ (d:ℝ)*(2400*(q:ℝ)*U/(d:ℝ))^(2*q) := by
  filter_upwards [clipped_path_diagonal_moment ha, clipped_frob_good ha, eventually_ge_atTop (1:ℕ)]
    with d hm hf hd H U hU q
  let γ := aspect d (m d)
  let L := mpLongInverseCap 1280 d 0
  let F := fun v : Fin (m d) → Fin d → ℝ => clippedPath v γ L
  let g := fun v : Fin (m d) → Fin d → ℝ => ∑ i : Fin d, (F v i i)^(2*q)
  have hmeas := clippedPath_measurable (m:=m d) hd γ L
  have hi (i : Fin d) : Integrable (fun v => (F v i i)^(2*q)) (gaussianSample d (m d)) := by
    apply (integrable_const ((600*(d:ℝ))^(2*q))).mono'
      ((((measurable_pi_apply i).comp ((measurable_pi_apply i).comp hmeas)).pow_const _).aestronglyMeasurable)
    exact .of_forall fun v => by
      rw [Real.norm_eq_abs, abs_pow]
      apply pow_le_pow_left₀ (abs_nonneg _) _ _
      apply (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ 600*(d:ℝ))).mp
      rw [sq_abs]
      exact (entry_square_le_frobInner (F v) i i).trans (hf v)
  have hg : Integrable g (gaussianSample d (m d)) := integrable_finsetSum _ fun i _ => hi i
  have hpow (x:ℝ) : 0 ≤ x^(2*q) := (even_two.mul_right q).pow_nonneg _
  apply (integral_mono_of_nonneg (.of_forall fun _ => Finset.sum_nonneg fun _ _ => hpow _)
    (hg.const_mul ((U/(d:ℝ))^(2*q))) (.of_forall fun v => ?_)).trans
  · rw [integral_const_mul, show (∫ v, g v ∂gaussianSample d (m d)) =
      ∑ i : Fin d, ∫ v, (F v i i)^(2*q) ∂gaussianSample d (m d) from integral_finsetSum _ (fun i _ => hi i)]
    have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hm i q)
    apply (mul_le_mul_of_nonneg_left hsum (hpow _)).trans_eq
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [show 2400*(q:ℝ)*U/(d:ℝ) = U/(d:ℝ)*(2400*(q:ℝ)) by ring,mul_pow]
    ring
  · dsimp only [g]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum fun i _ => ?_
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_right _ (hpow _)
    exact pow_le_pow_left₀ (div_nonneg (le_min (abs_nonneg _) hU) (Nat.cast_nonneg _))
      (div_le_div_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)) _

/-- The maximum of the path diagonal costs an arbitrarily small power of dimension. -/
theorem centered_path_diagonal_good {m : ℕ → ℕ}
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) {η : ℝ} (hη : 0 < η) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) => ∀ i : Fin d,
      |centeredPath v (aspect d (m d)) (mpLongInverseCap 1280 d 0) i i| ≤ 9600*(d:ℝ)^η) := by
  have hlog : (fun d : ℕ => (Real.log (d:ℝ))^3) =o[atTop] (fun d : ℕ => (d:ℝ)^η) := by
    simpa only [Function.comp_def, Real.rpow_ofNat] using
      (isLittleO_log_rpow_rpow_atTop (3:ℝ) hη).comp_tendsto (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hg : GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) => spectralGate v (aspect d (m d))) :=
    (inverse_gates ha).mono (.of_forall fun _ _ h => h.1)
  have hdiag : GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) => ∀ i : Fin d,
      |clippedPath v (aspect d (m d)) (mpLongInverseCap 1280 d 0) i i| ≤ 9600*(d:ℝ)^η) := by
    apply feedback_good_of_rate (feedback_rate_square 8)
    filter_upwards [clipped_frob_good ha, eventually_sharpenedTraceOrder 0,
      HorizontalSourceMoments.eventually_sharpened_source_Markov_ratio 0,
      ((sharpenedTraceOrder_isLittleO_log_cube 0).trans hlog).bound zero_lt_one]
        with d hf hq hr he
    let γ := aspect d (m d)
    let L := mpLongInverseCap 1280 d 0
    have hd := hq.1
    have hdR : (0:ℝ) < d := by exact_mod_cast hd
    have hm := clippedPath_measurable (m:=m d) hd γ L
    have h := scaffold_rotation_diagonal_failure_le hd (fun v => clippedPath v γ L)
      (fun a b => (measurable_pi_apply b).comp ((measurable_pi_apply a).comp hm))
      (clipped_symm γ L) (clipped_trace hd.ne' γ L) (clipped_rotate hd.ne' γ L)
      (sq_pos_of_pos (mul_pos (by norm_num) hdR)) hf _ hq.2.1
    apply (measure_mono ?_).trans (h.trans (ENNReal.ofReal_le_ofReal hr))
    intro v hv
    push Not at hv
    obtain ⟨i,hi⟩ := hv
    refine ⟨i, lt_of_le_of_lt ?_ hi⟩
    rw [Real.sqrt_sq (by positivity)]
    have he' : (sharpenedTraceOrder 0 d : ℝ) ≤ (d:ℝ)^η := by
      simpa only [Real.norm_of_nonneg (Nat.cast_nonneg _),
        Real.norm_of_nonneg (Real.rpow_nonneg hdR.le _), one_mul] using he
    calc
      _ = 9600*(sharpenedTraceOrder 0 d:ℝ) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left he' (by norm_num)
  exact (hg.and hdiag).mono (.of_forall fun d v h => by simpa only [clippedPath, ite_eq_left h.1] using h.2)


private theorem mean_energy_bound (hd : 0 < d) (hm : m ≤ d^2) (v : Fin m → Fin d → ℝ)
    {γ : ℝ} (hγ : 1/4 ≤ γ) (hu : γ ≤ 3/4) (H : FramedCombination)
    (hG : feedbackWindow γ v) (hJ : ‖H2Covariance.h2Gram v‖ ≤ 2)
    (hP : ‖(offdiagGram v)⁻¹ - aeval (offdiagGram v) (verticalDiagonalPolynomial (d:=d) γ)‖ ≤ ((d:ℝ)⁻¹)^2)
    {U : ℝ} (hU : 0 ≤ U) (hE : frobInner (evaluateFramed v H) (evaluateFramed v H) ≤ U^2) :
    |meanCoefficient v γ H| ≤ 808*U := by
  let w := directSourceWeight H (verticalDiagonalPolynomial (d:=d) γ) v
  have hw := (diagonal_trial_source_gates hd v hγ hu H hG hJ hP hU hE).2.2.2
  have hs : |(1-γ)⁻¹| ≤ 4 := by
    have hpos : 0 < 1-γ := by linarith
    rw [abs_of_pos (inv_pos.mpr hpos), ←one_div, div_le_iff₀ hpos]
    linarith
  change |(1-γ)⁻¹ * (((1:Fin m→ℝ) ⬝ᵥ w)/(d:ℝ))| ≤ _
  rw [abs_mul]
  exact (mul_le_mul hs ((mean_le_energy hd hm w).trans hw) (abs_nonneg _) (by norm_num)).trans_eq (by ring)

/-- On the off-diagonal Gram and second-Hermite covariance windows, the mean
sample weight has second moment at most a constant times dimension. -/
theorem mean_coefficient_gated_second_moment {ε : ℝ} {m : ℕ → ℕ}
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ)
    (hc : ∀ᶠ d : ℕ in atTop, c d 1 = 0)
    (hv : ∀ᶠ d : ℕ in atTop, leadingVariance (aspect d (m d)) (retainedWith ε c S d) ≤ 1) :
    ∀ᶠ d : ℕ in atTop,
      (∫ v : Fin (m d) → Fin d → ℝ,
        (if feedbackWindow (aspect d (m d)) v ∧ ‖H2Covariance.h2Gram v‖ ≤ 2 then
          (meanCoefficient v (aspect d (m d)) (source ε c S d))^2 else 0)
          ∂gaussianSample d (m d)) ≤ 20891648*(d:ℝ) := by
  filter_upwards [ha.aspect_range, feedback_dimensions ha, hc, hv, eventually_ge_atTop (1:ℕ),
    SourceSchurBudget.eventually_inverse_sub_two_norm_le_inverse_square 1280 (by norm_num)]
      with d hg hdim hc hv hd hP
  let γ := aspect d (m d)
  let H := source ε c S d
  let E := fun v : Fin (m d) → Fin d → ℝ => frobInner (evaluateFramed v H) (evaluateFramed v H)
  have hi : Integrable E (gaussianSample d (m d)) := by
    simp only [E, frobInner_eq_sum, ←sq]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      ((evaluateFramed_isPolyFn H i j).pow 2).integrable
  unfold retainedWith at hv
  rw [retained_leadingVariance_eq _ _ _ _ hc] at hv
  have hmean : ∫ v, E v ∂gaussianSample d (m d) ≤ 32*d :=
    near_source_energy hd (by dsimp [γ,aspect]; positivity) (by dsimp [γ,aspect]; apply le_of_eq; ring)
      _ (retained_support_proper _ _ _ _ hc) hv
  apply (integral_mono_of_nonneg (.of_forall fun _ => by split <;> positivity)
    (hi.const_mul (808^2)) (.of_forall fun v => ?_)).trans
  · rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hmean (by norm_num : (0:ℝ) ≤ 808^2)).trans_eq (by ring)
  · have he : 0 ≤ E v := frobInner_self_nonneg _
    split
    next h =>
      have hp : ‖(offdiagGram v)⁻¹ - aeval (offdiagGram v) (verticalDiagonalPolynomial (d:=d) γ)‖ ≤ ((d:ℝ)⁻¹)^2 := by
        simpa only [γ,verticalDiagonalPolynomial,mpLongInverseCap,Nat.zero_max] using hP (m d) 0 _ v hg.1 hg.2 h.1
      have hb := mean_energy_bound hd hdim.2.1 v hg.1 hg.2 H h.1 h.2 hp
        (Real.sqrt_nonneg (E v)) (Real.sq_sqrt he).ge
      simpa only [sq_abs, mul_pow, Real.sq_sqrt he] using
        pow_le_pow_left₀ (abs_nonneg _) hb 2
    next => exact mul_nonneg (by norm_num) he

/-- The mean weight grows at most as the square root of dimension, up to any
positive power. The source energy estimate is uniform in the activation degree. -/
theorem mean_coefficient_root_good {ε η : ℝ} (hη : 0 < η) {m : ℕ → ℕ}
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ)
    (hc : ∀ᶠ d : ℕ in atTop, c d 1 = 0)
    (hv : ∀ᶠ d : ℕ in atTop, leadingVariance (aspect d (m d)) (retainedWith ε c S d) ≤ 1) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      |meanCoefficient v (aspect d (m d)) (source ε c S d)| ≤ 3232*(d:ℝ)^(1/2+η)) := by
  let k := fun d : ℕ => ⌈(d:ℝ)^(η/2)⌉₊
  have hk : Tendsto k atTop atTop := tendsto_nat_ceil_atTop.comp
    ((tendsto_rpow_atTop (half_pos hη)).comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  apply ((near_trial_gates ha).and (source_energy_good_at c S k hk hc hv)).mono
  filter_upwards [ha.aspect_range,feedback_dimensions ha,eventually_ge_atTop (1:ℕ),
    SourceSchurBudget.eventually_inverse_sub_two_norm_le_inverse_square 1280 (by norm_num)]
      with d hg hdim hd hP v h
  let γ := aspect d (m d)
  let H := source ε c S d
  let p := verticalDiagonalPolynomial (d:=d) γ
  have hd1 : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd1
  have hkR : (k d:ℝ) ≤ 2*(d:ℝ)^(η/2) :=
    (Nat.ceil_lt_add_one (Real.rpow_nonneg hd0.le _)).le.trans
      (by linarith [Real.one_le_rpow hd1 (half_pos hη).le])
  have he : frobInner (evaluateFramed v H) (evaluateFramed v H) ≤ (4*(d:ℝ)^(1/2+η))^2 := calc
    _ ≤ (d:ℝ)*(k d:ℝ)^4 := h.2
    _ ≤ (d:ℝ)*(2*(d:ℝ)^(η/2))^4 := by gcongr
    _ = _ := by
      rw [mul_pow, mul_pow, ←Real.rpow_mul_natCast hd0.le, ←Real.rpow_mul_natCast hd0.le]
      nth_rw 1 [←Real.rpow_one (d:ℝ)]
      rw [show (d:ℝ)^(1:ℝ) * (2^4*(d:ℝ)^(η/2*(4:ℕ))) =
        2^4*((d:ℝ)^(1:ℝ)*(d:ℝ)^(η/2*(4:ℕ))) by ring, ←Real.rpow_add hd0]
      norm_num
      ring_nf
  have hp : ‖(offdiagGram v)⁻¹ - aeval (offdiagGram v) p‖ ≤ ((d:ℝ)⁻¹)^2 := by
    simpa only [p,γ,verticalDiagonalPolynomial,mpLongInverseCap,Nat.zero_max] using hP (m d) 0 _ v hg.1 hg.2 h.1.1
  exact (mean_energy_bound hd hdim.2.1 v hg.1 hg.2 H h.1.1 h.1.2.1 hp (by positivity) he).trans_eq (by ring)

/-- The diagonal of the identity feedback term reaches the critical
operator radius for every retained coefficient schedule of variance at most one. -/
theorem rank_one_diagonal_good {ε η : ℝ} (hη : 0 < η) {m : ℕ → ℕ}
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ)
    (hc : ∀ᶠ d : ℕ in atTop, c d 1 = 0)
    (hv : ∀ᶠ d : ℕ in atTop, leadingVariance (aspect d (m d)) (retainedWith ε c S d) ≤ 1) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let γ := aspect d (m d)
      let H := source ε c S d
      let L := mpLongInverseCap 1280 d 0
      ∀ i : Fin d, |(meanCoefficient v γ H/(d:ℝ))*centeredPath v γ L i i| ≤
        31027200*(d:ℝ)^(-1/2+η)) := by
  apply ((mean_coefficient_root_good (half_pos hη) ha c S hc hv).and
    (centered_path_diagonal_good ha (half_pos hη))).mono
  filter_upwards [eventually_ge_atTop (1:ℕ)] with d hd v h
  dsimp only
  intro i
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  rw [abs_mul, abs_div, abs_of_pos hd0]
  apply (mul_le_mul (div_le_div_of_nonneg_right h.1 hd0.le) (h.2 i)
    (abs_nonneg _) (by positivity)).trans_eq
  rw [show (3232*(d:ℝ)^(1/2+η/2)/(d:ℝ)) * (9600*(d:ℝ)^(η/2)) =
    31027200*((d:ℝ)^(1/2+η/2)*(d:ℝ)^(η/2)/(d:ℝ)^(1:ℝ)) by rw [Real.rpow_one]; ring,
    ←Real.rpow_add hd0, ←Real.rpow_sub hd0]
  congr 2
  ring

open HorizontalMPEvolution VerticalLongFiniteCoefficients MPForcedRecurrence VerticalRepeatedRowSplit
  FreshBoundaryPairContractions

open private trial_sum from graph.polynomial.vertical.diagonal

private theorem base_diagonal (v : Fin m → Fin d → ℝ) (γ : ℝ) (H : FramedCombination)
    (i : Fin d) :
    let p := verticalDiagonalPolynomial (d:=d) γ
    baseMatrix v γ H i i = -((1-γ)⁻¹ * trialCoordinates v γ p (directSourceWeight H p v) i) := by
  have hR (τ : FramedShape) : verticalContractionRemainder τ v i i = 0 := by
    simp [verticalContractionRemainder, rootPairRemainder, nonrootRepeatedSampleCollision,
      boundaryPairRemainder, otherFreshCoordinateCollision]
  have hF (r : ℕ) : collisionRemainderForcing H v r i i = 0 := by
    cases r <;> simp [collisionRemainderForcing, Matrix.sum_apply, hR]
  have hprim (n : ℕ) : forcingPrimitive (-horizontalPositiveInitialCollision H v)
      (collisionRemainderForcing H v) n i i = 0 := by
    induction n with
    | zero => simp [forcingPrimitive_zero, horizontalPositiveInitialCollision,
        InitialWrapHermite.positiveInitialSum, Matrix.sum_apply]
    | succ n ih => simp only [forcingPrimitive_succ, Matrix.sub_apply, hF, ih, sub_self]
  simp [baseMatrix, rawPrimitiveConvolution, Matrix.sum_apply, offdiagLiftConstraint_polynomial_split,
    offdiagLift_apply, SeedAlgebra.seedOffDiag, hprim]

/-- The raw convolution vanishes on the diagonal and the two-step trial has zero sum.
Thus the entire matrix preceding the polynomial feedback is traceless. -/
theorem base_trace_zero (hd : d ≠ 0) (v : Fin m → Fin d → ℝ) (γ : ℝ) (H : FramedCombination) :
    (baseMatrix v γ H).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag, base_diagonal, Finset.sum_neg_distrib,
    ← Finset.mul_sum, trial_sum hd, mul_zero, neg_zero]

/-- On each coordinate the only surviving terms are the trial coordinate itself and
the rank-one feedback. This identity holds for every Gaussian sample value. -/
theorem polynomial_residual_diagonal (hd : d ≠ 0) (v : Fin m → Fin d → ℝ) (γ : ℝ)
    (H : FramedCombination) (i : Fin d) :
    let p := verticalDiagonalPolynomial (d:=d) γ
    let L := mpLongInverseCap 1280 d 0
    polynomialResidual v γ H i i +
      polynomialScale v γ L*((1-γ)⁻¹ * trialCoordinates v γ p (directSourceWeight H p v) i) =
      (meanCoefficient v γ H/(d:ℝ))*centeredPath v γ L i i := by
  simp only [polynomialResidual, verticalTraceFreePart, base_trace_zero hd, zero_div, zero_smul,
    sub_zero, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, base_diagonal]
  ring

/-- Removing the two-step Schur coordinate from the diagonal leaves a term within
the critical radius, simultaneously on every coordinate. -/
theorem residual_diagonal_schur_good {ε η : ℝ} (hη : 0 < η) {m : ℕ → ℕ}
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ)
    (hc : ∀ᶠ d : ℕ in atTop, c d 1 = 0)
    (hv : ∀ᶠ d : ℕ in atTop, leadingVariance (aspect d (m d)) (retainedWith ε c S d) ≤ 1) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let γ := aspect d (m d)
      let H := source ε c S d
      let p := verticalDiagonalPolynomial (d:=d) γ
      let L := mpLongInverseCap 1280 d 0
      ∀ i : Fin d, |polynomialResidual v γ H i i +
        polynomialScale v γ L*((1-γ)⁻¹ * trialCoordinates v γ p (directSourceWeight H p v) i)| ≤
          31027200*(d:ℝ)^(-1/2+η)) := by
  apply (rank_one_diagonal_good hη ha c S hc hv).mono
  filter_upwards [eventually_gt_atTop (0:ℕ)] with d hd v h
  dsimp only
  intro i
  simpa only [polynomial_residual_diagonal hd.ne'] using h i

/-- The vertical polynomial after retaining only the off-diagonal part of its
centered identity response. The Schur diagonal is still included in the base. -/
noncomputable def residualWithOffdiagPath (v : Fin m → Fin d → ℝ) (γ : ℝ)
    (H : FramedCombination) : Mat d :=
  let L := mpLongInverseCap 1280 d 0
  polynomialScale v γ L • baseMatrix v γ H +
    (meanCoefficient v γ H/(d:ℝ)) • offDiagPart (centeredPath v γ L)

/-- A bound for the polynomial with the centered-path diagonal omitted suffices
for the full vertical certificate on either calibrated schedule. -/
theorem vertical_estimate_of_offdiag_path {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (m : ℕ → ℕ) (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (c : ℕ → ℕ → ℝ) (hc : ∀ᶠ d : ℕ in atTop, c d 1 = 0) (S : ℕ → ℕ) (C : ℝ)
    (hS : ∀ d, (S d : ℝ) ≤ C * (degree ε d : ℝ))
    (hv : ∀ᶠ d : ℕ in atTop, leadingVariance (aspect d (m d)) (retainedWith ε c S d) ≤ 1)
    {r : ℕ → ℝ} (hr : r =o[atTop] inverseDegreeCube (degree ε))
    (hpoly : GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      QFBound (residualWithOffdiagPath v (aspect d (m d)) (source ε c S d)) (r d))) :
    Nonempty (VerticalEstimate ε m c S) := by
  apply vertical_estimate_of_polynomial hε hu m ha c hc S C hS hv
    (hr.add ((seedRate_small hε hu).const_mul_left 31027200))
  apply (hpoly.and (rank_one_diagonal_good (half_pos hε) ha c S hc hv)).mono
  filter_upwards [eventually_gt_atTop (0:ℕ)] with d hd v h
  let γ := aspect d (m d)
  let H := source ε c S d
  let L := mpLongInverseCap 1280 d 0
  let a := meanCoefficient v γ H/(d:ℝ)
  let A := centeredPath v γ L
  have hdiag : QFBound (a • diagPart A) (31027200*seedRate ε d) := by
    have hi (i : Fin d) : |(a • A) i i| ≤ 31027200*seedRate ε d := by
      simpa only [a, A, L, γ, H, Matrix.smul_apply, smul_eq_mul, seedRate,
        show -(1/2-ε/2) = -1/2+ε/2 by ring] using h.2 i
    have hh := scaffold_diagPart_qfBound_of_entries (a • A) hi
    change QFBound (a • diagonal (fun i => A i i)) _
    rw [← Matrix.diagonal_smul]
    exact hh
  have heq : polynomialResidual v γ H = residualWithOffdiagPath v γ H + a • diagPart A := by
    simp only [polynomialResidual, residualWithOffdiagPath, verticalTraceFreePart, base_trace_zero hd.ne',
      zero_div, zero_smul, sub_zero, offDiagPart, smul_sub, A, L, a]
    abel
  change QFBound (polynomialResidual v γ H) (r d + 31027200*seedRate ε d)
  rw [heq]
  exact h.1.add hdiag

end EllipsoidFitting.Roadmap.VerticalPolynomial

end

/-! ## `critical_vertical_angular_mean` -/

section

/-! The angular part of the scalar multiplying the critical vertical feedback. -/

open Filter Topology MeasureTheory Matrix Polynomial Asymptotics
open scoped BigOperators Classical Matrix.Norms.L2Operator

namespace EllipsoidFitting.Roadmap.VerticalPolynomial

open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof RemainingScaffold
  Quantitative.polynomialWitness GramRankOne MPInverse CompressedLiftGram ProjectedIdentityFeedback
  CompressedLiftGram.PolynomialDiagonal NonrootSourceSurrogate AngularProjection ProjectedIdentityRotation

open private near_trial_gates source_energy_good_at diagonal_energy_good_at radial_scalar_on_gates from roadmap.critical_window_construction

variable {d m : ℕ}

/-- Pair the source with the projected identity normalized to trace one. Its
test matrix depends only on the sample directions when the rows are nonzero. -/
noncomputable def angularMean (v : Fin m → Fin d → ℝ) (γ : ℝ) (X : Mat d) : ℝ :=
  -(1-γ)⁻¹ * (frobInner (projPerp v (1:Mat d)) X / (projPerp v (1:Mat d)).trace)

theorem angularMean_unitRows (v : Fin m → Fin d → ℝ) (hv : ∀ i, v i ⬝ᵥ v i ≠ 0)
    (γ : ℝ) (X : Mat d) : angularMean v γ X = angularMean (unitRows v) γ X := by
  simp only [angularMean, projPerp_unitRows v hv]

private theorem scalar_resolvent (hd : d ≠ 0) (v : Fin m → Fin d → ℝ)
    (hG : IsUnit (offdiagGram v).det) (hT : IsUnit (traceFreeGram v).det) (g : Fin m → ℝ) :
    let G := offdiagGram v
    let T := traceFreeGram v
    let C := traceFreeDiagonalCoordinates v
    sourceScalar v (G⁻¹ *ᵥ g) = sourceScalar v (T⁻¹ *ᵥ g) +
      identityFeedbackScalar v (Cᵀ *ᵥ (T⁻¹ *ᵥ g)) := by
  intro G T C
  have hrel : G⁻¹ * T = 1 + G⁻¹ * (C*Cᵀ) := by
    rw [show T = G + C*Cᵀ from (traceFreeGram_eq_offdiag_add_diagonal hd v).trans
      (by rw [traceFreeDiagonalFeatureGram_eq_coordinates_mul_transpose])]
    rw [Matrix.mul_add, Matrix.nonsing_inv_mul _ hG]
  have h := congrArg (fun M : Mat m => M *ᵥ (T⁻¹ *ᵥ g)) hrel
  simp only [←Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.one_mulVec] at h
  have hTT : T *ᵥ (T⁻¹ *ᵥ g) = g := by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hT, Matrix.one_mulVec]
  rw [hTT] at h
  rw [h,map_add]
  rfl

private theorem angularMean_eq (hd : d ≠ 0) (v : Fin m → Fin d → ℝ)
    (hT : IsUnit (traceFreeGram v).det) (γ : ℝ) (X : Mat d) (hX : X.trace = 0) :
    angularMean v γ X = (1-γ)⁻¹ * sourceScalar v ((traceFreeGram v)⁻¹ *ᵥ constraintMap v X) := by
  let F := identityFeedbackScale v
  let Y := projPerp v (1:Mat d)
  have hF : 0 < F := zero_lt_one.trans_le (identityFeedbackScale_ge_one hd v)
  have hscale : F • Y = 1-angularResponse v := by
    dsimp only [Y,F]
    rw [projectedIdentity_eq hd v hT, smul_smul, mul_inv_cancel₀ hF.ne', one_smul]
  have hpair := congrArg (fun M : Mat d => frobInner M X) hscale
  simp only [frobInner_smul_left, frobInner_comm (1 - angularResponse v) X, frobInner_sub_right,
    frobInner_one_right, hX, zero_sub] at hpair
  have hA : frobInner X (angularResponse v) = sampleNormVector v ⬝ᵥ
      ((traceFreeGram v)⁻¹ *ᵥ constraintMap v X) := by
    have ht : ((traceFreeGram v)⁻¹)ᵀ = (traceFreeGram v)⁻¹ := (traceFreeGram_isSymm v).inv
    rw [angularResponse, frobInner_sub_right, frobInner_comm X (_ • (1:Mat d)),
      frobInner_smul_left, frobInner_one_left, hX, mul_zero, sub_zero, frobInner_liftMap_right,
      Matrix.dotProduct_mulVec, ←Matrix.mulVec_transpose, ht, dotProduct_comm]
  rw [hA] at hpair
  simp only [angularMean, trace_projectedIdentity hd v hT, sourceScalar_apply]
  change -(1-γ)⁻¹ * (frobInner Y X/(F⁻¹*d)) = _
  rw [inv_mul_eq_div,div_div_eq_mul_div]
  rw [mul_comm (frobInner Y X) F, hpair]
  ring

private theorem source_energy (v : Fin m → Fin d → ℝ) {γ : ℝ} (hl : 1/4 ≤ γ) (hu : γ ≤ 3/4)
    (hg : feedbackWindow γ v) (H : FramedCombination) {B : ℝ} (hB : 0 ≤ B)
    (he : frobInner (evaluateFramed v H) (evaluateFramed v H) ≤ B^2) :
    euclidean (constraintMap v (evaluateFramed v H)) ≤ 2*B := by
  have hoff : offdiagProjection d (evaluateFramed v H) = evaluateFramed v H := by
    apply VerticalLongFiniteCoefficients.offdiagProjection_eq_self_of_diag_zero
    intro i
    simp only [evaluateFramed,Finsupp.linearCombination_apply,Finsupp.sum,Matrix.sum_apply,
      Matrix.smul_apply,smul_eq_mul,FramedShape.matrix_diag_eq_zero,mul_zero,Finset.sum_const_zero]
  apply (sq_le_sq₀ (euclidean_nonneg _) (by positivity)).mp
  rw [euclidean_sq]
  exact (constraintMap_energy_le_frob_of_mp_window v hl hu hg _ hoff).trans
    ((mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring))


open private surrogate81_sourceScalar_abs_le from graph.offdiag.schur.complete_polynomial_source_transfer

private theorem mean_angular_on_gates (hd : 2 ≤ d) (hm : m ≤ d^2) (v : Fin m → Fin d → ℝ)
    (H : FramedCombination) {γ : ℝ} (hl : 1/4 ≤ γ) (hu : γ ≤ 3/4)
    (hG : feedbackWindow γ v) (hJ : ‖H2Covariance.h2Gram v‖ ≤ 2) (k : ℕ) (hk : 1 ≤ k)
    (hE : frobInner (evaluateFramed v H) (evaluateFramed v H) ≤ (d:ℝ)*(k:ℝ)^4)
    (hP : ‖(offdiagGram v)⁻¹-aeval (offdiagGram v) (verticalDiagonalPolynomial (d:=d) γ)‖ ≤ ((d:ℝ)⁻¹)^2)
    (hD : traceFreeIdentityDiagonal v ⬝ᵥ traceFreeIdentityDiagonal v ≤ (1024*(k:ℝ))^2/(d:ℝ)) :
    |meanCoefficient v γ H - angularMean v γ (evaluateFramed v H)| ≤ 10^12*(k:ℝ)^3 := by
  let X := evaluateFramed v H
  let p := verticalDiagonalPolynomial (d:=d) γ
  let G := offdiagGram v
  let T := traceFreeGram v
  let C := traceFreeDiagonalCoordinates v
  let P := aeval G p
  let g := constraintMap v X
  let w := directSourceWeight H p v
  let z := Cᵀ *ᵥ (T⁻¹ *ᵥ g)
  let R := Real.sqrt d*(k:ℝ)^2
  have hd1 : 1 ≤ (d:ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have hd0 := zero_lt_one.trans_le hd1
  have hk1 : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hT := traceFreeGram_inverse_of_offdiag_window (by omega) v hl hu hG
  have hg : euclidean g ≤ 2*R := source_energy v hl hu hG H hR (by
    simpa only [R,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),←pow_mul] using hE)
  have hCT : ‖Cᵀ‖ ≤ 2 := by
    have hh := traceFreeDiagonalCoordinates_transpose_norm_sq_le_two_of_h2 (by omega) v hJ
    change ‖Cᵀ‖^2 ≤ 2 at hh
    nlinarith
  have hz : euclidean z ≤ 400*R := calc
    _ ≤ ‖Cᵀ‖*euclidean (T⁻¹ *ᵥ g) := euclidean_mulVec _ _
    _ ≤ 2*(100*(2*R)) := mul_le_mul hCT ((euclidean_mulVec _ _).trans
      (mul_le_mul hT.2 hg (euclidean_nonneg _) (by norm_num))) (euclidean_nonneg _) (by norm_num)
    _ = _ := by ring
  have hZ := identityFeedbackScalar_abs_le_of_diagonal_energy (by omega) hm v hl hu hG hJ k z
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 400) hR) hD (by
      rw [←euclidean_sq]
      exact (pow_le_pow_left₀ (euclidean_nonneg _) hz 2).trans
        (by nlinarith only [sq_nonneg (400*R)]))
  have hhalf : (d:ℝ)^(-1/2:ℝ)*Real.sqrt d = 1 := by
    rw [Real.sqrt_eq_rpow, ←Real.rpow_add hd0, show -1/2+(1/2:ℝ)=0 by ring, Real.rpow_zero]
  have hZ' : |identityFeedbackScalar v z| ≤ (3*120801*1024*400)*(k:ℝ)^3 := by
    apply hZ.trans_eq
    dsimp only [identityFeedbackScalarRadius,R]
    linear_combination (3*120801*1024*400*(k:ℝ)^3)*hhalf
  have he : euclidean ((P-G⁻¹) *ᵥ g) ≤ 2*(k:ℝ)^2 := by
    have hP' : ‖P-G⁻¹‖ ≤ ((d:ℝ)⁻¹)^2 := by rw [norm_sub_rev]; exact hP
    have hδ : ((d:ℝ)⁻¹)^2 ≤ (d:ℝ)^(-1/2:ℝ) := by
      rw [←Real.rpow_neg_one, ←Real.rpow_ofNat ((d:ℝ)^(-1:ℝ)), ←Real.rpow_mul hd0.le]
      exact Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)
    apply (euclidean_mulVec _ _).trans ((mul_le_mul (hP'.trans hδ) hg (euclidean_nonneg _) (by positivity)).trans_eq ?_)
    dsimp only [R]
    linear_combination (2*(k:ℝ)^2)*hhalf
  have hs := surrogate81_sourceScalar_abs_le (by omega) v
    (sampleNormVector_energy_le_four_dimension_sq_of_h2 hd hm v hJ) ((P-G⁻¹) *ᵥ g)
    (by positivity : (0:ℝ) ≤ 2*(k:ℝ)^2) (by rw [←euclidean_sq]; exact pow_le_pow_left₀ (euclidean_nonneg _) he 2)
  have hrad := radial_scalar_on_gates (by omega) v H hl hu hG hJ hE hP
  have hres := scalar_resolvent (by omega) v (isUnit_det_of_mp_window hl hu hG) hT.1 g
  change sourceScalar v (G⁻¹ *ᵥ g) = sourceScalar v (T⁻¹ *ᵥ g) + identityFeedbackScalar v z at hres
  have herr : |sourceScalar v w - sourceScalar v (G⁻¹ *ᵥ g)| ≤ 4*(k:ℝ)^2 := by
    rw [Matrix.sub_mulVec,map_sub] at hs
    exact hs.trans_eq (by ring)
  have hμ : |((1 : Fin m → ℝ) ⬝ᵥ w)/(d:ℝ) - sourceScalar v (T⁻¹ *ᵥ g)| ≤
      (404+4)*(k:ℝ)^2 + (3*120801*1024*400)*(k:ℝ)^3 := by
    have ha := abs_sub_comm (sourceScalar v w) (((1 : Fin m → ℝ) ⬝ᵥ w)/(d:ℝ))
    change |sourceScalar v w - ((1 : Fin m → ℝ) ⬝ᵥ w)/(d:ℝ)| ≤ 404*(k:ℝ)^2 at hrad
    rw [ha] at hrad
    rw [show ((1 : Fin m → ℝ) ⬝ᵥ w)/(d:ℝ) - sourceScalar v (T⁻¹ *ᵥ g) =
      ((((1 : Fin m → ℝ) ⬝ᵥ w)/(d:ℝ) - sourceScalar v w) +
        (sourceScalar v w - sourceScalar v (G⁻¹ *ᵥ g))) + identityFeedbackScalar v z by linarith only [hres]]
    exact (abs_add_le ..).trans ((add_le_add ((abs_add_le ..).trans (add_le_add hrad herr)) hZ').trans_eq (by ring))
  have hfac : |(1-γ)⁻¹| ≤ 4 := by
    have hpos : 0 < 1-γ := by linarith
    rw [abs_of_pos (inv_pos.mpr hpos),←one_div,div_le_iff₀ hpos]; linarith
  rw [angularMean_eq (by omega) v hT.1 γ X (VerticalMPCollision.evaluateFramed_trace_eq_zero v H)]
  change |(1-γ)⁻¹ * (((1 : Fin m → ℝ) ⬝ᵥ w)/(d:ℝ)) - (1-γ)⁻¹*sourceScalar v (T⁻¹ *ᵥ g)| ≤ _
  rw [←mul_sub,abs_mul]
  apply (mul_le_mul hfac hμ (abs_nonneg _) (by norm_num)).trans
  nlinarith only [pow_le_pow_right₀ hk1 (by decide : 2 ≤ 3), pow_nonneg (Nat.cast_nonneg (α:=ℝ) k) 3]

/-- The discrepancy is bounded in probability: every diverging deterministic
cutoff works, uniformly in the retained degree. -/
theorem mean_angular_difference_at {ε : ℝ} {m : ℕ → ℕ}
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ)
    (hc : ∀ᶠ d : ℕ in atTop, c d 1 = 0)
    (hv : ∀ᶠ d : ℕ in atTop, leadingVariance (aspect d (m d)) (retainedWith ε c S d) ≤ 1)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let γ := aspect d (m d)
      let H := source ε c S d
      |meanCoefficient v γ H - angularMean v γ (evaluateFramed v H)| ≤ 10^12*(k d : ℝ)^3) := by
  apply (((near_trial_gates ha).and (diagonal_energy_good_at k hk ha)).and
    (source_energy_good_at c S k hk hc hv)).mono
  filter_upwards [ha.aspect_range, feedback_dimensions ha, hk.eventually_ge_atTop 1, eventually_ge_atTop (2:ℕ),
    SourceSchurBudget.eventually_inverse_sub_two_norm_le_inverse_square 1280 (by norm_num)] with d hg hm hk' hd hP v h
  exact mean_angular_on_gates hd hm.2.1 v (source ε c S d) hg.1 hg.2 h.1.1.1 h.1.1.2.1 (k d) hk' h.2
    (by simpa only [verticalDiagonalPolynomial,mpLongInverseCap,Nat.zero_max] using hP (m d) 0 _ v hg.1 hg.2 h.1.1.1)
    (h.1.2 h.1.1.1)

/-- Both the radial correction and the off-diagonal Schur correction to the
angular pairing are subpolynomial for every retained source of bounded variance. -/
theorem mean_angular_difference_good {ε η : ℝ} (hη : 0 < η) {m : ℕ → ℕ}
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ)
    (hc : ∀ᶠ d : ℕ in atTop, c d 1 = 0)
    (hv : ∀ᶠ d : ℕ in atTop, leadingVariance (aspect d (m d)) (retainedWith ε c S d) ≤ 1) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let γ := aspect d (m d)
      let H := source ε c S d
      |meanCoefficient v γ H - angularMean v γ (evaluateFramed v H)| ≤ 8*10^12*(d:ℝ)^η) := by
  let k := fun d : ℕ => ⌈(d:ℝ)^(η/3)⌉₊
  have hk : Tendsto k atTop atTop := tendsto_nat_ceil_atTop.comp
    ((tendsto_rpow_atTop (by positivity : 0<η/3)).comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  apply (mean_angular_difference_at ha c S hc hv k hk).mono
  filter_upwards [eventually_ge_atTop (2:ℕ)] with d hd v h
  have h1 : 1 ≤ (d:ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have hkr : (k d : ℝ) ≤ 2*(d:ℝ)^(η/3) :=
    (Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg _) _)).le.trans (by linarith [Real.one_le_rpow h1 (show 0 ≤ η/3 by positivity)])
  refine h.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hkr 3)
    (by norm_num : (0:ℝ) ≤ 10^12)).trans_eq ?_)
  rw [mul_pow, ←Real.rpow_mul_natCast (Nat.cast_nonneg _), show η/3*((3:ℕ):ℝ) = η by ring]
  ring


/-- A bound on the unnormalized same-sample pairing gives a bound on the
original random mean. The inverse projected-identity trace costs at most 601. -/
theorem mean_coefficient_of_angular_pairing {ε : ℝ} {m : ℕ → ℕ}
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ)
    (hc : ∀ᶠ d : ℕ in atTop, c d 1 = 0)
    (hv : ∀ᶠ d : ℕ in atTop, leadingVariance (aspect d (m d)) (retainedWith ε c S d) ≤ 1)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) {r : ℕ → ℝ}
    (hpair : GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      |frobInner (projPerp v 1) (evaluateFramed v (source ε c S d))| ≤ r d)) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      |meanCoefficient v (aspect d (m d)) (source ε c S d)| ≤ 2404*r d + 10^12*(k d:ℝ)^3) := by
  apply (((mean_angular_difference_at ha c S hc hv k hk).and (near_trial_gates ha)).and hpair).mono
  filter_upwards [ha.aspect_range, feedback_dimensions ha, eventually_ge_atTop (1:ℕ)] with d hg hm hd v h
  obtain ⟨⟨herr, hgate⟩, hp⟩ := h
  let γ := aspect d (m d)
  let X := evaluateFramed v (source ε c S d)
  let Y := projPerp v (1:Mat d)
  let F := identityFeedbackScale v
  have hT := (traceFreeGram_inverse_of_offdiag_window (by omega) v hg.1 hg.2 hgate.1).1
  have hF : 0 < F := zero_lt_one.trans_le (identityFeedbackScale_ge_one (by omega) v)
  have hF' : F ≤ 601 * d := identityFeedbackScale_le_of_window_h2 hd hm.2.1 v hg.1 hg.2 hgate.1 hgate.2.1
  have hd0 : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have htrace : Y.trace = F⁻¹*d := trace_projectedIdentity (by omega) v hT
  have ht : |Y.trace|⁻¹ ≤ 601 := by
    rw [htrace, abs_of_pos (mul_pos (inv_pos.mpr hF) hd0), _root_.mul_inv_rev, inv_inv, mul_comm,
      ←div_eq_mul_inv]
    exact (div_le_iff₀ hd0).mpr hF'
  have hpos : 0 < 1-γ := by dsimp only [γ]; linarith only [hg.2]
  have hf : |(1-γ)⁻¹| ≤ 4 := by
    rw [abs_of_pos (inv_pos.mpr hpos),←one_div, div_le_iff₀ hpos]
    dsimp only [γ]; linarith only [hg.2]
  have hr : 0 ≤ r d := (abs_nonneg _).trans hp
  have hb : |angularMean v γ X| ≤ 2404*r d := by
    change |-(1-γ)⁻¹ * (frobInner Y X / Y.trace)| ≤ _
    rw [abs_mul,abs_neg,abs_div,div_eq_mul_inv]
    exact (mul_le_mul hf (mul_le_mul hp ht (inv_nonneg.mpr (abs_nonneg _)) hr)
      (mul_nonneg (abs_nonneg _) (inv_nonneg.mpr (abs_nonneg _))) (by norm_num)).trans_eq (by ring)
  change |meanCoefficient v γ _ - angularMean v γ X| ≤ _ at herr
  linarith only [hb, herr, abs_sub_abs_le_abs_sub (meanCoefficient v γ (source ε c S d)) (angularMean v γ X)]

/-- Component of a matrix in the direction of the projected identity. -/
noncomputable def identityLineProjection (v : Fin m → Fin d → ℝ) (X : Mat d) : Mat d :=
  let Y := projPerp v (1:Mat d)
  (frobInner Y X / Y.trace) • Y

/-- Its residual is Frobenius-orthogonal to the projected identity. -/
theorem identityLineProjection_orthogonal (hd : 0 < d) (v : Fin m → Fin d → ℝ)
    (hT : IsUnit (traceFreeGram v).det) (X : Mat d) :
    frobInner (projPerp v (1:Mat d)) (X-identityLineProjection v X) = 0 := by
  let Y := projPerp v (1:Mat d)
  have hM := (gramMatrix_inv_eq_rankOne hd.ne' v hT).1
  have hnorm : frobInner Y Y = Y.trace := t11_frob_projPerp_one v hM
  have ht : Y.trace ≠ 0 := by
    rw [show Y.trace = _ from trace_projectedIdentity hd.ne' v hT]
    exact mul_ne_zero (inv_ne_zero (zero_lt_one.trans_le (identityFeedbackScale_ge_one hd.ne' v)).ne')
      (Nat.cast_ne_zero.mpr hd.ne')
  change frobInner Y (X - (frobInner Y X / Y.trace) • Y) = 0
  rw [frobInner_sub_right, frobInner_comm Y (_ • Y), frobInner_smul_left, hnorm,
    div_mul_cancel₀ _ ht, sub_self]

private theorem angular_term_eq (v : Fin m → Fin d → ℝ) (γ : ℝ) (X : Mat d) :
    (1-γ)⁻¹ • identityLineProjection v X = -(angularMean v γ X • projPerp v (1:Mat d)) := by
  simp only [identityLineProjection, angularMean, smul_smul, neg_mul, neg_smul, neg_neg]

open private restored_difference tf_smul from roadmap.critical_vertical_polynomial

/-- At critical scale, the full-sample identity correction may be replaced by
one Frobenius projection onto a line determined by the row directions. The
off-diagonal collision and Schur terms are retained in `baseMatrix`. -/
theorem vertical_estimate_of_identity_line {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (m : ℕ → ℕ) (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (c : ℕ → ℕ → ℝ) (hc : ∀ᶠ d : ℕ in atTop, c d 1 = 0) (S : ℕ → ℕ) (C : ℝ)
    (hS : ∀ d, (S d : ℝ) ≤ C * (degree ε d : ℝ))
    (hv : ∀ᶠ d : ℕ in atTop, leadingVariance (aspect d (m d)) (retainedWith ε c S d) ≤ 1)
    {r : ℕ → ℝ} (hr : r =o[atTop] inverseDegreeCube (degree ε))
    (hjoint : GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let γ := aspect d (m d)
      let H := source ε c S d
      QFBound (verticalTraceFreePart (baseMatrix v γ H +
        (1-γ)⁻¹ • identityLineProjection v (evaluateFramed v H))) (r d))) :
    Nonempty (VerticalEstimate ε m c S) := by
  let A : ℝ := 8*10^12*(2*270336)
  have ha' : 0 < ε/4 := by positivity
  have hmean := mean_angular_difference_good ha' ha c S hc hv
  have hproj := angular_projection_rate ha ha'
  apply vertical_near_optimal_of_restored_collision hε hu m ha c hc S C hS hv
    (hr.add (((seedRate_small hε hu).const_mul_left A).add ((seedRate_small hε hu).const_mul_left ((2:ℝ)⁻¹))))
  apply (((hjoint.and hmean).and hproj).and (constraint_difference_near_optimal hε m ha c S)).mono
  filter_upwards [eventually_gt_atTop (0:ℕ)] with d hd v h
  let γ := aspect d (m d)
  let H := source ε c S d
  let μ := meanCoefficient v γ H
  let b := angularMean v γ (evaluateFramed v H)
  let Y := projPerp v (1:Mat d)
  let B := baseMatrix v γ H
  let U := (d:ℝ)^(1/2+ε/16)
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  obtain ⟨⟨⟨hj,hcoef⟩,hp⟩,hsub⟩ := h
  change |μ-b| ≤ 8*10^12*(d:ℝ)^(ε/4) at hcoef
  have he := (verticalTraceFreePart_qf hd hp).smul (μ-b)
  have haux : QFBound ((μ-b) • verticalTraceFreePart Y) (A*seedRate ε d) := by
    apply he.mono
    apply (mul_le_mul_of_nonneg_right hcoef (by positivity)).trans_eq
    rw [show 8*10^12*(d:ℝ)^(ε/4)*(2*(270336*(d:ℝ)^(-(1/2)+ε/4))) =
      A*((d:ℝ)^(ε/4)*(d:ℝ)^(-(1/2)+ε/4)) by dsimp [A]; ring, ←Real.rpow_add hd0]
    dsimp only [seedRate]
    congr 2
    ring
  change QFBound (verticalTraceFreePart (B+_)) (r d) at hj
  rw [angular_term_eq, ←sub_eq_add_neg] at hj
  have hj' := hj.sub haux
  have hmat : verticalTraceFreePart (B-b • Y) - (μ-b) • verticalTraceFreePart Y =
      verticalTraceFreePart (B-μ • Y) := by
    rw [verticalTraceFreePart_sub, verticalTraceFreePart_sub, tf_smul, tf_smul, sub_smul]
    abel
  rw [hmat] at hj'
  have hs := restored_difference v γ H U
  change verticalTraceFreePart (B-μ • Y) - restoredCollisionResidual v γ H U = _ at hs
  rw [←hs] at hsub
  have hR := hj'.sub hsub
  rw [sub_sub_cancel] at hR
  change QFBound (restoredCollisionResidual v γ H U) (r d+(A*seedRate ε d+(2:ℝ)⁻¹*seedRate ε d))
  convert hR using 1
  ring

end EllipsoidFitting.Roadmap.VerticalPolynomial

end
