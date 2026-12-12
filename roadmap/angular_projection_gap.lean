import roadmap.angular

/-!
# Angular projection gap

This module collects the following parts, each in its own section:

- `angular_path_moment`: Angular trace moments and the operator tail
- `angular_fourth_attempt`: Attempt at the fourth trace moment of the clipped path
- `angular_projection_gap`: Projection gap from the centered polynomial path
-/

/-! ## `angular_path_moment` -/

section

/-! # Angular trace moments and the operator tail -/
open Filter Topology MeasureTheory Matrix Polynomial
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.AngularProjection
open EllipsoidFitting.Graph Graph.GramRankOne Graph.MPInverse Graph.OriginalEstimatesProof
  Graph.RemainingScaffold.RadialCoefficientTransfer Quantitative.polynomialWitness

open Graph.RemainingScaffold Graph.CompressedLiftGram Graph.ProjectedIdentityFeedback
open EllipsoidFitting.Roadmap.AngularProjection (clippedTrace_integrable centeredPath_isSymm)

/-- The fourth trace moment at logarithmic depth, with target `d^(3+4ξ)`. -/
theorem clippedPath_fourth_moment {m : ℕ → ℕ}
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ d : ℕ in atTop,
      (∫ v, ((clippedPath v (aspect d (m d)) (mpLongInverseCap 1280 d 0))^4).trace
        ∂gaussianSample d (m d)) ≤ (d : ℝ) * ((d : ℝ)^(1/2 + ξ))^4 := by
  simpa using clippedPath_all_even_moments ha 2 (by decide) hξ

/-- Higher moments for each fixed order `2p ≥ 6` at logarithmic depth.
The factor `d^ξ` in the radius absorbs polylogarithmic losses. -/
theorem clippedPath_trace_moment_of_three_le {m : ℕ → ℕ}
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) (p : ℕ) (hp : 3 ≤ p)
    {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ d : ℕ in atTop,
      (∫ v, ((clippedPath v (aspect d (m d)) (mpLongInverseCap 1280 d 0))^(2*p)).trace
        ∂gaussianSample d (m d)) ≤ (d : ℝ) * ((d : ℝ)^(1/2 + ξ))^(2*p) := by
  exact clippedPath_all_even_moments ha p (by omega) hξ

/-- Assemble the moment estimates of order four and higher. -/
theorem clippedPath_higher_trace_moment {m : ℕ → ℕ}
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) (p : ℕ) (hp : 2 ≤ p)
    {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ d : ℕ in atTop,
      (∫ v, ((clippedPath v (aspect d (m d)) (mpLongInverseCap 1280 d 0))^(2*p)).trace
        ∂gaussianSample d (m d)) ≤ (d : ℝ) * ((d : ℝ)^(1/2 + ξ))^(2*p) := by
  by_cases hsmall : p ≤ 8
  · exact clippedPath_all_even_moments ha p (by omega) hξ
  · exact clippedPath_trace_moment_of_three_le ha p (by omega) hξ

/-- Any fixed inverse power of the dimension is available by choosing the trace order.
The factor of dimension from the trace costs one of the powers. -/
theorem centeredPath_failure_le {m : ℕ → ℕ}
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) {η : ℝ} (hη : 0 < η)
    (b : ℝ) (hb : 0 < b) :
    ∀ᶠ d : ℕ in atTop, gaussianSample d (m d) {v | ¬(spectralGate v (aspect d (m d)) →
      QFBound (centeredPath v (aspect d (m d)) (mpLongInverseCap 1280 d 0))
        ((d : ℝ)^(1/2 + η)))} ≤ ENNReal.ofReal ((d : ℝ)^(-b)) := by
  obtain ⟨p, hp⟩ := exists_nat_gt ((b+1) / η)
  have hp0 : 0 < p := by exact_mod_cast (lt_trans (by positivity : (0 : ℝ) < (b+1)/η) hp)
  have hcost := (div_lt_iff₀ hη).mp hp
  filter_upwards [clippedPath_all_even_moments ha p hp0 (half_pos hη),
    eventually_ge_atTop (1 : ℕ)] with d hmoment hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd1
  let γ := aspect d (m d)
  let L := mpLongInverseCap 1280 d 0
  let T := fun v : Fin (m d) → Fin d → ℝ => ((clippedPath v γ L)^(2*p)).trace
  let μ := gaussianSample d (m d)
  let r := (d : ℝ)^(1/2 + η)
  have hr : 0 < r := Real.rpow_pos_of_pos hd0 _
  have htrace (v : Fin (m d) → Fin d → ℝ) : ‖clippedPath v γ L‖^(2*p) ≤ T v := by
    apply norm_even_le_symmetric_trace _ hp0
    unfold clippedPath
    split
    · exact centeredPath_isSymm v γ L
    · exact Matrix.isSymm_zero
  have hE : μ {v | r^(2*p) ≤ T v} ≤ ENNReal.ofReal ((∫ v, T v ∂μ) / r^(2*p)) := by
    have hmark := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun v => (pow_nonneg (norm_nonneg _) _).trans (htrace v))
      (clippedTrace_integrable (m := m d) (by omega : 0 < d) γ L p hp0) (r^(2*p))
    rw [← ofReal_measureReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ (pow_pos hr _)).mpr (by linarith only [hmark]))
  apply (measure_mono ?_).trans (hE.trans (ENNReal.ofReal_le_ofReal ?_))
  · intro v hv
    have hg : spectralGate v γ := by by_contra hn; exact hv (fun g => (hn g).elim)
    have hnorm : r < ‖centeredPath v γ L‖ :=
      lt_of_not_ge fun hn => hv (fun _ => qfBound_of_symmetric_operatorNorm
        (centeredPath_isSymm v γ L) hn)
    exact (pow_le_pow_left₀ hr.le hnorm.le (2*p)).trans (by simpa [clippedPath, hg] using htrace v)
  · refine (div_le_div_of_nonneg_right hmoment (pow_nonneg hr.le _)).trans ?_
    change (d : ℝ) * ((d : ℝ)^(1/2 + η/2))^(2*p) / ((d : ℝ)^(1/2+η))^(2*p) ≤ (d : ℝ)^(-b)
    have he (u : ℝ) : ((d : ℝ)^u)^(2*p) = (d : ℝ)^(u * (2*p : ℕ)) := by
      rw [Real.rpow_mul hd0.le, Real.rpow_natCast]
    rw [he, he]
    nth_rw 1 [← Real.rpow_one (d : ℝ)]
    rw [← Real.rpow_add hd0, ← Real.rpow_sub hd0]
    apply Real.rpow_le_rpow_of_exponent_le hd1
    push_cast
    nlinarith

/-- The centered path has the prescribed operator radius with probability tending to one. -/
theorem centeredPath_good {m : ℕ → ℕ}
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) {η : ℝ} (hη : 0 < η) :
    GaussianSampleGood (m := m) (fun d v => spectralGate v (aspect d (m d)) →
      QFBound (centeredPath v (aspect d (m d)) (mpLongInverseCap 1280 d 0))
        ((d : ℝ)^(1/2 + η))) := by
  have hlim := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hlim' : Tendsto (fun d : ℕ => ENNReal.ofReal ((d : ℝ)^(-(1 : ℝ)))) atTop (𝓝 0) :=
    by simpa only [Function.comp_def, ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim
  unfold GaussianSampleGood
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim'
    (Eventually.of_forall fun _ => zero_le) (centeredPath_failure_le ha hη 1 zero_lt_one)

end EllipsoidFitting.Roadmap.AngularProjection

end

/-! ## `angular_fourth_attempt` -/

section

/-! # Attempt at the fourth trace moment of the clipped path

Reduction: the fourth moment follows from the second moment and an operator-norm
tail bound at radius `d^(1/2+ξ)` with failure probability `d^(-1+O(ξ))`.
The all-order ridge moments give the required tail bound. -/

open Filter Topology MeasureTheory Matrix Polynomial
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.AngularProjection
open EllipsoidFitting.Graph Graph.GramRankOne Graph.MPInverse Graph.OriginalEstimatesProof
  Graph.RemainingScaffold.RadialCoefficientTransfer Quantitative.polynomialWitness

variable {d m : ℕ}

private theorem sub_poly {f g : (Fin m → Fin d → ℝ) → ℝ}
    (hf : IsPolyFn f) (hg : IsPolyFn g) : IsPolyFn (fun v => f v - g v) := by
  simpa only [sub_eq_add_neg, neg_one_mul] using hf.add (hg.smul (-1))

private theorem sampleNorm_poly (i : Fin m) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => sampleNormVector v i) := by
  simp only [sampleNormVector_eq_constraint_one, constraintMap_apply, one_mulVec, dotProduct]
  exact IsPolyFn.sum _ fun a _ => (IsPolyFn.coord i a).mul (IsPolyFn.coord i a)

private theorem traceFreeGram_poly (hd : 0 < d) (i j : Fin m) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => traceFreeGram v i j) := by
  have eqn (v : Fin m → Fin d → ℝ) : traceFreeGram v = gramMatrix v -
      (d : ℝ)⁻¹ • vecMulVec (sampleNormVector v) (sampleNormVector v) :=
    eq_sub_of_add_eq (gramMatrix_eq_traceFreeGram_add_rankOne hd.ne' v).symm
  simp only [eqn, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply,
    gramMatrix_apply, dotProduct]
  exact sub_poly ((IsPolyFn.sum _ fun a _ => (IsPolyFn.coord i a).mul (IsPolyFn.coord j a)).pow 2)
    (((sampleNorm_poly i).mul (sampleNorm_poly j)).smul _)

private theorem centeredPath_poly (hd : 0 < d) (γ : ℝ) (L : ℕ) (i j : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => centeredPath v γ L i j) := by
  let P := mpInversePolynomial γ L
  have hpoly (a b : Fin m) : IsPolyFn (fun v : Fin m → Fin d → ℝ =>
      aeval (traceFreeGram v) P a b) := by
    simp only [Polynomial.aeval_eq_sum_range, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact IsPolyFn.sum _ fun l _ => (IsPolyFn.matrix_pow (traceFreeGram_poly hd) l a b).smul _
  let w := fun v : Fin m → Fin d → ℝ => aeval (traceFreeGram v) P *ᵥ sampleNormVector v
  have hw (a : Fin m) : IsPolyFn (fun v => w v a) := by
    simp only [w, Matrix.mulVec, dotProduct]
    exact IsPolyFn.sum _ fun b _ => (hpoly a b).mul (sampleNorm_poly b)
  have hM (a b : Fin d) : IsPolyFn (fun v => liftMap v (w v) a b) := by
    simp only [liftMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      vecMulVec_apply]
    exact IsPolyFn.sum _ fun s _ => (hw s).mul ((IsPolyFn.coord s a).mul (IsPolyFn.coord s b))
  change IsPolyFn (fun v => verticalTraceFreePart (liftMap v (w v)) i j)
  simp only [verticalTraceFreePart, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.trace, Matrix.diag, div_eq_mul_inv]
  exact sub_poly (hM i j) (((IsPolyFn.sum _ fun a _ => hM a a).mul
    (IsPolyFn.const _)).mul (IsPolyFn.const _))

theorem eigenvalue_abs_le_norm {X : Mat d} (hX : X.IsSymm) (hH : X.IsHermitian) (i : Fin d) :
    |hH.eigenvalues i| ≤ ‖X‖ := by
  have hq := (qfBound_of_symmetric_operatorNorm hX le_rfl).2 (⇑(hH.eigenvectorBasis i))
  rw [hH.mulVec_eigenvectorBasis, dotProduct_smul, smul_eq_mul, abs_mul] at hq
  have h1 : (⇑(hH.eigenvectorBasis i)) ⬝ᵥ (⇑(hH.eigenvectorBasis i)) = 1 := by
    have := (hH.eigenvectorBasis).norm_eq_one i
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at this
    simpa [dotProduct, sq_abs, sq] using this
  rw [h1] at hq
  simpa [abs_of_nonneg (zero_le_one' ℝ)] using hq

/-- For a symmetric matrix `tr X⁴ ≤ ‖X‖² tr X²`. -/
theorem trace_pow_four_le_norm_sq_mul {X : Mat d} (hX : X.IsSymm) :
    (X ^ 4).trace ≤ ‖X‖ ^ 2 * (X ^ 2).trace := by
  have hH : X.IsHermitian := isHermitian_iff_isSymm.mpr hX
  rw [trace_pow_eq_sum_eigenvalues hH, trace_pow_eq_sum_eigenvalues hH, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := eigenvalue_abs_le_norm hX hH i
  have h2 : hH.eigenvalues i ^ 2 ≤ ‖X‖ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  nlinarith [sq_nonneg (hH.eigenvalues i)]

theorem eigenvalue_abs_le_of_qfBound {X : Mat d} {r : ℝ} (hX : QFBound X r)
    (hH : X.IsHermitian) (i : Fin d) : |hH.eigenvalues i| ≤ r := by
  have hq := hX.2 (⇑(hH.eigenvectorBasis i))
  rw [hH.mulVec_eigenvectorBasis, dotProduct_smul, smul_eq_mul, abs_mul] at hq
  have h1 : (⇑(hH.eigenvectorBasis i)) ⬝ᵥ (⇑(hH.eigenvectorBasis i)) = 1 := by
    have := (hH.eigenvectorBasis).norm_eq_one i
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at this
    simpa [dotProduct, sq_abs, sq] using this
  rw [h1] at hq
  simpa using hq

/-- On a quadratic-form window of radius `r`, `tr X⁴ ≤ r² tr X²`. -/
theorem trace_pow_four_le_of_qfBound {X : Mat d} {r : ℝ} (hX : QFBound X r) :
    (X ^ 4).trace ≤ r ^ 2 * (X ^ 2).trace := by
  have hH : X.IsHermitian := isHermitian_iff_isSymm.mpr hX.1
  rw [trace_pow_eq_sum_eigenvalues hH, trace_pow_eq_sum_eigenvalues hH, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h2 : hH.eigenvalues i ^ 2 ≤ r ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (eigenvalue_abs_le_of_qfBound hX hH i) 2
  nlinarith [sq_nonneg (hH.eigenvalues i)]

private theorem poly_measurable {f : (Fin m → Fin d → ℝ) → ℝ} (hf : IsPolyFn f) : Measurable f := by
  obtain ⟨P, hP⟩ := hf
  have he : f = fun v => MvPolynomial.eval (fun a : Fin m × Fin d => v a.1 a.2) P := funext hP
  rw [he]
  exact (P.continuous_eval.comp (by fun_prop)).measurable

private theorem clippedPath_measurable (hd : 0 < d) (γ : ℝ) (L : ℕ) :
    Measurable (fun v : Fin m → Fin d → ℝ => clippedPath v γ L) := by
  have hG : MeasurableSet {v : Fin m → Fin d → ℝ | spectralGate v γ} := by
    apply measurableSet_qfBound
    apply Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
    simp only [Matrix.sub_apply]
    exact (poly_measurable (traceFreeGram_poly hd i j)).sub measurable_const
  refine Measurable.ite hG ?_ measurable_const
  exact Measurable.of_eval fun i => Measurable.of_eval fun j =>
    poly_measurable (centeredPath_poly hd γ L i j)

/-- Pointwise bound on the clipped second trace, uniform in the sample. -/
theorem clippedPath_trace_two_le_pointwise {m : ℕ → ℕ}
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) :
    ∀ᶠ d : ℕ in atTop, ∀ v : Fin (m d) → Fin d → ℝ,
      ((clippedPath v (aspect d (m d)) (mpLongInverseCap 1280 d 0))^2).trace
        ≤ 32 * 101^2 * (d : ℝ)^2 := by
  filter_upwards [ha.aspect_range, eventually_mp_inverse_tail_at_long_cap 1280 (by norm_num),
    eventually_ge_atTop (2 : ℕ)] with d hg htail hd v
  let γ := aspect d (m d)
  let L := mpLongInverseCap 1280 d 0
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hd0 := zero_lt_one.trans_le hd1
  by_cases hG : spectralGate v γ
  · rw [clippedPath, ite_eq_left hG]
    have hnorm := norm_inverse_le_of_mp_window hg.1 hg.2 hG
    have herr := (mpInversePolynomial_matrix_error hg.1 hg.2 hG L).2
    have htail' : 200 * ((L+2 : ℕ) : ℝ) * (15/16 : ℝ)^L ≤ 1 :=
      (htail 0).trans (Real.rpow_le_one_of_one_le_of_nonpos hd1 (by norm_num))
    have hB := norm_add_le (aeval (traceFreeGram v) (mpInversePolynomial γ L) -
      (traceFreeGram v)⁻¹) ((traceFreeGram v)⁻¹)
    rw [sub_add_cancel] at hB
    have hm : (m d : ℝ) ≤ (d : ℝ)^2 := by
      have hu := (div_le_iff₀ (sq_pos_of_pos hd0)).mp hg.2
      linarith [sq_nonneg (d : ℝ)]
    exact (centeredPath_trace_two_le hd v hg.2 hG L (B := 101)
      (by linarith only [hB, herr, htail', hnorm])).trans (by gcongr)
  · rw [clippedPath, if_neg hG, zero_pow (by decide : 2 ≠ 0), Matrix.trace_zero]
    positivity

private theorem rpow_half_sq {x : ℝ} (hx : 0 < x) (u : ℝ) :
    (x ^ (1/2 + u)) ^ 2 = x * x ^ (2 * u) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
  nth_rw 2 [← Real.rpow_one x]
  rw [← Real.rpow_add hx]
  congr 1; push_cast; ring

private theorem rpow_half_four {x : ℝ} (hx : 0 < x) (u : ℝ) :
    (x ^ (1/2 + u)) ^ 4 = x ^ 2 * x ^ (4 * u) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, ← Real.rpow_natCast x 2,
    ← Real.rpow_add hx]
  congr 1; push_cast; ring

/-- Operator-norm tail of the clipped path at radius `d^(1/2+ξ/2)` with
failure probability `d^(-1+2ξ)`.
Paper: the `Π^⊥ I` bound, Cor. B.4 (via Lemma 5.11, eq. (18)); the paper's constants cost
`d^(Θ(loglog d))` at logarithmic depth, which the `d^ξ` slack must absorb. -/
theorem clippedPath_operator_tail {m : ℕ → ℕ}
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ d : ℕ in atTop,
      (gaussianSample d (m d)).real
        {v | ¬ QFBound (clippedPath v (aspect d (m d)) (mpLongInverseCap 1280 d 0))
          ((d : ℝ)^(1/2 + ξ/2))} ≤ ((d : ℝ)⁻¹ * (d : ℝ)^(2 * ξ)) := by
  filter_upwards [centeredPath_failure_le ha (half_pos hξ) 1 zero_lt_one,
    eventually_ge_atTop (1:ℕ)] with d h hd
  let μ := gaussianSample d (m d)
  let γ := aspect d (m d)
  let L := mpLongInverseCap 1280 d 0
  let r := (d:ℝ)^(1/2+ξ/2)
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hbad : μ {v | ¬QFBound (clippedPath v γ L) r} ≤ ENNReal.ofReal ((d:ℝ)^(-(1:ℝ))) := by
    refine (measure_mono ?_).trans h
    intro v hv hgood
    apply hv
    by_cases hg : spectralGate v γ
    · simpa only [clippedPath,ite_eq_left hg] using hgood hg
    · simp only [clippedPath,ite_eq_right hg]
      exact QFBound.zero (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hr := ENNReal.toReal_mono (by simp) hbad
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (Nat.cast_nonneg _) _),Real.rpow_neg_one] at hr
  exact hr.trans (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hd1 (by positivity)))

end EllipsoidFitting.Roadmap.AngularProjection

end

/-! ## `angular_projection_gap` -/

section

/-! # Projection gap from the centered polynomial path

The existing inverse approximation at logarithmic depth costs at most
`32/d²` after the lift. Centering doubles this error. The inverse
rank-one denominator then contributes a factor of at most `4096/d`.
-/

open Filter Topology MeasureTheory Matrix Polynomial
open scoped BigOperators Classical ENNReal
namespace EllipsoidFitting.Roadmap.AngularProjection
open EllipsoidFitting.Graph Quantitative OriginalEstimatesProof RemainingScaffold GramRankOne MPInverse
  ProjectedIdentityFeedback Quantitative.polynomialWitness

open private response_subtraction from roadmap.angular

/-- At an admissible sample ratio, a centered path of size `d^(1/2+η)`
gives a full projected identity of size `O(d^(-1/2+η))`. -/
theorem angular_projection_rate {m : ℕ → ℕ}
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) {η : ℝ} (hη : 0 < η) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      QFBound (projPerp v 1) (270336 * (d : ℝ) ^ (-(1/2) + η))) := by
  let γ := fun d => aspect d (m d)
  let L := fun d => mpLongInverseCap 1280 d 0
  let G := fun d (v : Fin (m d) → Fin d → ℝ) =>
    QFBound (traceFreeGram v - (1 + γ d) • (1 : Mat (m d)))
      (2 * Real.sqrt (γ d) * (1001/1000 : ℝ))
  have hG : GaussianSampleGood G := by
    apply feedback_good_of_rate (feedback_rate_square 16)
    filter_upwards [ha.aspect_range, eventually_traceFreeGram_window_failure_le] with d hg h
    exact h _ _ (by unfold γ aspect; ring) hg.1 hg.2
  have hW : GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      WishartProjection.wishartStatistic v ≤ 4096) := by
    apply feedback_good_of_rate (feedback_rate_square 128)
    filter_upwards [feedback_dimensions ha, eventually_ge_atTop (1 : ℕ)] with d hm hd
    simpa only [not_le] using WishartProjection.wishartStatistic_tail_le hd hm.1
  let E := fun d (v : Fin (m d) → Fin d → ℝ) =>
    mpLiftedInverseError v (γ d) (L d) (traceFreeGram v) (1 : Mat d)
  have hE : GaussianSampleGood (fun d v => QFBound (E d v) (32/(d : ℝ)^2)) := by
    have hlim := (feedback_rate_square 16).add (feedback_rate_square 8)
    apply feedback_good_of_rate (by simpa only [zero_add] using hlim)
    filter_upwards [eventually_mp_lifted_inverse_error_failure_le 1280 (by norm_num),
      ha.aspect_range, eventually_traceFreeGram_window_failure_le,
      eventually_ge_atTop (1 : ℕ)] with d h hg hw hd
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
    have hm : (m d : ℝ) ≤ (d : ℝ)^2/2 := by
      have hu := (div_le_iff₀ (sq_pos_of_pos hd0)).mp hg.2
      linarith [sq_nonneg (d : ℝ)]
    have hI : QFBound (1 : Mat d) 1 := by
      refine ⟨Matrix.isSymm_one, fun x => ?_⟩
      have hx : 0 ≤ x ⬝ᵥ x := by simpa using dotProduct_star_self_nonneg x
      simp [abs_of_nonneg hx]
    have h' := h (m d) 0 (γ d) 1 traceFreeGram (fun _ => (1 : Mat d))
      hg.1 hg.2 zero_le_one hm
    have hsub : {v | ¬QFBound (E d v) (32/(d : ℝ)^2)} ⊆
        {v | QFBound (1 : Mat d) 1 ∧ ¬QFBound (E d v) (16*(1+1)/(d : ℝ)^2)} := by
      intro v hv
      exact ⟨hI, by norm_num at *; exact hv⟩
    exact ((measure_mono hsub).trans h').trans (add_le_add
      (hw (m d) (γ d) (by unfold γ aspect; ring) hg.1 hg.2) le_rfl)
  apply (((centeredPath_good ha hη).and hE).and (hG.and hW)).mono
  filter_upwards [ha.aspect_range, feedback_dimensions ha, eventually_ge_atTop (1 : ℕ)]
    with d hg hm hd v hv
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hpow : 1 ≤ (d : ℝ) ^ (1/2 + η) :=
    Real.one_le_rpow (by exact_mod_cast hd) (by linarith)
  have hErr := verticalTraceFreePart_qf hd hv.1.2
  change QFBound (verticalTraceFreePart (mpLiftedInverseError v (γ d) (L d) (traceFreeGram v) 1)) _ at hErr
  rw [response_subtraction (by omega)] at hErr
  have hpath := hv.1.1 hv.2.1
  have hresp := hpath.sub hErr
  rw [sub_sub_cancel] at hresp
  have hT := isUnit_det_of_mp_window hg.1 hg.2 hv.2.1
  apply (projectedIdentity_bound (by omega) hm.2.2.ne' v hT hv.2.2 (by positivity) hresp).mono
  have hden : 1 ≤ (d : ℝ)^2 := one_le_pow₀ (by exact_mod_cast hd)
  have he : 32/(d : ℝ)^2 ≤ 32 := div_le_self (by norm_num) hden
  calc
    _ ≤ 4096/(d : ℝ) * (66 * (d : ℝ)^(1/2 + η)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    _ = 270336 * (d : ℝ)^(-(1/2) + η) := by
      rw [show -(1/2 : ℝ) + η = (1/2 + η) - 1 by ring, Real.rpow_sub hd0, Real.rpow_one]
      ring

end EllipsoidFitting.Roadmap.AngularProjection

end
