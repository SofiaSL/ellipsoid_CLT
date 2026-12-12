import roadmap.critical_intermediate_transverse

/-! # A rank-one correction for the short native projection comparison

An approximate solve for the trace-free Gram matrix gives explicit row
weights for the original Gram system. Clearing a single scalar denominator
cancels its rank-one part exactly. The full projection error is then bounded
by the Euclidean norm of the trace-free normal-equation residual.
-/

open Filter Topology MeasureTheory Matrix Polynomial Asymptotics
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.VerticalPolynomial
open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof RemainingScaffold
  Quantitative.polynomialWitness CompressedLiftGram CompressedLiftGram.PolynomialDiagonal
  VerticalRawEvaluation GramRankOne MPInverse ProjectedIdentityFeedback AngularProjection
open private abs_dot_euclidean from proof.polynomial.vertical.vector_transport

variable {d m : ℕ}

/-- The normalized denominator from the rank-one Gram update. -/
noncomputable def normalScale (v : Fin m → Fin d → ℝ) (P : Mat m) : ℝ :=
  (1+(sampleNormVector v ⬝ᵥ (P *ᵥ sampleNormVector v))/d)/d

/-- A centered right-hand side whose polynomial solve includes the actual
rank-one Gram mode. All the denominators depend only on dimension. -/
noncomputable def normalSource (v : Fin m → Fin d → ℝ) (P : Mat m) (z : Fin m → ℝ) : Fin m → ℝ :=
  normalScale v P • z - ((sampleNormVector v ⬝ᵥ (P *ᵥ z))/(d:ℝ)^2) • sampleNormVector v

/-- The full normal equations with the proposed weights reduce exactly to the
residual of the trace-free inverse polynomial on the centered right-hand side. -/
theorem normal_source_residual (hd : d ≠ 0) (v : Fin m → Fin d → ℝ) (P : Mat m) (z : Fin m → ℝ) :
    normalScale v P • z - gramMatrix v *ᵥ (P *ᵥ normalSource v P z) =
      (1 - traceFreeGram v*P) *ᵥ normalSource v P z := by
  let u := sampleNormVector v
  let b := (u ⬝ᵥ (P *ᵥ z))/(d:ℝ)^2
  have hrad : (d:ℝ)⁻¹ * (u ⬝ᵥ (P *ᵥ normalSource v P z)) = b := by
    simp only [normalSource,Matrix.mulVec_sub,Matrix.mulVec_smul,dotProduct_sub,dotProduct_smul,smul_eq_mul]
    dsimp only [normalScale,b,u]
    field_simp [Nat.cast_ne_zero.mpr hd]
    ring
  rw [gramMatrix_eq_traceFreeGram_add_rankOne hd v,Matrix.add_mulVec,Matrix.smul_mulVec,
    Matrix.vecMulVec_mulVec,op_smul_eq_smul,smul_smul,Matrix.sub_mulVec,Matrix.one_mulVec,
    ←Matrix.mulVec_mulVec]
  change normalScale v P • z - (_ + ((d:ℝ)⁻¹ * (u ⬝ᵥ (P *ᵥ normalSource v P z))) • u) = _
  rw [hrad]
  unfold normalSource
  dsimp only [b,u]
  abel

/-- Lifting a residual through the exact Gram inverse costs the square root
of its inverse operator norm in the Frobenius metric. -/
theorem projection_normal_residual {y : Fin m → ℝ} (v : Fin m → Fin d → ℝ) (X : Mat d)
    (s : ℝ) (hunit : IsUnit (gramMatrix v).det) (hinv : ‖(gramMatrix v)⁻¹‖ ≤ 100) :
    let e := s • constraintMap v X - gramMatrix v *ᵥ y
    QFBound (s • projS v X - liftMap v y) (10*euclidean e) := by
  intro e
  let G := gramMatrix v
  have he : G⁻¹ *ᵥ e = s • (G⁻¹ *ᵥ constraintMap v X) - y := by
    dsimp only [e]
    rw [Matrix.mulVec_sub,Matrix.mulVec_smul,←show G = gramMatrix v from rfl,
      Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hunit,Matrix.one_mulVec]
  have hG : G *ᵥ (G⁻¹ *ᵥ e) = e := by rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hunit,Matrix.one_mulVec]
  rw [show s • projS v X - liftMap v y = liftMap v (G⁻¹ *ᵥ e) by rw [he,map_sub,map_smul];rfl]
  apply QFBound_of_frobInner_self_le (liftMap_isSymm _ _) (by positivity [euclidean_nonneg e])
  rw [frobInner_liftMap_liftMap]
  change G⁻¹ *ᵥ e ⬝ᵥ (G *ᵥ (G⁻¹ *ᵥ e)) ≤ _
  rw [hG]
  calc _ ≤ |(G⁻¹ *ᵥ e) ⬝ᵥ e| := le_abs_self _
       _ ≤ euclidean (G⁻¹ *ᵥ e)*euclidean e := abs_dot_euclidean _ _
       _ ≤ (100*euclidean e)*euclidean e := by
         apply mul_le_mul_of_nonneg_right _ (euclidean_nonneg e)
         exact (euclidean_mulVec _ _).trans (mul_le_mul_of_nonneg_right hinv (euclidean_nonneg e))
       _ = _ := by ring

private theorem normal_dot_le (v : Fin m → Fin d → ℝ) {P : Mat m} {U V : ℝ} (y : Fin m → ℝ)
    (hu : euclidean (sampleNormVector v) ≤ U) (hP : ‖P‖ ≤ 101) (hy : euclidean y ≤ V) :
    |sampleNormVector v ⬝ᵥ (P *ᵥ y)| ≤ U*(101*V) := by
  apply (abs_dot_euclidean _ _).trans
  exact mul_le_mul hu ((euclidean_mulVec _ _).trans (mul_le_mul hP hy (euclidean_nonneg _) (by norm_num)))
    (euclidean_nonneg _) ((euclidean_nonneg _).trans hu)

/-- The normalized right-hand side grows by at most a constant independent of
dimension whenever the row-norm energy and the inverse approximation are bounded. -/
theorem normal_source_norm (hd : 0 < d) (v : Fin m → Fin d → ℝ) {P : Mat m} (hP : ‖P‖ ≤ 101)
    (hu : euclidean (sampleNormVector v) ≤ 2*(d:ℝ)) (z : Fin m → ℝ) :
    euclidean (normalSource v P z) ≤ 809*euclidean z := by
  let u := sampleNormVector v
  have hd0 : (0:ℝ)< d := by exact_mod_cast hd
  have hd1 : (1:ℝ)≤ d := by exact_mod_cast hd
  have ha := normal_dot_le v u hu hP hu
  have hb := normal_dot_le v z hu hP le_rfl
  have hscale : |normalScale v P| ≤ 405 := by
    unfold normalScale
    rw [abs_div,abs_of_pos hd0,div_le_iff₀ hd0]
    apply (abs_add_le ..).trans
    rw [abs_one,abs_div,abs_of_pos hd0]
    have h1 := (div_le_iff₀ hd0).mpr (by nlinarith only [ha] : |u ⬝ᵥ (P *ᵥ u)| ≤ (404*(d:ℝ))*d)
    dsimp only [u] at h1
    linarith only [hd1,h1]
  have hscalar : |(u ⬝ᵥ (P *ᵥ z))/(d:ℝ)^2| * (2*d) ≤ 404*euclidean z := by
    rw [abs_div,abs_of_pos (pow_pos hd0 _),div_mul_eq_mul_div,div_le_iff₀ (pow_pos hd0 _)]
    nlinarith only [mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ 2*(d:ℝ))]
  apply (euclidean_sub _ _).trans
  rw [euclidean_smul,euclidean_smul]
  exact (add_le_add (mul_le_mul_of_nonneg_right hscale (euclidean_nonneg _))
    ((mul_le_mul_of_nonneg_left hu (abs_nonneg _)).trans hscalar)).trans_eq (by ring)

open private calibrated_aspect_close short_mp_error fast_ratio from roadmap.critical_vertical_unit_path
open private near_trial_gates source_energy_good_at from roadmap.critical_window_construction
open private inverse_gates from roadmap.critical_vertical_polynomial
open private source_energy from roadmap.critical_vertical

/-- The MP polynomial at three logarithms approximates the trace-free inverse
to three quarters of an inverse dimension on the spectral window. -/
theorem triple_log_inverse {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, let γ := aspect d (m d)
      ∀ v : Fin (m d) → Fin d → ℝ, spectralGate v γ →
        ‖aeval (traceFreeGram v) (mpInversePolynomial γ ⌈3*Real.log (d:ℝ)⌉₊) - (traceFreeGram v)⁻¹‖ ≤
          (d:ℝ)^(-(3/4):ℝ) := by
  have ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) := by
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (witness hε hu).endpointPrimalAdmissible
    · exact (witness hε hu).endpointDualAdmissible
  have little := ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<3/20)).const_mul_left 1200).comp_tendsto
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [calibrated_aspect_close hε hu fam,ha.aspect_range,little.bound zero_lt_one,
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1,
    eventually_gt_atTop (0:ℕ)] with d hγ hg hlog hl hd γ v gate
  let L := ⌈3*Real.log (d:ℝ)⌉₊
  have hd0 : (0:ℝ)< d := by exact_mod_cast hd
  change 1 ≤ Real.log (d:ℝ) at hl
  have hL : 200*((L:ℝ)+2) ≤ (d:ℝ)^(3/20:ℝ) := by
    change ‖1200*Real.log (d:ℝ)‖ ≤ 1*‖(d:ℝ)^(3/20:ℝ)‖ at hlog
    rw [Real.norm_of_nonneg (by linarith),Real.norm_of_nonneg (by positivity),one_mul] at hlog
    have hh := Nat.ceil_lt_add_one (by linarith : 0 ≤ 3*Real.log (d:ℝ))
    dsimp [L]
    linarith
  have hq : (37/50:ℝ)^L ≤ (d:ℝ)^(-(9/10):ℝ) := by
    apply (pow_le_pow_left₀ (by norm_num) fast_ratio L).trans
    rw [←Real.exp_nat_mul,Real.rpow_def_of_pos hd0]
    apply Real.exp_le_exp.mpr
    dsimp only [L]
    linarith only [Nat.le_ceil (3*Real.log (d:ℝ)),hl]
  exact (short_mp_error _ hg.1 hγ gate L).trans ((mul_le_mul hL hq (by positivity) (by positivity)).trans_eq
    (by rw [←Real.rpow_add hd0]; norm_num))

/-- A finite-dimensional approximation to the projected source, including its
original Gram rank-one component. The bound depends on the source measurement
and the residual norm of the small Gram inverse polynomial. -/
theorem cleared_projection_error {v : Fin m → Fin d → ℝ} (hd : 0 < d) {X : Mat d}
    {P : Mat m} (hP : ‖P‖ ≤ 101) (hu : euclidean (sampleNormVector v) ≤ 2*(d:ℝ))
    (hG : IsUnit (gramMatrix v).det) (hI : ‖(gramMatrix v)⁻¹‖ ≤ 100) :
    let z := constraintMap v X
    QFBound (normalScale v P • projS v X - liftMap v (P *ᵥ normalSource v P z))
      (8090*‖1-traceFreeGram v*P‖*euclidean z) := by
  intro z
  apply (projection_normal_residual (y:=P *ᵥ normalSource v P z) v X _ hG hI).mono
  rw [normal_source_residual hd.ne']
  have he := (euclidean_mulVec (1-traceFreeGram v*P) (normalSource v P z)).trans
    (mul_le_mul_of_nonneg_left (normal_source_norm hd v hP hu z) (norm_nonneg _))
  exact (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ)≤10)).trans_eq (by ring)

/-- The inverse polynomial used to form the candidate row weights. -/
noncomputable def shortNormalInverse (v : Fin m → Fin d → ℝ) (γ : ℝ) : Mat m :=
  aeval (traceFreeGram v) (mpInversePolynomial γ ⌈3*Real.log (d:ℝ)⌉₊)

private theorem normal_scale_sub (hd : 0 < d) (v : Fin m → Fin d → ℝ) (P Q : Mat m)
    (hu : euclidean (sampleNormVector v) ≤ 2*(d:ℝ)) :
    |normalScale v P-normalScale v Q| ≤ 4*‖P-Q‖ := by
  let u := sampleNormVector v
  have hd0 : (0:ℝ)< d := by exact_mod_cast hd
  have he : normalScale v P-normalScale v Q = (u ⬝ᵥ ((P-Q) *ᵥ u))/(d:ℝ)^2 := by
    dsimp only [normalScale,u]
    rw [Matrix.sub_mulVec,dotProduct_sub]
    ring
  rw [he,abs_div,abs_of_pos (pow_pos hd0 _),div_le_iff₀ (pow_pos hd0 _)]
  calc _ ≤ euclidean u*euclidean ((P-Q) *ᵥ u) := abs_dot_euclidean _ _
       _ ≤ (2*d)*(‖P-Q‖*(2*d)) := mul_le_mul hu
         ((euclidean_mulVec _ _).trans (mul_le_mul_of_nonneg_left hu (norm_nonneg _)))
         (euclidean_nonneg _) (by positivity)
       _ = _ := by ring

/-- On the actual horizontal sources the polynomial row weights recover the
full projection to error `O(d^(-3/16))`. The scalar clearing the rank-one
denominator is bounded below on the same event. -/
theorem calibrated_short_projection {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let γ := aspect d (m d)
      let P := shortNormalInverse v γ
      let X := evaluateFramed v (source ε c (witness hε hu).size d)
      1/16384 ≤ normalScale v P ∧ QFBound (normalScale v P • projS v X -
        liftMap v (P *ᵥ normalSource v P (constraintMap v X))) (260000*(d:ℝ)^(-(3/16):ℝ))) := by
  let S := (witness hε hu).size
  let k := fun d : ℕ => ⌈(d:ℝ)^(1/32:ℝ)⌉₊
  have hk : Tendsto k atTop atTop := tendsto_nat_ceil_atTop.comp
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/32)).comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  obtain ⟨ha,hc,hv⟩ : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) ∧
      (∀ᶠ d : ℕ in atTop, c d 1 = 0) ∧
      (∀ᶠ d : ℕ in atTop, leadingVariance (aspect d (m d)) (retainedWith ε c S d) ≤ 1) := by
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨(witness hε hu).endpointPrimalAdmissible,(witness hε hu).eventually_primal_coefficients.mono
        (fun _ h => h.1),(witness hε hu).eventually_primal_variance.mono (fun _ h => h.2)⟩
    · exact ⟨(witness hε hu).endpointDualAdmissible,(witness hε hu).eventually_dual_coefficients.mono
        (fun _ h => h.1),(witness hε hu).eventually_dual_variance.mono (fun _ h => h.2)⟩
  have small := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<3/4)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply ((((near_trial_gates ha).and (inverse_gates ha)).and (source_energy_good_at c S k hk hc hv)).and
    (identity_transfer_good ha)).mono
  filter_upwards [ha.aspect_range,feedback_dimensions ha,eventually_ge_atTop (2:ℕ),triple_log_inverse hε hu fam,
    eventually_mp_inverse_tail_at_long_cap 1280 (by norm_num),small.eventually_le_const (by norm_num : (0:ℝ)<1/131072)]
    with d hg hm hd hs hl hsmall v h
  obtain ⟨⟨⟨htrial,hinv⟩,hsrc⟩,hscale⟩ := h
  let γ := aspect d (m d)
  let B := traceFreeGram v
  let P := shortNormalInverse v γ
  let Q := aeval B (mpInversePolynomial γ (mpLongInverseCap 1280 d 0))
  let X := evaluateFramed v (source ε c S d)
  let z := constraintMap v X
  let r := (d:ℝ)^(-(3/4):ℝ)
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast (show 1≤ d by omega)
  have hd0 := zero_lt_one.trans_le hd1
  change r ≤ 1/131072 at hsmall
  have herr : ‖P-B⁻¹‖ ≤ r := hs v hinv.1
  have hlong : ‖Q-B⁻¹‖ ≤ r := ((mpInversePolynomial_matrix_error hg.1 hg.2 hinv.1 _).2.trans
    (hl 0)).trans (Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num))
  have hdiff : ‖P-Q‖ ≤ 2*r := by
    have hh := norm_add_le (P-B⁻¹) (B⁻¹-Q)
    rw [sub_add_sub_cancel,norm_sub_rev B⁻¹ Q] at hh
    linarith
  have hP : ‖P‖ ≤ 101 := by
    have hh := norm_add_le (P-B⁻¹) B⁻¹
    rw [sub_add_cancel] at hh
    linarith only [hh,herr,hsmall,(norm_inverse_le_of_mp_window hg.1 hg.2 hinv.1 : ‖B⁻¹‖ ≤ 100)]
  have hnorm : euclidean (sampleNormVector v) ≤ 2*(d:ℝ) := by
    apply (sq_le_sq₀ (euclidean_nonneg _) (by positivity)).mp
    rw [euclidean_sq]
    exact (sampleNormVector_energy_le_four_dimension_sq_of_h2 hd hm.2.1 v htrial.2.1).trans_eq (by ring)
  have hδ := (normal_scale_sub (by omega) v P Q hnorm).trans (mul_le_mul_of_nonneg_left hdiff (by norm_num))
  have hLower : 1/16384 ≤ normalScale v P := by
    have hQ : 1/8192 ≤ normalScale v Q := hscale.1
    linarith only [(abs_le.mp hδ).1,hQ,hsmall]
  have hB : ‖B‖ ≤ 4 := by
    apply MiddleTailSourceVariance.norm_le_of_qfBound _ (by norm_num)
    refine ⟨traceFreeGram_isSymm v,fun x => ?_⟩
    have hpos : 0 ≤ x ⬝ᵥ (B *ᵥ x) := by
      simpa using (traceFreeGram_posSemidef (by omega : d ≠ 0) v).dotProduct_mulVec_nonneg x
    rw [abs_of_nonneg hpos]
    exact gate_quadratic_upper v hg.2 hinv.1 x
  have hone : ‖1-B*P‖ ≤ 4*r := by
    have heq : 1-B*P = B*(B⁻¹-P) := by rw [Matrix.mul_sub,Matrix.mul_nonsing_inv _ (isUnit_det_of_mp_window hg.1 hg.2 hinv.1)]
    rw [heq]
    apply (norm_mul_le ..).trans
    exact mul_le_mul hB ((norm_sub_rev B⁻¹ P).le.trans herr) (norm_nonneg _) (by norm_num)
  have ⟨hG,hI⟩ := gramMatrix_inverse_of_offdiag_window v hg.1 hg.2 htrial.1
  have hZ : euclidean z ≤ 2*(Real.sqrt d*(k d:ℝ)^2) := source_energy v hg.1 hg.2 htrial.1 _
    (by positivity) (by simpa only [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),←pow_mul] using hsrc)
  have hk' : (k d:ℝ) ≤ 2*(d:ℝ)^(1/32:ℝ) := (Nat.ceil_lt_add_one (Real.rpow_nonneg hd0.le _)).le.trans
    (by linarith only [Real.one_le_rpow hd1 (by norm_num : (0:ℝ)≤1/32)])
  refine ⟨hLower,(cleared_projection_error (X:=X) (by omega) hP hnorm hG hI).mono ?_⟩
  calc _ ≤ 8090*(4*r)*(2*(Real.sqrt d*(2*(d:ℝ)^(1/32:ℝ))^2)) := by
         apply mul_le_mul (mul_le_mul_of_nonneg_left hone (by norm_num)) (hZ.trans ?_) (euclidean_nonneg _) (by dsimp [r];positivity)
         gcongr
       _ = 258880*(d:ℝ)^(-(3/16):ℝ) := by
         dsimp only [r]
         rw [mul_pow,←Real.rpow_mul_natCast hd0.le,Real.sqrt_eq_rpow]
         calc _ = 258880*((d:ℝ)^(-(3/4):ℝ)*((d:ℝ)^(1/2:ℝ)*(d:ℝ)^((1/32:ℝ)*2))) := by ring
              _ = _ := by rw [←Real.rpow_add hd0,←Real.rpow_add hd0]; norm_num
       _ ≤ _ := by gcongr; norm_num

/-- The inverse-free comparison with the short native graph sum. -/
noncomputable def shortPolynomialComparison (v : Fin m → Fin d → ℝ) (γ : ℝ) (H : FramedCombination) : Mat d :=
  let P := shortNormalInverse v γ
  let X := evaluateFramed v H
  verticalTraceFreePart (normalScale v P • ((∑ l ∈ Finset.range (operatorStemCutoff d), verticalLevel v l H) +
    ((1-γ)⁻¹*γ) • X) - (1-γ)⁻¹ • liftMap v (P *ᵥ normalSource v P (constraintMap v X)))

open private traceFreeGram_poly sampleNorm_poly from roadmap.angular
open private sub_poly tf_smul mulVec_poly constraint_poly from roadmap.critical_vertical_polynomial

/-- All entries are polynomials in the original Gaussian coordinates. -/
theorem shortPolynomialComparison_poly (hd : 0 < d) (γ : ℝ) (H : FramedCombination) (i j : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => shortPolynomialComparison v γ H i j) := by
  let P := fun v : Fin m → Fin d → ℝ => shortNormalInverse v γ
  let z := fun v : Fin m → Fin d → ℝ => constraintMap v (evaluateFramed v H)
  have hP (a b : Fin m) : IsPolyFn (fun v => P v a b) := by
    simp only [P,shortNormalInverse,Polynomial.aeval_eq_sum_range,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    exact IsPolyFn.sum _ fun l _ => (IsPolyFn.matrix_pow (traceFreeGram_poly hd) l a b).smul _
  have hz (a : Fin m) : IsPolyFn (fun v => z v a) := constraint_poly (evaluateFramed_isPolyFn H) a
  have hδ : IsPolyFn (fun v => normalScale v (P v)) := polynomialScale_poly hd γ _
  have hb : IsPolyFn (fun v => (sampleNormVector v ⬝ᵥ (P v *ᵥ z v))/(d:ℝ)^2) := by
    simp only [dotProduct,div_eq_mul_inv]
    exact (IsPolyFn.sum _ fun a _ => (sampleNorm_poly a).mul (mulVec_poly hP hz a)).mul (IsPolyFn.const _)
  have hw := mulVec_poly hP (fun a => sub_poly (hδ.mul (hz a)) (hb.mul (sampleNorm_poly a)))
  let A := fun v : Fin m → Fin d → ℝ => normalScale v (P v) •
    ((∑ l ∈ Finset.range (operatorStemCutoff d), verticalLevel v l H) + ((1-γ)⁻¹*γ) • evaluateFramed v H) -
      (1-γ)⁻¹ • liftMap v (P v *ᵥ normalSource v (P v) (z v))
  have hA (i j : Fin d) : IsPolyFn (fun v => A v i j) := by
    have hZ (l : ℕ) : IsPolyFn (fun v : Fin m → Fin d → ℝ => verticalLevel v l H i j) := by
      simp only [verticalLevel,Finsupp.linearCombination_apply,Finsupp.sum,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
      exact IsPolyFn.sum _ fun τ _ => (((FramedShape.stem l τ.wrap).toShape.matrix_isPolyFn i j).smul _).smul _
    have hW : IsPolyFn (fun v => liftMap v (P v *ᵥ normalSource v (P v) (z v)) i j) := by
      simp only [liftMap_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply]
      exact IsPolyFn.sum _ fun a _ => (hw a).mul ((IsPolyFn.coord a i).mul (IsPolyFn.coord a j))
    simp only [A,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul]
    exact sub_poly (hδ.mul ((IsPolyFn.sum _ fun l _ => hZ l).add ((evaluateFramed_isPolyFn H i j).smul _))) (hW.smul _)
  change IsPolyFn (fun v => verticalTraceFreePart (A v) i j)
  simp only [verticalTraceFreePart,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.trace,Matrix.diag,div_eq_mul_inv]
  exact sub_poly (hA i j) (((IsPolyFn.sum _ fun l _ => hA l l).mul (IsPolyFn.const _)).mul (IsPolyFn.const _))

/-- The remaining operator test has no sample-dependent matrix inverse. -/
def ShortPolynomialComparisonTask (ε : ℝ) (m : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ) : Prop :=
  ∃ r : ℕ → ℝ, r =o[atTop] inverseDegreeCube (degree ε) ∧
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      QFBound (shortPolynomialComparison v (aspect d (m d)) (source ε c S d)) (r d))

/-- The short matrix polynomial suffices for the full vertical error on each
calibrated sample in the intermediate window. -/
theorem vertical_of_short_polynomial_comparison {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hupper : 1/2-ε < 1/12) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c)
    (test : ShortPolynomialComparisonTask ε m c (witness hε hu).size) :
    Nonempty (VerticalEstimate ε m c (witness hε hu).size) := by
  apply vertical_of_short_native_comparison hε hu hupper fam
  obtain ⟨r,hr,hR⟩ := test
  have hpow := neg_power_small hε hu (by linarith : 1/2-ε < 3/16)
  let err := fun d : ℕ => 2080000*(d:ℝ)^(-(3/16):ℝ)
  have small : err =o[atTop] inverseDegreeCube (degree ε) := hpow.const_mul_left 2080000
  refine ⟨fun d => 16384*(r d+err d),(hr.add small).const_mul_left _,?_⟩
  have hγ : ∀ᶠ d : ℕ in atTop, aspect d (m d) ≤ 3/4 := by
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (witness hε hu).endpointPrimalAdmissible.aspect_range.mono fun _ h => h.2
    · exact (witness hε hu).endpointDualAdmissible.aspect_range.mono fun _ h => h.2
  apply (hR.and (calibrated_short_projection hε hu fam)).mono
  filter_upwards [hγ,eventually_gt_atTop (0:ℕ)] with d hg hd v hh
  let γ := aspect d (m d)
  let H := source ε c (witness hε hu).size d
  let X := evaluateFramed v H
  let P := shortNormalInverse v γ
  let δ := normalScale v P
  let E := δ • projS v X - liftMap v (P *ᵥ normalSource v P (constraintMap v X))
  have hE : QFBound E (260000*(d:ℝ)^(-(3/16):ℝ)) := hh.2.2
  have hc : |(1-γ)⁻¹| ≤ 4 := by
    have hpos : 0 < 1-γ := by dsimp [γ];linarith
    rw [abs_of_pos (inv_pos.mpr hpos),←one_div,div_le_iff₀ hpos]
    dsimp [γ]; linarith
  have htf : QFBound (verticalTraceFreePart ((1-γ)⁻¹ • E)) (err d) := by
    apply (verticalTraceFreePart_qf hd (hE.smul (1-γ)⁻¹)).mono
    have h := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 260000*(d:ℝ)^(-(3/16):ℝ))
    dsimp [err]
    linarith only [h]
  have heq : shortPolynomialComparison v γ H - verticalTraceFreePart ((1-γ)⁻¹ • E) =
      δ • verticalTraceFreePart (shortNativeComparison v γ H) := by
    unfold shortPolynomialComparison shortNativeComparison
    rw [←verticalTraceFreePart_sub,←tf_smul]
    congr 1
    simp only [E,P,δ,X,corrPrimal,LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.id_apply]
    module
  have hq := hh.1.sub htf
  change QFBound (shortPolynomialComparison v γ H-verticalTraceFreePart ((1-γ)⁻¹ • E)) _ at hq
  rw [heq] at hq
  have hd' : 1/16384 ≤ δ := hh.2.1
  have hp : 0 < δ := by linarith
  have hi : δ⁻¹ ≤ 16384 := by rw [←one_div,div_le_iff₀ hp];linarith
  have h := hq.smul δ⁻¹
  rw [smul_smul,inv_mul_cancel₀ hp.ne',one_smul,abs_of_pos (inv_pos.mpr hp)] at h
  refine h.mono (mul_le_mul_of_nonneg_right hi ?_)
  have htr := (abs_nonneg _).trans (MiddleTailSourceVariance.abs_trace_le_of_qfBound hh.1)
  have hr₀ : 0 ≤ r d := by
    have hdim : (0:ℝ)< d := by exact_mod_cast hd
    exact nonneg_of_mul_nonneg_right htr hdim
  exact add_nonneg hr₀ (by dsimp [err];positivity)

end EllipsoidFitting.Roadmap.VerticalPolynomial
