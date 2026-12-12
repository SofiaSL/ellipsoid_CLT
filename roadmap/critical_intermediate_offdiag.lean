import roadmap.critical_intermediate_path

/-! # Off-diagonal inverse test for the scalar reference

Solving the off-diagonal normal equations for a trace-zero receiver preserves
its pairing with the projected identity. The discarded diagonal term is
controlled by the actual projected-identity diagonal. This reduces the scalar
estimate to the off-diagonal Gram inverse acting on the short native receiver. -/

open Filter Topology MeasureTheory Matrix Polynomial
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.VerticalPolynomial
open Quantitative EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof RemainingScaffold
  Quantitative.polynomialWitness GramRankOne MPInverse CompressedLiftGram
  CompressedLiftGram.PolynomialDiagonal VerticalRawEvaluation VerticalLongFiniteCoefficients
  NonrootSourceSurrogate ProjectedIdentityFeedback ProjectedIdentityRotation AngularProjection
open private u12_dot_tfDiag from proof.tracefree_polar
open private frobInner_sub_left from graph.gram_positive_rank_one_decomposition
open private abs_dot_euclidean from proof.polynomial.vertical.vector_transport
open private near_trial_gates diagonal_energy_good_at from roadmap.critical_window_construction
open private inverse_gates from roadmap.critical_vertical_polynomial
variable {d m : ℕ}

/-- The trace-zero matrix and its off-diagonal solve have identical measurements.
The two terms surviving in the projected-identity pairing involve only its
trace-free diagonal and its trace. -/
theorem projected_pair_offdiag_solve (hd : d ≠ 0) (v : Fin m → Fin d → ℝ) (R : Mat d)
    (htr : R.trace = 0) (hG : IsUnit (offdiagGram v).det) (hM : IsUnit (gramMatrix v).det) :
    let Y := projPerp v (1:Mat d)
    let w := (offdiagGram v)⁻¹ *ᵥ constraintMap v R
    frobInner Y R = -(((traceFreeDiagonalCoordinates v)ᵀ *ᵥ w) ⬝ᵥ traceFreeIdentityDiagonal v) -
      sourceScalar v w * Y.trace := by
  intro Y w
  have hw : constraintMap v (offdiagLift v w) = constraintMap v R := by
    rw [constraintMap_offdiagLift,show w = _ from rfl,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hG,Matrix.one_mulVec]
  have ht : (offdiagLift v w).trace = 0 := by
    simp [offdiagLift,offdiagProjection_apply,SeedAlgebra.seedOffDiag,Matrix.trace,Matrix.diag]
  have he : frobInner Y R = frobInner Y (offdiagLift v w) := by
    simp only [Y,projPerp_apply,frobInner_sub_left,frobInner_one_left,ht,htr,projS_apply,
      frobInner_liftMap_left,hw]
  let z := (traceFreeDiagonalCoordinates v)ᵀ *ᵥ w
  have hl : offdiagLift v w = liftMap v w - (diagonal z + sourceScalar v w • (1:Mat d)) := by
    have ho : offdiagLift v w = liftMap v w - diagonalPart (liftMap v w) := by
      unfold diagonalPart
      rw [sub_sub_cancel]
      rfl
    rw [ho,diagonalPart_liftMap_eq_traceFree,traceFreeDiagonalLift_eq_diagonal_transpose]
    rfl
  have hzero : frobInner Y (liftMap v w) = 0 := by
    rw [frobInner_liftMap_right,constraintMap_projPerp v hM,zero_dotProduct]
  have hdot := u12_dot_tfDiag z (sum_traceFreeDiagonalCoordinates_transpose_mulVec hd v w) Y
  have hdiag : tfDiag Y = traceFreeIdentityDiagonal v := by
    funext i
    simp [tfDiag,Y,traceFreeIdentityDiagonal,traceFreeIdentity]
  rw [hdiag,frobInner_comm (diagonal z) Y] at hdot
  rw [he,hl,frobInner_sub_right,frobInner_add_right,hzero,←hdot,
    frobInner_comm Y (_ • _),frobInner_smul_left,frobInner_one_left]
  ring

/-- The off-diagonal normal equations with unit terminal weights. -/
noncomputable def offdiagInverseScore (v : Fin m → Fin d → ℝ) (R : Mat d) : ℝ :=
  sampleAverage (d:=d) ((offdiagGram v)⁻¹ *ᵥ constraintMap v R)

private theorem normal_equation_errors (hd : 0 < d) (v : Fin m → Fin d → ℝ)
    (R : Mat d) (hR : offdiagProjection d R = R)
    {γ x : ℝ} (hl : 1/4 ≤ γ) (hu : γ ≤ 3/4) (hg : feedbackWindow γ v)
    (hh : ‖H2Covariance.h2Gram v‖ ≤ 2) (hx : 1 ≤ x) (hdx : (d:ℝ) = x^6)
    (hf : frobInner R R ≤ (2*x^4)^2)
    (hy : euclidean (traceFreeIdentityDiagonal v) ≤ 2048/x^2) :
    let w := (offdiagGram v)⁻¹ *ᵥ constraintMap v R
    |((traceFreeDiagonalCoordinates v)ᵀ *ᵥ w) ⬝ᵥ traceFreeIdentityDiagonal v| ≤ 1638400*x^2 ∧
      |(eta v ⬝ᵥ w)/(d:ℝ)| ≤ 800*x^2 := by
  let z := constraintMap v R
  let G := offdiagGram v
  let w := G⁻¹ *ᵥ z
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  have hz : euclidean z ≤ 4*x^4 := by
    apply (sq_le_sq₀ (euclidean_nonneg _) (by positivity)).mp
    rw [euclidean_sq]
    exact (constraintMap_energy_le_frob_of_mp_window v hl hu hg R hR).trans
      ((mul_le_mul_of_nonneg_left hf (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring))
  have hGi : ‖G⁻¹‖ ≤ 100 := norm_inverse_le_of_mp_window hl hu hg
  have hw : euclidean w ≤ 400*x^4 := (euclidean_mulVec _ _).trans
    ((mul_le_mul hGi hz (euclidean_nonneg _) (by norm_num)).trans_eq (by ring))
  have hC2 := traceFreeDiagonalCoordinates_transpose_norm_sq_le_two_of_h2 hd.ne' v hh
  have hC : ‖(traceFreeDiagonalCoordinates v)ᵀ‖ ≤ 2 := by nlinarith only [hC2]
  have he : euclidean (eta v) ≤ 2*x^3 := by
    apply (sq_le_sq₀ (euclidean_nonneg _) (by positivity)).mp
    rw [euclidean_sq]
    exact (scaffold_eta_energy_le_of_h2 hd.ne' v hh).trans (by rw [hdx]; nlinarith [sq_nonneg (x^3)])
  have hdiag : |((traceFreeDiagonalCoordinates v)ᵀ *ᵥ w) ⬝ᵥ traceFreeIdentityDiagonal v| ≤ 1638400*x^2 := by
    apply (abs_dot_euclidean _ _).trans
    apply (mul_le_mul ((euclidean_mulVec _ _).trans (mul_le_mul hC hw (euclidean_nonneg _) (by norm_num)))
      hy (euclidean_nonneg _) (by positivity)).trans_eq
    field_simp; ring
  have hrad : |(eta v ⬝ᵥ w)/(d:ℝ)| ≤ 800*x^2 := by
    rw [abs_div,abs_of_pos hd0,div_le_iff₀ hd0,hdx]
    apply (abs_dot_euclidean _ _).trans
    apply (mul_le_mul he hw (euclidean_nonneg _) (by positivity)).trans
    have hp := pow_le_pow_right₀ hx (show 7 ≤ 8 by decide)
    nlinarith only [hp]
  exact ⟨hdiag, hrad⟩

private theorem scalar_on_weights (v : Fin m → Fin d → ℝ) (w : Fin m → ℝ) {b : ℝ}
    (h : |(eta v ⬝ᵥ w)/(d:ℝ)| ≤ b) :
    |sourceScalar v w| ≤ |sampleAverage (d:=d) w| + b := by
  rw [sourceScalar_apply,sampleNormVector,add_dotProduct,add_div]
  change |((1 : Fin m → ℝ) ⬝ᵥ w)/(d:ℝ)+(eta v ⬝ᵥ w)/(d:ℝ)| ≤
    |((1 : Fin m → ℝ) ⬝ᵥ w)/(d:ℝ)| + b
  exact (abs_add_le _ _).trans (add_le_add le_rfl h)

private theorem scalar_on_offdiag_window (hd : 0 < d) (v : Fin m → Fin d → ℝ)
    (R : Mat d) (htr : R.trace = 0) (hR : offdiagProjection d R = R)
    {γ x : ℝ} (hl : 1/4 ≤ γ) (hu : γ ≤ 3/4) (hg : feedbackWindow γ v)
    (hh : ‖H2Covariance.h2Gram v‖ ≤ 2) (hx : 1 ≤ x) (hdx : (d:ℝ) = x^6)
    (hf : frobInner R R ≤ (2*x^4)^2)
    (hy : euclidean (traceFreeIdentityDiagonal v) ≤ 2048/x^2)
    (ht : |(projPerp v (1:Mat d)).trace| ≤ 4096) :
    |frobInner (projPerp v (1:Mat d)) R| ≤ 10^7*x^2 + 4096*|offdiagInverseScore v R| := by
  let z := constraintMap v R
  let G := offdiagGram v
  let w := G⁻¹ *ᵥ z
  obtain ⟨hdiag,hrad⟩ := normal_equation_errors hd v R hR hl hu hg hh hx hdx hf hy
  have hs : |sourceScalar v w| ≤ |offdiagInverseScore v R|+800*x^2 :=
    scalar_on_weights v w hrad
  rw [projected_pair_offdiag_solve hd.ne' v R htr (isUnit_det_of_mp_window hl hu hg)
    (gramMatrix_inverse_of_offdiag_window v hl hu hg).1]
  apply (abs_sub ..).trans
  rw [abs_neg,abs_mul]
  exact (add_le_add hdiag (mul_le_mul hs ht (abs_nonneg _) (by positivity))).trans
    (by nlinarith only [sq_nonneg x])

private theorem short_receiver_diag_zero (v : Fin m → Fin d → ℝ) (γ : ℝ) (H : FramedCombination)
    (i : Fin d) : thirdLogReceiver v γ H i i = 0 := by
  simp only [thirdLogReceiver,verticalLevel,evaluateFramed,Finsupp.linearCombination_apply,Finsupp.sum,
    Matrix.add_apply,Matrix.smul_apply,Matrix.sum_apply,FramedShape.matrix_diag_eq_zero,
    smul_zero,Finset.sum_const_zero,add_zero]

private theorem short_receiver_energy_good {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let R := thirdLogReceiver v (aspect d (m d)) (source ε c (witness hε hu).size d)
      frobInner R R ≤ (2*(d:ℝ)^(2/3:ℝ))^2) := by
  let N := fun d : ℕ => ⌈1280*Real.log (d:ℝ)⌉₊
  have ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) := by
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (witness hε hu).endpointPrimalAdmissible
    · exact (witness hε hu).endpointDualAdmissible
  apply ((native_receiver_frob_good_all_slacks hε hu (by norm_num : (1/2:ℝ)<2/3) fam).and
    (third_log_stem_frob_good hε hu fam N)).mono
  have hlog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1
  filter_upwards [hlog,ha.aspect_range,eventually_ge_atTop (1:ℕ)] with d hl hg hd v h
  let γ := aspect d (m d)
  let H := source ε c (witness hε hu).size d
  let Z := nativeReceiver v γ H
  let R := thirdLogReceiver v γ H
  have hZR : frobInner (Z-R) (Z-R) ≤ ((d:ℝ)^(2/3:ℝ))^2 := by
    rw [show Z-R = _ from nativeReceiver_sub_thirdLogReceiver v (by dsimp [γ]; linarith [hg.2] : γ ≠ 1) H hl]
    exact h.2.trans (pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast hd) (by norm_num)) 2)
  have hZ : frobInner Z Z ≤ ((d:ℝ)^(2/3:ℝ))^2 := h.1
  have he : R = Z + (-1:ℝ) • (Z-R) := by rw [neg_one_smul]; abel
  change frobInner R R ≤ _
  calc _ = frobInner (Z+(-1:ℝ) • (Z-R)) (Z+(-1:ℝ) • (Z-R)) := congrArg₂ frobInner he he
       _ ≤ _ := frob_two_add_le _ _
       _ ≤ _ := by rw [frob_smul_self]; nlinarith only [hZ,hZR]

/-- On either calibrated family the projected-identity pairing on the third-log
receiver is bounded by the single off-diagonal inverse score and O(d^(1/3)). -/
theorem offdiag_reference_on_short_receiver {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let R := thirdLogReceiver v (aspect d (m d)) (source ε c (witness hε hu).size d)
      |frobInner (projPerp v (1:Mat d)) R| ≤ 10^7*(d:ℝ)^(1/3:ℝ) + 4096*|offdiagInverseScore v R|) := by
  let k := fun d : ℕ => ⌈(d:ℝ)^(1/6:ℝ)⌉₊
  have hk : Tendsto k atTop atTop := tendsto_nat_ceil_atTop.comp
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/6)).comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) := by
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (witness hε hu).endpointPrimalAdmissible
    · exact (witness hε hu).endpointDualAdmissible
  apply ((((short_receiver_energy_good hε hu fam).and (near_trial_gates ha)).and
    (diagonal_energy_good_at k hk ha)).and (inverse_gates ha)).mono
  filter_upwards [ha.aspect_range,feedback_dimensions ha,eventually_ge_atTop (1:ℕ)] with d hγ hm hd v h
  let γ := aspect d (m d)
  let R := thirdLogReceiver v γ (source ε c (witness hε hu).size d)
  let x := (d:ℝ)^(1/6:ℝ)
  have hd1 : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hx : 1 ≤ x := Real.one_le_rpow hd1 (by norm_num)
  have hx0 := zero_lt_one.trans_le hx
  have hdx : (d:ℝ) = x^6 := by rw [←Real.rpow_mul_natCast (Nat.cast_nonneg d)]; norm_num
  have hx4 : x^4 = (d:ℝ)^(2/3:ℝ) := by rw [←Real.rpow_mul_natCast (Nat.cast_nonneg d)]; norm_num
  have hx2 : x^2 = (d:ℝ)^(1/3:ℝ) := by rw [←Real.rpow_mul_natCast (Nat.cast_nonneg d)]; norm_num
  have hM := (gramMatrix_inverse_of_offdiag_window v hγ.1 hγ.2 h.1.1.2.1).1
  have ht : |(projPerp v (1:Mat d)).trace| ≤ 4096 := by
    rw [←t11_frob_projPerp_one v hM,abs_of_nonneg (frobInner_self_nonneg _)]
    exact (WishartProjection.frob_projected_identity_le_wishartStatistic hm.2.2.ne' v hM).trans h.2.2.1
  have hy : euclidean (traceFreeIdentityDiagonal v) ≤ 2048/x^2 := by
    apply (sq_le_sq₀ (euclidean_nonneg _) (by positivity)).mp
    rw [euclidean_sq]
    have hdiag := h.1.2 h.1.1.2.1
    have hceil : (k d:ℝ) ≤ 2*x := (Nat.ceil_lt_add_one (le_trans zero_le_one hx)).le.trans (by linarith)
    apply hdiag.trans
    rw [hdx]
    calc (1024*(k d:ℝ))^2/x^6 ≤ (1024*(2*x))^2/x^6 := by gcongr
         _ = (2048/x^2)^2 := by field_simp; ring
  have htr : R.trace = 0 := by simp [R,Matrix.trace,Matrix.diag,short_receiver_diag_zero]
  have hr : offdiagProjection d R = R := offdiagProjection_eq_self_of_diag_zero R (short_receiver_diag_zero v γ _)
  have he := scalar_on_offdiag_window hd v R htr hr hγ.1 hγ.2 h.1.1.2.1 h.1.1.2.2.1 hx hdx
    (by rw [hx4]; exact h.1.1.1) hy ht
  simpa only [hx2] using he

/-- Any bound above the third-log truncation error transfers unchanged in
exponent to the original reference scalar. -/
theorem reference_pairing_of_offdiag_score {ε β : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hβ : 2/5 ≤ β) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    {A : ℝ} (hA : 0 ≤ A) (hscore : GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let γ := aspect d (m d)
      let R := thirdLogReceiver v γ (source ε c (witness hε hu).size d)
      |offdiagInverseScore v R| ≤ A*(d:ℝ)^β)) :
    ReferencePairingPower β ε m c (witness hε hu).size := by
  refine ⟨10^11+64+10^7+4096*A,by positivity,?_⟩
  apply (((third_log_reference_error_good hε hu fam).and (offdiag_reference_on_short_receiver hε hu fam)).and hscore).mono
  filter_upwards [eventually_ge_atTop (1:ℕ)] with d hd v h
  let γ := aspect d (m d)
  let H := source ε c (witness hε hu).size d
  let Y := projPerp v (1:Mat d)
  let s := frobInner Y (thirdLogReceiver v γ H)
  let t := frobInner Y (collisionConvolution v γ H + (1-γ)⁻¹ • evaluateFramed v H)
  have hd1 : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have he : |t-s| ≤ (10^11+64)*(d:ℝ)^β := h.1.1.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hd1 hβ) (by norm_num))
  have hs : |s| ≤ 10^7*(d:ℝ)^β+4096*(A*(d:ℝ)^β) := h.1.2.trans (add_le_add
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hd1 (by linarith : 1/3 ≤ β)) (by norm_num))
    (mul_le_mul_of_nonneg_left h.2 (by norm_num)))
  change |t| ≤ _
  calc _ = |(t-s)+s| := by rw [sub_add_cancel]
       _ ≤ _ := abs_add_le ..
       _ ≤ _ := (add_le_add he hs).trans_eq (by ring)

end EllipsoidFitting.Roadmap.VerticalPolynomial
