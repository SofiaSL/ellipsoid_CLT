import roadmap.critical_intermediate_derivative
import proof.polynomial.vertical.derivative.leading

/-! The normal coordinates and the nonleading old-row derivative of the
restored constraint have total squared input energy of order K^22/d.
Only the two boundary-rooted leading terms survive at the inverse-cube scale. -/

open Filter Topology MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.VerticalPolynomial

open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof RemainingScaffold
  Quantitative.polynomialWitness HorizontalMPEvolution VerticalLongFiniteCoefficients
  VerticalLongNormalOccupied CompressedLiftGram MPInverse MPInsertion MPInsertion.GaussianIBP
  InitialSourceDerivative CompressedLiftGram.PolynomialDiagonal GramRankOne RemainingScaffold.VerticalLong.SingleHitDefect

open private near_trial_gates from roadmap.critical_window_construction

/-- At degree exponent at most 1/45, subtracting the two explicit boundary
roots from the exact Gram-inverse derivative leaves radius 2200 d^(-1/5). -/
theorem calibrated_restored_derivative_leading_good {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hκ : exponent ε ≤ 1/45) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let H := source ε c (witness hε hu).size d
      QFBound (derivativeInverseReceiver H v - leadingDerivativeReceiver H v)
        (2200*(d:ℝ)^(-(1/5:ℝ)))) := by
  let C := 45*(witnessCutoff+1)+10
  let A := C^2*256*(7*C)^4*15^2*5^2
  let B := 15^2*5^2*(2*16^2*256*6^4)*(3*C)^10
  have ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) := by
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (witness hε hu).endpointPrimalAdmissible
    · exact (witness hε hu).endpointDualAdmissible
  let H (d : ℕ) := source ε c (witness hε hu).size d
  let z (d : ℕ) (v : Fin (m d) → Fin d → ℝ) := signedNormalOccupiedSampleWeight (H d) v
  let F (d : ℕ) (v : Fin (m d) → Fin d → ℝ) := rscRestField (H d) v
  let E (d : ℕ) (v : Fin (m d) → Fin d → ℝ) := (∑r,(z d v r)^2)+frobInner (F d v) (F d v)
  let b (d : ℕ) := (d:ℝ)^(-(1/5:ℝ))
  have hlim := (pow_div_dimension hu 22 (t:=3/5) (by push_cast; linarith only [hκ])).trans_tendsto
    (quadraticDegree.slack_tendsto (degree_tendsto hu))
  have ht := ENNReal.tendsto_ofReal (hlim.const_mul (A+B))
  simp only [mul_zero,ENNReal.ofReal_zero] at ht
  have hE : GaussianSampleGood (fun d v => E d v ≤ (b d)^2) := by
    apply feedback_good_of_rate ht
    filter_upwards [ha.aspect_range,ProfileEscape.calibrated_profile_inputs hε hu fam,
      (degree_tendsto hu).eventually_ge_atTop 1] with d hg ⟨hd,_,_,hp,hs,hm,_⟩ hk
    let k : ℝ := degree ε d
    let D := 12*degree ε d+2
    let S := (witness hε hu).size d
    let V := 3*(D*S)+1
    let N := 3*(V+1)
    let f := retained (c d) (degree ε d) D S
    let γ := aspect d (m d)
    let μ := gaussianSample d (m d)
    have hd0 : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
    have hk1 : 1 ≤ k := by dsimp only [k]; exact_mod_cast hk
    obtain ⟨hD,_,hV,_⟩ := calibrated_coordinate_dimensions (N:=0) hε hu hk (Nat.zero_le _)
    change (D:ℝ)+1 ≤ 15*k at hD
    change (V:ℝ)+1 ≤ C*k^2 at hV
    have hW : 4*((V:ℝ)+1)+3 ≤ 7*C*k^2 := by linarith only [hV,Nat.cast_nonneg (α:=ℝ) V]
    have hN : (N:ℝ) ≤ 3*C*k^2 := by dsimp only [N];push_cast;linarith only [hV]
    have hγ : 0 ≤ γ := by linarith only [hg.1]
    have hcal : (m d:ℝ)/(d:ℝ)^2 ≤ γ/2 := by dsimp [γ,aspect];exact le_of_eq (by ring)
    have hI₁ : Integrable (fun v => ∑r,(z d v r)^2) μ := by
      simpa only [z,pow_one,dotProduct,←pow_two] using integrable_signedNormalOccupied_energy_pow
        (m:=m d) (d:=d) (H d) 1
    have hI₂ := DerivativeFourier.frob_integrable (m:=m d) (d:=d) (H d)
    have hI : Integrable (E d) μ := hI₁.add hI₂
    have hn := normal_source_energy (m:=m d) (D:=D) (T:=0) hd hγ (by linarith only [hg.2] : γ ≤ 1)
      hcal f hp hs hm (activationCoefficients (degree ε d)) (activationCoefficients_abs_le _) none (by decide)
    simp only [normalSourceLinear_none,dotProduct,←pow_two,Nat.add_zero] at hn
    have h₁ : (∫ v,∑r,(z d v r)^2 ∂μ) ≤ A*k^22/d := by
      apply hn.trans (div_le_div_of_nonneg_right _ hd0.le)
      change (V+1:ℝ)^2*256*((4*(V+1)+3:ℕ):ℝ)^4*(D+1:ℝ)^2*5^2 ≤ _
      push_cast
      calc _ ≤ (C*k^2)^2*256*(7*C*k^2)^4*(15*k)^2*5^2 := by gcongr
           _ = A*k^14 := by dsimp only [A];ring
           _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hk1 (by norm_num)) (by dsimp only [A];positivity)
    have h₂ : (∫ v,frobInner (F d v) (F d v) ∂μ) ≤ B*k^22/d := by
      apply (DerivativeFourier.polynomial_rest_energy (D:=D) hd hγ hcal
        (activationCoefficients (degree ε d)) (activationCoefficients_abs_le _) f hp hs hm
        (by dsimp only [V,N];omega : 2*(D*S)+3≤ N)).trans
      rw [←mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hd0.le
      calc _ ≤ (15*k)^2*5^2*(2*16^2*256*6^4*(3*C*k^2)^10) := by gcongr
           _ = _ := by dsimp only [B];ring
    have hb : 0 < b d := Real.rpow_pos_of_pos hd0 _
    apply ((hI.div_const ((b d)^2)).measure_le_integral
      (.of_forall fun v => div_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (frobInner_self_nonneg _)) (sq_nonneg _))
      (fun _ hv => (one_le_div (sq_pos_of_pos hb)).mpr (le_of_not_ge hv))).trans
    rw [integral_div]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [E]
    rw [integral_add hI₁ hI₂]
    apply (div_le_div_of_nonneg_right (add_le_add h₁ h₂) (sq_nonneg _)).trans_eq
    have hdb : (d:ℝ)*(b d)^2 = (d:ℝ)^(3/5:ℝ) := by
      dsimp only [b]
      rw [←Real.rpow_mul_natCast hd0.le,←Real.rpow_one (d:ℝ)]
      nth_rw 2 [Real.rpow_one];rw [←Real.rpow_add hd0]
      norm_num
    rw [←hdb];ring
  apply ((near_trial_gates ha).and hE).mono
  filter_upwards [ha.aspect_range] with d hg v ⟨hW,h⟩
  have hb : 0 ≤ b d := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hz : z d v ⬝ᵥ z d v ≤ (b d)^2 := by
    simp only [dotProduct,←pow_two]
    exact (le_add_of_nonneg_right (frobInner_self_nonneg _)).trans h
  have hF : frobInner (F d v) (F d v) ≤ (b d)^2 := (le_add_of_nonneg_left
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans h
  have hN := offdiagLift_mulVec_qfBound_of_mp_window v hg.1 hg.2 hW.1 _ _ (by norm_num : (0:ℝ)≤100)
    hb (norm_inverse_le_of_mp_window hg.1 hg.2 hW.1) hz
  have hR := JacobiKernel.qfBound_offdiagReceiver v hg.1 hg.2 hW.1 (rscRestField_offDiag (H d) v) hb hF
  have he : derivativeInverseReceiver (H d) v - leadingDerivativeReceiver (H d) v =
      offdiagLift v ((offdiagGram v)⁻¹ *ᵥ z d v) - JacobiKernel.offdiagReceiver v (F d v) := by
    unfold derivativeInverseReceiver leadingDerivativeReceiver
    rw [sourceDerivativeReceiver_eq _ _ (isUnit_det_of_mp_window hg.1 hg.2 hW.1)]
    dsimp only [z,F]
    abel
  dsimp only
  rw [he]
  exact (hN.sub hR).mono (le_of_eq (by dsimp only [b];ring))

/-- The restored constraint with just its two old boundary roots in the
derivative slot. Every other sample-dependent term is kept in the same sum. -/
noncomputable def restoredLeadingDerivativeRemainder {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (H : FramedCombination) (U : ℝ) : Mat d :=
  let p := verticalDiagonalPolynomial (d:=d) γ
  let w := directSourceWeight H p v
  let L := ⌈1280*Real.log (d:ℝ)⌉₊
  verticalTraceFreePart (leadingDerivativeReceiver H v +
    (1-γ)⁻¹ • (offdiagLift v (trialWeights v γ p w) - constraintImage v (signedCreatedField H v L)
      - (RestoredColumn.restoredDiagonal v γ H U + (((1 : Fin m → ℝ) ⬝ᵥ w)/d) • projPerp v (1 : Mat d))))

theorem constraintRemainder_sub_leading {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (H : FramedCombination) (U : ℝ) :
    RestoredColumn.constraintRemainder v γ H U - restoredLeadingDerivativeRemainder v γ H U =
      verticalTraceFreePart (derivativeInverseReceiver H v - leadingDerivativeReceiver H v) := by
  unfold RestoredColumn.constraintRemainder restoredLeadingDerivativeRemainder
  rw [←verticalTraceFreePart_sub]
  congr 1
  dsimp only
  rw [derivativeInverseReceiver,constraintImage_apply,Matrix.mulVec_sub,Matrix.mulVec_smul,
    map_add,map_sub,map_smul,map_smul]
  module

/-- Replacing the occupied derivative inside the actual restored constraint
costs at most twice the preceding radius under trace removal, for any cap. -/
theorem calibrated_restored_sub_leading_good {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hκ : exponent ε ≤ 1/45) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c) (U : ℕ → ℝ) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let H := source ε c (witness hε hu).size d
      let γ := aspect d (m d)
      QFBound (RestoredColumn.constraintRemainder v γ H (U d) -
        restoredLeadingDerivativeRemainder v γ H (U d)) (4400*(d:ℝ)^(-(1/5:ℝ)))) := by
  apply (calibrated_restored_derivative_leading_good hε hu hκ fam).mono
  filter_upwards [eventually_ge_atTop (1:ℕ)] with d hd v h
  dsimp only
  rw [constraintRemainder_sub_leading]
  exact (verticalTraceFreePart_qf hd h).mono (le_of_eq (by ring))

end EllipsoidFitting.Roadmap.VerticalPolynomial
