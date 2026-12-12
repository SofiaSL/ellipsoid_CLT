import proof.polynomial.vertical.derivative.leading
import proof.polynomial.vertical.rsc.probability
import proof.polynomial.vertical.feedback

/-! # Jacobi polynomial for the leading rooted derivative receiver -/

open Filter Topology MeasureTheory Matrix Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof InitialSourceDerivative HorizontalMPEvolution
  CompressedLiftGram MPInverse VerticalRawEvaluation MPForcedRecurrence GramRankOne PolynomialDiagonal

local notation "K" => polynomialDegree

noncomputable def leadingPolynomialReceiver {d m : ℕ} (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (p : ℝ[X]) : Mat d :=
  let P := aeval (offdiagGram v) p
  show Mat d from -offdiagLift v (P *ᵥ (P *ᵥ constraintMap v (rscLeadSequence H v 0)))

private theorem inverse_sq_sub_polynomial_sq {m : ℕ} (I P : Mat m) {δ : ℝ}
    (hI : ‖I‖≤100) (hP : ‖I-P‖≤δ) (hδ : δ≤1) : ‖I*I-P*P‖≤201*δ := by
  have hP' : ‖P‖≤101 := by
    calc
      _=‖(P-I)+I‖ := by rw [sub_add_cancel]
      _≤‖P-I‖+‖I‖ := norm_add_le _ _
      _≤101 := by rw [norm_sub_rev];linarith
  rw [show I*I-P*P=I*(I-P)+(I-P)*P by noncomm_ring]
  refine (norm_add_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_)
  have h₁ := mul_le_mul hI hP (norm_nonneg _) (by norm_num : (0:ℝ)≤100)
  have h₂ := mul_le_mul hP hP' (norm_nonneg _) (le_trans (norm_nonneg _) hP)
  linarith

theorem leading_polynomial_difference {d m : ℕ} (hd : 1≤ d) (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) {γ R : ℝ} (hγ : 1/4≤γ) (hγ' : γ≤3/4)
    (hG : QFBound (offdiagGram v-(1+γ) • (1:Mat m)) (2*Real.sqrt γ*(1001/1000:ℝ)))
    (p : ℝ[X]) (hp : ‖(offdiagGram v)⁻¹-aeval (offdiagGram v) p‖ ≤ ((d:ℝ)⁻¹)^2)
    (hR : 0≤ R) (hY : QFBound (rscLeadSequence H v 0) R) :
    QFBound (leadingDerivativeReceiver H v-leadingPolynomialReceiver H v p) ((804/(d:ℝ))*R) := by
  let X := rscLeadSequence H v 0
  let G := offdiagGram v
  let I := G⁻¹
  let P := aeval G p
  let g := constraintMap v X
  let A := I*I-P*P
  have hd1 : 1≤(d:ℝ) := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd1
  have hδ := pow_le_one₀ (inv_nonneg.mpr hd0.le) (inv_le_one_of_one_le₀ hd1) (n:=2)
  have hA : ‖A‖ ≤ 201*((d:ℝ)⁻¹)^2 := inverse_sq_sub_polynomial_sq I P (norm_inverse_le_of_mp_window hγ hγ' hG) hp hδ
  have hE : g ⬝ᵥ g ≤ 4*((d:ℝ)*R^2) :=
    (constraintMap_energy_le_frob_of_mp_window v hγ hγ' hG X (PatternExpansion.familyWrap_offDiag v _ _ 0)).trans
      (mul_le_mul_of_nonneg_left (MiddleTailSourceVariance.frob_le_dim_of_qfBound hY hR) (by norm_num))
  have hF := offdiagLift_mulVec_frob_le_of_mp_window v hγ hγ' hG A g
  have he : leadingDerivativeReceiver H v-leadingPolynomialReceiver H v p = -offdiagLift v (A *ᵥ g) := by
    simp only [leadingDerivativeReceiver,leadingPolynomialReceiver,JacobiKernel.offdiagReceiver,A,
      Matrix.sub_mulVec,←Matrix.mulVec_mulVec,map_sub,I,P,G,g,X];abel
  rw [he]
  apply QFBound.neg
  apply QFBound_of_frobInner_self_le (offdiagLift_isSymm _ _) (by positivity)
  have hg0 : 0 ≤ g ⬝ᵥ g := by simpa using dotProduct_star_self_nonneg g
  apply hF.trans ((mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hA 2) (by norm_num)) hE hg0 (by positivity)).trans ?_)
  rw [show (4*(201*((d:ℝ)⁻¹)^2)^2*(4*((d:ℝ)*R^2))) = ((804/(d:ℝ))*R)^2/(d:ℝ) by field_simp;ring]
  exact div_le_self (sq_nonneg _) hd1

theorem leading_polynomial_probability {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (hc : ∀ᶠ d in atTop, c d 1 = 0)
    (hv : ∀ᶠ d in atTop, leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)) ≤ 1) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) => QFBound
      (leadingDerivativeReceiver (horizontalSource c d) v -
        leadingPolynomialReceiver (horizontalSource c d) v (verticalDiagonalPolynomial (d:=d) (aspect d (m d))))
      ((804/(d:ℝ))*finiteForcingRadius d)) := by
  have hY : GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) => QFBound
    (rscLeadSequence (horizontalSource c d) v 0) (finiteForcingRadius d)) :=
    raw_leading_probability c ha hc hv
  apply ((feedback_source_gates c ha hc hv).and hY).mono
  filter_upwards [ha.aspect_range,SourceSchurBudget.eventually_inverse_sub_two_norm_le_inverse_square 1280 (by norm_num),
    eventually_ge_atTop (1:ℕ)] with d hg hp hd v h
  exact leading_polynomial_difference hd _ v hg.1 hg.2 h.1.1 _
    (by simpa only [verticalDiagonalPolynomial,mpLongInverseCap,Nat.zero_max] using hp (m d) 0 _ v hg.1 hg.2 h.1.1)
    (by unfold finiteForcingRadius;positivity) h.2

/-- Both contributions have the same outer Gram polynomial and off-diagonal lift. -/
theorem leading_polynomial_add_trial {d m : ℕ} (H : FramedCombination) (v : Fin m → Fin d → ℝ)
    (γ a : ℝ) (p : ℝ[X]) (w : Fin m → ℝ) :
    leadingPolynomialReceiver H v p + a • offdiagLift v (trialWeights v γ p w) =
      let P := aeval (offdiagGram v) p
      offdiagLift v (P *ᵥ (a • (traceFreeDiagonalCoordinates v *ᵥ trialCoordinates v γ p w) -
        P *ᵥ constraintMap v (rscLeadSequence H v 0))) := by
  simp only [leadingPolynomialReceiver,trialWeights,Matrix.mulVec_sub,Matrix.mulVec_smul,map_sub,map_smul]
  abel

end EllipsoidFitting.Quantitative.polynomialWitness
