import proof.polynomial.vertical.derivative.probability
import proof.polynomial.vertical.created.projection
import proof.polynomial.vertical.schur.kernel_step
import proof.polynomial.vertical.scalar.endpoint
import proof.polynomial.vertical.leading

/-!
# Projection

This module collects the following parts, each in its own section:

- `constraint`: The leading trace-free diagonal Schur response at polynomial degree
- `projection`: Comparison with the genuine orthogonal projection of the leading diagonal
-/

/-! ## `constraint` -/

section

/-! # The leading trace-free diagonal Schur response at polynomial degree -/

open Filter Topology MeasureTheory Matrix Polynomial Asymptotics
open scoped BigOperators Classical
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof
  RemainingScaffold.VerticalLong.SingleHitDefect MPInsertion.GaussianIBP CompressedLiftGram
  PolynomialDiagonal ProjectedIdentityRotation
local notation "K" => polynomialDegree
local notation "T" => (fun d : ℕ => ⌈1280*Real.log (d:ℝ)⌉₊)

/-- The same sample supplies the two Gram polynomials and the trace-free diagonal measurement. -/
noncomputable def verticalSchurConstraint {d m : ℕ} (v : Fin m → Fin d → ℝ) (γ : ℝ)
    (H : FramedCombination) : Mat d :=
  trialSchurResponse v (verticalDiagonalPolynomial (d:=d) γ) (directTrialPin H γ v)

theorem schur_constraint_diagonal {d m : ℕ} (v : Fin m → Fin d → ℝ) (γ : ℝ)
    (H : FramedCombination) (i : Fin d) :
    verticalSchurConstraint v γ H i i = -directTrialPin H γ v i := by
  simp [verticalSchurConstraint,trialSchurResponse,offdiagLift_apply,SeedAlgebra.seedOffDiag]

theorem schur_constraint_trace {d m : ℕ} (hd : 0< d) (v : Fin m → Fin d → ℝ) (γ : ℝ)
    (H : FramedCombination) : (verticalSchurConstraint v γ H).trace=0 := by
  simp only [Matrix.trace,Matrix.diag,schur_constraint_diagonal,Finset.sum_neg_distrib,directTrialPin,
    sum_traceFreeDiagonalCoordinates_transpose_mulVec (Nat.ne_of_gt hd),neg_zero]

theorem leading_sub_schur {d m : ℕ} (hd : 0< d) (v : Fin m → Fin d → ℝ) {γ : ℝ} (hu : γ<1) (H : FramedCombination) :
    let a := (1-γ)⁻¹
    let p := verticalDiagonalPolynomial (d:=d) γ
    let u := directTrialPin H γ v
    let q := trialCoordinates v γ p (directSourceWeight H p v)
    verticalLeadingConstraintRemainder v γ H-verticalSchurConstraint v γ H =
      verticalTraceFreePart (leadingDerivativeReceiver H v -
        a • coordinateInverse v (signedDeletedCoordinates H (T d)) +
        a • (diagonal q-restoredTrialDiagonal v γ H) +
        a • (trialSchurResponse v p q-(1-γ) • trialSchurResponse v p u)) -
      (a*propagatedCreationMean H v p) • traceFreeIdentity v := by
  intro a p u q
  have htf : verticalTraceFreePart (verticalSchurConstraint v γ H)=verticalSchurConstraint v γ H := by
    simp only [verticalTraceFreePart,schur_constraint_trace hd,zero_div,zero_smul,sub_zero]
  have hId : verticalTraceFreePart (projPerp v (1:Mat d))=traceFreeIdentity v := rfl
  have hs (b : ℝ) (X : Mat d) : verticalTraceFreePart (b • X)=b • verticalTraceFreePart X := by
    simp only [verticalTraceFreePart,Matrix.trace_smul,smul_eq_mul,smul_sub,smul_smul,mul_div_assoc]
  unfold verticalLeadingConstraintRemainder
  rw [←htf,←verticalTraceFreePart_sub,←hId,←hs,←verticalTraceFreePart_sub]
  congr 1
  simp only [verticalSchurConstraint,trialWeights,trialSchurResponse,smul_sub,smul_smul,smul_add,
    a, inv_mul_cancel₀ (ne_of_gt (sub_pos.mpr hu)),one_smul,p,u,q]
  module

theorem leading_sub_schur_probability {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) (hc : ∀ᶠ d in atTop,c d 1=0)
    (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) => QFBound
      (verticalLeadingConstraintRemainder v (aspect d (m d)) (horizontalSource c d) -
        verticalSchurConstraint v (aspect d (m d)) (horizontalSource c d))
      (400040*finiteForcingRadius d+8*(4*(d:ℝ)^(-(1/12):ℝ))+8*schurKernelStepRadius d+
        (directScalarRadius d+scalarMeanErrorRadius d))) := by
  apply (((((leading_receiver_probability c ha hc hv).and (deleted_inverse_probability c ha hc hv)).and
    (trial_diagonal_sub_restored_probability (horizontalSource c) ha)).and
    (schur_kernel_step_probability c ha hc hv)).and (propagated_scalar_probability c ha hc hv)).mono
  filter_upwards [eventually_ge_atTop (1:ℕ),ha.aspect_range] with d hd hg v h
  let γ := aspect d (m d)
  have hu : γ<1 := by dsimp only [γ];linarith only [hg.2]
  rw [leading_sub_schur hd v hu]
  have ha' : |(1-γ)⁻¹|≤4 := by
    rw [abs_of_pos (inv_pos.mpr (sub_pos.mpr hu))]
    apply (inv_le_comm₀ (sub_pos.mpr hu) (by norm_num : (0:ℝ)<4)).mpr
    dsimp only [γ];linarith only [hg.2]
  have hQ := ((h.1.1.1.1.sub (h.1.1.1.2.smul ((1-γ)⁻¹))).add
    (h.1.1.2.smul ((1-γ)⁻¹))).add (h.1.2.smul ((1-γ)⁻¹))
  apply ((verticalTraceFreePart_qf hd hQ).sub h.2).mono
  have hR := mul_le_mul_of_nonneg_right ha' (show 0≤40005*finiteForcingRadius d by unfold finiteForcingRadius;positivity)
  have hC := mul_le_mul_of_nonneg_right ha' (show 0≤4*(d:ℝ)^(-(1/12):ℝ) by positivity)
  have hS := mul_le_mul_of_nonneg_right ha' (show 0 ≤ schurKernelStepRadius d by unfold schurKernelStepRadius;positivity)
  linarith only [hR,hC,hS]

noncomputable def verticalComparisonOfSchurConstraint {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) (hc : ∀ᶠ d in atTop,c d 1=0)
    (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1)
    (r : ℕ → ℝ) (hs : r =o[atTop] inverseDegreeCube K)
    (hr : GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      QFBound (verticalSchurConstraint v (aspect d (m d)) (horizontalSource c d)) (r d))) :
    VerticalComparison m c := by
  apply verticalComparisonOfLeadingConstraints c ha hc hv _
    (((((finiteForcingRadius_small.const_mul_left 400040).add (restored_diagonal_radius_small.const_mul_left 8)).add
      (schurKernelStepRadius_small.const_mul_left 8)).add (directScalarRadius_small.add scalarMeanErrorRadius_small)).add hs)
  apply ((leading_sub_schur_probability c ha hc hv).and hr).mono
  exact .of_forall fun _ _ h => by simpa only [sub_add_cancel] using h.1.add h.2

theorem positive_of_schur_constraint (r : ℕ → ℝ) (hs : r =o[atTop] inverseDegreeCube K)
    (hr : GaussianSampleGood (fun d (v : Fin (polynomialWitness.sampleMinus d) → Fin d → ℝ) =>
      QFBound (verticalSchurConstraint v (polynomialWitness.aspectMinus d)
        (horizontalSource polynomialWitness.primalCoefficients d)) (r d)))
    (m : ℕ → ℕ) (hm : ∀ᶠ d : ℕ in atTop, m d ≤ d^2/4-polynomialWindowConstant * d ^ (2 - polynomialWindowExponent)) :
    Tendsto (fun d => fitProb d (m d)) atTop (𝓝 1) :=
  positive_of_vertical_estimate (verticalComparisonOfSchurConstraint _ polynomialWitness.endpointPrimalAdmissible
    (polynomialWitness.eventually_primal_coefficients.mono fun _ h => h.1)
    (polynomialWitness.eventually_primal_variance.mono fun _ h => h.2) r hs hr) m hm

theorem negative_of_schur_constraint (r : ℕ → ℝ) (hs : r =o[atTop] inverseDegreeCube K)
    (hr : GaussianSampleGood (fun d (v : Fin (polynomialWitness.samplePlus d) → Fin d → ℝ) =>
      QFBound (verticalSchurConstraint v (polynomialWitness.aspectPlus d)
        (horizontalSource polynomialWitness.dualCoefficients d)) (r d)))
    (m : ℕ → ℕ) (hm : ∀ᶠ d : ℕ in atTop, d^2/4+polynomialWindowConstant * d ^ (2 - polynomialWindowExponent) ≤ m d) :
    Tendsto (fun d => fitProb d (m d)) atTop (𝓝 0) :=
  negative_of_vertical_estimate (verticalComparisonOfSchurConstraint _ polynomialWitness.endpointDualAdmissible
    (polynomialWitness.eventually_dual_coefficients.mono fun _ h => h.1)
    (polynomialWitness.eventually_dual_variance.mono fun _ h => h.2) r hs hr) m hm

end EllipsoidFitting.Quantitative.polynomialWitness

end

/-! ## `projection` -/

section

/-! # Comparison with the genuine orthogonal projection of the leading diagonal -/

open Filter Topology MeasureTheory Matrix Polynomial Asymptotics
open scoped BigOperators Classical
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof CompressedLiftGram
  PolynomialDiagonal NonrootSourceSurrogate ProjectedIdentityRotation GramRankOne
local notation "K" => polynomialDegree

private noncomputable def tfMap (d : ℕ) : Mat d →ₗ[ℝ] Mat d where
  toFun := verticalTraceFreePart
  map_add' X Y := by simp only [verticalTraceFreePart,Matrix.trace_add,add_div,add_smul];abel
  map_smul' a X := by simp only [verticalTraceFreePart,Matrix.trace_smul,smul_eq_mul,
    smul_sub,smul_smul,mul_div_assoc,RingHom.id_apply]

theorem schur_add_projected_diagonal {d m : ℕ} (hd : 0< d) (v : Fin m → Fin d → ℝ) {γ : ℝ} (hu : γ<1)
    (H : FramedCombination) :
    let a := (1-γ)⁻¹
    let p := verticalDiagonalPolynomial (d:=d) γ
    let u := directTrialPin H γ v
    let q := trialCoordinates v γ p (directSourceWeight H p v)
    verticalSchurConstraint v γ H + a • verticalTraceFreePart (projPerp v (diagonal u)) =
      -(verticalPolynomialDiagonalRemainder v γ H - verticalDiagonalTrialRemainder v γ H) -
        verticalFeedbackTerm v γ H -
        a • verticalTraceFreePart (trialSchurResponse v p q - (1-γ) • trialSchurResponse v p u) := by
  intro a p u q
  have ht : tfMap d (verticalSchurConstraint v γ H)=verticalSchurConstraint v γ H := by
    change verticalTraceFreePart _=_
    simp only [verticalTraceFreePart,schur_constraint_trace hd,zero_div,zero_smul,sub_zero]
  have hI : traceFreeIdentity v=tfMap d (projPerp v (1:Mat d)) := rfl
  unfold verticalPolynomialDiagonalRemainder verticalDiagonalTrialRemainder verticalDiagonalTrial verticalFeedbackTerm
  rw [projectedOffdiagPolynomialDiagonal_eq_traceFree,traceFreeDiagonalLift_eq_diagonal_transpose]
  simp only [trialResponse,←show (tfMap d : Mat d → Mat d)=verticalTraceFreePart from rfl]
  rw [←ht,hI]
  simp only [map_add,map_sub,map_smul,sourceScalar_apply,sub_smul,smul_add,smul_sub,smul_smul,
    verticalSchurConstraint,trialSchurResponse,trialWeights,u,p,q,directTrialPin,directSourceWeight,
    map_sub,map_smul,smul_sub,smul_smul,a]
  match_scalars <;> field_simp [(sub_pos.mpr hu).ne'] <;> ring

theorem schur_add_projected_probability {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) (hc : ∀ᶠ d in atTop,c d 1=0)
    (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let γ := aspect d (m d)
      let H := horizontalSource c d
      QFBound (verticalSchurConstraint v γ H+(1-γ)⁻¹ • verticalTraceFreePart (projPerp v (diagonal (directTrialPin H γ v))))
        (verticalDiagonalTrialRadius d+verticalFeedbackRadius d+8*schurKernelStepRadius d)) := by
  have ht : GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
    QFBound (verticalPolynomialDiagonalRemainder v (aspect d (m d)) (horizontalSource c d) -
      verticalDiagonalTrialRemainder v (aspect d (m d)) (horizontalSource c d)) (verticalDiagonalTrialRadius d)) :=
    vertical_diagonal_trial_probability c ha hc hv
  apply ((ht.and (vertical_feedback_probability c ha hc hv)).and (schur_kernel_step_probability c ha hc hv)).mono
  filter_upwards [ha.aspect_range,eventually_ge_atTop (1:ℕ)] with d hg hd v h
  let γ := aspect d (m d)
  have hu : γ<1 := by dsimp only [γ];linarith only [hg.2]
  dsimp only
  rw [schur_add_projected_diagonal hd v hu]
  have ha' : |(1-γ)⁻¹|≤4 := by
    rw [abs_of_pos (inv_pos.mpr (sub_pos.mpr hu))]
    apply (inv_le_comm₀ (sub_pos.mpr hu) (by norm_num : (0:ℝ)<4)).mpr
    dsimp only [γ];linarith only [hg.2]
  apply ((h.1.1.neg.sub h.1.2).sub ((verticalTraceFreePart_qf hd h.2).smul ((1-γ)⁻¹))).mono
  have hb := mul_le_mul_of_nonneg_right ha' (show 0≤2*schurKernelStepRadius d by unfold schurKernelStepRadius;positivity)
  linarith only [hb]

end EllipsoidFitting.Quantitative.polynomialWitness

end
