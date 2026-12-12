import proof.polynomial.vertical.shared
import proof.polynomial.vertical.coordinate_receiver
import proof.polynomial.vertical.derivative.leading
import proof.vertical.long_single_ward
import proof.polynomial.vertical.feedback
import proof.polynomial.vertical.created.witness
import proof.polynomial.vertical.column.response
import proof.polynomial.vertical.scalar.mean

/-!
# Propagated constraints

This module collects the following parts, each in its own section:

- `kernel`: The remaining initial and kernel terms of the polynomial vertical estimate
- `average_receiver`: The common-sample vertical receiver with the constant sample vector
- `constraints`: The remaining sample-space and diagonal terms
- `restored_constraints`: The remaining vertical constraint with its restored-column diagonal
- `propagated_constraints`: The restored diagonal and propagated scalar in the vertical constraint
-/

/-! ## `kernel` -/

section

/-! # The remaining initial and kernel terms of the polynomial vertical estimate -/

open Filter Topology MeasureTheory Matrix Asymptotics
open scoped BigOperators Classical
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof HorizontalSpaceSupport
  VerticalLongNormalOccupied RemainingScaffold.VerticalLong RemainingScaffold.VerticalLong.SingleHitDefect
  MPInsertion.GaussianIBP CompressedLiftGram

local notation "K" => polynomialDegree
local notation "T" => (fun d : ℕ => ⌈1280*Real.log (d:ℝ)⌉₊)

/-- The initial derivative and root responses, the signed single-coordinate
source projected onto the constraint kernel, and their common-sample diagonal. -/
noncomputable def verticalKernelRemainder {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (H : FramedCombination) : Mat d :=
  verticalTraceFreePart (sourceDerivativeInitialRawResponse H v γ (T d) +
    rootSingleCombinedRawResponse H v γ (T d) + (1/(1-γ)) • principalSignedCreatedKernel H v (T d) -
    (1-γ)⁻¹ • verticalDiagonalTrial v γ H)

theorem shared_sub_kernel_eq {d m : ℕ} (v : Fin m → Fin d → ℝ) {γ : ℝ} (hγ : γ ≠ 1)
    (hG : IsUnit (offdiagGram v).det) (H : FramedCombination) (hH : H∈horizontalSpace) :
    verticalSharedRemainder v γ H-verticalKernelRemainder v γ H =
      verticalTraceFreePart (principalImageResponse H v γ (T d)+principalKernelEndpoint H v γ (T d)+
        centeredFiniteDefectResponse H v γ (T d)) := by
  have hg := horizontalSpace_support hH
  have he := single_sub_two_leading_eq_principal_created_add_defect H
    (fun τ hτ => InitialWrapHermite.degreeFourRows_of_horizontalShape (hg τ hτ))
    (fun τ hτ => InitialRootedWick.horizontal_source_regularColumns (hg τ hτ)) v γ (T d)
  rw [principalCreatedResponse_eq_kernel_add_image H v hG,
    principalKernelResponse_eq_signedCreatedKernel_add_endpoint H v hγ] at he
  unfold verticalSharedRemainder verticalKernelRemainder
  rw [←verticalTraceFreePart_sub]
  congr 1
  linear_combination (norm := module) he

theorem shared_sub_kernel_probability {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (hc : ∀ᶠ d in atTop, c d 1=0)
    (hv : ∀ᶠ d in atTop, leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)) ≤ 1) :
    Tendsto (fun d => gaussianSample d (m d) {v | ¬QFBound (verticalSharedRemainder v (aspect d (m d)) (horizontalSource c d) -
      verticalKernelRemainder v (aspect d (m d)) (horizontalSource c d)) (6*finiteForcingRadius d)}) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (single_image_defect_probability c ha hc hv)
    (.of_forall fun _ => zero_le)
  filter_upwards [hc,ha.aspect_range,eventually_ge_atTop (1:ℕ)] with d h1 hg hd
  apply measure_mono
  intro v hh ⟨hG,hi,he,hf⟩
  have hH : horizontalSource c d ∈ horizontalSpace :=
    properHorizontalPolynomial_mem_horizontalSpace _ _ _ (retained_support_proper _ _ _ _ h1)
  apply hh
  rw [shared_sub_kernel_eq v (by linarith only [hg.2]) hG _ hH]
  exact (verticalTraceFreePart_qf hd ((hi.add he).add hf)).mono (by linarith)

noncomputable def verticalComparisonOfKernel {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (hc : ∀ᶠ d in atTop, c d 1=0)
    (hv : ∀ᶠ d in atTop, leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)) ≤ 1)
    (r : ℕ → ℝ) (hs : r =o[atTop] inverseDegreeCube K)
    (hr : Tendsto (fun d => gaussianSample d (m d) {v | ¬QFBound
      (verticalKernelRemainder v (aspect d (m d)) (horizontalSource c d)) (r d)}) atTop (𝓝 0)) :
    VerticalComparison m c := by
  apply verticalComparisonOfShared c ha hc hv (fun d => 6*finiteForcingRadius d+r d)
    ((finiteForcingRadius_small.const_mul_left 6).add hs)
  apply failure_tendsto_zero_of_le_add (shared_sub_kernel_probability c ha hc hv) hr
  apply Eventually.of_forall
  intro d
  apply (measure_mono _).trans (measure_union_le _ _)
  intro v h
  by_cases hp : QFBound (verticalSharedRemainder v (aspect d (m d)) (horizontalSource c d) -
      verticalKernelRemainder v (aspect d (m d)) (horizontalSource c d)) (6*finiteForcingRadius d)
  · exact Or.inr fun hk => h (by simpa only [sub_add_cancel] using hp.add hk)
  · exact Or.inl hp

/-- The common-sample remainder after removing the complete newest-root response
and taking the true Gram inverse on the initial derivative. -/
noncomputable def verticalReceiverRemainder {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (H : FramedCombination) : Mat d :=
  verticalTraceFreePart (derivativeInverseReceiver H v+
    (1/(1-γ)) • principalSignedCreatedKernel H v (T d)-
    (1-γ)⁻¹ • verticalDiagonalTrial v γ H)

private theorem kernel_sub_receiver {d m : ℕ} (v : Fin m → Fin d → ℝ) (γ : ℝ)
    (H : FramedCombination) :
    verticalKernelRemainder v γ H-verticalReceiverRemainder v γ H =
      verticalTraceFreePart ((sourceDerivativeInitialRawResponse H v γ (T d)-derivativeInverseReceiver H v)+
        rootSingleCombinedRawResponse H v γ (T d)) := by
  unfold verticalKernelRemainder verticalReceiverRemainder
  rw [←verticalTraceFreePart_sub]
  congr 1
  abel

theorem kernel_sub_receiver_probability {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (hc : ∀ᶠ d in atTop, c d 1=0)
    (hv : ∀ᶠ d in atTop, leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)) ≤ 1) :
    Tendsto (fun d => gaussianSample d (m d) {v | ¬QFBound
      (verticalKernelRemainder v (aspect d (m d)) (horizontalSource c d) -
        verticalReceiverRemainder v (aspect d (m d)) (horizontalSource c d))
      (2*(2/(d:ℝ)^9+2*finiteForcingRadius d))}) atTop (𝓝 0) := by
  apply failure_tendsto_zero_of_le_add (derivative_inverse_probability c ha hc hv) (root_forcing_probability c ha hc hv)
  filter_upwards [eventually_ge_atTop (1:ℕ)] with d hd
  apply (measure_mono _).trans (measure_union_le _ _)
  intro v hbad
  by_cases h : QFBound (sourceDerivativeInitialRawResponse (horizontalSource c d) v (aspect d (m d)) (T d)-
    derivativeInverseReceiver (horizontalSource c d) v) (2/(d:ℝ)^9)
  · refine Or.inr fun hr => hbad ?_
    rw [kernel_sub_receiver]
    exact verticalTraceFreePart_qf hd (h.add hr)
  · exact Or.inl h

/-- A bound on the true derivative receiver, projected created source and
sample diagonal together suffices for the polynomial threshold. -/
noncomputable def verticalComparisonOfReceiver {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (hc : ∀ᶠ d in atTop, c d 1=0)
    (hv : ∀ᶠ d in atTop, leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)) ≤ 1)
    (r : ℕ → ℝ) (hs : r =o[atTop] inverseDegreeCube K)
    (hr : Tendsto (fun d => gaussianSample d (m d) {v | ¬QFBound
      (verticalReceiverRemainder v (aspect d (m d)) (horizontalSource c d)) (r d)}) atTop (𝓝 0)) :
    VerticalComparison m c := by
  have hcut : (fun d : ℕ => 2/(d:ℝ)^9) =o[atTop] inverseDegreeCube K := by
    simpa only [pow_zero,Real.rpow_ofNat,mul_one_div] using
      (polynomialDegree.pow_div_dimension 0 (t:=9) (by norm_num)).const_mul_left (2:ℝ)
  apply verticalComparisonOfKernel c ha hc hv (fun d => 2*(2/(d:ℝ)^9+2*finiteForcingRadius d)+r d)
    (((hcut.add (finiteForcingRadius_small.const_mul_left 2)).const_mul_left 2).add hs)
  apply failure_tendsto_zero_of_le_add (kernel_sub_receiver_probability c ha hc hv) hr
  apply Eventually.of_forall
  intro d
  apply (measure_mono _).trans (measure_union_le _ _)
  intro v h
  by_cases hp : QFBound (verticalKernelRemainder v (aspect d (m d)) (horizontalSource c d) -
      verticalReceiverRemainder v (aspect d (m d)) (horizontalSource c d)) (2*(2/(d:ℝ)^9+2*finiteForcingRadius d))
  · exact Or.inr fun hk => h (by simpa only [sub_add_cancel] using hp.add hk)
  · exact Or.inl hp

end EllipsoidFitting.Quantitative.polynomialWitness

end

/-! ## `average_receiver` -/

section

/-! # The common-sample vertical receiver with the constant sample vector -/

open Filter Topology MeasureTheory Matrix Asymptotics Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof CompressedLiftGram
  GramRankOne PolynomialDiagonal ProjectedIdentityRotation NonrootSourceSurrogate
  RemainingScaffold.VerticalLong.SingleHitDefect

local notation "K" => polynomialDegree
local notation "T" => (fun d : ℕ => ⌈1280*Real.log (d:ℝ)⌉₊)

/-- The constant sample vector replaces the sample norms and the scalar feedback. -/
noncomputable def verticalAverageTrial {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (H : FramedCombination) : Mat d :=
  let p := verticalDiagonalPolynomial (d:=d) γ
  let w := aeval (offdiagGram v) p *ᵥ constraintMap v (evaluateFramed v H)
  diagonal (trialCoordinates v γ p w) - offdiagLift v (trialWeights v γ p w) +
    (((1 : Fin m → ℝ) ⬝ᵥ w)/(d:ℝ)) • projPerp v (1 : Mat d)

noncomputable def verticalAverageReceiverRemainder {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (H : FramedCombination) : Mat d :=
  verticalTraceFreePart (derivativeInverseReceiver H v + (1/(1-γ)) • principalSignedCreatedKernel H v (T d) -
    (1-γ)⁻¹ • verticalAverageTrial v γ H)

private theorem traceFreePart_smul {d : ℕ} (a : ℝ) (X : Mat d) :
    verticalTraceFreePart (a • X) = a • verticalTraceFreePart X := by
  simp only [verticalTraceFreePart,Matrix.trace_smul,smul_eq_mul,smul_sub,smul_smul,mul_div_assoc]

theorem receiver_sub_average_receiver {d m : ℕ} (v : Fin m → Fin d → ℝ) (γ : ℝ) (H : FramedCombination) :
    verticalReceiverRemainder v γ H-verticalAverageReceiverRemainder v γ H =
      verticalFeedbackTerm v γ H-verticalRadialTerm v γ H := by
  unfold verticalReceiverRemainder verticalAverageReceiverRemainder
  rw [←verticalTraceFreePart_sub]
  unfold verticalAverageTrial verticalDiagonalTrial trialResponse verticalFeedbackTerm verticalRadialTerm
  let p := verticalDiagonalPolynomial (d:=d) γ
  let w := aeval (offdiagGram v) p *ᵥ constraintMap v (evaluateFramed v H)
  let t := trialWeights v γ p w
  let a := (1-γ)⁻¹
  let s := sourceScalar v w
  let f := sourceScalar v t
  let c := ((1 : Fin m → ℝ) ⬝ᵥ w)/(d:ℝ)
  let A := derivativeInverseReceiver H v+(1/(1-γ)) • principalSignedCreatedKernel H v (T d)
  let B := diagonal (trialCoordinates v γ p w)-offdiagLift v t
  let Y := projPerp v (1 : Mat d)
  change verticalTraceFreePart ((A-a • (B+(s-f) • Y))-(A-a • (B+c • Y))) =
    (a*f) • verticalTraceFreePart Y-(a*(s-c)) • verticalTraceFreePart Y
  rw [show (A-a • (B+(s-f) • Y))-(A-a • (B+c • Y))=(a*f-a*(s-c)) • Y by module,
    traceFreePart_smul,sub_smul]

theorem receiver_sub_average_probability {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (hc : ∀ᶠ d in atTop, c d 1=0)
    (hv : ∀ᶠ d in atTop, leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)) ≤ 1) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) => QFBound
      (verticalReceiverRemainder v (aspect d (m d)) (horizontalSource c d)-
        verticalAverageReceiverRemainder v (aspect d (m d)) (horizontalSource c d))
      (verticalFeedbackRadius d+verticalRadialRadius d)) := by
  apply ((vertical_feedback_probability c ha hc hv).and (vertical_radial_probability c ha hc hv)).mono
  exact .of_forall fun d v h => by rw [receiver_sub_average_receiver];exact h.1.sub h.2

noncomputable def verticalComparisonOfAverageReceiver {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (hc : ∀ᶠ d in atTop, c d 1=0)
    (hv : ∀ᶠ d in atTop, leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)) ≤ 1)
    (r : ℕ → ℝ) (hs : r =o[atTop] inverseDegreeCube K)
    (hr : GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) => QFBound
      (verticalAverageReceiverRemainder v (aspect d (m d)) (horizontalSource c d)) (r d))) :
    VerticalComparison m c := by
  apply verticalComparisonOfReceiver c ha hc hv (fun d => verticalFeedbackRadius d+verticalRadialRadius d+r d)
    ((verticalFeedbackRadius_small.add verticalRadialRadius_small).add hs)
  apply ((receiver_sub_average_probability c ha hc hv).and hr).mono
  exact .of_forall fun d v h => by simpa only [sub_add_cancel] using h.1.add h.2

end EllipsoidFitting.Quantitative.polynomialWitness

end

/-! ## `constraints` -/

section

/-! # The remaining sample-space and diagonal terms

All weights here are computed from the original Gaussian sample. The full
unprojected signed single-coordinate field has already been estimated.
-/

open Filter Topology MeasureTheory Matrix Asymptotics Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof
  VerticalLongNormalOccupied RemainingScaffold.VerticalLong.SingleHitDefect
  MPInsertion.GaussianIBP CompressedLiftGram PolynomialDiagonal

local notation "K" => polynomialDegree
local notation "T" => (fun d : ℕ => ⌈1280*Real.log (d:ℝ)⌉₊)

/-- The true Gram receiver acts on the derivative and on the measurements
of the signed field. The Schur trial supplies a correction to its weights,
a diagonal matrix, and a multiple of the projected identity. -/
noncomputable def verticalConstraintRemainder {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (H : FramedCombination) : Mat d :=
  let a := (1-γ)⁻¹
  let G := offdiagGram v
  let p := verticalDiagonalPolynomial (d:=d) γ
  let w := aeval G p *ᵥ constraintMap v (evaluateFramed v H)
  let q := trialCoordinates v γ p w
  let t := trialWeights v γ p w
  let z := G⁻¹ *ᵥ (sourceDerivativeInitialCoordinates H v -
    a • constraintMap v (signedCreatedField H v (T d))) + a • t
  verticalTraceFreePart (offdiagLift v z -
    a • (diagonal q + (((1 : Fin m → ℝ) ⬝ᵥ w)/(d:ℝ)) • projPerp v (1 : Mat d)))

theorem average_sub_constraint {d m : ℕ} (v : Fin m → Fin d → ℝ) (γ : ℝ) (H : FramedCombination) :
    verticalAverageReceiverRemainder v γ H-verticalConstraintRemainder v γ H =
      verticalTraceFreePart ((1-γ)⁻¹ • signedCreatedField H v (T d)) := by
  unfold verticalAverageReceiverRemainder verticalConstraintRemainder verticalAverageTrial
  rw [←verticalTraceFreePart_sub]
  congr 1
  simp only [principalSignedCreatedKernel,signedCreatedField,LinearMap.sub_apply,LinearMap.id_apply,
    constraintImage_apply,derivativeInverseReceiver,Matrix.mulVec_sub,Matrix.mulVec_smul,map_add,map_sub,
    map_smul,one_div]
  module

theorem average_sub_constraint_probability {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (hc : ∀ᶠ d in atTop, c d 1=0)
    (hv : ∀ᶠ d in atTop, leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)) ≤ 1) :
    Tendsto (fun d => gaussianSample d (m d) {v | ¬QFBound
      (verticalAverageReceiverRemainder v (aspect d (m d)) (horizontalSource c d) -
        verticalConstraintRemainder v (aspect d (m d)) (horizontalSource c d))
      (8*finiteForcingRadius d)}) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (signed_created_probability c ha hc hv)
    (.of_forall fun _ => zero_le)
  filter_upwards [ha.aspect_range,eventually_ge_atTop (1:ℕ)] with d hg hd
  apply measure_mono
  intro v hbad h
  apply hbad
  rw [average_sub_constraint]
  let γ := aspect d (m d)
  have hab : |(1-γ)⁻¹| ≤ 4 := by
    have hp : 0<1-γ := by dsimp only [γ]; linarith only [hg.2]
    rw [abs_of_pos (inv_pos.mpr hp)]
    apply (inv_le_comm₀ hp (by norm_num : (0:ℝ)<4)).mpr
    dsimp only [γ]; linarith only [hg.2]
  apply (verticalTraceFreePart_qf hd (h.smul ((1-γ)⁻¹))).mono
  have hr : 0≤ finiteForcingRadius d := by unfold finiteForcingRadius; positivity
  nlinarith only [mul_le_mul_of_nonneg_right hab hr]

noncomputable def verticalComparisonOfConstraints {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (hc : ∀ᶠ d in atTop, c d 1=0)
    (hv : ∀ᶠ d in atTop, leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)) ≤ 1)
    (r : ℕ → ℝ) (hs : r =o[atTop] inverseDegreeCube K)
    (hr : Tendsto (fun d => gaussianSample d (m d) {v | ¬QFBound
      (verticalConstraintRemainder v (aspect d (m d)) (horizontalSource c d)) (r d)}) atTop (𝓝 0)) :
    VerticalComparison m c := by
  apply verticalComparisonOfAverageReceiver c ha hc hv (fun d => 8*finiteForcingRadius d+r d)
    ((finiteForcingRadius_small.const_mul_left 8).add hs)
  apply failure_tendsto_zero_of_le_add (average_sub_constraint_probability c ha hc hv) hr
  apply Eventually.of_forall
  intro d
  apply (measure_mono _).trans (measure_union_le _ _)
  intro v h
  by_cases hp : QFBound (verticalAverageReceiverRemainder v (aspect d (m d)) (horizontalSource c d) -
      verticalConstraintRemainder v (aspect d (m d)) (horizontalSource c d)) (8*finiteForcingRadius d)
  · exact Or.inr fun hk => h (by simpa only [sub_add_cancel] using hp.add hk)
  · exact Or.inl hp

end EllipsoidFitting.Quantitative.polynomialWitness

end

/-! ## `restored_constraints` -/

section

/-! # The remaining vertical constraint with its restored-column diagonal -/

open Filter Topology MeasureTheory Matrix Asymptotics Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof
  VerticalLongNormalOccupied RemainingScaffold.VerticalLong.SingleHitDefect
  MPInsertion.GaussianIBP CompressedLiftGram PolynomialDiagonal

local notation "K" => polynomialDegree
local notation "T" => (fun d : ℕ => ⌈1280*Real.log (d:ℝ)⌉₊)

/-- The diagonal tests changes in each sample weight upon restoring the tested
physical column. The off-diagonal lift uses the entire two-step Schur weight. -/
noncomputable def verticalRestoredConstraintRemainder {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (H : FramedCombination) : Mat d :=
  let a := (1-γ)⁻¹
  let G := offdiagGram v
  let p := verticalDiagonalPolynomial (d:=d) γ
  let w := directSourceWeight H p v
  let t := trialWeights v γ p w
  let z := G⁻¹ *ᵥ (sourceDerivativeInitialCoordinates H v -
    a • constraintMap v (signedCreatedField H v (T d))) + a • t
  verticalTraceFreePart (offdiagLift v z -
    a • (restoredTrialDiagonal v γ H + (((1 : Fin m → ℝ) ⬝ᵥ w)/(d:ℝ)) • projPerp v (1 : Mat d)))

theorem constraint_sub_restored_eq {d m : ℕ} (v : Fin m → Fin d → ℝ) (γ : ℝ) (H : FramedCombination) :
    let p := verticalDiagonalPolynomial (d:=d) γ
    verticalConstraintRemainder v γ H-verticalRestoredConstraintRemainder v γ H=
      verticalTraceFreePart ((-(1-γ)⁻¹) •
        (diagonal (trialCoordinates v γ p (directSourceWeight H p v))-restoredTrialDiagonal v γ H)) := by
  intro p
  unfold verticalConstraintRemainder verticalRestoredConstraintRemainder directSourceWeight
  rw [←verticalTraceFreePart_sub]
  congr 1
  dsimp only [p]
  module

theorem constraint_sub_restored_probability {m : ℕ → ℕ} (H : ℕ → FramedCombination)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) => QFBound
      (verticalConstraintRemainder v (aspect d (m d)) (H d)-verticalRestoredConstraintRemainder v (aspect d (m d)) (H d))
      (8*(4*(d:ℝ)^(-(1/12):ℝ)))) := by
  apply (trial_diagonal_sub_restored_probability H ha).mono
  filter_upwards [ha.aspect_range,eventually_ge_atTop (1:ℕ)] with d hg hd v h
  let γ := aspect d (m d)
  have hab : |-(1-γ)⁻¹|≤4 := by
    have hpos : 0<1-γ := by dsimp only [γ];linarith only [hg.2]
    rw [abs_neg,abs_of_pos (inv_pos.mpr hpos)]
    exact (inv_le_comm₀ hpos (by norm_num : (0:ℝ)<4)).mpr (by dsimp only [γ];linarith only [hg.2])
  have hnon : 0≤4*(d:ℝ)^(-(1/12):ℝ) := by positivity
  rw [constraint_sub_restored_eq]
  exact (verticalTraceFreePart_qf hd (h.smul (-(1-γ)⁻¹))).mono (by nlinarith only [mul_le_mul_of_nonneg_right hab hnon])

noncomputable def verticalComparisonOfRestoredConstraints {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (hc : ∀ᶠ d in atTop, c d 1=0)
    (hv : ∀ᶠ d in atTop, leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)) ≤ 1)
    (r : ℕ → ℝ) (hs : r =o[atTop] inverseDegreeCube K)
    (hr : GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) => QFBound
      (verticalRestoredConstraintRemainder v (aspect d (m d)) (horizontalSource c d)) (r d))) :
    VerticalComparison m c := by
  apply verticalComparisonOfConstraints c ha hc hv (fun d => 8*(4*(d:ℝ)^(-(1/12):ℝ))+r d)
    ((restored_diagonal_radius_small.const_mul_left 8).add hs)
  apply ((constraint_sub_restored_probability (horizontalSource c) ha).and hr).mono
  exact .of_forall fun d v h => by simpa only [sub_add_cancel] using h.1.add h.2

end EllipsoidFitting.Quantitative.polynomialWitness

end

/-! ## `propagated_constraints` -/

section

/-! # The restored diagonal and propagated scalar in the vertical constraint -/

open Filter Topology MeasureTheory Matrix Asymptotics Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof
  VerticalLongNormalOccupied RemainingScaffold.VerticalLong.SingleHitDefect
  MPInsertion.GaussianIBP CompressedLiftGram PolynomialDiagonal ProjectedIdentityRotation

local notation "K" => polynomialDegree
local notation "T" => (fun d : ℕ => ⌈1280*Real.log (d:ℝ)⌉₊)

noncomputable def verticalPropagatedConstraintRemainder {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (H : FramedCombination) : Mat d :=
  let a := (1-γ)⁻¹
  let G := offdiagGram v
  let p := verticalDiagonalPolynomial (d:=d) γ
  let w := directSourceWeight H p v
  let t := trialWeights v γ p w
  let z := G⁻¹ *ᵥ (sourceDerivativeInitialCoordinates H v -
    a • constraintMap v (signedCreatedField H v (T d))) + a • t
  verticalTraceFreePart (offdiagLift v z -
    a • (restoredTrialDiagonal v γ H + (propagatedCreationMean H v p) • projPerp v (1 : Mat d)))

theorem restored_sub_propagated_eq {d m : ℕ} (v : Fin m → Fin d → ℝ) (γ : ℝ) (H : FramedCombination) :
    let p := verticalDiagonalPolynomial (d:=d) γ
    verticalRestoredConstraintRemainder v γ H-verticalPropagatedConstraintRemainder v γ H=
      -(((1-γ)⁻¹*(sampleAverage (d:=d) (directSourceWeight H p v)-propagatedCreationMean H v p)) • traceFreeIdentity v) := by
  intro p
  unfold verticalRestoredConstraintRemainder verticalPropagatedConstraintRemainder
  rw [←verticalTraceFreePart_sub]
  let a := (1-γ)⁻¹
  let w := directSourceWeight H p v
  let z := (offdiagGram v)⁻¹ *ᵥ (sourceDerivativeInitialCoordinates H v - a • constraintMap v (signedCreatedField H v (T d))) + a • trialWeights v γ p w
  let D := restoredTrialDiagonal v γ H
  let Y := projPerp v (1 : Mat d)
  let c := sampleAverage (d:=d) w
  let s := propagatedCreationMean H v p
  rw [←neg_smul]
  change verticalTraceFreePart ((offdiagLift v z-a • (D+c • Y))-(offdiagLift v z-a • (D+s • Y)))= -(a*(c-s)) • verticalTraceFreePart Y
  rw [show (offdiagLift v z-a • (D+c • Y))-(offdiagLift v z-a • (D+s • Y))= (-(a*(c-s))) • Y by module]
  simp only [verticalTraceFreePart,Matrix.trace_smul,smul_eq_mul,smul_sub,smul_smul,mul_div_assoc]

theorem restored_sub_propagated_probability {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (hc : ∀ᶠ d in atTop, c d 1=0)
    (hv : ∀ᶠ d in atTop, leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)) ≤ 1) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) => QFBound
      (verticalRestoredConstraintRemainder v (aspect d (m d)) (horizontalSource c d)-
        verticalPropagatedConstraintRemainder v (aspect d (m d)) (horizontalSource c d)) (scalarMeanErrorRadius d)) := by
  apply (direct_mean_sub_propagated_probability c ha hc hv).mono
  exact .of_forall fun d v h => by rw [restored_sub_propagated_eq];exact h.neg

noncomputable def verticalComparisonOfPropagatedConstraints {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (hc : ∀ᶠ d in atTop, c d 1=0)
    (hv : ∀ᶠ d in atTop, leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)) ≤ 1)
    (r : ℕ → ℝ) (hs : r =o[atTop] inverseDegreeCube K)
    (hr : GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) => QFBound
      (verticalPropagatedConstraintRemainder v (aspect d (m d)) (horizontalSource c d)) (r d))) :
    VerticalComparison m c := by
  apply verticalComparisonOfRestoredConstraints c ha hc hv (fun d => scalarMeanErrorRadius d+r d)
    (scalarMeanErrorRadius_small.add hs)
  apply ((restored_sub_propagated_probability c ha hc hv).and hr).mono
  exact .of_forall fun d v h => by simpa only [sub_add_cancel] using h.1.add h.2

end EllipsoidFitting.Quantitative.polynomialWitness

end
