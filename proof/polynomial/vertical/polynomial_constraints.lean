import graph.polynomial.vertical.schur_grid_projection
import proof.seed.tracefree_lift
import proof.polynomial.vertical.derivative.probability
import proof.polynomial.vertical.deleted.repeat
import proof.polynomial.vertical.scalar.endpoint

/-!
# Polynomial constraints

This module collects the following parts, each in its own section:

- `haar_transfer`: Transferring the conditional Haar event to the original Gaussian sample
- `polynomial_constraints`: Polynomial slack from the two remaining finite graph fields
-/

/-! ## `haar_transfer` -/

section

/-! # Transferring the conditional Haar event to the original Gaussian sample -/
open Matrix MeasureTheory
open scoped BigOperators Classical ENNReal Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.SchurRotation
open ProjectedIdentityRotation OriginalEstimatesProof
variable {d m : ℕ}

theorem qfBound_conjugate_iff (U : Rotation d) (A : Mat d) (r : ℝ) :
    QFBound (conjugate U A) r ↔ QFBound A r := by
  have f (V : Rotation d) (B : Mat d) (h : QFBound B r) : QFBound (conjugate V B) r := by
    refine ⟨?_,?_⟩
    · change (conjugate V B)ᵀ=conjugate V B
      rw [conjugate_transpose,h.1.eq]
    · intro x
      obtain ⟨z,hz⟩ := (pointRotationMeasurableEquiv V).surjective x
      change rotatePoint V z=x at hz
      rw [←hz,conjugate_mulVec_rotatePoint,rotatePoint_dotProduct,rotatePoint_dotProduct]
      exact h.2 z
  refine ⟨fun h=>?_,f U A⟩
  have hh := f U⁻¹ _ h
  rw [conjugate_comp,inv_mul_cancel] at hh
  simpa [conjugate] using hh

private theorem measurable_qf_proj (X : Mat d) (R : ℝ) : MeasurableSet {v : Fin m→ Fin d→ℝ | QFBound (projPerp v X) R} := by
  apply RemainingScaffold.measurableSet_qfBound
  intro i j
  simp only [projPerp_apply, Matrix.sub_apply, projS_apply, liftMap_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, constraintMap_apply, Matrix.mulVec, dotProduct]
  apply Measurable.fun_sub measurable_const
  apply Finset.measurable_fun_sum
  intro k _
  apply Measurable.fun_mul _ (by fun_prop)
  apply Finset.measurable_fun_sum
  intro l _
  apply (measurable_gramMatrix_inv_entry d m k l).fun_mul
  fun_prop

theorem original_subsets_failure_of_rotated {R : ℝ} {e : ENNReal}
    (hrot : ∀v : Fin m→ Fin d→ℝ, IsUnit (gramMatrix v).det → QFBound (projPerp v (1:Mat d)) 64 →
      haarRotation d {U | ¬∀S : Finset (Fin d),QFBound (projPerp v (conjugate U (subsetProjection S))) R} ≤ e) :
    gaussianSample d m {v | IsUnit (gramMatrix v).det ∧ QFBound (projPerp v (1:Mat d)) 64 ∧
      ¬∀S : Finset (Fin d),QFBound (projPerp v (subsetProjection S)) R} ≤ e := by
  let Ω := Fin m→ Fin d→ℝ
  let η := haarRotation d
  let μ := gaussianSample d m
  let B : Set Ω := {v | IsUnit (gramMatrix v).det ∧ QFBound (projPerp v (1:Mat d)) 64 ∧
    ¬∀S : Finset (Fin d),QFBound (projPerp v (subsetProjection S)) R}
  have hG : MeasurableSet {v : Ω | IsUnit (gramMatrix v).det} := by
    simp only [isUnit_iff_ne_zero]
    exact (measurableSet_eq_fun (continuous_gramMatrix d m).matrix_det.measurable measurable_const).compl
  have hB : MeasurableSet B := by
    simp only [B, Set.setOf_and]
    apply hG.inter
    apply (measurable_qf_proj 1 64).inter
    rw [← Set.compl_setOf]
    apply MeasurableSet.compl
    change MeasurableSet {v : Fin m→ Fin d→ℝ | ∀S : Finset (Fin d),QFBound (projPerp v (subsetProjection S)) R}
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter (fun S=>measurable_qf_proj (m:=m) (subsetProjection S) R)
  let act (p : Ω × Rotation d) := rotateSample p.2⁻¹ p.1
  have hm : Measurable act := by
    apply Continuous.measurable
    change Continuous (fun p : (Fin m→ Fin d→ℝ) × Rotation d=>rotateSample p.2⁻¹ p.1)
    apply continuous_pi;intro r;apply continuous_pi;intro i
    change Continuous (fun p : (Fin m→ Fin d→ℝ) × Rotation d => ∑j,((p.2⁻¹:Rotation d):Mat d) i j*p.1 r j)
    apply continuous_finsetSum _
    intro j _
    have hu : Continuous (fun p : (Fin m→ Fin d→ℝ) × Rotation d=>((p.2⁻¹:Rotation d):Mat d)) := continuous_subtype_val.comp continuous_snd.inv
    exact ((continuous_apply_apply i j).comp hu).mul ((continuous_apply j).comp ((continuous_apply r).comp continuous_fst))
  let D := act ⁻¹' B
  have hD : MeasurableSet D := hm hB
  have hprod : μ.prod η D=μ B := by
    rw [Measure.prod_apply_symm hD]
    have hh (U : Rotation d) : μ ((fun x=>(x,U)) ⁻¹' D)=μ B :=
      (gaussianSample_measurePreserving_rotate U⁻¹).measure_preimage hB.nullMeasurableSet
    change (∫⁻U : Rotation d, μ ((fun x=>(x,U)) ⁻¹' D) ∂η)=μ B
    simp_rw [hh]
    simp [η]
  change μ B≤ e
  rw [←hprod,Measure.prod_apply hD]
  suffices hle : ∀v : Ω,η (Prod.mk v ⁻¹' D)≤ e by
    exact (lintegral_mono hle).trans_eq (by simp [μ])
  intro v
  have hgate (U : Rotation d) (h : (v,U)∈D) :
      IsUnit (gramMatrix v).det ∧ QFBound (projPerp v (1:Mat d)) 64 ∧
        ¬∀S : Finset (Fin d),QFBound (projPerp v (conjugate U (subsetProjection S))) R := by
    change IsUnit (gramMatrix (rotateSample U⁻¹ v)).det ∧ QFBound (projPerp (rotateSample U⁻¹ v) 1) 64 ∧
      ¬∀S : Finset (Fin d),QFBound (projPerp (rotateSample U⁻¹ v) (subsetProjection S)) R at h
    rw [gramMatrix_rotate,projectedIdentity_rotate,qfBound_conjugate_iff] at h
    refine ⟨h.1,h.2.1,fun hc=>h.2.2 (fun S=>?_)⟩
    have he : conjugate U⁻¹ (conjugate U (subsetProjection S))=subsetProjection S := by
      rw [conjugate_comp,inv_mul_cancel];simp [conjugate]
    rw [←he,projPerp_rotate,qfBound_conjugate_iff]
    exact hc S
  by_cases hg : IsUnit (gramMatrix v).det ∧ QFBound (projPerp v (1:Mat d)) 64
  · exact (measure_mono (fun U hU=>(hgate U hU).2.2)).trans (hrot v hg.1 hg.2)
  · have h0 : Prod.mk v ⁻¹' D ⊆ ∅ := fun U hU=>False.elim (hg ⟨(hgate U hU).1,(hgate U hU).2.1⟩)
    exact (measure_mono (μ:=η) h0).trans (by simp)

theorem original_subsets_failure_le (hd : 0< d) :
    gaussianSample d m {v | IsUnit (gramMatrix v).det ∧ QFBound (projPerp v (1:Mat d)) 64 ∧
      ¬∀S : Finset (Fin d),QFBound (projPerp v (subsetProjection S)) (8*haarGridRadius d)} ≤
      ENNReal.ofReal (2*Real.exp (-(d:ℝ))) :=
  original_subsets_failure_of_rotated (fun v hG hI=>rotated_subsets_failure_le hd v hG hI)

end EllipsoidFitting.Graph.SchurRotation

end

/-! ## `polynomial_constraints` -/

section

/-! # Polynomial slack from the two remaining finite graph fields -/
open Filter Topology MeasureTheory Matrix Polynomial Asymptotics
open scoped BigOperators Classical
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof VerticalLongNormalOccupied
  RemainingScaffold.VerticalLong.SingleHitDefect MPInsertion.GaussianIBP CompressedLiftGram
  PolynomialDiagonal ProjectedIdentityRotation
local notation "K" => polynomialDegree
local notation "T" => (fun d : ℕ => ⌈1280*Real.log (d:ℝ)⌉₊)

theorem leading_sub_polynomial_probability {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) (hc : ∀ᶠ d in atTop,c d 1=0)
    (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1)
    (hz : DeletedCoordinateEstimate m c) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) => QFBound
      (verticalLeadingConstraintRemainder v (aspect d (m d)) (horizontalSource c d) -
        verticalPolynomialConstraint v (aspect d (m d)) (horizontalSource c d))
      (80064*finiteForcingRadius d+8*(4*(d:ℝ)^(-(1/12):ℝ))+8*schurKernelStepRadius d+(directScalarRadius d+scalarMeanErrorRadius d))) := by
  apply ((((((leading_receiver_probability c ha hc hv).and (deleted_polynomial_probability c ha hc hv hz)).and
    (deleted_zeroth_probability c ha hc hv)).and (trial_diagonal_sub_restored_probability (horizontalSource c) ha)).and
    (schur_kernel_step_probability c ha hc hv)).and (propagated_scalar_probability c ha hc hv)).mono
  filter_upwards [eventually_ge_atTop (1:ℕ),ha.aspect_range] with d hd hg v h
  rw [leading_sub_polynomial]
  let γ := aspect d (m d)
  have hp : 0<1-γ := by dsimp only [γ];linarith only [hg.2]
  have hγ : |(1-γ)⁻¹|≤4 := by
    rw [abs_of_pos (inv_pos.mpr hp)]
    apply (inv_le_comm₀ hp (by norm_num : (0:ℝ)<4)).mpr
    dsimp only [γ];linarith only [hg.2]
  have hR : 0≤ finiteForcingRadius d := by unfold finiteForcingRadius;positivity
  have hd1 : 1≤(d:ℝ) := by exact_mod_cast hd
  have h₂ := div_le_self (by norm_num : (0:ℝ)≤6) hd1
  have hQ := (((h.1.1.1.1.1.sub (h.1.1.1.1.2.smul ((1-γ)⁻¹))).sub (h.1.1.1.2.smul ((1-γ)⁻¹))).add
    (h.1.1.2.smul ((1-γ)⁻¹))).add (h.1.2.smul ((1-γ)⁻¹))
  apply ((verticalTraceFreePart_qf hd hQ).sub h.2).mono
  have hB := mul_le_mul hγ (mul_le_mul_of_nonneg_right h₂ hR)
    (mul_nonneg (div_nonneg (by norm_num) (Nat.cast_nonneg _)) hR) (by norm_num)
  have hC := mul_le_mul_of_nonneg_right hγ (by positivity : 0≤4*(d:ℝ)^(-(1/12):ℝ))
  have hZ := mul_le_mul_of_nonneg_right hγ (mul_nonneg (by norm_num : (0:ℝ)≤2) hR)
  have hS := mul_le_mul_of_nonneg_right hγ (show 0 ≤ schurKernelStepRadius d by unfold schurKernelStepRadius; positivity)
  linarith only [hB,hC,hZ,hS]

noncomputable def verticalComparisonOfPolynomialConstraint {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) (hc : ∀ᶠ d in atTop,c d 1=0)
    (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1)
    (hz : DeletedCoordinateEstimate m c)
    (r : ℕ → ℝ) (hs : r =o[atTop] inverseDegreeCube K)
    (hr : GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      QFBound (verticalPolynomialConstraint v (aspect d (m d)) (horizontalSource c d)) (r d))) :
    VerticalComparison m c := by
  apply verticalComparisonOfLeadingConstraints c ha hc hv
    (fun d => 80064*finiteForcingRadius d+8*(4*(d:ℝ)^(-(1/12):ℝ))+8*schurKernelStepRadius d+(directScalarRadius d+scalarMeanErrorRadius d)+r d)
    (((((finiteForcingRadius_small.const_mul_left 80064).add (restored_diagonal_radius_small.const_mul_left 8)).add (schurKernelStepRadius_small.const_mul_left 8)).add (directScalarRadius_small.add scalarMeanErrorRadius_small)).add hs)
  apply ((leading_sub_polynomial_probability c ha hc hv hz).and hr).mono
  exact .of_forall fun _ _ h => by simpa only [sub_add_cancel] using h.1.add h.2

theorem positive_of_polynomial_constraint (r : ℕ → ℝ) (hs : r =o[atTop] inverseDegreeCube K)
    (hr : GaussianSampleGood (fun d (v : Fin (polynomialWitness.sampleMinus d) → Fin d → ℝ) =>
      QFBound (verticalPolynomialConstraint v (polynomialWitness.aspectMinus d)
        (horizontalSource polynomialWitness.primalCoefficients d)) (r d)))
    (m : ℕ → ℕ) (hm : ∀ᶠ d : ℕ in atTop, m d ≤ d^2/4-polynomialWindowConstant * d ^ (2 - polynomialWindowExponent)) :
    Tendsto (fun d => fitProb d (m d)) atTop (𝓝 1) :=
  positive_of_vertical_estimate (verticalComparisonOfPolynomialConstraint _ polynomialWitness.endpointPrimalAdmissible
    (polynomialWitness.eventually_primal_coefficients.mono fun _ h => h.1)
    (polynomialWitness.eventually_primal_variance.mono fun _ h => h.2) deleted_coordinates_at_calibrated_samples.1 r hs hr) m hm

theorem negative_of_polynomial_constraint (r : ℕ → ℝ) (hs : r =o[atTop] inverseDegreeCube K)
    (hr : GaussianSampleGood (fun d (v : Fin (polynomialWitness.samplePlus d) → Fin d → ℝ) =>
      QFBound (verticalPolynomialConstraint v (polynomialWitness.aspectPlus d)
        (horizontalSource polynomialWitness.dualCoefficients d)) (r d)))
    (m : ℕ → ℕ) (hm : ∀ᶠ d : ℕ in atTop, d^2/4+polynomialWindowConstant * d ^ (2 - polynomialWindowExponent) ≤ m d) :
    Tendsto (fun d => fitProb d (m d)) atTop (𝓝 0) :=
  negative_of_vertical_estimate (verticalComparisonOfPolynomialConstraint _ polynomialWitness.endpointDualAdmissible
    (polynomialWitness.eventually_dual_coefficients.mono fun _ h => h.1)
    (polynomialWitness.eventually_dual_variance.mono fun _ h => h.2) deleted_coordinates_at_calibrated_samples.2 r hs hr) m hm

end EllipsoidFitting.Quantitative.polynomialWitness

end
