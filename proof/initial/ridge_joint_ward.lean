import proof.initial.ridge_receiver_moment
import graph.vertical.initial.boundary.gradient_moment
import proof.initial.ridge
import graph.vertical.fresh.boundary_eventual
import graph.vertical.physical.feature_moments
import graph.middle.tail_envelope

/-!
# Ridge joint ward

This module collects the following parts, each in its own section:

- `ridge_gradient_variance`
- `ridge_source_ward`
- `ridge_joint_ward`
-/

/-! ## `ridge_gradient_variance` -/

section

open Matrix MeasureTheory Filter
open scoped Classical BigOperators Matrix.Norms.L2Operator
set_option maxRecDepth 8192

namespace EllipsoidFitting.Graph.RemainingScaffold.Progress.InitialInsertion
open ProperRecursion OriginalEstimatesProof CompressedLiftGram VerticalLongNormalOccupied
  MPInsertion.GaussianIBP PhysicalReceiverMoments GaussianPolynomialEnergy OriginalEstimatesProof.CorePhysical
variable {d m Dv T : ℕ}

/-- Each row is averaged separately, with the physical probe fixed in that
row integral. This is not the unaveraged square function of the sample. -/
noncomputable def rowAveragedRidgeGradientQuadratic (H : FramedCombination)
    (v : Fin m→ Fin d→ℝ) (γ : ℝ) (z : Fin d→ℝ) : ℝ :=
  1/(d : ℝ)^3 * ∑r : Fin m,∑i : Fin d,
    ∫x : Fin d→ℝ, initialSourceBoundaryGradient H (Function.update v r x) r i^2 *
      conditionalRidgeReceiverEnergy v (ridgeLength d) r γ z x ∂gaussianPoint d

/-- A literal scalar bound for the separately row-averaged quadratic form. -/
noncomputable def initialRidgeGradientVarianceEnvelope (H : FramedCombination)
    (v : Fin m→ Fin d→ℝ) : ℝ :=
  (1280008*3072 : ℝ)/(d : ℝ)^7 * initialBoundaryGradientTotalTensorEnergy H v

theorem initialRidgeGradientVarianceEnvelope_nonneg (H : FramedCombination)
    (v : Fin m→ Fin d→ℝ) : 0 ≤ initialRidgeGradientVarianceEnvelope H v := by
  unfold initialRidgeGradientVarianceEnvelope initialBoundaryGradientTotalTensorEnergy
  apply mul_nonneg (by positivity)
  exact Finset.sum_nonneg (fun r _ => Finset.sum_nonneg
    (fun i _ => initialBoundaryGradientTensorEnergy_nonneg H v r i))

/-- Both the actual cubic source derivative and the actual finite ridge
receiver remain in each refreshed-row integral. -/
theorem eventually_rowAveragedRidgeGradientQuadratic_le :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (H : FramedCombination), H∈horizontalSpace →
      ∀ (v : Fin m→ Fin d→ℝ) (γ : ℝ) (z : Fin d→ℝ), 1/4≤γ → γ≤3/4 →
      (∀r : Fin m,∀i : Fin d,
        Integrable (fun x : Fin d→ℝ =>
          initialSourceBoundaryGradient H (Function.update v r x) r i^2 *
            conditionalRidgeReceiverEnergy v (ridgeLength d) r γ z x) (gaussianPoint d)) ∧
      rowAveragedRidgeGradientQuadratic H v γ z ≤
        initialRidgeGradientVarianceEnvelope H v*(z ⬝ᵥ z) := by
  filter_upwards [eventually_conditionalRidgeReceiverEnergy_weighted_control,
    eventually_ge_atTop (1 : ℕ)] with d hr hd m H hH v γ z hγ hγ1
  have hrow (r : Fin m) (i : Fin d) := hr m v r γ z hγ hγ1
    (fun x => initialSourceBoundaryGradient H (Function.update v r x) r i)
    (measurable_initialSourceBoundaryGradient_update H hH v r i).aestronglyMeasurable
    (integrable_initialSourceBoundaryGradient_update_fourth H hH v r i)
    (3072/(d : ℝ)^3*initialBoundaryGradientTensorEnergy H v r i)
    (mul_nonneg (by positivity) (initialBoundaryGradientTensorEnergy_nonneg H v r i))
    (integral_initialSourceBoundaryGradient_update_fourth_le H hH v r i)
  refine ⟨fun r i => (hrow r i).1,?_⟩
  unfold rowAveragedRidgeGradientQuadratic
  apply (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (fun r _ => Finset.sum_le_sum (fun i _ => (hrow r i).2)))
    (by positivity : 0≤1/(d : ℝ)^3)).trans_eq
  unfold initialRidgeGradientVarianceEnvelope initialBoundaryGradientTotalTensorEnergy
  simp only [←Finset.mul_sum,←Finset.sum_mul]
  have hdR : (d : ℝ)≠0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hdR]

theorem integrable_initialRidgeGradientVarianceEnvelope_pow
    (H : FramedCombination) (q : ℕ) :
    Integrable (fun v : Fin m→ Fin d→ℝ => initialRidgeGradientVarianceEnvelope H v^q)
      (gaussianSample d m) := by
  simpa only [initialRidgeGradientVarianceEnvelope,mul_pow] using
    (integrable_initialBoundaryGradientTotalTensorEnergy_pow (d:=d) (m:=m) H q).const_mul
      (((1280008*3072 : ℝ)/(d : ℝ)^7)^q)

private theorem variance_envelope_coefficient (δ K R : ℝ) (hδ : δ≠0) :
    (K/δ^7)^16*(δ^97*R^32)=K^16*R^32/δ^15 := by
  field_simp [hδ]

/-- This is a moment of the proved row-averaged envelope. It is not a
moment claim for the actual joint ridge field or its unaveraged square function. -/
theorem integral_initialRidgeGradientVarianceEnvelope_sixteen_le
    (hd : 0< d) (H : FramedCombination) (hH : H∈horizontalSpace)
    (hsize : ∀τ∈H.support,τ.toShape.vertexCount≤ Dv)
    {A γ : ℝ} (hA : 0≤ A) (hL1 : finiteCoefficientL1 H≤ A)
    (hγ : 0≤γ) (hγ1 : γ≤3/4) (hcal : (m : ℝ)/(d : ℝ)^2=γ/2)
    (hsmall : (2*(fixedWordCoreBase (32*(Dv+T+2)) : ℝ))/d≤1/2) :
    (∫v : Fin m→ Fin d→ℝ,initialRidgeGradientVarianceEnvelope H v^16 ∂gaussianSample d m) ≤
      (1280008*3072 : ℝ)^16*(4096*(Dv+1 : ℝ)^3*(A*4^Dv))^32/(d : ℝ)^15 := by
  have he (v : Fin m→ Fin d→ℝ) : initialRidgeGradientVarianceEnvelope H v^16=
      ((1280008*3072 : ℝ)/(d : ℝ)^7)^16 * initialBoundaryGradientTotalTensorEnergy H v^16 := by
    rw [initialRidgeGradientVarianceEnvelope,mul_pow]
  simp_rw [he]
  rw [integral_const_mul]
  apply (mul_le_mul_of_nonneg_left
    (integral_initialBoundaryGradientTotalTensorEnergy_sixteen_le hd H hH hsize
      hA hL1 hγ hγ1 hcal hsmall) (by positivity)).trans_eq
  exact variance_envelope_coefficient _ _ _ (Nat.cast_ne_zero.mpr hd.ne')

end EllipsoidFitting.Graph.RemainingScaffold.Progress.InitialInsertion

open Matrix MeasureTheory Filter
open scoped Classical BigOperators Matrix.Norms.L2Operator
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

namespace EllipsoidFitting.Graph.RemainingScaffold.Progress.InitialInsertion
open ProperRecursion OriginalEstimatesProof OriginalEstimatesProof.CorePhysical Quantitative CompressedLiftGram
  VerticalLongNormalOccupied MPInsertion.GaussianIBP MPInverse
  FreshBoundaryMetadata InitialRidgeMomentTransfer

private theorem variance_envelope_budget_scale (δ C K V W F : ℝ)
    (hδ : 0 < δ) (hV : 0 ≤ V) (hVW : V ≤ W) (hF : 0 ≤ F)
    (hcost : C^16*K^32*W^96 ≤ δ) :
    C^16*(K*V^3*F)^32/δ^15 ≤ F^32/δ^14 := by
  have hco : C^16*K^32*V^96 ≤ δ :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hV hVW 96)
      (by positivity)).trans hcost
  calc
    _ = (C^16*K^32*V^96)*F^32/δ^15 := by ring
    _ ≤ δ*F^32/δ^15 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hco (pow_nonneg hF 32)) (pow_nonneg hδ.le 15)
    _ = _ := by field_simp [hδ.ne']

/-- The moment of the separately refreshed-row variance envelope decays
uniformly under the original source budget. No rational regularity assumption
or claim about the unaveraged joint ridge field is used. -/
theorem eventually_initialRidgeGradientVarianceEnvelope_sixteen_le
    {ε : ℝ} {a : ℕ} {m : ℕ → ℕ} {γ : ℕ → ℝ}
    (h : AdmissibleFamily ε a m γ) :
    ∀ᶠ d : ℕ in atTop, ∀ (H : FramedCombination) (N Dv : ℕ) (A : ℝ),
      HorizontalBudget H Dv A → 0 ≤ A →
      (rawVertexBudget N Dv : ℝ) ≤ Real.log (d : ℝ) →
      (∫v : Fin (m d) → Fin d → ℝ, initialRidgeGradientVarianceEnvelope H v^16
        ∂gaussianSample d (m d)) ≤ (A*4^Dv)^32/(d : ℝ)^14 := by
  filter_upwards [eventually_freshBoundary_metadata 0 (by norm_num),
    eventually_ridge_degree_cost_le_dimension
      ((1280008*3072 : ℝ)^16*4096^32) 96 (by positivity),
    h.calibrated, h.aspect_range] with d hmeta hcost hcal hwindow H N Dv A hH hA hb
  obtain ⟨hd,_,hsmall,_,_⟩ := hmeta N Dv hb
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hcal' : (m d : ℝ)/(d : ℝ)^2 = γ d/2 := by
    rw [hcal, aspect]
    ring
  have hγ : 0 ≤ γ d := by linarith only [hwindow.1]
  have hsmall32 : 2*(fixedWordCoreBase
      (32*(Dv+mpLongInverseCap 0 d N+2)) : ℝ)/(d : ℝ) ≤ 1/2 := by
    apply le_trans _ hsmall
    apply div_le_div_of_nonneg_right _ hdR.le
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
    exact_mod_cast fixedWordCoreBase_mono
      (Nat.mul_le_mul_right (Dv+mpLongInverseCap 0 d N+2) (by decide : 32 ≤ 128))
  apply (integral_initialRidgeGradientVarianceEnvelope_sixteen_le
    (T:=mpLongInverseCap 0 d N) hd H hH.1 hH.2.1 hA hH.2.2 hγ hwindow.2
      hcal' hsmall32).trans
  exact variance_envelope_budget_scale (d : ℝ) (1280008*3072) 4096
    (Dv+1 : ℝ) ((Dv : ℝ)+ridgeLength d+2) (A*4^Dv)
    hdR (by positivity)
    (by linarith only [Nat.cast_nonneg (ridgeLength d) (α:=ℝ)])
    (by positivity) (hcost N Dv hb)

end EllipsoidFitting.Graph.RemainingScaffold.Progress.InitialInsertion

open Matrix MeasureTheory Filter
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold.Progress.InitialInsertion
open ProperRecursion OriginalEstimatesProof CompressedLiftGram VerticalLongNormalOccupied MPInsertion.GaussianIBP
  PhysicalReceiverMoments GaussianPolynomialEnergy
variable {d m : ℕ}

/-- The literal source-square weighted receiver-square, on the original MP gate. -/
noncomputable def refreshedRidgeGradientSquare (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (r : Fin m) (i : Fin d) (γ : ℝ) (x : Fin d → ℝ) : Mat d :=
  if QFBound (offdiagGram (Function.update v r x) - (1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ)) then
    initialSourceBoundaryGradient H (Function.update v r x) r i ^ 2 •
      (ridgeCoordinateReceiver (Function.update v r x) (ridgeLength d) r)^2
  else 0

theorem refreshedRidgeGradientSquare_isSymm (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (r : Fin m) (i : Fin d) (γ : ℝ) (x : Fin d → ℝ) :
    (refreshedRidgeGradientSquare H v r i γ x).IsSymm := by
  unfold refreshedRidgeGradientSquare
  split_ifs
  · exact ((offdiagLift_isSymm _ _).pow 2).smul _
  · exact Matrix.isSymm_zero

theorem refreshedRidgeGradientSquare_quadratic (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (r : Fin m) (i : Fin d) (γ : ℝ)
    (x z : Fin d → ℝ) :
    z ⬝ᵥ (refreshedRidgeGradientSquare H v r i γ x *ᵥ z) =
      initialSourceBoundaryGradient H (Function.update v r x) r i ^ 2 *
        conditionalRidgeReceiverEnergy v (ridgeLength d) r γ z x := by
  unfold refreshedRidgeGradientSquare conditionalRidgeReceiverEnergy
  split_ifs
  · simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    congr 1
    rw [pow_two, ←Matrix.mulVec_mulVec]
    have hs : (ridgeCoordinateReceiver (Function.update v r x) (ridgeLength d) r).IsSymm :=
      offdiagLift_isSymm _ _
    simpa only [hs.eq] using Matrix.dotProduct_transpose_mulVec
      (ridgeCoordinateReceiver (Function.update v r x) (ridgeLength d) r) z
      (ridgeCoordinateReceiver (Function.update v r x) (ridgeLength d) r *ᵥ z)
  · simp only [Matrix.zero_mulVec, dotProduct_zero, mul_zero]

theorem integrable_refreshedRidgeGradientSquare_of_quadratic (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (r : Fin m) (i : Fin d) (γ : ℝ)
    (h : ∀ z : Fin d → ℝ, Integrable (fun x =>
      initialSourceBoundaryGradient H (Function.update v r x) r i ^ 2 *
        conditionalRidgeReceiverEnergy v (ridgeLength d) r γ z x) (gaussianPoint d)) :
    Integrable (refreshedRidgeGradientSquare H v r i γ) (gaussianPoint d) := by
  apply integrable_symmetric_matrix_of_quadratic _ (refreshedRidgeGradientSquare_isSymm H v r i γ)
  intro z
  simp_rw [refreshedRidgeGradientSquare_quadratic]
  exact h z

/-- A matrix proxy with one fresh Gaussian integral for each row separately.
It is not the unaveraged sample square function. -/
noncomputable def rowAveragedRidgeGradientMatrix (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) : Mat d :=
  (1/(d : ℝ)^3) • ∑ r : Fin m, ∑ i : Fin d,
    ∫ x : Fin d → ℝ, refreshedRidgeGradientSquare H v r i γ x ∂gaussianPoint d

theorem rowAveragedRidgeGradientMatrix_quadratic (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ)
    (h : ∀ r i, Integrable (refreshedRidgeGradientSquare H v r i γ) (gaussianPoint d))
    (z : Fin d → ℝ) :
    z ⬝ᵥ (rowAveragedRidgeGradientMatrix H v γ *ᵥ z) =
      rowAveragedRidgeGradientQuadratic H v γ z := by
  unfold rowAveragedRidgeGradientMatrix rowAveragedRidgeGradientQuadratic
  simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sum_mulVec, dotProduct_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_matrix_quadratic (h r i)]
  simp_rw [refreshedRidgeGradientSquare_quadratic]

theorem rowAveragedRidgeGradientMatrix_isSymm (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ)
    (h : ∀ r i, Integrable (refreshedRidgeGradientSquare H v r i γ) (gaussianPoint d)) :
    (rowAveragedRidgeGradientMatrix H v γ).IsSymm := by
  apply Matrix.IsSymm.ext
  intro a b
  unfold rowAveragedRidgeGradientMatrix
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro i _
  exact (integral_matrix_isSymm (h r i) (refreshedRidgeGradientSquare_isSymm H v r i γ)).apply a b

theorem rowAveragedRidgeGradientQuadratic_nonneg (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (z : Fin d → ℝ) :
    0 ≤ rowAveragedRidgeGradientQuadratic H v γ z := by
  unfold rowAveragedRidgeGradientQuadratic
  apply mul_nonneg (by positivity)
  apply Finset.sum_nonneg
  intro r _
  apply Finset.sum_nonneg
  intro i _
  exact integral_nonneg (fun x => mul_nonneg (sq_nonneg _)
    (conditionalRidgeReceiverEnergy_nonneg v (ridgeLength d) r γ z x))

/-- The actual Bochner row integrals exist, and their matrix quadratic form
is bounded by the proved scalar envelope. -/
theorem eventually_rowAveragedRidgeGradientMatrix_qfBound :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (H : FramedCombination), H ∈ horizontalSpace →
      ∀ (v : Fin m → Fin d → ℝ) (γ : ℝ), 1/4 ≤ γ → γ ≤ 3/4 →
      (∀ r i, Integrable (refreshedRidgeGradientSquare H v r i γ) (gaussianPoint d)) ∧
      QFBound (rowAveragedRidgeGradientMatrix H v γ) (initialRidgeGradientVarianceEnvelope H v) := by
  filter_upwards [eventually_rowAveragedRidgeGradientQuadratic_le]
    with d hd m H hH v γ hγ hγ1
  have hs := fun z => hd m H hH v γ z hγ hγ1
  have hi (r : Fin m) (i : Fin d) :
      Integrable (refreshedRidgeGradientSquare H v r i γ) (gaussianPoint d) :=
    integrable_refreshedRidgeGradientSquare_of_quadratic H v r i γ (fun z => (hs z).1 r i)
  refine ⟨hi, rowAveragedRidgeGradientMatrix_isSymm H v γ hi, ?_⟩
  intro z
  rw [rowAveragedRidgeGradientMatrix_quadratic H v γ hi,
    abs_of_nonneg (rowAveragedRidgeGradientQuadratic_nonneg H v γ z)]
  exact (hs z).2

theorem eventually_rowAveragedRidgeGradientMatrix_norm_le :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (H : FramedCombination), H ∈ horizontalSpace →
      ∀ (v : Fin m → Fin d → ℝ) (γ : ℝ), 1/4 ≤ γ → γ ≤ 3/4 →
      ‖rowAveragedRidgeGradientMatrix H v γ‖ ≤ initialRidgeGradientVarianceEnvelope H v := by
  filter_upwards [eventually_rowAveragedRidgeGradientMatrix_qfBound]
    with d hd m H hH v γ hγ hγ1
  exact MiddleTailSourceVariance.norm_le_of_qfBound (hd m H hH v γ hγ hγ1).2
    (initialRidgeGradientVarianceEnvelope_nonneg H v)

theorem eventually_rowAveragedRidgeGradientMatrix_trace_pow_le :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (H : FramedCombination), H ∈ horizontalSpace →
      ∀ (v : Fin m → Fin d → ℝ) (γ : ℝ), 1/4 ≤ γ → γ ≤ 3/4 →
      ∀ q : ℕ, |(rowAveragedRidgeGradientMatrix H v γ ^ q).trace| ≤
        (d : ℝ) * initialRidgeGradientVarianceEnvelope H v ^ q := by
  filter_upwards [eventually_rowAveragedRidgeGradientMatrix_norm_le, eventually_ge_atTop (1 : ℕ)]
    with d hd hd1 m H hH v γ hγ hγ1 q
  let : NeZero d := ⟨by omega⟩
  calc
    _ ≤ ∑ a : Fin d, |(rowAveragedRidgeGradientMatrix H v γ ^ q) a a| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : Fin d, ‖rowAveragedRidgeGradientMatrix H v γ ^ q‖ :=
      Finset.sum_le_sum (fun a _ => VerticalInverse.abs_entry_le_l2_opNorm _ a a)
    _ = (d : ℝ) * ‖rowAveragedRidgeGradientMatrix H v γ ^ q‖ := by simp
    _ ≤ (d : ℝ) * ‖rowAveragedRidgeGradientMatrix H v γ‖ ^ q :=
      mul_le_mul_of_nonneg_left (norm_pow_le _ _) (Nat.cast_nonneg d)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hd m H hH v γ hγ hγ1) q) (Nat.cast_nonneg d)

theorem refreshedRidgeGradientSquare_joint_measurable (H : FramedCombination)
    (r : Fin m) (i : Fin d) (γ : ℝ) :
    Measurable (fun p : (Fin m → Fin d → ℝ) × (Fin d → ℝ) =>
      refreshedRidgeGradientSquare H p.1 r i γ p.2) := by
  have hu : Continuous (fun p : (Fin m → Fin d → ℝ) × (Fin d → ℝ) =>
      Function.update p.1 r p.2) := by fun_prop
  have hg : Continuous (fun p : (Fin m → Fin d → ℝ) × (Fin d → ℝ) =>
      initialSourceBoundaryGradient H (Function.update p.1 r p.2) r i) := by
    unfold initialSourceBoundaryGradient
    exact (initialBoundaryGradient
      (fun ij : Fin d × Fin d => framedPolynomial d m H ij.1 ij.2) r i).continuous_eval.comp
      (by fun_prop)
  have hR := (measurable_ridge_polynomial_matrix
    (fun v : Fin m → Fin d → ℝ => ridgeCoordinateReceiver v (ridgeLength d) r)
    (ridgeCoordinateReceiver_isRidgePolynomial (ridgeLength d) r)).comp hu.measurable
  have hset := RadialCoefficientTransfer.measurableSet_qfBound
    (fun p : (Fin m → Fin d → ℝ) × (Fin d → ℝ) =>
      offdiagGram (Function.update p.1 r p.2) - (1+γ) • (1 : Mat m))
    ((RadialRowDecoupling.continuous_split_offdiagGram.comp hu).sub continuous_const).measurable
    (2*Real.sqrt γ*(1001/1000 : ℝ))
  exact ((hg.measurable.pow_const 2).smul (hR.pow_const 2)).ite hset measurable_const

theorem rowAveragedRidgeGradientMatrix_measurable (H : FramedCombination) (γ : ℝ) :
    Measurable (fun v : Fin m → Fin d → ℝ => rowAveragedRidgeGradientMatrix H v γ) := by
  unfold rowAveragedRidgeGradientMatrix
  have hs : Measurable (fun v : Fin m → Fin d → ℝ =>
      ∑ r : Fin m, ∑ i : Fin d,
        ∫ x : Fin d → ℝ, refreshedRidgeGradientSquare H v r i γ x ∂gaussianPoint d) := by
    apply Finset.measurable_sum
    intro r _
    apply Finset.measurable_sum
    intro i _
    exact (refreshedRidgeGradientSquare_joint_measurable H r i γ).stronglyMeasurable.integral_prod_right'.measurable
  have hh := hs.const_smul (1/(d : ℝ)^3)
  convert hh using 1

/-- Norm and trace moments of the separately refreshed matrix proxy are
integrable and dominated by the envelope moments, with only the trace dimension factor. -/
theorem eventually_rowAveragedRidgeGradientMatrix_moment_control :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (H : FramedCombination), H ∈ horizontalSpace →
      ∀ γ : ℝ, 1/4 ≤ γ → γ ≤ 3/4 → ∀ q : ℕ,
      Integrable (fun v : Fin m → Fin d → ℝ => ‖rowAveragedRidgeGradientMatrix H v γ‖^q)
        (gaussianSample d m) ∧
      Integrable (fun v : Fin m → Fin d → ℝ => |(rowAveragedRidgeGradientMatrix H v γ ^ q).trace|)
        (gaussianSample d m) ∧
      (∫ v : Fin m → Fin d → ℝ, ‖rowAveragedRidgeGradientMatrix H v γ‖^q ∂gaussianSample d m) ≤
        ∫ v : Fin m → Fin d → ℝ, initialRidgeGradientVarianceEnvelope H v^q ∂gaussianSample d m ∧
      (∫ v : Fin m → Fin d → ℝ, |(rowAveragedRidgeGradientMatrix H v γ ^ q).trace|
        ∂gaussianSample d m) ≤
        (d : ℝ) * ∫ v : Fin m → Fin d → ℝ, initialRidgeGradientVarianceEnvelope H v^q
          ∂gaussianSample d m := by
  filter_upwards [eventually_rowAveragedRidgeGradientMatrix_norm_le,
    eventually_rowAveragedRidgeGradientMatrix_trace_pow_le] with d hn ht m H hH γ hγ hγ1 q
  have hm := rowAveragedRidgeGradientMatrix_measurable (d:=d) (m:=m) H γ
  have henv := integrable_initialRidgeGradientVarianceEnvelope_pow (d:=d) (m:=m) H q
  have hp (v : Fin m → Fin d → ℝ) :
      ‖rowAveragedRidgeGradientMatrix H v γ‖^q ≤ initialRidgeGradientVarianceEnvelope H v^q :=
    pow_le_pow_left₀ (norm_nonneg _) (hn m H hH v γ hγ hγ1) q
  have hni : Integrable (fun v : Fin m → Fin d → ℝ => ‖rowAveragedRidgeGradientMatrix H v γ‖^q)
      (gaussianSample d m) := by
    apply henv.mono' (hm.norm.pow_const q).aestronglyMeasurable
    filter_upwards [] with v
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) q)]
    exact hp v
  have htrc : Continuous (fun A : Mat d => (A^q).trace) := by
    unfold Matrix.trace
    fun_prop
  have hti : Integrable (fun v : Fin m → Fin d → ℝ =>
      |(rowAveragedRidgeGradientMatrix H v γ ^ q).trace|) (gaussianSample d m) := by
    apply (henv.const_mul (d : ℝ)).mono' ((htrc.measurable.comp hm).abs.aestronglyMeasurable)
    filter_upwards [] with v
    rw [Real.norm_eq_abs, abs_abs]
    exact ht m H hH v γ hγ hγ1 q
  refine ⟨hni, hti, integral_mono hni henv hp, ?_⟩
  have hh := integral_mono hti (henv.const_mul (d : ℝ)) (fun v => ht m H hH v γ hγ hγ1 q)
  rwa [integral_const_mul] at hh

/-- Original-budget moments for the actual separately row-averaged matrix proxy.
This theorem makes no claim about the unaveraged joint ridge field or a moving trace test. -/
theorem eventually_rowAveragedRidgeGradientMatrix_sixteen_le
    {ε : ℝ} {a : ℕ} {m : ℕ → ℕ} {γ : ℕ → ℝ}
    (h : AdmissibleFamily ε a m γ) :
    ∀ᶠ d : ℕ in atTop, ∀ (H : FramedCombination) (N Dv : ℕ) (A : ℝ),
      HorizontalBudget H Dv A → 0 ≤ A →
      (rawVertexBudget N Dv : ℝ) ≤ Real.log (d : ℝ) →
      Integrable (fun v : Fin (m d) → Fin d → ℝ => ‖rowAveragedRidgeGradientMatrix H v (γ d)‖^16)
        (gaussianSample d (m d)) ∧
      Integrable (fun v : Fin (m d) → Fin d → ℝ => |(rowAveragedRidgeGradientMatrix H v (γ d) ^ 16).trace|)
        (gaussianSample d (m d)) ∧
      (∫ v : Fin (m d) → Fin d → ℝ, ‖rowAveragedRidgeGradientMatrix H v (γ d)‖^16
        ∂gaussianSample d (m d)) ≤ (A*4^Dv)^32/(d : ℝ)^14 ∧
      (∫ v : Fin (m d) → Fin d → ℝ, |(rowAveragedRidgeGradientMatrix H v (γ d) ^ 16).trace|
        ∂gaussianSample d (m d)) ≤ (A*4^Dv)^32/(d : ℝ)^13 := by
  filter_upwards [eventually_rowAveragedRidgeGradientMatrix_moment_control,
    eventually_initialRidgeGradientVarianceEnvelope_sixteen_le h, h.aspect_range,
    eventually_ge_atTop (1 : ℕ)] with d hm he hw hd H N Dv A hH hA hb
  obtain ⟨hni, hti, hnm, htm⟩ := hm (m d) H hH.1 (γ d) hw.1 hw.2 16
  have hen := he H N Dv A hH hA hb
  refine ⟨hni, hti, hnm.trans hen, ?_⟩
  apply htm.trans
  apply (mul_le_mul_of_nonneg_left hen (Nat.cast_nonneg d)).trans_eq
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hdR]

end EllipsoidFitting.Graph.RemainingScaffold.Progress.InitialInsertion

end

/-! ## `ridge_source_ward` -/

section

open Matrix MeasureTheory Filter
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold.Progress.InitialInsertion
open ProperRecursion OriginalEstimatesProof Quantitative CompressedLiftGram
  VerticalLongNormalOccupied MPInsertion.GaussianIBP PhysicalColumnLeverage MPInverse
  GaussianPolynomialEnergy GaussianMehler
variable {d m : ℕ}

theorem samplePolynomial_eval_isRidgePolynomial (p : SamplePoly d m) :
    IsRidgePolynomial (fun v : Fin m → Fin d → ℝ =>
      MvPolynomial.eval (fun rc => v rc.1 rc.2) p) :=
  IsRidgePolynomial.of_isPolyFn ⟨p,fun _ => rfl⟩

theorem integral_initialDerivativeCoordinatesPolynomial_mul_ridge
    (hIBP : GaussianCoordinateIBP) (hReg : RidgePolynomialRegularity) (hd : 0< d)
    (K : Fin d × Fin d → SamplePoly d m) (r : Fin m)
    {Q : (Fin m → Fin d → ℝ) → ℝ} (hQ : IsRidgePolynomial Q) :
    (∫ v, MvPolynomial.eval (fun rc => v rc.1 rc.2)
      (initialDerivativeCoordinatesPolynomial K r) * Q v ∂gaussianSample d m) =
    ((d : ℝ)⁻¹)^2 * ∑ u : Fin d, ∑ w : Fin d,
      ∫ v, MvPolynomial.eval (fun rc => v rc.1 rc.2) (MvPolynomial.pderiv (r,w) (K (u,w))) *
          samplePartial Q r u v +
        MvPolynomial.eval (fun rc => v rc.1 rc.2) (MvPolynomial.pderiv (r,u) (K (u,w))) *
          samplePartial Q r w v ∂gaussianSample d m := by
  have hi (p : SamplePoly d m) := ((samplePolynomial_eval_isRidgePolynomial p).mul hQ).integrable hReg
  have hid (p : SamplePoly d m) (a : Fin d) :=
    ((samplePolynomial_eval_isRidgePolynomial p).mul (hQ.samplePartial hReg r a)).integrable hReg
  simp_rw [initialDerivativeCoordinatesPolynomial,MvPolynomial.smul_eval,map_sum,map_add,
    mul_assoc ((d : ℝ)⁻¹),Finset.sum_mul,add_mul]
  rw [integral_const_mul]
  rw [integral_finsetSum]
  · simp_rw [integral_add (hi _) (hi _),integral_polynomial_creation_mul_ridge hIBP hReg hd _ _ _ hQ,
      ←mul_add,←integral_add (hid _ _) (hid _ _)]
    rw [←Finset.mul_sum,Fintype.sum_prod_type]
    ring
  · intro ij _
    exact (hi _).add (hi _)

/-- The original signed derivative coordinates paired with an arbitrary
rational ridge test. All receiver and other moment-copy derivatives remain
inside `samplePartial Q`; the Gaussian law is unrestricted. -/
theorem integral_sourceDerivativeInitialCoordinates_mul_ridge
    (hIBP : GaussianCoordinateIBP) (hReg : RidgePolynomialRegularity) (hd : 0< d)
    (H : FramedCombination) (hH : H ∈ horizontalSpace) (r : Fin m)
    {Q : (Fin m → Fin d → ℝ) → ℝ} (hQ : IsRidgePolynomial Q) :
    (∫ v, sourceDerivativeInitialCoordinates H v r * Q v ∂gaussianSample d m) =
    -((d : ℝ)⁻¹)^2 * ∑ u : Fin d, ∑ w : Fin d,
      ∫ v, MvPolynomial.eval (fun rc => v rc.1 rc.2)
          (MvPolynomial.pderiv (r,w) (framedPolynomial d m H u w)) * samplePartial Q r u v +
        MvPolynomial.eval (fun rc => v rc.1 rc.2)
          (MvPolynomial.pderiv (r,u) (framedPolynomial d m H u w)) * samplePartial Q r w v
        ∂gaussianSample d m := by
  simp_rw [sourceDerivativeInitialCoordinates_eq_creation_eval H hH,neg_mul]
  rw [integral_neg,integral_initialDerivativeCoordinatesPolynomial_mul_ridge hIBP hReg hd _ r hQ]

end EllipsoidFitting.Graph.RemainingScaffold.Progress.InitialInsertion

end

/-! ## `ridge_joint_ward` -/

section

open Matrix MeasureTheory
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold.Progress.InitialInsertion
open ProperRecursion OriginalEstimatesProof Quantitative CompressedLiftGram
  VerticalLongNormalOccupied MPInsertion.GaussianIBP PhysicalColumnLeverage MPInverse
  GaussianPolynomialEnergy GaussianMehler
variable {d m : ℕ}

/-- The complete finite differential response appearing with a minus sign
in the actual joint ridge field. -/
noncomputable def ridgeDifferentialResponse (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  offdiagLift v (ridgeNeumannDerivative (offdiagGram v)
    (traceFreeDiagonalCoordinates v*(traceFreeDiagonalCoordinates v)ᵀ)
    (ridgeLength d) *ᵥ constraintMap v (evaluateFramed v H))

theorem ridgeDifferentialResponse_isRidgePolynomial (H : FramedCombination) (i j : Fin d) :
    IsRidgePolynomial (fun v : Fin m → Fin d → ℝ => ridgeDifferentialResponse H v i j) := by
  apply IsRidgePolynomial.offdiagLift
  apply IsRidgePolynomial.mulVec
  · apply ridgeNeumannDerivative_isRidgePolynomial
    exact IsRidgePolynomial.matrix_mul traceFreeDiagonalCoordinates_isRidgePolynomial
      (fun i j => traceFreeDiagonalCoordinates_isRidgePolynomial j i)
  · exact constraint_evaluateFramed_isRidgePolynomial H

/-- Every feature, finite inverse, and full-test derivative is explicit.
This is a global Gaussian expectation, without a spectral indicator. -/
noncomputable def ridgeJointWard (H : FramedCombination)
    (Q : (Fin m → Fin d → ℝ) → ℝ) (i j : Fin d) : ℝ :=
  -((d : ℝ)⁻¹)^2 * ∑ r : Fin m, ∑ u : Fin d, ∑ w : Fin d,
    ∫ v, MvPolynomial.eval (fun rc => v rc.1 rc.2)
        (MvPolynomial.pderiv (r,w) (framedPolynomial d m H u w)) *
          (ridgeCoordinateReceiverRowDerivative v (ridgeLength d) r r (Pi.single u 1) i j * Q v +
            ridgeCoordinateReceiver v (ridgeLength d) r i j * samplePartial Q r u v) +
      MvPolynomial.eval (fun rc => v rc.1 rc.2)
        (MvPolynomial.pderiv (r,u) (framedPolynomial d m H u w)) *
          (ridgeCoordinateReceiverRowDerivative v (ridgeLength d) r r (Pi.single w 1) i j * Q v +
            ridgeCoordinateReceiver v (ridgeLength d) r i j * samplePartial Q r w v)
      ∂gaussianSample d m
  - ∫ v, ridgeDifferentialResponse H v i j * Q v ∂gaussianSample d m

/-- Exact actual-source ridge Ward, with both receiver contacts and all
other test derivatives retained. No cancellation estimate is assumed. -/
theorem integral_ridgeDerivativeInsertion_mul_test
    (hIBP : GaussianCoordinateIBP) (hReg : RidgePolynomialRegularity) (hd : 0< d)
    (H : FramedCombination) (hH : H∈horizontalSpace)
    {Q : (Fin m → Fin d → ℝ) → ℝ} (hQ : IsRidgePolynomial Q) (i j : Fin d) :
    (∫ v, ridgeDerivativeInsertion H v i j * Q v ∂gaussianSample d m) =
      ridgeJointWard H Q i j := by
  have hr (r : Fin m) :=
    (IsRidgePolynomial.of_isPolyFn (sourceDerivativeInitialCoordinates_isPolyFn H hH r)).mul
      ((ridgeCoordinateReceiver_isRidgePolynomial (ridgeLength d) r i j).mul hQ)
  have hdiff := ((ridgeDifferentialResponse_isRidgePolynomial H i j).mul hQ).integrable hReg
  have he (v : Fin m → Fin d → ℝ) :
      ridgeDerivativeInsertion H v i j * Q v =
        (∑ r : Fin m, sourceDerivativeInitialCoordinates H v r *
          (ridgeCoordinateReceiver v (ridgeLength d) r i j * Q v)) -
          ridgeDifferentialResponse H v i j * Q v := by
    rw [ridgeDerivativeInsertion, offdiagLift_ridge_mulVec_eq_sum]
    simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      sub_mul, Finset.sum_mul, mul_assoc, ridgeDifferentialResponse]
  simp_rw [he]
  rw [integral_sub (integrable_finsetSum Finset.univ (fun r _ => (hr r).integrable hReg)) hdiff,
    integral_finsetSum Finset.univ (fun r _ => (hr r).integrable hReg)]
  simp_rw [integral_sourceDerivativeInitialCoordinates_mul_ridge hIBP hReg hd H hH _
    ((ridgeCoordinateReceiver_isRidgePolynomial (ridgeLength d) _ i j).mul hQ),
    samplePartial_ridgeCoordinateReceiver_mul hReg hQ]
  rw [←Finset.mul_sum]
  rfl

/-- This is the genuine full high-moment test: the other matrix factors
remain inside the derivative in the preceding Ward identity. -/
theorem integral_ridgeDerivativeInsertion_trace_succ
    (hIBP : GaussianCoordinateIBP) (hReg : RidgePolynomialRegularity) (hd : 0< d)
    (H : FramedCombination) (hH : H∈horizontalSpace) (n : ℕ) :
    (∫ v : Fin m → Fin d → ℝ, (ridgeDerivativeInsertion H v ^ (n+1)).trace
      ∂gaussianSample d m) =
      ∑ i : Fin d, ∑ j : Fin d,
        ridgeJointWard H (fun v : Fin m → Fin d → ℝ => (ridgeDerivativeInsertion H v ^ n) j i) i j := by
  have hJ := ridgeDerivativeInsertion_isRidgePolynomial (d:=d) (m:=m) H hH
  have hpow := IsRidgePolynomial.matrix_pow hJ n
  have hi (i j : Fin d) := ((hJ i j).mul (hpow j i)).integrable hReg
  have he (v : Fin m → Fin d → ℝ) :
      (ridgeDerivativeInsertion H v ^ (n+1)).trace =
        ∑ i : Fin d, ∑ j : Fin d,
          ridgeDerivativeInsertion H v i j * (ridgeDerivativeInsertion H v ^ n) j i := by
    rw [pow_succ']
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  simp_rw [he]
  rw [integral_finsetSum Finset.univ (fun i _ => integrable_finsetSum Finset.univ (fun j _ => hi i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum Finset.univ (fun j _ => hi i j)]
  apply Finset.sum_congr rfl
  intro j _
  exact integral_ridgeDerivativeInsertion_mul_test hIBP hReg hd H hH (hpow j i) i j

/-- The gated operator moment is dominated by the global trace moment to
which the preceding exact unrestricted Ward identity applies. -/
theorem integral_gatedRidgeMoment_le_integral_trace32
    (hReg : RidgePolynomialRegularity) (H : FramedCombination)
    (hH : H∈horizontalSpace) (γ RH : ℝ) :
    (∫ v : Fin m → Fin d → ℝ, gatedRidgeMoment H γ RH v ∂gaussianSample d m) ≤
      ∫ v : Fin m → Fin d → ℝ, (ridgeDerivativeInsertion H v ^ 32).trace
        ∂gaussianSample d m := by
  have hi := (IsRidgePolynomial.trace_pow
    (ridgeDerivativeInsertion_isRidgePolynomial (d:=d) (m:=m) H hH) 32).integrable hReg
  apply integral_mono (integrable_gatedRidgeMoment hReg H hH γ RH) hi
  intro v
  have hb : ‖ridgeDerivativeInsertion H v‖^32 ≤ (ridgeDerivativeInsertion H v^32).trace := by
    simpa using opNorm_pow_le_trace (ridgeDerivativeInsertion_isSymm H v) 4
  unfold gatedRidgeMoment
  split_ifs
  · exact hb
  · exact (pow_nonneg (norm_nonneg _) _).trans hb

end EllipsoidFitting.Graph.RemainingScaffold.Progress.InitialInsertion

end
