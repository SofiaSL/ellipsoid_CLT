import graph.vertical.signed_normal_occupied_high_moment
import graph.vertical.finite.forcing
import graph.offdiag.schur.nonroot_sample_response_opening
import graph.vertical.long
import Mathlib.Analysis.MeanInequalities

/-!
# Occupied

This module collects the following parts, each in its own section:

- `occupied_forcing_algebra`
- `occupied_insertion_join`
- `occupied_response`
- `occupied_metadata`
-/

/-! ## `occupied_forcing_algebra` -/

section

open Polynomial Matrix MeasureTheory
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied
open Quantitative ProperRecursion OriginalEstimatesProof CompressedLiftGram
  HorizontalMPEvolution VerticalRepeatedRowSplit WrapProductBridge WrapTelescope
  SeedFirstWrapContractions FreshBoundaryPairContractions VerticalMPCollision
  InitialWrapHermite VerticalRootPairWick.OriginalSourceOpening
  MPInsertion.GaussianIBP GaussianPolynomialEnergy
  VerticalLongFiniteCoefficients MPForcedRecurrence

variable {d m : ℕ}

noncomputable def sourceDerivativeWeight (τ : FramedShape) (v : Fin m → Fin d → ℝ) : Fin m → ℝ :=
  fun r => (d : ℝ)⁻¹ * MvPolynomial.eval (fun p => v p.1 p.2)
      (sourceSingleDerivativeRow r (τ.toShape.matrixPolynomial d m)) -
    ((d : ℝ)⁻¹) ^ 2 * MvPolynomial.eval (fun p => v p.1 p.2)
      (sourceDoubleDerivativeRow r (τ.toShape.matrixPolynomial d m))

theorem sourceOccupiedWeight_eq_normal_add_derivatives (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) :
    sourceOccupiedSampleWeight τ v = normalOccupiedSampleWeight τ v + sourceDerivativeWeight τ v := by
  funext r
  rw [← sourceOccupiedPolynomial_eval, sourceOccupied_eq_normal_plus_actual_source_derivatives]
  simp only [map_sub, map_add, MvPolynomial.smul_eval, Pi.add_apply,
    normalOccupiedSampleWeight, sourceDerivativeWeight]
  abel

theorem repeatedSample_eq_normal_add_derivatives (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) :
    repeatedSampleCollision τ v = offdiagLift v (normalOccupiedSampleWeight τ v) +
      offdiagLift v (sourceDerivativeWeight τ v) := by
  rw [← NonrootSampleOpening.sourceOccupiedSampleWeight_lift,
    sourceOccupiedWeight_eq_normal_add_derivatives, map_add]

noncomputable def initialOtherCollision (τ : FramedShape) (v : Fin m → Fin d → ℝ) : Mat d :=
  offdiagLift v (sourceDerivativeWeight τ v) + boundaryPairRemainder τ v + otherFreshCoordinateCollision τ v

noncomputable def verticalOtherCollision (τ : FramedShape) (v : Fin m → Fin d → ℝ) : Mat d :=
  offdiagLift v (sourceDerivativeWeight τ.wrap v) - rootPairCoefficient τ d • freshRowLift τ v +
    rootPairCoefficient τ d • (boundaryPairRemainder τ v + otherFreshCoordinateCollision τ v) +
    boundaryPairRemainder τ.wrap v + otherFreshCoordinateCollision τ.wrap v

/-- This is the actual positive initial collision, with all derivative and
fresh-coordinate branches displayed after the normal occupied lift. -/
theorem positiveInitial_eq_normal_add_other (τ : FramedShape) (v : Fin m → Fin d → ℝ) :
    positiveInitialSum τ v = offdiagLift v (normalOccupiedSampleWeight τ v) + initialOtherCollision τ v := by
  have hh := congrArg (fun M : Mat d => M +
    ((τ.squares : ℝ) / (d : ℝ) ^ 2) • (τ.toShape.matrix v + (τ.toShape.matrix v)ᵀ))
    (compensatedWrapCollision_eq_marked_terms τ v)
  simp only [compensatedWrapCollision, sub_add_cancel] at hh
  rw [← hh, repeatedSample_eq_normal_add_derivatives]
  unfold initialOtherCollision
  abel

/-- Both repeated-row parts recombine into occupancy of the actual wrapped
source. The subtracted fresh-row lift remains its literal finite sum. -/
theorem verticalRemainder_eq_normal_add_other (τ : FramedShape) (v : Fin m → Fin d → ℝ) :
    verticalContractionRemainder τ v =
      offdiagLift v (normalOccupiedSampleWeight τ.wrap v) + verticalOtherCollision τ v := by
  have hh := repeated_wrap_eq_root_add_nonroot τ v
  rw [rootRepeatedSampleCollision_eq] at hh
  have hr : rootPairRemainder τ v + nonrootRepeatedSampleCollision τ v =
      repeatedSampleCollision τ.wrap v - rootPairCoefficient τ d • freshRowLift τ v := by
    rw [hh]
    abel
  rw [verticalContractionRemainder, hr, repeatedSample_eq_normal_add_derivatives]
  unfold verticalOtherCollision
  abel

/-- The actual original signed source before the first wrap. -/
theorem signedNormalWeight_eq_sum (H : FramedCombination) (v : Fin m → Fin d → ℝ) :
    signedNormalOccupiedSampleWeight H v = ∑ τ ∈ H.support, H τ • normalOccupiedSampleWeight τ v := by
  funext r
  simp only [signedNormalOccupiedSampleWeight, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

noncomputable def normalStemSampleWeight (H : FramedCombination) (v : Fin m → Fin d → ℝ)
    (n : ℕ) : Fin m → ℝ :=
  ∑ τ ∈ H.support, H τ • normalOccupiedSampleWeight (FramedShape.stem n τ.wrap) v

noncomputable def normalInitial (H : FramedCombination) (v : Fin m → Fin d → ℝ) : Mat d :=
  -offdiagLift v (signedNormalOccupiedSampleWeight H v)

noncomputable def normalForcing (H : FramedCombination) (v : Fin m → Fin d → ℝ) (n : ℕ) : Mat d :=
  -offdiagLift v (normalStemSampleWeight H v n)

noncomputable def otherInitial (H : FramedCombination) (v : Fin m → Fin d → ℝ) : Mat d :=
  -(∑ τ ∈ H.support, H τ • initialOtherCollision τ v)

noncomputable def otherForcing (H : FramedCombination) (v : Fin m → Fin d → ℝ) : ℕ → Mat d
  | 0 => -(∑ τ ∈ H.support, H τ • verticalOtherCollision τ v)
  | r + 1 => -(∑ τ ∈ H.support, H τ • verticalOtherCollision (FramedShape.stem r τ.wrap) v)

noncomputable def normalOccupiedRawResponse (H : FramedCombination) (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (N : ℕ) : Mat d :=
  rawPrimitiveConvolution v γ (forcingPrimitive (normalInitial H v) (normalForcing H v)) N

noncomputable def otherCollisionRawResponse (H : FramedCombination) (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (N : ℕ) : Mat d :=
  rawPrimitiveConvolution v γ (forcingPrimitive (otherInitial H v) (otherForcing H v)) N

theorem collisionInitial_eq_normal_add_other (H : FramedCombination) (v : Fin m → Fin d → ℝ) :
    -horizontalPositiveInitialCollision H v = normalInitial H v + otherInitial H v := by
  simp only [horizontalPositiveInitialCollision, positiveInitial_eq_normal_add_other,
    smul_add, Finset.sum_add_distrib, normalInitial, otherInitial, signedNormalWeight_eq_sum,
    map_sum, map_smul]
  abel

theorem collisionForcing_eq_normal_add_other (H : FramedCombination) (v : Fin m → Fin d → ℝ)
    (n : ℕ) :
    collisionRemainderForcing H v n = normalForcing H v n + otherForcing H v n := by
  cases n with
  | zero =>
    simp only [collisionRemainderForcing, verticalRemainder_eq_normal_add_other,
      normalForcing, normalStemSampleWeight, otherForcing, FramedShape.stem,
      smul_add, Finset.sum_add_distrib, map_sum, map_smul]
    abel
  | succ r =>
    simp only [collisionRemainderForcing, verticalRemainder_eq_normal_add_other,
      normalForcing, normalStemSampleWeight, otherForcing, FramedShape.stem,
      smul_add, Finset.sum_add_distrib, map_sum, map_smul]
    abel

/-- Exact placement of the complete initial/later normal-occupied sector in
the actual raw MP error, with its full original convolution. The remaining
term is the displayed derivative/fresh-row/fresh-coordinate expression. -/
theorem actual_horizontalRawMPError_eq_finite_normal_other
    (H : FramedCombination) (hH : H ∈ horizontalSpace) (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (N : ℕ) :
    horizontalRawMPError H v γ N = finiteCoefficientRawResponse H v γ N +
      (normalOccupiedRawResponse H v γ N + otherCollisionRawResponse H v γ N) := by
  rw [actual_horizontalRawMPError_eq_finite_add_remainder H hH]
  have hf : collisionRemainderForcing H v =
      fun n => normalForcing H v n + otherForcing H v n :=
    funext (collisionForcing_eq_normal_add_other H v)
  rw [collisionInitial_eq_normal_add_other, hf]
  simp only [normalOccupiedRawResponse, otherCollisionRawResponse, rawPrimitiveConvolution,
    forcingPrimitive_add, map_add, smul_add, Finset.sum_add_distrib]

end EllipsoidFitting.Graph.VerticalLongNormalOccupied

end

/-! ## `occupied_insertion_join` -/

section

open Matrix MeasureTheory
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied
open Quantitative ProperRecursion OriginalEstimatesProof CompressedLiftGram
  HorizontalMPEvolution VerticalLongFiniteCoefficients MPInsertion
  VerticalRootPairGramWick.FreeInterval

variable {d m : ℕ}

/-- The exact remaining V1 matrix, at its literal pair of cutoffs L+2 and L.
The other collision response remains displayed; this identity makes no
smallness assertion about its difference from the insertion lift. -/
theorem nonrootInsertionCollision_eq_finite_normal_other
    (H : FramedCombination) (hH : H ∈ horizontalSpace)
    (v : Fin m → Fin d → ℝ) (γ : ℝ)
    (hcal : (m : ℝ) / (d : ℝ)^2 = γ/2) (L : ℕ)
    (hm : ∀τ ∈ H.support, τ.squares+(L+2) ≤ m) :
    nonrootInsertionCollision H v γ L =
      finiteCoefficientRawResponse H v γ (L+2) +
      normalOccupiedRawResponse H v γ (L+2) +
      (otherCollisionRawResponse H v γ (L+2) -
        actualFeatureInsertionLift v γ L (evaluateFramed v H)) +
      rawRootPairCombination H γ L v := by
  have hraw := horizontalRawMPError_eq_nonroot_sub_rootPair H v γ hH hcal L hm
  rw [actual_horizontalRawMPError_eq_finite_normal_other H hH] at hraw
  unfold nonrootInsertionCollision
  calc
    _ = (nonrootPrimitiveCombination H v γ L - rawRootPairCombination H γ L v) +
        rawRootPairCombination H γ L v - actualFeatureInsertionLift v γ L (evaluateFramed v H) := by
      abel
    _ = (finiteCoefficientRawResponse H v γ (L+2) +
        (normalOccupiedRawResponse H v γ (L+2) + otherCollisionRawResponse H v γ (L+2))) +
        rawRootPairCombination H γ L v - actualFeatureInsertionLift v γ L (evaluateFramed v H) := by
      rw [←hraw]
    _ = _ := by abel

/-- A failure of the whole actual V1 collision is contained in the failures
of the four literal sectors. No source radius is amplified in this step. -/
theorem nonrootInsertionCollision_bad_subset
    (H : FramedCombination) (hH : H ∈ horizontalSpace) (γ : ℝ)
    (hcal : (m : ℝ) / (d : ℝ)^2 = γ/2) (L : ℕ)
    (hm : ∀τ ∈ H.support, τ.squares+(L+2) ≤ m)
    (RF RN RO RR : ℝ) :
    {v : Fin m → Fin d → ℝ | ¬QFBound (nonrootInsertionCollision H v γ L)
        (RF+RN+RO+RR)} ⊆
      {v | ¬QFBound (finiteCoefficientRawResponse H v γ (L+2)) RF} ∪
      ({v | ¬QFBound (normalOccupiedRawResponse H v γ (L+2)) RN} ∪
      ({v | ¬QFBound (otherCollisionRawResponse H v γ (L+2) -
        actualFeatureInsertionLift v γ L (evaluateFramed v H)) RO} ∪
      {v | ¬QFBound (rawRootPairCombination H γ L v) RR})) := by
  intro v hv
  by_cases hf : QFBound (finiteCoefficientRawResponse H v γ (L+2)) RF
  · by_cases hn : QFBound (normalOccupiedRawResponse H v γ (L+2)) RN
    · by_cases ho : QFBound (otherCollisionRawResponse H v γ (L+2) -
          actualFeatureInsertionLift v γ L (evaluateFramed v H)) RO
      · by_cases hr : QFBound (rawRootPairCombination H γ L v) RR
        · have ht := ((hf.add hn).add ho).add hr
          rw [←nonrootInsertionCollision_eq_finite_normal_other H hH v γ hcal L hm] at ht
          exact (hv ht).elim
        · exact Or.inr (Or.inr (Or.inr hr))
      · exact Or.inr (Or.inr (Or.inl ho))
    · exact Or.inr (Or.inl hn)
  · exact Or.inl hf

end EllipsoidFitting.Graph.VerticalLongNormalOccupied

end

/-! ## `occupied_response` -/

section

open Polynomial Matrix MeasureTheory
open scoped BigOperators Classical Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied
open Quantitative ProperRecursion CompressedLiftGram HorizontalMPEvolution
  VerticalLongFiniteCoefficients MPForcedRecurrence MPInsertion.GaussianIBP

variable {d m : ℕ}

noncomputable def normalComponent (H : FramedCombination) (v : Fin m → Fin d → ℝ)
    (N : ℕ) (j : Fin (N + 1)) : Fin m → ℝ :=
  if j.val = 0 then signedNormalOccupiedSampleWeight H v else normalStemSampleWeight H v (j.val - 1)

noncomputable def normalMomentSum (H : FramedCombination) (v : Fin m → Fin d → ℝ)
    (N : ℕ) : ℝ := ∑ j : Fin (N + 1), (normalComponent H v N j ⬝ᵥ normalComponent H v N j) ^ 16

theorem vector_energy_nonneg (w : Fin m → ℝ) : 0 ≤ w ⬝ᵥ w :=
  Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)

theorem frob_neg_self (M : Mat d) : frobInner (-M) (-M) = frobInner M M := by
  simp only [frobInner_eq_sum, Matrix.neg_apply, neg_mul_neg]

theorem offdiag_normalInitial (H : FramedCombination) (v : Fin m → Fin d → ℝ) :
    offdiagProjection d (normalInitial H v) = normalInitial H v := by
  apply offdiagProjection_eq_self_of_diag_zero
  intro i
  simp only [normalInitial, Matrix.neg_apply, offdiagLift_apply, SeedAlgebra.seedOffDiag, ite_true, neg_zero]

theorem offdiag_normalForcing (H : FramedCombination) (v : Fin m → Fin d → ℝ) (n : ℕ) :
    offdiagProjection d (normalForcing H v n) = normalForcing H v n := by
  apply offdiagProjection_eq_self_of_diag_zero
  intro i
  simp only [normalForcing, Matrix.neg_apply, offdiagLift_apply, SeedAlgebra.seedOffDiag, ite_true, neg_zero]

theorem normalOccupiedRawResponse_isSymm (H : FramedCombination) (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (N : ℕ) : (normalOccupiedRawResponse H v γ N).IsSymm := by
  apply rawPrimitiveConvolution_isSymm
  intro j _
  apply forcingPrimitive_isSymm
  · exact (offdiagLift_isSymm v _).neg
  · intro r _
    exact (offdiagLift_isSymm v _).neg

theorem normalOccupiedRawResponse_frob_le_component_sum
    (H : FramedCombination) (v : Fin m → Fin d → ℝ) {γ : ℝ}
    (hγ : 1 / 4 ≤ γ) (hγ1 : γ ≤ 3 / 4)
    (hG : QFBound (offdiagGram v - (1 + γ) • (1 : Mat m))
      (2 * Real.sqrt γ * (1001 / 1000 : ℝ))) (N : ℕ) :
    frobInner (normalOccupiedRawResponse H v γ N) (normalOccupiedRawResponse H v γ N) ≤
      (4 * primitiveFrobConstant ^ 2) * (N + 1 : ℝ) ^ 4 *
        ∑ j : Fin (N + 1), normalComponent H v N j ⬝ᵥ normalComponent H v N j := by
  let B : ℝ := ∑ j : Fin (N + 1), normalComponent H v N j ⬝ᵥ normalComponent H v N j
  have hB : 0 ≤ B := Finset.sum_nonneg (fun _ _ => vector_energy_nonneg _)
  have hi : frobInner (normalInitial H v) (normalInitial H v) ≤ 4 * B := by
    have hs := Finset.single_le_sum (s := Finset.univ)
      (f := fun j : Fin (N + 1) => normalComponent H v N j ⬝ᵥ normalComponent H v N j)
      (fun _ _ => vector_energy_nonneg _) (Finset.mem_univ (0 : Fin (N + 1)))
    have hvec : signedNormalOccupiedSampleWeight H v ⬝ᵥ signedNormalOccupiedSampleWeight H v ≤ B := by
      simpa only [B, normalComponent, Fin.val_zero, ite_true] using hs
    rw [normalInitial, frob_neg_self]
    exact (offdiagLift_frob_le_of_mp_window v hγ hγ1 hG _).trans
      (mul_le_mul_of_nonneg_left hvec (by norm_num))
  have hE (r : ℕ) (hr : r < N) : frobInner (normalForcing H v r) (normalForcing H v r) ≤ 4 * B := by
    let j : Fin (N + 1) := ⟨r + 1, by omega⟩
    have hs := Finset.single_le_sum (s := Finset.univ)
      (f := fun j : Fin (N + 1) => normalComponent H v N j ⬝ᵥ normalComponent H v N j)
      (fun _ _ => vector_energy_nonneg _) (Finset.mem_univ j)
    have hvec : normalStemSampleWeight H v r ⬝ᵥ normalStemSampleWeight H v r ≤ B := by
      simpa only [B, normalComponent, j, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel] using hs
    rw [normalForcing, frob_neg_self]
    exact (offdiagLift_frob_le_of_mp_window v hγ hγ1 hG _).trans
      (mul_le_mul_of_nonneg_left hvec (by norm_num))
  have hh := finite_forcing_response_frob_le v hγ hγ1 hG _ _ N
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hB)
    (offdiag_normalInitial H v) (fun r _ => offdiag_normalForcing H v r) hi hE
  exact hh.trans_eq (by dsimp [B]; ring)

theorem normalComponent_isPolyFn (H : FramedCombination) (N : ℕ) (j : Fin (N + 1)) (r : Fin m) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => normalComponent H v N j r) := by
  unfold normalComponent
  by_cases hj : j.val = 0
  · simp only [hj, ite_true, signedNormalOccupiedSampleWeight]
    exact IsPolyFn.sum H.support (fun τ _ =>
      (show IsPolyFn (fun v : Fin m → Fin d → ℝ => normalOccupiedSampleWeight τ v r) from
        ⟨sourceNormalOccupiedPolynomial τ r, fun _ => rfl⟩).smul (H τ))
  · simp only [hj, ite_false, normalStemSampleWeight, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact IsPolyFn.sum H.support (fun τ _ =>
      (show IsPolyFn (fun v : Fin m → Fin d → ℝ =>
          normalOccupiedSampleWeight (FramedShape.stem (j.val - 1) τ.wrap) v r) from
        ⟨sourceNormalOccupiedPolynomial _ r, fun _ => rfl⟩).smul (H τ))

theorem normalComponent_energy_pow_integrable (H : FramedCombination) (N : ℕ)
    (j : Fin (N + 1)) (q : ℕ) :
    Integrable (fun v : Fin m → Fin d → ℝ =>
      (normalComponent H v N j ⬝ᵥ normalComponent H v N j) ^ q) (gaussianSample d m) := by
  apply IsPolyFn.integrable
  exact (IsPolyFn.sum Finset.univ (fun r _ =>
    (normalComponent_isPolyFn H N j r).mul (normalComponent_isPolyFn H N j r))).pow q

theorem normalMomentSum_integrable (H : FramedCombination) (N : ℕ) :
    Integrable (fun v : Fin m → Fin d → ℝ => normalMomentSum H v N) (gaussianSample d m) :=
  integrable_finsetSum _ (fun j _ => normalComponent_energy_pow_integrable H N j 16)

theorem normalMomentSum_nonneg (H : FramedCombination) (v : Fin m → Fin d → ℝ) (N : ℕ) :
    0 ≤ normalMomentSum H v N := Finset.sum_nonneg (fun _ _ => pow_nonneg (vector_energy_nonneg _) 16)

theorem normalOccupiedRawResponse_frob_sixteen_le_on_gate
    (H : FramedCombination) (v : Fin m → Fin d → ℝ) {γ : ℝ}
    (hγ : 1 / 4 ≤ γ) (hγ1 : γ ≤ 3 / 4)
    (hG : QFBound (offdiagGram v - (1 + γ) • (1 : Mat m))
      (2 * Real.sqrt γ * (1001 / 1000 : ℝ))) (N : ℕ) :
    frobInner (normalOccupiedRawResponse H v γ N) (normalOccupiedRawResponse H v γ N) ^ 16 ≤
      (4 : ℝ) ^ 16 * primitiveFrobConstant ^ 32 * (N + 1 : ℝ) ^ 79 * normalMomentSum H v N := by
  have he := normalOccupiedRawResponse_frob_le_component_sum H v hγ hγ1 hG N
  have hp := pow_le_pow_left₀ (frobInner_self_nonneg _) he 16
  have hj := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg
    (s := (Finset.univ : Finset (Fin (N + 1)))) (p := (16 : ℝ)) (by norm_num)
    (fun j _ => vector_energy_nonneg (normalComponent H v N j))
  norm_num only [show (16 : ℝ) - 1 = 15 by norm_num, Real.rpow_ofNat,
    Finset.card_univ, Fintype.card_fin] at hj
  simp only [Nat.cast_add, Nat.cast_one] at hj
  have hh := mul_le_mul_of_nonneg_left hj
    (show (0 : ℝ) ≤ ((4 * primitiveFrobConstant ^ 2) * (N + 1 : ℝ) ^ 4) ^ 16 by positivity)
  apply hp.trans
  generalize (N + 1 : ℝ) = t at hh ⊢
  convert hh using 1 <;> simp only [mul_pow, ← pow_mul, normalMomentSum]
  ring

end EllipsoidFitting.Graph.VerticalLongNormalOccupied

end

/-! ## `occupied_metadata` -/

section

open Matrix MeasureTheory Filter Asymptotics
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied
open OriginalEstimatesProof.CorePhysical
open Quantitative ProperRecursion OriginalEstimatesProof HorizontalMPEvolution MPInverse
  VerticalLongFiniteCoefficients VerticalCoarseEnvelope

/-- The full fixed32 normal-sector cost is a polynomial logarithmic cost
at the true long cap, uniformly over the original source budget. -/
theorem eventually_normalOccupied_metadata (κ : ℝ) (hκ : 0 ≤ κ) :
    ∀ᶠ d : ℕ in atTop, ∀ N Dv : ℕ,
      (rawVertexBudget N Dv : ℝ) ≤ Real.log (d : ℝ) →
      0 < d ∧
      (2 * (fixedWordCoreBase (32 * (Dv + mpLongInverseCap κ d N + 2)) : ℝ)) / d ≤ 1 / 2 ∧
      (4 : ℝ) ^ 16 * primitiveFrobConstant ^ 32 * (mpLongInverseCap κ d N + 1 : ℝ) ^ 80 *
        (65536 * (Dv + mpLongInverseCap κ d N + 2 : ℝ) ^ 3) ^ 32 ≤ (d : ℝ) / 64 := by
  let C : ℝ := (4 : ℝ) ^ 16 * primitiveFrobConstant ^ 32 * (κ + 3) ^ 80 *
    (65536 * (κ + 5) ^ 3) ^ 32
  have hs := (((Real.isLittleO_pow_log_id_atTop (n := 176)).const_mul_left (64 * C)).comp_tendsto
    tendsto_natCast_atTop_atTop).eventuallyLE
  have hl : ∀ᶠ d : ℕ in atTop, 1 ≤ Real.log (d : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [hs, hl, eventually_finiteCoefficient_metadata κ hκ] with d hs hl hmeta N Dv hbudget
  obtain ⟨hd, _hdim, hsmall, _hnum⟩ := hmeta N Dv hbudget
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hlog : 0 ≤ Real.log (d : ℝ) := by linarith only [hl]
  have hdim : 64 * C * Real.log (d : ℝ) ^ 176 ≤ (d : ℝ) :=
    (le_abs_self _).trans (by
      simpa only [Function.comp_def, id_eq, Real.norm_eq_abs, abs_of_nonneg hdR.le] using hs)
  have hcap := mpLongInverseCap_le_log_multiple_of_budget hκ hl hbudget
  have hDv : (Dv : ℝ) ≤ Real.log (d : ℝ) := by
    unfold rawVertexBudget at hbudget
    push_cast at hbudget
    nlinarith only [hbudget, Nat.cast_nonneg N (α := ℝ)]
  have hcap1 : (mpLongInverseCap κ d N + 1 : ℝ) ≤ (κ + 3) * Real.log (d : ℝ) := by
    nlinarith only [hcap, hl]
  have hW : (Dv + mpLongInverseCap κ d N + 2 : ℝ) ≤ (κ + 5) * Real.log (d : ℝ) := by
    nlinarith only [hDv, hcap, hl]
  have hnum : (4 : ℝ) ^ 16 * primitiveFrobConstant ^ 32 * (mpLongInverseCap κ d N + 1 : ℝ) ^ 80 *
      (65536 * (Dv + mpLongInverseCap κ d N + 2 : ℝ) ^ 3) ^ 32 ≤
      C * Real.log (d : ℝ) ^ 176 := by
    calc
      _ ≤ (4 : ℝ) ^ 16 * primitiveFrobConstant ^ 32 * ((κ + 3) * Real.log (d : ℝ)) ^ 80 *
          (65536 * ((κ + 5) * Real.log (d : ℝ)) ^ 3) ^ 32 := by gcongr
      _ = _ := by
        have hinner : (65536 * ((κ + 5) * Real.log (d : ℝ)) ^ 3) ^ 32 =
            (65536 * (κ + 5) ^ 3) ^ 32 * (Real.log (d : ℝ) ^ 3) ^ 32 := by
          rw [mul_pow (κ + 5) (Real.log (d : ℝ)) 3,
            show 65536 * ((κ + 5) ^ 3 * Real.log (d : ℝ) ^ 3) =
              (65536 * (κ + 5) ^ 3) * Real.log (d : ℝ) ^ 3 by simp only [mul_assoc], mul_pow]
        have he : Real.log (d : ℝ) ^ 176 =
            Real.log (d : ℝ) ^ 80 * (Real.log (d : ℝ) ^ 3) ^ 32 := by
          rw [← pow_mul, ← pow_add]
        rw [he, hinner, mul_pow (κ + 3) (Real.log (d : ℝ)) 80]
        dsimp only [C]
        generalize (65536 * (κ + 5) ^ 3) ^ 32 = b
        generalize (κ + 3) ^ 80 = a
        generalize primitiveFrobConstant ^ 32 = p
        generalize Real.log (d : ℝ) ^ 80 = l
        generalize (Real.log (d : ℝ) ^ 3) ^ 32 = r
        ring
  refine ⟨hd, hsmall, ?_⟩
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 64)).mpr
  calc
    _ ≤ (C * Real.log (d : ℝ) ^ 176) * 64 := mul_le_mul_of_nonneg_right hnum (by norm_num)
    _ = 64 * C * Real.log (d : ℝ) ^ 176 := by rw [mul_comm]; simp only [mul_assoc]
    _ ≤ _ := hdim

end EllipsoidFitting.Graph.VerticalLongNormalOccupied

end
