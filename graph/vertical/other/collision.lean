import graph.vertical.normal.occupied
import graph.vertical.normal.occupied_eventual
import graph.vertical.finite.forcing_eventual
import graph.vertical.newest_root_derivative
import graph.vertical.fresh.boundary
import graph.offdiag.schur.retained.insertion_lift_transfer

/-!
# Collision

This module collects the following parts, each in its own section:

- `collision_comparison_reduction`
- `collision_sector_split`
-/

/-! ## `collision_comparison_reduction` -/

section

open Matrix Polynomial Filter MeasureTheory Topology
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied
open Quantitative ProperRecursion OriginalEstimatesProof HorizontalMPEvolution
  CompressedLiftGram MPInverse MPInsertion VerticalInverse GramRankOne
  HorizontalSpaceSupport SourceSchurBudget VerticalRawEvaluation
  VerticalLongFiniteCoefficients VerticalRootPairGramWick.FreeInterval

theorem sixth_inverse_le_half_tail {d N Dv : ℕ} (hd : 2 ≤ d)
    (hbudget : (rawVertexBudget N Dv : ℝ) ≤ Real.log (d : ℝ)) :
    1 / (d : ℝ)^6 ≤ tailEnvelope (1/2 : ℝ) N := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hN : (N : ℝ) ≤ Real.log (d : ℝ) := by
    unfold rawVertexBudget at hbudget
    push_cast at hbudget
    nlinarith [Nat.cast_nonneg (α := ℝ) Dv, Nat.cast_nonneg (α := ℝ) N]
  have hlogHalf : -(1 : ℝ) ≤ Real.log (1/2 : ℝ) := by
    have hlogTwo := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    rw [show (1/2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
    linarith
  have hexp : Real.log (d : ℝ) * (-6) ≤ Real.log (1/2 : ℝ) * (N : ℝ) := by
    have hlog : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right hlogHalf (Nat.cast_nonneg N)]
  have hpow : (d : ℝ)^(-6 : ℝ) ≤ (1/2 : ℝ)^N := by
    rw [Real.rpow_def_of_pos hdpos, ← Real.rpow_natCast (1/2 : ℝ) N,
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1/2)]
    exact Real.exp_le_exp.mpr hexp
  have hdim : 1 / (d : ℝ)^6 = (d : ℝ)^(-6 : ℝ) := by
    rw [show (-6 : ℝ) = -(6 : ℝ) by norm_num, Real.rpow_neg hdpos.le,
      Real.rpow_ofNat, one_div]
  rw [hdim]
  exact hpow.trans (le_mul_of_one_le_left (by positivity)
    (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le N)))

end EllipsoidFitting.Graph.VerticalLongNormalOccupied

end

/-! ## `collision_sector_split` -/

section

open Matrix MeasureTheory
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied
open ProperRecursion CompressedLiftGram VerticalRepeatedRowSplit
  VerticalLongFiniteCoefficients MPForcedRecurrence FreshBoundaryPairContractions
  FreshBoundaryCovariance

variable {d m : ℕ}

noncomputable def sourceDerivativeInitial (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  boundaryInitialOf H (fun τ => offdiagLift v (sourceDerivativeWeight τ v))

noncomputable def sourceDerivativeInitialRawResponse (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) : Mat d :=
  rawPrimitiveConvolution v γ (forcingPrimitive (sourceDerivativeInitial H v) (fun _ => 0)) T

noncomputable def rootSingleCombinedForcing (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) : ℕ → Mat d
  | 0 => -(∑τ ∈ H.support, H τ • rootSingleBoundaryCollision τ v)
  | r+1 => -(∑τ ∈ H.support, H τ •
      rootSingleBoundaryCollision (FramedShape.stem r τ.wrap) v)

noncomputable def rootSingleCombinedRawResponse (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) : Mat d :=
  rawPrimitiveConvolution v γ (forcingPrimitive 0 (rootSingleCombinedForcing H v)) T

noncomputable def otherFreshInitial (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  boundaryInitialOf H (fun τ => otherFreshCoordinateCollision τ v)

noncomputable def otherFreshForcing (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) : ℕ → Mat d :=
  boundaryForcingOf H (fun τ => otherFreshCoordinateCollision τ v)

noncomputable def otherFreshRawResponse (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) : Mat d :=
  rawPrimitiveConvolution v γ (forcingPrimitive (otherFreshInitial H v) (otherFreshForcing H v)) T

theorem otherInitial_eq_derivative_boundary_fresh (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) :
    otherInitial H v = sourceDerivativeInitial H v +
      boundaryPairInitial H v + otherFreshInitial H v := by
  simp only [otherInitial, initialOtherCollision, sourceDerivativeInitial,
    boundaryPairInitial, otherFreshInitial, boundaryInitialOf,
    smul_add, Finset.sum_add_distrib]
  abel

/-- The newest-root return cancels before the later forcing is split.
The root term here contains exactly the two selected single-Hermite marks. -/
theorem otherForcing_eq_single_boundary_fresh (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (n : ℕ) :
    otherForcing H v n = rootSingleCombinedForcing H v n +
      boundaryPairForcing H v n + otherFreshForcing H v n := by
  cases n <;>
    simp only [otherForcing, verticalOtherCollision_eq_single_and_fresh,
      rootSingleCombinedForcing, boundaryPairForcing, otherFreshForcing, boundaryForcingOf,
      smul_add, Finset.sum_add_distrib] <;> abel

/-- An exact four-sector decomposition of the actual remaining raw
response. Every sector has its original initial value and forcing profile. -/
theorem otherCollisionRawResponse_eq_four_sectors (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) :
    otherCollisionRawResponse H v γ T = sourceDerivativeInitialRawResponse H v γ T +
      rootSingleCombinedRawResponse H v γ T + boundaryPairRawResponse H v γ T +
        otherFreshRawResponse H v γ T := by
  have hp (n : ℕ) : forcingPrimitive (otherInitial H v) (otherForcing H v) n =
      forcingPrimitive (sourceDerivativeInitial H v) (fun _ => 0) n +
        forcingPrimitive 0 (rootSingleCombinedForcing H v) n +
        forcingPrimitive (boundaryPairInitial H v) (boundaryPairForcing H v) n +
        forcingPrimitive (otherFreshInitial H v) (otherFreshForcing H v) n := by
    induction n with
    | zero =>
      simp only [forcingPrimitive_zero, add_zero]
      exact otherInitial_eq_derivative_boundary_fresh H v
    | succ n ih =>
      simp only [forcingPrimitive_succ, otherForcing_eq_single_boundary_fresh, ih]
      abel
  simp only [otherCollisionRawResponse, sourceDerivativeInitialRawResponse,
    rootSingleCombinedRawResponse, boundaryPairRawResponse, otherFreshRawResponse,
    rawPrimitiveConvolution, hp, map_add, smul_add, Finset.sum_add_distrib]

/-- The remaining comparison retains the literal used-row subtraction
and the literal fresh-coordinate-minus-insertion term. No estimate on
either displayed matrix is assumed by this algebraic identity. -/
theorem otherInsertionError_eq_explicit_sectors (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (L : ℕ) :
    otherCollisionRawResponse H v γ (L+2) -
        MPInsertion.actualFeatureInsertionLift v γ L (evaluateFramed v H) =
      sourceDerivativeInitialRawResponse H v γ (L+2) +
      rootSingleCombinedRawResponse H v γ (L+2) +
      unrestrictedBoundaryPairRawResponse H v γ (L+2) -
      usedRowsBoundaryPairRawResponse H v γ (L+2) +
      (otherFreshRawResponse H v γ (L+2) -
        MPInsertion.actualFeatureInsertionLift v γ L (evaluateFramed v H)) := by
  rw [otherCollisionRawResponse_eq_four_sectors, boundaryPairRawResponse_eq_unrestricted_sub_used]
  abel

end EllipsoidFitting.Graph.VerticalLongNormalOccupied

end
