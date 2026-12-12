import graph.vertical.root.pair.selected.response
import graph.vertical.newest_root_derivative
import graph.vertical.root.pair.selected.probability

/-!
# Response

This module collects the following parts, each in its own section:

- `boundary`
- `response`
-/

/-! ## `boundary` -/

section

open Matrix MeasureTheory Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.Selected
open InitialWrapHermite CompressedLiftGram VerticalLongNormalOccupied
variable {d m : ℕ}

 theorem sectorCollision_entry (τ : FramedShape) (k : Fin 3)
    (v : Fin m → Fin d → ℝ) (i j : Fin d) :
    sectorCollision τ k v i j = if i=j then 0 else
      ∑S : Fin (τ.squares+1) ↪ Fin m, ∑C : Fin (τ.interior+4) ↪ Fin d,
        v (S 0) i * v (S 0) j * (VerticalRootPairWick.coefficient d k *
          VerticalRootPairSampleWick.termProduct τ k v S C) := by
  simp only [sectorCollision, sectorSampleWeight, map_sum, map_smul, offdiagLift_eq_sum,
    Matrix.sum_apply, Matrix.smul_apply, Pi.single_apply, smul_eq_mul,
    offdiagFeature, offdiagProjection_apply, SeedAlgebra.seedOffDiag, vecMulVec_apply]
  by_cases hij : i=j
  · simp only [hij, ite_true, mul_zero, Finset.sum_const_zero]
  · simp only [ite_eq_right hij]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro S _
    apply Finset.sum_congr rfl
    intro C _
    ring

/-- Exactly the two one-Hermite sectors from the literal newest-root
boundary differentiation; no branch or diagonal term is suppressed. -/
 theorem rootSingleBoundaryCollision_eq_sectorCollision (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) :
    rootSingleBoundaryCollision τ v = sectorCollision τ 1 v + sectorCollision τ 2 v := by
  ext i j
  rw [Matrix.add_apply, sectorCollision_entry, sectorCollision_entry]
  by_cases hij : i=j
  · simp [rootSingleBoundaryCollision, hij]
  · simp only [rootSingleBoundaryCollision, ite_eq_right hij, ←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro S _
    apply Finset.sum_congr rfl
    intro C _
    rw [VerticalRootPairSampleWick.termProduct_factor,
      VerticalRootPairSampleWick.termProduct_factor]
    norm_num [VerticalRootPairWick.coefficient, VerticalRootPairWick.coefficientPower,
      VerticalRootPairSampleWick.extraDegree, VerticalRootPairSampleWick.extraCoordinate,
      Fin.prod_univ_succ, sampleHermite_zero, sampleHermite_one]
    ring

end EllipsoidFitting.Graph.VerticalRootPairGramWick.Selected

end

/-! ## `response` -/

section

open Matrix MeasureTheory Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.Selected
open InitialWrapHermite CompressedLiftGram VerticalLongNormalOccupied
open HorizontalMPEvolution MPInverse ProperRecursion
variable {d m : ℕ}

noncomputable def singleBoundarySelector (k : Fin 3) : ℝ := if k=0 then 0 else 1

theorem singleBoundarySelector_abs_le_one (k : Fin 3) : |singleBoundarySelector k| ≤ 1 := by
  unfold singleBoundarySelector
  split_ifs <;> norm_num

 theorem singleBoundarySelector_collision (τ : FramedShape) (v : Fin m → Fin d → ℝ) :
    (∑k : Fin 3, singleBoundarySelector k • sectorCollision τ k v) =
      rootSingleBoundaryCollision τ v := by
  rw [rootSingleBoundaryCollision_eq_sectorCollision]
  norm_num [singleBoundarySelector, Fin.sum_univ_succ]

/-- This is the actual primitive response of the two literal newest-root
single-Hermite terms, with the same source-depth triangle as the old raw
root-pair response. No extra prefix of primitive polynomials is inserted. -/
 theorem selectedRawResponse_single_eq (σ : FramedShape) (γ : ℝ) (N : ℕ)
    (v : Fin m → Fin d → ℝ) :
    selectedRawResponse σ singleBoundarySelector γ N v =
      ∑r : Fin (N+1), (-1 : ℝ)^r.val •
        aeval (WrapTelescope.offdiagLiftConstraint v) (rawMPPrimitivePolynomial γ (N-r.val))
          (rootSingleBoundaryCollision (FramedShape.stem r.val σ.wrap) v) := by
  simp only [selectedRawResponse, sectorRawResponse, sectorPolynomialResponse,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [←singleBoundarySelector_collision, map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul, smul_smul, mul_comm]

 theorem selectedRawCombination_single_eq (H : FramedCombination) (γ : ℝ) (N : ℕ)
    (v : Fin m → Fin d → ℝ) :
    selectedRawCombination H singleBoundarySelector γ N v =
      ∑τ∈H.support, H τ •
        (∑r : Fin (N+1), (-1 : ℝ)^r.val •
          aeval (WrapTelescope.offdiagLiftConstraint v) (rawMPPrimitivePolynomial γ (N-r.val))
            (rootSingleBoundaryCollision (FramedShape.stem r.val τ.wrap) v)) := by
  simp only [selectedRawCombination, selectedRawResponse_single_eq]

end EllipsoidFitting.Graph.VerticalRootPairGramWick.Selected

end
