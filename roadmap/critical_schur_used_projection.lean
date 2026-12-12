import proof.vertical.initial_used_column
import graph.vertical.fresh.coordinate

open MeasureTheory Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.VerticalPolynomial
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof GaussianPolynomialEnergy
  MPInsertion.GaussianIBP RemainingScaffold.VerticalLong.SingleHitDefect RemainingScaffold.InitialUsedColumn
  SeedFirstWrapContractions

private noncomputable def reverseSingleMask {d m : ℕ} (r : Fin m) (a : Fin d) :
    SamplePoly d m →ₗ[ℝ] SamplePoly d m :=
  (columnOccupancyLinear a).comp (LinearMap.id-rowOccupancyLinear r)

private theorem single_mask_adjoint {d m : ℕ} (r : Fin m) (a : Fin d) (P Q : SamplePoly d m) :
    expectation d m (singleMaskLinear r a P*Q)=expectation d m (P*reverseSingleMask r a Q) := by
  simp only [singleMaskLinear,reverseSingleMask,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply,
    map_sub,sub_mul,mul_sub]
  rw [expectation_rowOccupancy_mul,expectation_columnOccupancy_mul,expectation_columnOccupancy_mul]

set_option maxHeartbeats 800000 in
private theorem reversed_single_mask_shape {d m : ℕ} (τ : FramedShape) (hr : τ.DegreeFourRows)
    (hc : τ.RegularColumns) (r : Fin m) (a i j : Fin d) :
    let P := τ.toShape.matrixPolynomial d m i j
    reverseSingleMask r a (singleMaskLinear r a P)=singleMaskLinear r a P := by
  dsimp only
  rw [source_matrixPolynomial_eq_label_singles]
  simp only [Matrix.sum_apply,map_sum]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro c _
  simp only [Matrix.single_apply]
  split_ifs
  · rw [singleMaskLinear_sourceLabel τ hr hc]
    split_ifs with h
    · simp only [reverseSingleMask,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply,
        rowOccupancy_sourceLabel τ hr,if_neg h.1,sub_zero,columnOccupancy_sourceLabel τ hc,if_pos h.2]
    · exact map_zero _
  · simp only [map_zero]

/-- Removing a fixed row and requiring a fixed occupied column is an L² contraction
on the actual supported signed source, with constant one at arbitrary source degree. -/
theorem used_single_mask_second {d m : ℕ} (H : FramedCombination)
    (hr : ∀τ∈H.support,τ.DegreeFourRows) (hc : ∀τ∈H.support,τ.RegularColumns)
    (r : Fin m) (a i j : Fin d) :
    let P := framedPolynomial d m H i j
    expectation d m ((singleMaskLinear r a P)^2) ≤ expectation d m (P^2) := by
  intro P
  let Q := singleMaskLinear r a P
  have hid : reverseSingleMask r a Q = Q := by
    dsimp only [Q,P,framedPolynomial,Finsupp.linearCombination_apply,Finsupp.sum]
    simp only [Matrix.sum_apply,Matrix.smul_apply,map_sum,map_smul]
    exact Finset.sum_congr rfl fun τ ht => congrArg (fun z => H τ • z)
      (reversed_single_mask_shape τ (hr τ ht) (hc τ ht) r a i j)
  have hPQ : expectation d m (Q^2)=expectation d m (P*Q) := by
    simpa only [sq,hid] using single_mask_adjoint r a P Q
  have hn := expectation_square_nonneg (P-Q)
  have hpq : (P-Q)^2=P^2-(P*Q+P*Q)+Q^2 := by ring
  rw [hpq,map_add,map_sub,map_add,←hPQ] at hn
  linarith only [hn]

end EllipsoidFitting.Roadmap.VerticalPolynomial
