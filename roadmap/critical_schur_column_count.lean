import roadmap.critical_schur_used_projection
import graph.gaussian.quadratic_double_derivative

open MeasureTheory Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.VerticalPolynomial
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof GaussianPolynomialEnergy
  GaussianMehler MPInsertion.GaussianIBP RemainingScaffold.VerticalLong.SingleHitDefect
  RemainingScaffold.InitialUsedColumn SeedFirstWrapContractions
variable {d m : ℕ}

private theorem column_mask_shape_fixed (τ : FramedShape) (hc : τ.RegularColumns)
    (a i j : Fin d) :
    let P := τ.toShape.matrixPolynomial d m i j
    columnOccupancyLinear a (columnOccupancyLinear a P) = columnOccupancyLinear a P := by
  dsimp only;rw [source_matrixPolynomial_eq_label_singles]
  simp only [Matrix.sum_apply,map_sum]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro c _
  simp only [Matrix.single_apply]
  split_ifs
  · rw [columnOccupancy_sourceLabel τ hc]
    split_ifs with h
    · exact (columnOccupancy_sourceLabel τ hc s c a).trans (if_pos h)
    · exact map_zero _
  · simp only [map_zero]

private theorem fresh_mask_le_column (H : FramedCombination) (hr : ∀τ∈H.support,τ.DegreeFourRows)
    (hc : ∀τ∈H.support,τ.RegularColumns) (r : Fin m) (a i j : Fin d) :
    let P := framedPolynomial d m H i j
    expectation d m ((singleMaskLinear r a P)^2) ≤ expectation d m ((columnOccupancyLinear a P)^2) := by
  intro P
  let C := columnOccupancyLinear a P
  let Q := singleMaskLinear r a P
  have hz : rowOccupancyLinear r Q=0 := by
    change (1/4:ℝ) • rowNumberOperator r (singleMaskLinear r a (framedPolynomial d m H i j))=0
    simp only [rowNumberOperator,singleMaskLinear_framed_derivative_zero H hr hc,
      map_zero,mul_zero,smul_zero,sub_zero,Finset.sum_const_zero]
  have he : expectation d m (Q^2)=expectation d m (C*Q) := by
    rw [sq]
    calc
      expectation d m (Q*Q) = expectation d m ((C-rowOccupancyLinear r C)*Q) := rfl
      _ = _ := by rw [sub_mul,map_sub,expectation_rowOccupancy_mul,hz,mul_zero,map_zero,sub_zero]
  have h := expectation_square_nonneg (C-Q)
  rw [show (C-Q)^2=C^2-(C*Q+C*Q)+Q^2 by ring,map_add,map_sub,map_add,←he] at h
  linarith only [h]

/-- The signed Gaussian number operator pays for every occupied physical column,
including mixtures of different total Hermite orders. -/
theorem column_occupancy_bound (H : FramedCombination)
    (hc : ∀τ∈H.support,τ.RegularColumns) (i j : Fin d) :
    let P := framedPolynomial d m H i j
    (∑a,expectation d m ((columnOccupancyLinear a P)^2)) ≤
      (3/2:ℝ)*expectation d m (P*numberOperator P) := by
  intro P
  have hcol (a : Fin d) : columnOccupancyLinear a (columnOccupancyLinear a P)=columnOccupancyLinear a P := by
    dsimp only [P,framedPolynomial,Finsupp.linearCombination_apply,Finsupp.sum]
    simp only [Matrix.sum_apply,Matrix.smul_apply,map_sum,map_smul]
    exact Finset.sum_congr rfl fun τ h => congrArg (fun z=>H τ • z) (column_mask_shape_fixed τ (hc τ h) a i j)
  have hstep (a : Fin d) : expectation d m ((columnOccupancyLinear a P)^2) ≤
      (3/2:ℝ)*expectation d m (P*columnNumberOperator a P) := by
    rw [sq,expectation_columnOccupancy_mul,hcol]
    change expectation d m (P*((1/2:ℝ) • ((3:ℝ) • columnNumberOperator a P-
      columnNumberOperator a (columnNumberOperator a P))))≤_
    rw [mul_smul_comm,mul_sub,mul_smul_comm,map_smul,map_sub,map_smul,←expectation_columnNumber_mul a P (columnNumberOperator a P)]
    simp only [smul_eq_mul]
    linarith only [show 0≤ expectation d m (columnNumberOperator a P*columnNumberOperator a P) by
      simpa only [sq] using expectation_square_nonneg (columnNumberOperator a P)]
  have hs : (∑a : Fin d,columnNumberOperator a P)=numberOperator P := by
    simp only [columnNumberOperator,numberOperator,Fintype.sum_prod_type]
    rw [Finset.sum_comm]
  apply (Finset.sum_le_sum (s:=Finset.univ) fun a _=>hstep a).trans_eq
  rw [←Finset.mul_sum,←map_sum,←Finset.mul_sum,hs]

/-- The sum over physical columns of their occupancy projections costs at most
three halves of the actual total Hermite order. -/
theorem occupied_column_second (H : FramedCombination)
    (hc : ∀τ∈H.support,τ.RegularColumns) (i j : Fin d) (n : ℕ)
    (hN : framedPolynomial d m H i j∈chaosSubmodule d n) :
    let P := framedPolynomial d m H i j
    (∑a,expectation d m ((columnOccupancyLinear a P)^2))≤(3/2:ℝ)*n*expectation d m (P^2) := by
  intro P
  apply (column_occupancy_bound H hc i j).trans_eq
  rw [chaos_number n P hN,mul_smul_comm,map_smul,smul_eq_mul,sq]
  ring

/-- A signed source and its order-weighted companion control all fresh-row,
occupied-column projections. This form does not require a homogeneous input. -/
theorem mixed_used_mask_column_count (H : FramedCombination) (hr : ∀τ∈H.support,τ.DegreeFourRows)
    (hc : ∀τ∈H.support,τ.RegularColumns) (r : Fin m) (i j : Fin d) :
    let P := framedPolynomial d m H i j
    (∑a,expectation d m ((singleMaskLinear r a P)^2))≤
      (3/4:ℝ)*(expectation d m (P^2)+expectation d m ((numberOperator P)^2)) := by
  intro P
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun a _ => fresh_mask_le_column H hr hc r a i j)).trans
  apply (column_occupancy_bound H hc i j).trans
  have h:=expectation_square_nonneg (P-numberOperator P)
  rw [show (P-numberOperator P)^2=P^2-(P*numberOperator P+P*numberOperator P)+(numberOperator P)^2 by ring,
    map_add,map_sub,map_add] at h
  linarith only [h]

/-- Summing the fresh-row, used-column restrictions over every physical column
costs the total Hermite order, independently of ambient matrix dimension. -/
theorem used_mask_column_count (H : FramedCombination) (hr : ∀τ∈H.support,τ.DegreeFourRows)
    (hc : ∀τ∈H.support,τ.RegularColumns) (r : Fin m) (i j : Fin d) (n : ℕ)
    (hN : framedPolynomial d m H i j∈chaosSubmodule d n) :
    let P := framedPolynomial d m H i j
    (∑a,expectation d m ((singleMaskLinear r a P)^2))≤(3/2:ℝ)*n*expectation d m (P^2) := by
  intro P
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun a _ => fresh_mask_le_column H hr hc r a i j)).trans
  exact occupied_column_second H hc i j n hN

end EllipsoidFitting.Roadmap.VerticalPolynomial
