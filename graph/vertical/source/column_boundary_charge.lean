import graph.horizontal.source
import graph.vertical.gram_column_number

/-!
# Column boundary charge

This module collects the following parts, each in its own section:

- `geometric_budget`: Exact fixed-source payment for geometric gap summation. This retains the actual terminal half-base damping and original2^(5S) enumeration factor. The only extra exponential depends on the non-source b
- `column_boundary_charge`
-/

/-! ## `geometric_budget` -/

section

/-! Exact fixed-source payment for geometric gap summation. This retains
the actual terminal half-base damping and original2^(5S) enumeration
factor. The only extra exponential depends on the non-source budget. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open HorizontalSpaceSupport

private theorem geometric_gap_half_base_le (B n : ℕ) (hB : 2*n ≤ B) :
    (1/2 : ℝ)^B*7^(2*n) ≤ (49/4 : ℝ)^n := by
  have he : B=2*n+(B-2*n):=by omega
  have hh : (1/2 : ℝ)^(B-2*n) ≤ 1:=pow_le_one₀ (by norm_num) (by norm_num)
  have hp : (1/2 : ℝ)^(2*n)*7^(2*n)=(49/4 : ℝ)^n := by
    rw [←mul_pow,pow_mul]
    norm_num
  calc
    _=((1/2 : ℝ)^(2*n)*7^(2*n))*(1/2 : ℝ)^(B-2*n) := by
      conv_lhs => rw [he,pow_add]
      ring
    _ ≤ ((1/2 : ℝ)^(2*n)*7^(2*n))*1:=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _=_:=by rw [mul_one,hp]

/-- A geometric cost7 per gap is compatible with the SAME fixed source
budget. Terminal damping is used before enlarging its actual index range. -/
theorem source_count_geometric_half_base_sq_le
    (S B n D : ℕ) (hB : 2*n ≤ B) (hbudget : B ≤ 8*S+2*D) :
    ((2 : ℝ)^(5*S))^2*(1/2 : ℝ)^B*7^(2*n) ≤
      (3 : ℝ)^(18*S)*(49/4 : ℝ)^D := by
  have hn : n ≤ 4*S+D:=by omega
  have hg:=geometric_gap_half_base_le B n hB
  have hp : (49/4 : ℝ)^n ≤ (49/4 : ℝ)^(4*S+D):=
    pow_le_pow_right₀ (by norm_num) hn
  have hs : ((2 : ℝ)^(5*S))^2=(2 : ℝ)^(10*S) := by
    rw [←pow_mul]
    congr 1
    omega
  have hnum : (2 : ℝ)^10*(49/4 : ℝ)^4=(4802 : ℝ)^2:=by norm_num
  have hc : (2 : ℝ)^(10*S)*(49/4 : ℝ)^(4*S)=(4802 : ℝ)^(2*S) := by
    calc
      _=((2 : ℝ)^10*(49/4 : ℝ)^4)^S := by
        rw [mul_pow,←pow_mul,←pow_mul]
      _=_:=by rw [hnum,←pow_mul]
  have hbase : (4802 : ℝ)^(2*S) ≤ (3 : ℝ)^(18*S) := by
    calc
      _ ≤ ((3 : ℝ)^9)^(2*S):=pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _=_:=by rw [←pow_mul];congr 1;omega
  calc
    _=((2 : ℝ)^(5*S))^2*((1/2 : ℝ)^B*7^(2*n)):=by ring
    _ ≤ ((2 : ℝ)^(5*S))^2*(49/4 : ℝ)^n:=
      mul_le_mul_of_nonneg_left hg (sq_nonneg _)
    _ ≤ ((2 : ℝ)^(5*S))^2*(49/4 : ℝ)^(4*S+D):=
      mul_le_mul_of_nonneg_left hp (sq_nonneg _)
    _=((2 : ℝ)^(10*S)*(49/4 : ℝ)^(4*S))*(49/4 : ℝ)^D:=by rw [hs,pow_add];ring
    _ ≤ _:=by rw [hc];exact mul_le_mul_of_nonneg_right hbase (by positivity)

/-- The square allocation is derived from the actual proper horizontal
source vertex count. It does not replace the source budget by the long cap. -/
theorem properHorizontalFamily_source_count_geometric_half_base_sq_le
    {K : ℕ} (σ : Fin K→ FramedShape) (hσ : ∀b,ProperHorizontalShape (σ b))
    (Dv : ℕ) (hDv : ∀b,(σ b).toShape.vertexCount ≤ Dv)
    (B n D : ℕ) (hB : 2*n ≤ B)
    (hbudget : B ≤ 8*(∑b : Fin K,(σ b).squares)+2*D) :
    ((2 : ℝ)^(5*(∑b : Fin K,(σ b).squares)))^2*(1/2 : ℝ)^B*7^(2*n) ≤
      (3 : ℝ)^(6*(K*Dv))*(49/4 : ℝ)^D := by
  have hs:=properHorizontalFamily_square_vertex_budget σ hσ Dv hDv
  have he : 18*(∑b : Fin K,(σ b).squares) ≤ 6*(K*Dv):=by omega
  exact (source_count_geometric_half_base_sq_le _ B n D hB hbudget).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) he) (by positivity))

end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end

/-! ## `column_boundary_charge` -/

section

open Polynomial Matrix MeasureTheory
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MPInsertion.GaussianIBP
open GaussianPolynomialEnergy
variable {d m : ℕ}

/-- Column degree1 occurs exactly at the two actual source boundary labels;
all other occupied source columns have degree2. -/
 theorem columnOccupancy_sourceLabel_boundary_charge (τ : FramedShape) (hτ : τ.RegularColumns)
    (s : Fin τ.squares ↪ Fin m) (c : Fin (τ.interior+2) ↪ Fin d) (a : Fin d) :
    columnOccupancyLinear a (sourceLabelPolynomial τ s c)=
      (1/2 : ℝ) • (columnNumberOperator a (sourceLabelPolynomial τ s c)+
        (if c 0=a then sourceLabelPolynomial τ s c else 0)+
        (if c 1=a then sourceLabelPolynomial τ s c else 0)) := by
  by_cases ha : a∈Set.range c
  · obtain ⟨e,rfl⟩:=ha
    rw [columnOccupancy_sourceLabel τ hτ,columnNumberOperator_sourceLabel_at,
      source_columnDegree_one_or_two τ hτ,ite_eq_left ⟨e,rfl⟩]
    simp only [c.injective.eq_iff]
    by_cases he : e.val<2
    · have he01 : e=0 ∨ e=1 := by
        have hone : (1 : Fin (τ.interior+2)).val=1 := by
          change 1%(τ.interior+2)=1
          rw [Nat.mod_eq_of_lt (by omega : 1<τ.interior+2)]
        have hzero : (0 : Fin (τ.interior+2)).val=0:=by simp only [Fin.val_zero]
        have hh : e.val=0 ∨ e.val=1:=by omega
        exact hh.elim (fun h=>Or.inl (Fin.ext (h.trans hzero.symm)))
          (fun h=>Or.inr (Fin.ext (h.trans hone.symm)))
      rcases he01 with rfl|rfl <;> norm_num at he ⊢ <;> module
    · have h0 : (0 : Fin (τ.interior+2))≠e := by
        intro h
        subst e
        simp at he
      have h1 : (1 : Fin (τ.interior+2))≠e := by
        intro h
        have hone : (1 : Fin (τ.interior+2)).val=1 := by
          change 1%(τ.interior+2)=1
          rw [Nat.mod_eq_of_lt (by omega : 1<τ.interior+2)]
        subst e
        rw [hone] at he
        omega
      simp only [ite_eq_right he,ite_eq_right h0,ite_eq_right h1,add_zero]
      module
  · have h0 : c (0 : Fin (τ.interior+2))≠a:=fun h=>ha ⟨0,h⟩
    have h1 : c (1 : Fin (τ.interior+2))≠a:=fun h=>ha ⟨1,h⟩
    rw [columnOccupancy_sourceLabel τ hτ,columnNumberOperator_sourceLabel_fresh τ s c a ha]
    simp only [ite_eq_right ha,ite_eq_right h0,ite_eq_right h1,add_zero,smul_zero]

/-- The ACTUAL framed-source occupancy operator is only first order in the
column number operator, plus its two literal matrix boundary charges.
This identity removes fourth derivatives from its response commutator. -/
 theorem columnOccupancy_actual_source_boundary_charge (τ : FramedShape) (hτ : τ.RegularColumns)
    (a i j : Fin d) :
    columnOccupancyLinear a (τ.toShape.matrixPolynomial d m i j)=
      (1/2 : ℝ) • (columnNumberOperator a (τ.toShape.matrixPolynomial d m i j)+
        (if i=a then τ.toShape.matrixPolynomial d m i j else 0)+
        (if j=a then τ.toShape.matrixPolynomial d m i j else 0)) := by
  let B : SamplePoly d m →ₗ[ℝ] SamplePoly d m:=
    (if i=a then LinearMap.id else 0)+(if j=a then LinearMap.id else 0)
  let L : SamplePoly d m →ₗ[ℝ] SamplePoly d m:=
    columnOccupancyLinear a-(1/2 : ℝ) • columnNumberLinear a-(1/2 : ℝ) • B
  have hpoly : τ.toShape.matrixPolynomial d m i j=
      ∑s : Fin τ.squares ↪ Fin m,∑c : Fin (τ.interior+2) ↪ Fin d,
        if c 0=i ∧ c 1=j then sourceLabelPolynomial τ s c else 0 := by
    have h:=congrArg (fun K : PolyMat (Fin m × Fin d) d=>K i j)
      (source_matrixPolynomial_eq_label_singles (d:=d) (m:=m) τ)
    simpa only [Matrix.sum_apply,Matrix.single_apply] using h
  have hL : L (τ.toShape.matrixPolynomial d m i j)=0 := by
    rw [hpoly,map_sum]
    apply Finset.sum_eq_zero
    intro s _
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro c _
    by_cases hc : c 0=i ∧ c 1=j
    · rw [ite_eq_left hc]
      have h:=columnOccupancy_sourceLabel_boundary_charge τ hτ s c a
      rw [hc.1,hc.2] at h
      change columnOccupancyLinear a (sourceLabelPolynomial τ s c)-
        (1/2 : ℝ) • columnNumberOperator a (sourceLabelPolynomial τ s c)-
        (1/2 : ℝ) • B (sourceLabelPolynomial τ s c)=0
      simp only [B,LinearMap.add_apply]
      by_cases hi : i=a <;> by_cases hj : j=a <;>
        simp only [hi,hj,ite_true,ite_false,LinearMap.id_apply,LinearMap.zero_apply] at h ⊢ <;>
        linear_combination (norm:=module) h
    · rw [ite_eq_right hc,map_zero]
  change columnOccupancyLinear a (τ.toShape.matrixPolynomial d m i j)-
    (1/2 : ℝ) • columnNumberOperator a (τ.toShape.matrixPolynomial d m i j)-
    (1/2 : ℝ) • B (τ.toShape.matrixPolynomial d m i j)=0 at hL
  simp only [B,LinearMap.add_apply] at hL
  by_cases hi : i=a <;> by_cases hj : j=a <;>
    simp only [hi,hj,ite_true,ite_false,LinearMap.id_apply,LinearMap.zero_apply] at hL ⊢ <;>
    linear_combination (norm:=module) hL

end EllipsoidFitting.Graph.MPInsertion.GaussianIBP

end
