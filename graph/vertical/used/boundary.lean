import graph.vertical.finite.forcing
import graph.vertical.fresh.boundary
import graph.vertical.row.number

/-!
# Boundary

This module collects the following parts, each in its own section:

- `boundary_metadata`
- `boundary_normal_order`
-/

/-! ## `boundary_metadata` -/

section

open Matrix MeasureTheory Filter Asymptotics
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.FreshBoundaryUsedRows
open OriginalEstimatesProof.CorePhysical
open Quantitative ProperRecursion OriginalEstimatesProof HorizontalMPEvolution MPInverse
  VerticalLongFiniteCoefficients VerticalCoarseEnvelope

/-- The full fixed32 used-row boundary cost is a polynomial logarithmic cost
at the true long cap, uniformly over the original source budget. -/
theorem eventually_usedRowsBoundary_metadata (κ : ℝ) (hκ : 0 ≤ κ) :
    ∀ᶠ d : ℕ in atTop, ∀ N Dv : ℕ,
      (rawVertexBudget N Dv : ℝ) ≤ Real.log (d : ℝ) →
      0 < d ∧
      Dv+3*(mpLongInverseCap κ d N+2)+1≤ d ∧
      (2 * (fixedWordCoreBase (32 * (Dv + mpLongInverseCap κ d N + 2)) : ℝ)) / d ≤ 1 / 2 ∧
      primitiveFrobConstant ^ 32 * (mpLongInverseCap κ d N + 1 : ℝ) ^ 80 *
        ((2 : ℝ)^64 * (Dv + mpLongInverseCap κ d N + 2 : ℝ) ^ 4) ^ 32 ≤ (d : ℝ) / 64 := by
  let C : ℝ := primitiveFrobConstant ^ 32 * (κ + 3) ^ 80 *
    ((2 : ℝ)^64 * (κ + 5) ^ 4) ^ 32
  have hs := (((Real.isLittleO_pow_log_id_atTop (n := 208)).const_mul_left (64 * C)).comp_tendsto
    tendsto_natCast_atTop_atTop).eventuallyLE
  have hl : ∀ᶠ d : ℕ in atTop, 1 ≤ Real.log (d : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [hs, hl, eventually_finiteCoefficient_metadata κ hκ] with d hs hl hmeta N Dv hbudget
  obtain ⟨hd, _hdim, hsmall, _hnum⟩ := hmeta N Dv hbudget
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hlog : 0 ≤ Real.log (d : ℝ) := by linarith only [hl]
  have hdim : 64 * C * Real.log (d : ℝ) ^ 208 ≤ (d : ℝ) :=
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
  have hnum : primitiveFrobConstant ^ 32 * (mpLongInverseCap κ d N + 1 : ℝ) ^ 80 *
      ((2 : ℝ)^64 * (Dv + mpLongInverseCap κ d N + 2 : ℝ) ^ 4) ^ 32 ≤
      C * Real.log (d : ℝ) ^ 208 := by
    calc
      _ ≤ primitiveFrobConstant ^ 32 * ((κ + 3) * Real.log (d : ℝ)) ^ 80 *
          ((2 : ℝ)^64 * ((κ + 5) * Real.log (d : ℝ)) ^ 4) ^ 32 := by gcongr
      _ = _ := by
        have hinner : ((2 : ℝ)^64 * ((κ + 5) * Real.log (d : ℝ)) ^ 4) ^ 32 =
            ((2 : ℝ)^64 * (κ + 5) ^ 4) ^ 32 * (Real.log (d : ℝ) ^ 4) ^ 32 := by
          rw [mul_pow (κ + 5) (Real.log (d : ℝ)) 4,
            show (2 : ℝ)^64 * ((κ + 5) ^ 4 * Real.log (d : ℝ) ^ 4) =
              ((2 : ℝ)^64 * (κ + 5) ^ 4) * Real.log (d : ℝ) ^ 4 by simp only [mul_assoc], mul_pow]
        have he : Real.log (d : ℝ) ^ 208 =
            Real.log (d : ℝ) ^ 80 * (Real.log (d : ℝ) ^ 4) ^ 32 := by
          rw [← pow_mul, ← pow_add]
        rw [he, hinner, mul_pow (κ + 3) (Real.log (d : ℝ)) 80]
        dsimp only [C]
        generalize ((2 : ℝ)^64 * (κ + 5) ^ 4) ^ 32 = b
        generalize (κ + 3) ^ 80 = a
        generalize primitiveFrobConstant ^ 32 = p
        generalize Real.log (d : ℝ) ^ 80 = l
        generalize (Real.log (d : ℝ) ^ 4) ^ 32 = r
        ring
  refine ⟨hd, _hdim, hsmall, ?_⟩
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 64)).mpr
  calc
    _ ≤ (C * Real.log (d : ℝ) ^ 208) * 64 := mul_le_mul_of_nonneg_right hnum (by norm_num)
    _ = 64 * C * Real.log (d : ℝ) ^ 208 := by rw [mul_comm]; simp only [mul_assoc]
    _ ≤ _ := hdim

end EllipsoidFitting.Graph.FreshBoundaryUsedRows

end

/-! ## `boundary_normal_order` -/

section

open Matrix Polynomial MeasureTheory
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.FreshBoundaryUsedRows
open MPInsertion.GaussianIBP GaussianPolynomialEnergy ProperRecursion OriginalEstimatesProof
  FreshBoundaryCovariance PairLinearization
variable {d m : ℕ}

noncomputable def boundaryH2Polynomial (r : Fin m) (i : Fin d) : SamplePoly d m :=
  MvPolynomial.X (r,i)^2-MvPolynomial.C ((d : ℝ)⁻¹)

theorem boundaryH2_mul_normal (r : Fin m) (i : Fin d) (Q : SamplePoly d m) :
    boundaryH2Polynomial r i*Q=
      gaussianCreation (r,i) (gaussianCreation (r,i) Q)+
      (2*(d : ℝ)⁻¹) • gaussianCreation (r,i) (MvPolynomial.pderiv (r,i) Q)+
      ((d : ℝ)⁻¹)^2 • MvPolynomial.pderiv (r,i) (MvPolynomial.pderiv (r,i) Q) :=by
  unfold boundaryH2Polynomial gaussianCreation
  simp only [map_sub,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_C,
    MvPolynomial.pderiv_X_self,one_mul,MvPolynomial.smul_eq_C_mul,map_mul,map_pow,map_ofNat]
  ring

private theorem pderiv_boundaryH2_mul (r : Fin m) (i j : Fin d) (hij : i≠j)
    (Q : SamplePoly d m) :
    MvPolynomial.pderiv (r,i) (boundaryH2Polynomial r j*Q)=
      boundaryH2Polynomial r j*MvPolynomial.pderiv (r,i) Q :=by
  have hji : (r,j)≠(r,i) :=fun h=>hij (congrArg Prod.snd h).symm
  have hz : MvPolynomial.pderiv (r,i) (boundaryH2Polynomial (d:=d) r j)=0 :=by
    unfold boundaryH2Polynomial
    simp only [map_sub,Derivation.leibniz_pow,MvPolynomial.pderiv_X_of_ne hji,
      smul_zero,MvPolynomial.pderiv_C,sub_zero]
  rw [MvPolynomial.pderiv_mul,hz,zero_mul,zero_add]

noncomputable def doubleBoundaryNormal (r : Fin m) (i j : Fin d) (Q : SamplePoly d m) : SamplePoly d m :=
  gaussianCreation (r,i) (gaussianCreation (r,i) (gaussianCreation (r,j) (gaussianCreation (r,j) Q)))+
  (2*(d : ℝ)⁻¹) • gaussianCreation (r,i) (gaussianCreation (r,j) (gaussianCreation (r,j)
    (MvPolynomial.pderiv (r,i) Q)))+
  ((d : ℝ)⁻¹)^2 • gaussianCreation (r,j) (gaussianCreation (r,j)
    (MvPolynomial.pderiv (r,i) (MvPolynomial.pderiv (r,i) Q)))+
  (2*(d : ℝ)⁻¹) • gaussianCreation (r,i) (gaussianCreation (r,i) (gaussianCreation (r,j)
    (MvPolynomial.pderiv (r,j) Q)))+
  (4*((d : ℝ)⁻¹)^2) • gaussianCreation (r,i) (gaussianCreation (r,j)
    (MvPolynomial.pderiv (r,j) (MvPolynomial.pderiv (r,i) Q)))+
  (2*((d : ℝ)⁻¹)^3) • gaussianCreation (r,j)
    (MvPolynomial.pderiv (r,j) (MvPolynomial.pderiv (r,i) (MvPolynomial.pderiv (r,i) Q)))+
  ((d : ℝ)⁻¹)^2 • gaussianCreation (r,i) (gaussianCreation (r,i)
    (MvPolynomial.pderiv (r,j) (MvPolynomial.pderiv (r,j) Q)))+
  (2*((d : ℝ)⁻¹)^3) • gaussianCreation (r,i)
    (MvPolynomial.pderiv (r,j) (MvPolynomial.pderiv (r,j) (MvPolynomial.pderiv (r,i) Q)))+
  ((d : ℝ)⁻¹)^4 • MvPolynomial.pderiv (r,j) (MvPolynomial.pderiv (r,j)
    (MvPolynomial.pderiv (r,i) (MvPolynomial.pderiv (r,i) Q)))

/-- All nine mixed branches are retained, including zero-creation terms. -/
theorem doubleBoundaryNormal_eq (r : Fin m) (i j : Fin d) (hij : i≠j) (Q : SamplePoly d m) :
    boundaryH2Polynomial r i*(boundaryH2Polynomial r j*Q)=doubleBoundaryNormal r i j Q :=by
  have h :=boundaryH2_mul_normal r i (boundaryH2Polynomial r j*Q)
  rw [pderiv_boundaryH2_mul r i j hij,pderiv_boundaryH2_mul r i j hij] at h
  rw [boundaryH2_mul_normal r j Q,
    boundaryH2_mul_normal r j (MvPolynomial.pderiv (r,i) Q),
    boundaryH2_mul_normal r j (MvPolynomial.pderiv (r,i) (MvPolynomial.pderiv (r,i) Q))] at h
  simp only [gaussianCreation_add,gaussianCreation_smul] at h
  rw [←boundaryH2_mul_normal r j Q] at h
  unfold doubleBoundaryNormal
  linear_combination (norm:=module) h

noncomputable def usedBoundaryNormalPolynomial (r : Fin m) (i j : Fin d) (Q : SamplePoly d m) : SamplePoly d m :=
  doubleBoundaryNormal r i j Q+
  (d : ℝ)⁻¹ • gaussianCreation (r,i) (gaussianCreation (r,i) Q)+
  (2*((d : ℝ)⁻¹)^2) • gaussianCreation (r,i) (MvPolynomial.pderiv (r,i) Q)+
  ((d : ℝ)⁻¹)^3 • MvPolynomial.pderiv (r,i) (MvPolynomial.pderiv (r,i) Q)+
  (d : ℝ)⁻¹ • gaussianCreation (r,j) (gaussianCreation (r,j) Q)+
  (2*((d : ℝ)⁻¹)^2) • gaussianCreation (r,j) (MvPolynomial.pderiv (r,j) Q)+
  ((d : ℝ)⁻¹)^3 • MvPolynomial.pderiv (r,j) (MvPolynomial.pderiv (r,j) Q)

/-- The actual pair remainder is exactly nine plus six creation branches,
without an affinity hypothesis on the whole occupied source. -/
theorem usedBoundaryNormalPolynomial_eq (r : Fin m) (i j : Fin d) (hij : i≠j)
    (Q : SamplePoly d m) :
    (MvPolynomial.X (r,i)^2*MvPolynomial.X (r,j)^2-MvPolynomial.C (((d : ℝ)⁻¹)^2))*Q=
      usedBoundaryNormalPolynomial r i j Q :=by
  have he : (MvPolynomial.X (r,i)^2*MvPolynomial.X (r,j)^2-MvPolynomial.C (((d : ℝ)⁻¹)^2))*Q=
      boundaryH2Polynomial r i*(boundaryH2Polynomial r j*Q)+
      (d : ℝ)⁻¹ • (boundaryH2Polynomial r i*Q)+
      (d : ℝ)⁻¹ • (boundaryH2Polynomial r j*Q) :=by
    simp only [boundaryH2Polynomial,MvPolynomial.smul_eq_C_mul,map_pow]
    ring
  rw [he,doubleBoundaryNormal_eq r i j hij,boundaryH2_mul_normal,boundaryH2_mul_normal]
  unfold usedBoundaryNormalPolynomial
  module

noncomputable def occupiedSourceMatrix (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (r : Fin m) : Mat d :=
  evalPolyMatrix (fun rc=>v rc.1 rc.2)
    ((1/4 : ℝ) • rowNumberPolyMatrix r (framedPolynomial d m H))

private theorem occupied_shape_entry (τ : FramedShape) (v : Fin m → Fin d → ℝ)
    (r : Fin m) (i j : Fin d) :
    evalPolyMatrix (fun rc=>v rc.1 rc.2) (occupiedSourceMatrixPolynomial τ r) i j=
      ∑s : Fin τ.squares ↪ Fin m,if r∈Set.range s then
        ∑c : Fin (τ.interior+2) ↪ Fin d,
          if c τ.toShape.left=i ∧ c τ.toShape.right=j then τ.toShape.labelingWeight v s c else 0
        else 0 :=by
  have hl : τ.toShape.left=(0 : Fin (τ.interior+2)) :=rfl
  have hr : τ.toShape.right=(1 : Fin (τ.interior+2)) :=by
    apply Fin.ext
    change 1=1%(τ.interior+2)
    rw [Nat.mod_eq_of_lt (by omega : 1<τ.interior+2)]
  simp only [occupiedSourceMatrixPolynomial,evalPolyMatrix_apply,Matrix.sum_apply,map_sum,hl,hr]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : r∈Set.range s
  · simp only [hs,ite_true,Matrix.sum_apply,map_sum,Matrix.single_apply,apply_ite,map_zero,
      sourceLabelPolynomial_eval]
  · simp only [hs,ite_false,Matrix.zero_apply,map_zero]

private theorem occupied_shape_orientation_sum (τ : FramedShape) (v : Fin m → Fin d → ℝ)
    (r : Fin m) (i j : Fin d) (hij : i≠j) :
    evalPolyMatrix (fun rc=>v rc.1 rc.2) (occupiedSourceMatrixPolynomial τ r) i j+
      evalPolyMatrix (fun rc=>v rc.1 rc.2) (occupiedSourceMatrixPolynomial τ r) j i=
      ∑s : Fin τ.squares ↪ Fin m,if r∈Set.range s then
        ∑c : Fin (τ.interior+2) ↪ Fin d,
          if FreshBoundaryPairContractions.boundaryPairMatch τ c i j then τ.toShape.labelingWeight v s c else 0
        else 0 :=by
  rw [occupied_shape_entry,occupied_shape_entry,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : r∈Set.range s
  · simp only [hs,ite_true,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c _
    unfold FreshBoundaryPairContractions.boundaryPairMatch
    by_cases h₁ : c τ.toShape.left=i ∧ c τ.toShape.right=j
    · have h₂ : ¬(c τ.toShape.left=j ∧ c τ.toShape.right=i) :=
        fun h=>hij (h₁.1.symm.trans h.1)
      rw [ite_eq_left h₁,ite_eq_right h₂,ite_eq_left (Or.inl h₁),add_zero]
    · simp only [h₁,false_or,ite_false,zero_add]
  · simp only [hs,ite_false,zero_add]

theorem boundaryPairUsedRows_eq_occupied_shape (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) (i j : Fin d) (hij : i≠j) :
    boundaryPairUsedRows τ v i j=
      ∑r : Fin m,PairLinearization.pairRemainder d (v r i) (v r j)*
        (evalPolyMatrix (fun rc=>v rc.1 rc.2) (occupiedSourceMatrixPolynomial τ r) i j+
          evalPolyMatrix (fun rc=>v rc.1 rc.2) (occupiedSourceMatrixPolynomial τ r) j i) :=by
  let p :=fun r : Fin m=>PairLinearization.pairRemainder d (v r i) (v r j)
  let F :=fun (r : Fin m) (s : Fin τ.squares ↪ Fin m) (c : Fin (τ.interior+2) ↪ Fin d)=>
    p r*(if r∈Set.range s then
      if FreshBoundaryPairContractions.boundaryPairMatch τ c i j then τ.toShape.labelingWeight v s c else 0
      else 0)
  have hsum (s : Fin τ.squares ↪ Fin m) :
      (∑r∈Finset.univ.map s,p r)=∑r : Fin m,if r∈Set.range s then p r else 0 :=by
    have he : Finset.univ.map s=Finset.univ.filter (fun r=>r∈Set.range s) :=by
      ext r
      simp only [Finset.mem_map,Finset.mem_univ,true_and,Finset.mem_filter,Set.mem_range]
    rw [he,Finset.sum_filter]
  have ht (s : Fin τ.squares ↪ Fin m) (c : Fin (τ.interior+2) ↪ Fin d) :
      (if FreshBoundaryPairContractions.boundaryPairMatch τ c i j then
        (∑r∈Finset.univ.map s,p r)*τ.toShape.labelingWeight v s c else 0)=∑r : Fin m,F r s c :=by
    rw [hsum]
    by_cases hc : FreshBoundaryPairContractions.boundaryPairMatch τ c i j
    · simp only [hc,ite_true,Finset.sum_mul,F]
      apply Finset.sum_congr rfl
      intro r _
      by_cases hr : r∈Set.range s <;> simp only [hr,ite_true,ite_false,zero_mul,mul_zero]
    · simp only [hc,ite_false,F,ite_self,mul_zero,Finset.sum_const_zero]
  calc
    _ = ∑s : Fin τ.squares ↪ Fin m,∑c : Fin (τ.interior+2) ↪ Fin d,∑r : Fin m,F r s c :=by
      unfold boundaryPairUsedRows
      rw [ite_eq_right hij]
      exact Finset.sum_congr rfl (fun s _=>Finset.sum_congr rfl (fun c _=>ht s c))
    _ = ∑s : Fin τ.squares ↪ Fin m,∑r : Fin m,∑c : Fin (τ.interior+2) ↪ Fin d,F r s c :=by
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.sum_comm]
    _ = ∑r : Fin m,∑s : Fin τ.squares ↪ Fin m,∑c : Fin (τ.interior+2) ↪ Fin d,F r s c :=
      Finset.sum_comm
    _ = _ :=by
      apply Finset.sum_congr rfl
      intro r _
      rw [occupied_shape_orientation_sum τ v r i j hij,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      by_cases hr : r∈Set.range s
      · simp only [F,hr,ite_true,Finset.mul_sum,p]
      · simp only [F,hr,ite_false,mul_zero,Finset.sum_const_zero]

theorem occupiedSourceMatrix_eq_shape_sum (H : FramedCombination)
    (hH : ∀τ∈H.support,τ.DegreeFourRows) (v : Fin m → Fin d → ℝ) (r : Fin m) :
    occupiedSourceMatrix H v r=
      ∑τ∈H.support,H τ • evalPolyMatrix (fun rc=>v rc.1 rc.2) (occupiedSourceMatrixPolynomial τ r) :=by
  have hp : (1/4 : ℝ) • rowNumberPolyMatrix r (framedPolynomial d m H)=
      ∑τ∈H.support,H τ • occupiedSourceMatrixPolynomial τ r :=by
    simp only [framedPolynomial,Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro τ hτ
    rw [rowNumber_source_matrix τ (hH τ hτ) r]
    module
  unfold occupiedSourceMatrix
  rw [hp,map_sum]
  simp only [map_smul]

/-- Literal signed used rows, including both source orientations and the
exact quarter-row-number occupancy projection. -/
theorem boundaryPairUsedRows_signed_eq_occupied (H : FramedCombination)
    (hH : ∀τ∈H.support,τ.DegreeFourRows) (v : Fin m → Fin d → ℝ) (i j : Fin d) :
    (∑τ∈H.support,H τ • boundaryPairUsedRows τ v) i j=
      if i=j then 0 else ∑r : Fin m,PairLinearization.pairRemainder d (v r i) (v r j)*
        (occupiedSourceMatrix H v r i j+occupiedSourceMatrix H v r j i) :=by
  by_cases hij : i=j
  · subst j
    simp only [Matrix.sum_apply,Matrix.smul_apply,boundaryPairUsedRows,ite_true,smul_zero,Finset.sum_const_zero]
  · simp only [ite_eq_right hij,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    have hs : (∑τ∈H.support,H τ*boundaryPairUsedRows τ v i j)=
        ∑τ∈H.support,∑r : Fin m,H τ*(PairLinearization.pairRemainder d (v r i) (v r j)*
          (evalPolyMatrix (fun rc=>v rc.1 rc.2) (occupiedSourceMatrixPolynomial τ r) i j+
            evalPolyMatrix (fun rc=>v rc.1 rc.2) (occupiedSourceMatrixPolynomial τ r) j i)) :=by
      apply Finset.sum_congr rfl
      intro τ _
      rw [boundaryPairUsedRows_eq_occupied_shape τ v i j hij,Finset.mul_sum]
    rw [hs,Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    rw [occupiedSourceMatrix_eq_shape_sum H hH v r]
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    rw [←Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro τ _
    ring

theorem usedBoundaryNormalPolynomial_eval (v : Fin m → Fin d → ℝ)
    (r : Fin m) (i j : Fin d) (hij : i≠j) (Q : SamplePoly d m) :
    MvPolynomial.eval (fun rc=>v rc.1 rc.2) (usedBoundaryNormalPolynomial r i j Q)=
      PairLinearization.pairRemainder d (v r i) (v r j)*
        MvPolynomial.eval (fun rc=>v rc.1 rc.2) Q :=by
  rw [←usedBoundaryNormalPolynomial_eq r i j hij Q]
  simp only [MvPolynomial.eval_mul,map_sub,MvPolynomial.eval_pow,MvPolynomial.eval_X,MvPolynomial.eval_C,
    PairLinearization.pairRemainder,sampleHermite_two,Polynomial.eval_sub,Polynomial.eval_pow,
    Polynomial.eval_X,Polynomial.eval_C,div_eq_mul_inv]
  ring

noncomputable def usedRowsNormalPolynomial (H : FramedCombination) (i j : Fin d) : SamplePoly d m :=
  if i=j then 0 else (1/4 : ℝ) • ∑r : Fin m,
    (usedBoundaryNormalPolynomial r i j (rowNumberPolyMatrix r (framedPolynomial d m H) i j)+
      usedBoundaryNormalPolynomial r i j (rowNumberPolyMatrix r (framedPolynomial d m H) j i))

/-- The literal signed used-row sector is the evaluation of the full
normal-ordered occupied-source expression, with both orientations and
the exact quarter occupancy factor. No boundary derivative is discarded. -/
theorem boundaryPairUsedRows_signed_eq_normal_eval (H : FramedCombination)
    (hH : ∀τ∈H.support,τ.DegreeFourRows) (v : Fin m → Fin d → ℝ) (i j : Fin d) :
    (∑τ∈H.support,H τ • boundaryPairUsedRows τ v) i j=
      MvPolynomial.eval (fun rc=>v rc.1 rc.2) (usedRowsNormalPolynomial H i j) :=by
  rw [boundaryPairUsedRows_signed_eq_occupied H hH v i j]
  by_cases hij : i=j
  · simp only [hij,ite_true,usedRowsNormalPolynomial,map_zero]
  · have ho (r : Fin m) (a b : Fin d) : occupiedSourceMatrix H v r a b=
        (1/4 : ℝ)*MvPolynomial.eval (fun rc=>v rc.1 rc.2)
          (rowNumberPolyMatrix r (framedPolynomial d m H) a b) :=by
      simp only [occupiedSourceMatrix,evalPolyMatrix_apply,Matrix.smul_apply,MvPolynomial.smul_eval]
    simp only [usedRowsNormalPolynomial,ite_eq_right hij,MvPolynomial.smul_eval,map_sum,map_add]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [usedBoundaryNormalPolynomial_eval v r i j hij,usedBoundaryNormalPolynomial_eval v r i j hij,ho,ho]
    ring

end EllipsoidFitting.Graph.FreshBoundaryUsedRows

end
