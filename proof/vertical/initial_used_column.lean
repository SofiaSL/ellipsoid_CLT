import proof.vertical.long
import proof.vertical.long_masked_creation_moment
import proof.vertical.long_single
import proof.vertical.long_single_normal
import graph.vertical.gaussian.gradient_moment

/-!
# Initial used column

This module collects the following parts, each in its own section:

- `initial_used_column_coefficient_moment`
- `initial_used_column_creation_moment`
- `initial_used_column_polynomial`
- `initial_used_column_normal`
- `initial_used_column_moment`
-/

/-! ## `initial_used_column_coefficient_moment` -/

section

open Polynomial MeasureTheory Matrix
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.RemainingScaffold.InitialUsedColumn
open GaussianPolynomialEnergy GaussianMehler GaussianCreationMoment
  MPInsertion.GaussianIBP DoubleHitMoments UsedBoundaryMoments
variable {d m : ℕ} {B : Type*} [Fintype B]

/-- A literal old-column mask and fresh output row, with no repeated free
coordinate. All original signed source entries remain in the same field. -/
noncomputable def usedColumnCoefficientField (P : B → SamplePoly d m) :
    Fin m × (Fin d × B) → SamplePoly d m :=
  freshRowField Prod.fst (fun ra=>columnOccupancyLinear ra.2.1 (P ra.2.2))

omit [Fintype B] in
theorem usedColumnCoefficientField_mem (D : ℕ) (hD : 1 ≤ D)
    (P : B → SamplePoly d m) (hP : ∀b,P b ∈ chaosSubmodule d D)
    (ra : Fin m × (Fin d × B)) :
    usedColumnCoefficientField P ra ∈ chaosSubmodule d D := by
  let Q : Fin m × (Fin d × B) → SamplePoly d m :=
    fun rb=>columnOccupancyLinear rb.2.1 (P rb.2.2)
  have hQ : ∀rb,Q rb ∈ chaosSubmodule d D := by
    intro rb
    exact columnOccupancyField_mem D hD P hP (rb.2.1,rb.2.2)
  exact freshRowField_mem (B:=Fin m × (Fin d × B)) Prod.fst D hD Q hQ ra

/-- The exact coefficient field costs only m times degree constants.
In particular, summing all old columns introduces no power of d. -/
theorem usedColumnCoefficientField_moment_sixteen_le (hd : 0 < d)
    (D : ℕ) (hD : 1 ≤ D) (P : B → SamplePoly d m)
    (hP : ∀b,P b ∈ chaosSubmodule d D) :
    expectation d m (hilbertEnergyPolynomial (usedColumnCoefficientField P)^16) ≤
      ((m : ℝ)*freshRowMomentConstant D*columnOccupancyMomentConstant D)^16*
        expectation d m (hilbertEnergyPolynomial P^16) := by
  let Q := columnOccupancyField P
  have hQ : ∀b,Q b ∈ chaosSubmodule d D := columnOccupancyField_mem D hD P hP
  have hF := freshRowField_moment_sixteen_le hd Prod.fst D
    (fun rb : Fin m × (Fin d × B)=>Q rb.2) (fun rb=>hQ rb.2)
  change expectation d m (hilbertEnergyPolynomial (usedColumnCoefficientField P)^16) ≤ _ at hF
  rw [hs_repeat_rows,_root_.smul_pow,map_smul] at hF
  simp only [smul_eq_mul] at hF
  have hCm := columnOccupancyField_moment_sixteen_le hd D hD P hP
  have hscaled := mul_le_mul_of_nonneg_left hCm (by
    dsimp [freshRowMomentConstant]; positivity :
      0 ≤ (freshRowMomentConstant D)^16*(m : ℝ)^16)
  apply (hF.trans (by simpa only [Q,mul_assoc] using hscaled)).trans_eq
  simp only [mul_pow]
  ring

end EllipsoidFitting.Graph.RemainingScaffold.InitialUsedColumn

end

/-! ## `initial_used_column_creation_moment` -/

section

open Polynomial MeasureTheory
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.RemainingScaffold.InitialUsedColumn
open GaussianPolynomialEnergy GaussianMehler GaussianCreationMoment
variable {d m : ℕ}

noncomputable def usedFourthFirstField
    (F : Fin m → Fin d → Fin d → Fin d → SamplePoly d m) :
    (Fin m × Fin d) → (Fin m × (Fin d × Fin d)) → SamplePoly d m :=
  rowField (fun r j ia=>F r ia.2 ia.1 j)

noncomputable def usedFourthSecondField
    (F : Fin m → Fin d → Fin d → Fin d → SamplePoly d m) :
    (Fin m × Fin d) → (Fin m × Fin d) → SamplePoly d m :=
  rowField (fun r i a=>divergencePolynomial d (usedFourthFirstField F) (r,(i,a)))

noncomputable def usedFourthThirdField
    (F : Fin m → Fin d → Fin d → Fin d → SamplePoly d m) :
    (Fin m × Fin d) → (Fin m × Fin d) → SamplePoly d m :=
  rowSelectedCreationField (usedFourthSecondField F) id

noncomputable def usedFourthLastField
    (F : Fin m → Fin d → Fin d → Fin d → SamplePoly d m) :
    (Fin m × Fin d) → (Fin m × PUnit.{1}) → SamplePoly d m :=
  rowField (fun r a _=>divergencePolynomial d (usedFourthThirdField F) (r,a))

theorem usedFourthFirstField_energy
    (F : Fin m → Fin d → Fin d → Fin d → SamplePoly d m) :
    fieldEnergyPolynomial (usedFourthFirstField F)=
      ∑r : Fin m,∑a : Fin d,∑i : Fin d,∑j : Fin d,F r a i j^2 := by
  rw [usedFourthFirstField,rowField_energy]
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_comm]

theorem usedFourthSecondField_energy
    (F : Fin m → Fin d → Fin d → Fin d → SamplePoly d m) :
    fieldEnergyPolynomial (usedFourthSecondField F)=
      divergenceEnergyPolynomial d (usedFourthFirstField F) := by
  rw [usedFourthSecondField,rowField_energy]
  simp only [divergenceEnergyPolynomial,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_comm]

theorem usedFourthLastField_energy
    (F : Fin m → Fin d → Fin d → Fin d → SamplePoly d m) :
    fieldEnergyPolynomial (usedFourthLastField F)=
      divergenceEnergyPolynomial d (usedFourthThirdField F) := by
  rw [usedFourthLastField,rowField_energy]
  simp only [divergenceEnergyPolynomial,Fintype.sum_prod_type,Fintype.sum_unique]

theorem usedFourth_divergence
    (F : Fin m → Fin d → Fin d → Fin d → SamplePoly d m)
    (r : Fin m) (u : PUnit.{1}) :
    divergencePolynomial d (usedFourthLastField F) (r,u)=
      ∑a : Fin d,∑i : Fin d,∑j : Fin d,
        creationOperator d (r,a) (creationOperator d (r,a)
          (creationOperator d (r,i) (creationOperator d (r,j) (F r a i j)))) := by
  simp only [usedFourthLastField,usedFourthThirdField,usedFourthSecondField,
    usedFourthFirstField,rowField_divergence,rowSelectedCreationField_divergence,
    id_eq,map_sum]

/-- Repeating the occupied coordinate in two creation slots creates no
dimension factor. The output row stays in the Hilbert-valued range. -/
theorem usedFourthCreation_moment_le (D : ℕ)
    (F : Fin m → Fin d → Fin d → Fin d → SamplePoly d m)
    (hF : ∀r a i j,F r a i j ∈ chaosSubmodule d D) (q : ℕ) :
    expectation d m (divergenceEnergyPolynomial d (usedFourthLastField F)^q) ≤
      (4096*(q : ℝ)^4*(D+4 : ℝ)^4/(d : ℝ)^4)^q*
        expectation d m ((∑r : Fin m,∑a : Fin d,∑i : Fin d,∑j : Fin d,F r a i j^2)^q) := by
  let C : ℝ := 8*(q : ℝ)*(D+4 : ℝ)/d
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hcap (L : ℕ) (hL : L+1 ≤ D+4) :
      (8*(q : ℝ)*(L+1 : ℝ)/d)^q ≤ C^q := by
    apply pow_le_pow_left₀ (by positivity)
    dsimp [C]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hL)
        (by positivity : (0 : ℝ) ≤ 8*(q : ℝ))) (Nat.cast_nonneg d)
  have hstep {B : Type} [Fintype B] (L : ℕ)
      (P : (Fin m × Fin d) → B → SamplePoly d m)
      (hP : ∀i b,P i b ∈ chaosSubmodule d L) (hL : L+1 ≤ D+4) :
      expectation d m (divergenceEnergyPolynomial d P^q) ≤
        C^q*expectation d m (fieldEnergyPolynomial P^q) := by
    apply (divergence_chaos_moment_le L P hP q).trans
    apply mul_le_mul_of_nonneg_right (hcap L hL)
    apply expectation_nonneg
    intro v
    simp only [map_pow,eval_fieldEnergyPolynomial]
    positivity
  have h0 : ∀i b,usedFourthFirstField F i b ∈ chaosSubmodule d D :=
    rowField_mem_chaos D _ (fun r j ia=>hF r ia.2 ia.1 j)
  have h1 : ∀i b,usedFourthSecondField F i b ∈ chaosSubmodule d (D+1) :=
    rowField_mem_chaos (D+1) _
      (fun r i a=>divergence_mem_chaos d D _ h0 (r,(i,a)))
  have h2 : ∀i b,usedFourthThirdField F i b ∈ chaosSubmodule d (D+1+1) :=
    rowSelectedCreationField_mem_chaos (D+1) _ h1 id
  have h3 : ∀i b,usedFourthLastField F i b ∈ chaosSubmodule d (D+1+1+1) :=
    rowField_mem_chaos (D+1+1+1) _
      (fun r a _=>divergence_mem_chaos d (D+1+1) _ h2 (r,a))
  have e0 := hstep D _ h0 (by omega)
  have e1 := hstep (D+1) _ h1 (by omega)
  have e2 := hstep (D+1+1) _ h2 (by omega)
  have e3 := hstep (D+1+1+1) _ h3 (by omega)
  rw [usedFourthFirstField_energy] at e0
  rw [usedFourthSecondField_energy] at e1
  rw [usedFourthThirdField,rowSelectedCreationField_energy] at e2
  rw [usedFourthLastField_energy] at e3
  have he := e3.trans (mul_le_mul_of_nonneg_left
    (e2.trans (mul_le_mul_of_nonneg_left
      (e1.trans (mul_le_mul_of_nonneg_left e0 (pow_nonneg hC q))) (pow_nonneg hC q)))
    (pow_nonneg hC q))
  apply he.trans_eq
  have hc : C*C*C*C=4096*(q : ℝ)^4*(D+4 : ℝ)^4/(d : ℝ)^4 := by dsimp [C]; ring
  rw [←hc,mul_pow,mul_pow,mul_pow]
  ring

noncomputable def usedSecondFirstField
    (F : Fin m → Fin d → Fin d → SamplePoly d m) :
    (Fin m × Fin d) → (Fin m × Fin d) → SamplePoly d m :=
  rowField (fun r j a=>F r a j)

noncomputable def usedSecondLastField
    (F : Fin m → Fin d → Fin d → SamplePoly d m) :
    (Fin m × Fin d) → (Fin m × PUnit.{1}) → SamplePoly d m :=
  rowField (fun r a _=>divergencePolynomial d (usedSecondFirstField F) (r,a))

theorem usedSecondFirstField_energy
    (F : Fin m → Fin d → Fin d → SamplePoly d m) :
    fieldEnergyPolynomial (usedSecondFirstField F)=
      ∑r : Fin m,∑a : Fin d,∑j : Fin d,F r a j^2 := by
  rw [usedSecondFirstField,rowField_energy]

theorem usedSecondLastField_energy
    (F : Fin m → Fin d → Fin d → SamplePoly d m) :
    fieldEnergyPolynomial (usedSecondLastField F)=
      divergenceEnergyPolynomial d (usedSecondFirstField F) := by
  rw [usedSecondLastField,rowField_energy]
  simp only [divergenceEnergyPolynomial,Fintype.sum_prod_type,Fintype.sum_unique]

theorem usedSecond_divergence
    (F : Fin m → Fin d → Fin d → SamplePoly d m) (r : Fin m) (u : PUnit.{1}) :
    divergencePolynomial d (usedSecondLastField F) (r,u)=
      ∑a : Fin d,∑j : Fin d,
        creationOperator d (r,a) (creationOperator d (r,j) (F r a j)) := by
  simp only [usedSecondLastField,usedSecondFirstField,rowField_divergence,map_sum]

theorem usedSecondCreation_moment_le (D : ℕ)
    (F : Fin m → Fin d → Fin d → SamplePoly d m)
    (hF : ∀r a j,F r a j ∈ chaosSubmodule d D) (q : ℕ) :
    expectation d m (divergenceEnergyPolynomial d (usedSecondLastField F)^q) ≤
      (64*(q : ℝ)^2*(D+2 : ℝ)^2/(d : ℝ)^2)^q*
        expectation d m ((∑r : Fin m,∑a : Fin d,∑j : Fin d,F r a j^2)^q) := by
  let C : ℝ := 8*(q : ℝ)*(D+2 : ℝ)/d
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have h0 : ∀i b,usedSecondFirstField F i b ∈ chaosSubmodule d D :=
    rowField_mem_chaos D _ (fun r j a=>hF r a j)
  have h1 : ∀i b,usedSecondLastField F i b ∈ chaosSubmodule d (D+1) :=
    rowField_mem_chaos (D+1) _ (fun r a _=>divergence_mem_chaos d D _ h0 (r,a))
  have e0 := divergence_chaos_moment_le D _ h0 q
  have e1 := divergence_chaos_moment_le (D+1) _ h1 q
  rw [usedSecondFirstField_energy] at e0
  rw [usedSecondLastField_energy] at e1
  have e0' : expectation d m (divergenceEnergyPolynomial d (usedSecondFirstField F)^q) ≤
      C^q*expectation d m ((∑r : Fin m,∑a : Fin d,∑j : Fin d,F r a j^2)^q) := by
    apply e0.trans
    apply mul_le_mul_of_nonneg_right
    · apply pow_le_pow_left₀ (by positivity)
      dsimp [C]
      gcongr
      norm_num
    · apply expectation_nonneg
      intro v
      simp only [map_pow,map_sum]
      positivity
  have e1' : expectation d m (divergenceEnergyPolynomial d (usedSecondLastField F)^q) ≤
      C^q*expectation d m (divergenceEnergyPolynomial d (usedSecondFirstField F)^q) := by
    simpa only [Nat.cast_add,Nat.cast_one,
      show (D : ℝ)+1+1=(D : ℝ)+2 by ring,C] using e1
  apply (e1'.trans (mul_le_mul_of_nonneg_left e0' (pow_nonneg hC q))).trans_eq
  have hc : C*C=64*(q : ℝ)^2*(D+2 : ℝ)^2/(d : ℝ)^2 := by dsimp [C]; ring
  rw [←hc,mul_pow]
  ring

end EllipsoidFitting.Graph.RemainingScaffold.InitialUsedColumn

end

/-! ## `initial_used_column_polynomial` -/

section

open Matrix Polynomial
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.RemainingScaffold.InitialUsedColumn
open ProperRecursion VerticalLongNormalOccupied MPInsertion.GaussianIBP
  FreshBoundaryUsedRows VerticalLong.SingleHitDefect GaussianPolynomialEnergy OriginalEstimatesProof
variable {d m : ℕ}

/-- The literal fresh-row, old-column correction as a linear operator on
the signed source. The occupied column belongs to the original source. -/
noncomputable def usedColumnConstraintPolynomial (r : Fin m) :
    PolyMat (Fin m × Fin d) d →ₗ[ℝ] SamplePoly d m where
  toFun K := ∑a : Fin d, ∑i : Fin d, ∑j : Fin d,
    boundaryH2Polynomial r a*MvPolynomial.X (r,i)*MvPolynomial.X (r,j)*
      singleMaskLinear r a (K i j)
  map_add' K L := by
    simp only [Matrix.add_apply, map_add, mul_add, Finset.sum_add_distrib]
  map_smul' t K := by
    simp only [Matrix.smul_apply, map_smul, mul_smul_comm, Finset.smul_sum, RingHom.id_apply]

theorem usedColumnConstraintPolynomial_single (r : Fin m) (i j : Fin d)
    (P : SamplePoly d m) :
    usedColumnConstraintPolynomial r (Matrix.single i j P) =
      ∑a : Fin d,boundaryH2Polynomial r a*MvPolynomial.X (r,i)*MvPolynomial.X (r,j)*
        singleMaskLinear r a P := by
  simp only [usedColumnConstraintPolynomial, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.single_apply, apply_ite, map_zero, mul_zero, ite_and]
  simp

private theorem sum_range_embedding {n : ℕ} {R : Type*} [AddCommMonoid R]
    (c : Fin n ↪ Fin d) (f : Fin d → R) :
    (∑a : Fin d,if a ∈ Set.range c then f a else 0)=∑i : Fin n,f (c i) := by
  rw [←Finset.sum_filter]
  have he : (Finset.univ : Finset (Fin d)).filter (fun a=>a ∈ Set.range c)=Finset.univ.map c := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Set.mem_range]
  rw [he,Finset.sum_map]

/-- The occupancy operator reproduces the literal old-column sum exactly,
before evaluating or applying an inverse receiver. -/
theorem usedColumnConstraintPolynomial_source (τ : FramedShape)
    (hrow : τ.DegreeFourRows) (hcol : τ.RegularColumns) (r : Fin m) :
    usedColumnConstraintPolynomial r (τ.toShape.matrixPolynomial d m)=
      ∑s : Fin τ.squares ↪ Fin m,∑c : Fin (τ.interior+2) ↪ Fin d,
        if r ∉ Set.range s then
          (∑a : Fin (τ.interior+2),boundaryH2Polynomial r (c a))*
            (MvPolynomial.X (r,c 0)*MvPolynomial.X (r,c 1)*sourceLabelPolynomial τ s c)
        else 0 := by
  rw [source_matrixPolynomial_eq_label_singles,map_sum]
  simp only [map_sum,usedColumnConstraintPolynomial_single]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro c _
  simp only [singleMaskLinear_sourceLabel τ hrow hcol]
  by_cases hr : r ∉ Set.range s
  · simp only [hr,not_false_eq_true,true_and,ite_true,mul_ite,mul_zero]
    rw [sum_range_embedding]
    simp only [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    ring
  · simp only [hr,false_and,ite_false,mul_zero,Finset.sum_const_zero]

private def headTailEquiv (n : ℕ) (α : Type*) :
    (Fin (n+1) ↪ α) ≃ Σ a : α, {s : Fin n ↪ α // a ∉ Set.range s} where
  toFun S := ⟨S 0,Fin.Embedding.tail S,by
    rintro ⟨b,hb⟩
    have hh := congrArg Fin.val (S.injective hb)
    change (b : ℕ)+1=0 at hh
    omega⟩
  invFun p := Fin.Embedding.cons p.2.val p.2.property
  left_inv S := by
    apply Function.Embedding.ext
    intro b
    refine Fin.cases ?_ (fun t=>?_) b <;> rfl
  right_inv p := by rcases p with ⟨a,s,hs⟩; rfl

private theorem sum_head_tail {n : ℕ} {α V : Type*}
    [Fintype α] [DecidableEq α] [AddCommMonoid V] (F : α → (Fin n ↪ α) → V) :
    (∑S : Fin (n+1) ↪ α,F (S 0) (Fin.Embedding.tail S))=
      ∑a : α,∑s : Fin n ↪ α,if a ∉ Set.range s then F a s else 0 := by
  calc
    _=∑p : Σ a : α,{s : Fin n ↪ α // a ∉ Set.range s},F p.1 p.2.val := by
      apply Fintype.sum_equiv (headTailEquiv n α)
      intro S
      rfl
    _=∑a : α,∑s : {s : Fin n ↪ α // a ∉ Set.range s},F a s.val := by
      rw [Fintype.sum_sigma]
    _=_ := by
      apply Finset.sum_congr rfl
      intro a _
      calc
        _=∑s ∈ Finset.univ.filter (fun s : Fin n ↪ α=>a ∉ Set.range s),F a s := by
          exact (Finset.sum_subtype _ (by intro s; simp) _).symm
        _=_ := by rw [Finset.sum_filter]

theorem rootInitialUsedColumnCoordinates_eq_fresh_source_sum (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) (r : Fin m) :
    rootInitialUsedColumnCoordinates τ v r=
      ∑s : Fin τ.squares ↪ Fin m,if r ∉ Set.range s then
        ∑c : Fin (τ.interior+2) ↪ Fin d,
          (∑a : Fin (τ.interior+2),(sampleHermite d 2).eval (v r (c a)))*
            (v r (c 0)*v r (c 1)*τ.toShape.labelingWeight v s c)
      else 0 := by
  unfold rootInitialUsedColumnCoordinates
  simp only [rootInitialOldBase,rootInitialOldBasePolynomial,map_mul,
    MvPolynomial.eval_X,sourceLabelPolynomial_eval]
  rw [sum_head_tail (fun (q : Fin m) (s : Fin τ.squares ↪ Fin m)=>
    if q=r then ∑c : Fin (τ.interior+2) ↪ Fin d,
      (∑a : Fin (τ.interior+2),(sampleHermite d 2).eval (v q (c a)))*
        (v q (c 0)*v q (c 1)*τ.toShape.labelingWeight v s c) else 0)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  have he (q : Fin m) :
      (if q ∉ Set.range s then
        if q=r then ∑c : Fin (τ.interior+2) ↪ Fin d,
          (∑a : Fin (τ.interior+2),(sampleHermite d 2).eval (v q (c a)))*
            (v q (c 0)*v q (c 1)*τ.toShape.labelingWeight v s c) else 0
      else 0)=
      if q=r then
        if r ∉ Set.range s then ∑c : Fin (τ.interior+2) ↪ Fin d,
          (∑a : Fin (τ.interior+2),(sampleHermite d 2).eval (v r (c a)))*
            (v r (c 0)*v r (c 1)*τ.toShape.labelingWeight v s c) else 0
      else 0 := by
    by_cases hq : q=r
    · subst q; simp only [ite_true]
    · simp only [hq,ite_false,ite_self]
  simp only [he,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

/-- Exact bridge to the actual root correction, with no bound or spectral
gate and no replacement by occupied-row fields. -/
theorem usedColumnConstraintPolynomial_eval_source (τ : FramedShape)
    (hrow : τ.DegreeFourRows) (hcol : τ.RegularColumns)
    (v : Fin m → Fin d → ℝ) (r : Fin m) :
    MvPolynomial.eval (fun rc=>v rc.1 rc.2)
      (usedColumnConstraintPolynomial r (τ.toShape.matrixPolynomial d m))=
        rootInitialUsedColumnCoordinates τ v r := by
  rw [usedColumnConstraintPolynomial_source τ hrow hcol,
    rootInitialUsedColumnCoordinates_eq_fresh_source_sum]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hr : r ∉ Set.range s
  · simp only [hr,not_false_eq_true,ite_true,map_mul,map_sum,MvPolynomial.eval_X,sourceLabelPolynomial_eval]
    apply Finset.sum_congr rfl
    intro c _
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    simp only [boundaryH2Polynomial,map_sub,map_pow,MvPolynomial.eval_X,MvPolynomial.eval_C,
      sampleHermite_two,Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C]
    ring
  · simp only [hr,ite_false,map_zero,Finset.sum_const_zero]

theorem singleMaskLinear_source_derivative_zero (τ : FramedShape)
    (hrow : τ.DegreeFourRows) (hcol : τ.RegularColumns)
    (r : Fin m) (a i j k : Fin d) :
    MvPolynomial.pderiv (r,k)
      (singleMaskLinear r a (τ.toShape.matrixPolynomial d m i j))=0 := by
  rw [source_matrixPolynomial_eq_label_singles]
  simp only [Matrix.sum_apply,map_sum]
  apply Finset.sum_eq_zero
  intro s _
  apply Finset.sum_eq_zero
  intro c _
  simp only [Matrix.single_apply]
  split_ifs
  · rw [singleMaskLinear_sourceLabel τ hrow hcol]
    split_ifs with h
    · exact sourceLabelPolynomial_pderiv_fresh τ s c r k h.1
    · exact map_zero _
  · simp only [map_zero]

/-- Freshness is established for the actual grammar-supported source;
no horizontal-space assertion about a reweighted combination is needed. -/
theorem singleMaskLinear_framed_derivative_zero (H : FramedCombination)
    (hrow : ∀τ∈H.support,τ.DegreeFourRows)
    (hcol : ∀τ∈H.support,τ.RegularColumns)
    (r : Fin m) (a i j k : Fin d) :
    MvPolynomial.pderiv (r,k) (singleMaskLinear r a (framedPolynomial d m H i j))=0 := by
  simp only [framedPolynomial,Finsupp.linearCombination_apply,Finsupp.sum,
    Matrix.sum_apply,Matrix.smul_apply,map_sum,map_smul,Derivation.map_smul]
  apply Finset.sum_eq_zero
  intro τ hτ
  rw [singleMaskLinear_source_derivative_zero τ (hrow τ hτ) (hcol τ hτ),smul_zero]

theorem usedColumnConstraintPolynomial_eval_framed (H : FramedCombination)
    (hrow : ∀τ∈H.support,τ.DegreeFourRows)
    (hcol : ∀τ∈H.support,τ.RegularColumns)
    (v : Fin m → Fin d → ℝ) (r : Fin m) :
    MvPolynomial.eval (fun rc=>v rc.1 rc.2)
      (usedColumnConstraintPolynomial r (framedPolynomial d m H))=
      ∑τ∈H.support,H τ*rootInitialUsedColumnCoordinates τ v r := by
  simp only [framedPolynomial,Finsupp.linearCombination_apply,Finsupp.sum,
    map_sum,map_smul,MvPolynomial.smul_eval]
  apply Finset.sum_congr rfl
  intro τ hτ
  rw [usedColumnConstraintPolynomial_eval_source τ (hrow τ hτ) (hcol τ hτ)]

theorem source_matrixPolynomial_diagonal_zero (τ : FramedShape) (i : Fin d) :
    τ.toShape.matrixPolynomial d m i i=0 := by
  rw [source_matrixPolynomial_eq_label_singles]
  simp only [Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro s _
  apply Finset.sum_eq_zero
  intro c _
  have hc : c 0 ≠ c 1 := c.injective.ne (by norm_num)
  simp only [Matrix.single_apply]
  split_ifs with h
  · exact (hc (h.1.trans h.2.symm)).elim
  · rfl

theorem framedPolynomial_diagonal_zero (H : FramedCombination) (i : Fin d) :
    framedPolynomial d m H i i=0 := by
  simp only [framedPolynomial,Finsupp.linearCombination_apply,Finsupp.sum,
    Matrix.sum_apply,Matrix.smul_apply,source_matrixPolynomial_diagonal_zero,
    smul_zero,Finset.sum_const_zero]

end EllipsoidFitting.Graph.RemainingScaffold.InitialUsedColumn

end

/-! ## `initial_used_column_normal` -/

section

open Matrix Polynomial
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.RemainingScaffold.InitialUsedColumn
open GaussianPolynomialEnergy GaussianMehler GaussianCreationMoment
  MPInsertion.GaussianIBP FreshBoundaryUsedRows VerticalLong.SingleHitDefect
variable {d m : ℕ}

theorem two_creation_mul_fresh (r : Fin m) (a b : Fin d) (P : SamplePoly d m)
    (ha : MvPolynomial.pderiv (r,a) P=0) (hb : MvPolynomial.pderiv (r,b) P=0) :
    creationOperator d (r,a) (creationOperator d (r,b) P)=
      (MvPolynomial.X (r,a)*MvPolynomial.X (r,b)-
        MvPolynomial.C ((d : ℝ)⁻¹)*coordinateDelta (r,a) (r,b))*P := by
  have hbc : creationOperator d (r,b) P=MvPolynomial.X (r,b)*P := by
    simp only [creationOperator,LinearMap.coe_mk,AddHom.coe_mk,hb,smul_zero,sub_zero]
  rw [hbc]
  simp only [creationOperator,LinearMap.coe_mk,AddHom.coe_mk,MvPolynomial.pderiv_mul,
    ha,mul_zero,add_zero,MvPolynomial.smul_eq_C_mul,MvPolynomial.pderiv_X,
    Pi.single_apply,coordinateDelta]
  by_cases hab : a=b
  · subst b
    simp only [ite_true]
    ring
  · simp only [Prod.mk.injEq,true_and,hab,Ne.symm hab,ite_false,zero_mul,mul_zero,sub_zero]
    ring

/-- Centering the repeated old column leaves precisely the two boundary
contacts. This identity keeps the entire fresh signed coefficient intact. -/
theorem boundaryH2_coordinate_pair_normal (r : Fin m) (a i j : Fin d)
    (hij : i ≠ j) (P : SamplePoly d m)
    (hfresh : ∀k : Fin d,MvPolynomial.pderiv (r,k) P=0) :
    boundaryH2Polynomial r a*MvPolynomial.X (r,i)*MvPolynomial.X (r,j)*P=
      creationOperator d (r,a) (creationOperator d (r,a)
        (creationOperator d (r,i) (creationOperator d (r,j) P)))+
      (2/(d : ℝ)) •
        ((if a=i then creationOperator d (r,a) (creationOperator d (r,j) P) else 0)+
          (if a=j then creationOperator d (r,a) (creationOperator d (r,i) P) else 0)) := by
  rw [fourth_creation_mul_of_fresh d _ _ _ _ P (hfresh a) (hfresh a) (hfresh i) (hfresh j)]
  rw [two_creation_mul_fresh r a j P (hfresh a) (hfresh j),
    two_creation_mul_fresh r a i P (hfresh a) (hfresh i)]
  simp only [fourthWickPolynomial,coordinateDelta,boundaryH2Polynomial,
    Prod.mk.injEq,true_and,ite_true,hij,ite_false,MvPolynomial.smul_eq_C_mul,
    div_eq_mul_inv,map_mul,map_ofNat]
  by_cases hai : a=i <;> by_cases haj : a=j
  · exact (hij (hai.symm.trans haj)).elim
  · subst a
    simp only [hij,ite_true,ite_false]
    ring
  · subst a
    simp only [Ne.symm hij,ite_true,ite_false]
    ring
  · simp only [hai,haj,ite_false]
    ring

noncomputable def usedColumnNativeCoefficient (K : PolyMat (Fin m × Fin d) d)
    (r : Fin m) (a i j : Fin d) : SamplePoly d m := singleMaskLinear r a (K i j)

noncomputable def usedColumnNormalPolynomial (K : PolyMat (Fin m × Fin d) d)
    (r : Fin m) : SamplePoly d m :=
  divergencePolynomial d (usedFourthLastField (usedColumnNativeCoefficient K)) (r,PUnit.unit)+
    (2/(d : ℝ)) •
      (divergencePolynomial d (usedSecondLastField
        (fun r a j=>usedColumnNativeCoefficient K r a a j)) (r,PUnit.unit)+
       divergencePolynomial d (usedSecondLastField
        (fun r a i=>usedColumnNativeCoefficient K r a i a)) (r,PUnit.unit))

/-- The literal polynomial is exactly the four-creation term and its two
contacts, with the output row retained throughout. -/
theorem usedColumnConstraintPolynomial_eq_normal (K : PolyMat (Fin m × Fin d) d)
    (hfresh : ∀r a i j k,MvPolynomial.pderiv (r,k) (singleMaskLinear r a (K i j))=0)
    (hdiag : ∀i,K i i=0) (r : Fin m) :
    usedColumnConstraintPolynomial r K=usedColumnNormalPolynomial K r := by
  have hterm (a i j : Fin d) :
      boundaryH2Polynomial r a*MvPolynomial.X (r,i)*MvPolynomial.X (r,j)*
        singleMaskLinear r a (K i j)=
      creationOperator d (r,a) (creationOperator d (r,a)
        (creationOperator d (r,i) (creationOperator d (r,j) (singleMaskLinear r a (K i j)))))+
      (2/(d : ℝ)) •
        ((if a=i then creationOperator d (r,a) (creationOperator d (r,j)
          (singleMaskLinear r a (K i j))) else 0)+
         (if a=j then creationOperator d (r,a) (creationOperator d (r,i)
          (singleMaskLinear r a (K i j))) else 0)) := by
    by_cases hij : i=j
    · subst j
      simp only [hdiag,map_zero,mul_zero,ite_self,add_zero,smul_zero]
    · exact boundaryH2_coordinate_pair_normal r a i j hij _ (hfresh r a i j)
  simp only [usedColumnConstraintPolynomial,LinearMap.coe_mk,AddHom.coe_mk,hterm,
    Finset.sum_add_distrib,←Finset.smul_sum,usedColumnNormalPolynomial,
    usedFourth_divergence,usedSecond_divergence,usedColumnNativeCoefficient]
  refine congrArg (_ + ·) (congrArg ((2 / (d : ℝ)) • ·) ?_)
  simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]

end EllipsoidFitting.Graph.RemainingScaffold.InitialUsedColumn

end

/-! ## `initial_used_column_moment` -/

section

open Matrix Polynomial MeasureTheory
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.RemainingScaffold.InitialUsedColumn
open GaussianPolynomialEnergy GaussianMehler GaussianCreationMoment
  MPInsertion.GaussianIBP DoubleHitMoments UsedBoundaryMoments VerticalLong.SingleHitDefect
variable {d m : ℕ}

theorem used_left_contact_energy_moment_le
    (F : Fin m → Fin d → Fin d → Fin d → SamplePoly d m) (q : ℕ) :
    expectation d m ((∑r : Fin m,∑a : Fin d,∑j : Fin d,F r a a j^2)^q) ≤
      expectation d m ((∑r : Fin m,∑a : Fin d,∑i : Fin d,∑j : Fin d,F r a i j^2)^q) := by
  apply integral_mono (integrable_eval _) (integrable_eval _)
  intro v
  simp only [map_pow,map_sum]
  apply pow_le_pow_left₀ (by positivity)
  apply Finset.sum_le_sum
  intro r _
  apply Finset.sum_le_sum
  intro a _
  exact Finset.single_le_sum
    (f:=fun i : Fin d=>∑j : Fin d,(MvPolynomial.eval (fun rc=>v rc.1 rc.2) (F r a i j))^2)
    (fun i _=>by positivity) (Finset.mem_univ a)

theorem used_right_contact_energy_moment_le
    (F : Fin m → Fin d → Fin d → Fin d → SamplePoly d m) (q : ℕ) :
    expectation d m ((∑r : Fin m,∑a : Fin d,∑i : Fin d,F r a i a^2)^q) ≤
      expectation d m ((∑r : Fin m,∑a : Fin d,∑i : Fin d,∑j : Fin d,F r a i j^2)^q) := by
  apply integral_mono (integrable_eval _) (integrable_eval _)
  intro v
  simp only [map_pow,map_sum]
  apply pow_le_pow_left₀ (by positivity)
  apply Finset.sum_le_sum
  intro r _
  apply Finset.sum_le_sum
  intro a _
  apply Finset.sum_le_sum
  intro i _
  exact Finset.single_le_sum
    (f:=fun j : Fin d=>(MvPolynomial.eval (fun rc=>v rc.1 rc.2) (F r a i j))^2)
    (fun j _=>sq_nonneg _) (Finset.mem_univ a)

theorem usedColumnNativeCoefficient_mem (D : ℕ) (hD : 1 ≤ D)
    (K : PolyMat (Fin m × Fin d) d) (hK : ∀i j,K i j ∈ chaosSubmodule d D)
    (r : Fin m) (a i j : Fin d) :
    usedColumnNativeCoefficient K r a i j ∈ chaosSubmodule d D := by
  exact usedColumnCoefficientField_mem D hD (fun ij : Fin d × Fin d=>K ij.1 ij.2)
    (fun ij=>hK ij.1 ij.2) (r,(a,(i,j)))

theorem usedColumnNativeCoefficient_energy (K : PolyMat (Fin m × Fin d) d) :
    (∑r : Fin m,∑a : Fin d,∑i : Fin d,∑j : Fin d,usedColumnNativeCoefficient K r a i j^2)=
      hilbertEnergyPolynomial (usedColumnCoefficientField (fun ij : Fin d × Fin d=>K ij.1 ij.2)) := by
  simp only [hilbertEnergyPolynomial,Fintype.sum_prod_type]
  rfl

noncomputable def usedColumnMomentNumerator (D : ℕ) : ℝ :=
  (2 : ℝ)^40*(D+4 : ℝ)^4*freshRowMomentConstant D*columnOccupancyMomentConstant D

theorem usedColumnNormalPolynomial_moment_sixteen_le (hd : 0 < d)
    (D : ℕ) (hD : 1 ≤ D) (K : PolyMat (Fin m × Fin d) d)
    (hK : ∀i j,K i j ∈ chaosSubmodule d D) :
    expectation d m (hilbertEnergyPolynomial (usedColumnNormalPolynomial K)^16) ≤
      ((m : ℝ)*usedColumnMomentNumerator D/(d : ℝ)^4)^16*
        expectation d m (hilbertEnergyPolynomial (fun ij : Fin d × Fin d=>K ij.1 ij.2)^16) := by
  let F := usedColumnNativeCoefficient K
  let E := expectation d m ((∑r : Fin m,∑a : Fin d,∑i : Fin d,∑j : Fin d,F r a i j^2)^16)
  let C2 : ℝ := 64*(16 : ℝ)^2*(D+2 : ℝ)^2/(d : ℝ)^2
  let C : ℝ := (2 : ℝ)^38*(D+4 : ℝ)^4/(d : ℝ)^4
  let P4 : Fin m → SamplePoly d m := fun r=>
    divergencePolynomial d (usedFourthLastField F) (r,PUnit.unit)
  let PL : Fin m → SamplePoly d m := fun r=>
    divergencePolynomial d (usedSecondLastField (fun r a j=>F r a a j)) (r,PUnit.unit)
  let PR : Fin m → SamplePoly d m := fun r=>
    divergencePolynomial d (usedSecondLastField (fun r a i=>F r a i a)) (r,PUnit.unit)
  have hF := usedColumnNativeCoefficient_mem D hD K hK
  have hE : 0 ≤ E := by
    apply expectation_nonneg
    intro v
    simp only [map_pow,map_sum]
    positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hC2 : 0 ≤ C2 := by dsimp [C2]; positivity
  have h4 : expectation d m (hilbertEnergyPolynomial P4^16) ≤ C^16*E := by
    have hh := usedFourthCreation_moment_le D F hF 16
    have hc : 4096*(16 : ℝ)^4*(D+4 : ℝ)^4/(d : ℝ)^4 ≤ C := by
      dsimp [C]
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      norm_num
    apply le_trans (by simpa only [P4,hilbertEnergyPolynomial,divergenceEnergyPolynomial,
      Fintype.sum_prod_type,Fintype.sum_unique] using hh)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hc 16) hE
  have hL : expectation d m (hilbertEnergyPolynomial PL^16) ≤ C2^16*E := by
    have hh := usedSecondCreation_moment_le D (fun r a j=>F r a a j)
      (fun r a j=>hF r a a j) 16
    have he := used_left_contact_energy_moment_le F 16
    apply le_trans (by simpa only [PL,hilbertEnergyPolynomial,divergenceEnergyPolynomial,
      Fintype.sum_prod_type,Fintype.sum_unique,C2] using hh)
    exact mul_le_mul_of_nonneg_left he (pow_nonneg hC2 16)
  have hR : expectation d m (hilbertEnergyPolynomial PR^16) ≤ C2^16*E := by
    have hh := usedSecondCreation_moment_le D (fun r a i=>F r a i a)
      (fun r a i=>hF r a i a) 16
    have he := used_right_contact_energy_moment_le F 16
    apply le_trans (by simpa only [PR,hilbertEnergyPolynomial,divergenceEnergyPolynomial,
      Fintype.sum_prod_type,Fintype.sum_unique,C2] using hh)
    exact mul_le_mul_of_nonneg_left he (pow_nonneg hC2 16)
  have hLR : expectation d m (hilbertEnergyPolynomial (fun r=>PL r+PR r)^16) ≤ (4*C2)^16*E := by
    apply ((hs_add_sixteen_le PL PR).trans
      (mul_le_mul_of_nonneg_left (add_le_add hL hR) (by positivity : (0 : ℝ) ≤ 2^31))).trans_eq
    rw [mul_pow]
    ring
  have hscaled : expectation d m
      (hilbertEnergyPolynomial (fun r=>(2/(d : ℝ)) • (PL r+PR r))^16) ≤ C^16*E := by
    rw [expectation_hs_smul]
    apply (mul_le_mul_of_nonneg_left hLR (by positivity : 0 ≤ ((2/(d : ℝ))^2)^16)).trans
    have hp : (D+2 : ℝ)^2 ≤ (D+4 : ℝ)^4 := by
      have hbase : (D+2 : ℝ) ≤ (D+4 : ℝ)^2 := by nlinarith [sq_nonneg (D : ℝ)]
      simpa only [←pow_mul,show (2 : ℕ)*2=4 by omega] using
        pow_le_pow_left₀ (by positivity) hbase 2
    have hc : (2/(d : ℝ))^2*(4*C2) ≤ C := by
      have he : (2/(d : ℝ))^2*(4*C2)=262144*(D+2 : ℝ)^2/(d : ℝ)^4 := by dsimp [C2]; ring
      rw [he]
      dsimp [C]
      apply div_le_div_of_nonneg_right _ (by positivity)
      calc
        _ ≤ 262144*(D+4 : ℝ)^4 := mul_le_mul_of_nonneg_left hp (by norm_num)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    calc
      _ = ((2/(d : ℝ))^2*(4*C2))^16*E := by rw [mul_pow]; ring
      _ ≤ C^16*E := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hc 16) hE
  have hnormal : expectation d m (hilbertEnergyPolynomial (usedColumnNormalPolynomial K)^16) ≤
      (4*C)^16*E := by
    have hh := hs_add_sixteen_le P4 (fun r=>(2/(d : ℝ)) • (PL r+PR r))
    apply (hh.trans (mul_le_mul_of_nonneg_left (add_le_add h4 hscaled)
      (by positivity : (0 : ℝ) ≤ 2^31))).trans_eq
    rw [mul_pow]
    ring
  have he := usedColumnCoefficientField_moment_sixteen_le hd D hD
    (fun ij : Fin d × Fin d=>K ij.1 ij.2) (fun ij=>hK ij.1 ij.2)
  rw [←usedColumnNativeCoefficient_energy] at he
  apply (hnormal.trans (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (4*C)^16))).trans_eq
  simp only [C,usedColumnMomentNumerator,mul_pow,div_pow]
  ring

/-- The actual used-column coordinate energy gains d^-4 before the single
sample-row repetition and the original signed-source moment are paid. -/
theorem usedColumnConstraintPolynomial_moment_sixteen_le (hd : 0 < d)
    (D : ℕ) (hD : 1 ≤ D) (K : PolyMat (Fin m × Fin d) d)
    (hK : ∀i j,K i j ∈ chaosSubmodule d D)
    (hfresh : ∀r a i j k,MvPolynomial.pderiv (r,k) (singleMaskLinear r a (K i j))=0)
    (hdiag : ∀i,K i i=0) :
    expectation d m (hilbertEnergyPolynomial (fun r=>usedColumnConstraintPolynomial r K)^16) ≤
      ((m : ℝ)*usedColumnMomentNumerator D/(d : ℝ)^4)^16*
        expectation d m (hilbertEnergyPolynomial (fun ij : Fin d × Fin d=>K ij.1 ij.2)^16) := by
  simp_rw [usedColumnConstraintPolynomial_eq_normal K hfresh hdiag]
  exact usedColumnNormalPolynomial_moment_sixteen_le hd D hD K hK

end EllipsoidFitting.Graph.RemainingScaffold.InitialUsedColumn

end
