import graph.polynomial.vertical.column
import graph.lifted_inverse_energy_event
import graph.vertical.initial.structural_inflation
import graph.vertical.gram_column_number
import graph.vertical.source.boundary_derivatives
import graph.product_gaussian_polynomial_ibp
import graph.vertical.gaussian.linear_hilbert_moment
import graph.vertical.gaussian.pair_collision_probability

/-!
# Column bias opening

This module collects the following parts, each in its own section:

- `cross_row`: Restoring an erased physical column tests a row of the literal lift
- `erased_boundary`: Erasing a boundary coordinate of an actual regular graph matrix
- `column_homogeneity`: Exact quadratic dependence of a measured graph on one physical column
- `column_quadratic`: Conditional quadratic-form coefficients for a restored physical column
- `column_conditional_mean`: The exact conditional mean of the restored-source pin
- `column_bias_opening`: Opening two distinct physical columns in the coordinate bias
-/

/-! ## `cross_row` -/

section

/-! # Restoring an erased physical column tests a row of the literal lift -/
open Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.PhysicalColumnLeverage
open CompressedLiftGram CompressedLiftGram.PolynomialDiagonal
variable {d m : ℕ}

theorem erasedCross_transpose_mulVec (v : Fin m→ Fin d→ℝ) (i : Fin d) (z : Fin m→ℝ) :
    (erasedCross v i)ᵀ *ᵥ z=(offdiagLift v z) i := by
  funext j
  by_cases h : j=i
  · subst j
    simp [erasedCross,columnCross,erasePhysicalPair,Matrix.mulVec,dotProduct,offdiagLift_apply,SeedAlgebra.seedOffDiag]
  · simp only [erasedCross,columnCross,erasePhysicalPair,Matrix.transpose_apply,Matrix.mulVec,dotProduct,
      offdiagLift_apply,SeedAlgebra.seedOffDiag,ite_eq_right (Ne.symm h),liftMap_apply,Matrix.sum_apply,Matrix.smul_apply,
      smul_eq_mul,Matrix.vecMulVec_apply,h,or_self,ite_false]
    exact Finset.sum_congr rfl fun r _=>by ring

theorem erasedCross_transpose_euclidean_le (v : Fin m→ Fin d→ℝ) (i : Fin d) (z : Fin m→ℝ) :
    euclidean ((erasedCross v i)ᵀ *ᵥ z)≤‖offdiagLift v z‖ := by
  rw [erasedCross_transpose_mulVec]
  let A := offdiagLift v z
  have he : A i=Aᵀ *ᵥ Pi.single i 1 := by
    funext j
    change A i j=(fun k=>A k j) ⬝ᵥ Pi.single i 1
    rw [dotProduct_single,mul_one]
  have ho : euclidean (Pi.single i (1:ℝ))=1 := by
    apply (sq_eq_sq₀ (euclidean_nonneg _) zero_le_one).mp
    simp [euclidean_sq]
  change euclidean (A i)≤‖A‖
  rw [he]
  exact (euclidean_mulVec _ _).trans_eq (by rw [ho,mul_one,realMatrix_l2_opNorm_transpose])

end EllipsoidFitting.Graph.PhysicalColumnLeverage

end

/-! ## `erased_boundary` -/

section

/-! # Erasing a boundary coordinate of an actual regular graph matrix -/

open Matrix Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.PhysicalColumnLeverage
open ProperRecursion CompressedLiftGram HorizontalSpaceSupport MPInsertion.GaussianIBP
variable {d m : ℕ}

private theorem boundary_weight_zero (τ : FramedShape) (hτ : τ.RegularColumns)
    (v : Fin m → Fin d → ℝ) (i : Fin d) (S : Fin τ.squares ↪ Fin m)
    (C : Fin (τ.interior+2) ↪ Fin d) (b : Fin (τ.interior+2)) (hb : b.val<2) (hc : C b=i) :
    τ.toShape.labelingWeight (erasePhysicalPair v i i) S C=0 := by
  have hs : (∑r : Fin τ.squares,τ.edge r b)=1 := by
    have h:=hτ b.val
    simpa only [FramedShape.column,FramedShape.value,Fin.isLt,b.isLt,and_self,ite_true,ite_eq_left hb] using h
  obtain ⟨r,hr⟩ : ∃r : Fin τ.squares,τ.edge r b≠0 := by
    by_contra! hn
    simp only [hn,Finset.sum_const_zero] at hs
    omega
  have hre : τ.edge r b=1 := by
    have h := Finset.single_le_sum (f:=fun j : Fin τ.squares => τ.edge j b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
    omega
  unfold BipartiteShape.labelingWeight
  apply Finset.prod_eq_zero (Finset.mem_univ r)
  apply Finset.prod_eq_zero (Finset.mem_univ b)
  change (sampleHermite d (τ.edge r b)).eval (erasePhysicalPair v i i (S r) (C b))=0
  simp [hre,hc,erasePhysicalPair]

private theorem erased_shape_entry (τ : FramedShape) (hτ : τ.RegularColumns)
    (v : Fin m → Fin d → ℝ) (i j k : Fin d) (h : j=i ∨ k=i) :
    τ.toShape.matrix (erasePhysicalPair v i i) j k=0 := by
  apply Finset.sum_eq_zero
  intro S _
  apply Finset.sum_eq_zero
  intro C _
  split_ifs with he
  · rcases h with h|h
    · exact boundary_weight_zero τ hτ v i S C τ.toShape.left (by change 0<2;decide) (he.1.trans h)
    · exact boundary_weight_zero τ hτ v i S C τ.toShape.right (by change 1<2;decide) (he.2.trans h)
  · rfl

theorem erased_entry_zero (H : FramedCombination) (hH : ∀τ∈H.support,τ.RegularColumns)
    (v : Fin m → Fin d → ℝ) (i j k : Fin d) (h : j=i ∨ k=i) :
    evaluateFramed (erasePhysicalPair v i i) H j k=0 := by
  simp only [evaluateFramed,Finsupp.linearCombination_apply,Finsupp.sum,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  apply Finset.sum_eq_zero
  intro τ hτ
  rw [erased_shape_entry τ (hH τ hτ) v i j k h,mul_zero]

/-- A proper graph vanishes on the erased boundary row and column, so its
evaluated erased matrix has exactly the same measurements on both samples. -/
theorem constraint_erased_eq (H : FramedCombination) (hH : ∀τ∈H.support,τ.RegularColumns)
    (v : Fin m → Fin d → ℝ) (i : Fin d) :
    let Z := erasePhysicalPair v i i
    constraintMap v (evaluateFramed Z H) = constraintMap Z (evaluateFramed Z H) := by
  dsimp only
  let Z := erasePhysicalPair v i i
  ext r
  simp only [constraintMap_apply,dotProduct,mulVec,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  by_cases hj : j=i
  · rw [erased_entry_zero H hH v i j k (Or.inl hj)]
    simp
  by_cases hk : k=i
  · rw [erased_entry_zero H hH v i j k (Or.inr hk)]
    simp
  · simp [erasePhysicalPair,hj,hk]

theorem horizontal_constraint_erased_eq (H : FramedCombination) (hH : H∈horizontalSpace)
    (v : Fin m → Fin d → ℝ) (i : Fin d) :
    let Z := erasePhysicalPair v i i
    constraintMap v (evaluateFramed Z H) = constraintMap Z (evaluateFramed Z H) :=
  constraint_erased_eq H (fun τ hτ => InitialRootedWick.horizontal_source_regularColumns (horizontalSpace_support hH τ hτ)) v i

end EllipsoidFitting.Graph.PhysicalColumnLeverage

end

/-! ## `column_homogeneity` -/

section

/-! # Exact quadratic dependence of a measured graph on one physical column -/

open Matrix Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.PhysicalColumnLeverage
open ProperRecursion CompressedLiftGram HorizontalSpaceSupport
variable {d m : ℕ}

/-- Multiply a single physical coordinate of every sample by the same scalar. -/
def scalePhysicalColumn (v : Fin m → Fin d → ℝ) (i : Fin d) (t : ℝ) : Fin m → Fin d → ℝ :=
  fun r j => if j=i then t*v r j else v r j

@[simp] theorem scalePhysicalColumn_one (v : Fin m → Fin d → ℝ) (i : Fin d) :
    scalePhysicalColumn v i 1=v := by ext r j;simp [scalePhysicalColumn]

@[simp] theorem scalePhysicalColumn_zero (v : Fin m → Fin d → ℝ) (i : Fin d) :
    scalePhysicalColumn v i 0=erasePhysicalPair v i i := by ext r j;simp [scalePhysicalColumn,erasePhysicalPair]

private def QuadScale (f : ℝ → ℝ) := ∀t,f t=f 0+t^2*(f 1-f 0)

private theorem quadratic_sum {α : Type*} (s : Finset α) (F : α → ℝ → ℝ)
    (h : ∀a∈s,QuadScale (F a)) : QuadScale (fun t => ∑a∈s,F a t) := by
  intro t
  simp only [Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun a ha => h a ha t)

private noncomputable def columnFactor {n : ℕ} (d u : ℕ) (k : Fin n → ℕ) (y : ℝ) (x : Fin n → ℝ) : ℝ :=
  y^u * ∏q,(sampleHermite d (k q)).eval (x q)

/-- A closed graph column puts degree two in the chosen physical coordinate,
including any endpoint factors supplied by the measurement. -/
private theorem factor_quad {n : ℕ} (u : ℕ) (k : Fin n → ℕ) (hk : u+∑q,k q=2)
    (y : ℝ) (x : Fin n → ℝ) :
    QuadScale (fun t => columnFactor d u k (t*y) (fun q => t*x q)) := by
  have hle (q : Fin n) : k q≤∑r,k r := Finset.single_le_sum (f:=k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
  by_cases hh : ∃q,k q=2
  · obtain ⟨q,hq⟩ := hh
    have hu : u=0 := by have h:=hle q;omega
    have hz := Finset.add_sum_erase Finset.univ k (Finset.mem_univ q)
    have he : (∑r∈Finset.univ.erase q,k r)=0 := by omega
    have hs (r : Fin n) (hr : r≠q) : k r=0 := by
      have h := Finset.single_le_sum (s:=Finset.univ.erase q) (f:=k) (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hr,Finset.mem_univ r⟩)
      omega
    have hf (t : ℝ) : columnFactor d u k (t*y) (fun r => t*x r)=
        (t*x q)^2-(d:ℝ)⁻¹ := by
      rw [columnFactor,hu,pow_zero,one_mul,Finset.prod_eq_single q,hq]
      · simp [sampleHermite];ring
      · intro r _ hr;simp [hs r hr]
      · simp
    intro t
    simp only [hf]
    ring
  · push Not at hh
    have he (t : ℝ) (q : Fin n) : (sampleHermite d (k q)).eval (t*x q)=
        t^(k q)*(sampleHermite d (k q)).eval (x q) := by
      have h := hle q
      rcases (show k q=0 ∨ k q=1 by have hh':=hh q;omega) with h|h <;> simp [h]
    have hf (t : ℝ) : columnFactor d u k (t*y) (fun r => t*x r)=t^2*columnFactor d u k y x := by
      simp only [columnFactor,mul_pow,he,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
      rw [←hk,pow_add]
      ring
    intro t
    dsimp only
    rw [hf t,hf 0,hf 1]
    ring

private def leftColumn (τ : FramedShape) : Fin (τ.interior+2) := ⟨0,by omega⟩
private def rightColumn (τ : FramedShape) : Fin (τ.interior+2) := ⟨1,by omega⟩

private noncomputable def boundaryCount (τ : FramedShape) (b : Fin (τ.interior+2)) : ℕ :=
  (if b=leftColumn τ then 1 else 0)+(if b=rightColumn τ then 1 else 0)

private theorem closed_degree (τ : FramedShape) (hτ : τ.RegularColumns) (b : Fin (τ.interior+2)) :
    boundaryCount τ b+(∑q : Fin τ.squares,τ.edge q b)=2 := by
  have h := hτ b.val
  simp only [FramedShape.column,FramedShape.value,Fin.isLt,b.isLt,and_self,ite_true] at h
  have hl : b=leftColumn τ ↔ b.val=0 := Fin.ext_iff
  have hr : b=rightColumn τ ↔ b.val=1 := Fin.ext_iff
  simp only [boundaryCount,hl,hr]
  split_ifs at * <;> omega

private noncomputable def labelColumn (τ : FramedShape) (v : Fin m → Fin d → ℝ) (a : Fin m)
    (S : Fin τ.squares ↪ Fin m) (C : Fin (τ.interior+2) ↪ Fin d) (b : Fin (τ.interior+2)) :=
  columnFactor d (boundaryCount τ b) (fun r => τ.edge r b) (v a (C b)) (fun r => v (S r) (C b))

private theorem labelColumns_product (τ : FramedShape) (v : Fin m → Fin d → ℝ) (a : Fin m)
    (S : Fin τ.squares ↪ Fin m) (C : Fin (τ.interior+2) ↪ Fin d) :
    (∏b,labelColumn τ v a S C b) =
      v a (C τ.toShape.left)*v a (C τ.toShape.right)*τ.toShape.labelingWeight v S C := by
  simp only [labelColumn,columnFactor,boundaryCount,pow_add,Finset.prod_mul_distrib]
  have h (q : Fin (τ.interior+2)) : (∏b,v a (C b)^(if b=q then 1 else 0 : ℕ))=v a (C q) := by
    simp only [apply_ite,pow_one,pow_zero,Finset.prod_ite_eq',Finset.mem_univ,ite_true]
  exact congrArg₂ (·*·) (congrArg₂ (·*·) (h (leftColumn τ)) (h (rightColumn τ))) Finset.prod_comm

private theorem labels_quad (τ : FramedShape) (hτ : τ.RegularColumns) (v : Fin m → Fin d → ℝ)
    (i : Fin d) (a : Fin m) (S : Fin τ.squares ↪ Fin m) (C : Fin (τ.interior+2) ↪ Fin d) :
    QuadScale (fun t => ∏b,labelColumn τ (scalePhysicalColumn v i t) a S C b) := by
  have hne (t : ℝ) (b : Fin (τ.interior+2)) (hn : C b≠i) :
      labelColumn τ (scalePhysicalColumn v i t) a S C b=labelColumn τ v a S C b := by
    simp [labelColumn,scalePhysicalColumn,hn]
  by_cases hi : i∈Set.range C
  · obtain ⟨b,hb⟩ := hi
    let L := ∏q∈Finset.univ.erase b,labelColumn τ v a S C q
    let f := fun t => labelColumn τ (scalePhysicalColumn v i t) a S C b
    have he (t : ℝ) : (∏q,labelColumn τ (scalePhysicalColumn v i t) a S C q)=L*f t := by
      rw [←Finset.prod_erase_mul (s:=Finset.univ) _ (Finset.mem_univ b)]
      congr 1
      exact Finset.prod_congr rfl (fun q hq => hne t q fun hh => (Finset.mem_erase.mp hq).1 (C.injective (hh.trans hb.symm)))
    have hf : QuadScale f := by
      simpa only [f,labelColumn,scalePhysicalColumn,hb,ite_true] using
        factor_quad (d:=d) (boundaryCount τ b) (fun r : Fin τ.squares => τ.edge r b) (closed_degree τ hτ b)
          (v a i) (fun r => v (S r) i)
    intro t
    simp only [he]
    rw [hf t]
    ring
  · have he (t : ℝ) : (∏b,labelColumn τ (scalePhysicalColumn v i t) a S C b)=∏b,labelColumn τ v a S C b :=
      Finset.prod_congr rfl fun b _ => hne t b (fun h => hi ⟨b,h⟩)
    intro t
    simp only [he,sub_self,mul_zero,add_zero]

private theorem shape_quad (τ : FramedShape) (hτ : τ.RegularColumns) (v : Fin m → Fin d → ℝ)
    (i : Fin d) (a : Fin m) :
    QuadScale (fun t => let w := scalePhysicalColumn v i t; constraintMap w (τ.toShape.matrix w) a) := by
  simp only [WrapProductBridge.constraint_graph_labeling_sum]
  apply quadratic_sum
  intro S _
  apply quadratic_sum
  intro C _ t
  have hh := labels_quad τ hτ v i a S C t
  dsimp only at hh ⊢
  let f := fun t => labelColumns_product τ (scalePhysicalColumn v i t) a S C
  exact (f t).symm.trans (hh.trans (congrArg₂ (·+·) (f 0) (congrArg (t^2*·) (congrArg₂ (·-·) (f 1) (f 0)))))

/-- The change in every measured source row is homogeneous quadratic in the
literal restored physical column, independently of the source graph size. -/
theorem measured_source_column_scale (H : FramedCombination) (hH : ∀τ∈H.support,τ.RegularColumns)
    (v : Fin m → Fin d → ℝ) (i : Fin d) (t : ℝ) :
    let Z := erasePhysicalPair v i i
    let w := scalePhysicalColumn v i t
    constraintMap w (evaluateFramed w H)-constraintMap Z (evaluateFramed Z H)=
      t^2 • (constraintMap v (evaluateFramed v H)-constraintMap Z (evaluateFramed Z H)) := by
  dsimp only
  ext a
  have hh : QuadScale (fun t => let w := scalePhysicalColumn v i t;constraintMap w (evaluateFramed w H) a) := by
    simp only [evaluateFramed,Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    apply quadratic_sum
    intro τ hτ t
    have h := shape_quad τ (hH τ hτ) v i a t
    dsimp only at h ⊢
    rw [h]
    ring
  have h := hh t
  simp only [scalePhysicalColumn_zero,scalePhysicalColumn_one] at h
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  linarith only [h]

end EllipsoidFitting.Graph.PhysicalColumnLeverage

end

/-! ## `column_quadratic` -/

section

/-! # Conditional quadratic-form coefficients for a restored physical column -/

open Matrix Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.PhysicalColumnLeverage
open ProperRecursion OriginalEstimatesProof CompressedLiftGram MPInsertion.GaussianIBP
variable {d m : ℕ}

def restoreColumn (Z : Fin m → Fin d → ℝ) (i : Fin d) (x : Fin m → ℝ) : Fin m → Fin d → ℝ :=
  fun r j => if j=i then x r else Z r j

private noncomputable def ray (x : Fin m → ℝ) : MvPolynomial (Fin m) ℝ →+* ℝ[X] :=
  MvPolynomial.eval₂Hom Polynomial.C (fun r => Polynomial.C (x r)*Polynomial.X)

private theorem ray_eval (x : Fin m → ℝ) (t : ℝ) (P : MvPolynomial (Fin m) ℝ) :
    (ray x P).eval t = MvPolynomial.eval (t • x) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [ray]
  | add P Q hP hQ => simp only [map_add,Polynomial.eval_add,hP,hQ]
  | mul_X P r h => simp only [map_mul,ray,MvPolynomial.eval₂Hom_X',eval_mul,eval_C,eval_X,MvPolynomial.eval_X] at h ⊢;change _ = _*(t*x r);rw [h];ring

private theorem ray_coefficients (P : MvPolynomial (Fin m) ℝ) :
    ∃(z : Fin m → ℝ) (B : Mat m), ∀x,
      (ray x P).coeff 1=z ⬝ᵥ x ∧ (ray x P).coeff 2=x ⬝ᵥ (B *ᵥ x) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0,0,fun x => ?_⟩
    simp [ray]
  | add P Q hP hQ =>
    obtain ⟨u,A,hu⟩ := hP
    obtain ⟨v,B,hv⟩ := hQ
    refine ⟨u+v,A+B,fun x => ?_⟩
    simp only [map_add,coeff_add,add_dotProduct,add_mulVec,dotProduct_add,(hu x).1,(hu x).2,(hv x).1,(hv x).2,and_self]
  | mul_X P r hP =>
    obtain ⟨z,B,h⟩ := hP
    refine ⟨Pi.single r (MvPolynomial.eval 0 P),vecMulVec (Pi.single r 1) z,fun x => ?_⟩
    have hX : ray x (MvPolynomial.X r)=Polynomial.C (x r)*Polynomial.X := by simp [ray]
    have h₀ : (ray x P).coeff 0=MvPolynomial.eval 0 P := by
      rw [coeff_zero_eq_eval_zero,ray_eval,zero_smul]
    have hc₁ (q : ℝ[X]) : (q*Polynomial.X).coeff 1=q.coeff 0 := coeff_mul_X q 0
    have hc₂ (q : ℝ[X]) : (q*Polynomial.X).coeff 2=q.coeff 1 := coeff_mul_X q 1
    simp only [map_mul,hX,←mul_assoc,hc₁,hc₂,coeff_mul_C,h₀,(h x).1,
      single_dotProduct,vecMulVec_mulVec,op_smul_eq_smul,dotProduct_smul,smul_eq_mul,dotProduct_single,mul_one]
    exact ⟨trivial,trivial⟩

/-- A homogeneous quadratic polynomial function on the restored rows is a
literal matrix quadratic, even when the original source polynomial has high degree. -/
private theorem conditional_quadratic_representation (P : MvPolynomial (Fin m) ℝ)
    (hP : ∀t x,MvPolynomial.eval (t • x) P=MvPolynomial.eval 0 P+t^2*(MvPolynomial.eval x P-MvPolynomial.eval 0 P)) :
    ∃B : Mat m,∀x,MvPolynomial.eval x P-MvPolynomial.eval 0 P=x ⬝ᵥ (B *ᵥ x) := by
  obtain ⟨_,B,hB⟩ := ray_coefficients P
  refine ⟨B,fun x => ?_⟩
  have he : ray x P = Polynomial.C (MvPolynomial.eval 0 P)+
      Polynomial.C (MvPolynomial.eval x P-MvPolynomial.eval 0 P)*Polynomial.X^2 := by
    apply Polynomial.funext
    intro t
    rw [ray_eval,hP]
    simp only [eval_add,eval_C,eval_mul,eval_pow,eval_X]
    ring
  have hh := (hB x).2
  simpa only [he,coeff_add,coeff_C_of_ne_zero (by decide : (2:ℕ)≠0),coeff_C_mul_X_pow,ite_true,zero_add] using hh

private noncomputable def restoredPolynomial (H : FramedCombination) (Z : Fin m → Fin d → ℝ) (i : Fin d) (r : Fin m) :
    MvPolynomial (Fin m) ℝ := MvPolynomial.bind₁ (fun p : Fin m × Fin d =>
      if p.2=i then MvPolynomial.X p.1 else MvPolynomial.C (Z p.1 p.2)) (sourceConstraintRow r (framedPolynomial d m H))

noncomputable def restoredMeasurement (H : FramedCombination) (Z : Fin m → Fin d → ℝ) (i : Fin d) (x : Fin m → ℝ) :=
  let v := restoreColumn Z i x
  constraintMap v (evaluateFramed v H)

private theorem restoredPolynomial_eval (H : FramedCombination) (Z : Fin m → Fin d → ℝ) (i : Fin d)
    (r : Fin m) (x : Fin m → ℝ) :
    MvPolynomial.eval x (restoredPolynomial H Z i r) = restoredMeasurement H Z i x r := by
  let v := restoreColumn Z i x
  have hp (p : Fin m × Fin d) : MvPolynomial.eval x (if p.2=i then MvPolynomial.X p.1 else MvPolynomial.C (Z p.1 p.2))=v p.1 p.2 := by
    by_cases h : p.2=i <;> simp [v,restoreColumn,h]
  change MvPolynomial.eval₂Hom (RingHom.id ℝ) x (MvPolynomial.bind₁ _ _) = _
  rw [MvPolynomial.eval₂Hom_bind₁]
  change MvPolynomial.eval (fun p : Fin m × Fin d => MvPolynomial.eval x (if p.2=i then MvPolynomial.X p.1 else MvPolynomial.C (Z p.1 p.2))) (sourceConstraintRow r (framedPolynomial d m H)) = _
  simp_rw [hp]
  rw [sourceConstraintRow_eval]
  have he : evalPolyMatrix (fun p : Fin m × Fin d => v p.1 p.2) (framedPolynomial d m H)=evaluateFramed v H := by
    ext a b;exact framedPolynomial_eval H v a b
  rw [he]
  rfl

theorem restored_measurement_quadratic (H : FramedCombination) (hH : ∀τ∈H.support,τ.RegularColumns)
    (Z : Fin m → Fin d → ℝ) (i : Fin d) :
    ∃B : Fin m → Mat m, ∀r x,restoredMeasurement H Z i x r-restoredMeasurement H Z i 0 r=x ⬝ᵥ (B r *ᵥ x) := by
  have hr (r : Fin m) : ∃B : Mat m,∀x,
      restoredMeasurement H Z i x r-restoredMeasurement H Z i 0 r=x ⬝ᵥ (B *ᵥ x) := by
    simp_rw [←restoredPolynomial_eval]
    apply conditional_quadratic_representation
    intro t x
    simp only [restoredPolynomial_eval]
    let v := restoreColumn Z i x
    have h0 : erasePhysicalPair v i i=restoreColumn Z i 0 := by ext a b;by_cases hb : b=i <;> simp [v,restoreColumn,erasePhysicalPair,hb]
    have hs : scalePhysicalColumn v i t=restoreColumn Z i (t • x) := by ext a b;by_cases hb : b=i <;> simp [v,scalePhysicalColumn,restoreColumn,hb]
    have h := congrFun (measured_source_column_scale H hH v i t) r
    rw [h0,hs] at h
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at h
    dsimp only [restoredMeasurement,v] at h ⊢
    linarith only [h]
  choose B hB using hr
  exact ⟨B,hB⟩

end EllipsoidFitting.Graph.PhysicalColumnLeverage

end

/-! ## `column_conditional_mean` -/

section

/-! # The exact conditional mean of the restored-source pin -/

open Matrix MeasureTheory Polynomial
open scoped BigOperators Classical NNReal
namespace EllipsoidFitting.Graph.PhysicalColumnLeverage
open ProperRecursion CompressedLiftGram GaussianLinearHilbertMoment GaussianQuadratic
variable {d m : ℕ}

private theorem standard_second_score (r : Fin m) (P : MvPolynomial (Fin m) ℝ) :
    (∫x,(x r^2-1)*MvPolynomial.eval x P ∂standardGaussian m)=
      ∫x,MvPolynomial.eval x (MvPolynomial.pderiv r (MvPolynomial.pderiv r P)) ∂standardGaussian m := by
  let X : MvPolynomial (Fin m) ℝ := MvPolynomial.X r
  let D := MvPolynomial.pderiv (R:=ℝ) r
  have h0 := integral_coordinate_mul_eval r (X*P)
  have h1 := integral_coordinate_mul_eval r (D P)
  have hI (Q : MvPolynomial (Fin m) ℝ) : Integrable (fun x => x r*MvPolynomial.eval x Q) (standardGaussian m) := by
    simpa only [X,map_mul,MvPolynomial.eval_X] using integrable_polynomial_eval (X*Q)
  have hI' : Integrable (fun x : Fin m → ℝ => x r*(x r*MvPolynomial.eval x P)) (standardGaussian m) := by
    simpa only [X,map_mul,MvPolynomial.eval_X] using hI (X*P)
  simp only [X,map_mul,MvPolynomial.eval_X,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_X,Pi.single_eq_same,
    one_mul,map_add] at h0
  have hf (x : Fin m → ℝ) : (x r^2-1)*MvPolynomial.eval x P=x r*(x r*MvPolynomial.eval x P)-MvPolynomial.eval x P := by ring
  simp_rw [hf]
  rw [integral_sub hI' (integrable_polynomial_eval _),h0,
    integral_add (integrable_polynomial_eval _) (hI (D P)),h1,add_sub_cancel_left]

private theorem pair_score (ν : ℝ≥0) (r a b : Fin m) :
    (∫x,(x r^2-(ν:ℝ))*(x a*x b) ∂iidGaussian (Fin m) ν)=
      if a=r ∧ b=r then 2*(ν:ℝ)^2 else 0 := by
  let P : MvPolynomial (Fin m) ℝ := MvPolynomial.X a*MvPolynomial.X b
  have h := standard_second_score r P
  have hD : MvPolynomial.pderiv r (MvPolynomial.pderiv r P)=
      if a=r ∧ b=r then MvPolynomial.C 2 else 0 := by
    by_cases ha : a=r <;> by_cases hb : b=r <;>
      simp [P,MvPolynomial.pderiv_X,ha,hb]
    norm_num only [one_add_one_eq_two,map_ofNat]
  have h' : (∫x : Fin m → ℝ,(x r^2-1)*(x a*x b) ∂iidGaussian (Fin m) 1) =
      if a=r ∧ b=r then 2 else 0 := by
    change (∫x,(x r^2-1)*(x a*x b) ∂standardGaussian m)=_
    rw [hD] at h
    split_ifs at h ⊢ <;> simpa only [P,map_mul,MvPolynomial.eval_X,MvPolynomial.eval_C,map_zero,integral_const,
      probReal_univ,one_smul,integral_zero] using h
  rw [iidGaussian_eq_map_sqrt,integral_map (by fun_prop) (by fun_prop)]
  have he (x : Fin m → ℝ) : (((Real.sqrt (ν:ℝ) • x) r)^2-(ν:ℝ))*
      ((Real.sqrt (ν:ℝ) • x) a*(Real.sqrt (ν:ℝ) • x) b)=(ν:ℝ)^2*((x r^2-1)*(x a*x b)) := by
    simp only [Pi.smul_apply,smul_eq_mul,mul_pow,Real.sq_sqrt ν.coe_nonneg]
    have hs := Real.sq_sqrt ν.coe_nonneg
    linear_combination (ν:ℝ)*(x r^2-1)*x a*x b*hs
  simp_rw [he]
  rw [integral_const_mul,h']
  split_ifs <;> ring

private theorem score_atom_integrable (ν : ℝ≥0) (r a b : Fin m) :
    Integrable (fun x => (x r^2-(ν:ℝ))*(x a*x b)) (iidGaussian (Fin m) ν) := by
  let P : MvPolynomial (Fin m) ℝ :=
    (MvPolynomial.X r^2-MvPolynomial.C (ν:ℝ))*(MvPolynomial.X a*MvPolynomial.X b)
  simpa only [P,map_mul,map_sub,map_pow,MvPolynomial.eval_X,MvPolynomial.eval_C] using integrable_iid_polynomial_eval ν P

private theorem score_quad_integrable (ν : ℝ≥0) (r : Fin m) (A : Mat m) :
    Integrable (fun x => (x r^2-(ν:ℝ))*(x ⬝ᵥ (A *ᵥ x))) (iidGaussian (Fin m) ν) := by
  let P : MvPolynomial (Fin m) ℝ := ∑a,∑b,MvPolynomial.C (A a b)*MvPolynomial.X a*MvPolynomial.X b
  have he (x : Fin m → ℝ) : MvPolynomial.eval x P=x ⬝ᵥ (A *ᵥ x) := by
    simp only [P,map_sum,map_mul,MvPolynomial.eval_C,MvPolynomial.eval_X,dotProduct,mulVec,Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  apply (integrable_iid_polynomial_eval ν ((MvPolynomial.X r^2-MvPolynomial.C (ν:ℝ))*P)).congr
  apply Filter.Eventually.of_forall
  intro x
  change MvPolynomial.eval x ((MvPolynomial.X r^2-MvPolynomial.C (ν:ℝ))*P)=_
  rw [map_mul,map_sub,map_pow,MvPolynomial.eval_X,MvPolynomial.eval_C,he]

theorem quadratic_score_mean (ν : ℝ≥0) (r : Fin m) (A : Mat m) :
    (∫x,(x r^2-(ν:ℝ))*(x ⬝ᵥ (A *ᵥ x)) ∂iidGaussian (Fin m) ν)=2*(ν:ℝ)^2*A r r := by
  have he (x : Fin m → ℝ) : (x r^2-(ν:ℝ))*(x ⬝ᵥ (A *ᵥ x))=
      ∑a,∑b,A a b*((x r^2-(ν:ℝ))*(x a*x b)) := by
    simp only [dotProduct,mulVec,Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  simp_rw [he,integral_finsetSum _ (fun a _ => integrable_finsetSum _ fun b _ => (score_atom_integrable ν r a b).const_mul (A a b)),
    integral_finsetSum _ (fun b _ => (score_atom_integrable ν r _ b).const_mul _),integral_const_mul,pair_score]
  simp only [mul_ite,mul_zero,ite_and,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]
  ring

/-- Conditional on the erased environment, the only surviving mean is the
same-row quadratic coefficient. The receiver can be the actual deleted inverse.
Each coefficient is read directly using a single restored row of size one. -/
theorem deleted_inverse_source_pin_mean (H : FramedCombination) (hH : ∀τ∈H.support,τ.RegularColumns)
    (Z : Fin m → Fin d → ℝ) (i : Fin d) (A : Mat m) :
    let b := restoredMeasurement H Z i
    (∫x,centeredColumnSquare d x ⬝ᵥ (A *ᵥ (b x-b 0)) ∂iidGaussian (Fin m) (d:ℝ≥0)⁻¹)=
      (2*((d:ℝ)⁻¹)^2)*∑r,(A *ᵥ (b (Pi.single r 1)-b 0)) r := by
  intro b
  obtain ⟨B,hB⟩ := restored_measurement_quadratic H hH Z i
  let ν := (d:ℝ≥0)⁻¹
  let K := fun r => ∑s,A r s • B s
  have he (x : Fin m → ℝ) (r : Fin m) : (A *ᵥ (b x-b 0)) r=x ⬝ᵥ (K r *ᵥ x) := by
    simp only [K,sum_mulVec,smul_mulVec,dotProduct_sum,dotProduct_smul,smul_eq_mul]
    change (∑s,A r s*(b x s-b 0 s))=_
    exact Finset.sum_congr rfl (fun s _ => congrArg (A r s*·) (hB s x))
  have hn (r : Fin m) : ((Pi.single r 1 : Fin m → ℝ) ⬝ᵥ (K r *ᵥ (Pi.single r 1)))=K r r r := by
    simp [single_dotProduct]
  change (∫x,∑r,(x r^2-(ν:ℝ))*(A *ᵥ (b x-b 0)) r ∂iidGaussian (Fin m) ν)=_
  simp_rw [he,hn]
  rw [integral_finsetSum _ (fun r _ => score_quad_integrable ν r (K r)),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  simpa [ν] using quadratic_score_mean ν r (K r)

end EllipsoidFitting.Graph.PhysicalColumnLeverage

end

/-! ## `column_bias_opening` -/

section

/-! # Opening two distinct physical columns in the coordinate bias -/

open Matrix
open scoped BigOperators Classical NNReal
namespace EllipsoidFitting.Graph.PhysicalColumnLeverage
open ProperRecursion CompressedLiftGram
variable {d m : ℕ}

/-- The coefficient of the square of sample coordinate `r` at physical column
`i` in measured row `s`. The base value of the physical column is immaterial. -/
noncomputable def sourceSquareCoefficient (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (i : Fin d) : Mat m :=
  fun s r => restoredMeasurement H v i (Pi.single r 1) s - restoredMeasurement H v i 0 s

/-- Change in the opened coefficient when the second physical column is
restored. Its only random inputs outside the argument are the unmarked columns. -/
noncomputable def pairSquareResponse (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (i j : Fin d) (x : Fin m → ℝ) : Mat m :=
  sourceSquareCoefficient H (restoreColumn v j x) i -
    sourceSquareCoefficient H (restoreColumn v j 0) i

/-- The measured graph sum is invariant under permutations of physical labels. -/
theorem measured_source_permute_columns (H : FramedCombination) (v : Fin m → Fin d → ℝ)
    (π : Equiv.Perm (Fin d)) :
    let w := fun r q => v r (π q)
    constraintMap w (evaluateFramed w H) = constraintMap v (evaluateFramed v H) := by
  intro w
  ext a
  simp only [evaluateFramed,Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro τ _
  refine congrArg (H τ * ·) ?_
  simp only [WrapProductBridge.constraint_graph_labeling_sum]
  apply Finset.sum_congr rfl
  intro S _
  let e := Equiv.embeddingCongr (Equiv.refl (Fin τ.toShape.circles)) π
  exact Fintype.sum_equiv e _ _ fun C => rfl

theorem restoreColumn_actual (v : Fin m → Fin d → ℝ) (i : Fin d) :
    restoreColumn v i (fun r => v r i)=v := by
  ext r q
  by_cases h : q=i <;> simp [restoreColumn,h]

theorem restoreColumn_comm (v : Fin m → Fin d → ℝ) {i j : Fin d} (hij : i≠j)
    (x y : Fin m → ℝ) :
    restoreColumn (restoreColumn v i x) j y=restoreColumn (restoreColumn v j y) i x := by
  ext r q
  by_cases h : q=i <;> by_cases h' : q=j <;> simp_all [restoreColumn]

private theorem measured_double_restore_swap (H : FramedCombination) (v : Fin m → Fin d → ℝ)
    {i j : Fin d} (hij : i≠j) (x y : Fin m → ℝ) :
    restoredMeasurement H (restoreColumn v i x) j y =
      restoredMeasurement H (restoreColumn v j x) i y := by
  let w := restoreColumn (restoreColumn v j x) i y
  have hw : (fun r q => w r (Equiv.swap i j q))=restoreColumn (restoreColumn v i x) j y := by
    ext r q
    by_cases hi : q=i
    · subst q;simp [w,restoreColumn,hij,Ne.symm hij]
    by_cases hj : q=j
    · subst q;simp [w,restoreColumn]
    simp [w,restoreColumn,Equiv.swap_apply_of_ne_of_ne hi hj,hi,hj]
  simpa only [hw,restoredMeasurement,w] using measured_source_permute_columns H w (Equiv.swap i j)

theorem sourceSquareCoefficient_restore_swap (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) {i j : Fin d} (hij : i≠j) (x : Fin m → ℝ) :
    sourceSquareCoefficient H (restoreColumn v i x) j =
      sourceSquareCoefficient H (restoreColumn v j x) i := by
  ext s r
  simp only [sourceSquareCoefficient,measured_double_restore_swap H v hij]

/-- A pair difference of the actual coefficients is a difference of the same
quadratic field on the two actual sample columns. -/
theorem sourceSquareCoefficient_pair_sub (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) {i j : Fin d} (hij : i≠j) :
    sourceSquareCoefficient H v i-sourceSquareCoefficient H v j =
      pairSquareResponse H v i j (fun r => v r j)-
        pairSquareResponse H v i j (fun r => v r i) := by
  simp only [pairSquareResponse,restoreColumn_actual,←sourceSquareCoefficient_restore_swap H v hij
    (fun r => v r i)]
  abel

/-- Each entry of the second open field has a quadratic form with coefficients
fixed by the two erased labels. -/
theorem pairSquareResponse_quadratic (H : FramedCombination)
    (hH : ∀τ∈H.support,τ.RegularColumns) (v : Fin m → Fin d → ℝ)
    {i j : Fin d} (hij : i≠j) (s r : Fin m) :
    ∃A : Mat m, ∀x,pairSquareResponse H v i j x s r=x ⬝ᵥ (A *ᵥ x) := by
  obtain ⟨B,hB⟩ := restored_measurement_quadratic H hH (restoreColumn v i (Pi.single r 1)) j
  obtain ⟨C,hC⟩ := restored_measurement_quadratic H hH (restoreColumn v i 0) j
  refine ⟨B s-C s,fun x => ?_⟩
  have he (x y : Fin m → ℝ) :
      restoredMeasurement H (restoreColumn v j x) i y=
        restoredMeasurement H (restoreColumn v i y) j x := by
    simp only [restoredMeasurement,restoreColumn_comm _ hij.symm]
  simp only [pairSquareResponse,Matrix.sub_apply,sourceSquareCoefficient,he,sub_mulVec,dotProduct_sub]
  linarith only [hB s x,hC s x]

/-- Subtract the conditional Gaussian mean of the quadratic open field. -/
noncomputable def centeredPairResponse (H : FramedCombination)
    (v : Fin m→ Fin d→ℝ) (i j : Fin d) (x : Fin m→ℝ) : Mat m :=
  pairSquareResponse H v i j x-(d:ℝ)⁻¹ • ∑r,pairSquareResponse H v i j (Pi.single r 1)

theorem centeredPairResponse_quadratic (H : FramedCombination)
    (hH : ∀τ∈H.support,τ.RegularColumns) (v : Fin m→ Fin d→ℝ)
    {i j : Fin d} (hij : i≠j) (s r : Fin m) :
    ∃A : Mat m,∀x,centeredPairResponse H v i j x s r=
      GaussianProductQuadratic.centeredQuadraticVariance (d:ℝ≥0)⁻¹ A x := by
  obtain ⟨A,hA⟩ := pairSquareResponse_quadratic H hH v hij s r
  refine ⟨A,fun x => ?_⟩
  simp [centeredPairResponse,GaussianProductQuadratic.centeredQuadraticVariance,hA,
    Matrix.sum_apply,single_dotProduct,trace]

theorem sourceSquareCoefficient_centered_pair_sub (H : FramedCombination)
    (v : Fin m→ Fin d→ℝ) {i j : Fin d} (hij : i≠j) :
    sourceSquareCoefficient H v i-sourceSquareCoefficient H v j =
      centeredPairResponse H v i j (fun r => v r j)-centeredPairResponse H v i j (fun r => v r i) := by
  rw [sourceSquareCoefficient_pair_sub H v hij]
  unfold centeredPairResponse
  abel

end EllipsoidFitting.Graph.PhysicalColumnLeverage

end
