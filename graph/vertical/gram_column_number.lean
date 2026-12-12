import graph.vertical.row.number_occupancy
import graph.vertical.initial.structural_inflation

/-!
# Gram column number

This module collects the following parts, each in its own section:

- `column_number_occupancy`
- `gram_column_number`
-/

/-! ## `column_number_occupancy` -/

section

open Polynomial Matrix MeasureTheory
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MPInsertion.GaussianIBP
open GaussianPolynomialEnergy GaussianGraphEnergy

variable {d m : ℕ}

noncomputable def columnNumberOperator (a : Fin d) (P : SamplePoly d m) : SamplePoly d m :=
  ∑r : Fin m,(MvPolynomial.X (r,a)*MvPolynomial.pderiv (r,a) P-
    (d : ℝ)⁻¹ • MvPolynomial.pderiv (r,a) (MvPolynomial.pderiv (r,a) P))

 theorem columnNumberOperator_C (a : Fin d) (c : ℝ) :
    columnNumberOperator a (MvPolynomial.C c : SamplePoly d m)=0 := by
  simp only [columnNumberOperator,MvPolynomial.pderiv_C,map_zero,mul_zero,smul_zero,
    sub_zero,Finset.sum_const_zero]

 theorem columnNumberOperator_add (a : Fin d) (P Q : SamplePoly d m) :
    columnNumberOperator a (P+Q)=columnNumberOperator a P+columnNumberOperator a Q := by
  simp only [columnNumberOperator,map_add,mul_add,smul_add]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  abel

 theorem columnNumberOperator_smul (a : Fin d) (c : ℝ) (P : SamplePoly d m) :
    columnNumberOperator a (c • P)=c • columnNumberOperator a P := by
  simp only [columnNumberOperator,Derivation.map_smul,mul_smul_comm,smul_sub,
    Finset.smul_sum,smul_smul]
  apply Finset.sum_congr rfl
  intro r _
  rw [mul_comm (d : ℝ)⁻¹ c]

noncomputable def columnNumberLinear (a : Fin d) : SamplePoly d m →ₗ[ℝ] SamplePoly d m where
  toFun:=columnNumberOperator a
  map_add':=columnNumberOperator_add a
  map_smul' c P:=by simpa only [RingHom.id_apply] using columnNumberOperator_smul a c P

 theorem columnNumberOperator_mul (a : Fin d) (P Q : SamplePoly d m) :
    columnNumberOperator a (P*Q)=columnNumberOperator a P*Q+P*columnNumberOperator a Q-
      (2*(d : ℝ)⁻¹) • ∑r : Fin m,
        MvPolynomial.pderiv (r,a) P*MvPolynomial.pderiv (r,a) Q := by
  unfold columnNumberOperator
  rw [Finset.sum_mul,Finset.mul_sum,Finset.smul_sum,
    ←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro r _
  simp only [MvPolynomial.pderiv_mul,map_add,MvPolynomial.smul_eq_C_mul,map_mul,map_ofNat]
  ring

 theorem columnNumberOperator_aeval_X (a c : Fin d) (s : Fin m) (p : ℝ[X]) :
    columnNumberOperator a (aeval (MvPolynomial.X (s,c) : SamplePoly d m) p)=
      if c=a then aeval (MvPolynomial.X (s,c) : SamplePoly d m)
        (X*p.derivative-C ((d : ℝ)⁻¹)*p.derivative.derivative) else 0 := by
  unfold columnNumberOperator
  by_cases hca : c=a
  · subst c
    rw [ite_eq_left (Eq.refl a),Finset.sum_eq_single s]
    · simp only [pderiv_aeval_X,ite_true,map_sub,map_mul,aeval_X,aeval_C,
        Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul]
    · intro r _ hrs
      have hne : (r,a)≠(s,a):=fun h=>hrs (congrArg Prod.fst h)
      simp only [pderiv_aeval_X,ite_eq_right hne,mul_zero,map_zero,smul_zero,sub_zero]
    · intro hs
      exact (hs (Finset.mem_univ s)).elim
  · rw [ite_eq_right hca]
    apply Finset.sum_eq_zero
    intro r _
    have hne : (r,a)≠(s,c):=fun h=>hca (congrArg Prod.snd h).symm
    simp only [pderiv_aeval_X,ite_eq_right hne,mul_zero,map_zero,smul_zero,sub_zero]

 theorem columnNumberOperator_sampleHermite (a c : Fin d) (s : Fin m) (k : ℕ) :
    columnNumberOperator a (aeval (MvPolynomial.X (s,c) : SamplePoly d m) (sampleHermite d k))=
      (if c=a then (k : ℝ) else 0) •
        aeval (MvPolynomial.X (s,c) : SamplePoly d m) (sampleHermite d k) := by
  rw [columnNumberOperator_aeval_X,sampleHermite_numberOperator]
  by_cases hca : c=a
  · simp only [ite_eq_left hca,map_mul,aeval_C,Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc,one_mul]
  · simp only [ite_eq_right hca,zero_smul]

 theorem columnNumberOperator_prod_of_separate {I : Type*}
    (a : Fin d) (label : I ↪ Fin m × Fin d) (f : I → SamplePoly d m) (degree : I → ℝ)
    (hdegree : ∀i,columnNumberOperator a (f i)=degree i • f i)
    (hvars : ∀i j,j≠label i→ MvPolynomial.pderiv j (f i)=0) (s : Finset I) :
    columnNumberOperator a (∏i∈s,f i)=(∑i∈s,degree i) • (∏i∈s,f i) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty,Finset.sum_empty,zero_smul,map_one] using
      columnNumberOperator_C (m:=m) a 1
  | @insert i s hi ih =>
    have hcross (r : Fin m) :
        MvPolynomial.pderiv (r,a) (f i)*MvPolynomial.pderiv (r,a) (∏j∈s,f j)=0 := by
      by_cases he : (r,a)=label i
      · have hz : MvPolynomial.pderiv (r,a) (∏j∈s,f j)=0 := by
          apply pderiv_prod_eq_zero
          intro j hj
          apply hvars
          intro h'
          exact hi (label.injective (he.symm.trans h') ▸ hj)
        rw [hz,mul_zero]
      · rw [hvars i (r,a) he,zero_mul]
    rw [Finset.prod_insert hi,columnNumberOperator_mul]
    simp only [hcross,Finset.sum_const_zero,smul_zero,sub_zero,hdegree,ih,
      Finset.sum_insert hi,smul_mul_assoc,mul_smul_comm,add_smul]

 theorem columnNumberOperator_sourceLabel (a : Fin d) (τ : FramedShape)
    (s : Fin τ.squares ↪ Fin m) (c : Fin (τ.interior+2) ↪ Fin d) :
    columnNumberOperator a (sourceLabelPolynomial τ s c)=
      (∑q : Fin τ.squares,∑e : Fin (τ.interior+2),
        if c e=a then (τ.edge q e : ℝ) else 0) • sourceLabelPolynomial τ s c := by
  let label : (Fin τ.squares × Fin (τ.interior+2)) ↪ (Fin m × Fin d):=
    ⟨fun x=>(s x.1,c x.2),fun x y h=>
      Prod.ext (s.injective (congrArg Prod.fst h)) (c.injective (congrArg Prod.snd h))⟩
  have h:=columnNumberOperator_prod_of_separate a label
    (fun x=>aeval (MvPolynomial.X (label x) : SamplePoly d m) (sampleHermite d (τ.edge x.1 x.2)))
    (fun x=>if c x.2=a then (τ.edge x.1 x.2 : ℝ) else 0)
    (fun x=>columnNumberOperator_sampleHermite a (c x.2) (s x.1) (τ.edge x.1 x.2))
    (fun x i hi=>by simp only [pderiv_aeval_X,ite_eq_right hi]) Finset.univ
  simp only [Fintype.prod_prod_type,Fintype.sum_prod_type] at h
  exact h

 theorem columnNumberOperator_sourceLabel_at (τ : FramedShape)
    (s : Fin τ.squares ↪ Fin m) (c : Fin (τ.interior+2) ↪ Fin d)
    (e : Fin (τ.interior+2)) :
    columnNumberOperator (c e) (sourceLabelPolynomial τ s c)=
      (∑q : Fin τ.squares,(τ.edge q e : ℝ)) • sourceLabelPolynomial τ s c := by
  rw [columnNumberOperator_sourceLabel]
  simp only [c.injective.eq_iff,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

 theorem columnNumberOperator_sourceLabel_fresh (τ : FramedShape)
    (s : Fin τ.squares ↪ Fin m) (c : Fin (τ.interior+2) ↪ Fin d)
    (a : Fin d) (ha : a∉Set.range c) :
    columnNumberOperator a (sourceLabelPolynomial τ s c)=0 := by
  have hne (e : Fin (τ.interior+2)) : c e≠a:=fun h=>ha ⟨e,h⟩
  rw [columnNumberOperator_sourceLabel]
  simp only [hne,ite_false,Finset.sum_const_zero,zero_smul]

noncomputable def columnOccupancyLinear (a : Fin d) : SamplePoly d m →ₗ[ℝ] SamplePoly d m :=
  (1/2 : ℝ) • ((3 : ℝ) • columnNumberLinear a-
    (columnNumberLinear a).comp (columnNumberLinear a))

 theorem source_columnDegree_one_or_two (τ : FramedShape) (hτ : τ.RegularColumns)
    (e : Fin (τ.interior+2)) :
    (∑q : Fin τ.squares,(τ.edge q e : ℝ))=if e.val<2 then (1 : ℝ) else 2 := by
  have h:=hτ e.val
  simp only [FramedShape.column,FramedShape.value,Fin.isLt,e.isLt,and_self,ite_true] at h
  by_cases he : e.val<2
  · have hh : (∑q : Fin τ.squares,τ.edge q e)=1:=by simpa only [ite_eq_left he] using h
    simpa only [ite_eq_left he,Nat.cast_sum,Nat.cast_one] using congrArg (fun n : ℕ=>(n : ℝ)) hh
  · have hh : (∑q : Fin τ.squares,τ.edge q e)=2:=by simpa only [ite_eq_right he] using h
    simpa only [ite_eq_right he,Nat.cast_sum,Nat.cast_ofNat] using congrArg (fun n : ℕ=>(n : ℝ)) hh

/-- The literal coordinate-occupancy gate is a quadratic polynomial in the
COLUMN number operator because original column degrees are exactly0,1,2. -/
 theorem columnOccupancy_sourceLabel (τ : FramedShape) (hτ : τ.RegularColumns)
    (s : Fin τ.squares ↪ Fin m) (c : Fin (τ.interior+2) ↪ Fin d) (a : Fin d) :
    columnOccupancyLinear a (sourceLabelPolynomial τ s c)=
      if a∈Set.range c then sourceLabelPolynomial τ s c else 0 := by
  by_cases ha : a∈Set.range c
  · obtain ⟨e,rfl⟩:=ha
    rw [ite_eq_left ⟨e,rfl⟩]
    have hcol:=columnNumberOperator_sourceLabel_at τ s c e
    rw [source_columnDegree_one_or_two τ hτ e] at hcol
    change (1/2 : ℝ) • ((3 : ℝ) • columnNumberOperator (c e) (sourceLabelPolynomial τ s c)-
      columnNumberOperator (c e) (columnNumberOperator (c e) (sourceLabelPolynomial τ s c)))=_
    rw [hcol,columnNumberOperator_smul,hcol]
    by_cases he : e.val<2
    · simp only [ite_eq_left he,one_smul]
      module
    · simp only [ite_eq_right he]
      module
  · rw [ite_eq_right ha]
    change (1/2 : ℝ) • ((3 : ℝ) • columnNumberOperator a (sourceLabelPolynomial τ s c)-
      columnNumberOperator a (columnNumberOperator a (sourceLabelPolynomial τ s c)))=0
    rw [columnNumberOperator_sourceLabel_fresh τ s c a ha]
    have hz : columnNumberOperator (m:=m) a 0=0:=by simpa only [map_zero] using columnNumberOperator_C (m:=m) a 0
    rw [hz]
    simp only [smul_zero,sub_zero]

end EllipsoidFitting.Graph.MPInsertion.GaussianIBP

end

/-! ## `gram_column_number` -/

section

open Polynomial Matrix MeasureTheory
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MPInsertion.GaussianIBP
open GaussianPolynomialEnergy
variable {d m : ℕ}

 theorem columnNumberOperator_X (a c : Fin d) (r : Fin m) :
    columnNumberOperator a (MvPolynomial.X (r,c) : SamplePoly d m)=
      if c=a then MvPolynomial.X (r,c) else 0 := by
  have h:=columnNumberOperator_sampleHermite a c r 1
  by_cases hca : c=a
  · simpa only [sampleHermite_one,aeval_X,Nat.cast_one,ite_eq_left hca,one_smul] using h
  · simpa only [sampleHermite_one,aeval_X,Nat.cast_one,ite_eq_right hca,zero_smul] using h

 theorem columnNumberOperator_zero_of_fresh (a : Fin d) (P : SamplePoly d m)
    (hP : ∀r : Fin m,MvPolynomial.pderiv (r,a) P=0) :
    columnNumberOperator a P=0 := by
  simp only [columnNumberOperator,hP,map_zero,mul_zero,smul_zero,sub_zero,Finset.sum_const_zero]

 theorem columnNumberOperator_mul_fresh_right (a : Fin d) (P Q : SamplePoly d m)
    (hQ : ∀r : Fin m,MvPolynomial.pderiv (r,a) Q=0) :
    columnNumberOperator a (P*Q)=columnNumberOperator a P*Q := by
  rw [columnNumberOperator_mul,columnNumberOperator_zero_of_fresh a Q hQ]
  simp only [hQ,mul_zero,Finset.sum_const_zero,smul_zero,sub_zero,add_zero]

 theorem column_pair_fresh (a b : Fin d) (hab : b≠a) (s t r : Fin m) :
    MvPolynomial.pderiv (r,a) (MvPolynomial.X (s,b)*MvPolynomial.X (t,b) : SamplePoly d m)=0 := by
  have hs : (s,b)≠(r,a):=fun h=>hab (congrArg Prod.snd h)
  have ht : (t,b)≠(r,a):=fun h=>hab (congrArg Prod.snd h)
  simp only [MvPolynomial.pderiv_mul,MvPolynomial.pderiv_X_of_ne hs,
    MvPolynomial.pderiv_X_of_ne ht,zero_mul,mul_zero,add_zero]

 theorem columnNumber_pair (a : Fin d) (s t : Fin m) :
    columnNumberOperator a (MvPolynomial.X (s,a)*MvPolynomial.X (t,a) : SamplePoly d m)=
      (2 : ℝ) • (MvPolynomial.X (s,a)*MvPolynomial.X (t,a))-
        (2*(d : ℝ)⁻¹) • (if s=t then 1 else 0) := by
  rw [columnNumberOperator_mul,columnNumberOperator_X,columnNumberOperator_X]
  simp only [ite_true]
  have hcross : (∑r : Fin m,
      MvPolynomial.pderiv (r,a) (MvPolynomial.X (s,a) : SamplePoly d m)*
        MvPolynomial.pderiv (r,a) (MvPolynomial.X (t,a)))=if s=t then 1 else 0 := by
    simp only [MvPolynomial.pderiv_X,Pi.single_apply,Prod.mk.injEq,and_true]
    by_cases hst : s=t
    · subst t
      simp
    · simp [hst]
  rw [hcross]
  module

 theorem columnNumber_pair_twice (a : Fin d) (s t : Fin m) :
    columnNumberOperator a (columnNumberOperator a
      (MvPolynomial.X (s,a)*MvPolynomial.X (t,a) : SamplePoly d m))=
      (2 : ℝ) • columnNumberOperator a (MvPolynomial.X (s,a)*MvPolynomial.X (t,a)) := by
  rw [columnNumber_pair]
  have hsub (P Q : SamplePoly d m) :
      columnNumberOperator a (P-Q)=columnNumberOperator a P-columnNumberOperator a Q :=
    (columnNumberLinear a).map_sub P Q
  rw [hsub,columnNumberOperator_smul,columnNumberOperator_smul]
  have hz : columnNumberOperator a (if s=t then (1 : SamplePoly d m) else 0)=0 := by
    split_ifs
    · simpa only [map_one] using columnNumberOperator_C (m:=m) a 1
    · simpa only [map_zero] using columnNumberOperator_C (m:=m) a 0
  rw [hz,smul_zero,sub_zero,columnNumber_pair]

 theorem columnNumber_offdiag_word_twice (c a b : Fin d) (hab : a≠b) (s t : Fin m) :
    columnNumberOperator c (columnNumberOperator c
      (MvPolynomial.X (s,a)*MvPolynomial.X (t,a)*
        (MvPolynomial.X (s,b)*MvPolynomial.X (t,b)) : SamplePoly d m))=
      (2 : ℝ) • columnNumberOperator c
        (MvPolynomial.X (s,a)*MvPolynomial.X (t,a)*
          (MvPolynomial.X (s,b)*MvPolynomial.X (t,b))) := by
  by_cases hca : c=a
  · subst c
    rw [columnNumberOperator_mul_fresh_right a _ _ (column_pair_fresh a b (Ne.symm hab) s t)]
    rw [columnNumberOperator_mul_fresh_right a _ _ (column_pair_fresh a b (Ne.symm hab) s t)]
    rw [columnNumber_pair_twice,smul_mul_assoc]
  · by_cases hcb : c=b
    · subst c
      rw [mul_comm (MvPolynomial.X (s,a)*MvPolynomial.X (t,a))
        (MvPolynomial.X (s,b)*MvPolynomial.X (t,b))]
      rw [columnNumberOperator_mul_fresh_right b _ _ (column_pair_fresh b a hab s t)]
      rw [columnNumberOperator_mul_fresh_right b _ _ (column_pair_fresh b a hab s t)]
      rw [columnNumber_pair_twice,smul_mul_assoc]
    · have hf (r : Fin m) : MvPolynomial.pderiv (r,c)
          (MvPolynomial.X (s,a)*MvPolynomial.X (t,a)*
            (MvPolynomial.X (s,b)*MvPolynomial.X (t,b)) : SamplePoly d m)=0 := by
        rw [MvPolynomial.pderiv_mul,column_pair_fresh c a (Ne.symm hca) s t r,
          column_pair_fresh c b (Ne.symm hcb) s t r]
        simp only [zero_mul,mul_zero,add_zero]
      rw [columnNumberOperator_zero_of_fresh c _ hf]
      have hz : columnNumberOperator (m:=m) c 0=0:=by
        simpa only [map_zero] using columnNumberOperator_C (m:=m) c 0
      rw [hz,smul_zero]

/-- The ACTUAL offdiagonal Gram has only column-chaos degrees0and2,
including diagonal sample entries. No fresh-sample assumption is imposed. -/
 theorem columnNumber_offdiagGram_twice (c : Fin d) (s t : Fin m) :
    columnNumberOperator c (columnNumberOperator c (offdiagGramPolynomial d m s t))=
      (2 : ℝ) • columnNumberOperator c (offdiagGramPolynomial d m s t) := by
  change (columnNumberLinear c) ((columnNumberLinear c) (offdiagGramPolynomial d m s t))=
    (2 : ℝ) • (columnNumberLinear c) (offdiagGramPolynomial d m s t)
  simp only [offdiagGramPolynomial,map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  by_cases hab : a=b
  · simp only [ite_eq_left hab,map_zero,smul_zero]
  · simp only [ite_eq_right hab]
    have he : (MvPolynomial.X (s,a)*MvPolynomial.X (s,b)*
        MvPolynomial.X (t,a)*MvPolynomial.X (t,b) : SamplePoly d m)=
        MvPolynomial.X (s,a)*MvPolynomial.X (t,a)*
          (MvPolynomial.X (s,b)*MvPolynomial.X (t,b)) := by ring
    change columnNumberOperator c (columnNumberOperator c _)=
      (2 : ℝ) • columnNumberOperator c _
    rw [he]
    exact columnNumber_offdiag_word_twice c a b hab s t

 theorem columnOccupancy_offdiagGram (c : Fin d) (s t : Fin m) :
    columnOccupancyLinear c (offdiagGramPolynomial d m s t)=
      (1/2 : ℝ) • columnNumberOperator c (offdiagGramPolynomial d m s t) := by
  change (1/2 : ℝ) • ((3 : ℝ) • columnNumberOperator c (offdiagGramPolynomial d m s t)-
    columnNumberOperator c (columnNumberOperator c (offdiagGramPolynomial d m s t)))=_
  rw [columnNumber_offdiagGram_twice]
  module

end EllipsoidFitting.Graph.MPInsertion.GaussianIBP

end
