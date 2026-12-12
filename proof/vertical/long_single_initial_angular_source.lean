import graph.vertical.occupied_receiver_transfer
import graph.vertical.angular.leverage_decomposition
import graph.vertical.source.boundary_derivatives

open Matrix Polynomial MeasureTheory
open scoped Classical BigOperators
set_option maxRecDepth 4096
namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong
open ProperRecursion OriginalEstimatesProof GaussianPolynomialEnergy GaussianGraphEnergy
  MPInsertion.GaussianIBP CompressedLiftGram GramRankOne
variable {d m : ℕ}

noncomputable def columnHermiteProduct {I : Type*} (s : Finset I)
    (k : I→ℕ) (row : I→ Fin m) (c : Fin d) : SamplePoly d m :=
  ∏q∈s,aeval (MvPolynomial.X (row q,c) : SamplePoly d m) (sampleHermite d (k q))

theorem columnHermiteProduct_degree_zero {I : Type*} (s : Finset I)
    (k : I→ℕ) (row : I→ Fin m) (h : ∑q∈s,k q=0) (c : Fin d) :
    columnHermiteProduct s k row c=1 := by
  have hz : ∀q∈s,k q=0 := (Finset.sum_eq_zero_iff).mp h
  unfold columnHermiteProduct
  apply Finset.prod_eq_one
  intro q hq
  rw [hz q hq,sampleHermite_zero,map_one]

theorem columnHermiteProduct_degree_one {I : Type*} (s : Finset I)
    (k : I→ℕ) (row : I→ Fin m) (h : ∑q∈s,k q=1) :
    ∃r : Fin m,∀c : Fin d,columnHermiteProduct s k row c=MvPolynomial.X (r,c) := by
  have hp : ∃q∈s,0< k q := by
    by_contra! hn
    have hz : ∑q∈s,k q=0 := Finset.sum_eq_zero (fun q hq=>by have hh:=hn q hq;omega)
    omega
  obtain ⟨q,hq,hpos⟩ := hp
  have hle : k q≤∑i∈s,k i := Finset.single_le_sum (fun i _=>Nat.zero_le (k i)) hq
  have hk : k q=1 := by omega
  have he:=Finset.add_sum_erase s k hq
  have hzero : ∑i∈s.erase q,k i=0 := by omega
  refine ⟨row q,fun c=>?_⟩
  unfold columnHermiteProduct
  rw [←Finset.mul_prod_erase s _ hq]
  change aeval (MvPolynomial.X (row q,c) : SamplePoly d m) (sampleHermite d (k q))*
    columnHermiteProduct (s.erase q) k row c=_
  rw [columnHermiteProduct_degree_zero _ _ _ hzero,hk,sampleHermite_one,aeval_X,mul_one]

theorem columnHermiteProduct_degree_two {I : Type*} (s : Finset I)
    (k : I→ℕ) (row : I→ Fin m) (h : ∑q∈s,k q=2) :
    (∃r : Fin m,∀c : Fin d,columnHermiteProduct s k row c=
      aeval (MvPolynomial.X (r,c) : SamplePoly d m) (sampleHermite d 2)) ∨
    (∃r t : Fin m,∀c : Fin d,columnHermiteProduct s k row c=
      MvPolynomial.X (r,c)*MvPolynomial.X (t,c)) := by
  have hp : ∃q∈s,0< k q := by
    by_contra! hn
    have hz : ∑q∈s,k q=0 := Finset.sum_eq_zero (fun q hq=>by have hh:=hn q hq;omega)
    omega
  obtain ⟨q,hq,hpos⟩ := hp
  have hle : k q≤∑i∈s,k i := Finset.single_le_sum (fun i _=>Nat.zero_le (k i)) hq
  have he:=Finset.add_sum_erase s k hq
  have hcases : k q=1 ∨ k q=2 := by omega
  rcases hcases with hk|hk
  · have hrest : ∑i∈s.erase q,k i=1 := by omega
    obtain ⟨t,ht⟩ := columnHermiteProduct_degree_one (s.erase q) k row hrest
    refine Or.inr ⟨row q,t,fun c=>?_⟩
    unfold columnHermiteProduct
    rw [←Finset.mul_prod_erase s _ hq]
    change aeval (MvPolynomial.X (row q,c) : SamplePoly d m) (sampleHermite d (k q))*
      columnHermiteProduct (s.erase q) k row c=_
    rw [ht,hk,sampleHermite_one,aeval_X]
  · have hrest : ∑i∈s.erase q,k i=0 := by omega
    refine Or.inl ⟨row q,fun c=>?_⟩
    unfold columnHermiteProduct
    rw [←Finset.mul_prod_erase s _ hq]
    change aeval (MvPolynomial.X (row q,c) : SamplePoly d m) (sampleHermite d (k q))*
      columnHermiteProduct (s.erase q) k row c=_
    rw [columnHermiteProduct_degree_zero _ _ _ hrest,hk,mul_one]

theorem angularDerivative_C (a b : Fin d) (c : ℝ) :
    angularDerivative (m:=m) a b (MvPolynomial.C c)=0 := by
  simp [angularDerivative]

theorem angularDerivative_aeval_X_of_fresh (a b c : Fin d) (r : Fin m)
    (hca : c≠a) (hcb : c≠b) (p : ℝ[X]) :
    angularDerivative a b (aeval (MvPolynomial.X (r,c) : SamplePoly d m) p)=0 := by
  rw [angularDerivative_eq_sum_pderiv]
  apply Finset.sum_eq_zero
  intro t _
  have ha : (t,a)≠(r,c) := fun h=>hca (congrArg Prod.snd h).symm
  have hb : (t,b)≠(r,c) := fun h=>hcb (congrArg Prod.snd h).symm
  simp only [pderiv_aeval_X,ite_eq_right ha,ite_eq_right hb,mul_zero,sub_zero]

theorem angularDerivative_prod_zero {I : Type*} (s : Finset I)
    (a b : Fin d) (P : I→ SamplePoly d m) (hP : ∀q∈s,angularDerivative a b (P q)=0) :
    angularDerivative a b (∏q∈s,P q)=0 := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty,Derivation.map_one_eq_zero]
  | @insert q s hq ih =>
    rw [Finset.prod_insert hq,Derivation.leibniz,hP q (Finset.mem_insert_self _ _),
      ih (fun t ht=>hP t (Finset.mem_insert_of_mem ht))]
    simp only [smul_eq_mul,mul_zero,zero_add]

theorem angularDerivative_column_degree_two_pair {I : Type*} (s : Finset I)
    (k : I→ℕ) (row : I→ Fin m) (h : ∑q∈s,k q=2)
    (a b : Fin d) (hab : a≠b) :
    angularDerivative a b (columnHermiteProduct s k row a+columnHermiteProduct s k row b)=0 := by
  rcases columnHermiteProduct_degree_two s k row h with ⟨r,hr⟩|⟨r,t,hrt⟩
  · rw [hr a,hr b]
    simp only [sampleHermite_two,map_sub,map_pow,aeval_X,aeval_C,map_add]
    change (angularDerivative a b ((MvPolynomial.X (r,a) : SamplePoly d m)^2)-
      angularDerivative a b (MvPolynomial.C ((1 : ℝ)/d)))+
      (angularDerivative a b ((MvPolynomial.X (r,b) : SamplePoly d m)^2)-
      angularDerivative a b (MvPolynomial.C ((1 : ℝ)/d)))=0
    rw [angularDerivative_C,sub_zero,sub_zero]
    simp only [pow_two,Derivation.leibniz,angularDerivative_X,ite_true,
      ite_eq_right hab,ite_eq_right (Ne.symm hab),smul_eq_mul,zero_sub,sub_zero]
    ring
  · rw [hrt a,hrt b]
    simp only [map_add,Derivation.leibniz,angularDerivative_X,ite_true,
      ite_eq_right hab,ite_eq_right (Ne.symm hab),smul_eq_mul,zero_sub,sub_zero]
    ring

noncomputable def sourceColumnFactor (τ : FramedShape)
    (S : Fin τ.squares ↪ Fin m) (C : Fin (τ.interior+2) ↪ Fin d)
    (e : Fin (τ.interior+2)) : SamplePoly d m :=
  columnHermiteProduct (Finset.univ : Finset (Fin τ.squares)) (fun q=>τ.edge q e) S (C e)

noncomputable def sourceOtherColumnsFactor (τ : FramedShape)
    (S : Fin τ.squares ↪ Fin m) (C : Fin (τ.interior+2) ↪ Fin d)
    (e : Fin (τ.interior+2)) : SamplePoly d m :=
  ∏f∈Finset.univ.erase e,sourceColumnFactor τ S C f

theorem sourceLabelPolynomial_eq_column_mul_other (τ : FramedShape)
    (S : Fin τ.squares ↪ Fin m) (C : Fin (τ.interior+2) ↪ Fin d)
    (e : Fin (τ.interior+2)) :
    sourceLabelPolynomial τ S C=sourceColumnFactor τ S C e*sourceOtherColumnsFactor τ S C e := by
  unfold sourceLabelPolynomial sourceColumnFactor sourceOtherColumnsFactor columnHermiteProduct
  rw [Finset.prod_comm]
  exact (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e)).symm

noncomputable def angularGenerator (a b : Fin d) : PolyMat (Fin m×Fin d) d :=
  Matrix.single b a 1-Matrix.single a b 1

theorem sourceAngular_single_mul_single_if (i j k l : Fin d) (P Q : SamplePoly d m) :
    Matrix.single i j P*Matrix.single k l Q=
      if j=k then Matrix.single i l (P*Q) else 0 := by
  by_cases hjk : j=k
  · subst k
    rw [ite_eq_left rfl]
    exact Matrix.single_mul_single_same P i j l Q
  · rw [ite_eq_right hjk]
    exact Matrix.single_mul_single_of_ne P i j k hjk Q

theorem angularGenerator_mul_single (a b i j : Fin d) (P : SamplePoly d m) :
    angularGenerator a b*Matrix.single i j P=
      (if i=a then Matrix.single b j P else 0)-
        (if i=b then Matrix.single a j P else 0) := by
  rw [angularGenerator,Matrix.sub_mul,sourceAngular_single_mul_single_if,
    sourceAngular_single_mul_single_if]
  simp only [one_mul,eq_comm]

theorem single_mul_angularGenerator (a b i j : Fin d) (P : SamplePoly d m) :
    Matrix.single i j P*angularGenerator a b=
      (if j=b then Matrix.single i a P else 0)-
        (if j=a then Matrix.single i b P else 0) := by
  rw [angularGenerator,Matrix.mul_sub,sourceAngular_single_mul_single_if,
    sourceAngular_single_mul_single_if]
  by_cases hjb : j=b <;> by_cases hja : j=a <;> simp [hjb,hja]

theorem angularPolyMatrix_single (a b i j : Fin d) (P : SamplePoly d m) :
    angularPolyMatrix a b (Matrix.single i j P)=
      Matrix.single i j (angularDerivative a b P) := by
  apply Matrix.ext
  intro u v
  simp only [angularPolyMatrix_apply,Matrix.single_apply,apply_ite,map_zero]
  split_ifs <;> rfl

theorem angular_single_outside (a b i j : Fin d) (P : SamplePoly d m)
    (hia : i≠a) (hib : i≠b) (hja : j≠a) (hjb : j≠b)
    (hP : angularDerivative a b P=0) :
    angularPolyMatrix a b (Matrix.single i j P)=
      angularGenerator a b*Matrix.single i j P-Matrix.single i j P*angularGenerator a b := by
  rw [angularPolyMatrix_single,hP,angularGenerator_mul_single,single_mul_angularGenerator]
  simp only [hia,hib,hja,hjb,ite_false,sub_self,Matrix.single_zero]

theorem angular_left_boundary_packet (a b v : Fin d) (hab : a≠b)
    (hva : v≠a) (hvb : v≠b) (r : Fin m) (R : SamplePoly d m)
    (hR : angularDerivative a b R=0) :
    angularPolyMatrix a b
      (Matrix.single a v (MvPolynomial.X (r,a)*R)+Matrix.single b v (MvPolynomial.X (r,b)*R))=
      angularGenerator a b*
        (Matrix.single a v (MvPolynomial.X (r,a)*R)+Matrix.single b v (MvPolynomial.X (r,b)*R))-
      (Matrix.single a v (MvPolynomial.X (r,a)*R)+Matrix.single b v (MvPolynomial.X (r,b)*R))*
        angularGenerator a b := by
  simp only [map_add,angularPolyMatrix_single,Derivation.leibniz,angularDerivative_X,hR,
    smul_eq_mul,mul_zero,zero_add,hab,Ne.symm hab,ite_true,ite_false,zero_sub,sub_zero,
    Matrix.mul_add,Matrix.add_mul,angularGenerator_mul_single,single_mul_angularGenerator,
    hva,hvb]
  simp only [mul_comm R,neg_mul,←Matrix.single_neg]
  abel

theorem angular_right_boundary_packet (a b u : Fin d) (hab : a≠b)
    (hua : u≠a) (hub : u≠b) (r : Fin m) (R : SamplePoly d m)
    (hR : angularDerivative a b R=0) :
    angularPolyMatrix a b
      (Matrix.single u a (MvPolynomial.X (r,a)*R)+Matrix.single u b (MvPolynomial.X (r,b)*R))=
      angularGenerator a b*
        (Matrix.single u a (MvPolynomial.X (r,a)*R)+Matrix.single u b (MvPolynomial.X (r,b)*R))-
      (Matrix.single u a (MvPolynomial.X (r,a)*R)+Matrix.single u b (MvPolynomial.X (r,b)*R))*
        angularGenerator a b := by
  simp only [map_add,angularPolyMatrix_single,Derivation.leibniz,angularDerivative_X,hR,
    smul_eq_mul,mul_zero,zero_add,hab,Ne.symm hab,ite_true,ite_false,zero_sub,sub_zero,
    Matrix.mul_add,Matrix.add_mul,angularGenerator_mul_single,single_mul_angularGenerator,
    hua,hub]
  simp only [mul_comm R,neg_mul,←Matrix.single_neg]
  abel

def swapSourceColumns (a b : Fin d) {n : ℕ} (C : Fin n ↪ Fin d) : Fin n ↪ Fin d :=
  C.trans (Equiv.swap a b).toEmbedding

@[simp] theorem swapSourceColumns_apply (a b : Fin d) {n : ℕ} (C : Fin n ↪ Fin d) (e : Fin n) :
    swapSourceColumns a b C e=Equiv.swap a b (C e) := rfl

@[simp] theorem swapSourceColumns_twice (a b : Fin d) {n : ℕ} (C : Fin n ↪ Fin d) :
    swapSourceColumns a b (swapSourceColumns a b C)=C := by
  ext e
  simp only [swapSourceColumns_apply,Equiv.swap_apply_self]

theorem mem_range_swapSourceColumns (a b u : Fin d) {n : ℕ} (C : Fin n ↪ Fin d) :
    u∈Set.range (swapSourceColumns a b C) ↔ Equiv.swap a b u∈Set.range C := by
  constructor
  · rintro ⟨e,he⟩
    refine ⟨e,?_⟩
    have hh:=congrArg (Equiv.swap a b) he
    simpa only [swapSourceColumns_apply,Equiv.swap_apply_self] using hh
  · rintro ⟨e,he⟩
    refine ⟨e,?_⟩
    rw [swapSourceColumns_apply,he,Equiv.swap_apply_self]

theorem swapSourceColumns_other (a b : Fin d) (τ : FramedShape)
    (C : Fin (τ.interior+2) ↪ Fin d) (e : Fin (τ.interior+2))
    (he : C e=a) (hb : b∉Set.range C)
    (f : Fin (τ.interior+2)) (hf : f≠e) :
    swapSourceColumns a b C f=C f := by
  rw [swapSourceColumns_apply]
  apply Equiv.swap_apply_of_ne_of_ne
  · exact fun h=>hf (C.injective (h.trans he.symm))
  · exact fun h=>hb ⟨f,h⟩

theorem sourceOtherColumnsFactor_swap (a b : Fin d) (τ : FramedShape)
    (S : Fin τ.squares ↪ Fin m) (C : Fin (τ.interior+2) ↪ Fin d)
    (e : Fin (τ.interior+2)) (he : C e=a) (hb : b∉Set.range C) :
    sourceOtherColumnsFactor τ S (swapSourceColumns a b C) e=
      sourceOtherColumnsFactor τ S C e := by
  apply Finset.prod_congr rfl
  intro f hf
  have hfe : f≠e := (Finset.mem_erase.mp hf).1
  unfold sourceColumnFactor
  rw [swapSourceColumns_other a b τ C e he hb f hfe]

theorem angularDerivative_sourceOtherColumnsFactor_zero (a b : Fin d) (τ : FramedShape)
    (S : Fin τ.squares ↪ Fin m) (C : Fin (τ.interior+2) ↪ Fin d)
    (e : Fin (τ.interior+2)) (he : C e=a) (hb : b∉Set.range C) :
    angularDerivative a b (sourceOtherColumnsFactor τ S C e)=0 := by
  apply angularDerivative_prod_zero
  intro f hf
  have hfe : f≠e := (Finset.mem_erase.mp hf).1
  have hfa : C f≠a := fun h=>hfe (C.injective (h.trans he.symm))
  have hfb : C f≠b := fun h=>hb ⟨f,h⟩
  apply angularDerivative_prod_zero
  intro q _
  exact angularDerivative_aeval_X_of_fresh a b (C f) (S q) hfa hfb _

theorem source_column_degree_nat (τ : FramedShape) (hcol : τ.RegularColumns)
    (e : Fin (τ.interior+2)) :
    (∑q : Fin τ.squares,τ.edge q e)=if e.val<2 then 1 else 2 := by
  have hh:=hcol e.val
  simp only [FramedShape.column,FramedShape.value,Fin.isLt,e.isLt,and_self,ite_true] at hh
  exact hh

noncomputable def sourceLabelPacket (τ : FramedShape)
    (S : Fin τ.squares ↪ Fin m) (C : Fin (τ.interior+2) ↪ Fin d) : PolyMat (Fin m×Fin d) d :=
  Matrix.single (C 0) (C 1) (sourceLabelPolynomial τ S C)

theorem sourceLabelPacket_pair_one_used (a b : Fin d) (hab : a≠b)
    (τ : FramedShape) (hcol : τ.RegularColumns)
    (S : Fin τ.squares ↪ Fin m) (C : Fin (τ.interior+2) ↪ Fin d)
    (e : Fin (τ.interior+2)) (he : C e=a) (hb : b∉Set.range C) :
    angularPolyMatrix a b (sourceLabelPacket τ S C+sourceLabelPacket τ S (swapSourceColumns a b C))=
      angularGenerator a b*(sourceLabelPacket τ S C+sourceLabelPacket τ S (swapSourceColumns a b C))-
      (sourceLabelPacket τ S C+sourceLabelPacket τ S (swapSourceColumns a b C))*angularGenerator a b := by
  let k : Fin τ.squares→ℕ := fun q=>τ.edge q e
  let R:=sourceOtherColumnsFactor τ S C e
  have hp : sourceLabelPolynomial τ S C=columnHermiteProduct Finset.univ k S a*R := by
    rw [sourceLabelPolynomial_eq_column_mul_other τ S C e]
    simp only [sourceColumnFactor,he,k,R]
  have hp' : sourceLabelPolynomial τ S (swapSourceColumns a b C)=columnHermiteProduct Finset.univ k S b*R := by
    rw [sourceLabelPolynomial_eq_column_mul_other τ S (swapSourceColumns a b C) e,
      sourceOtherColumnsFactor_swap a b τ S C e he hb]
    simp only [sourceColumnFactor,swapSourceColumns_apply,he,Equiv.swap_apply_left,k,R]
  have hR : angularDerivative a b R=0 :=
    angularDerivative_sourceOtherColumnsFactor_zero a b τ S C e he hb
  have hout (f : Fin (τ.interior+2)) (hf : f≠e) : C f≠a ∧ C f≠b :=
    ⟨fun h=>hf (C.injective (h.trans he.symm)),fun h=>hb ⟨f,h⟩⟩
  by_cases he0 : e=0
  · subst e
    have h10 : (1 : Fin (τ.interior+2))≠0 := by
      intro hh
      have hv:=congrArg Fin.val hh
      have h1 : (1 : Fin (τ.interior+2)).val=1 := by
          change 1 % (τ.interior+2)=1
          exact Nat.mod_eq_of_lt (by omega)
      rw [h1,Fin.val_zero] at hv
      omega
    have hc1:=swapSourceColumns_other a b τ C 0 he hb 1 h10
    have hdeg : ∑q∈(Finset.univ : Finset (Fin τ.squares)),k q=1 := by
      change (∑q : Fin τ.squares,τ.edge q (0 : Fin (τ.interior+2)))=1
      rw [source_column_degree_nat τ hcol 0]
      norm_num
    obtain ⟨r,hr⟩:=columnHermiteProduct_degree_one (d:=d) Finset.univ k S hdeg
    simp only [sourceLabelPacket,hp,hp',he,hc1,swapSourceColumns_apply,Equiv.swap_apply_left]
    rw [hr a,hr b]
    exact angular_left_boundary_packet a b (C 1) hab (hout 1 h10).1 (hout 1 h10).2 r R hR
  · by_cases he1 : e=1
    · subst e
      have h01 : (0 : Fin (τ.interior+2))≠1 := by
        intro hh
        have hv:=congrArg Fin.val hh
        have h1 : (1 : Fin (τ.interior+2)).val=1 := by
          change 1 % (τ.interior+2)=1
          exact Nat.mod_eq_of_lt (by omega)
        rw [h1,Fin.val_zero] at hv
        omega
      have hc0:=swapSourceColumns_other a b τ C 1 he hb 0 h01
      have hdeg : ∑q∈(Finset.univ : Finset (Fin τ.squares)),k q=1 := by
        change (∑q : Fin τ.squares,τ.edge q (1 : Fin (τ.interior+2)))=1
        rw [source_column_degree_nat τ hcol 1]
        have h1 : (1 : Fin (τ.interior+2)).val=1 := by
          change 1 % (τ.interior+2)=1
          exact Nat.mod_eq_of_lt (by omega)
        rw [h1]
        norm_num
      obtain ⟨r,hr⟩:=columnHermiteProduct_degree_one (d:=d) Finset.univ k S hdeg
      simp only [sourceLabelPacket,hp,hp',he,hc0,swapSourceColumns_apply,Equiv.swap_apply_left]
      rw [hr a,hr b]
      exact angular_right_boundary_packet a b (C 0) hab (hout 0 h01).1 (hout 0 h01).2 r R hR
    · have heval : ¬e.val<2 := by
        intro hh
        have h1 : (1 : Fin (τ.interior+2)).val=1 := by
          change 1 % (τ.interior+2)=1
          exact Nat.mod_eq_of_lt (by omega)
        have hcases : e=0 ∨ e=1 := by
          have hz : (0 : Fin (τ.interior+2)).val=0 := rfl
          rcases (show e.val=0 ∨ e.val=1 by omega) with h|h
          · exact Or.inl (Fin.ext (h.trans hz.symm))
          · exact Or.inr (Fin.ext (h.trans h1.symm))
        exact hcases.elim he0 he1
      have hdeg : ∑q∈(Finset.univ : Finset (Fin τ.squares)),k q=2 := by
        dsimp [k]
        rw [source_column_degree_nat τ hcol e,ite_eq_right heval]
      have hpair:=angularDerivative_column_degree_two_pair Finset.univ k S hdeg a b hab
      have hprod : angularDerivative a b
          ((columnHermiteProduct Finset.univ k S a+columnHermiteProduct Finset.univ k S b)*R)=0 := by
        rw [Derivation.leibniz,hpair,hR]
        simp only [smul_eq_mul,mul_zero,zero_add]
      have hc0:=swapSourceColumns_other a b τ C e he hb 0 (Ne.symm he0)
      have hc1:=swapSourceColumns_other a b τ C e he hb 1 (Ne.symm he1)
      have hpkt : sourceLabelPacket τ S C+sourceLabelPacket τ S (swapSourceColumns a b C)=
          Matrix.single (C 0) (C 1)
            ((columnHermiteProduct Finset.univ k S a+columnHermiteProduct Finset.univ k S b)*R) := by
        simp only [sourceLabelPacket,hp,hp',hc0,hc1]
        rw [←Matrix.single_add]
        congr 1
        ring
      rw [hpkt]
      exact angular_single_outside a b (C 0) (C 1) _
        (hout 0 (Ne.symm he0)).1 (hout 0 (Ne.symm he0)).2
        (hout 1 (Ne.symm he1)).1 (hout 1 (Ne.symm he1)).2 hprod

theorem sourceLabelPacket_no_used (a b : Fin d) (τ : FramedShape)
    (S : Fin τ.squares ↪ Fin m) (C : Fin (τ.interior+2) ↪ Fin d)
    (ha : a∉Set.range C) (hb : b∉Set.range C) :
    angularPolyMatrix a b (sourceLabelPacket τ S C)=
      angularGenerator a b*sourceLabelPacket τ S C-sourceLabelPacket τ S C*angularGenerator a b := by
  have hP : angularDerivative a b (sourceLabelPolynomial τ S C)=0 := by
    unfold sourceLabelPolynomial
    apply angularDerivative_prod_zero
    intro q _
    apply angularDerivative_prod_zero
    intro e _
    exact angularDerivative_aeval_X_of_fresh a b (C e) (S q)
      (fun h=>ha ⟨e,h⟩) (fun h=>hb ⟨e,h⟩) _
  exact angular_single_outside a b (C 0) (C 1) _
    (fun h=>ha ⟨0,h⟩) (fun h=>hb ⟨0,h⟩) (fun h=>ha ⟨1,h⟩) (fun h=>hb ⟨1,h⟩) hP

noncomputable def sourceComplementPacket (a b : Fin d) (τ : FramedShape)
    (S : Fin τ.squares ↪ Fin m) (C : Fin (τ.interior+2) ↪ Fin d) : PolyMat (Fin m×Fin d) d :=
  if a∈Set.range C ∧ b∈Set.range C then 0 else sourceLabelPacket τ S C

theorem sourceComplementPacket_pair (a b : Fin d) (hab : a≠b)
    (τ : FramedShape) (hcol : τ.RegularColumns)
    (S : Fin τ.squares ↪ Fin m) (C : Fin (τ.interior+2) ↪ Fin d) :
    angularPolyMatrix a b (sourceComplementPacket a b τ S C+
      sourceComplementPacket a b τ S (swapSourceColumns a b C))=
      angularGenerator a b*(sourceComplementPacket a b τ S C+
        sourceComplementPacket a b τ S (swapSourceColumns a b C))-
      (sourceComplementPacket a b τ S C+
        sourceComplementPacket a b τ S (swapSourceColumns a b C))*angularGenerator a b := by
  have hsa : a∈Set.range (swapSourceColumns a b C) ↔ b∈Set.range C := by
    rw [mem_range_swapSourceColumns,Equiv.swap_apply_left]
  have hsb : b∈Set.range (swapSourceColumns a b C) ↔ a∈Set.range C := by
    rw [mem_range_swapSourceColumns,Equiv.swap_apply_right]
  by_cases ha : a∈Set.range C
  · by_cases hb : b∈Set.range C
    · simp only [sourceComplementPacket,ha,hb,hsa,hsb,and_self,ite_true,
        zero_add,map_zero,Matrix.mul_zero,Matrix.zero_mul,sub_zero]
    · have hbs : b∈Set.range (swapSourceColumns a b C) := hsb.mpr ha
      have hnas : a∉Set.range (swapSourceColumns a b C) := fun h=>hb (hsa.mp h)
      simp only [sourceComplementPacket,ha,hb,hbs,hnas,and_false,false_and,ite_false]
      obtain ⟨e,he⟩:=ha
      exact sourceLabelPacket_pair_one_used a b hab τ hcol S C e he hb
  · by_cases hb : b∈Set.range C
    · have has : a∈Set.range (swapSourceColumns a b C) := hsa.mpr hb
      have hnbs : b∉Set.range (swapSourceColumns a b C) := fun h=>ha (hsb.mp h)
      simp only [sourceComplementPacket,ha,hb,has,hnbs,and_false,false_and,ite_false]
      obtain ⟨e,he⟩:=has
      have hh:=sourceLabelPacket_pair_one_used a b hab τ hcol S (swapSourceColumns a b C) e he hnbs
      rw [swapSourceColumns_twice] at hh
      rw [add_comm (sourceLabelPacket τ S (swapSourceColumns a b C))] at hh
      exact hh
    · have he : swapSourceColumns a b C=C := by
        apply Function.Embedding.ext
        intro e
        exact Equiv.swap_apply_of_ne_of_ne (fun h=>ha ⟨e,h⟩) (fun h=>hb ⟨e,h⟩)
      simp only [he,sourceComplementPacket,ha,false_and,ite_false,map_add,
        Matrix.mul_add,Matrix.add_mul]
      have hh:=sourceLabelPacket_no_used a b τ S C ha hb
      rw [hh]
      abel

theorem sourceComplementPacket_sum_covariant (a b : Fin d) (hab : a≠b)
    (τ : FramedShape) (hcol : τ.RegularColumns) (S : Fin τ.squares ↪ Fin m) :
    angularPolyMatrix a b (∑C : Fin (τ.interior+2) ↪ Fin d,sourceComplementPacket a b τ S C)=
      angularGenerator a b*(∑C : Fin (τ.interior+2) ↪ Fin d,sourceComplementPacket a b τ S C)-
      (∑C : Fin (τ.interior+2) ↪ Fin d,sourceComplementPacket a b τ S C)*angularGenerator a b := by
  let D (C : Fin (τ.interior+2) ↪ Fin d) : PolyMat (Fin m×Fin d) d :=
    angularPolyMatrix a b (sourceComplementPacket a b τ S C)-
      angularGenerator a b*sourceComplementPacket a b τ S C+
        sourceComplementPacket a b τ S C*angularGenerator a b
  have hpair (C : Fin (τ.interior+2) ↪ Fin d) : D C+D (swapSourceColumns a b C)=0 := by
    have hh:=sourceComplementPacket_pair a b hab τ hcol S C
    rw [map_add,Matrix.mul_add,Matrix.add_mul] at hh
    dsimp [D]
    linear_combination (norm:=module) hh
  let E : (Fin (τ.interior+2) ↪ Fin d)≃(Fin (τ.interior+2) ↪ Fin d) :=
    ⟨swapSourceColumns a b,swapSourceColumns a b,
      swapSourceColumns_twice a b,swapSourceColumns_twice a b⟩
  have he : (∑C : Fin (τ.interior+2) ↪ Fin d,D (swapSourceColumns a b C))=
      ∑C : Fin (τ.interior+2) ↪ Fin d,D C := by
    apply Fintype.sum_equiv E
    intro C
    rfl
  have hz : (∑C : Fin (τ.interior+2) ↪ Fin d,D C)+(∑C : Fin (τ.interior+2) ↪ Fin d,D C)=0 := by
    calc
      _=(∑C : Fin (τ.interior+2) ↪ Fin d,D C)+
          (∑C : Fin (τ.interior+2) ↪ Fin d,D (swapSourceColumns a b C)) := by rw [he]
      _=∑C : Fin (τ.interior+2) ↪ Fin d,(D C+D (swapSourceColumns a b C)) := by
        conv_rhs => rw [Finset.sum_add_distrib]
      _=0 := Finset.sum_eq_zero (fun C _=>hpair C)
  have hz2 : (2 : ℝ) • (∑C : Fin (τ.interior+2) ↪ Fin d,D C)=0 := by
    rw [two_smul]
    exact hz
  have hs0 : (∑C : Fin (τ.interior+2) ↪ Fin d,D C)=0 :=
    (smul_eq_zero.mp hz2).resolve_left (by norm_num)
  have hsum : (∑C : Fin (τ.interior+2) ↪ Fin d,D C)=
      angularPolyMatrix a b (∑C : Fin (τ.interior+2) ↪ Fin d,sourceComplementPacket a b τ S C)-
      angularGenerator a b*(∑C : Fin (τ.interior+2) ↪ Fin d,sourceComplementPacket a b τ S C)+
      (∑C : Fin (τ.interior+2) ↪ Fin d,sourceComplementPacket a b τ S C)*angularGenerator a b := by
    simp only [D,map_sum,Matrix.mul_sum,Matrix.sum_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [hsum] at hs0
  linear_combination (norm:=module) hs0

noncomputable def sourceCoordinateComplementPolynomial (τ : FramedShape) (a b : Fin d) : PolyMat (Fin m×Fin d) d :=
  ∑S : Fin τ.squares ↪ Fin m,∑C : Fin (τ.interior+2) ↪ Fin d,sourceComplementPacket a b τ S C

theorem sourceCoordinateComplementPolynomial_covariant (a b : Fin d) (hab : a≠b)
    (τ : FramedShape) (hcol : τ.RegularColumns) :
    angularPolyMatrix a b (sourceCoordinateComplementPolynomial (m:=m) τ a b)=
      angularGenerator a b*sourceCoordinateComplementPolynomial τ a b-
        sourceCoordinateComplementPolynomial τ a b*angularGenerator a b := by
  unfold sourceCoordinateComplementPolynomial
  rw [map_sum]
  simp_rw [sourceComplementPacket_sum_covariant a b hab τ hcol]
  simp only [Matrix.mul_sum,Matrix.sum_mul,Finset.sum_sub_distrib]

theorem columnOccupancyPolyMatrix_single_sourceAngular (a u v : Fin d) (P : SamplePoly d m) :
    columnOccupancyPolyMatrix a (Matrix.single u v P)=
      Matrix.single u v (columnOccupancyLinear a P) := by
  apply Matrix.ext
  intro i j
  change columnOccupancyLinear a (Matrix.single u v P i j)=_
  simp only [Matrix.single_apply,apply_ite,map_zero]
  split_ifs <;> rfl

theorem columnOccupancyPolyMatrix_sourceLabelPacket (a : Fin d) (τ : FramedShape)
    (hcol : τ.RegularColumns) (S : Fin τ.squares ↪ Fin m) (C : Fin (τ.interior+2) ↪ Fin d) :
    columnOccupancyPolyMatrix a (sourceLabelPacket τ S C)=
      if a∈Set.range C then sourceLabelPacket τ S C else 0 := by
  rw [sourceLabelPacket,columnOccupancyPolyMatrix_single_sourceAngular,
    columnOccupancy_sourceLabel τ hcol S C a]
  by_cases ha : a∈Set.range C <;> simp only [ha,ite_true,ite_false,Matrix.single_zero]

theorem sourceComplementPacket_eq_double_occupancy_sub (a b : Fin d) (τ : FramedShape)
    (hcol : τ.RegularColumns) (S : Fin τ.squares ↪ Fin m) (C : Fin (τ.interior+2) ↪ Fin d) :
    sourceComplementPacket a b τ S C=sourceLabelPacket τ S C-
      columnOccupancyPolyMatrix a (columnOccupancyPolyMatrix b (sourceLabelPacket τ S C)) := by
  rw [columnOccupancyPolyMatrix_sourceLabelPacket b τ hcol S C]
  by_cases ha : a∈Set.range C <;> by_cases hb : b∈Set.range C <;>
    simp only [sourceComplementPacket,ha,hb,ite_true,ite_false,and_self,false_and,and_false,
      map_zero,sub_zero,columnOccupancyPolyMatrix_sourceLabelPacket a τ hcol S C,sub_self]

/-- The source-label complement is literally the actual source minus
the simultaneous two-column occupancy mask. -/
theorem sourceCoordinateComplementPolynomial_eq_actual (a b : Fin d)
    (τ : FramedShape) (hcol : τ.RegularColumns) :
    sourceCoordinateComplementPolynomial (m:=m) τ a b=τ.toShape.matrixPolynomial d m-
      columnOccupancyPolyMatrix a (columnOccupancyPolyMatrix b (τ.toShape.matrixPolynomial d m)) := by
  rw [source_matrixPolynomial_eq_label_singles]
  change (∑S : Fin τ.squares ↪ Fin m,∑C : Fin (τ.interior+2) ↪ Fin d,sourceComplementPacket a b τ S C)=
    (∑S : Fin τ.squares ↪ Fin m,∑C : Fin (τ.interior+2) ↪ Fin d,sourceLabelPacket τ S C)-
      columnOccupancyPolyMatrix a (columnOccupancyPolyMatrix b
        (∑S : Fin τ.squares ↪ Fin m,∑C : Fin (τ.interior+2) ↪ Fin d,sourceLabelPacket τ S C))
  simp only [map_sum]
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro S _
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro C _
  exact sourceComplementPacket_eq_double_occupancy_sub a b τ hcol S C

/-- Exact covariant angular identity for the no/single-used-coordinate
part of an actual regular source. The full physical commutator is kept,
including its diagonal output entries. -/
theorem actual_source_single_complement_angular_covariance (a b : Fin d) (hab : a≠b)
    (τ : FramedShape) (hcol : τ.RegularColumns) :
    angularPolyMatrix a b (τ.toShape.matrixPolynomial d m-
      columnOccupancyPolyMatrix a (columnOccupancyPolyMatrix b (τ.toShape.matrixPolynomial d m)))=
      angularGenerator a b*(τ.toShape.matrixPolynomial d m-
        columnOccupancyPolyMatrix a (columnOccupancyPolyMatrix b (τ.toShape.matrixPolynomial d m)))-
      (τ.toShape.matrixPolynomial d m-
        columnOccupancyPolyMatrix a (columnOccupancyPolyMatrix b (τ.toShape.matrixPolynomial d m)))*
          angularGenerator a b := by
  rw [←sourceCoordinateComplementPolynomial_eq_actual a b τ hcol]
  exact sourceCoordinateComplementPolynomial_covariant a b hab τ hcol

/-- The exact covariance identity is linear at the original signed
source coefficients; no coefficientwise norm estimate is introduced. -/
theorem framed_source_single_complement_angular_covariance (a b : Fin d) (hab : a≠b)
    (H : FramedCombination) (hcol : ∀τ∈H.support,τ.RegularColumns) :
    angularPolyMatrix a b (framedPolynomial d m H-
      columnOccupancyPolyMatrix a (columnOccupancyPolyMatrix b (framedPolynomial d m H)))=
      angularGenerator a b*(framedPolynomial d m H-
        columnOccupancyPolyMatrix a (columnOccupancyPolyMatrix b (framedPolynomial d m H)))-
      (framedPolynomial d m H-
        columnOccupancyPolyMatrix a (columnOccupancyPolyMatrix b (framedPolynomial d m H)))*
          angularGenerator a b := by
  have hK : framedPolynomial d m H-
      columnOccupancyPolyMatrix a (columnOccupancyPolyMatrix b (framedPolynomial d m H))=
      ∑τ∈H.support,H τ • (τ.toShape.matrixPolynomial d m-
        columnOccupancyPolyMatrix a (columnOccupancyPolyMatrix b (τ.toShape.matrixPolynomial d m))) := by
    simp only [framedPolynomial,Finsupp.linearCombination_apply,Finsupp.sum,
      map_sum,map_smul,smul_sub,Finset.sum_sub_distrib]
  calc
    _=∑τ∈H.support,H τ • angularPolyMatrix a b (τ.toShape.matrixPolynomial d m-
        columnOccupancyPolyMatrix a (columnOccupancyPolyMatrix b (τ.toShape.matrixPolynomial d m))) := by
      rw [hK,map_sum]
      simp only [map_smul]
    _=∑τ∈H.support,H τ • (angularGenerator a b*(τ.toShape.matrixPolynomial d m-
        columnOccupancyPolyMatrix a (columnOccupancyPolyMatrix b (τ.toShape.matrixPolynomial d m)))-
      (τ.toShape.matrixPolynomial d m-
        columnOccupancyPolyMatrix a (columnOccupancyPolyMatrix b (τ.toShape.matrixPolynomial d m)))*
          angularGenerator a b) := by
      apply Finset.sum_congr rfl
      intro τ hτ
      rw [actual_source_single_complement_angular_covariance a b hab τ (hcol τ hτ)]
    _=angularGenerator a b*(∑τ∈H.support,H τ • (τ.toShape.matrixPolynomial d m-
        columnOccupancyPolyMatrix a (columnOccupancyPolyMatrix b (τ.toShape.matrixPolynomial d m))))-
      (∑τ∈H.support,H τ • (τ.toShape.matrixPolynomial d m-
        columnOccupancyPolyMatrix a (columnOccupancyPolyMatrix b (τ.toShape.matrixPolynomial d m))))*
          angularGenerator a b := by
      simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_sum,Matrix.sum_mul,
        mul_smul_comm,smul_mul_assoc,smul_sub,Finset.sum_sub_distrib]
    _=_ := by rw [←hK]

theorem angularDerivative_self_eq_zero (a : Fin d) :
    angularDerivative (m:=m) a a=0 := by
  apply MvPolynomial.derivation_ext
  rintro ⟨r,c⟩
  simp only [angularDerivative_X,sub_self,Derivation.zero_apply]

theorem angularPolyMatrix_self_eq_zero {n : ℕ} (a : Fin d)
    (K : PolyMat (Fin m×Fin d) n) : angularPolyMatrix a a K=0 := by
  apply Matrix.ext
  intro i j
  simp only [angularPolyMatrix_apply,angularDerivative_self_eq_zero,
    Derivation.zero_apply,Matrix.zero_apply]

theorem angularSourceTestRemainder_self (a : Fin d) (H : FramedCombination)
    (p : ℝ[X]) (r : Fin m) (Q : SamplePoly d m) :
    angularSourceTestRemainder a a H p r Q=0 := by
  have hk : angularKernelHessian (m:=m) a a p=0 := by
    simp only [angularKernelHessian,angularPolyMatrix_self_eq_zero,map_zero,sub_self]
  simp only [angularSourceTestRemainder,hk,Matrix.zero_apply,angularDerivative_self_eq_zero,
    Derivation.zero_apply,mul_zero,zero_mul,smul_zero,add_zero,Finset.sum_const_zero]

/-- Derivatives of the two outer sample vectors, with their true signs. -/
theorem angular_sourceConstraintRow_expansion (a b : Fin d)
    (K : PolyMat (Fin m×Fin d) d) (r : Fin m) :
    angularDerivative a b (sourceConstraintRow r K)=
      sourceConstraintRow r (angularPolyMatrix a b K)+
        ((∑v : Fin d,MvPolynomial.X (r,a)*K b v*MvPolynomial.X (r,v))-
          (∑v : Fin d,MvPolynomial.X (r,b)*K a v*MvPolynomial.X (r,v)))+
        ((∑u : Fin d,MvPolynomial.X (r,u)*K u b*MvPolynomial.X (r,a))-
          (∑u : Fin d,MvPolynomial.X (r,u)*K u a*MvPolynomial.X (r,b))) := by
  simp only [sourceConstraintRow,LinearMap.coe_mk,AddHom.coe_mk,map_sum,
    Derivation.leibniz,angularDerivative_X,smul_eq_mul,angularPolyMatrix_apply,
    mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    mul_ite,mul_zero,Finset.sum_ite_irrel,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.sum_const_zero]
  simp only [mul_assoc,mul_left_comm,mul_comm]
  abel

theorem sourceConstraintRow_generator_left (a b : Fin d)
    (K : PolyMat (Fin m×Fin d) d) (r : Fin m) :
    sourceConstraintRow r ((Matrix.single b a 1-Matrix.single a b 1)*K)=
      (∑v : Fin d,MvPolynomial.X (r,b)*K a v*MvPolynomial.X (r,v))-
        (∑v : Fin d,MvPolynomial.X (r,a)*K b v*MvPolynomial.X (r,v)) := by
  have he (i j u v : Fin d) : ((Matrix.single i j (1 : SamplePoly d m))*K) u v=
      if u=i then K j v else 0 := by
    by_cases hu : u=i
    · subst u
      simp [Matrix.mul_apply,Matrix.single_apply]
    · simp [Matrix.mul_apply,hu,Ne.symm hu]
  rw [Matrix.sub_mul,map_sub]
  simp [sourceConstraintRow,he,ite_mul,mul_ite,Finset.sum_ite_irrel]

theorem sourceConstraintRow_generator_right (a b : Fin d)
    (K : PolyMat (Fin m×Fin d) d) (r : Fin m) :
    sourceConstraintRow r (K*(Matrix.single b a 1-Matrix.single a b 1))=
      (∑u : Fin d,MvPolynomial.X (r,u)*K u b*MvPolynomial.X (r,a))-
        (∑u : Fin d,MvPolynomial.X (r,u)*K u a*MvPolynomial.X (r,b)) := by
  have he (i j u v : Fin d) : (K*(Matrix.single i j (1 : SamplePoly d m))) u v=
      if v=j then K u i else 0 := by
    by_cases hv : v=j
    · subst v
      simp [Matrix.mul_apply,Matrix.single_apply]
    · simp [Matrix.mul_apply,hv,Ne.symm hv]
  rw [Matrix.mul_sub,map_sub]
  simp [sourceConstraintRow,he,ite_mul,mul_ite]

/-- The covariant defect of the matrix is exactly the derivative of its
physical quadratic constraint. Diagonal physical commutator entries are
essential to the cancellation against the two outer sample factors. -/
theorem angular_sourceConstraintRow_eq_covariant_defect (a b : Fin d)
    (K : PolyMat (Fin m×Fin d) d) (r : Fin m) :
    angularDerivative a b (sourceConstraintRow r K)=sourceConstraintRow r
      (angularPolyMatrix a b K-
        (Matrix.single b a 1-Matrix.single a b 1)*K+
        K*(Matrix.single b a 1-Matrix.single a b 1)) := by
  rw [map_add,map_sub,angular_sourceConstraintRow_expansion,
    sourceConstraintRow_generator_left,sourceConstraintRow_generator_right]
  abel

/-- A truly covariant source has an invariant physical constraint. -/
theorem angular_sourceConstraintRow_eq_zero_of_covariance (a b : Fin d)
    (K : PolyMat (Fin m×Fin d) d) (r : Fin m)
    (hK : angularPolyMatrix a b K=
      (Matrix.single b a 1-Matrix.single a b 1)*K-
        K*(Matrix.single b a 1-Matrix.single a b 1)) :
    angularDerivative a b (sourceConstraintRow r K)=0 := by
  rw [angular_sourceConstraintRow_eq_covariant_defect,hK]
  have hz : (Matrix.single b a 1-Matrix.single a b 1)*K-
      K*(Matrix.single b a 1-Matrix.single a b 1)-
      (Matrix.single b a 1-Matrix.single a b 1)*K+
      K*(Matrix.single b a 1-Matrix.single a b 1)=0 := by abel
  rw [hz,map_zero]

noncomputable def doubleOccupiedConstraintPolynomial (a b : Fin d)
    (H : FramedCombination) (r : Fin m) : SamplePoly d m :=
  sourceConstraintRow r (columnOccupancyPolyMatrix a
    (columnOccupancyPolyMatrix b (framedPolynomial d m H)))

/-- Every angular derivative of the actual source constraint comes from
its doubly occupied coordinate part. The full physical diagonal entries
have already canceled against the outer sample vectors. -/
theorem angular_originalConstraint_eq_doubleOccupied (a b : Fin d) (hab : a≠b)
    (H : FramedCombination) (hcol : ∀τ∈H.support,τ.RegularColumns) (r : Fin m) :
    angularDerivative a b (originalConstraintPolynomial H r)=
      angularDerivative a b (doubleOccupiedConstraintPolynomial a b H r) := by
  have hc := framed_source_single_complement_angular_covariance (m:=m) a b hab H hcol
  have hz := angular_sourceConstraintRow_eq_zero_of_covariance a b
    (framedPolynomial d m H-columnOccupancyPolyMatrix a
      (columnOccupancyPolyMatrix b (framedPolynomial d m H))) r
      (by simpa only [angularGenerator] using hc)
  rw [map_sub,map_sub] at hz
  exact sub_eq_zero.mp hz

theorem angular_twice_originalConstraint_eq_doubleOccupied (a b : Fin d) (hab : a≠b)
    (H : FramedCombination) (hcol : ∀τ∈H.support,τ.RegularColumns) (r : Fin m) :
    angularDerivative a b (angularDerivative a b (originalConstraintPolynomial H r))=
      angularDerivative a b (angularDerivative a b (doubleOccupiedConstraintPolynomial a b H r)) :=
  congrArg (angularDerivative a b) (angular_originalConstraint_eq_doubleOccupied a b hab H hcol r)

/-- The principal angular block treats the original source constraint as
invariant but retains all derivatives of the actual kernel and full test. -/
noncomputable def invariantSourceAngularRemainder (a b : Fin d) (H : FramedCombination)
    (p : ℝ[X]) (r : Fin m) (Q : SamplePoly d m) : SamplePoly d m :=
  ∑s : Fin m,originalConstraintPolynomial H s*
    (angularKernelHessian a b p r s*Q+
      2 • (angularDerivative a b ((aeval (offdiagGramPolynomial d m) p) r s)*
        angularDerivative a b Q)+
      (aeval (offdiagGramPolynomial d m) p) r s*angularDerivative a b (angularDerivative a b Q))

/-- The exact source-derivative remainder is supported on the actual
doubly occupied coordinate source. No receiver derivative is discarded. -/
noncomputable def doubleOccupiedSourceAngularRemainder (a b : Fin d) (H : FramedCombination)
    (p : ℝ[X]) (r : Fin m) (Q : SamplePoly d m) : SamplePoly d m :=
  ∑s : Fin m,(
    2 • (angularDerivative a b ((aeval (offdiagGramPolynomial d m) p) r s)*
      angularDerivative a b (doubleOccupiedConstraintPolynomial a b H s)*Q)+
    (aeval (offdiagGramPolynomial d m) p) r s*
      (angularDerivative a b (angularDerivative a b (doubleOccupiedConstraintPolynomial a b H s))*Q+
        2 • (angularDerivative a b (doubleOccupiedConstraintPolynomial a b H s)*
          angularDerivative a b Q)))

/-- Exact actual-source decomposition of the existing insertion Ward
remainder. It is an algebraic identity for arbitrary polynomial Q. -/
theorem angularSourceTestRemainder_eq_invariant_add_doubleOccupied
    (a b : Fin d) (hab : a≠b) (H : FramedCombination)
    (hcol : ∀τ∈H.support,τ.RegularColumns) (p : ℝ[X]) (r : Fin m) (Q : SamplePoly d m) :
    angularSourceTestRemainder a b H p r Q=
      invariantSourceAngularRemainder a b H p r Q+
        doubleOccupiedSourceAngularRemainder a b H p r Q := by
  unfold angularSourceTestRemainder invariantSourceAngularRemainder
    doubleOccupiedSourceAngularRemainder
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  simp only [Derivation.leibniz,map_add,
    angular_originalConstraint_eq_doubleOccupied a b hab H hcol s,smul_eq_mul]
  ring

/-- One angular transfer removes every derivative of the full test from
the source-error block. This is an unconditional polynomial expectation. -/
theorem expectation_doubleOccupiedSourceAngularRemainder
    (a b : Fin d) (H : FramedCombination) (p : ℝ[X]) (r : Fin m) (Q : SamplePoly d m) :
    expectation d m (doubleOccupiedSourceAngularRemainder a b H p r Q)=
      -expectation d m (∑s : Fin m,(aeval (offdiagGramPolynomial d m) p) r s*
        angularDerivative a b (angularDerivative a b (doubleOccupiedConstraintPolynomial a b H s))*Q) := by
  simp only [doubleOccupiedSourceAngularRemainder,map_sum]
  rw [←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro s _
  let k : SamplePoly d m := (aeval (offdiagGramPolynomial d m) p) r s
  let C : SamplePoly d m := doubleOccupiedConstraintPolynomial a b H s
  have he : 2 • (angularDerivative a b k*angularDerivative a b C*Q)+
      k*(angularDerivative a b (angularDerivative a b C)*Q+
        2 • (angularDerivative a b C*angularDerivative a b Q))=
      (2 : ℝ) • angularDerivative a b (k*angularDerivative a b C*Q)-
        k*angularDerivative a b (angularDerivative a b C)*Q := by
    simp only [Derivation.leibniz,smul_eq_mul, MvPolynomial.smul_eq_C_mul, map_ofNat]
    ring
  change expectation d m (2 • (angularDerivative a b k*angularDerivative a b C*Q)+
      k*(angularDerivative a b (angularDerivative a b C)*Q+
        2 • (angularDerivative a b C*angularDerivative a b Q)))=_
  rw [he,map_sub,map_smul,expectation_angularDerivative]
  simp only [smul_zero,zero_sub]
  rfl

/-- The actual source vector represented by the whole angular source
error. All coordinate pairs and their simultaneous occupancy remain. -/
noncomputable def doubleOccupiedAngularHessian (H : FramedCombination) (s : Fin m) : SamplePoly d m :=
  ∑a : Fin d,∑b : Fin d,
    angularDerivative a b (angularDerivative a b (doubleOccupiedConstraintPolynomial a b H s))

theorem doubleOccupiedAngularHessian_eq_actual_source_Casimir
    (H : FramedCombination) (hcol : ∀τ∈H.support,τ.RegularColumns) (s : Fin m) :
    doubleOccupiedAngularHessian (d:=d) H s=
      ∑a : Fin d,∑b : Fin d,
        angularDerivative a b (angularDerivative a b (originalConstraintPolynomial H s)) := by
  unfold doubleOccupiedAngularHessian
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  by_cases hab : a=b
  · subst b
    simp only [angularDerivative_self_eq_zero,Derivation.zero_apply]
  · exact (angular_twice_originalConstraint_eq_doubleOccupied a b hab H hcol s).symm

noncomputable def doubleOccupiedHessianResponsePolynomial (H : FramedCombination)
    (p : ℝ[X]) (r : Fin m) : SamplePoly d m :=
  ∑s : Fin m,(aeval (offdiagGramPolynomial d m) p) r s*doubleOccupiedAngularHessian H s

theorem expectation_sum_doubleOccupiedSourceAngularRemainder
    (H : FramedCombination) (p : ℝ[X]) (r : Fin m) (Q : SamplePoly d m) :
    (∑a : Fin d,∑b : Fin d,expectation d m (doubleOccupiedSourceAngularRemainder a b H p r Q))=
      -expectation d m (doubleOccupiedHessianResponsePolynomial H p r*Q) := by
  simp only [expectation_doubleOccupiedSourceAngularRemainder,doubleOccupiedHessianResponsePolynomial,
    doubleOccupiedAngularHessian,Finset.sum_mul,Finset.mul_sum,map_sum,Finset.sum_neg_distrib]
  congr 1
  let f : Fin d → Fin d → Fin m → ℝ := fun a b s => expectation d m
    ((aeval (offdiagGramPolynomial d m) p) r s*
      angularDerivative a b (angularDerivative a b (doubleOccupiedConstraintPolynomial a b H s))*Q)
  change (∑a : Fin d,∑b : Fin d,∑s : Fin m,f a b s)=
    ∑s : Fin m,∑a : Fin d,∑b : Fin d,f a b s
  calc
    _ = ∑a : Fin d,∑s : Fin m,∑b : Fin d,f a b s := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
    _ = _ := by rw [Finset.sum_comm]

/-- The signed original horizontal source supplies its column regularity;
no extra geometric premise is added to the angular source bridge. -/
theorem angular_originalConstraint_horizontal_eq_doubleOccupied
    (a b : Fin d) (hab : a≠b) (H : FramedCombination)
    (hH : H∈horizontalSpace) (r : Fin m) :
    angularDerivative a b (originalConstraintPolynomial H r)=
      angularDerivative a b (doubleOccupiedConstraintPolynomial a b H r) :=
  angular_originalConstraint_eq_doubleOccupied a b hab H
    (fun τ hτ=>InitialRootedWick.horizontal_source_regularColumns
      (HorizontalSpaceSupport.horizontalSpace_support hH τ hτ)) r

/-- The complete angular Casimir of the actual signed constraint is the
same two-used-column Hessian, rather than a row-occupied quadratic field. -/
theorem doubleOccupiedAngularHessian_horizontal_eq_actual_source_Casimir
    (H : FramedCombination) (hH : H∈horizontalSpace) (r : Fin m) :
    doubleOccupiedAngularHessian (d:=d) H r=
      ∑a : Fin d,∑b : Fin d,
        angularDerivative a b (angularDerivative a b (originalConstraintPolynomial H r)) :=
  doubleOccupiedAngularHessian_eq_actual_source_Casimir H
    (fun τ hτ=>InitialRootedWick.horizontal_source_regularColumns
      (HorizontalSpaceSupport.horizontalSpace_support hH τ hτ)) r

/-- Source/test derivatives can be transferred exactly, with the full
polynomial receiver and all other moment copies inside Q. This is an
unconditional expectation identity; it introduces no spectral indicator. -/
theorem expectation_angularSourceTestRemainder_horizontal_split
    (a b : Fin d) (hab : a≠b) (H : FramedCombination)
    (hH : H∈horizontalSpace) (p : ℝ[X]) (r : Fin m) (Q : SamplePoly d m) :
    expectation d m (angularSourceTestRemainder a b H p r Q)=
      expectation d m (invariantSourceAngularRemainder a b H p r Q)-
      expectation d m (∑s : Fin m,(aeval (offdiagGramPolynomial d m) p) r s*
        angularDerivative a b (angularDerivative a b (doubleOccupiedConstraintPolynomial a b H s))*Q) := by
  rw [angularSourceTestRemainder_eq_invariant_add_doubleOccupied a b hab H
    (fun τ hτ=>InitialRootedWick.horizontal_source_regularColumns
      (HorizontalSpaceSupport.horizontalSpace_support hH τ hτ)),map_add,
    expectation_doubleOccupiedSourceAngularRemainder]
  rfl

/-- The actual insertion row now has an exact original-source angular
identity. The source Hessian is retained as one concrete polynomial response,
and every derivative of the full moment test remains in the invariant block. -/
theorem actual_middle_insertion_horizontal_angular_source_identity
    (hd : d≠0) (H : FramedCombination) (hH : H∈horizontalSpace)
    (p : ℝ[X]) (r : Fin m) (Q : SamplePoly d m) :
    (8*(d : ℝ))*(∫v : Fin m → Fin d → ℝ,
      (MPInsertion.matrixInsertion (offdiagGram v) p
        (traceFreeDiagonalCoordinates v*(traceFreeDiagonalCoordinates v)ᵀ)*ᵥ
          constraintMap v (evaluateFramed v H)) r*
        MvPolynomial.eval (fun rc=>v rc.1 rc.2) Q ∂gaussianSample d m)=
      16*(∫v : Fin m → Fin d → ℝ,
        (MPInsertion.matrixInsertion (offdiagGram v) p (offdiagGram v)*ᵥ
          constraintMap v (evaluateFramed v H)) r*
        MvPolynomial.eval (fun rc=>v rc.1 rc.2) Q ∂gaussianSample d m)-
      (∑a : Fin d,∑b : Fin d,
        expectation d m (invariantSourceAngularRemainder a b H p r Q))+
      expectation d m (doubleOccupiedHessianResponsePolynomial H p r*Q) := by
  rw [actual_middle_insertion_angular_identity hd H p r Q]
  have he (a b : Fin d) :
      angularSourceTestRemainder a b H p r Q=
        invariantSourceAngularRemainder a b H p r Q+
          doubleOccupiedSourceAngularRemainder a b H p r Q := by
    by_cases hab : a=b
    · subst b
      have hk : angularKernelHessian (m:=m) a a p=0 := by
        simp only [angularKernelHessian,angularPolyMatrix_self_eq_zero,map_zero,sub_self]
      simp only [angularSourceTestRemainder_self,invariantSourceAngularRemainder,
        doubleOccupiedSourceAngularRemainder,hk,Matrix.zero_apply,
        angularDerivative_self_eq_zero,Derivation.zero_apply,mul_zero,zero_mul,
        smul_zero,add_zero,Finset.sum_const_zero]
    · exact angularSourceTestRemainder_eq_invariant_add_doubleOccupied a b hab H
        (fun τ hτ=>InitialRootedWick.horizontal_source_regularColumns
          (HorizontalSpaceSupport.horizontalSpace_support hH τ hτ)) p r Q
  simp_rw [he,map_add]
  simp only [Finset.sum_add_distrib]
  rw [expectation_sum_doubleOccupiedSourceAngularRemainder]
  ring

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong
