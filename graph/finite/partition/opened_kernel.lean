import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Quotient
import Mathlib.Tactic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Setoid.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import graph.finite.incidence
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Opened kernel

This module collects the following parts, each in its own section:

- `continuation_cost`: Continuation cost decreases under finite partition refinement
- `cyclic_successor`: The cyclic successor within every literal finite partition class
- `join_loss`: Genuine partition losses are subadditive under finite joins. The proof identifies actual quotient functions with constant-function submodules. It assumes no quotient cardinality or graph-component for
- `marginal_join_loss`: Contracting actual base classes cannot increase the marginal rank loss of adding a fixed family of identifications.
- `opened_successor`: Opening the literal root of a finite partition successor cycle
- `opened_kernel`: The exact kernel of an opened finite partition successor
-/

/-! ## `continuation_cost` -/

section

/-! # Continuation cost decreases under finite partition refinement

A part of size n is charged n-2 positive cells. Splitting a part cannot
increase this charge. Empty fibers and singleton fibers are allowed.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.FinitePartitionContinuation

noncomputable def fiberSupport {A I : Type*} [Fintype A]
    (f : A → I) (i : I) : Finset A := Finset.univ.filter (fun a => f a=i)

noncomputable def continuationCost {A I : Type*} [Fintype A] [Fintype I]
    (f : A → I) : ℕ := ∑ i : I,((fiberSupport f i).card-2)

/-- Positive subtraction by a fixed cell count is superadditive. -/
theorem sum_nat_sub_le_sub_sum {I : Type*} (s : Finset I) (a : I → ℕ) (d : ℕ) :
    (∑ i∈s,(a i-d))≤(∑ i∈s,a i)-d := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    calc
      (a i-d)+(∑ j∈s,(a j-d)) ≤ (a i-d)+((∑ j∈s,a j)-d) :=
        Nat.add_le_add_left ih _
      _ ≤ (a i+∑ j∈s,a j)-d := by omega

/-- The exact cardinal transport across a map between finite fiber labels. -/
theorem fiberSupport_card_composition {A I J : Type*}
    [Fintype A] [Fintype I] (f : A → I) (h : I → J) (j : J) :
    (∑ i∈Finset.univ.filter (fun i => h i=j),(fiberSupport f i).card)=
      (fiberSupport (fun a => h (f a)) j).card := by
  have hcard := Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ : Finset A) (Finset.univ.filter (fun i : I => h i=j)) f
  simpa only [fiberSupport,Finset.mem_filter,Finset.mem_univ,true_and] using hcard

/-- No surjectivity is required: empty fine or coarse fibers cost zero. -/
theorem continuationCost_composition {A I J : Type*}
    [Fintype A] [Fintype I] [Fintype J] (f : A → I) (h : I → J) :
    continuationCost f≤ continuationCost (fun a => h (f a)) := by
  unfold continuationCost
  rw [←Finset.sum_fiberwise (Finset.univ : Finset I) h
    (fun i => (fiberSupport f i).card-2)]
  apply Finset.sum_le_sum
  intro j _
  calc
    (∑ i∈Finset.univ.filter (fun i => h i=j),((fiberSupport f i).card-2)) ≤
        (∑ i∈Finset.univ.filter (fun i => h i=j),(fiberSupport f i).card)-2 :=
      sum_nat_sub_le_sub_sum _ _ 2
    _ = (fiberSupport (fun a => h (f a)) j).card-2 := by
      rw [fiberSupport_card_composition]

/-- A pointwise factorization supplies the same refinement inequality. -/
theorem continuationCost_le_of_factorization {A I J : Type*}
    [Fintype A] [Fintype I] [Fintype J]
    (f : A → I) (g : A → J) (h : I → J) (hg : ∀ a,h (f a)=g a) :
    continuationCost f≤ continuationCost g := by
  have heq : (fun a => h (f a))=g := funext hg
  simpa only [heq] using continuationCost_composition f h

/-- In particular, refining a finite setoid cannot increase continuation. -/
theorem continuationCost_quotient_mono {A : Type*} [Fintype A]
    (s t : Setoid A) (hst : s≤ t) :
    continuationCost (Quotient.mk s)≤ continuationCost (Quotient.mk t) := by
  exact continuationCost_le_of_factorization (Quotient.mk s) (Quotient.mk t)
    (Quotient.map id (fun _ _ h => hst h)) (fun _ => rfl)

end EllipsoidFitting.Graph.FinitePartitionContinuation

end

/-! ## `cyclic_successor` -/

section

/-! # The cyclic successor within every literal finite partition class

Each quotient fiber is enumerated in the original order and rotated once.
Conjugating these rotations gives a permutation of the original positions.
Its generated equivalence relation is exactly the supplied finite setoid;
no noncrossing or cardinal bound is assumed.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.FinitePartitionCycles

noncomputable def classSet {k : ℕ} (r : Setoid (Fin k)) (C : Quotient r) : Finset (Fin k) :=
  Finset.univ.filter (fun i => Quotient.mk r i=C)

theorem mem_classSet {k : ℕ} (r : Setoid (Fin k)) (C : Quotient r) (i : Fin k) :
    i∈classSet r C ↔ Quotient.mk r i=C := by
  simp only [classSet,Finset.mem_filter,Finset.mem_univ,true_and]

noncomputable def classMemberEquiv {k : ℕ} (r : Setoid (Fin k)) (C : Quotient r) :
    classSet r C ≃ {i : Fin k // Quotient.mk r i=C} :=
  Equiv.subtypeEquivRight (fun i => mem_classSet r C i)

noncomputable def classCoordinates {k : ℕ} (r : Setoid (Fin k)) :
    (Σ C : Quotient r,Fin (classSet r C).card) ≃ Fin k :=
  (Equiv.sigmaCongrRight (fun C =>
    ((classSet r C).orderIsoOfFin rfl).toEquiv.trans (classMemberEquiv r C))).trans
      (Equiv.sigmaFiberEquiv (Quotient.mk r))

@[simp] theorem classCoordinates_apply {k : ℕ} (r : Setoid (Fin k)) (C : Quotient r)
    (i : Fin (classSet r C).card) :
    classCoordinates r ⟨C,i⟩=(classSet r C).orderEmbOfFin rfl i := rfl

@[simp] theorem classCoordinates_class {k : ℕ} (r : Setoid (Fin k)) (C : Quotient r)
    (i : Fin (classSet r C).card) : Quotient.mk r (classCoordinates r ⟨C,i⟩)=C :=
  (mem_classSet r C _).mp ((classSet r C).orderEmbOfFin_mem rfl i)

noncomputable def classSuccessor {k : ℕ} (r : Setoid (Fin k)) : Equiv.Perm (Fin k) :=
  (classCoordinates r).symm.trans
    ((Equiv.sigmaCongrRight (fun C => finRotate (classSet r C).card)).trans (classCoordinates r))

@[simp] theorem classSuccessor_coordinates {k : ℕ} (r : Setoid (Fin k)) (C : Quotient r)
    (i : Fin (classSet r C).card) :
    classSuccessor r (classCoordinates r ⟨C,i⟩)=
      classCoordinates r ⟨C,finRotate (classSet r C).card i⟩ := by
  simp only [classSuccessor,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

theorem classSuccessor_class {k : ℕ} (r : Setoid (Fin k)) (i : Fin k) :
    Quotient.mk r (classSuccessor r i)=Quotient.mk r i := by
  obtain ⟨⟨C,j⟩,rfl⟩ := (classCoordinates r).surjective i
  rw [classSuccessor_coordinates,classCoordinates_class,classCoordinates_class]

noncomputable def classSuccessorSetoid {k : ℕ} (r : Setoid (Fin k)) : Setoid (Fin k) :=
  Relation.EqvGen.setoid (fun a b => a=classSuccessor r b)

private theorem finRotate_relation_total {n : ℕ} (s : Setoid (Fin n))
    (hstep : ∀ i,s.r (finRotate n i) i) (i j : Fin n) : s.r i j := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    have hzero : ∀ m : ℕ,∀ hm : m< n+1,s.r 0 ⟨m,hm⟩ := by
      intro m
      induction m with
      | zero => intro hm;exact s.refl _
      | succ m ih =>
        intro hm
        have hm0 : m< n+1 := by omega
        have hrot : finRotate (n+1) (⟨m,hm0⟩ : Fin (n+1))=⟨m+1,hm⟩ :=
          finRotate_of_lt (by omega)
        have hh := hstep ⟨m,hm0⟩
        rw [hrot] at hh
        exact s.trans (ih hm0) (s.symm hh)
    exact s.trans (s.symm (hzero i.val i.isLt)) (hzero j.val j.isLt)

theorem classCoordinates_related {k : ℕ} (r : Setoid (Fin k)) (C : Quotient r)
    (i j : Fin (classSet r C).card) :
    (classSuccessorSetoid r).r (classCoordinates r ⟨C,i⟩) (classCoordinates r ⟨C,j⟩) := by
  apply finRotate_relation_total
    (Setoid.comap (fun q => classCoordinates r ⟨C,q⟩) (classSuccessorSetoid r)) ?_ i j
  intro q
  change (classSuccessorSetoid r).r
    (classCoordinates r ⟨C,finRotate (classSet r C).card q⟩) (classCoordinates r ⟨C,q⟩)
  rw [←classSuccessor_coordinates]
  exact Relation.EqvGen.rel _ _ rfl

/-- Every original class is one successor cycle, and no successor edge
joins different classes. The generated sample relation is exact. -/
theorem classSuccessorSetoid_eq {k : ℕ} (r : Setoid (Fin k)) : classSuccessorSetoid r=r := by
  apply le_antisymm
  · apply Setoid.eqvGen_le
    intro a b h
    subst a
    exact Quotient.exact (classSuccessor_class r b)
  · intro a b hab
    let C := Quotient.mk r a
    have ha : a∈classSet r C := (mem_classSet r C a).mpr rfl
    have hb : b∈classSet r C := (mem_classSet r C b).mpr (Quotient.sound (r.symm hab))
    let i := ((classSet r C).orderIsoOfFin rfl).symm ⟨a,ha⟩
    let j := ((classSet r C).orderIsoOfFin rfl).symm ⟨b,hb⟩
    have hi : classCoordinates r ⟨C,i⟩=a :=
      congrArg Subtype.val (((classSet r C).orderIsoOfFin rfl).apply_symm_apply ⟨a,ha⟩)
    have hj : classCoordinates r ⟨C,j⟩=b :=
      congrArg Subtype.val (((classSet r C).orderIsoOfFin rfl).apply_symm_apply ⟨b,hb⟩)
    simpa only [hi,hj] using classCoordinates_related r C i j

end EllipsoidFitting.Graph.FinitePartitionCycles

end

/-! ## `join_loss` -/

section

/-! Genuine partition losses are subadditive under finite joins.
The proof identifies actual quotient functions with constant-function
submodules. It assumes no quotient cardinality or graph-component formula. -/
open scoped Classical BigOperators
open Module
namespace EllipsoidFitting.Graph.FinitePartitionLoss
variable {A K : Type*} [Fintype A] [Field K]

noncomputable local instance quotientFintype (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

def constantSubmodule (r : Setoid A) : Submodule K (A→ K) where
  carrier := {f | ∀a b,r.r a b → f a=f b}
  zero_mem' := by intro a b _;rfl
  add_mem' := by intro f g hf hg a b h;change f a+g a=f b+g b;rw [hf a b h,hg a b h]
  smul_mem' := by intro c f hf a b h;change c*f a=c*f b;rw [hf a b h]

omit [Fintype A] in
noncomputable def quotientFunctionEquiv (r : Setoid A) :
    (Quotient r→ K) ≃ₗ[K] constantSubmodule (K:=K) r where
  toFun f := ⟨fun a=>f (Quotient.mk _ a),fun _ _ h=>congrArg f (Quotient.sound h)⟩
  invFun f := Quotient.lift f.val f.property
  left_inv f := by funext Q;induction Q using Quotient.inductionOn with | h a => rfl
  right_inv f := by apply Subtype.ext;funext a;rfl
  map_add' f g := by apply Subtype.ext;funext a;rfl
  map_smul' c f := by apply Subtype.ext;funext a;rfl

 theorem finrank_constantSubmodule (r : Setoid A) :
    finrank K (constantSubmodule (K:=K) r)=Nat.card (Quotient r) := by
  rw [←(quotientFunctionEquiv (K:=K) r).finrank_eq,finrank_fintype_fun_eq_card,←Nat.card_eq_fintype_card]

 omit [Fintype A] in
 theorem constantSubmodule_antitone {r s : Setoid A} (h : r≤ s) :
    constantSubmodule (K:=K) s≤ constantSubmodule (K:=K) r := by
  intro f hf a b hab
  exact hf a b (h hab)

 omit [Fintype A] in
 theorem constantSubmodule_sup (r s : Setoid A) :
    constantSubmodule (K:=K) (r⊔s)=constantSubmodule (K:=K) r⊓constantSubmodule (K:=K) s := by
  apply le_antisymm
  · exact le_inf (constantSubmodule_antitone le_sup_left) (constantSubmodule_antitone le_sup_right)
  · intro f hf
    have hker : r⊔s≤ Setoid.ker f := sup_le (fun _ _ h=>hf.1 _ _ h) (fun _ _ h=>hf.2 _ _ h)
    exact fun a b h=>hker h

 theorem quotient_card_sup_supermodular (r s t : Setoid A) (hrs : r≤ s) (hrt : r≤ t) :
    Nat.card (Quotient s)+Nat.card (Quotient t)≤
      Nat.card (Quotient r)+Nat.card (Quotient (s⊔t)) := by
  have hl : constantSubmodule (K:=ℚ) s⊔constantSubmodule (K:=ℚ) t≤ constantSubmodule (K:=ℚ) r :=
    sup_le (constantSubmodule_antitone hrs) (constantSubmodule_antitone hrt)
  have hb:=Submodule.finrank_mono hl
  have he:=Submodule.finrank_sup_add_finrank_inf_eq
    (constantSubmodule (K:=ℚ) s) (constantSubmodule (K:=ℚ) t)
  rw [←constantSubmodule_sup] at he
  rw [finrank_constantSubmodule,finrank_constantSubmodule,finrank_constantSubmodule] at he
  rw [finrank_constantSubmodule] at hb
  omega

 theorem quotient_join_loss_le_add (r s t : Setoid A) (hrs : r≤ s) (hrt : r≤ t) :
    (Nat.card (Quotient r) : ℤ)-(Nat.card (Quotient (s⊔t)) : ℤ)≤
      ((Nat.card (Quotient r) : ℤ)-(Nat.card (Quotient s) : ℤ))+
        ((Nat.card (Quotient r) : ℤ)-(Nat.card (Quotient t) : ℤ)) := by
  have h:=quotient_card_sup_supermodular r s t hrs hrt
  omega

 theorem quotient_finset_join_loss_le_sum {J : Type*} (r : Setoid A)
    (F : J→ Setoid A) (u : Finset J) :
    (Nat.card (Quotient r) : ℤ)-(Nat.card (Quotient (r⊔u.sup F)) : ℤ)≤
      ∑j∈u,((Nat.card (Quotient r) : ℤ)-(Nat.card (Quotient (r⊔F j)) : ℤ)) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | @insert j u hj ih =>
    have h:=quotient_join_loss_le_add r (r⊔F j) (r⊔u.sup F) le_sup_left le_sup_left
    have he : (r⊔F j)⊔(r⊔u.sup F)=r⊔(F j⊔u.sup F) := by
      calc
        _=(r⊔r)⊔(F j⊔u.sup F) := sup_sup_sup_comm _ _ _ _
        _=_ := by rw [sup_idem]
    rw [he] at h
    simpa only [Finset.sup_insert,Finset.sum_insert hj] using h.trans (add_le_add le_rfl ih)
end EllipsoidFitting.Graph.FinitePartitionLoss

end

/-! ## `marginal_join_loss` -/

section

/-! Contracting actual base classes cannot increase the marginal rank
loss of adding a fixed family of identifications. -/
open scoped Classical
open Module
namespace EllipsoidFitting.Graph.FinitePartitionLoss
variable {A : Type*} [Fintype A]

 theorem quotient_join_loss_le_of_base_le (r s t : Setoid A) (hrs : r≤ s) :
    (Nat.card (Quotient s) : ℤ)-(Nat.card (Quotient (s⊔t)) : ℤ)≤
      (Nat.card (Quotient r) : ℤ)-(Nat.card (Quotient (r⊔t)) : ℤ) := by
  have hsub : constantSubmodule (K:=ℚ) s⊔constantSubmodule (K:=ℚ) t≤
      constantSubmodule (K:=ℚ) r⊔constantSubmodule (K:=ℚ) t :=
    sup_le (le_trans (constantSubmodule_antitone hrs) le_sup_left) le_sup_right
  have hm:=Submodule.finrank_mono hsub
  have hr:=Submodule.finrank_sup_add_finrank_inf_eq
    (constantSubmodule (K:=ℚ) r) (constantSubmodule (K:=ℚ) t)
  have hs:=Submodule.finrank_sup_add_finrank_inf_eq
    (constantSubmodule (K:=ℚ) s) (constantSubmodule (K:=ℚ) t)
  rw [←constantSubmodule_sup,finrank_constantSubmodule,finrank_constantSubmodule,
    finrank_constantSubmodule] at hr hs
  omega

end EllipsoidFitting.Graph.FinitePartitionLoss

end

/-! ## `opened_successor` -/

section

/-! # Opening the literal root of a finite partition successor cycle

The incoming root is the new last index; the outgoing root is index zero.
The actual sorted successor cycle becomes one chain between these two
occurrences, without a noncrossing or enumeration premise.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.FinitePartitionCycles

noncomputable def openedClassSuccessor {k : ℕ} (r : Setoid (Fin k))
    (i : Fin k) : Fin (k+1) :=
  if (classSuccessor r i).val=0 then Fin.last k else (classSuccessor r i).castSucc

inductive OpenedClassSuccessorStep {k : ℕ} (r : Setoid (Fin k)) :
    Fin (k+1) → Fin (k+1) → Prop
  | edge (i : Fin k) : OpenedClassSuccessorStep r i.castSucc (openedClassSuccessor r i)

noncomputable def openedClassSuccessorSetoid {k : ℕ} (r : Setoid (Fin k)) :
    Setoid (Fin (k+1)) := Relation.EqvGen.setoid (OpenedClassSuccessorStep r)

private theorem finRotate_val_mod {n : ℕ} (i : Fin n) :
    (finRotate n i).val=(i.val+1)%n := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    simpa only [Fin.val_add,Fin.val_one',Nat.add_mod_mod] using
      congrArg (fun j : Fin (n+1) => j.val) (finRotate_apply i)

/-- Any relation containing the actual opened successor links connects
the split root occurrences. Positive length is explicit. -/
theorem openedClassSuccessor_root_relation {k : ℕ} (r : Setoid (Fin k))
    (hk : 0 < k) (s : Setoid (Fin (k+1)))
    (hstep : ∀ i : Fin k,s.r i.castSucc (openedClassSuccessor r i)) :
    s.r 0 (Fin.last k) := by
  classical
  let z : Fin k := ⟨0,hk⟩
  let C : Quotient r := Quotient.mk r z
  let N := (classSet r C).card
  have hzmem : z∈classSet r C := (mem_classSet r C z).mpr rfl
  have hN : 0 < N := Finset.card_pos.mpr ⟨z,hzmem⟩
  let c : Fin N → Fin k := fun j => classCoordinates r ⟨C,j⟩
  have hcmono : StrictMono c := ((classSet r C).orderEmbOfFin rfl).strictMono
  have hc0 : c ⟨0,hN⟩=z := by
    let j := ((classSet r C).orderIsoOfFin rfl).symm ⟨z,hzmem⟩
    have hj : c j=z :=
      congrArg Subtype.val (((classSet r C).orderIsoOfFin rfl).apply_symm_apply ⟨z,hzmem⟩)
    have hle : c ⟨0,hN⟩ ≤ c j := hcmono.monotone (by change 0 ≤ j.val;omega)
    rw [hj] at hle
    apply Fin.ext
    change (c ⟨0,hN⟩).val=0
    have hval : (c ⟨0,hN⟩).val ≤ 0 := hle
    omega
  have hcnext (j : Fin N) : classSuccessor r (c j)=c (finRotate N j) :=
    classSuccessor_coordinates r C j
  have hchain : ∀ m : ℕ,∀ hm : m < N,s.r 0 (c ⟨m,hm⟩).castSucc := by
    intro m
    induction m with
    | zero =>
      intro hm
      have hc : c (⟨0,hm⟩ : Fin N)=z := hc0
      rw [hc]
      exact s.refl _
    | succ m ih =>
      intro hm
      have hm0 : m < N := by omega
      let j : Fin N := ⟨m,hm0⟩
      let j' : Fin N := ⟨m+1,hm⟩
      have hrot : finRotate N j=j' := by
        apply Fin.ext
        rw [finRotate_val_mod]
        exact Nat.mod_eq_of_lt hm
      have hσ : classSuccessor r (c j)=c j' := (hcnext j).trans (congrArg c hrot)
      have hpos : 0 < (c j').val := by
        have hl : c ⟨0,hN⟩ < c j' := hcmono (by change 0 < m+1;omega)
        rw [hc0] at hl
        exact hl
      have hlink := hstep (c j)
      rw [openedClassSuccessor,hσ,ite_eq_right (Nat.ne_of_gt hpos)] at hlink
      exact s.trans (ih hm0) hlink
  let j : Fin N := ⟨N-1,by omega⟩
  have hrotlast : finRotate N j=(⟨0,hN⟩ : Fin N) := by
    apply Fin.ext
    rw [finRotate_val_mod]
    change (N-1+1)%N=0
    rw [Nat.sub_add_cancel (by omega : 1 ≤ N),Nat.mod_self]
  have hσlast : classSuccessor r (c j)=z :=
    (hcnext j).trans ((congrArg c hrotlast).trans hc0)
  have hlast := hstep (c j)
  rw [openedClassSuccessor,hσlast] at hlast
  simp only [z,ite_true] at hlast
  exact s.trans (hchain j.val j.isLt) hlast

/-- The actual generated opened successor kernel connects root zero to
the incoming endpoint, including singleton root classes. -/
theorem openedClassSuccessor_root_connected {k : ℕ} (r : Setoid (Fin k))
    (hk : 0 < k) : (openedClassSuccessorSetoid r).r 0 (Fin.last k) := by
  apply openedClassSuccessor_root_relation r hk (openedClassSuccessorSetoid r)
  intro i
  exact Relation.EqvGen.rel _ _ (OpenedClassSuccessorStep.edge i)

end EllipsoidFitting.Graph.FinitePartitionCycles

end

/-! ## `opened_kernel` -/

section

/-! # The exact kernel of an opened finite partition successor

Folding the last incoming endpoint back to root zero recovers precisely the
original setoid. The split endpoints are genuinely connected by the checked
opened cycle chain; no root identification is supplied as an assumption.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.FinitePartitionCycles

def openedIndexFold {k : ℕ} (hk : 0 < k) (x : Fin (k+1)) : Fin k :=
  ⟨x.val%k,Nat.mod_lt _ hk⟩

@[simp] theorem openedIndexFold_castSucc {k : ℕ} (hk : 0 < k) (i : Fin k) :
    openedIndexFold hk i.castSucc=i := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt i.isLt

@[simp] theorem openedIndexFold_last {k : ℕ} (hk : 0 < k) :
    openedIndexFold hk (Fin.last k)=(⟨0,hk⟩ : Fin k) := by
  apply Fin.ext
  exact Nat.mod_self k

theorem openedIndexFold_surjective {k : ℕ} (hk : 0 < k) :
    Function.Surjective (openedIndexFold hk) :=
  fun i => ⟨i.castSucc,openedIndexFold_castSucc hk i⟩

@[simp] theorem openedClassSuccessor_fold {k : ℕ} (r : Setoid (Fin k))
    (hk : 0 < k) (i : Fin k) :
    openedIndexFold hk (openedClassSuccessor r i)=classSuccessor r i := by
  by_cases h : (classSuccessor r i).val=0
  · rw [openedClassSuccessor,ite_eq_left h,openedIndexFold_last]
    exact Fin.ext h.symm
  · rw [openedClassSuccessor,ite_eq_right h,openedIndexFold_castSucc]

theorem openedClassSuccessorSetoid_le_comap {k : ℕ} (r : Setoid (Fin k))
    (hk : 0 < k) :
    openedClassSuccessorSetoid r ≤ Setoid.comap (openedIndexFold hk) r := by
  apply Setoid.eqvGen_le
  intro a b h
  cases h with
  | edge i =>
    change r.r (openedIndexFold hk i.castSucc)
      (openedIndexFold hk (openedClassSuccessor r i))
    rw [openedIndexFold_castSucc,openedClassSuccessor_fold]
    exact r.symm (Quotient.exact (classSuccessor_class r i))

/-- The checked root chain lets every original successor relation lift,
including the link whose incoming endpoint was unfolded to the last index. -/
theorem openedClassSuccessor_castSucc_related {k : ℕ} (r : Setoid (Fin k))
    (hk : 0 < k) {i j : Fin k} (hij : r.r i j) :
    (openedClassSuccessorSetoid r).r i.castSucc j.castSucc := by
  let s := openedClassSuccessorSetoid r
  have hroot : s.r 0 (Fin.last k) := openedClassSuccessor_root_connected r hk
  have hσ (i : Fin k) : s.r (classSuccessor r i).castSucc i.castSucc := by
    have hstep : s.r i.castSucc (openedClassSuccessor r i) :=
      Relation.EqvGen.rel _ _ (OpenedClassSuccessorStep.edge i)
    by_cases hi : (classSuccessor r i).val=0
    · rw [openedClassSuccessor,ite_eq_left hi] at hstep
      have hz : (classSuccessor r i).castSucc=(0 : Fin (k+1)) := Fin.ext hi
      rw [hz]
      exact s.trans hroot (s.symm hstep)
    · rw [openedClassSuccessor,ite_eq_right hi] at hstep
      exact s.symm hstep
  have hle : classSuccessorSetoid r ≤ Setoid.comap (Fin.castSucc : Fin k → Fin (k+1)) s := by
    apply Setoid.eqvGen_le
    intro a b h
    subst a
    exact hσ b
  rw [classSuccessorSetoid_eq] at hle
  exact hle hij

theorem openedClassSuccessor_fold_related {k : ℕ} (r : Setoid (Fin k))
    (hk : 0 < k) (x : Fin (k+1)) :
    (openedClassSuccessorSetoid r).r x (openedIndexFold hk x).castSucc := by
  by_cases hx : x.val < k
  · have hfix : (openedIndexFold hk x).castSucc=x := by
      apply Fin.ext
      exact Nat.mod_eq_of_lt hx
    rw [hfix]
  · have hxlast : x=Fin.last k := Fin.ext (by
      change x.val=k
      have := x.isLt
      omega)
    rw [hxlast,openedIndexFold_last]
    exact (openedClassSuccessorSetoid r).symm (openedClassSuccessor_root_connected r hk)

/-- Exact opened kernel, without noncrossing or leading-deficit premises. -/
theorem openedClassSuccessorSetoid_eq_comap {k : ℕ} (r : Setoid (Fin k))
    (hk : 0 < k) :
    openedClassSuccessorSetoid r=Setoid.comap (openedIndexFold hk) r := by
  apply le_antisymm (openedClassSuccessorSetoid_le_comap r hk)
  intro x y h
  exact (openedClassSuccessorSetoid r).trans (openedClassSuccessor_fold_related r hk x)
    ((openedClassSuccessorSetoid r).trans (openedClassSuccessor_castSucc_related r hk h)
      ((openedClassSuccessorSetoid r).symm (openedClassSuccessor_fold_related r hk y)))

end EllipsoidFitting.Graph.FinitePartitionCycles

end
