import graph.trace.overlap
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic
import graph.sparse

/-!
# Surjection anchors

This module collects the following parts, each in its own section:

- `cyclic_partition_join_bound`: Actual cyclic successor joins pay for their inactive edges
- `double_gap_edge_layout`: Two literal edge insertions in sorted cyclic gaps
- `surjection_anchors`: Sparse anchors for the kernel of an actual finite surjection
-/

/-! ## `cyclic_partition_join_bound` -/

section

/-! # Actual cyclic successor joins pay for their inactive edges

Every value of a finite cyclic owner map is reached from the initial value
or from the successor of an inactive edge.  This constructs a genuine
surjection and bounds the quotient of arbitrary additional identifications.
-/
open scoped Classical
namespace EllipsoidFitting.Graph.CyclicPartitionJoin
open OriginalEstimatesProof

/-- A finite owner map constant across active successor edges has no more
values than one plus the actual number of inactive edges. -/
theorem card_le_inactive_add_one_of_successor_eq {j : ℕ} {C : Type*}
    (hj : 0 < j) (owner : Fin j → C) (hsurj : Function.Surjective owner)
    (active : Finset (Fin j))
    (hstep : ∀b ∈ active,owner (nextIndex b) = owner b) :
    Nat.card C ≤ ((Finset.univ : Finset (Fin j)) \ active).card+1 := by
  classical
  cases j with
  | zero => omega
  | succ n =>
    let starts : Option {b : Fin (n+1) // b ∉ active} → C :=
      fun q => match q with
        | none => owner 0
        | some b => owner (nextIndex b.val)
    have hnext (b : Fin n) : nextIndex b.castSucc = b.succ := by
      apply Fin.ext
      change (b.val+1)%(n+1) = b.val+1
      exact Nat.mod_eq_of_lt (by omega)
    have hcover (b : Fin (n+1)) : ∃q,starts q = owner b := by
      induction b using Fin.induction with
      | zero => exact ⟨none,rfl⟩
      | succ b ih =>
        by_cases hb : b.castSucc ∈ active
        · obtain ⟨q,hq⟩ := ih
          refine ⟨q,hq.trans ?_⟩
          exact (hstep b.castSucc hb).symm.trans (congrArg owner (hnext b))
        · refine ⟨some ⟨b.castSucc,hb⟩,?_⟩
          change owner (nextIndex b.castSucc) = owner b.succ
          exact congrArg owner (hnext b)
    have hstarts : Function.Surjective starts := by
      intro c
      obtain ⟨b,rfl⟩ := hsurj c
      exact hcover b
    have hcard := Nat.card_le_card_of_surjective starts hstarts
    have hdomain : Nat.card (Option {b : Fin (n+1) // b ∉ active}) =
        ((Finset.univ : Finset (Fin (n+1))) \ active).card+1 := by
      rw [Nat.card_eq_fintype_card,Fintype.card_option,Fintype.card_subtype]
      have hf : (Finset.univ.filter (fun b : Fin (n+1) => b ∉ active)) =
          (Finset.univ : Finset (Fin (n+1))) \ active := by
        ext b
        simp
      rw [hf]
    exact hcard.trans_eq hdomain

/-- The edge relation uses the actual ordered successor incidences of the
owner map; no component relation or inverse is supplied by the caller. -/
def ownerCycleSetoid {j : ℕ} {A : Type*} (owner : Fin j → A)
    (active : Finset (Fin j)) : Setoid A :=
  Relation.EqvGen.setoid (fun a b =>
    ∃i ∈ active,a = owner i ∧ b = owner (nextIndex i))

theorem ownerCycleSetoid_step {j : ℕ} {A : Type*} (owner : Fin j → A)
    (active : Finset (Fin j)) (i : Fin j) (hi : i ∈ active) :
    (ownerCycleSetoid owner active).r (owner i) (owner (nextIndex i)) :=
  Relation.EqvGen.rel _ _ ⟨i,hi,rfl,rfl⟩

/-- Arbitrary pre-existing identifications can only reduce the number of
components left by the actual active cyclic edges. -/
theorem quotient_join_ownerCycle_card_le {j : ℕ} {A : Type*}
    (hj : 0 < j) (u : Setoid A) (owner : Fin j → A)
    (hsurj : Function.Surjective owner) (active : Finset (Fin j)) :
    Nat.card (Quotient (u ⊔ ownerCycleSetoid owner active)) ≤
      ((Finset.univ : Finset (Fin j)) \ active).card+1 := by
  let f : Fin j → Quotient (u ⊔ ownerCycleSetoid owner active) :=
    fun i => Quotient.mk _ (owner i)
  have hf : Function.Surjective f := by
    intro q
    induction q using Quotient.inductionOn with
    | h a =>
      obtain ⟨i,rfl⟩ := hsurj a
      exact ⟨i,rfl⟩
  apply card_le_inactive_add_one_of_successor_eq hj f hf active
  intro i hi
  apply Quotient.sound
  exact (le_sup_right : ownerCycleSetoid owner active ≤ u ⊔ ownerCycleSetoid owner active)
    ((ownerCycleSetoid owner active).symm (ownerCycleSetoid_step owner active i hi))

/-- Integer loss form, retaining the actual old and joined quotient counts. -/
theorem quotient_join_ownerCycle_loss_add_inactive {j : ℕ} {A : Type*}
    (hj : 0 < j) (u : Setoid A) (owner : Fin j → A)
    (hsurj : Function.Surjective owner) (active : Finset (Fin j)) :
    (Nat.card (Quotient u) : ℤ)-
        (Nat.card (Quotient (u ⊔ ownerCycleSetoid owner active)) : ℤ)+
          (((Finset.univ : Finset (Fin j)) \ active).card : ℤ) ≥
      (Nat.card (Quotient u) : ℤ)-1 := by
  have h := quotient_join_ownerCycle_card_le hj u owner hsurj active
  omega

/-- In particular, the old owner classes themselves may be the finite
carrier, without choosing representative blocks or assuming a class count. -/
theorem quotient_ownerCycle_card_le {j : ℕ} {A : Type*}
    (hj : 0 < j) (owner : Fin j → A) (hsurj : Function.Surjective owner)
    (active : Finset (Fin j)) :
    Nat.card (Quotient (ownerCycleSetoid owner active)) ≤
      ((Finset.univ : Finset (Fin j)) \ active).card+1 := by
  simpa only [bot_sup_eq] using
    quotient_join_ownerCycle_card_le hj (⊥ : Setoid A) owner hsurj active

/-- The old-class formulation of the same genuine cyclic loss budget. -/
theorem ownerCycle_loss_add_inactive {j : ℕ} {A : Type*}
    (hj : 0 < j) (owner : Fin j → A) (hsurj : Function.Surjective owner)
    (active : Finset (Fin j)) :
    (Nat.card A : ℤ)-(Nat.card (Quotient (ownerCycleSetoid owner active)) : ℤ)+
        (((Finset.univ : Finset (Fin j)) \ active).card : ℤ) ≥
      (Nat.card A : ℤ)-1 := by
  have h := quotient_ownerCycle_card_le hj owner hsurj active
  omega

end EllipsoidFitting.Graph.CyclicPartitionJoin

end

/-! ## `double_gap_edge_layout` -/

section

/-! # Two literal edge insertions in sorted cyclic gaps

The old edges retain their order. The two inserted edges occur immediately
before their designated old gaps, in the designated left/right order when
the gaps coincide. All maps and successor laws are actual Fin coordinates;
no sample relation, graph kernel or core premise occurs here.
-/

namespace EllipsoidFitting.Graph.FiniteDoubleGap
open OriginalEstimatesProof

structure Layout (k : ℕ) where
  leftGap : Fin k
  rightGap : Fin k
  ordered : leftGap≤ rightGap

def oldValue {k : ℕ} (L : Layout k) (i : ℕ) : ℕ :=
  if i< L.leftGap.val then i else if i< L.rightGap.val then i+1 else i+2

def old {k : ℕ} (L : Layout k) (i : Fin k) : Fin (k+2) :=
  ⟨oldValue L i.val,by
    have hi:=i.isLt
    unfold oldValue
    split_ifs <;> omega⟩

def left {k : ℕ} (L : Layout k) : Fin (k+2) :=
  ⟨L.leftGap.val,by have hh:=L.leftGap.isLt;omega⟩

def right {k : ℕ} (L : Layout k) : Fin (k+2) :=
  ⟨L.rightGap.val+1,by have hh:=L.rightGap.isLt;omega⟩

@[simp] theorem old_val {k : ℕ} (L : Layout k) (i : Fin k) :
    (old L i).val=oldValue L i.val := rfl
@[simp] theorem left_val {k : ℕ} (L : Layout k) : (left L).val=L.leftGap.val := rfl
@[simp] theorem right_val {k : ℕ} (L : Layout k) : (right L).val=L.rightGap.val+1 := rfl

theorem old_strictMono {k : ℕ} (L : Layout k) : StrictMono (old L) := by
  intro i j hij
  change oldValue L i.val< oldValue L j.val
  have hij' : i.val< j.val := hij
  unfold oldValue
  split_ifs <;> omega

theorem old_ne_left {k : ℕ} (L : Layout k) (i : Fin k) : old L i≠left L := by
  intro h
  have hv := congrArg (fun z : Fin (k+2) => z.val) h
  change oldValue L i.val=L.leftGap.val at hv
  unfold oldValue at hv
  split_ifs at hv <;> omega

theorem old_ne_right {k : ℕ} (L : Layout k) (i : Fin k) : old L i≠right L := by
  intro h
  have hv := congrArg (fun z : Fin (k+2) => z.val) h
  change oldValue L i.val=L.rightGap.val+1 at hv
  have hs : L.leftGap.val≤ L.rightGap.val := L.ordered
  unfold oldValue at hv
  split_ifs at hv <;> omega

theorem left_ne_right {k : ℕ} (L : Layout k) : left L≠right L := by
  intro h
  have hv := congrArg (fun z : Fin (k+2) => z.val) h
  change L.leftGap.val=L.rightGap.val+1 at hv
  have hs : L.leftGap.val≤ L.rightGap.val := L.ordered
  omega

def edge {k : ℕ} (L : Layout k) : Fin k⊕Fin 2→ Fin (k+2)
  | .inl i => old L i
  | .inr j => if j=0 then left L else right L

theorem edge_injective {k : ℕ} (L : Layout k) : Function.Injective (edge L) := by
  intro x y h
  cases x with
  | inl i =>
    cases y with
    | inl j => exact congrArg Sum.inl ((old_strictMono L).injective h)
    | inr j =>
      fin_cases j
      · exact False.elim (old_ne_left L i h)
      · exact False.elim (old_ne_right L i h)
  | inr i =>
    cases y with
    | inl j =>
      fin_cases i
      · exact False.elim (old_ne_left L j h.symm)
      · exact False.elim (old_ne_right L j h.symm)
    | inr j =>
      fin_cases i <;> fin_cases j
      · rfl
      · exact False.elim (left_ne_right L h)
      · exact False.elim (left_ne_right L h.symm)
      · rfl

noncomputable def edgeEquiv {k : ℕ} (L : Layout k) : Fin k⊕Fin 2≃Fin (k+2) :=
  Equiv.ofBijective (edge L) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨edge_injective L,by simp⟩)

@[simp] theorem edgeEquiv_old {k : ℕ} (L : Layout k) (i : Fin k) :
    edgeEquiv L (.inl i)=old L i := rfl
@[simp] theorem edgeEquiv_left {k : ℕ} (L : Layout k) :
    edgeEquiv L (.inr (0 : Fin 2))=left L := rfl
@[simp] theorem edgeEquiv_right {k : ℕ} (L : Layout k) :
    edgeEquiv L (.inr (1 : Fin 2))=right L := rfl

/-- In an equal gap the left insertion is followed by the right insertion. -/
theorem next_left {k : ℕ} (L : Layout k) :
    nextIndex (left L)=if L.leftGap=L.rightGap then right L else old L L.leftGap := by
  have h0:=L.leftGap.isLt
  have h1:=L.rightGap.isLt
  have hs : L.leftGap.val≤ L.rightGap.val := L.ordered
  by_cases he : L.leftGap=L.rightGap
  · rw [ite_eq_left he]
    apply Fin.ext
    change (L.leftGap.val+1)%(k+2)=L.rightGap.val+1
    rw [Nat.mod_eq_of_lt (by omega)]
    exact congrArg (fun z : Fin k => z.val+1) he
  · rw [ite_eq_right he]
    have hlt : L.leftGap.val< L.rightGap.val := by
      have hn : L.leftGap.val≠L.rightGap.val := fun h => he (Fin.ext h)
      omega
    apply Fin.ext
    change (L.leftGap.val+1)%(k+2)=oldValue L L.leftGap.val
    rw [Nat.mod_eq_of_lt (by omega)]
    simp [oldValue,hlt]

theorem next_right {k : ℕ} (L : Layout k) : nextIndex (right L)=old L L.rightGap := by
  have h1:=L.rightGap.isLt
  have hs : L.leftGap.val≤ L.rightGap.val := L.ordered
  apply Fin.ext
  change (L.rightGap.val+1+1)%(k+2)=oldValue L L.rightGap.val
  rw [Nat.mod_eq_of_lt (by omega)]
  simp [oldValue,show ¬L.rightGap.val< L.leftGap.val by omega]

private theorem next_old_value {k : ℕ} (L : Layout k) (i : Fin k) :
    (oldValue L i.val+1)%(k+2)=
      if (i.val+1)%k=L.leftGap.val then L.leftGap.val else
        if (i.val+1)%k=L.rightGap.val then L.rightGap.val+1 else oldValue L ((i.val+1)%k) := by
  have hi:=i.isLt
  have h0:=L.leftGap.isLt
  have h1:=L.rightGap.isLt
  have hs : L.leftGap.val≤ L.rightGap.val := L.ordered
  by_cases hwrap : i.val+1=k
  · have hOld : oldValue L i.val=i.val+2 := by simp [oldValue,show ¬i.val< L.leftGap.val by omega,
      show ¬i.val< L.rightGap.val by omega]
    rw [hOld,hwrap,Nat.mod_self]
    have hnew : i.val+2+1=k+2 := by omega
    rw [hnew,Nat.mod_self]
    unfold oldValue
    split_ifs <;> omega
  · have hir : i.val+1< k := by omega
    have hbound : oldValue L i.val+1< k+2 := by unfold oldValue;split_ifs <;> omega
    rw [Nat.mod_eq_of_lt hir,Nat.mod_eq_of_lt hbound]
    unfold oldValue
    split_ifs <;> omega

/-- Every old successor is redirected to the first inserted edge at its
gap. The cyclic last-to-zero transition is included. -/
theorem next_old {k : ℕ} (L : Layout k) (i : Fin k) :
    nextIndex (old L i)=if nextIndex i=L.leftGap then left L else
      if nextIndex i=L.rightGap then right L else old L (nextIndex i) := by
  have hv := next_old_value L i
  split_ifs with h0 h1
  · apply Fin.ext
    change (oldValue L i.val+1)%(k+2)=L.leftGap.val
    have hh0 : (i.val+1)%k=L.leftGap.val := congrArg (fun z : Fin k => z.val) h0
    rw [ite_eq_left hh0] at hv
    exact hv
  · apply Fin.ext
    change (oldValue L i.val+1)%(k+2)=L.rightGap.val+1
    have hh0 : (i.val+1)%k≠L.leftGap.val := fun h => h0 (Fin.ext h)
    have hh1 : (i.val+1)%k=L.rightGap.val := congrArg (fun z : Fin k => z.val) h1
    rw [ite_eq_right hh0,ite_eq_left hh1] at hv
    exact hv
  · apply Fin.ext
    change (oldValue L i.val+1)%(k+2)=oldValue L ((i.val+1)%k)
    have hh0 : (i.val+1)%k≠L.leftGap.val := fun h => h0 (Fin.ext h)
    have hh1 : (i.val+1)%k≠L.rightGap.val := fun h => h1 (Fin.ext h)
    rw [ite_eq_right hh0,ite_eq_right hh1] at hv
    exact hv

end EllipsoidFitting.Graph.FiniteDoubleGap

end

/-! ## `surjection_anchors` -/

section

/-!
# Sparse anchors for the kernel of an actual finite surjection

One chosen preimage is retained in each target fiber. Every other source has
one stored pointer to that anchor; the support size is exactly the loss in
class count. Looking up a missing pointer returns the source itself, so the
record recovers the entire kernel relation. Supports and pointers are counted
together, rather than as independent relation rows.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.ExcessAnchors

noncomputable def anchor {α β : Type*} (f : α → β) (hf : Function.Surjective f)
    (a : α) : α := Function.surjInv hf (f a)

theorem project_anchor {α β : Type*} (f : α → β) (hf : Function.Surjective f)
    (a : α) : f (anchor f hf a)=f a := Function.rightInverse_surjInv hf (f a)

theorem anchor_eq_iff {α β : Type*} (f : α → β) (hf : Function.Surjective f)
    (a b : α) : anchor f hf a=anchor f hf b ↔ f a=f b := by
  constructor
  · intro h
    exact (project_anchor f hf a).symm.trans ((congrArg f h).trans (project_anchor f hf b))
  · intro h
    exact congrArg (Function.surjInv hf) h

/-- Fixed anchors are exactly one representative of every target fiber. -/
noncomputable def fixedAnchorEquiv {α β : Type*} (f : α → β)
    (hf : Function.Surjective f) : {a : α // anchor f hf a=a} ≃ β where
  toFun a := f a.val
  invFun b := ⟨Function.surjInv hf b,by
    change Function.surjInv hf (f (Function.surjInv hf b))=Function.surjInv hf b
    rw [Function.rightInverse_surjInv hf b]⟩
  left_inv a := Subtype.ext a.property
  right_inv b := Function.rightInverse_surjInv hf b

noncomputable def support {α β : Type*} [Fintype α] (f : α → β)
    (hf : Function.Surjective f) : Finset α :=
  Finset.univ.filter (fun a => anchor f hf a≠a)

/-- There is one pointer for every source class beyond the number of targets. -/
theorem support_card {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β) (hf : Function.Surjective f) :
    (support f hf).card=Nat.card α-Nat.card β := by
  have hfixed : (Finset.univ.filter (fun a : α => anchor f hf a=a)).card=Nat.card β := by
    rw [← Fintype.card_subtype (fun a : α => anchor f hf a=a)]
    simpa only [Nat.card_eq_fintype_card] using Fintype.card_congr (fixedAnchorEquiv f hf)
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset α)) (fun a => anchor f hf a=a)
  change (Finset.univ.filter (fun a : α => anchor f hf a=a)).card+
    (support f hf).card=Fintype.card α at hsplit
  rw [hfixed] at hsplit
  rw [Nat.card_eq_fintype_card (α := α)]
  omega

/-- One sparse support and its anchor values, with no duplicate support field. -/
noncomputable def record {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β) (hf : Function.Surjective f) (r : ℕ)
    (hsize : Nat.card α-Nat.card β ≤ r) : SparseAnchorRecord α r :=
  ⟨⟨support f hf,(support_card f hf).le.trans hsize⟩,fun a => anchor f hf a.val⟩

/-- Nonrecorded sources are precisely the representatives and point to themselves. -/
noncomputable def lookup {α : Type*} {r : ℕ} (R : SparseAnchorRecord α r) (a : α) : α :=
  if h : a ∈ R.1.val then R.2 ⟨a,h⟩ else a

theorem lookup_record {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β) (hf : Function.Surjective f) (r : ℕ)
    (hsize : Nat.card α-Nat.card β ≤ r) (a : α) :
    lookup (record f hf r hsize) a=anchor f hf a := by
  change (if h : a ∈ support f hf then anchor f hf a else a)=anchor f hf a
  split_ifs with ha
  · rfl
  · by_cases he : anchor f hf a=a
    · exact he.symm
    · exact False.elim (ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩))

theorem lookup_record_eq_iff {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β) (hf : Function.Surjective f) (r : ℕ)
    (hsize : Nat.card α-Nat.card β ≤ r) (a b : α) :
    lookup (record f hf r hsize) a=lookup (record f hf r hsize) b ↔ f a=f b := by
  rw [lookup_record,lookup_record,anchor_eq_iff]

/-- A single finite sparse alphabet has polynomial degree at most three per
lost class, after absorbing its support-size stratum into the same pool. -/
theorem sparseAnchorRecord_natCard_le_pool (α : Type*) [Fintype α]
    (r N : ℕ) (hN : Nat.card α ≤ N) :
    Nat.card (SparseAnchorRecord α r) ≤ (max 2 N)^(3*r) := by
  let B := max 2 N
  have hB : 2 ≤ B := le_max_left _ _
  have hbase : max 1 (Nat.card α) ≤ B := by
    apply max_le
    · omega
    · exact hN.trans (le_max_right _ _)
  have hsucc : r+1 ≤ B^r := by
    have htwo := Nat.lt_two_pow_self (n := r)
    have hpow := Nat.pow_le_pow_left hB r
    omega
  calc
    _ ≤ (r+1)*(max 1 (Nat.card α))^(2*r) := sparseAnchorRecord_natCard_le α r
    _ ≤ B^r*B^(2*r) := Nat.mul_le_mul hsucc (Nat.pow_le_pow_left hbase _)
    _ = B^(3*r) := by rw [← pow_add]; congr 1; omega

end EllipsoidFitting.Graph.OriginalEstimatesProof.ExcessAnchors

end
