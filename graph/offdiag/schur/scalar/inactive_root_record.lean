import graph.offdiag.schur.mixed.scalar_excess_charges
import graph.offdiag.schur.mixed.copy_connectivity
import graph.offdiag.schur.mixed.row_join_euler
import graph.two.slot_row_mate_recovery
import Mathlib.Data.Fintype.Perm

/-!
# Inactive root record

This module collects the following parts, each in its own section:

- `source_exceptional_mask`
- `inactive_root_record`
-/

/-! ## `source_exceptional_mask` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.ScalarSourceRecord
open InitialWrapHermite HorizontalSpaceSupport MatchingEdges
variable {I : Type} [Fintype I]

abbrev Slot (τ : I  →  FramedShape) (l : I  →  ℕ) (s : I  →  Fin 2) :=
  GlobalSlots (sectorDegree τ l s)

noncomputable def rowFiberCard (τ : I  →  FramedShape) (l : I  →  ℕ) (s : I  →  Fin 2)
    (P : RawPairing τ l s) (r : Row τ l) : ℕ :=
  Nat.card {a : Row τ l //Quotient.mk (rowSetoid τ l s P) a=Quotient.mk _ r}

noncomputable def circleFiberCard (τ : I  →  FramedShape) (l : I  →  ℕ) (s : I  →  Fin 2)
    (P : RawPairing τ l s) (c : Circle τ l) : ℕ :=
  Nat.card {a : Circle τ l //Quotient.mk (circleSetoid τ l s P) a=Quotient.mk _ c}

/-- Actual occupied-slot witnesses only. An empty inactive ghost circle
has no slot with which to trigger the final disjunct. -/
noncomputable def ExceptionalAt (τ : I  →  FramedShape) (l : I  →  ℕ) (s : I  →  Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l s) (r : Row τ l) : Prop :=
  rowFiberCard τ l s P r ≠ 2 ∨
    (∃z : Slot τ l s,factorRow τ l z.1=r ∧ factorRow τ l (P.val z).1=r) ∨
    ∃z : Slot τ l s,factorRow τ l z.1=r ∧
      (z∈largePairSlots (rawSlotMatching τ l s P) (mixedAngularMatching τ l s hshape) ∨
        circleFiberCard τ l s P (factorCircle τ l z.1) ≠ 2)

/-- The same original row quotient saturates the computed mask. -/
noncomputable def exceptionalRows (τ : I  →  FramedShape) (l : I  →  ℕ) (s : I  →  Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l s) : Finset (Row τ l) :=
  Finset.univ.filter (fun r => ∃a : Row τ l,
    Quotient.mk (rowSetoid τ l s P) a=Quotient.mk _ r ∧ ExceptionalAt τ l s hshape P a)

theorem exceptionalAt_mem (τ : I  →  FramedShape) (l : I  →  ℕ) (s : I  →  Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l s) (r : Row τ l)
    (h : ExceptionalAt τ l s hshape P r) : r∈exceptionalRows τ l s hshape P :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,r,rfl,h⟩

theorem exceptionalRows_same_class (τ : I  →  FramedShape) (l : I  →  ℕ) (s : I  →  Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l s) (a b : Row τ l)
    (h : Quotient.mk (rowSetoid τ l s P) a=Quotient.mk _ b) :
    a∈exceptionalRows τ l s hshape P  ↔  b∈exceptionalRows τ l s hshape P := by
  constructor
  · intro ha
    obtain ⟨_,c,hc,he⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,c,hc.trans h,he⟩
  · intro hb
    obtain ⟨_,c,hc,he⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,c,hc.trans h.symm,he⟩

theorem outside_exceptional_row_two (τ : I  →  FramedShape) (l : I  →  ℕ) (s : I  →  Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l s) (r : Row τ l)
    (hr : r∉exceptionalRows τ l s hshape P) : rowFiberCard τ l s P r=2 := by
  by_contra h
  exact hr (exceptionalAt_mem τ l s hshape P r (Or.inl h))

theorem outside_exceptional_no_return (τ : I  →  FramedShape) (l : I  →  ℕ) (s : I  →  Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l s) (r : Row τ l)
    (hr : r∉exceptionalRows τ l s hshape P) (z : Slot τ l s) (hz : factorRow τ l z.1=r) :
    factorRow τ l (P.val z).1 ≠ r := by
  intro h
  exact hr (exceptionalAt_mem τ l s hshape P r (Or.inr (Or.inl ⟨z,hz,h⟩)))

/-- Saturation supplies no-return on EVERY row of the class, not just
on the original output row. This stronger fact is needed below. -/
theorem outside_exceptional_class_no_return
    (τ : I  →  FramedShape) (l : I  →  ℕ) (s : I  →  Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l s) (r a : Row τ l)
    (hr : r∉exceptionalRows τ l s hshape P)
    (ha : Quotient.mk (rowSetoid τ l s P) a=Quotient.mk _ r)
    (z : Slot τ l s) (hz : factorRow τ l z.1=a) : factorRow τ l (P.val z).1 ≠ a := by
  apply outside_exceptional_no_return τ l s hshape P a _ z hz
  intro h
  exact hr ((exceptionalRows_same_class τ l s hshape P a r ha).mp h)

theorem outside_exceptional_not_large (τ : I  →  FramedShape) (l : I  →  ℕ) (s : I  →  Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l s) (r : Row τ l)
    (hr : r∉exceptionalRows τ l s hshape P) (z : Slot τ l s) (hz : factorRow τ l z.1=r) :
    z∉largePairSlots (rawSlotMatching τ l s P) (mixedAngularMatching τ l s hshape) := by
  intro h
  exact hr (exceptionalAt_mem τ l s hshape P r (Or.inr (Or.inr ⟨z,hz,Or.inl h⟩)))

theorem outside_exceptional_circle_two (τ : I  →  FramedShape) (l : I  →  ℕ) (s : I  →  Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l s) (r : Row τ l)
    (hr : r∉exceptionalRows τ l s hshape P) (z : Slot τ l s) (hz : factorRow τ l z.1=r) :
    circleFiberCard τ l s P (factorCircle τ l z.1)=2 := by
  by_contra h
  exact hr (exceptionalAt_mem τ l s hshape P r (Or.inr (Or.inr ⟨z,hz,Or.inr h⟩)))

omit [Fintype I] in
/-- Empty inactive circles contribute no actual input slots. -/
theorem inactive_circle_slots_card_zero (τ : I  →  FramedShape) (l : I  →  ℕ) (s : I  →  Fin 2)
    (b : I) (hb : s b ≠ 0) :
    Nat.card {z : Slot τ l s //factorCircle τ l z.1=Sum.inr (Sum.inr b)}=0 := by
  apply Nat.card_eq_zero.mpr
  exact Or.inl ⟨fun z => inactiveOutputCircle_not_mem_range τ l s b hb ⟨z.val,z.property⟩⟩

/-- In an actual R2 class, all root-row mates enter the identical partner
row. No numerical-label or reader premise is used. -/
theorem outside_exceptional_whole_row
    (τ : I  →  FramedShape) (l : I  →  ℕ) (s : I  →  Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l s) (r : Row τ l)
    (hr : r∉exceptionalRows τ l s hshape P) (z w : Slot τ l s)
    (hz : factorRow τ l z.1=r) (hw : factorRow τ l w.1=r) :
    factorRow τ l (P.val z).1=factorRow τ l (P.val w).1 := by
  let K := rowSetoid τ l s P
  let V := {a : Row τ l //Quotient.mk K a=Quotient.mk K r}
  let a0 : V := ⟨r,rfl⟩
  let a1 : V := ⟨factorRow τ l (P.val z).1,
    (Quotient.sound (rowSetoid_mate τ l s P z)).trans (congrArg (Quotient.mk K) hz)⟩
  let a2 : V := ⟨factorRow τ l (P.val w).1,
    (Quotient.sound (rowSetoid_mate τ l s P w)).trans (congrArg (Quotient.mk K) hw)⟩
  have hn1 : a1 ≠ a0 := fun h => outside_exceptional_no_return τ l s hshape P r hr z hz
    (congrArg Subtype.val h)
  have hn2 : a2 ≠ a0 := fun h => outside_exceptional_no_return τ l s hshape P r hr w hw
    (congrArg Subtype.val h)
  have hcard : Nat.card V=2 := outside_exceptional_row_two τ l s hshape P r hr
  obtain ⟨a,ha,hu⟩ := (Nat.card_eq_two_iff' a0).mp hcard
  exact congrArg Subtype.val ((hu a1 hn1).trans (hu a2 hn2).symm)

theorem outside_exceptional_mate_back
    (τ : I  →  FramedShape) (l : I  →  ℕ) (s : I  →  Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l s) (r a : Row τ l)
    (hr : r∉exceptionalRows τ l s hshape P)
    (ha : Quotient.mk (rowSetoid τ l s P) a=Quotient.mk _ r) (har : a ≠ r)
    (z : Slot τ l s) (hz : factorRow τ l z.1=a) : factorRow τ l (P.val z).1=r := by
  let K := rowSetoid τ l s P
  let V := {b : Row τ l //Quotient.mk K b=Quotient.mk K r}
  let vr : V := ⟨r,rfl⟩
  let va : V := ⟨a,ha⟩
  let vp : V := ⟨factorRow τ l (P.val z).1,
    (Quotient.sound (rowSetoid_mate τ l s P z)).trans ((congrArg (Quotient.mk K) hz).trans ha)⟩
  have hrv : vr ≠ va := fun h => har (congrArg Subtype.val h).symm
  have hpv : vp ≠ va := fun h => outside_exceptional_class_no_return
    τ l s hshape P r a hr ha z hz (congrArg Subtype.val h)
  have hcard : Nat.card V=2 := outside_exceptional_row_two τ l s hshape P r hr
  obtain ⟨a,ha,hu⟩ := (Nat.card_eq_two_iff' va).mp hcard
  exact congrArg Subtype.val ((hu vp hpv).trans (hu vr hrv).symm)

/-- The actual sparse mate view is defined only on this computed mask. -/
noncomputable def exceptionalMate (τ : I  →  FramedShape) (l : I  →  ℕ) (s : I  →  Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l s) :
    Slot τ l s  →  Option (Slot τ l s) :=
  fun z => if factorRow τ l z.1∈exceptionalRows τ l s hshape P then some (P.val z) else none

/-- Actual mixed rows have two or four slots; ghost coordinates add none. -/
theorem mixedRowSlots_card_le_four (τ : I  →  FramedShape) (l : I  →  ℕ)
    (s : I  →  Fin 2) (hshape : ∀b,ProperHorizontalShape (τ b)) (r : Row τ l) :
    Nat.card (RowSlots τ l s r)  ≤  4 := by
  classical
  by_cases h : ∃b : I,s b  ≠  0 ∧ r=(.inr ⟨b,0⟩ : Row τ l)
  · obtain ⟨b,hb,hr⟩ := h
    rw [hr,inactiveOutputRowSlots_card τ l s b hb]
    omega
  · have hn : ∀b,s b  ≠  0  →  r  ≠  (.inr ⟨b,0⟩ : Row τ l) := by
      intro b hb he
      exact h ⟨b,hb,he⟩
    exact (mixedRowSlots_card_of_not_inactive_output τ l s hshape r hn).le

abbrev RowSupportedSlots (τ : I  →  FramedShape) (l : I  →  ℕ) (s : I  →  Fin 2)
    (E : Finset (Row τ l)) := {z : Slot τ l s //factorRow τ l z.1 ∈ E}

noncomputable def rowSupportedSlotsEquiv (τ : I  →  FramedShape) (l : I  →  ℕ)
    (s : I  →  Fin 2) (E : Finset (Row τ l)) :
    RowSupportedSlots τ l s E ≃ (Σr : E,RowSlots τ l s r.val) where
  toFun z := ⟨⟨factorRow τ l z.val.1,z.property⟩,⟨z.val,rfl⟩⟩
  invFun z := ⟨z.2.val,z.2.property.symm ▸ z.1.property⟩
  left_inv z := Subtype.ext rfl
  right_inv z := by
    rcases z with ⟨⟨r,hr⟩,⟨z,hz⟩⟩
    dsimp only at hz
    subst r
    rfl

theorem rowSupportedSlots_card_le (τ : I  →  FramedShape) (l : I  →  ℕ)
    (s : I  →  Fin 2) (hshape : ∀b,ProperHorizontalShape (τ b)) (E : Finset (Row τ l)) :
    Nat.card (RowSupportedSlots τ l s E)  ≤  4*E.card := by
  rw [Nat.card_congr (rowSupportedSlotsEquiv τ l s E),Nat.card_sigma]
  calc
    _  ≤  ∑r : E,4 := Finset.sum_le_sum (fun r _ => mixedRowSlots_card_le_four τ l s hshape r.val)
    _ = 4*E.card := by simp [Nat.mul_comm]

/-- Sparse support stores one actual mate at each actual input slot in E.
There are no unconstrained options away from the computed support. -/
abbrev RowSupportedMate (τ : I  →  FramedShape) (l : I  →  ℕ) (s : I  →  Fin 2)
    (E : Finset (Row τ l)) :=
  {f : Slot τ l s  →  Option (Slot τ l s) //
    (∀z,factorRow τ l z.1 ∉ E  →  f z=none) ∧
      ∀z,factorRow τ l z.1 ∈ E  →  ∃w,f z=some w}

noncomputable def rowSupportedMateRestriction (τ : I  →  FramedShape) (l : I  →  ℕ)
    (s : I  →  Fin 2) (E : Finset (Row τ l)) (f : RowSupportedMate τ l s E) :
    RowSupportedSlots τ l s E  →  Slot τ l s :=
  fun z => Classical.choose (f.property.2 z.val z.property)

omit [Fintype I] in
theorem rowSupportedMateRestriction_injective (τ : I  →  FramedShape) (l : I  →  ℕ)
    (s : I  →  Fin 2) (E : Finset (Row τ l)) :
    Function.Injective (rowSupportedMateRestriction τ l s E) := by
  intro f g h
  apply Subtype.ext
  funext z
  by_cases hz : factorRow τ l z.1 ∈ E
  · let a : RowSupportedSlots τ l s E := ⟨z,hz⟩
    have hf : f.val z=some (rowSupportedMateRestriction τ l s E f a) :=
      Classical.choose_spec (f.property.2 z hz)
    have hg : g.val z=some (rowSupportedMateRestriction τ l s E g a) :=
      Classical.choose_spec (g.property.2 z hz)
    exact hf.trans ((congrArg some (congrFun h a)).trans hg.symm)
  · exact (f.property.1 z hz).trans (g.property.1 z hz).symm

theorem rowSupportedMate_card_le (τ : I  →  FramedShape) (l : I  →  ℕ)
    (s : I  →  Fin 2) (E : Finset (Row τ l)) :
    Nat.card (RowSupportedMate τ l s E)  ≤ 
      (Nat.card (Slot τ l s))^(Nat.card (RowSupportedSlots τ l s E)) := by
  simpa only [Nat.card_fun] using Nat.card_le_card_of_injective
    (rowSupportedMateRestriction τ l s E) (rowSupportedMateRestriction_injective τ l s E)

/-- This is the computed original matching's genuine sparse view. -/
noncomputable def exceptionalSupportedMate (τ : I  →  FramedShape) (l : I  →  ℕ)
    (s : I  →  Fin 2) (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l s) :
    RowSupportedMate τ l s (exceptionalRows τ l s hshape P) :=
  ⟨exceptionalMate τ l s hshape P,by
    constructor
    · intro z hz
      simp only [exceptionalMate,ite_eq_right hz]
    · intro z hz
      exact ⟨P.val z,by simp only [exceptionalMate,ite_eq_left hz]⟩⟩

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.ScalarSourceRecord

end

/-! ## `inactive_root_record` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.ScalarSourceRecord
open InitialWrapHermite HorizontalSpaceSupport
variable {I : Type} [Fintype I]

/-- The inactive output row has exactly its two original H1 ports. -/
noncomputable def inactiveOutputSlotsEquiv (τ : I  →  FramedShape) (l : I  →  ℕ)
    (s : I  →  Fin 2) (b : I) (hb : s b  ≠  0) :
    Fin 2 ≃ RowSlots τ l s (.inr ⟨b,0⟩) :=
  Equiv.ofBijective
    (fun u => ⟨mixedOutputNeighborSlot τ l s b u,outputNeighborFactor_row τ l b u⟩) (by
    constructor
    · intro u v h
      exact outputNeighborFactor_injective τ l b
        (congrArg (fun z : RowSlots τ l s (.inr ⟨b,0⟩) => z.val.1) h)
    · intro z
      obtain ⟨u,hu⟩ := inactiveOutputNeighborSlot_covers τ l s b hb z.val z.property
      exact ⟨u,Subtype.ext hu⟩)

omit [Fintype I] in
theorem inactiveOutputSlotsEquiv_val (τ : I  →  FramedShape) (l : I  →  ℕ)
    (s : I  →  Fin 2) (b : I) (hb : s b  ≠  0) (u : Fin 2) :
    (inactiveOutputSlotsEquiv τ l s b hb u).val=mixedOutputNeighborSlot τ l s b u := rfl

/-- The actual two-slot row maps bijectively to its actual partner row.
The whole-class no-return fact is what prevents a quartic receiver with
two extra self-returning slots. -/
private noncomputable def inactiveReceiverSlotsEquiv
    (τ : I  →  FramedShape) (l : I  →  ℕ) (s : I  →  Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l s)
    (b : I) (hr : (.inr ⟨b,0⟩ : Row τ l) ∉ exceptionalRows τ l s hshape P) :
    RowSlots τ l s (.inr ⟨b,0⟩) ≃
      RowSlots τ l s (factorRow τ l (P.val (mixedOutputNeighborSlot τ l s b 0)).1) := by
  let r : Row τ l := .inr ⟨b,0⟩
  let z0 := mixedOutputNeighborSlot τ l s b 0
  let a := factorRow τ l (P.val z0).1
  have hz0 : factorRow τ l z0.1=r := outputNeighborFactor_row τ l b 0
  have ha : Quotient.mk (rowSetoid τ l s P) a=Quotient.mk _ r :=
    (Quotient.sound (rowSetoid_mate τ l s P z0)).trans
      (congrArg (Quotient.mk (rowSetoid τ l s P)) hz0)
  have har : a  ≠  r := outside_exceptional_no_return τ l s hshape P r hr z0 hz0
  have hf (z : RowSlots τ l s r) : factorRow τ l (P.val z.val).1=a :=
    outside_exceptional_whole_row τ l s hshape P r hr z.val z0 z.property hz0
  have hg (z : RowSlots τ l s a) : factorRow τ l (P.val z.val).1=r :=
    outside_exceptional_mate_back τ l s hshape P r a hr ha har z.val z.property
  exact {
    toFun := fun z => ⟨P.val z.val,hf z⟩
    invFun := fun z => ⟨P.val z.val,hg z⟩
    left_inv := fun z => Subtype.ext (P.property.1 z.val)
    right_inv := fun z => Subtype.ext (P.property.1 z.val) }

/-- Complete literal two-port recovery from one receiver-copy and one
permutation. Every premise is an actual sector/mask property. -/
theorem inactive_output_record_covered
    (τ : I  →  FramedShape) (l : I  →  ℕ) (s : I  →  Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l s)
    (b : I) (hb : s b  ≠  0)
    (hr : (.inr ⟨b,0⟩ : Row τ l) ∉ exceptionalRows τ l s hshape P) :
    ∃c : I,s c  ≠  0 ∧ c  ≠  b ∧ ∃π : Equiv.Perm (Fin 2),
      ∀u,P.val (mixedOutputNeighborSlot τ l s b u)=mixedOutputNeighborSlot τ l s c (π u) := by
  classical
  let r : Row τ l := .inr ⟨b,0⟩
  let z0 := mixedOutputNeighborSlot τ l s b 0
  let a := factorRow τ l (P.val z0).1
  let e := inactiveReceiverSlotsEquiv τ l s hshape P b hr
  have hz0 : factorRow τ l z0.1=r := outputNeighborFactor_row τ l b 0
  have har : a  ≠  r := outside_exceptional_no_return τ l s hshape P r hr z0 hz0
  have hcard : Nat.card (RowSlots τ l s a)=2 :=
    (Nat.card_congr e).symm.trans (inactiveOutputRowSlots_card τ l s b hb)
  have hc : ∃c : I,s c  ≠  0 ∧ a=(.inr ⟨c,0⟩ : Row τ l) := by
    by_contra hn
    have hnot : ∀c,s c  ≠  0  →  a  ≠  (.inr ⟨c,0⟩ : Row τ l) := by
      intro c hc he
      exact hn ⟨c,hc,he⟩
    have hfour := mixedRowSlots_card_of_not_inactive_output τ l s hshape a hnot
    omega
  obtain ⟨c,hc,hac⟩ := hc
  have hcb : c  ≠  b := by
    intro he
    subst c
    exact har hac
  let ec : RowSlots τ l s a ≃ RowSlots τ l s (.inr ⟨c,0⟩) :=
    Equiv.subtypeEquivRight (fun z => by rw [hac])
  let π : Equiv.Perm (Fin 2) := (inactiveOutputSlotsEquiv τ l s b hb).trans
    (e.trans (ec.trans (inactiveOutputSlotsEquiv τ l s c hc).symm))
  refine ⟨c,hc,hcb,π,?_⟩
  intro u
  have h := congrArg (fun z : RowSlots τ l s (.inr ⟨c,0⟩) => z.val)
    ((inactiveOutputSlotsEquiv τ l s c hc).apply_symm_apply
      (ec (e (inactiveOutputSlotsEquiv τ l s b hb u))))
  change mixedOutputNeighborSlot τ l s c (π u)=P.val (mixedOutputNeighborSlot τ l s b u) at h
  exact h.symm

abbrev InactiveRootRecordCode (I : Type) := I × Equiv.Perm (Fin 2)

def decodeInactiveRootRecord (τ : I  →  FramedShape) (l : I  →  ℕ) (s : I  →  Fin 2)
    (c : InactiveRootRecordCode I) : Fin 2  →  Slot τ l s :=
  fun u => mixedOutputNeighborSlot τ l s c.1 (c.2 u)

def inactiveOutputRootRecord (τ : I  →  FramedShape) (l : I  →  ℕ) (s : I  →  Fin 2)
    (P : RawPairing τ l s) (b : I) : Fin 2  →  Slot τ l s :=
  fun u => P.val (mixedOutputNeighborSlot τ l s b u)

/-- Only records realized by an actual matching outside the computed
saturated mask occur. This is not a whole-pairing code. -/
def RealizedInactiveOutputRecord (τ : I  →  FramedShape) (l : I  →  ℕ) (s : I  →  Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (b : I) :=
  {f : Fin 2  →  Slot τ l s // ∃P : RawPairing τ l s,s b  ≠  0 ∧
    (.inr ⟨b,0⟩ : Row τ l) ∉ exceptionalRows τ l s hshape P ∧
      inactiveOutputRootRecord τ l s P b=f}

private theorem realizedInactiveOutputRecord_has_code
    (τ : I  →  FramedShape) (l : I  →  ℕ) (s : I  →  Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (b : I)
    (f : RealizedInactiveOutputRecord τ l s hshape b) :
    ∃c : InactiveRootRecordCode I,decodeInactiveRootRecord τ l s c=f.val := by
  obtain ⟨P,hb,hr,hf⟩ := f.property
  obtain ⟨c,hc,hcb,π,hπ⟩ := inactive_output_record_covered τ l s hshape P b hb hr
  refine ⟨⟨c,π⟩,?_⟩
  funext u
  exact (hπ u).symm.trans (congrFun hf u)

noncomputable def encodeInactiveOutputRecord
    (τ : I  →  FramedShape) (l : I  →  ℕ) (s : I  →  Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (b : I)
    (f : RealizedInactiveOutputRecord τ l s hshape b) : InactiveRootRecordCode I :=
  Classical.choose (realizedInactiveOutputRecord_has_code τ l s hshape b f)

theorem decode_encodeInactiveOutputRecord
    (τ : I  →  FramedShape) (l : I  →  ℕ) (s : I  →  Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (b : I)
    (f : RealizedInactiveOutputRecord τ l s hshape b) :
    decodeInactiveRootRecord τ l s (encodeInactiveOutputRecord τ l s hshape b f)=f.val :=
  Classical.choose_spec (realizedInactiveOutputRecord_has_code τ l s hshape b f)

theorem encodeInactiveOutputRecord_injective
    (τ : I  →  FramedShape) (l : I  →  ℕ) (s : I  →  Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (b : I) :
    Function.Injective (encodeInactiveOutputRecord τ l s hshape b) := by
  intro f g h
  apply Subtype.ext
  exact (decode_encodeInactiveOutputRecord τ l s hshape b f).symm.trans
    ((congrArg (decodeInactiveRootRecord τ l s) h).trans
      (decode_encodeInactiveOutputRecord τ l s hshape b g))

omit [Fintype I] in
theorem inactiveRootRecordCode_card : Nat.card (InactiveRootRecordCode I)=2*Nat.card I := by
  rw [Nat.card_prod,Nat.card_eq_fintype_card (α:=Equiv.Perm (Fin 2)),
    Fintype.card_perm,Fintype.card_fin]
  simp only [show Nat.factorial 2=2 from rfl]
  omega

theorem realizedInactiveOutputRecord_card_le
    (τ : I  →  FramedShape) (l : I  →  ℕ) (s : I  →  Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (b : I) :
    Nat.card (RealizedInactiveOutputRecord τ l s hshape b)  ≤  2*Nat.card I := by
  exact (Nat.card_le_card_of_injective (encodeInactiveOutputRecord τ l s hshape b)
    (encodeInactiveOutputRecord_injective τ l s hshape b)).trans_eq inactiveRootRecordCode_card

/-- The actual matching supplies records only at its normal inactive rows. -/
noncomputable def normalInactiveRootView (τ : I  →  FramedShape) (l : I  →  ℕ)
    (s : I  →  Fin 2) (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l s) :
    I  →  Option (Fin 2  →  Slot τ l s) :=
  fun b => if _h : s b  ≠  0 ∧ (.inr ⟨b,0⟩ : Row τ l) ∉ exceptionalRows τ l s hshape P
    then some (inactiveOutputRootRecord τ l s P b) else none

noncomputable def normalInactiveRootCode (τ : I  →  FramedShape) (l : I  →  ℕ)
    (s : I  →  Fin 2) (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l s) :
    I  →  Option (InactiveRootRecordCode I) :=
  fun b => if h : s b  ≠  0 ∧ (.inr ⟨b,0⟩ : Row τ l) ∉ exceptionalRows τ l s hshape P
    then some (encodeInactiveOutputRecord τ l s hshape b
      ⟨inactiveOutputRootRecord τ l s P b,P,h.1,h.2,rfl⟩) else none

theorem normalInactiveRootCode_decode (τ : I  →  FramedShape) (l : I  →  ℕ)
    (s : I  →  Fin 2) (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l s) :
    (fun b => (normalInactiveRootCode τ l s hshape P b).map
      (decodeInactiveRootRecord τ l s))=normalInactiveRootView τ l s hshape P := by
  funext b
  by_cases h : s b  ≠  0 ∧ (.inr ⟨b,0⟩ : Row τ l) ∉ exceptionalRows τ l s hshape P
  · simp only [normalInactiveRootCode,normalInactiveRootView,dite_eq_left h,Option.map_some]
    exact congrArg some (decode_encodeInactiveOutputRecord τ l s hshape b
      ⟨inactiveOutputRootRecord τ l s P b,P,h.1,h.2,rfl⟩)
  · simp only [normalInactiveRootCode,normalInactiveRootView,dite_eq_right h,Option.map_none]

private noncomputable def realizedInactiveRootViewCode
    (τ : I  →  FramedShape) (l : I  →  ℕ) (s : I  →  Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b))
    (f : Set.range (normalInactiveRootView τ l s hshape)) :
    I  →  Option (InactiveRootRecordCode I) :=
  normalInactiveRootCode τ l s hshape (Classical.choose f.property)

private theorem realizedInactiveRootViewCode_decode
    (τ : I  →  FramedShape) (l : I  →  ℕ) (s : I  →  Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b))
    (f : Set.range (normalInactiveRootView τ l s hshape)) :
    (fun b => (realizedInactiveRootViewCode τ l s hshape f b).map
      (decodeInactiveRootRecord τ l s))=f.val :=
  (normalInactiveRootCode_decode τ l s hshape (Classical.choose f.property)).trans
    (Classical.choose_spec f.property)

/-- This is a count of the computed record RANGE, not of raw pairings.
There is exactly one address per original copy in the code exponent. -/
theorem normalInactiveRootView_range_card_le
    (τ : I  →  FramedShape) (l : I  →  ℕ) (s : I  →  Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) :
    Nat.card (Set.range (normalInactiveRootView τ l s hshape))  ≤ 
      (2*Nat.card I+1)^(Nat.card I) := by
  have hi : Function.Injective (realizedInactiveRootViewCode τ l s hshape) := by
    intro f g h
    apply Subtype.ext
    exact (realizedInactiveRootViewCode_decode τ l s hshape f).symm.trans
      ((congrArg (fun c b => (c b).map (decodeInactiveRootRecord τ l s)) h).trans
        (realizedInactiveRootViewCode_decode τ l s hshape g))
  have hc := Nat.card_le_card_of_injective (realizedInactiveRootViewCode τ l s hshape) hi
  have hoption : Nat.card (Option (InactiveRootRecordCode I))=2*Nat.card I+1 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_option,←Nat.card_eq_fintype_card,
      inactiveRootRecordCode_card]
  simpa only [Nat.card_fun,hoption] using hc

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.ScalarSourceRecord

end
