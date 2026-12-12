import graph.vertical.root.pair.normal.free_row_backward
import graph.wick.copy_partition
import Mathlib.Data.ZMod.Basic
import graph.vertical.root.pair.gram.normal_components
import graph.three

/-!
# Physical circle matching

This module collects the following parts, each in its own section:

- `circle_row_cut_parity`: Actual even crossings of mate-only root-pair circle classes
- `physical_circle_matching`: The actual physical-circle matching on unchanged original slots
-/

/-! ## `circle_row_cut_parity` -/

section

/-! # Actual even crossings of mate-only root-pair circle classes

The unchanged original involution pairs each true joint row/circle fiber.
All physical circles have at most two slots, including the one-slot
outer endpoints and inactive ghosts. Therefore selected-slot count one
occurs on an even number of physical circles in each generated class.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite HorizontalSpaceSupport OuterTransfer
variable {B : Type} [Fintype B]

noncomputable local instance rootPairJointIncidenceQuotientFintype {α : Type*} [Finite α]
    (r : Setoid α) : Fintype (Quotient r):=Fintype.ofFinite _

def generatedJointSlotLabel (τ : B→ FramedShape) (l : B→ℕ) (k : B→ Fin 3)
    (P : RawPairing τ k l) (z : GlobalSlots (productDegree τ k l)) :
    Quotient (generatedRowSetoid τ k l P) × Quotient (pretraceCircleSetoid τ k l P):=
  (Quotient.mk (generatedRowSetoid τ k l P) (factorRow τ l z.1),
    Quotient.mk (pretraceCircleSetoid τ k l P) (factorCircle τ l z.1))

 omit [Fintype B] in
 theorem generatedJointSlotLabel_mate (τ : B→ FramedShape) (l : B→ℕ) (k : B→ Fin 3)
    (P : RawPairing τ k l) (z : GlobalSlots (productDegree τ k l)) :
    generatedJointSlotLabel τ l k P (P.val z)=generatedJointSlotLabel τ l k P z:=by
  exact Prod.ext (Quotient.sound (generatedRowSetoid_mate τ k l P z))
    (Quotient.sound (pretraceCircleSetoid_mate τ k l P z))

abbrev GeneratedJointSlotFiber (τ : B→ FramedShape) (l : B→ℕ) (k : B→ Fin 3)
    (P : RawPairing τ k l) (R : Quotient (generatedRowSetoid τ k l P))
    (C : Quotient (pretraceCircleSetoid τ k l P)):=
  {z : GlobalSlots (productDegree τ k l) //generatedJointSlotLabel τ l k P z=(R,C)}

/-- This is original Gaussian-slot parity, with no supplied graph degree
or numerical minimum-pattern premise. -/
theorem generatedJointSlotFiber_even (τ : B→ FramedShape) (l : B→ℕ) (k : B→ Fin 3)
    (P : RawPairing τ k l) (R : Quotient (generatedRowSetoid τ k l P))
    (C : Quotient (pretraceCircleSetoid τ k l P)) :
    Even (Nat.card (GeneratedJointSlotFiber τ l k P R C)):=by
  have h:=Wick.pairing_card_even (Wick.restrictPartition
    (generatedJointSlotLabel τ l k P) P (generatedJointSlotLabel_mate τ l k P) (R,C))
  simpa only [Nat.card_eq_fintype_card] using h


noncomputable def circleRowSlotCount (τ : B→ FramedShape) (l : B→ℕ) (k : B→ Fin 3)
    (P : RawPairing τ k l) (R : Quotient (generatedRowSetoid τ k l P)) (c : PhysicalCircle τ l) : ℕ:=
  Nat.card {z : GlobalSlots (productDegree τ k l) // factorCircle τ l z.1=c ∧
    Quotient.mk (generatedRowSetoid τ k l P) (factorRow τ l z.1)=R}

 theorem circleRowSlotCount_le_two (τ : B→ FramedShape) (l : B→ℕ) (k : B→ Fin 3)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ k l)
    (R : Quotient (generatedRowSetoid τ k l P)) (c : PhysicalCircle τ l) :
    circleRowSlotCount τ l k P R c≤2:=by
  have h:=Nat.card_le_card_of_injective
    (fun z : {z : GlobalSlots (productDegree τ k l) //
      factorCircle τ l z.1=c ∧Quotient.mk (generatedRowSetoid τ k l P) (factorRow τ l z.1)=R}=>
      (⟨z.val,z.property.1⟩ : {z : GlobalSlots (productDegree τ k l) // factorCircle τ l z.1=c}))
    (by
      intro z w he
      apply Subtype.ext
      exact congrArg (fun a : {z : GlobalSlots (productDegree τ k l) //
        factorCircle τ l z.1=c}=>a.val) he)
  exact h.trans (physicalCircleSlotFiber_card_le_two τ k l hshape c)

 theorem generatedJointSlotFiber_card_eq_sum_circleRowSlotCount
    (τ : B→ FramedShape) (l : B→ℕ) (k : B→ Fin 3) (P : RawPairing τ k l)
    (R : Quotient (generatedRowSetoid τ k l P)) (C : Quotient (pretraceCircleSetoid τ k l P)) :
    Nat.card (GeneratedJointSlotFiber τ l k P R C)=
      ∑c : PhysicalCircle τ l,if Quotient.mk (pretraceCircleSetoid τ k l P) c=C then
        circleRowSlotCount τ l k P R c else 0:=by
  classical
  let A : Finset (GlobalSlots (productDegree τ k l)):=
    Finset.univ.filter (fun z=>generatedJointSlotLabel τ l k P z=(R,C))
  have hpoint (c : PhysicalCircle τ l) :
      (A.filter (fun z=>factorCircle τ l z.1=c)).card=
        if Quotient.mk (pretraceCircleSetoid τ k l P) c=C then circleRowSlotCount τ l k P R c else 0:=by
    by_cases hc : Quotient.mk (pretraceCircleSetoid τ k l P) c=C
    · rw [ite_eq_left hc]
      simp only [circleRowSlotCount,Nat.card_eq_fintype_card,Fintype.card_subtype]
      congr 1
      ext z
      simp only [A,Finset.mem_filter,Finset.mem_univ,true_and,
        generatedJointSlotLabel,Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hr,_⟩,hz⟩
        exact ⟨hz,hr⟩
      · rintro ⟨hz,hr⟩
        exact ⟨⟨hr,by rw [hz];exact hc⟩,hz⟩
    · have he : A.filter (fun z=>factorCircle τ l z.1=c)=∅:=by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro z hz
        obtain ⟨hzA,hzc⟩:=Finset.mem_filter.mp hz
        have hzC:=congrArg Prod.snd (Finset.mem_filter.mp hzA).2
        change Quotient.mk (pretraceCircleSetoid τ k l P) (factorCircle τ l z.1)=C at hzC
        exact hc ((congrArg (Quotient.mk (pretraceCircleSetoid τ k l P)) hzc).symm.trans hzC)
      rw [he,Finset.card_empty,ite_eq_right hc]
  have hs:=Finset.sum_card_fiberwise_eq_card_filter A (Finset.univ : Finset (PhysicalCircle τ l))
    (fun z=>factorCircle τ l z.1)
  simp only [Finset.mem_univ,Finset.filter_true] at hs
  have hA : Nat.card (GeneratedJointSlotFiber τ l k P R C)=A.card:=by
    simp only [Nat.card_eq_fintype_card,Fintype.card_subtype,A,GeneratedJointSlotFiber]
  rw [hA]
  simpa only [hpoint] using hs.symm

noncomputable def circleRowCutBoundary (τ : B→ FramedShape) (l : B→ℕ) (k : B→ Fin 3)
    (P : RawPairing τ k l) (R : Quotient (generatedRowSetoid τ k l P))
    (C : Quotient (pretraceCircleSetoid τ k l P)) : Finset (PhysicalCircle τ l):=
  Finset.univ.filter (fun c=>Quotient.mk (pretraceCircleSetoid τ k l P) c=C ∧
    circleRowSlotCount τ l k P R c=1)

 theorem circleRowCutBoundary_even (τ : B→ FramedShape) (l : B→ℕ) (k : B→ Fin 3)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ k l)
    (R : Quotient (generatedRowSetoid τ k l P))
    (C : Quotient (pretraceCircleSetoid τ k l P)) :
    Even (circleRowCutBoundary τ l k P R C).card:=by
  classical
  have hcast (c : PhysicalCircle τ l) :
      (circleRowSlotCount τ l k P R c : ZMod 2)=
        if circleRowSlotCount τ l k P R c=1 then 1 else 0:=by
    have h:=circleRowSlotCount_le_two τ l k hshape P R c
    have hc : circleRowSlotCount τ l k P R c=0 ∨
        circleRowSlotCount τ l k P R c=1 ∨
        circleRowSlotCount τ l k P R c=2:=by omega
    rcases hc with h | h | h
    · simp only [h,Nat.cast_zero,show (0 : ℕ)≠1 by decide,ite_false]
    · simp only [h,Nat.cast_one,ite_true]
    · simp only [h,Nat.cast_ofNat,show (2 : ℕ)≠1 by decide,ite_false]
      exact ZMod.natCast_self 2
  have he:=ZMod.natCast_eq_zero_iff_even.mpr (generatedJointSlotFiber_even τ l k P R C)
  rw [generatedJointSlotFiber_card_eq_sum_circleRowSlotCount] at he
  have hid : ((circleRowCutBoundary τ l k P R C).card : ZMod 2)=
      ((∑c : PhysicalCircle τ l,if Quotient.mk (pretraceCircleSetoid τ k l P) c=C then
        circleRowSlotCount τ l k P R c else 0 : ℕ) : ZMod 2):=by
    simp only [circleRowCutBoundary,Finset.card_filter,Nat.cast_sum,Nat.cast_ite,
      Nat.cast_one,Nat.cast_zero,hcast]
    apply Finset.sum_congr rfl
    intro c _
    by_cases hc : Quotient.mk (pretraceCircleSetoid τ k l P) c=C <;>
      simp only [hc,true_and,false_and,ite_true,ite_false]
  exact ZMod.natCast_eq_zero_iff_even.mp (hid.trans he)

 theorem circleRowCutBoundary_has_other (τ : B→ FramedShape) (l : B→ℕ) (k : B→ Fin 3)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ k l)
    (R : Quotient (generatedRowSetoid τ k l P))
    (C : Quotient (pretraceCircleSetoid τ k l P)) (c : PhysicalCircle τ l)
    (hc : c∈circleRowCutBoundary τ l k P R C) :
    ∃c'∈circleRowCutBoundary τ l k P R C,c'≠c:=by
  have he:=circleRowCutBoundary_even τ l k hshape P R C
  have hp:=Finset.card_pos.mpr ⟨c,hc⟩
  obtain ⟨n,hn⟩:=he
  have htwo : 1<(circleRowCutBoundary τ l k P R C).card:=by omega
  exact Finset.exists_mem_ne htwo c


end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `physical_circle_matching` -/

section

/-! # The actual physical-circle matching on unchanged original slots

All occupied internal circles have exactly two original slots. The two
literal outer slots of each copy are paired together before trace folding.
The computed other-port map is therefore a genuine perfect matching;
no numerical pairing or row-transition multiplicity is supplied.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite HorizontalSpaceSupport
variable {B : Type} [Fintype B]

abbrev ClosedPhysicalCircle (τ : B→ FramedShape) (l : B→ℕ) :=
  SourceCircles τ ⊕ (B ⊕ GramCircles l)

def closedPhysicalCircle (τ : B→ FramedShape) (l : B→ℕ) :
    PhysicalCircle τ l→ ClosedPhysicalCircle τ l
  | .inl c=>.inl c
  | .inr (.inl c)=>.inr (.inl c.1)
  | .inr (.inr c)=>.inr (.inr c)

omit [Fintype B] in
def closedSlotCircle (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (z : GlobalSlots (productDegree τ k l)) : ClosedPhysicalCircle τ l :=
  closedPhysicalCircle τ l (factorCircle τ l z.1)

 omit [Fintype B] in
 theorem closedPhysicalCircle_source_iff (τ : B→ FramedShape) (l : B→ℕ)
    (x : PhysicalCircle τ l) (c : SourceCircles τ) :
    closedPhysicalCircle τ l x=Sum.inl c ↔ x=Sum.inl c := by
  cases x with
  | inl x=>simp only [closedPhysicalCircle,Sum.inl.injEq]
  | inr x=>cases x <;> simp only [closedPhysicalCircle,Sum.inr_ne_inl,iff_self]

 omit [Fintype B] in
 theorem closedPhysicalCircle_gram_iff (τ : B→ FramedShape) (l : B→ℕ)
    (x : PhysicalCircle τ l) (c : GramCircles l) :
    closedPhysicalCircle τ l x=Sum.inr (Sum.inr c) ↔ x=Sum.inr (Sum.inr c) := by
  cases x with
  | inl x=>simp only [closedPhysicalCircle,Sum.inl_ne_inr,iff_self]
  | inr x=>cases x <;> simp only [closedPhysicalCircle,Sum.inr.injEq,Sum.inl_ne_inr,iff_self]

 omit [Fintype B] in
 theorem closedPhysicalCircle_outer_iff (τ : B→ FramedShape) (l : B→ℕ)
    (x : PhysicalCircle τ l) (b : B) :
    closedPhysicalCircle τ l x=Sum.inr (Sum.inl b) ↔
      ∃u : Fin 2,x=Sum.inr (Sum.inl (b,u)) := by
  cases x with
  | inl x=>simp [closedPhysicalCircle]
  | inr x=>
    cases x with
    | inr x=>simp [closedPhysicalCircle]
    | inl x=>
      rcases x with ⟨c,u⟩
      simp only [closedPhysicalCircle,Sum.inr.injEq,Sum.inl.injEq,Prod.mk.injEq]
      constructor
      · intro h;subst c;exact ⟨u,rfl,rfl⟩
      · rintro ⟨v,h,_⟩;exact h

noncomputable def outerClosedSlotEquiv (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (b : B) : Fin 2 ≃ {z : GlobalSlots (productDegree τ k l) //
      closedSlotCircle τ k l z=Sum.inr (Sum.inl b)} :=
  Equiv.ofBijective (fun u=>⟨outerSlot τ k l b u,by
    change closedPhysicalCircle τ l (factorCircle τ l (outerSlot τ k l b u).1)=_
    rw [outerSlot_circle];rfl⟩) (by
    constructor
    · intro u v h
      have hh:=outerSlot_injective τ k l (a₁:=(b,u)) (a₂:=(b,v)) (congrArg Subtype.val h)
      exact congrArg Prod.snd hh
    · intro z
      obtain ⟨u,hu⟩:=(closedPhysicalCircle_outer_iff τ l _ b).mp z.property
      refine ⟨u,Subtype.ext ?_⟩
      exact (outerPhysicalCircle_slot_unique τ k l b u z.val hu).symm)

 omit [Fintype B] in
 theorem closedSlotCircle_fiber_card_two (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hτ : ∀b,ProperHorizontalShape (τ b)) (z : GlobalSlots (productDegree τ k l)) :
    Nat.card {w : GlobalSlots (productDegree τ k l) //
      closedSlotCircle τ k l w=closedSlotCircle τ k l z}=2 := by
  cases hz : factorCircle τ l z.1 with
  | inl c=>
    have he : closedSlotCircle τ k l z=Sum.inl c:=by
      change closedPhysicalCircle τ l (factorCircle τ l z.1)=_;rw [hz];rfl
    rw [he]
    let E : {w : GlobalSlots (productDegree τ k l) //closedSlotCircle τ k l w=Sum.inl c} ≃
        CircleSlotFiber τ k l (Sum.inl c) :=
      Equiv.subtypeEquivRight (fun w=>closedPhysicalCircle_source_iff τ l _ c)
    rw [Nat.card_congr E]
    rcases c with ⟨b,c⟩
    apply sourceCircleSlots_card_two τ k l b (hτ b) c
    intro hg
    exact sourceCircleGhost_has_no_original_slot τ k l b c hg z hz
  | inr c=>
    cases c with
    | inl c=>
      rcases c with ⟨b,u⟩
      have he : closedSlotCircle τ k l z=Sum.inr (Sum.inl b):=by
        change closedPhysicalCircle τ l (factorCircle τ l z.1)=_;rw [hz];rfl
      rw [he,←Nat.card_congr (outerClosedSlotEquiv τ k l b),Nat.card_eq_fintype_card,Fintype.card_fin]
    | inr c=>
      have he : closedSlotCircle τ k l z=Sum.inr (Sum.inr c):=by
        change closedPhysicalCircle τ l (factorCircle τ l z.1)=_;rw [hz];rfl
      rw [he]
      let E : {w : GlobalSlots (productDegree τ k l) //closedSlotCircle τ k l w=Sum.inr (Sum.inr c)} ≃
          CircleSlotFiber τ k l (Sum.inr (Sum.inr c)) :=
        Equiv.subtypeEquivRight (fun w=>closedPhysicalCircle_gram_iff τ l _ c)
      rw [Nat.card_congr E]
      rcases c with ⟨b,e,u⟩
      exact gramCircleSlotFiber_card τ k l b e u

noncomputable def physicalCircleMate (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) :
    GlobalSlots (productDegree τ k l)→ GlobalSlots (productDegree τ k l) :=
  normalFiberPartner (closedSlotCircle τ k l)

 theorem physicalCircleMate_spec (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hτ : ∀b,ProperHorizontalShape (τ b)) (z : GlobalSlots (productDegree τ k l)) :
    closedSlotCircle τ k l (physicalCircleMate τ k l z)=closedSlotCircle τ k l z ∧
    physicalCircleMate τ k l z≠z ∧
    ∀w,closedSlotCircle τ k l w=closedSlotCircle τ k l z→
      w=z ∨ w=physicalCircleMate τ k l z :=
  normalFiberPartner_spec (closedSlotCircle τ k l) z (closedSlotCircle_fiber_card_two τ k l hτ z)

 theorem physicalCircleMate_involutive (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hτ : ∀b,ProperHorizontalShape (τ b)) : Function.Involutive (physicalCircleMate τ k l) := by
  intro z
  have h:=physicalCircleMate_spec τ k l hτ z
  have hh:=physicalCircleMate_spec τ k l hτ (physicalCircleMate τ k l z)
  rcases h.2.2 _ (hh.1.trans h.1) with he|he
  · exact he
  · exact (hh.2.1 he).elim

noncomputable def physicalCircleMatching (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hτ : ∀b,ProperHorizontalShape (τ b)) :
    ThreeMatching.Matching (GlobalSlots (productDegree τ k l)) :=
  ⟨(physicalCircleMate_involutive τ k l hτ).toPerm _,
    ⟨physicalCircleMate_involutive τ k l hτ,fun z=>(physicalCircleMate_spec τ k l hτ z).2.1⟩⟩

 theorem physicalCircleMatching_outer (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hτ : ∀b,ProperHorizontalShape (τ b)) (b : B) (u : Fin 2) :
    (physicalCircleMatching τ k l hτ).val (outerSlot τ k l b u)=outerSlot τ k l b u.rev := by
  have h:=physicalCircleMate_spec τ k l hτ (outerSlot τ k l b u)
  have he : closedSlotCircle τ k l (outerSlot τ k l b u.rev)=
      closedSlotCircle τ k l (outerSlot τ k l b u):=by
    change closedPhysicalCircle τ l (factorCircle τ l (outerSlot τ k l b u.rev).1)=
      closedPhysicalCircle τ l (factorCircle τ l (outerSlot τ k l b u).1)
    rw [outerSlot_circle,outerSlot_circle];rfl
  rcases h.2.2 _ he with hh|hh
  · have hu: u.rev=u:=congrArg Prod.snd
      (outerSlot_injective τ k l (a₁:=(b,u.rev)) (a₂:=(b,u)) hh)
    fin_cases u <;> norm_num at hu
  · exact hh.symm

 theorem physicalCircleMatching_source (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hτ : ∀b,ProperHorizontalShape (τ b)) (z : GlobalSlots (productDegree τ k l))
    (c : SourceCircles τ) (hc : factorCircle τ l z.1=Sum.inl c) :
    factorCircle τ l ((physicalCircleMatching τ k l hτ).val z).1=Sum.inl c := by
  apply (closedPhysicalCircle_source_iff τ l _ c).mp
  have h:=(physicalCircleMate_spec τ k l hτ z).1
  change closedPhysicalCircle τ l (factorCircle τ l (physicalCircleMate τ k l z).1)=
    closedPhysicalCircle τ l (factorCircle τ l z.1) at h
  rw [hc] at h
  exact h

 theorem physicalCircleMatching_gram (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hτ : ∀b,ProperHorizontalShape (τ b)) (z : GlobalSlots (productDegree τ k l))
    (c : GramCircles l) (hc : factorCircle τ l z.1=Sum.inr (Sum.inr c)) :
    factorCircle τ l ((physicalCircleMatching τ k l hτ).val z).1=Sum.inr (Sum.inr c) := by
  apply (closedPhysicalCircle_gram_iff τ l _ c).mp
  have h:=(physicalCircleMate_spec τ k l hτ z).1
  change closedPhysicalCircle τ l (factorCircle τ l (physicalCircleMate τ k l z).1)=
    closedPhysicalCircle τ l (factorCircle τ l z.1) at h
  rw [hc] at h
  exact h

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
