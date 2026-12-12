import graph.vertical.initial.mate_cycle_cost
import graph.vertical.initial.cycle.tape_step_sync
import graph.vertical.initial.normal.row_cut_recovery
import graph.vertical.initial.minimal.rooted_quotient

/-!
# Processed

This module collects the following parts, each in its own section:

- `row_state`: Known original rows determined by processed physical nodes
- `row_saturation`: Actual row metadata saturate original mates above processed circles
- `row_dictionary`: The canonical original-mate dictionary on the known-row state
- `row_dictionary_with_known`: Initially packet-known rows belong to the semantic dictionary
-/

/-! ## `row_state` -/

section

/-! # Known original rows determined by processed physical nodes

All roots are initially known. An old source row becomes known as soon as
one of its original slots lies above a processed physical node. Optional
already known rows may be added without changing these local invariants.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport RootSkeleton

noncomputable def knownRowsFromProcessed {K : ℕ} (τ : Fin K → FramedShape)
    (Z : Finset (TraceCircleIndex τ)) : Finset (RowOccurrence τ) :=
  Finset.univ.filter (fun a => (∃ b : Fin K,a=Sum.inr b) ∨
    ∃ z : FullSlots τ,slotRow τ z=a ∧ slotCircle τ z∈Z)

@[simp] theorem mem_knownRowsFromProcessed {K : ℕ} (τ : Fin K → FramedShape)
    (Z : Finset (TraceCircleIndex τ)) (a : RowOccurrence τ) :
    a∈knownRowsFromProcessed τ Z ↔ (∃ b : Fin K,a=Sum.inr b) ∨
      ∃ z : FullSlots τ,slotRow τ z=a ∧ slotCircle τ z∈Z := by
  simp only [knownRowsFromProcessed,Finset.mem_filter,Finset.mem_univ,true_and]

@[simp] theorem knownRowsFromProcessed_root {K : ℕ} (τ : Fin K → FramedShape)
    (Z : Finset (TraceCircleIndex τ)) (b : Fin K) :
    (Sum.inr b : RowOccurrence τ)∈knownRowsFromProcessed τ Z :=
  (mem_knownRowsFromProcessed τ Z _).mpr (Or.inl ⟨b,rfl⟩)

@[simp] theorem knownRowsFromProcessed_old_iff {K : ℕ} (τ : Fin K → FramedShape)
    (Z : Finset (TraceCircleIndex τ)) (a : OldRow τ) :
    (Sum.inl a : RowOccurrence τ)∈knownRowsFromProcessed τ Z ↔
      ∃ z : FullSlots τ,slotRow τ z=Sum.inl a ∧ slotCircle τ z∈Z := by
  rw [mem_knownRowsFromProcessed]
  simp only [Sum.inl_ne_inr,exists_false,false_or]

theorem knownRowsFromProcessed_of_incident {K : ℕ} (τ : Fin K → FramedShape)
    (Z : Finset (TraceCircleIndex τ)) (z : FullSlots τ) (hz : slotCircle τ z∈Z) :
    slotRow τ z∈knownRowsFromProcessed τ Z :=
  (mem_knownRowsFromProcessed τ Z _).mpr (Or.inr ⟨z,rfl,hz⟩)

theorem knownRowsFromProcessed_old_incidence {K : ℕ} (τ : Fin K → FramedShape)
    (Z : Finset (TraceCircleIndex τ)) (a : OldRow τ) (z : FullSlots τ)
    (hr : slotRow τ z=Sum.inl a) (hz : slotCircle τ z∈Z) :
    (Sum.inl a : RowOccurrence τ)∈knownRowsFromProcessed τ Z :=
  (knownRowsFromProcessed_old_iff τ Z a).mpr ⟨z,hr,hz⟩

theorem knownRowsFromProcessed_mono {K : ℕ} (τ : Fin K → FramedShape)
    {Z U : Finset (TraceCircleIndex τ)} (hZU : Z⊆U) :
    knownRowsFromProcessed τ Z⊆knownRowsFromProcessed τ U := by
  intro a ha
  rcases (mem_knownRowsFromProcessed τ Z a).mp ha with hr|⟨z,hzr,hzc⟩
  · exact (mem_knownRowsFromProcessed τ U a).mpr (Or.inl hr)
  · exact (mem_knownRowsFromProcessed τ U a).mpr (Or.inr ⟨z,hzr,hZU hzc⟩)

noncomputable def knownRowsWithProcessed {K : ℕ} (τ : Fin K → FramedShape)
    (A0 : Finset (RowOccurrence τ)) (Z : Finset (TraceCircleIndex τ)) :
    Finset (RowOccurrence τ) := A0∪knownRowsFromProcessed τ Z

theorem knownRowsFromProcessed_frontier_nonempty {K : ℕ}
    (τ : Fin K → FramedShape) (hK : 0< K)
    (hshape : ∀ b,ProperHorizontalShape (τ b))
    (Z : Finset (TraceCircleIndex τ)) (hZ : Z≠Finset.univ) :
    (frontierSlots τ (knownRowsFromProcessed τ Z) Z).Nonempty :=
  frontierSlots_nonempty τ hK hshape (knownRowsFromProcessed τ Z) Z
    (knownRowsFromProcessed_root τ Z) (knownRowsFromProcessed_old_incidence τ Z) hZ

theorem knownRowsFromProcessed_terminal {K : ℕ} (τ : Fin K → FramedShape)
    (hK : 0< K) (hshape : ∀ b,ProperHorizontalShape (τ b)) :
    knownRowsFromProcessed τ Finset.univ=Finset.univ := by
  exact (terminal_original_slot_closure τ hK hshape
    (knownRowsFromProcessed τ Finset.univ) Finset.univ
    (knownRowsFromProcessed_root τ Finset.univ)
    (fun _ _ => Finset.mem_univ _)
    (knownRowsFromProcessed_old_incidence τ Finset.univ)).1

end EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace

end

/-! ## `row_saturation` -/

section

/-! # Actual row metadata saturate original mates above processed circles

An incident old row either belongs to a class decoded by the actual role
packet, or its normal cell propagates the one mate known over a processed
circle to all four original ports. Common role packets also recover the
same normal cut. Root agreement is supplied separately by the root phase.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport RootSkeleton
open RootedRolePacket

/-- Knowing actual mates above Z and sharing the constructed row metadata
recovers every mate on an old row touching Z. No regularity of its entering
circle or global row-closure decoder is assumed. -/
theorem actualRolePacket_normalCodes_old_row_saturation
    {K M N : ℕ} {τ : Fin K → FramedShape}
    (p q : Pattern τ) (W : Pairing p (fun _ => 0)) (V : Pairing q (fun _ => 0))
    (hshape : ∀ b,ProperHorizontalShape (τ b))
    (hpRepeat : ∀ A : Quotient p.square,rowFirst p A< rowLast p A)
    (hqRepeat : ∀ A : Quotient q.square,rowFirst q A< rowLast q A)
    {X : Finset (RowOccurrence τ)} (e : Fin M ≃ X)
    (hX : rootedRowRoleSupport p=X) (hY : rootedRowRoleSupport q=X)
    (address : RowOccurrence τ → Fin N) (readRow : Fin N → RowOccurrence τ)
    (hread : ∀ a,readRow (address a)=a)
    (hpacket : actualRolePacket p hshape hpRepeat e hX address W=
      actualRolePacket q hshape hqRepeat e hY address V)
    (R : Finset (RowOccurrence τ)) (hRp : R⊆normalRows p) (hRq : R⊆normalRows q)
    (hRold : ∀ a : OldRow τ,(Sum.inl a : RowOccurrence τ)∈normalRows p → Sum.inl a∈R)
    (hcode : normalComponentCode p W hshape hpRepeat R hRp=
      normalComponentCode q V hshape hqRepeat R hRq)
    (Z : Finset (TraceCircleIndex τ))
    (hprocessed : ∀ z : FullSlots τ,slotCircle τ z∈Z → W.val.val z=V.val.val z)
    (old : OldRow τ)
    (htouch : ∃ z : FullSlots τ,slotRow τ z=Sum.inl old ∧ slotCircle τ z∈Z) :
    ∀ s : Fin 4,W.val.val (fullRowSlot τ hshape (Sum.inl old) s)=
      V.val.val (fullRowSlot τ hshape (Sum.inl old) s) := by
  by_cases hn : (Sum.inl old : RowOccurrence τ)∈normalRows p
  · let a : R := ⟨Sum.inl old,hRold old hn⟩
    obtain ⟨z,hzr,hzc⟩ := htouch
    exact normalComponentCode_determines_old_row_of_known_port p q W V hshape
      hpRepeat hqRepeat R hRp hRq a old rfl z hzr (hprocessed z hzc) (congrFun hcode a)
  · intro s
    let z := fullRowSlot τ hshape (Sum.inl old) s
    have hz : slotRow τ z∉normalRows p := by
      simpa only [z,slotRow,fullRowSlot_row] using hn
    exact actualRolePacket_eq_mates p q hshape hpRepeat hqRepeat e hX hY address readRow
      hread W V hpacket z ((classTouchesRoles_iff_row_not_normal p e hX z).mpr hz)

/-- The actual common metadata determine the same normal cut and all mates
on the finite known-row state: roots from the checked root phase, and old
rows from processed-circle agreement plus the proved local saturation. -/
theorem actualRolePacket_normalCodes_knownRowsFromProcessed
    {K M N : ℕ} {τ : Fin K → FramedShape}
    (p q : Pattern τ) (W : Pairing p (fun _ => 0)) (V : Pairing q (fun _ => 0))
    (hshape : ∀ b,ProperHorizontalShape (τ b))
    (hpRepeat : ∀ A : Quotient p.square,rowFirst p A< rowLast p A)
    (hqRepeat : ∀ A : Quotient q.square,rowFirst q A< rowLast q A)
    {X : Finset (RowOccurrence τ)} (e : Fin M ≃ X)
    (hX : rootedRowRoleSupport p=X) (hY : rootedRowRoleSupport q=X)
    (address : RowOccurrence τ → Fin N) (readRow : Fin N → RowOccurrence τ)
    (hread : ∀ a,readRow (address a)=a)
    (hpacket : actualRolePacket p hshape hpRepeat e hX address W=
      actualRolePacket q hshape hqRepeat e hY address V)
    (R : Finset (RowOccurrence τ)) (hRp : R⊆normalRows p) (hRq : R⊆normalRows q)
    (hRold : ∀ a : OldRow τ,(Sum.inl a : RowOccurrence τ)∈normalRows p → Sum.inl a∈R)
    (hcode : normalComponentCode p W hshape hpRepeat R hRp=
      normalComponentCode q V hshape hqRepeat R hRq)
    (hroots : ∀ (b : Fin K) (s : Fin 4),
      W.val.val (fullRowSlot τ hshape (Sum.inr b) s)=
        V.val.val (fullRowSlot τ hshape (Sum.inr b) s))
    (Z : Finset (TraceCircleIndex τ))
    (hprocessed : ∀ z : FullSlots τ,slotCircle τ z∈Z → W.val.val z=V.val.val z) :
    normalRows p=normalRows q ∧
      ∀ y : FullSlots τ,slotRow τ y∈knownRowsFromProcessed τ Z → W.val.val y=V.val.val y := by
  refine ⟨normalRows_eq_of_actualRolePacket_eq p q W V hshape hpRepeat hqRepeat
    e hX hY address readRow hread hpacket,?_⟩
  intro y hy
  cases hr : slotRow τ y with
  | inl old =>
    have hm : (Sum.inl old : RowOccurrence τ)∈knownRowsFromProcessed τ Z := by
      simpa only [hr] using hy
    have hs := actualRolePacket_normalCodes_old_row_saturation p q W V hshape
      hpRepeat hqRepeat e hX hY address readRow hread hpacket R hRp hRq hRold hcode
      Z hprocessed old ((knownRowsFromProcessed_old_iff τ Z old).mp hm)
    rw [fullRowSlot_of_row τ hshape y (Sum.inl old) hr]
    exact hs _
  | inr b =>
    rw [fullRowSlot_of_row τ hshape y (Sum.inr b) hr]
    exact hroots b _

end EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace

end

/-! ## `row_dictionary` -/

section

/-! # The canonical original-mate dictionary on the known-row state

This writer-side dictionary records the actual mate exactly on known rows.
Its soundness and coverage are unconditional. Shared actual row metadata
and processed-circle agreement prove equality of the dictionaries used by
two writers, so a common reader need not query either unknown matching.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport RootSkeleton
open RootedRolePacket

noncomputable def processedRowDictionary {K : ℕ} (τ : Fin K → FramedShape)
    (W : RawPairing τ (fun _ => 0)) (Z : Finset (TraceCircleIndex τ)) :
    FullSlots τ → Option (FullSlots τ) :=
  fun z => if slotRow τ z∈knownRowsFromProcessed τ Z then some (W.val z) else none

/-- Every dictionary entry is an actual original mate. -/
theorem processedRowDictionary_sound {K : ℕ} (τ : Fin K → FramedShape)
    (W : RawPairing τ (fun _ => 0)) (Z : Finset (TraceCircleIndex τ))
    (z y : FullSlots τ) (h : processedRowDictionary τ W Z z=some y) :
    W.val z=y := by
  by_cases hz : slotRow τ z∈knownRowsFromProcessed τ Z
  · simpa only [processedRowDictionary,hz,ite_true,Option.some.injEq] using h
  · simp [processedRowDictionary,hz] at h

/-- The dictionary covers all original ports on every known row. -/
theorem processedRowDictionary_known_row {K : ℕ} (τ : Fin K → FramedShape)
    (W : RawPairing τ (fun _ => 0)) (Z : Finset (TraceCircleIndex τ))
    (z : FullSlots τ) (hz : slotRow τ z∈knownRowsFromProcessed τ Z) :
    processedRowDictionary τ W Z z=some (W.val z) := by
  simp only [processedRowDictionary,hz,ite_true]

@[simp] theorem processedRowDictionary_eq_none_iff {K : ℕ} (τ : Fin K → FramedShape)
    (W : RawPairing τ (fun _ => 0)) (Z : Finset (TraceCircleIndex τ))
    (z : FullSlots τ) :
    processedRowDictionary τ W Z z=none ↔ slotRow τ z∉knownRowsFromProcessed τ Z := by
  simp only [processedRowDictionary]
  split <;> simp_all

/-- Equality on known-row mates suffices to synchronize the whole partial
dictionaries, whose domain is determined by the common physical state Z. -/
theorem processedRowDictionary_eq_of_known_mates {K : ℕ} (τ : Fin K → FramedShape)
    (W V : RawPairing τ (fun _ => 0)) (Z : Finset (TraceCircleIndex τ))
    (hagree : ∀ z : FullSlots τ,slotRow τ z∈knownRowsFromProcessed τ Z → W.val z=V.val z) :
    processedRowDictionary τ W Z=processedRowDictionary τ V Z := by
  funext z
  by_cases hz : slotRow τ z∈knownRowsFromProcessed τ Z
  · simp only [processedRowDictionary,hz,ite_true,hagree z hz]
  · simp only [processedRowDictionary,hz,ite_false]

/-- The agreement needed above follows from actual role packets, fixed
normal cells, the checked root phase, and processed-circle mate agreement.
No dictionary equality or row-closure oracle is supplied as a premise. -/
theorem actualRolePacket_normalCodes_processedRowDictionary_eq
    {K M N : ℕ} {τ : Fin K → FramedShape}
    (p q : Pattern τ) (W : Pairing p (fun _ => 0)) (V : Pairing q (fun _ => 0))
    (hshape : ∀ b,ProperHorizontalShape (τ b))
    (hpRepeat : ∀ A : Quotient p.square,rowFirst p A< rowLast p A)
    (hqRepeat : ∀ A : Quotient q.square,rowFirst q A< rowLast q A)
    {X : Finset (RowOccurrence τ)} (e : Fin M ≃ X)
    (hX : rootedRowRoleSupport p=X) (hY : rootedRowRoleSupport q=X)
    (address : RowOccurrence τ → Fin N) (readRow : Fin N → RowOccurrence τ)
    (hread : ∀ a,readRow (address a)=a)
    (hpacket : actualRolePacket p hshape hpRepeat e hX address W=
      actualRolePacket q hshape hqRepeat e hY address V)
    (R : Finset (RowOccurrence τ)) (hRp : R⊆normalRows p) (hRq : R⊆normalRows q)
    (hRold : ∀ a : OldRow τ,(Sum.inl a : RowOccurrence τ)∈normalRows p → Sum.inl a∈R)
    (hcode : normalComponentCode p W hshape hpRepeat R hRp=
      normalComponentCode q V hshape hqRepeat R hRq)
    (hroots : ∀ (b : Fin K) (s : Fin 4),
      W.val.val (fullRowSlot τ hshape (Sum.inr b) s)=
        V.val.val (fullRowSlot τ hshape (Sum.inr b) s))
    (Z : Finset (TraceCircleIndex τ))
    (hprocessed : ∀ z : FullSlots τ,slotCircle τ z∈Z → W.val.val z=V.val.val z) :
    processedRowDictionary τ W.val Z=processedRowDictionary τ V.val Z := by
  apply processedRowDictionary_eq_of_known_mates τ W.val V.val Z
  exact (actualRolePacket_normalCodes_knownRowsFromProcessed p q W V hshape
    hpRepeat hqRepeat e hX hY address readRow hread hpacket R hRp hRq hRold hcode
    hroots Z hprocessed).2

end EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace

end

/-! ## `row_dictionary_with_known` -/

section

/-! # Initially packet-known rows belong to the semantic dictionary

Besides roots and rows exposed by processed circles, the actual role
packet already decodes every class touching its known role support. A
common initial row set A0 may therefore be included from the outset. No
flag needs to be written on any such known row.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport RootSkeleton
open RootedRolePacket

noncomputable def processedRowDictionaryWithKnown {K : ℕ} (τ : Fin K → FramedShape)
    (W : RawPairing τ (fun _ => 0)) (A0 : Finset (RowOccurrence τ))
    (Z : Finset (TraceCircleIndex τ)) : FullSlots τ → Option (FullSlots τ) :=
  fun z => if slotRow τ z∈knownRowsWithProcessed τ A0 Z then some (W.val z) else none

theorem processedRowDictionaryWithKnown_sound {K : ℕ} (τ : Fin K → FramedShape)
    (W : RawPairing τ (fun _ => 0)) (A0 : Finset (RowOccurrence τ))
    (Z : Finset (TraceCircleIndex τ)) (z y : FullSlots τ)
    (h : processedRowDictionaryWithKnown τ W A0 Z z=some y) : W.val z=y := by
  by_cases hz : slotRow τ z∈knownRowsWithProcessed τ A0 Z
  · simpa only [processedRowDictionaryWithKnown,hz,ite_true,Option.some.injEq] using h
  · simp [processedRowDictionaryWithKnown,hz] at h

theorem processedRowDictionaryWithKnown_known_row {K : ℕ} (τ : Fin K → FramedShape)
    (W : RawPairing τ (fun _ => 0)) (A0 : Finset (RowOccurrence τ))
    (Z : Finset (TraceCircleIndex τ)) (z : FullSlots τ)
    (hz : slotRow τ z∈knownRowsWithProcessed τ A0 Z) :
    processedRowDictionaryWithKnown τ W A0 Z z=some (W.val z) := by
  simp only [processedRowDictionaryWithKnown,hz,ite_true]

theorem processedRowDictionaryWithKnown_initial_row {K : ℕ} (τ : Fin K → FramedShape)
    (W : RawPairing τ (fun _ => 0)) (A0 : Finset (RowOccurrence τ))
    (Z : Finset (TraceCircleIndex τ)) (z : FullSlots τ) (hz : slotRow τ z∈A0) :
    processedRowDictionaryWithKnown τ W A0 Z z=some (W.val z) := by
  apply processedRowDictionaryWithKnown_known_row
  exact Finset.mem_union.mpr (Or.inl hz)

theorem processedRowDictionaryWithKnown_base_known_row {K : ℕ} (τ : Fin K → FramedShape)
    (W : RawPairing τ (fun _ => 0)) (A0 : Finset (RowOccurrence τ))
    (Z : Finset (TraceCircleIndex τ)) (z : FullSlots τ)
    (hz : slotRow τ z∈knownRowsFromProcessed τ Z) :
    processedRowDictionaryWithKnown τ W A0 Z z=some (W.val z) := by
  apply processedRowDictionaryWithKnown_known_row
  exact Finset.mem_union.mpr (Or.inr hz)

@[simp] theorem processedRowDictionaryWithKnown_eq_none_iff {K : ℕ}
    (τ : Fin K → FramedShape) (W : RawPairing τ (fun _ => 0))
    (A0 : Finset (RowOccurrence τ)) (Z : Finset (TraceCircleIndex τ)) (z : FullSlots τ) :
    processedRowDictionaryWithKnown τ W A0 Z z=none ↔
      slotRow τ z∉knownRowsWithProcessed τ A0 Z := by
  simp only [processedRowDictionaryWithKnown]
  split <;> simp_all

/-- In particular, an unknown query can never occur on an initially
packet-known row, regardless of the processed set. -/
theorem processedRowDictionaryWithKnown_none_not_initial {K : ℕ}
    (τ : Fin K → FramedShape) (W : RawPairing τ (fun _ => 0))
    (A0 : Finset (RowOccurrence τ)) (Z : Finset (TraceCircleIndex τ)) (z : FullSlots τ)
    (hnone : processedRowDictionaryWithKnown τ W A0 Z z=none) : slotRow τ z∉A0 := by
  intro hz
  have hh := processedRowDictionaryWithKnown_initial_row τ W A0 Z z hz
  rw [hnone] at hh
  cases hh

theorem processedRowDictionaryWithKnown_eq_of_known_mates {K : ℕ}
    (τ : Fin K → FramedShape) (W V : RawPairing τ (fun _ => 0))
    (A0 : Finset (RowOccurrence τ)) (Z : Finset (TraceCircleIndex τ))
    (hagree : ∀ z : FullSlots τ,slotRow τ z∈knownRowsWithProcessed τ A0 Z → W.val z=V.val z) :
    processedRowDictionaryWithKnown τ W A0 Z=processedRowDictionaryWithKnown τ V A0 Z := by
  funext z
  by_cases hz : slotRow τ z∈knownRowsWithProcessed τ A0 Z
  · simp only [processedRowDictionaryWithKnown,hz,ite_true,hagree z hz]
  · simp only [processedRowDictionaryWithKnown,hz,ite_false]

/-- The actual packets supply the A0 branch and the proved old-row
saturation supplies the processed branch. Equality of dictionaries is a
consequence, not an additional reconstruction hypothesis. -/
theorem actualRolePacket_normalCodes_processedRowDictionaryWithKnown_eq
    {K M N : ℕ} {τ : Fin K → FramedShape}
    (p q : Pattern τ) (W : Pairing p (fun _ => 0)) (V : Pairing q (fun _ => 0))
    (hshape : ∀ b,ProperHorizontalShape (τ b))
    (hpRepeat : ∀ A : Quotient p.square,rowFirst p A< rowLast p A)
    (hqRepeat : ∀ A : Quotient q.square,rowFirst q A< rowLast q A)
    {X : Finset (RowOccurrence τ)} (e : Fin M ≃ X)
    (hX : rootedRowRoleSupport p=X) (hY : rootedRowRoleSupport q=X)
    (address : RowOccurrence τ → Fin N) (readRow : Fin N → RowOccurrence τ)
    (hread : ∀ a,readRow (address a)=a)
    (hpacket : actualRolePacket p hshape hpRepeat e hX address W=
      actualRolePacket q hshape hqRepeat e hY address V)
    (R : Finset (RowOccurrence τ)) (hRp : R⊆normalRows p) (hRq : R⊆normalRows q)
    (hRold : ∀ a : OldRow τ,(Sum.inl a : RowOccurrence τ)∈normalRows p → Sum.inl a∈R)
    (hcode : normalComponentCode p W hshape hpRepeat R hRp=
      normalComponentCode q V hshape hqRepeat R hRq)
    (hroots : ∀ (b : Fin K) (s : Fin 4),
      W.val.val (fullRowSlot τ hshape (Sum.inr b) s)=
        V.val.val (fullRowSlot τ hshape (Sum.inr b) s))
    (A0 : Finset (RowOccurrence τ)) (hA0 : A0⊆Finset.univ\normalRows p)
    (Z : Finset (TraceCircleIndex τ))
    (hprocessed : ∀ z : FullSlots τ,slotCircle τ z∈Z → W.val.val z=V.val.val z) :
    processedRowDictionaryWithKnown τ W.val A0 Z=
      processedRowDictionaryWithKnown τ V.val A0 Z := by
  have hbase := (actualRolePacket_normalCodes_knownRowsFromProcessed p q W V hshape
    hpRepeat hqRepeat e hX hY address readRow hread hpacket R hRp hRq hRold hcode
    hroots Z hprocessed).2
  apply processedRowDictionaryWithKnown_eq_of_known_mates τ W.val V.val A0 Z
  intro z hz
  rcases Finset.mem_union.mp hz with h0|hZ
  · have hnormal : slotRow τ z∉normalRows p := (Finset.mem_sdiff.mp (hA0 h0)).2
    exact actualRolePacket_eq_mates p q hshape hpRepeat hqRepeat e hX hY address readRow
      hread W V hpacket z ((classTouchesRoles_iff_row_not_normal p e hX z).mpr hnormal)
  · exact hbase z hZ

end EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace

end
