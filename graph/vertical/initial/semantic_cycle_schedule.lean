import graph.vertical.initial.processed
import graph.vertical.initial.actual.seeded_cycle
import graph.vertical.initial.original_slot_pool_budget
import graph.vertical.initial.seeded.cycle_state_update

/-!
# Semantic cycle schedule

This module collects the following parts, each in its own section:

- `flat_processed_dictionary`: Semantic known-row dictionary in the fixed physical flat coordinates
- `flat_dictionary_with_known`: Fixed flat semantic dictionary including initially packet-known rows
- `semantic_cycle_event`: One actual cycle scheduling event from semantic known rows
- `semantic_cycle_schedule`: Actual finite whole-cycle scheduling with common physical-node fuel
-/

/-! ## `flat_processed_dictionary` -/

section

/-! # Semantic known-row dictionary in the fixed physical flat coordinates

This is only a reindexing of the literal original-slot dictionary. Its
shape-dependent coordinate map is fixed before the unknown mate is read.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport RootSkeleton

noncomputable def flatProcessedRowDictionary {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b))
    (W : RawPairing τ (fun _ => 0)) (Z : Finset (TraceCircleIndex τ)) :
    (TraceCircleIndex τ×Bool) → Option (TraceCircleIndex τ×Bool) :=
  fun u => (processedRowDictionary τ W Z ((fullFlatPortEquiv τ hshape).symm u)).map
    (fullFlatPortEquiv τ hshape)

theorem flatProcessedRowDictionary_sound {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b))
    (W : RawPairing τ (fun _ => 0)) (Z : Finset (TraceCircleIndex τ))
    (u v : TraceCircleIndex τ×Bool) (h : flatProcessedRowDictionary τ hshape W Z u=some v) :
    (flatPhysicalPairing τ hshape W).val u=v := by
  cases hd : processedRowDictionary τ W Z ((fullFlatPortEquiv τ hshape).symm u) with
  | none =>
    simp only [flatProcessedRowDictionary,hd,Option.map_none] at h
    cases h
  | some y =>
    have hy := processedRowDictionary_sound τ W Z _ y hd
    have he : fullFlatPortEquiv τ hshape y=v := by
      simpa only [flatProcessedRowDictionary,hd,Option.map_some,Option.some.injEq] using h
    have hm := flatPhysicalPairing_mate τ hshape W ((fullFlatPortEquiv τ hshape).symm u)
    rw [Equiv.apply_symm_apply,hy] at hm
    exact hm.trans he

theorem flatProcessedRowDictionary_known_row {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b))
    (W : RawPairing τ (fun _ => 0)) (Z : Finset (TraceCircleIndex τ))
    (z : FullSlots τ) (hz : slotRow τ z∈knownRowsFromProcessed τ Z) :
    flatProcessedRowDictionary τ hshape W Z (fullFlatPortEquiv τ hshape z)=
      some (fullFlatPortEquiv τ hshape (W.val z)) := by
  simp only [flatProcessedRowDictionary,Equiv.symm_apply_apply,
    processedRowDictionary_known_row τ W Z z hz,Option.map_some]

theorem flatProcessedRowDictionary_eq_of_original_eq {K : ℕ}
    (τ : Fin K → FramedShape) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (W V : RawPairing τ (fun _ => 0)) (Z : Finset (TraceCircleIndex τ))
    (h : processedRowDictionary τ W Z=processedRowDictionary τ V Z) :
    flatProcessedRowDictionary τ hshape W Z=flatProcessedRowDictionary τ hshape V Z := by
  funext u
  simp only [flatProcessedRowDictionary,h]

end EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace

end

/-! ## `flat_dictionary_with_known` -/

section

/-! # Fixed flat semantic dictionary including initially packet-known rows -/

open scoped Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport RootSkeleton

noncomputable def flatProcessedRowDictionaryWithKnown {K : ℕ}
    (τ : Fin K → FramedShape) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (W : RawPairing τ (fun _ => 0)) (A0 : Finset (RowOccurrence τ))
    (Z : Finset (TraceCircleIndex τ)) :
    (TraceCircleIndex τ×Bool) → Option (TraceCircleIndex τ×Bool) :=
  fun u => (processedRowDictionaryWithKnown τ W A0 Z
    ((fullFlatPortEquiv τ hshape).symm u)).map (fullFlatPortEquiv τ hshape)

theorem flatProcessedRowDictionaryWithKnown_sound {K : ℕ}
    (τ : Fin K → FramedShape) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (W : RawPairing τ (fun _ => 0)) (A0 : Finset (RowOccurrence τ))
    (Z : Finset (TraceCircleIndex τ)) (u v : TraceCircleIndex τ×Bool)
    (h : flatProcessedRowDictionaryWithKnown τ hshape W A0 Z u=some v) :
    (flatPhysicalPairing τ hshape W).val u=v := by
  cases hd : processedRowDictionaryWithKnown τ W A0 Z
      ((fullFlatPortEquiv τ hshape).symm u) with
  | none =>
    simp only [flatProcessedRowDictionaryWithKnown,hd,Option.map_none] at h
    cases h
  | some y =>
    have hy := processedRowDictionaryWithKnown_sound τ W A0 Z _ y hd
    have he : fullFlatPortEquiv τ hshape y=v := by
      simpa only [flatProcessedRowDictionaryWithKnown,hd,Option.map_some,Option.some.injEq] using h
    have hm := flatPhysicalPairing_mate τ hshape W ((fullFlatPortEquiv τ hshape).symm u)
    rw [Equiv.apply_symm_apply,hy] at hm
    exact hm.trans he

theorem flatProcessedRowDictionaryWithKnown_known_row {K : ℕ}
    (τ : Fin K → FramedShape) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (W : RawPairing τ (fun _ => 0)) (A0 : Finset (RowOccurrence τ))
    (Z : Finset (TraceCircleIndex τ)) (z : FullSlots τ)
    (hz : slotRow τ z∈knownRowsWithProcessed τ A0 Z) :
    flatProcessedRowDictionaryWithKnown τ hshape W A0 Z (fullFlatPortEquiv τ hshape z)=
      some (fullFlatPortEquiv τ hshape (W.val z)) := by
  simp only [flatProcessedRowDictionaryWithKnown,Equiv.symm_apply_apply,
    processedRowDictionaryWithKnown_known_row τ W A0 Z z hz,Option.map_some]

theorem flatProcessedRowDictionaryWithKnown_base_known_row {K : ℕ}
    (τ : Fin K → FramedShape) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (W : RawPairing τ (fun _ => 0)) (A0 : Finset (RowOccurrence τ))
    (Z : Finset (TraceCircleIndex τ)) (z : FullSlots τ)
    (hz : slotRow τ z∈knownRowsFromProcessed τ Z) :
    flatProcessedRowDictionaryWithKnown τ hshape W A0 Z (fullFlatPortEquiv τ hshape z)=
      some (fullFlatPortEquiv τ hshape (W.val z)) :=
  flatProcessedRowDictionaryWithKnown_known_row τ hshape W A0 Z z
    (Finset.mem_union_right A0 hz)

theorem flatProcessedRowDictionaryWithKnown_eq_of_original_eq {K : ℕ}
    (τ : Fin K → FramedShape) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (W V : RawPairing τ (fun _ => 0)) (A0 : Finset (RowOccurrence τ))
    (Z : Finset (TraceCircleIndex τ))
    (h : processedRowDictionaryWithKnown τ W A0 Z=processedRowDictionaryWithKnown τ V A0 Z) :
    flatProcessedRowDictionaryWithKnown τ hshape W A0 Z=
      flatProcessedRowDictionaryWithKnown τ hshape V A0 Z := by
  funext u
  simp only [flatProcessedRowDictionaryWithKnown,h]

end EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace

end

/-! ## `semantic_cycle_event` -/

section

/-! # One actual cycle scheduling event from semantic known rows

An event stores its preceding processed set, common canonical original seed,
and actual finite cycle record. The cycle nodes are computed from the seed
mate and reader edges; strict progress and closure follow from the checked
local writer. No complete schedule or reconstruction oracle is assumed.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport RootSkeleton
open AlternatingCycle CycleWalk

structure CycleScheduleEvent {K : ℕ} (τ : Fin K → FramedShape) where
  before : Finset (TraceCircleIndex τ)
  seed : FullSlots τ
  record : Record (TraceCircleIndex τ×Bool)

noncomputable def cycleEventNodes {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b))
    (W : RawPairing τ (fun _ => 0)) (e : CycleScheduleEvent τ) : Finset (TraceCircleIndex τ) :=
  actualReaderCycleNodes τ hshape e.seed (W.val e.seed) e.record

noncomputable def cycleEventAfter {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b))
    (W : RawPairing τ (fun _ => 0)) (e : CycleScheduleEvent τ) : Finset (TraceCircleIndex τ) :=
  e.before∪cycleEventNodes τ hshape W e

def CycleEventValid {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b))
    (W : RawPairing τ (fun _ => 0)) (A0 : Finset (RowOccurrence τ))
    (e : CycleScheduleEvent τ) : Prop :=
  canonicalFrontier τ (knownRowsFromProcessed τ e.before) e.before=some e.seed ∧
    actualWriteSeededCycle τ hshape W
      (flatProcessedRowDictionaryWithKnown τ hshape W A0 e.before) e.seed=some e.record

noncomputable def nextCycleSeed {K : ℕ} (τ : Fin K → FramedShape)
    (hK : 0< K) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (Z : Finset (TraceCircleIndex τ)) (hZ : Z≠Finset.univ) : FullSlots τ :=
  leastFrontierSlot τ (knownRowsFromProcessed τ Z) Z
    (knownRowsFromProcessed_frontier_nonempty τ hK hshape Z hZ)

noncomputable def nextCycleRecord {K : ℕ} (τ : Fin K → FramedShape)
    (hK : 0< K) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (W : RawPairing τ (fun _ => 0)) (A0 : Finset (RowOccurrence τ))
    (Z : Finset (TraceCircleIndex τ)) (hZ : Z≠Finset.univ) :
    Record (TraceCircleIndex τ×Bool) :=
  Classical.choose (actualWriteSeededCycle_exists τ hshape W
    (flatProcessedRowDictionaryWithKnown τ hshape W A0 Z) (nextCycleSeed τ hK hshape Z hZ))

noncomputable def nextCycleEvent {K : ℕ} (τ : Fin K → FramedShape)
    (hK : 0< K) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (W : RawPairing τ (fun _ => 0)) (A0 : Finset (RowOccurrence τ))
    (Z : Finset (TraceCircleIndex τ)) (hZ : Z≠Finset.univ) :
    CycleScheduleEvent τ :=
  ⟨Z,nextCycleSeed τ hK hshape Z hZ,nextCycleRecord τ hK hshape W A0 Z hZ⟩

theorem nextCycleEvent_valid {K : ℕ} (τ : Fin K → FramedShape)
    (hK : 0< K) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (W : RawPairing τ (fun _ => 0)) (A0 : Finset (RowOccurrence τ))
    (Z : Finset (TraceCircleIndex τ)) (hZ : Z≠Finset.univ) :
    CycleEventValid τ hshape W A0 (nextCycleEvent τ hK hshape W A0 Z hZ) := by
  constructor
  · have hn := knownRowsFromProcessed_frontier_nonempty τ hK hshape Z hZ
    change canonicalFrontier τ (knownRowsFromProcessed τ Z) Z=
      some (nextCycleSeed τ hK hshape Z hZ)
    rw [canonicalFrontier,dite_eq_left hn]
    rfl
  · exact (Classical.choose_spec (actualWriteSeededCycle_exists τ hshape W
      (flatProcessedRowDictionaryWithKnown τ hshape W A0 Z) (nextCycleSeed τ hK hshape Z hZ))).1

theorem cycleEvent_seed_frontier {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b))
    (W : RawPairing τ (fun _ => 0)) (A0 : Finset (RowOccurrence τ))
    (e : CycleScheduleEvent τ)
    (he : CycleEventValid τ hshape W A0 e) :
    slotRow τ e.seed∈knownRowsFromProcessed τ e.before ∧ slotCircle τ e.seed∉e.before :=
  (mem_frontierSlots τ _ _ e.seed).mp (canonicalFrontier_some_mem τ _ _ e.seed he.1)

theorem cycleEvent_seed_known {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b))
    (W : RawPairing τ (fun _ => 0)) (A0 : Finset (RowOccurrence τ))
    (e : CycleScheduleEvent τ)
    (he : CycleEventValid τ hshape W A0 e) :
    flatProcessedRowDictionaryWithKnown τ hshape W A0 e.before (fullFlatPortEquiv τ hshape e.seed)=
      some (fullFlatPortEquiv τ hshape (W.val e.seed)) :=
  flatProcessedRowDictionaryWithKnown_base_known_row τ hshape W A0 e.before e.seed
    (cycleEvent_seed_frontier τ hshape W A0 e he).1

theorem cycleEventAfter_strict_growth {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b))
    (W : RawPairing τ (fun _ => 0)) (A0 : Finset (RowOccurrence τ))
    (e : CycleScheduleEvent τ)
    (he : CycleEventValid τ hshape W A0 e) : e.before.card<(cycleEventAfter τ hshape W e).card :=
  actualReaderCycleNodes_card_growth τ hshape e.before e.seed (W.val e.seed) e.record
    (cycleEvent_seed_frontier τ hshape W A0 e he).2

theorem cycleEventNodes_closed {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b))
    (W : RawPairing τ (fun _ => 0)) (A0 : Finset (RowOccurrence τ))
    (e : CycleScheduleEvent τ)
    (he : CycleEventValid τ hshape W A0 e) :
    NodesClosed (mateCircleSetoid W) (cycleEventNodes τ hshape W e) :=
  actualReaderCycleNodes_closed τ hshape W
    (flatProcessedRowDictionaryWithKnown τ hshape W A0 e.before) e.seed e.record he.2

theorem cycleEventAfter_closed {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b))
    (W : RawPairing τ (fun _ => 0)) (A0 : Finset (RowOccurrence τ))
    (e : CycleScheduleEvent τ)
    (he : CycleEventValid τ hshape W A0 e) (hZ : NodesClosed (mateCircleSetoid W) e.before) :
    NodesClosed (mateCircleSetoid W) (cycleEventAfter τ hshape W e) :=
  nodesClosed_union _ _ _ hZ (cycleEventNodes_closed τ hshape W A0 e he)

theorem cycleEventNodes_disjoint_before {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b))
    (W : RawPairing τ (fun _ => 0)) (A0 : Finset (RowOccurrence τ))
    (e : CycleScheduleEvent τ)
    (he : CycleEventValid τ hshape W A0 e) (hZ : NodesClosed (mateCircleSetoid W) e.before) :
    Disjoint e.before (cycleEventNodes τ hshape W e) := by
  apply Finset.disjoint_left.mpr
  intro c hc hn
  have hr := (actualReaderCycleNodes_mem_iff τ hshape W
    (flatProcessedRowDictionaryWithKnown τ hshape W A0 e.before) e.seed e.record he.2 c).mp hn
  exact (cycleEvent_seed_frontier τ hshape W A0 e he).2
    (hZ c hc _ ((mateCircleSetoid W).symm hr))

end EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace

end

/-! ## `semantic_cycle_schedule` -/

section

/-! # Actual finite whole-cycle scheduling with common physical-node fuel

Each unfinished semantic state chooses its canonical original frontier,
writes that actual mate cycle and adds the computed reader node endpoints.
Strict progress proves termination from any state using the number of
remaining physical nodes. Events keep their preceding states explicitly.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport RootSkeleton
open AlternatingCycle CycleWalk

noncomputable def runCycleSchedule {K : ℕ} (τ : Fin K → FramedShape)
    (hK : 0< K) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (W : RawPairing τ (fun _ => 0)) (A0 : Finset (RowOccurrence τ)) :
    ℕ → Finset (TraceCircleIndex τ) → List (CycleScheduleEvent τ) × Finset (TraceCircleIndex τ)
  | 0,Z => ([],Z)
  | n+1,Z => if hZ : Z=Finset.univ then ([],Z) else
      let e := nextCycleEvent τ hK hshape W A0 Z hZ
      let rest := runCycleSchedule τ hK hshape W A0 n (cycleEventAfter τ hshape W e)
      (e::rest.1,rest.2)

/-- The exact ordered event/state chain, including the actual final set. -/
def CycleScheduleChain {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (W : RawPairing τ (fun _ => 0)) :
    Finset (TraceCircleIndex τ) → List (CycleScheduleEvent τ) → Finset (TraceCircleIndex τ) → Prop
  | Z,[],U => U=Z
  | Z,e::es,U => e.before=Z ∧ CycleScheduleChain τ hshape W (cycleEventAfter τ hshape W e) es U

section
variable {K : ℕ} (τ : Fin K → FramedShape) (hK : 0< K)
    (hshape : ∀ b,ProperHorizontalShape (τ b))
    (W : RawPairing τ (fun _ => 0)) (A0 : Finset (RowOccurrence τ))

theorem runCycleSchedule_valid (n : ℕ) (Z : Finset (TraceCircleIndex τ)) :
    ∀ e∈(runCycleSchedule τ hK hshape W A0 n Z).1,CycleEventValid τ hshape W A0 e := by
  induction n generalizing Z with
  | zero =>
    simp only [runCycleSchedule,List.not_mem_nil,false_implies]
    intro e
    trivial
  | succ n ih =>
    by_cases hZ : Z=Finset.univ
    · simp only [runCycleSchedule,dite_eq_left hZ,List.not_mem_nil,false_implies]
      intro e
      trivial
    · simp only [runCycleSchedule,dite_eq_right hZ]
      intro e he
      rcases List.mem_cons.mp he with he|he
      · subst e
        exact nextCycleEvent_valid τ hK hshape W A0 Z hZ
      · exact ih _ e he

theorem runCycleSchedule_before_contains (n : ℕ) (Z : Finset (TraceCircleIndex τ)) :
    ∀ e∈(runCycleSchedule τ hK hshape W A0 n Z).1,Z⊆e.before := by
  induction n generalizing Z with
  | zero =>
    simp only [runCycleSchedule,List.not_mem_nil,false_implies]
    intro e
    trivial
  | succ n ih =>
    by_cases hZ : Z=Finset.univ
    · simp only [runCycleSchedule,dite_eq_left hZ,List.not_mem_nil,false_implies]
      intro e
      trivial
    · simp only [runCycleSchedule,dite_eq_right hZ]
      intro e he
      rcases List.mem_cons.mp he with he|he
      · subst e
        exact Finset.Subset.refl _
      · exact Finset.Subset.trans Finset.subset_union_left (ih _ e he)

theorem runCycleSchedule_chain (n : ℕ) (Z : Finset (TraceCircleIndex τ)) :
    CycleScheduleChain τ hshape W Z (runCycleSchedule τ hK hshape W A0 n Z).1
      (runCycleSchedule τ hK hshape W A0 n Z).2 := by
  induction n generalizing Z with
  | zero => rfl
  | succ n ih =>
    by_cases hZ : Z=Finset.univ
    · simp only [runCycleSchedule,dite_eq_left hZ,CycleScheduleChain]
    · simp only [runCycleSchedule,dite_eq_right hZ,CycleScheduleChain]
      exact ⟨rfl,ih _⟩

/-- Actual local strict growth gives terminal coverage with common fuel.
No complete seed cover, event count, or global decoder is a premise. -/
theorem runCycleSchedule_terminates (n : ℕ) (Z : Finset (TraceCircleIndex τ))
    (hn : Fintype.card (TraceCircleIndex τ)-Z.card≤ n) :
    (runCycleSchedule τ hK hshape W A0 n Z).2=Finset.univ := by
  induction n generalizing Z with
  | zero =>
    have hc : (Finset.univ : Finset (TraceCircleIndex τ)).card≤ Z.card := by
      simp only [Finset.card_univ]
      omega
    have hZ : Z=Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ Z) hc
    exact hZ
  | succ n ih =>
    by_cases hZ : Z=Finset.univ
    · simpa only [runCycleSchedule,dite_eq_left hZ] using hZ
    · let e := nextCycleEvent τ hK hshape W A0 Z hZ
      have he := nextCycleEvent_valid τ hK hshape W A0 Z hZ
      have hg := cycleEventAfter_strict_growth τ hshape W A0 e he
      change Z.card<(cycleEventAfter τ hshape W e).card at hg
      have hbound : (cycleEventAfter τ hshape W e).card≤ Fintype.card (TraceCircleIndex τ) := by
        simpa only [Finset.card_univ] using
          Finset.card_le_card (Finset.subset_univ (cycleEventAfter τ hshape W e))
      have hf : Fintype.card (TraceCircleIndex τ)-(cycleEventAfter τ hshape W e).card≤ n := by omega
      simpa only [runCycleSchedule,dite_eq_right hZ] using ih (cycleEventAfter τ hshape W e) hf

/-- Distinct chronological events process distinct ACTUAL mate components.
The proof uses their computed whole-component node sets and prior-state
inclusion, rather than assuming pairwise independence of the records. -/
theorem runCycleSchedule_pairwise_components (n : ℕ) (Z : Finset (TraceCircleIndex τ)) :
    ((runCycleSchedule τ hK hshape W A0 n Z).1).Pairwise (fun e f =>
      ¬(mateCircleSetoid W).r (slotCircle τ e.seed) (slotCircle τ f.seed)) := by
  induction n generalizing Z with
  | zero => exact List.Pairwise.nil
  | succ n ih =>
    by_cases hZ : Z=Finset.univ
    · simp only [runCycleSchedule,dite_eq_left hZ]
      exact List.Pairwise.nil
    · simp only [runCycleSchedule,dite_eq_right hZ]
      let e := nextCycleEvent τ hK hshape W A0 Z hZ
      let U := cycleEventAfter τ hshape W e
      change (e::(runCycleSchedule τ hK hshape W A0 n U).1).Pairwise _
      apply List.pairwise_cons.mpr
      constructor
      · intro f hf hrel
        have hvf := runCycleSchedule_valid τ hK hshape W A0 n U f hf
        have hbef := runCycleSchedule_before_contains τ hK hshape W A0 n U f hf
        have hmem : slotCircle τ f.seed∈cycleEventNodes τ hshape W e :=
          (actualReaderCycleNodes_mem_iff τ hshape W
            (flatProcessedRowDictionaryWithKnown τ hshape W A0 e.before) e.seed e.record
            (nextCycleEvent_valid τ hK hshape W A0 Z hZ).2 _).mpr hrel
        exact (cycleEvent_seed_frontier τ hshape W A0 f hvf).2
          (hbef (Finset.mem_union_right e.before hmem))
      · exact ih U

/-- Every preceding state remains a union of full actual mate components. -/
theorem runCycleSchedule_before_closed (n : ℕ) (Z : Finset (TraceCircleIndex τ))
    (hclosed : NodesClosed (mateCircleSetoid W) Z) :
    ∀ e∈(runCycleSchedule τ hK hshape W A0 n Z).1,
      NodesClosed (mateCircleSetoid W) e.before := by
  induction n generalizing Z with
  | zero =>
    simp only [runCycleSchedule,List.not_mem_nil,false_implies]
    intro e
    trivial
  | succ n ih =>
    by_cases hZ : Z=Finset.univ
    · simp only [runCycleSchedule,dite_eq_left hZ,List.not_mem_nil,false_implies]
      intro e
      trivial
    · simp only [runCycleSchedule,dite_eq_right hZ]
      intro e he
      rcases List.mem_cons.mp he with he|he
      · subst e
        exact hclosed
      · exact ih _ (cycleEventAfter_closed τ hshape W A0 _
          (nextCycleEvent_valid τ hK hshape W A0 Z hZ) hclosed) e he

/-- The empty initial state is complete after the common physical-node fuel. -/
theorem runCycleSchedule_from_empty_terminal :
    (runCycleSchedule τ hK hshape W A0 (Fintype.card (TraceCircleIndex τ)) ∅).2=Finset.univ :=
  runCycleSchedule_terminates τ hK hshape W A0 _ _ (by simp)

end
end EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace

end
