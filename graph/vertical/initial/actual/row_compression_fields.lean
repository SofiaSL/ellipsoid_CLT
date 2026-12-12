import graph.vertical.initial.semantic_cycle_schedule
import graph.vertical.initial.global.cycle_trace
import graph.vertical.initial.scheduled_cycle_blocks
import graph.vertical.initial.root.seed_phase

/-!
# Row compression fields

This module collects the following parts, each in its own section:

- `dictionary_local_closure`: Actual metadata give local equality of the flat semantic dictionaries
- `cycle_trace`: The actual canonical cycle schedule supplies a complete replay trace
- `global_cycle_faithfulness`: Actual global compressed cycle data determine the full original pairing
- `row_tags_faithfulness`: The actual four ternary cells per normal row suffice globally
- `row_compression_data`: One actual row-metadata value for varying rooted patterns
- `row_compression_fields`: Equality of one actual metadata value recovers its shared literal fields
-/

/-! ## `dictionary_local_closure` -/

section

/-! # Actual metadata give local equality of the flat semantic dictionaries

Agreement of two genuine matchings over processed physical nodes first
saturates their old rows, with roots supplied by the checked initial phase.
The actual common role packet decodes initial known rows. These facts imply
equality of the flat dictionaries needed by generic cycle-trace replay.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport RootSkeleton
open RootedRolePacket

/-- The local-dictionary closure callback follows from the actual finite
row metadata. Its only evolving premise is mate agreement above Z. -/
theorem actualRolePacket_normalCodes_flatDictionary_local_closure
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
    (hprocessed : ∀ u : TraceCircleIndex τ×Bool,u.1∈Z →
      (flatPhysicalPairing τ hshape W.val).val u=(flatPhysicalPairing τ hshape V.val).val u) :
    flatProcessedRowDictionaryWithKnown τ hshape W.val A0 Z=
      flatProcessedRowDictionaryWithKnown τ hshape V.val A0 Z := by
  apply flatProcessedRowDictionaryWithKnown_eq_of_original_eq
  apply actualRolePacket_normalCodes_processedRowDictionaryWithKnown_eq p q W V hshape
    hpRepeat hqRepeat e hX hY address readRow hread hpacket R hRp hRq hRold hcode
    hroots A0 hA0 Z
  intro z hz
  apply (fullFlatPortEquiv τ hshape).injective
  have hh := hprocessed (fullFlatPortEquiv τ hshape z)
    (by simpa only [fullFlatPortEquiv_fst] using hz)
  calc
    fullFlatPortEquiv τ hshape (W.val.val z)=
        (flatPhysicalPairing τ hshape W.val).val (fullFlatPortEquiv τ hshape z) :=
      (flatPhysicalPairing_mate τ hshape W.val z).symm
    _=(flatPhysicalPairing τ hshape V.val).val (fullFlatPortEquiv τ hshape z) := hh
    _=fullFlatPortEquiv τ hshape (V.val.val z) := flatPhysicalPairing_mate τ hshape V.val z

end EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace

end

/-! ## `cycle_trace` -/

section

/-! # The actual canonical cycle schedule supplies a complete replay trace

The generic trace's frontier rule is the fixed original-slot frontier,
reindexed into physical Boolean ports. Actual event validity and the exact
scheduler state chain supply its constructors. All local callbacks use
literal known-row coverage and original physical coordinates.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport RootSkeleton
open AlternatingCycle CycleWalk

noncomputable def actualCycleNextSeed {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (Z : Finset (TraceCircleIndex τ)) :
    Option (TraceCircleIndex τ×Bool) :=
  (canonicalFrontier τ (knownRowsFromProcessed τ Z) Z).map (fullFlatPortEquiv τ hshape)

/-- The common canonical flat frontier always lies outside the processed
set; its choice does not inspect the unknown original matching. -/
theorem actualCycleNextSeed_outside {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (Z : Finset (TraceCircleIndex τ))
    (x : TraceCircleIndex τ×Bool) (hx : actualCycleNextSeed τ hshape Z=some x) : x.1∉Z := by
  cases hf : canonicalFrontier τ (knownRowsFromProcessed τ Z) Z with
  | none =>
    simp only [actualCycleNextSeed,hf,Option.map_none] at hx
    cases hx
  | some z =>
    have he : fullFlatPortEquiv τ hshape z=x := by
      simpa only [actualCycleNextSeed,hf,Option.map_some,Option.some.injEq] using hx
    have hm := (mem_frontierSlots τ _ Z z).mp
      (canonicalFrontier_some_mem τ _ Z z hf)
    rw [←he,fullFlatPortEquiv_fst]
    exact hm.2

/-- Every actual canonical frontier edge is known by the semantic
initial-plus-processed dictionary before the cycle writer starts. -/
theorem actualCycleNextSeed_known {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (W : RawPairing τ (fun _ => 0))
    (A0 : Finset (RowOccurrence τ)) (Z : Finset (TraceCircleIndex τ))
    (x : TraceCircleIndex τ×Bool) (hx : actualCycleNextSeed τ hshape Z=some x) :
    flatProcessedRowDictionaryWithKnown τ hshape W A0 Z x=
      some ((flatPhysicalPairing τ hshape W).val x) := by
  cases hf : canonicalFrontier τ (knownRowsFromProcessed τ Z) Z with
  | none =>
    simp only [actualCycleNextSeed,hf,Option.map_none] at hx
    cases hx
  | some z =>
    have he : fullFlatPortEquiv τ hshape z=x := by
      simpa only [actualCycleNextSeed,hf,Option.map_some,Option.some.injEq] using hx
    have hm := (mem_frontierSlots τ _ Z z).mp
      (canonicalFrontier_some_mem τ _ Z z hf)
    rw [←he,flatPhysicalPairing_mate]
    exact flatProcessedRowDictionaryWithKnown_base_known_row τ hshape W A0 Z z hm.1

/-- The original scheduler update is exactly the generic reader's computed
update, expressed through the event-to-block fixed reindexing. -/
theorem cycleEventAfter_eq_block_update {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (W : RawPairing τ (fun _ => 0))
    (A0 : Finset (RowOccurrence τ)) (e : CycleScheduleEvent τ) :
    cycleEventAfter τ hshape W e=
      processedCycleUpdate e.before (cycleEventSeededBlock τ hshape W A0 e).seed
        ((flatPhysicalPairing τ hshape W).val (cycleEventSeededBlock τ hshape W A0 e).seed)
        (cycleEventSeededBlock τ hshape W A0 e).record := by
  simp only [cycleEventAfter,cycleEventNodes,actualReaderCycleNodes,processedCycleUpdate,
    cycleEventSeededBlock,flatPhysicalPairing_mate]

/-- Every actual valid event chain gives the generic replay trace. This
uses no assumed finite decoder or externally supplied component cover. -/
theorem cycleScheduleChain_to_CycleTrace {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (W : RawPairing τ (fun _ => 0))
    (A0 : Finset (RowOccurrence τ)) (Z : Finset (TraceCircleIndex τ))
    (es : List (CycleScheduleEvent τ)) (U : Finset (TraceCircleIndex τ))
    (hchain : CycleScheduleChain τ hshape W Z es U)
    (hvalid : ∀ e∈es,CycleEventValid τ hshape W A0 e) :
    CycleTrace (flatPhysicalPairing τ hshape W)
      (flatProcessedRowDictionaryWithKnown τ hshape W A0) (actualCycleNextSeed τ hshape)
      Z (es.map (cycleEventSeededBlock τ hshape W A0)) U := by
  induction es generalizing Z with
  | nil =>
    change U=Z at hchain
    rw [hchain]
    exact CycleTrace.nil Z
  | cons e es ih =>
    obtain ⟨hbefore,htail⟩ := hchain
    subst Z
    have hv := hvalid e List.mem_cons_self
    have hvtail : ∀ f∈es,CycleEventValid τ hshape W A0 f :=
      fun f hf => hvalid f (List.mem_cons_of_mem _ hf)
    rw [List.map_cons]
    refine CycleTrace.cons e.before (cycleEventSeededBlock τ hshape W A0 e)
      (es.map (cycleEventSeededBlock τ hshape W A0)) U rfl ?_ ?_ ?_
    · change (canonicalFrontier τ (knownRowsFromProcessed τ e.before) e.before).map
        (fullFlatPortEquiv τ hshape)=some (fullFlatPortEquiv τ hshape e.seed)
      rw [hv.1]
      rfl
    · exact hv.2
    · rw [←cycleEventAfter_eq_block_update τ hshape W A0 e]
      exact ih (cycleEventAfter τ hshape W e) htail hvtail

/-- The concrete finite scheduler, with its actual output and final state,
is a generic cycle trace with the shared canonical seed rule. -/
theorem runCycleSchedule_cycleTrace {K : ℕ} (τ : Fin K → FramedShape)
    (hK : 0< K) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (W : RawPairing τ (fun _ => 0)) (A0 : Finset (RowOccurrence τ))
    (n : ℕ) (Z : Finset (TraceCircleIndex τ)) :
    CycleTrace (flatPhysicalPairing τ hshape W)
      (flatProcessedRowDictionaryWithKnown τ hshape W A0) (actualCycleNextSeed τ hshape)
      Z (scheduledCycleBlocks τ hK hshape W A0 n Z)
      (runCycleSchedule τ hK hshape W A0 n Z).2 :=
  cycleScheduleChain_to_CycleTrace τ hshape W A0 Z _ _
    (runCycleSchedule_chain τ hK hshape W A0 n Z)
    (runCycleSchedule_valid τ hK hshape W A0 n Z)

/-- Starting with no processed nodes and the common physical-node fuel
supplies a genuinely complete trace, rather than a coverage premise. -/
theorem runCycleSchedule_from_empty_complete_cycleTrace {K : ℕ}
    (τ : Fin K → FramedShape) (hK : 0< K) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (W : RawPairing τ (fun _ => 0)) (A0 : Finset (RowOccurrence τ)) :
    CycleTrace (flatPhysicalPairing τ hshape W)
      (flatProcessedRowDictionaryWithKnown τ hshape W A0) (actualCycleNextSeed τ hshape)
      ∅ (scheduledCycleBlocks τ hK hshape W A0 (Fintype.card (TraceCircleIndex τ)) ∅)
      Finset.univ := by
  have ht := runCycleSchedule_cycleTrace τ hK hshape W A0
    (Fintype.card (TraceCircleIndex τ)) ∅
  rw [runCycleSchedule_from_empty_terminal τ hK hshape W A0] at ht
  exact ht

end EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace

end

/-! ## `global_cycle_faithfulness` -/

section

/-! # Actual global compressed cycle data determine the full original pairing

The actual scheduler supplies complete traces, valid separated blocks and
constructed final flags. Its common frontier is independent of the unknown
pairing. Actual role packets and normal cells supply local dictionary
closure. Consequently no global decoder, seed cover, or per-cycle tape
length is assumed by the faithfulness theorem.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport RootSkeleton
open RootedRolePacket AlternatingCycle CycleWalk

/-- Actual common row metadata, root agreement, final flags and one complete
target tape determine the original raw pairing. The schedule and all its
coverage properties are constructed and proved in the imported modules. -/
theorem actual_row_metadata_flags_targets_determine_raw_pairing
    {K M N : ℕ} {τ : Fin K → FramedShape}
    (hK : 0< K) (p q : Pattern τ)
    (W : Pairing p (fun _ => 0)) (V : Pairing q (fun _ => 0))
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
    (hRcover : normalRows p⊆R)
    (hcode : normalComponentCode p W hshape hpRepeat R hRp=
      normalComponentCode q V hshape hqRepeat R hRq)
    (hroots : ∀ (b : Fin K) (s : Fin 4),
      W.val.val (fullRowSlot τ hshape (Sum.inr b) s)=
        V.val.val (fullRowSlot τ hshape (Sum.inr b) s))
    (hflags : scheduledCycleFlags τ hK hshape W.val (cycleInitiallyKnownRows τ R)
        (Fintype.card (TraceCircleIndex τ)) ∅=
      scheduledCycleFlags τ hK hshape V.val (cycleInitiallyKnownRows τ R)
        (Fintype.card (TraceCircleIndex τ)) ∅)
    (htargets : scheduledCycleTargets τ hK hshape W.val (cycleInitiallyKnownRows τ R)
        (Fintype.card (TraceCircleIndex τ)) ∅=
      scheduledCycleTargets τ hK hshape V.val (cycleInitiallyKnownRows τ R)
        (Fintype.card (TraceCircleIndex τ)) ∅) : W.val=V.val := by
  let A0 := cycleInitiallyKnownRows τ R
  let fuel := Fintype.card (TraceCircleIndex τ)
  let bs := scheduledCycleBlocks τ hK hshape W.val A0 fuel ∅
  let cs := scheduledCycleBlocks τ hK hshape V.val A0 fuel ∅
  have hA0 : A0⊆Finset.univ\normalRows p := by
    intro a ha
    have hnot : a∉R := Finset.mem_compl.mp ha
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ a,fun hn => hnot (hRcover hn)⟩
  have hRold : ∀ a : OldRow τ,(Sum.inl a : RowOccurrence τ)∈normalRows p → Sum.inl a∈R :=
    fun _ ha => hRcover ha
  have hlocal : ∀ Z,(∀ u : TraceCircleIndex τ×Bool,u.1∈Z →
      (flatPhysicalPairing τ hshape W.val).val u=(flatPhysicalPairing τ hshape V.val).val u) →
      flatProcessedRowDictionaryWithKnown τ hshape W.val A0 Z=
        flatProcessedRowDictionaryWithKnown τ hshape V.val A0 Z := by
    intro Z hz
    exact actualRolePacket_normalCodes_flatDictionary_local_closure p q W V hshape
      hpRepeat hqRepeat e hX hY address readRow hread hpacket R hRp hRq hRold hcode
      hroots A0 hA0 Z hz
  have hglobal : ∀ u : TraceCircleIndex τ×Bool,
      (flatPhysicalPairing τ hshape W.val).val u=(flatPhysicalPairing τ hshape V.val).val u := by
    refine complete_cycle_traces_same_code
      (flatPhysicalPairing τ hshape W.val) (flatPhysicalPairing τ hshape V.val)
      (flatProcessedRowDictionaryWithKnown τ hshape W.val A0)
      (flatProcessedRowDictionaryWithKnown τ hshape V.val A0)
      (actualCycleNextSeed τ hshape) (actualCycleNextSeed_outside τ hshape)
      (fun Z => flatProcessedRowDictionaryWithKnown_sound τ hshape W.val A0 Z)
      (fun Z => flatProcessedRowDictionaryWithKnown_sound τ hshape V.val A0 Z)
      (fun Z => actualCycleNextSeed_known τ hshape W.val A0 Z) hlocal
      (flagClose (scheduledCycleFlags τ hK hshape W.val A0 fuel ∅)) ∅ bs cs
      Finset.univ Finset.univ
      (runCycleSchedule_from_empty_complete_cycleTrace τ hK hshape W.val A0)
      (runCycleSchedule_from_empty_complete_cycleTrace τ hK hshape V.val A0)
      rfl rfl (by intro u hu; simp at hu) ?_ ?_ ?_
    · exact writeBlockFlags_local_conditions (flatPhysicalPairing τ hshape W.val) bs
        (scheduledCycleBlocks_valid τ hK hshape W.val A0 fuel ∅)
        (scheduledCycleBlocks_pairwise τ hK hshape W.val A0 fuel ∅) (fun _ => none)
    · rw [hflags]
      exact writeBlockFlags_local_conditions (flatPhysicalPairing τ hshape V.val) cs
        (scheduledCycleBlocks_valid τ hK hshape V.val A0 fuel ∅)
        (scheduledCycleBlocks_pairwise τ hK hshape V.val A0 fuel ∅) (fun _ => none)
    · exact htargets
  apply Subtype.ext
  apply Equiv.ext
  intro z
  apply (fullFlatPortEquiv τ hshape).injective
  calc
    fullFlatPortEquiv τ hshape (W.val.val z)=
        (flatPhysicalPairing τ hshape W.val).val (fullFlatPortEquiv τ hshape z) :=
      (flatPhysicalPairing_mate τ hshape W.val z).symm
    _=(flatPhysicalPairing τ hshape V.val).val (fullFlatPortEquiv τ hshape z) := hglobal _
    _=fullFlatPortEquiv τ hshape (V.val.val z) := flatPhysicalPairing_mate τ hshape V.val z

/-- The separately verified root-seed phase discharges root agreement, so
the final premise consists only of the constructed finite row metadata,
root seed records, one final flag table and one complete target tape. -/
theorem actual_packets_rootSeeds_flags_targets_determine_raw_pairing
    {K M N : ℕ} {τ : Fin K → FramedShape}
    (hK : 1< K) (p q : Pattern τ)
    (W : Pairing p (fun _ => 0)) (V : Pairing q (fun _ => 0))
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
    (hRcover : normalRows p⊆R)
    (hcode : normalComponentCode p W hshape hpRepeat R hRp=
      normalComponentCode q V hshape hqRepeat R hRq)
    (hseed : ∀ (b : Fin K) (hb : (Sum.inr b : RowOccurrence τ)∈R),
      rootSeedRecord W hshape b
          (normalComponentCode p W hshape hpRepeat R hRp ⟨Sum.inr b,hb⟩)=
        rootSeedRecord V hshape b
          (normalComponentCode q V hshape hqRepeat R hRq ⟨Sum.inr b,hb⟩))
    (hflags : scheduledCycleFlags τ (by omega : 0< K) hshape W.val (cycleInitiallyKnownRows τ R)
        (Fintype.card (TraceCircleIndex τ)) ∅=
      scheduledCycleFlags τ (by omega : 0< K) hshape V.val (cycleInitiallyKnownRows τ R)
        (Fintype.card (TraceCircleIndex τ)) ∅)
    (htargets : scheduledCycleTargets τ (by omega : 0< K) hshape W.val (cycleInitiallyKnownRows τ R)
        (Fintype.card (TraceCircleIndex τ)) ∅=
      scheduledCycleTargets τ (by omega : 0< K) hshape V.val (cycleInitiallyKnownRows τ R)
        (Fintype.card (TraceCircleIndex τ)) ∅) : W.val=V.val := by
  have hroots := actualRolePacket_rootSeeds_determine_all_roots p q W V hshape hK
    hpRepeat hqRepeat e hX hY address readRow hread hpacket R hRp hRq
    (fun _ hb => hRcover hb) hcode hseed
  exact actual_row_metadata_flags_targets_determine_raw_pairing (by omega) p q W V hshape
    hpRepeat hqRepeat e hX hY address readRow hread hpacket R hRp hRq hRcover hcode
    hroots hflags htargets

end EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace

end

/-! ## `row_tags_faithfulness` -/

section

/-! # The actual four ternary cells per normal row suffice globally

The constructed final flag table is supported on the normal row domain.
Its restricted four-cell tags therefore recover the entire original table,
then its flat reindexing. Substituting that consequence into the actual
faithfulness theorem leaves no unrestricted all-ports flag input.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport RootSkeleton
open RootedRolePacket AlternatingCycle CycleWalk

/-- Actual final flags are determined by the four ternary tags on R.
Outside R the table is proved unseen by the actual scheduler, and the fixed
flat/original equivalence transfers equality to every physical port. -/
theorem scheduledCycleFlags_eq_of_restricted_row_tags_eq
    {K : ℕ} (τ : Fin K → FramedShape) (hK : 0< K)
    (hshape : ∀ b,ProperHorizontalShape (τ b))
    (W V : RawPairing τ (fun _ => 0)) (R : Finset (RowOccurrence τ))
    (n : ℕ) (Z : Finset (TraceCircleIndex τ))
    (htags : restrictedRowFlagTags τ hshape R
        (scheduledCycleSupportedRowFlags τ hK hshape W R n Z).val=
      restrictedRowFlagTags τ hshape R
        (scheduledCycleSupportedRowFlags τ hK hshape V R n Z).val) :
    scheduledCycleFlags τ hK hshape W (cycleInitiallyKnownRows τ R) n Z=
      scheduledCycleFlags τ hK hshape V (cycleInitiallyKnownRows τ R) n Z := by
  have hh : scheduledCycleSupportedRowFlags τ hK hshape W R n Z=
      scheduledCycleSupportedRowFlags τ hK hshape V R n Z :=
    restrictedRowFlagTags_injective τ hshape R htags
  funext u
  have he := congrFun
    (congrArg (fun flags : SupportedRowFlagTable τ R => flags.val) hh)
    ((fullFlatPortEquiv τ hshape).symm u)
  change scheduledCycleFlags τ hK hshape W (cycleInitiallyKnownRows τ R) n Z
      (fullFlatPortEquiv τ hshape ((fullFlatPortEquiv τ hshape).symm u))=
    scheduledCycleFlags τ hK hshape V (cycleInitiallyKnownRows τ R) n Z
      (fullFlatPortEquiv τ hshape ((fullFlatPortEquiv τ hshape).symm u)) at he
  simpa only [Equiv.apply_symm_apply] using he

/-- The compressed inputs consist of actual packets, normal cells, root
seed records, four ternary tags per normal row, and one complete target
tape. All original mates are recovered without an extra all-rows flag
alphabet, supplied global decoder, or assumed cycle coverage. -/
theorem actual_packets_rootSeeds_rowTags_targets_determine_raw_pairing
    {K M N : ℕ} {τ : Fin K → FramedShape}
    (hK : 1< K) (p q : Pattern τ)
    (W : Pairing p (fun _ => 0)) (V : Pairing q (fun _ => 0))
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
    (hRcover : normalRows p⊆R)
    (hcode : normalComponentCode p W hshape hpRepeat R hRp=
      normalComponentCode q V hshape hqRepeat R hRq)
    (hseed : ∀ (b : Fin K) (hb : (Sum.inr b : RowOccurrence τ)∈R),
      rootSeedRecord W hshape b
          (normalComponentCode p W hshape hpRepeat R hRp ⟨Sum.inr b,hb⟩)=
        rootSeedRecord V hshape b
          (normalComponentCode q V hshape hqRepeat R hRq ⟨Sum.inr b,hb⟩))
    (htags : restrictedRowFlagTags τ hshape R
        (scheduledCycleSupportedRowFlags τ (by omega : 0< K) hshape W.val R
          (Fintype.card (TraceCircleIndex τ)) ∅).val=
      restrictedRowFlagTags τ hshape R
        (scheduledCycleSupportedRowFlags τ (by omega : 0< K) hshape V.val R
          (Fintype.card (TraceCircleIndex τ)) ∅).val)
    (htargets : scheduledCycleTargets τ (by omega : 0< K) hshape W.val (cycleInitiallyKnownRows τ R)
        (Fintype.card (TraceCircleIndex τ)) ∅=
      scheduledCycleTargets τ (by omega : 0< K) hshape V.val (cycleInitiallyKnownRows τ R)
        (Fintype.card (TraceCircleIndex τ)) ∅) : W.val=V.val := by
  exact actual_packets_rootSeeds_flags_targets_determine_raw_pairing hK p q W V hshape
    hpRepeat hqRepeat e hX hY address readRow hread hpacket R hRp hRq hRcover hcode hseed
    (scheduledCycleFlags_eq_of_restricted_row_tags_eq τ (by omega) hshape W.val V.val R
      (Fintype.card (TraceCircleIndex τ)) ∅ htags) htargets

end EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace

end

/-! ## `row_compression_data` -/

section

/-! # One actual row-metadata value for varying rooted patterns

Role enumeration and literal row addresses are canonical functions of the
fixed source family and the stored role support. The normal row domain is
recorded temporarily, but is recovered exactly from the constructed packet's
mate-graph domain. Thus it is not an independent counted row selector.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport RootSkeleton
open RootedRolePacket AlternatingCycle CycleWalk
open OriginalEstimatesProof.JointRowPartition

structure ActualRowCompressionInput {K : ℕ} (τ : Fin K → FramedShape) where
  pattern : Pattern τ
  pairing : Pairing pattern (fun _ => 0)
  repeated : ∀ A : Quotient pattern.square,rowFirst pattern A< rowLast pattern A

noncomputable def canonicalRoleEnumeration {K : ℕ} (τ : Fin K → FramedShape)
    (X : Finset (RowOccurrence τ)) : Fin X.card ≃ X :=
  (Fintype.equivFinOfCardEq (by simp)).symm

noncomputable def canonicalRowAddress {K : ℕ} (τ : Fin K → FramedShape) :
    RowOccurrence τ ≃ Fin (Fintype.card (RowOccurrence τ)) := Fintype.equivFin _

noncomputable def canonicalRowRead {K : ℕ} (τ : Fin K → FramedShape) :
    Fin (Fintype.card (RowOccurrence τ)) → RowOccurrence τ := (canonicalRowAddress τ).symm

@[simp] theorem canonicalRowRead_address {K : ℕ} (τ : Fin K → FramedShape)
    (a : RowOccurrence τ) : canonicalRowRead τ (canonicalRowAddress τ a)=a :=
  (canonicalRowAddress τ).symm_apply_apply a

/-- Only normal roots use this bit; old-row bits have a fixed value. -/
noncomputable def actualRootFreeBit {K : ℕ} {τ : Fin K → FramedShape} {p : Pattern τ}
    (W : Pairing p (fun _ => 0)) : RowOccurrence τ → Bool
  | Sum.inl _ => false
  | Sum.inr b => decide (RootTraceFree W b)

noncomputable def actualCompressionNormalCells {K : ℕ} (τ : Fin K → FramedShape)
    (hK : 0< K) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (p : Pattern τ) (W : Pairing p (fun _ => 0))
    (hrepeat : ∀ A : Quotient p.square,rowFirst p A< rowLast p A)
    (R : Finset (RowOccurrence τ)) (hR : R⊆normalRows p) : R → ExplorationRowCell :=
  fun a => (normalComponentCode p W hshape hrepeat R hR a,
    (restrictedRowFlagTags τ hshape R
      (scheduledCycleSupportedRowFlags τ hK hshape W.val R
        (Fintype.card (TraceCircleIndex τ)) ∅).val a,
      actualRootFreeBit W a.val))

structure ActualRowCompressionData {K : ℕ} (τ : Fin K → FramedShape) where
  support : Finset (RowOccurrence τ)
  packet : ActualPacket support.card (Fintype.card (RowOccurrence τ))
  normal : Finset (RowOccurrence τ)
  cells : normal → ExplorationRowCell

noncomputable def actualRowCompressionData {K : ℕ} (τ : Fin K → FramedShape)
    (hK : 0< K) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (input : ActualRowCompressionInput τ) : ActualRowCompressionData τ :=
  ⟨rootedRowRoleSupport input.pattern,
    actualRolePacket input.pattern hshape input.repeated
      (canonicalRoleEnumeration τ (rootedRowRoleSupport input.pattern)) rfl
      (canonicalRowAddress τ) input.pairing,
    normalRows input.pattern,
    actualCompressionNormalCells τ hK hshape input.pattern input.pairing input.repeated
      (normalRows input.pattern) (Finset.Subset.refl _)⟩

/-- A row is normal exactly when the finite packet supplies no mate edge
from its fixed first original port. This uses only stored packet data. -/
noncomputable def packetDecodedNormalRows {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (X : Finset (RowOccurrence τ))
    (packet : ActualPacket X.card (Fintype.card (RowOccurrence τ))) : Finset (RowOccurrence τ) :=
  Finset.univ.filter (fun a => ¬∃ y : FullSlots τ,
    packetMateGraph hshape (fun i => (canonicalRoleEnumeration τ X i).val)
      (canonicalRowRead τ) packet (fullRowSlot τ hshape a 0) y)

/-- Actual packet decoding recovers the exact normal cut. No second
selector equality or unknown quotient partition is used as a premise. -/
theorem packetDecodedNormalRows_actualRolePacket {K : ℕ}
    (τ : Fin K → FramedShape) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (p : Pattern τ) (W : Pairing p (fun _ => 0))
    (hrepeat : ∀ A : Quotient p.square,rowFirst p A< rowLast p A)
    (X : Finset (RowOccurrence τ)) (hX : rootedRowRoleSupport p=X) :
    packetDecodedNormalRows τ hshape X
      (actualRolePacket p hshape hrepeat (canonicalRoleEnumeration τ X) hX
        (canonicalRowAddress τ) W)=normalRows p := by
  ext a
  simp only [packetDecodedNormalRows,Finset.mem_filter,Finset.mem_univ,true_and]
  have hgraph : (∃ y : FullSlots τ,
      packetMateGraph hshape (fun i => (canonicalRoleEnumeration τ X i).val)
        (canonicalRowRead τ)
        (actualRolePacket p hshape hrepeat (canonicalRoleEnumeration τ X) hX
          (canonicalRowAddress τ) W) (fullRowSlot τ hshape a 0) y) ↔ a∉normalRows p := by
    constructor
    · rintro ⟨y,hy⟩
      have ht := ((packetMateGraph_actual p hshape hrepeat (canonicalRoleEnumeration τ X) hX
        (canonicalRowAddress τ) W (canonicalRowRead τ) (canonicalRowRead_address τ)
        (fullRowSlot τ hshape a 0) y).mp hy).1
      have hn := (classTouchesRoles_iff_row_not_normal p (canonicalRoleEnumeration τ X) hX
        (fullRowSlot τ hshape a 0)).mp ht
      simpa only [slotRow,fullRowSlot_row] using hn
    · intro hn
      have ht : ClassTouchesRoles p (canonicalRoleEnumeration τ X) (fullRowSlot τ hshape a 0) := by
        apply (classTouchesRoles_iff_row_not_normal p (canonicalRoleEnumeration τ X) hX
          (fullRowSlot τ hshape a 0)).mpr
        simpa only [slotRow,fullRowSlot_row] using hn
      exact ⟨W.val.val (fullRowSlot τ hshape a 0),
        (packetMateGraph_actual p hshape hrepeat (canonicalRoleEnumeration τ X) hX
          (canonicalRowAddress τ) W (canonicalRowRead τ) (canonicalRowRead_address τ)
          (fullRowSlot τ hshape a 0) _).mpr ⟨ht,rfl⟩⟩
  rw [hgraph]
  simp only [not_not]

/-- The explicit normal field of every actual metadata value is recoverable
from its support and packet, hence has no independent selector entropy. -/
theorem actualRowCompressionData_normal_recovered {K : ℕ}
    (τ : Fin K → FramedShape) (hK : 0< K) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (input : ActualRowCompressionInput τ) :
    (actualRowCompressionData τ hK hshape input).normal=
      packetDecodedNormalRows τ hshape (actualRowCompressionData τ hK hshape input).support
        (actualRowCompressionData τ hK hshape input).packet :=
  (packetDecodedNormalRows_actualRolePacket τ hshape input.pattern input.pairing
    input.repeated (rootedRowRoleSupport input.pattern) rfl).symm

/-- A common-support presentation makes dependent packet and row-code
fields comparable after the metadata has recovered their literal domains. -/
theorem actualRowCompressionData_eq_mk {K : ℕ}
    (τ : Fin K → FramedShape) (hK : 0< K) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (input : ActualRowCompressionInput τ) (X R : Finset (RowOccurrence τ))
    (hX : rootedRowRoleSupport input.pattern=X) (hR : normalRows input.pattern=R) :
    actualRowCompressionData τ hK hshape input=
      ⟨X,actualRolePacket input.pattern hshape input.repeated
          (canonicalRoleEnumeration τ X) hX (canonicalRowAddress τ) input.pairing,
        R,actualCompressionNormalCells τ hK hshape input.pattern input.pairing input.repeated R
          (fun a ha => by rw [←hR] at ha;exact ha)⟩ := by
  subst X
  subst R
  rfl

/-- Once literal domains agree, equality of the single metadata record
recovers its actual packet and all enriched row cells. -/
theorem actualRowCompressionData_mk_inj {K : ℕ} (τ : Fin K → FramedShape)
    (X R : Finset (RowOccurrence τ))
    (P Q : ActualPacket X.card (Fintype.card (RowOccurrence τ)))
    (f g : R → ExplorationRowCell)
    (h : (⟨X,P,R,f⟩ : ActualRowCompressionData τ)=⟨X,Q,R,g⟩) : P=Q ∧ f=g := by
  cases h
  exact ⟨rfl,rfl⟩

end EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace

end

/-! ## `row_compression_fields` -/

section

/-! # Equality of one actual metadata value recovers its shared literal fields

The original pattern is not an index of the code type. Equality of codes
first recovers the literal role support and normal domain; canonical
presentations then compare their actual packets and enriched row cells.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport RootSkeleton
open RootedRolePacket AlternatingCycle CycleWalk
open OriginalEstimatesProof.JointRowPartition

/-- A single actual metadata equality supplies every common-domain field
needed for row and root-prefix replay, for two possibly different patterns. -/
theorem actualRowCompressionData_eq_shared_fields {K : ℕ}
    (τ : Fin K → FramedShape) (hK : 0< K) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (left right : ActualRowCompressionInput τ)
    (hdata : actualRowCompressionData τ hK hshape left=
      actualRowCompressionData τ hK hshape right) :
    ∃ X R : Finset (RowOccurrence τ),
      ∃ hXL : rootedRowRoleSupport left.pattern=X,
      ∃ hXR : rootedRowRoleSupport right.pattern=X,
      ∃ hRL : normalRows left.pattern=R,
      ∃ hRR : normalRows right.pattern=R,
        actualRolePacket left.pattern hshape left.repeated
            (canonicalRoleEnumeration τ X) hXL (canonicalRowAddress τ) left.pairing=
          actualRolePacket right.pattern hshape right.repeated
            (canonicalRoleEnumeration τ X) hXR (canonicalRowAddress τ) right.pairing ∧
        actualCompressionNormalCells τ hK hshape left.pattern left.pairing left.repeated R
            (fun a ha => by rw [←hRL] at ha;exact ha)=
          actualCompressionNormalCells τ hK hshape right.pattern right.pairing right.repeated R
            (fun a ha => by rw [←hRR] at ha;exact ha) := by
  have hX : rootedRowRoleSupport left.pattern=rootedRowRoleSupport right.pattern :=
    congrArg ActualRowCompressionData.support hdata
  have hR : normalRows left.pattern=normalRows right.pattern :=
    congrArg ActualRowCompressionData.normal hdata
  let X := rootedRowRoleSupport left.pattern
  let R := normalRows left.pattern
  have hXL : rootedRowRoleSupport left.pattern=X := rfl
  have hXR : rootedRowRoleSupport right.pattern=X := hX.symm
  have hRL : normalRows left.pattern=R := rfl
  have hRR : normalRows right.pattern=R := hR.symm
  have hleft := actualRowCompressionData_eq_mk τ hK hshape left X R hXL hRL
  have hright := actualRowCompressionData_eq_mk τ hK hshape right X R hXR hRR
  have hf := actualRowCompressionData_mk_inj τ X R _ _ _ _
    (hleft.symm.trans (hdata.trans hright))
  exact ⟨X,R,hXL,hXR,hRL,hRR,hf.1,hf.2⟩

@[simp] theorem actualCompressionNormalCells_row_code {K : ℕ}
    (τ : Fin K → FramedShape) (hK : 0< K) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (p : Pattern τ) (W : Pairing p (fun _ => 0))
    (hrepeat : ∀ A : Quotient p.square,rowFirst p A< rowLast p A)
    (R : Finset (RowOccurrence τ)) (hR : R⊆normalRows p) (a : R) :
    (actualCompressionNormalCells τ hK hshape p W hrepeat R hR a).1=
      normalComponentCode p W hshape hrepeat R hR a := rfl

@[simp] theorem actualCompressionNormalCells_port_tags {K : ℕ}
    (τ : Fin K → FramedShape) (hK : 0< K) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (p : Pattern τ) (W : Pairing p (fun _ => 0))
    (hrepeat : ∀ A : Quotient p.square,rowFirst p A< rowLast p A)
    (R : Finset (RowOccurrence τ)) (hR : R⊆normalRows p) (a : R) :
    (actualCompressionNormalCells τ hK hshape p W hrepeat R hR a).2.1=
      restrictedRowFlagTags τ hshape R
        (scheduledCycleSupportedRowFlags τ hK hshape W.val R
          (Fintype.card (TraceCircleIndex τ)) ∅).val a := rfl

@[simp] theorem actualCompressionNormalCells_root_bit {K : ℕ}
    (τ : Fin K → FramedShape) (hK : 0< K) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (p : Pattern τ) (W : Pairing p (fun _ => 0))
    (hrepeat : ∀ A : Quotient p.square,rowFirst p A< rowLast p A)
    (R : Finset (RowOccurrence τ)) (hR : R⊆normalRows p) (a : R) :
    (actualCompressionNormalCells τ hK hshape p W hrepeat R hR a).2.2=
      actualRootFreeBit W a.val := rfl

end EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace

end
