import graph.vertical.initial.semantic_cycle_schedule
import graph.vertical.initial.cycle.tape_step_sync
import graph.vertical.initial.row.flag_transport

/-! # Actual finite schedules supply valid blocks, flags and target cost

The actual scheduler proves block validity and component separation itself.
Its event records therefore instantiate the concrete global flag writer and
target-cost bound with no validity/disjointness assumptions left over.
Initially decoded rows require no flags; the table is supported on the
existing normal-row alphabet after fixed original-slot reindexing.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport OriginalEstimatesProof RootSkeleton
open AlternatingCycle CycleWalk

variable {K : ℕ} (τ : Fin K → FramedShape)

noncomputable def cycleEventSeededBlock (hshape : ∀ b,ProperHorizontalShape (τ b))
    (W : RawPairing τ (fun _ => 0)) (A0 : Finset (RowOccurrence τ))
    (e : CycleScheduleEvent τ) : SeededBlock (TraceCircleIndex τ) :=
  ⟨flatProcessedRowDictionaryWithKnown τ hshape W A0 e.before,
    fullFlatPortEquiv τ hshape e.seed,e.record⟩

noncomputable def scheduledCycleBlocks (hK : 0< K) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (W : RawPairing τ (fun _ => 0)) (A0 : Finset (RowOccurrence τ))
    (n : ℕ) (Z : Finset (TraceCircleIndex τ)) : List (SeededBlock (TraceCircleIndex τ)) :=
  (runCycleSchedule τ hK hshape W A0 n Z).1.map (cycleEventSeededBlock τ hshape W A0)

noncomputable def scheduledCycleFlags (hK : 0< K) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (W : RawPairing τ (fun _ => 0)) (A0 : Finset (RowOccurrence τ))
    (n : ℕ) (Z : Finset (TraceCircleIndex τ)) : FlagTable (TraceCircleIndex τ×Bool) :=
  writeBlockFlags (scheduledCycleBlocks τ hK hshape W A0 n Z) (fun _ => none)

noncomputable def scheduledCycleTargets (hK : 0< K) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (W : RawPairing τ (fun _ => 0)) (A0 : Finset (RowOccurrence τ))
    (n : ℕ) (Z : Finset (TraceCircleIndex τ)) : List (TraceCircleIndex τ×Bool) :=
  totalBlockTargets (scheduledCycleBlocks τ hK hshape W A0 n Z)

theorem cycleEventSeededBlock_valid (hshape : ∀ b,ProperHorizontalShape (τ b))
    (W : RawPairing τ (fun _ => 0)) (A0 : Finset (RowOccurrence τ))
    (e : CycleScheduleEvent τ) (he : CycleEventValid τ hshape W A0 e) :
    (cycleEventSeededBlock τ hshape W A0 e).Valid (flatPhysicalPairing τ hshape W) := he.2

section
variable (hK : 0< K) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (W : RawPairing τ (fun _ => 0)) (A0 : Finset (RowOccurrence τ))
    (n : ℕ) (Z : Finset (TraceCircleIndex τ))

theorem scheduledCycleBlocks_valid :
    ∀ b∈scheduledCycleBlocks τ hK hshape W A0 n Z,b.Valid (flatPhysicalPairing τ hshape W) := by
  intro b hb
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hb
  exact cycleEventSeededBlock_valid τ hshape W A0 e
    (runCycleSchedule_valid τ hK hshape W A0 n Z e he)

theorem scheduledCycleBlocks_pairwise_actual :
    (scheduledCycleBlocks τ hK hshape W A0 n Z).Pairwise
      (fun b c => ¬(mateCircleSetoid W).r b.seed.1 c.seed.1) := by
  rw [scheduledCycleBlocks,List.pairwise_map]
  simpa only [cycleEventSeededBlock,fullFlatPortEquiv_fst] using
    runCycleSchedule_pairwise_components τ hK hshape W A0 n Z

theorem scheduledCycleBlocks_pairwise :
    (scheduledCycleBlocks τ hK hshape W A0 n Z).Pairwise
      (fun b c => ¬(mateNodeSetoid (flatPhysicalPairing τ hshape W)).r b.seed.1 c.seed.1) := by
  rw [flatPhysicalPairing_mateNodeSetoid]
  exact scheduledCycleBlocks_pairwise_actual τ hK hshape W A0 n Z

/-- Final table correctness holds for every actual unknown event query;
there is no supplied global flag oracle or block-separation premise. -/
theorem scheduledCycleFlags_local_conditions (e : CycleScheduleEvent τ)
    (he : e∈(runCycleSchedule τ hK hshape W A0 n Z).1)
    (a : (TraceCircleIndex τ×Bool)×(TraceCircleIndex τ×Bool)) (ha : a∈e.record.edges)
    (hk : flatProcessedRowDictionaryWithKnown τ hshape W A0 e.before a.1=none) :
    flagClose (scheduledCycleFlags τ hK hshape W A0 n Z) a.1=
      closeFlags (flatPhysicalPairing τ hshape W).val
        (flipPort (fullFlatPortEquiv τ hshape e.seed)) a.1 :=
  writeBlockFlags_local_conditions (flatPhysicalPairing τ hshape W)
    (scheduledCycleBlocks τ hK hshape W A0 n Z)
    (scheduledCycleBlocks_valid τ hK hshape W A0 n Z)
    (scheduledCycleBlocks_pairwise τ hK hshape W A0 n Z) (fun _ => none)
    (cycleEventSeededBlock τ hshape W A0 e) (List.mem_map.mpr ⟨e,he,rfl⟩) a ha hk

/-- Each scheduled event replays against the one FINAL global flag table
and its target prefix, preserving any later global target suffix. -/
theorem scheduledCycleFlags_replay_event (e : CycleScheduleEvent τ)
    (he : e∈(runCycleSchedule τ hK hshape W A0 n Z).1)
    (suffix : List (TraceCircleIndex τ×Bool)) :
    readSeededCycle (flatProcessedRowDictionaryWithKnown τ hshape W A0 e.before)
      (flagClose (scheduledCycleFlags τ hK hshape W A0 n Z))
      (fullFlatPortEquiv τ hshape e.seed) (fullFlatPortEquiv τ hshape (W.val e.seed))
      (e.record.targets++suffix)=some (e.record.edges,suffix) := by
  have h := writeBlockFlags_replay_event (flatPhysicalPairing τ hshape W)
    (scheduledCycleBlocks τ hK hshape W A0 n Z)
    (scheduledCycleBlocks_valid τ hK hshape W A0 n Z)
    (scheduledCycleBlocks_pairwise τ hK hshape W A0 n Z) (fun _ => none)
    (cycleEventSeededBlock τ hshape W A0 e) (List.mem_map.mpr ⟨e,he,rfl⟩)
    (flatProcessedRowDictionaryWithKnown_sound τ hshape W A0 e.before) suffix
  simpa only [cycleEventSeededBlock,flatPhysicalPairing_mate,scheduledCycleFlags] using h

theorem scheduledCycleTargets_length_le :
    (scheduledCycleTargets τ hK hshape W A0 n Z).length≤ mateCircleContinuationCost W :=
  actualBlockTargets_length_le_mateCircleContinuationCost τ hshape W
    (scheduledCycleBlocks τ hK hshape W A0 n Z)
    (scheduledCycleBlocks_valid τ hK hshape W A0 n Z)
    (scheduledCycleBlocks_pairwise_actual τ hK hshape W A0 n Z)

end

/-- Only the normal-row complement is supplied by the initial role packet.
Roots already belong to the base semantic known rows at every state. -/
noncomputable def cycleInitiallyKnownRows (R : Finset (RowOccurrence τ)) : Finset (RowOccurrence τ) :=
  Rᶜ

theorem not_mem_normal_mem_cycleInitiallyKnownRows (R : Finset (RowOccurrence τ))
    (a : RowOccurrence τ) (ha : a∉R) : a∈cycleInitiallyKnownRows τ R :=
  Finset.mem_compl.mpr ha

theorem root_mem_cycleKnownRows (R : Finset (RowOccurrence τ))
    (Z : Finset (TraceCircleIndex τ)) (b : Fin K) :
    (Sum.inr b : RowOccurrence τ)∈knownRowsWithProcessed τ (cycleInitiallyKnownRows τ R) Z :=
  Finset.mem_union_right _ (knownRowsFromProcessed_root τ Z b)

/-- Ports outside the actual normal row set never receive a flag. The
scheduler itself provides the full event family; no support is assumed. -/
theorem scheduledCycleFlags_supported_on_rows (hK : 0< K)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (W : RawPairing τ (fun _ => 0))
    (R : Finset (RowOccurrence τ)) (n : ℕ) (Z : Finset (TraceCircleIndex τ))
    (u : TraceCircleIndex τ×Bool) (hu : slotRow τ ((fullFlatPortEquiv τ hshape).symm u)∉R) :
    scheduledCycleFlags τ hK hshape W (cycleInitiallyKnownRows τ R) n Z u=none := by
  apply writeBlockFlags_supported_on_rows
    (fun v => slotRow τ ((fullFlatPortEquiv τ hshape).symm v)) R
    (scheduledCycleBlocks τ hK hshape W (cycleInitiallyKnownRows τ R) n Z) ?_ u hu
  intro b hb v hv
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hb
  let z := (fullFlatPortEquiv τ hshape).symm v
  have hz : slotRow τ z∈cycleInitiallyKnownRows τ R :=
    not_mem_normal_mem_cycleInitiallyKnownRows τ R (slotRow τ z) hv
  refine ⟨fullFlatPortEquiv τ hshape (W.val z),?_⟩
  have hh := flatProcessedRowDictionaryWithKnown_known_row τ hshape W
    (cycleInitiallyKnownRows τ R) e.before z (Finset.mem_union_left _ hz)
  simpa only [cycleEventSeededBlock,z,Equiv.apply_symm_apply] using hh

/-- The actual table is a member of the already budgeted supported row
flag type after fixed original-slot coordinate transport. -/
noncomputable def scheduledCycleSupportedRowFlags (hK : 0< K)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (W : RawPairing τ (fun _ => 0))
    (R : Finset (RowOccurrence τ)) (n : ℕ) (Z : Finset (TraceCircleIndex τ)) :
    SupportedRowFlagTable τ R := by
  refine ⟨fun z => scheduledCycleFlags τ hK hshape W (cycleInitiallyKnownRows τ R) n Z
    (fullFlatPortEquiv τ hshape z),?_⟩
  intro z hz
  apply scheduledCycleFlags_supported_on_rows τ hK hshape W R n Z (fullFlatPortEquiv τ hshape z)
  simpa only [Equiv.symm_apply_apply] using hz

/-- Genuine schedule outputs discharge both block premises of the full
J+L target ledger. Original k and its compatible literal marks are retained. -/
theorem completedScheduledCycleTargets_and_root_seed_cost_le
    (hK : 0< K) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (p : Pattern τ) (k : Fin K→ Fin 5) (hm : AllSectorMarked p k) (W : Pairing p k)
    (z : ∀ b,LiteralMark (τ b))
    (hk : ∀ b,CompatibleLiteralMark (τ b) (k b) (z b))
    (hM : (literalMarks τ z).Realized p) (hK1 : 1< K)
    (A0 : Finset (RowOccurrence τ)) (n : ℕ) (Z : Finset (TraceCircleIndex τ)) :
    (scheduledCycleTargets τ hK hshape (allRootsPairing p k hm W).val A0 n Z).length+
        (rootCrossSeedCopies (minimalPattern W (literalMarks τ z) hM)).card≤
      (∑ b : Fin K,(middleCircleClasses (minimalPattern W (literalMarks τ z) hM) b).card)+
        (∑ b : Fin K,circleLoss (minimalPattern W (literalMarks τ z) hM) b) :=
  completedBlockTargets_and_root_seed_cost_le τ hshape p k hm W z hk hM hK1
    (scheduledCycleBlocks τ hK hshape (allRootsPairing p k hm W).val A0 n Z)
    (scheduledCycleBlocks_valid τ hK hshape (allRootsPairing p k hm W).val A0 n Z)
    (scheduledCycleBlocks_pairwise_actual τ hK hshape (allRootsPairing p k hm W).val A0 n Z)

end EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
