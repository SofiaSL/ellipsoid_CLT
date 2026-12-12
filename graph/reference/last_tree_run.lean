import graph.reference.joint_degree
import graph.core.prefix_tree
import graph.reference.last
import graph.varying.reference
import graph.varying.reference_raw_cut
import graph.local_middle_support_recovery
import graph.last.general
import graph.last.initialized_unknown_source
import graph.critical.reference_owner_budget

/-!
# Last tree run

This module collects the following parts, each in its own section:

- `tree_initialization`: The general saved-reference initial tree dictionary
- `last_state_history`: Actual decoded-state histories for the reference LAST parser
- `last_next_entering`: Actual next entering mates from the shared reference LAST parser state
- `last_mode_sync`: Actual next image and mode synchronization for the reference parser
- `last_tree_run`: The actual general saved-reference LAST stream and its exact allocation
-/

/-! ## `tree_initialization` -/

section

/-! # The general saved-reference initial tree dictionary

Every S source tree is revealed by its exceptional row or saved source slot.
Saved mate blocks are also ordinary unmatched blocks. Initial reads therefore
consume actual unmatched coefficient trees and preserve clean saturation.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

noncomputable def referenceSourceTreeBlocks {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts)) : Finset (Fin k) :=
  (criticalReferenceSlots p).image (fun x => x.1.1)

noncomputable def referenceMateTreeBlocks {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) : Finset (Fin k) :=
  (criticalReferenceSlots p).image (fun x => (W.mate x).1.1)

noncomputable def initialReferenceTreeBlocks {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) : Finset (Fin k) :=
  initialExceptionalTreeBlocks ts p ∪ referenceSourceTreeBlocks ts p ∪ referenceMateTreeBlocks ts W

theorem middle_block_mem_initialReferenceTreeBlocks {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    {p : TraceOverlapPattern (Shapes ts)} (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (i : Fin k) (hi : MiddleBlockStep p i) :
    i ∈ initialReferenceTreeBlocks ts W := by
  rcases middle_block_exceptional_or_reference ts d p h i hi with ⟨b,hb⟩ | ⟨x,hx,hxi⟩
  · exact Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨⟨i,b⟩,hb,rfl⟩))
  · exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨x,hx,hxi⟩))

theorem middle_block_cleanUnpaired {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    {p : TraceOverlapPattern (Shapes ts)} (h : overlapMoment d p ≠ 0)
    (i : Fin k) (hi : MiddleBlockStep p i) : i ∈ cleanUnpairedPositions ts d p h := by
  apply Finset.mem_sdiff.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  intro hc
  rcases Finset.mem_union.mp hc with hc | hc
  · exact hi.1 ((mem_goodFirstPositions ts p i).mp (cleanGoodFirstPositions_subset ts p hc)).1
  · obtain ⟨j,hj,hji⟩ := Finset.mem_image.mp hc
    have hF := ((mem_goodFirstPositions ts p j).mp (cleanGoodFirstPositions_subset ts p hj)).1
    have hR := (nonexceptional_firstReuseReceiver_spec ts d p h j hF
      ((mem_goodFirstPositions ts p j).mp (cleanGoodFirstPositions_subset ts p hj)).2).1
    exact hi.2 (hji ▸ hR)

theorem reference_source_block_unpaired {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    {p : TraceOverlapPattern (Shapes ts)} (h : overlapMoment d p ≠ 0)
    (x : FourierSlotOccurrence (Shapes ts)) (hx : x ∈ criticalReferenceSlots p) :
    x.1.1 ∈ cleanUnpairedPositions ts d p h := by
  exact middle_block_cleanUnpaired ts d h x.1.1 (Finset.mem_filter.mp hx).2.1

theorem initialReferenceTreeBlocks_subset_unpaired {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    {p : TraceOverlapPattern (Shapes ts)} (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) :
    initialReferenceTreeBlocks ts W ⊆ cleanUnpairedPositions ts d p h := by
  intro i hi
  rcases Finset.mem_union.mp hi with hi | hi
  · rcases Finset.mem_union.mp hi with hi | hi
    · exact initialExceptionalTreeBlocks_subset_unpaired ts d p h W hi
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
      exact reference_source_block_unpaired ts d h x hx
  · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
    exact (mate_cleanUnpairedPositions_iff ts d p h W x).mpr
      (reference_source_block_unpaired ts d h x hx)

theorem initialReferenceTreeBlocks_knownCleanSaturated {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    {p : TraceOverlapPattern (Shapes ts)} (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) :
    KnownCleanSaturated ts d p h (initialReferenceTreeBlocks ts W) ∅ := by
  intro i hi hc
  exact False.elim ((Finset.mem_sdiff.mp
    (initialReferenceTreeBlocks_subset_unpaired ts d h W hi)).2 hc)

noncomputable def initialReferenceRevealState {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) : PrefixRevealState k := ⟨initialReferenceTreeBlocks ts W,∅⟩

theorem initialReferenceRevealState_valid {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    {p : TraceOverlapPattern (Shapes ts)} (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) :
    PrefixRevealValid ts d p h W (initialReferenceRevealState ts W) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact Finset.subset_union_left.trans Finset.subset_union_left
  · intro z hz
    exact False.elim (Finset.notMem_empty _ hz)
  · intro b hb
    exact False.elim (Finset.notMem_empty _ (Finset.mem_filter.mp hb).2)
  · simpa [initialReferenceRevealState,prefixDecodedRows] using
      cleanBlockAtomicState_empty ts d p h W
  · intro b hb
    exact False.elim (Finset.notMem_empty _ (Finset.mem_filter.mp hb).2)

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `last_state_history` -/

section

/-! # Actual decoded-state histories for the reference LAST parser

All history facts used by the cross-word circle proof are derived from the
common raw decoded state, its valid atomic pair closure, the revealed tree
dictionary, and the actual exceptional/reference mate lookup.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

theorem RawMatesAgree.reference_symm {k : ℕ}
    {ts us : Fin k → Quantitative.DerivationTree}
    {p : TraceOverlapPattern (Shapes ts)} {q : TraceOverlapPattern (Shapes us)}
    {W : OverlapWickWitness p} {V : OverlapWickWitness q} {S : Finset (RawRow k)}
    (h : RawMatesAgree ts us W V S) : RawMatesAgree us ts V W S := by
  intro y x hyx hy
  have hrow : rawRow (slotSquare us y) = rawRow (slotSquare ts x) :=
    Prod.ext (congrArg (fun z : RawSlot k => z.1) hyx) (congrArg (fun z : RawSlot k => z.2.1) hyx)
  exact (h x y hyx.symm (hrow ▸ hy)).symm

/-- Literal lookup agreement plus the already known endpoint trees gives
exactly the actual known-edge object used in circle completion. -/
theorem rawKnownMateEdge_of_known_endpoint_blocks {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (Shapes ts)} {q : TraceOverlapPattern (Shapes us)}
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (I : Finset (Fin k)) (hknown : ∀ i ∈ I, ts i = us i)
    (x : FourierSlotOccurrence (Shapes ts)) (hs : x.1.1 ∈ I)
    (ht : (W.mate x).1.1 ∈ I)
    (hmates : ∀ y : FourierSlotOccurrence (Shapes us), rawSlot x = rawSlot y →
      rawSlot (W.mate x) = rawSlot (V.mate y)) : RawKnownMateEdge ts us W V x := by
  obtain ⟨y,hxy⟩ := rawSlot_exists_of_local_tree_eq ts us x (hknown _ hs)
  exact ⟨y,hxy,hknown _ hs,hknown _ ht,hmates y hxy⟩

/-- Actual atomic pair closure reveals a decoded row's target tree. -/
theorem rawKnownMateEdge_of_decoded_row {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree) (d : ℕ)
    {p : TraceOverlapPattern (Shapes ts)} {q : TraceOverlapPattern (Shapes us)}
    (hp : overlapMoment d p ≠ 0) (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (X : PrefixRevealState k) (hX : PrefixRevealValid ts d p hp W X)
    (hknown : ∀ i ∈ X.knownBlocks, ts i = us i)
    (hmates : RawMatesAgree ts us W V X.decodedRows)
    (x : FourierSlotOccurrence (Shapes ts)) (hx : rawRow (slotSquare ts x) ∈ X.decodedRows) :
    RawKnownMateEdge ts us W V x := by
  apply rawKnownMateEdge_of_known_endpoint_blocks ts us W V X.knownBlocks hknown x
    (hX.raw_source_known _ hx) (hX.raw_target_known x hx)
  exact fun y hxy => hmates x y hxy hx

/-- Exceptional source and mate blocks are in the actual initial dictionary. -/
theorem rawKnownMateEdge_of_exceptional_lookup {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree) (d : ℕ)
    {p : TraceOverlapPattern (Shapes ts)} {q : TraceOverlapPattern (Shapes us)}
    (hp : overlapMoment d p ≠ 0) (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (X : PrefixRevealState k) (hX : PrefixRevealValid ts d p hp W X)
    (hknown : ∀ i ∈ X.knownBlocks, ts i = us i)
    (hlookup : ∀ (x : FourierSlotOccurrence (Shapes ts)) (y : FourierSlotOccurrence (Shapes us)),
      rawSlot x = rawSlot y → ¬RegularSquare ts p (slotSquare ts x) →
        rawSlot (W.mate x) = rawSlot (V.mate y))
    (x : FourierSlotOccurrence (Shapes ts)) (hx : ¬RegularSquare ts p (slotSquare ts x)) :
    RawKnownMateEdge ts us W V x := by
  have hexc (z : FourierSlotOccurrence (Shapes ts))
      (hz : ¬RegularSquare ts p (slotSquare ts z)) : z.1.1 ∈ X.knownBlocks := by
    apply hX.initialized
    apply Finset.mem_image.mpr
    refine ⟨slotSquare ts z,?_,rfl⟩
    by_contra hn
    exact hz ((regularSquare_iff_not_exceptionalOccurrence ts p _).mpr hn)
  have hmexc : ¬RegularSquare ts p (slotSquare ts (W.mate x)) := by
    simpa only [RegularSquare,slotSquare,W.mate_square_class x] using hx
  apply rawKnownMateEdge_of_known_endpoint_blocks ts us W V X.knownBlocks hknown x
    (hexc x hx) (hexc _ hmexc)
  exact fun y hxy => hlookup x y hxy hx

/-- Saved source/mate endpoint blocks are initialized before any stream read. -/
theorem rawKnownMateEdge_of_reference_lookup {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (Shapes ts)} {q : TraceOverlapPattern (Shapes us)}
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (X : PrefixRevealState k) (hinit : initialReferenceTreeBlocks ts W ⊆ X.knownBlocks)
    (hknown : ∀ i ∈ X.knownBlocks, ts i = us i)
    (hlookup : ∀ (x : FourierSlotOccurrence (Shapes ts)) (y : FourierSlotOccurrence (Shapes us)),
      rawSlot x = rawSlot y → x ∈ criticalReferenceSlots p →
        rawSlot (W.mate x) = rawSlot (V.mate y))
    (x : FourierSlotOccurrence (Shapes ts)) (hx : x ∈ criticalReferenceSlots p) :
    RawKnownMateEdge ts us W V x := by
  have hs : x.1.1 ∈ X.knownBlocks := hinit (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x,hx,rfl⟩)))
  have ht : (W.mate x).1.1 ∈ X.knownBlocks :=
    hinit (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x,hx,rfl⟩))
  exact rawKnownMateEdge_of_known_endpoint_blocks ts us W V X.knownBlocks hknown x hs ht
    (fun y hxy => hlookup x y hxy hx)

/-- A strictly smaller forest rank remains smaller under the stable numeric
row tie-break, and hence under the actual chronological rank. -/
theorem C0chronologicalRank_lt_of_forest_rank_lt {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (E : Finset (SquareOccurrence (Shapes ts))) (i : Fin k)
    (a b : CriticalRowForest.Row (ts i) (directionExceptionalRows ts E i))
    (hba : CriticalRowForest.rank (ts i) (directionExceptionalRows ts E i) b <
      CriticalRowForest.rank (ts i) (directionExceptionalRows ts E i) a) :
    C0chronologicalRank ts E ⟨i,b.val⟩ < C0chronologicalRank ts E ⟨i,a.val⟩ := by
  have haE : (⟨i,a.val⟩ : SquareOccurrence (Shapes ts)) ∉ E :=
    fun he => a.property ((mem_directionExceptionalRows ts E i a.val).mpr he)
  have hbE : (⟨i,b.val⟩ : SquareOccurrence (Shapes ts)) ∉ E :=
    fun he => b.property ((mem_directionExceptionalRows ts E i b.val).mpr he)
  have hm := Nat.mul_le_mul_right ((Shapes ts i).squares+1) (Nat.succ_le_of_lt hba)
  have hb : b.val.val < (Shapes ts i).squares := b.val.isLt
  unfold C0chronologicalRank C0canonicalLocalRank
  rw [dite_eq_right hbE,dite_eq_right haE]
  change i.val*C0rankScale ts E +
    (CriticalRowForest.rank (ts i) (directionExceptionalRows ts E i) b * ((Shapes ts i).squares+1) + b.val.val) <
    i.val*C0rankScale ts E +
    (CriticalRowForest.rank (ts i) (directionExceptionalRows ts E i) a * ((Shapes ts i).squares+1) + a.val.val)
  simp only [Nat.succ_mul] at hm
  omega

/-- The actual least next source has already decoded every smaller LAST
forest row in its own original block. -/
theorem next_last_lower_forest_decoded {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (Shapes ts)) (E : Finset (SquareOccurrence (Shapes ts)))
    (X : PrefixRevealState k) (i : Fin k)
    (a b : CriticalRowForest.Row (ts i) (directionExceptionalRows ts E i))
    (hn : nextLastRow ts p E X.decodedRows = some ⟨i,a.val⟩)
    (hbr : RegularSquare ts p ⟨i,b.val⟩) (hbl : squareLast p ⟨i,b.val⟩ = i)
    (hba : CriticalRowForest.rank (ts i) (directionExceptionalRows ts E i) b <
      CriticalRowForest.rank (ts i) (directionExceptionalRows ts E i) a) :
    rawRow (⟨i,b.val⟩ : SquareOccurrence (Shapes ts)) ∈ X.decodedRows := by
  have hh := lower_rank_mem_decoded_of_next ts (regularLastRows ts p)
    (C0chronologicalRank ts E) (prefixDecodedRows ts X.decodedRows) ⟨i,a.val⟩ ⟨i,b.val⟩ hn
    ((mem_regularLastRows ts p _).mpr ⟨hbr,hbl⟩)
    (C0chronologicalRank_lt_of_forest_rank_lt ts E i a b hba)
  exact (Finset.mem_filter.mp hh).2

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `last_next_entering` -/

section

/-!
# Actual next entering mates from the shared reference LAST parser state

The source selector derives its raw source. Valid atomic state and its
revealed tree dictionary derive decoded edge histories. Exceptional and
saved-reference lookups derive initialized histories. Least chronological
rank derives all prior LAST and lower forest histories. Boundary and local
circle completion then derive the next entering mate before any read.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

private theorem reference_forest_left_entry_eq_boundary {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (i : Fin k)
    (E : Finset (Fin (Shapes ts i).squares)) (a : CriticalRowForest.Row (ts i) E)
    (hl : (CriticalRowForest.enter (ts i) E a).1 = (Shapes ts i).left) :
    rowFiberSlot ts ⟨i,a.val⟩ (CriticalRowForest.enter (ts i) E a) = criticalLeftBoundarySlot ts i := by
  have hr := rowForest_enter_left_forces_root ts i E a hl
  have hidx : (Shapes ts i).index a.val (CriticalRowForest.enter (ts i) E a).1 = 1 := by
    simpa only [hl,ite_eq_left hr] using
      (encoded_boundary_circle_index ts i (Shapes ts i).left (Or.inl rfl) a.val)
  have hz : (CriticalRowForest.enter (ts i) E a).2.val = 0 := by
    let nv : ℕ := (CriticalRowForest.enter (ts i) E a).2.val
    have hh : nv < (Shapes ts i).index a.val (CriticalRowForest.enter (ts i) E a).1 :=
      (CriticalRowForest.enter (ts i) E a).2.isLt
    change nv = 0
    omega
  apply rawSlot_injective ts
  exact Prod.ext rfl (Prod.ext (congrArg Fin.val hr) (Prod.ext (congrArg Fin.val hl) hz))

/-- This is a derived actual next-entering image, not a supplied decoder
hypothesis. The additional lookups are exactly actual sparse E/reference
packet data and decoded rows from the common state. -/
theorem reference_nextLastRow_entering_mates_eq_varying_word {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (q : TraceOverlapPattern (Shapes us))
    (hp : overlapMoment d p ≠ 0) (hq : overlapMoment d q ≠ 0)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (E : Finset (SquareOccurrence (Shapes ts))) (F : Finset (SquareOccurrence (Shapes us)))
    (X : PrefixRevealState k) (H : ReferenceLastParserPairData ts us d p q hp hq W V E F X)
    (hinitP : initialReferenceTreeBlocks ts W ⊆ X.knownBlocks)
    (hinitQ : initialReferenceTreeBlocks us V ⊆ X.knownBlocks)
    (hdecoded : RawMatesAgree ts us W V X.decodedRows)
    (hexLookupP : ∀ (x : FourierSlotOccurrence (Shapes ts)) (y : FourierSlotOccurrence (Shapes us)),
      rawSlot x = rawSlot y → ¬RegularSquare ts p (slotSquare ts x) →
        rawSlot (W.mate x) = rawSlot (V.mate y))
    (hexLookupQ : ∀ (y : FourierSlotOccurrence (Shapes us)) (x : FourierSlotOccurrence (Shapes ts)),
      rawSlot y = rawSlot x → ¬RegularSquare us q (slotSquare us y) →
        rawSlot (V.mate y) = rawSlot (W.mate x))
    (hrefLookupP : ∀ (x : FourierSlotOccurrence (Shapes ts)) (y : FourierSlotOccurrence (Shapes us)),
      rawSlot x = rawSlot y → x ∈ criticalReferenceSlots p →
        rawSlot (W.mate x) = rawSlot (V.mate y))
    (hrefLookupQ : ∀ (y : FourierSlotOccurrence (Shapes us)) (x : FourierSlotOccurrence (Shapes ts)),
      rawSlot y = rawSlot x → y ∈ criticalReferenceSlots q →
        rawSlot (V.mate y) = rawSlot (W.mate x))
    (a : SquareOccurrence (Shapes ts)) (b : SquareOccurrence (Shapes us))
    (hn : nextLastRow ts p E X.decodedRows = some a)
    (hm : nextLastRow us q F X.decodedRows = some b) :
    rawSlot (W.mate (rowFiberSlot ts a (C0canonicalEnter ts E a))) =
      rawSlot (V.mate (rowFiberSlot us b (C0canonicalEnter us F b))) := by
  have hknownQ (i : Fin k) (hi : i ∈ X.knownBlocks) : us i = ts i := (H.knownTrees i hi).symm
  have hdecodedQ := hdecoded.reference_symm
  have hexP := rawKnownMateEdge_of_exceptional_lookup ts us d hp W V X H.validLeft H.knownTrees hexLookupP
  have hexQ := rawKnownMateEdge_of_exceptional_lookup us ts d hq V W X H.validRight hknownQ hexLookupQ
  have hrefP := rawKnownMateEdge_of_reference_lookup ts us W V X hinitP H.knownTrees hrefLookupP
  have hrefQ := rawKnownMateEdge_of_reference_lookup us ts V W X hinitQ hknownQ hrefLookupQ
  have hraw := reference_nextLastRow_raw_address_eq_varying_word ts us d p q hp hq W V E F X H a b hn hm
  have hblock := reference_nextLastRow_block_eq_varying_word ts us d p q hp hq W V E F X H a b hn hm
  have ha := (mem_regularLastRows ts p a).mp (Finset.mem_sdiff.mp
    (nextUndecodedRow_spec ts (regularLastRows ts p) (C0chronologicalRank ts E)
      (prefixDecodedRows ts X.decodedRows) a hn).1).1
  have hb := (mem_regularLastRows us q b).mp (Finset.mem_sdiff.mp
    (nextUndecodedRow_spec us (regularLastRows us q) (C0chronologicalRank us F)
      (prefixDecodedRows us X.decodedRows) b hm).1).1
  have hpriorP (x : FourierSlotOccurrence (Shapes ts)) (hx : x.1.1 < a.1)
      (hr : RegularSquare ts p (slotSquare ts x)) (hl : squareLast p (slotSquare ts x) = x.1.1) :
      RawKnownMateEdge ts us W V x := by
    have hrow := next_regular_last_row_prior_decoded ts p E
      (prefixDecodedRows ts X.decodedRows) a hn (slotSquare ts x) hx hr hl
    exact rawKnownMateEdge_of_decoded_row ts us d hp W V X H.validLeft H.knownTrees hdecoded x
      (Finset.mem_filter.mp hrow).2
  have hpriorQ (y : FourierSlotOccurrence (Shapes us)) (hy : y.1.1 < b.1)
      (hr : RegularSquare us q (slotSquare us y)) (hl : squareLast q (slotSquare us y) = y.1.1) :
      RawKnownMateEdge us ts V W y := by
    have hrow := next_regular_last_row_prior_decoded us q F
      (prefixDecodedRows us X.decodedRows) b hm (slotSquare us y) hy hr hl
    exact rawKnownMateEdge_of_decoded_row us ts d hq V W X H.validRight hknownQ hdecodedQ y
      (Finset.mem_filter.mp hrow).2
  rcases a with ⟨i,r⟩
  rcases b with ⟨j,s⟩
  change i = j at hblock
  subst j
  let Ei := directionExceptionalRows ts E i
  let Fi := directionExceptionalRows us F i
  have hEi (u : Fin (Shapes ts i).squares) : u ∉ Ei ↔ RegularSquare ts p ⟨i,u⟩ := by
    simpa only [Ei,mem_directionExceptionalRows] using H.exceptionalLeft ⟨i,u⟩
  have hFi (u : Fin (Shapes us i).squares) : u ∉ Fi ↔ RegularSquare us q ⟨i,u⟩ := by
    simpa only [Fi,mem_directionExceptionalRows] using H.exceptionalRight ⟨i,u⟩
  let ar : CriticalRowForest.Row (ts i) Ei := ⟨r,(hEi r).mpr ha.1⟩
  let br : CriticalRowForest.Row (us i) Fi := ⟨s,(hFi s).mpr hb.1⟩
  rw [C0canonicalEnter_of_retained ts E i ar,C0canonicalEnter_of_retained us F i br] at hraw ⊢
  let x := rowFiberSlot ts ⟨i,ar.val⟩ (CriticalRowForest.enter (ts i) Ei ar)
  let y := rowFiberSlot us ⟨i,br.val⟩ (CriticalRowForest.enter (us i) Fi br)
  by_cases hleft : (CriticalRowForest.enter (ts i) Ei ar).1 = (Shapes ts i).left
  · have hx := reference_forest_left_entry_eq_boundary ts i Ei ar hleft
    have hy : y = criticalLeftBoundarySlot us i :=
      rawSlot_injective us (hraw.symm.trans (congrArg rawSlot hx))
    have hrroot : r = encodedRootRow ts i := rowForest_enter_left_forces_root ts i Ei ar hleft
    have hsroot : s = encodedRootRow us i := Fin.ext (congrArg
      (fun z : FourierSlotOccurrence (Shapes us) => z.1.2.1.val) hy)
    change rawSlot (W.mate x) = rawSlot (V.mate y)
    change x = criticalLeftBoundarySlot ts i at hx
    rw [hx,hy]
    apply raw_incoming_boundary_mates_eq_of_reference_history ts us d hp hq W V i
      (hrroot ▸ ha.1) (hsroot ▸ hb.1) (hrroot ▸ ha.2) (hsroot ▸ hb.2)
      hexP hexQ hrefP hrefQ hpriorP hpriorQ
  · have hleftQ : (CriticalRowForest.enter (us i) Fi br).1 ≠ (Shapes us i).left := by
      intro hh
      have hv := congrArg (fun z : RawSlot k => z.2.2.1) hraw
      have heq : (CriticalRowForest.enter (ts i) Ei ar).1.val = 0 :=
        hv.trans (congrArg Fin.val hh)
      exact hleft (Fin.ext heq)
    have hI : i ∈ X.knownBlocks := by
      by_contra hnI
      have hh := (next_last_unknown_source_enter_left_of_middle_known ts d p hp W X H.validLeft
        H.middleKnownLeft E H.exceptionalLeft ⟨i,r⟩ hn hnI).1
      rw [C0canonicalEnter_of_retained ts E i ar] at hh
      exact hleft hh
    have hswap := raw_circleSlotSwap_eq_of_local_tree_eq ts us x y hraw (H.knownTrees i hI)
    apply raw_canonical_nonboundary_entering_mates_eq ts us d hp hq W V i Ei Fi hEi hFi
      ar br ha.2 hb.2 hleft hleftQ hraw hswap hexP hexQ hrefP hrefQ hpriorP hpriorQ
    · intro c hc hcl t
      have hcraw := next_last_lower_forest_decoded ts p E X i ar c hn
        ((hEi c.val).mp c.property) hcl hc
      exact rawKnownMateEdge_of_decoded_row ts us d hp W V X H.validLeft H.knownTrees hdecoded
        (rowFiberSlot ts ⟨i,c.val⟩ t) hcraw
    · intro c hc hcl t
      have hcraw := next_last_lower_forest_decoded us q F X i br c hm
        ((hFi c.val).mp c.property) hcl hc
      exact rawKnownMateEdge_of_decoded_row us ts d hq V W X H.validRight hknownQ hdecodedQ
        (rowFiberSlot us ⟨i,c.val⟩ t) hcraw

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `last_mode_sync` -/

section

/-! # Actual next image and mode synchronization for the reference parser

The record contains common literal sparse metadata and the already decoded
state. Actual source selection, entering mates, mode, and clean orientation
ports are all derived. No next address, mode flag or future-tree agreement
is a record field.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

structure ReferenceLastParserRecord {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (q : TraceOverlapPattern (Shapes us))
    (hp : overlapMoment d p ≠ 0) (hq : overlapMoment d q ≠ 0)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (E : Finset (SquareOccurrence (Shapes ts))) (F : Finset (SquareOccurrence (Shapes us)))
    (X : PrefixRevealState k) : Prop extends ReferenceLastParserPairData ts us d p q hp hq W V E F X where
  firstTags : ∀ i, FirstBlockStep p i ↔ FirstBlockStep q i
  initialExceptional : initialExceptionalTreeBlocks ts p = initialExceptionalTreeBlocks us q
  rawCut : ∀ i, prefixRawCuts ts (referenceVertexCuts ts W) i =
    prefixRawCuts us (referenceVertexCuts us V) i
  initializedLeft : initialReferenceTreeBlocks ts W ⊆ X.knownBlocks
  initializedRight : initialReferenceTreeBlocks us V ⊆ X.knownBlocks
  decoded : RawMatesAgree ts us W V X.decodedRows
  saturatedLeft : KnownCleanSaturated ts d p hp X.knownBlocks (prefixDecodedRows ts X.decodedRows)
  saturatedRight : KnownCleanSaturated us d q hq X.knownBlocks (prefixDecodedRows us X.decodedRows)
  exceptionalLookupLeft : ∀ (x : FourierSlotOccurrence (Shapes ts))
    (y : FourierSlotOccurrence (Shapes us)), rawSlot x = rawSlot y →
      ¬RegularSquare ts p (slotSquare ts x) → rawSlot (W.mate x) = rawSlot (V.mate y)
  exceptionalLookupRight : ∀ (y : FourierSlotOccurrence (Shapes us))
    (x : FourierSlotOccurrence (Shapes ts)), rawSlot y = rawSlot x →
      ¬RegularSquare us q (slotSquare us y) → rawSlot (V.mate y) = rawSlot (W.mate x)
  referenceLookupLeft : ∀ (x : FourierSlotOccurrence (Shapes ts))
    (y : FourierSlotOccurrence (Shapes us)), rawSlot x = rawSlot y →
      x ∈ criticalReferenceSlots p → rawSlot (W.mate x) = rawSlot (V.mate y)
  referenceLookupRight : ∀ (y : FourierSlotOccurrence (Shapes us))
    (x : FourierSlotOccurrence (Shapes ts)), rawSlot y = rawSlot x →
      y ∈ criticalReferenceSlots q → rawSlot (V.mate y) = rawSlot (W.mate x)

theorem ReferenceLastParserRecord.dictionary_eq {k : ℕ}
    {ts us : Fin k → Quantitative.DerivationTree} {d : ℕ}
    {p : TraceOverlapPattern (Shapes ts)} {q : TraceOverlapPattern (Shapes us)}
    {hp : overlapMoment d p ≠ 0} {hq : overlapMoment d q ≠ 0}
    {W : OverlapWickWitness p} {V : OverlapWickWitness q}
    {E : Finset (SquareOccurrence (Shapes ts))} {F : Finset (SquareOccurrence (Shapes us))}
    {X : PrefixRevealState k} (H : ReferenceLastParserRecord ts us d p q hp hq W V E F X) :
    knownTrees ts X.knownBlocks = knownTrees us X.knownBlocks := by
  funext i
  by_cases hi : i ∈ X.knownBlocks
  · simp only [knownTrees,ite_eq_left hi,H.knownTrees i hi]
  · simp only [knownTrees,ite_eq_right hi]

/-- Every address, mate image, mode and normalized clean orientation port
is reconstructed before the next event's tree or symbol bytes are read. -/
theorem reference_nextLastRow_mode_synchronized {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (q : TraceOverlapPattern (Shapes us))
    (hp : overlapMoment d p ≠ 0) (hq : overlapMoment d q ≠ 0)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (E : Finset (SquareOccurrence (Shapes ts))) (F : Finset (SquareOccurrence (Shapes us)))
    (X : PrefixRevealState k) (H : ReferenceLastParserRecord ts us d p q hp hq W V E F X)
    (a : SquareOccurrence (Shapes ts)) (b : SquareOccurrence (Shapes us))
    (hn : nextLastRow ts p E X.decodedRows = some a)
    (hm : nextLastRow us q F X.decodedRows = some b) :
    let s := C0canonicalEnter ts E a
    let r := C0canonicalEnter us F b
    let e := W.mate (rowFiberSlot ts a s)
    let f := V.mate (rowFiberSlot us b r)
    rawSlot (rowFiberSlot ts a s) = rawSlot (rowFiberSlot us b r) ∧ rawSlot e = rawSlot f ∧
      (ChronologicalCleanBlockMode ts p (prefixDecodedRows ts X.decodedRows) e.1.1 a.1 ↔
        ChronologicalCleanBlockMode us q (prefixDecodedRows us X.decodedRows) f.1.1 b.1) ∧
      (ChronologicalCleanBlockMode ts p (prefixDecodedRows ts X.decodedRows) e.1.1 a.1 →
        s.1.val = 0 ∧ r.1.val = 0) := by
  dsimp only
  let s := C0canonicalEnter ts E a
  let r := C0canonicalEnter us F b
  let e := W.mate (rowFiberSlot ts a s)
  let f := V.mate (rowFiberSlot us b r)
  have hsource := reference_nextLastRow_raw_address_eq_varying_word ts us d p q hp hq W V E F X
    H.toReferenceLastParserPairData a b hn hm
  have henter := reference_nextLastRow_entering_mates_eq_varying_word ts us d p q hp hq W V E F X
    H.toReferenceLastParserPairData H.initializedLeft H.initializedRight H.decoded
    H.exceptionalLookupLeft H.exceptionalLookupRight H.referenceLookupLeft H.referenceLookupRight a b hn hm
  have hj : a.1 = b.1 := congrArg Prod.fst hsource
  have hi : e.1.1 = f.1.1 := congrArg Prod.fst henter
  let es : RowFiber ts ⟨e.1.1,e.1.2.1⟩ := ⟨e.1.2.2,e.2⟩
  let fs : RowFiber us ⟨f.1.1,f.1.2.1⟩ := ⟨f.1.2.2,f.2⟩
  have hc := reference_last_clean_mode_iff_raw ts d p hp W X H.validLeft H.middleKnownLeft
    H.saturatedLeft E H.exceptionalLeft a hn e.1.1 e.1.2.1 es (by rfl)
  have hd := reference_last_clean_mode_iff_raw us d q hq V X H.validRight H.middleKnownRight
    H.saturatedRight F H.exceptionalRight b hm f.1.1 f.1.2.1 fs (by rfl)
  have hmode : ChronologicalCleanBlockMode ts p (prefixDecodedRows ts X.decodedRows) e.1.1 a.1 ↔
      ChronologicalCleanBlockMode us q (prefixDecodedRows us X.decodedRows) f.1.1 b.1 := by
    rw [hc,hd]
    have heq := RawPrefixCleanMode_congr (FirstBlockStep p) (LastBlockStep p)
      (FirstBlockStep q) (LastBlockStep q) _ _ X H.firstTags H.lastTags H.initialExceptional e.1.1 a.1
    simpa only [hi,hj] using heq
  refine ⟨hsource,henter,hmode,?_⟩
  intro hclean
  have hk := (hc.mp hclean).1
  have hl := (hd.mp (hmode.mp hclean)).1
  have haz := next_last_unknown_source_enter_left_of_middle_known ts d p hp W X H.validLeft
    H.middleKnownLeft E H.exceptionalLeft a hn hk
  have hbz := next_last_unknown_source_enter_left_of_middle_known us d q hq V X H.validRight
    H.middleKnownRight F H.exceptionalRight b hm hl
  exact ⟨congrArg Fin.val haz.1,congrArg Fin.val hbz.1⟩

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `last_tree_run` -/

section

/-! # The actual general saved-reference LAST stream and its exact allocation

This instantiates the ordinary code with the genuine binary/optional ternary
reference symbol and reads the deduplicated literal reference dictionary.
All ordinary trees remain exactly the actual unmatched coefficient word;
whole clean packets retain their single normalized covariance weight.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

noncomputable def actualReferenceLastTreeRun {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) : PrefixTreeRunResult ts d p h W :=
  actualGeneralLastTreeRun ts d p h W (actualReferenceLastRootedCode ts d h W)
    (exceptionalSquareOccurrences p) (initialReferenceTreeBlocks ts W)

theorem actualReferenceLastTreeRun_all_trees {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) : (actualReferenceLastTreeRun ts d p h W).knownBlocks = Finset.univ := by
  exact actualGeneralLastTreeRun_all_trees ts d p h W _ _ _
    (Finset.subset_union_left.trans Finset.subset_union_left)

theorem actualReferenceLastTreeRun_trees_bag {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) :
    ((actualReferenceLastTreeRun ts d p h W).trees : Multiset Quantitative.DerivationTree) =
      revealedTreeBag ts (cleanUnpairedPositions ts d p h) := by
  exact actualGeneralLastTreeRun_trees_bag ts d p h W _ _ _
    (Finset.subset_union_left.trans Finset.subset_union_left)
    (initialReferenceTreeBlocks_subset_unpaired ts d h W)

theorem actualReferenceLastTreeRun_trees_cost {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) :
    ((actualReferenceLastTreeRun ts d p h W).trees.map Quantitative.DerivationTree.cost).sum =
      ∑ i ∈ cleanUnpairedPositions ts d p h, (ts i).cost := by
  exact actualGeneralLastTreeRun_trees_cost ts d p h W _ _ _
    (Finset.subset_union_left.trans Finset.subset_union_left)
    (initialReferenceTreeBlocks_subset_unpaired ts d h W)

theorem actualReferenceLastTreeRun_primary_cost_le {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) :
    2 * (actualReferenceLastTreeRun ts d p h W).compact.primary.length ≤
      ((actualReferenceLastTreeRun ts d p h W).trees.map Quantitative.DerivationTree.cost).sum := by
  rw [actualReferenceLastTreeRun_trees_cost]
  change 2 * (actualGeneralLastTreeRun ts d p h W _ _ _).compact.primary.length ≤ _
  rw [actualGeneralLastTreeRun_compact]
  exact actualGeneralLastAtomicRun_primary_cost_le ts d p h W _ _

theorem actualReferenceLastTreeRun_secondary_le {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) :
    (actualReferenceLastTreeRun ts d p h W).compact.secondary.length ≤
      4 * (exceptionalSquareOccurrences p).card + 4 * (criticalReferenceSlots p).card := by
  change (actualGeneralLastTreeRun ts d p h W _ _ _).compact.secondary.length ≤ _
  rw [actualGeneralLastTreeRun_compact]
  have hh := actualGeneralLastAtomicRun_secondary_support_le ts d p h W
    (actualReferenceLastRootedCode ts d h W) (exceptionalSquareOccurrences p)
  exact hh.trans (actualReferenceCanonicalRootedCodes_secondary_support_card_le ts d h W
    (exceptionalSquareOccurrences p))

theorem actualWickCoefficientWeight_le_referenceLast_extracted_streams {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {d m : ℕ} (hd : 0 < d)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (f : Quantitative.DerivationTree →₀ ℝ) {ρ : ℝ}
    (hcal : (m : ℝ) / (d : ℝ)^2 = ρ) (hρ : 1 / 8 ≤ ρ) (hρ1 : ρ ≤ 1) :
    (∏ i, |f (ts i)|) * actualWickLabelFactor ts d m p ≤
      (d : ℝ) * (8 : ℝ)^(dimensionDeficit ts p).toNat *
        (d : ℝ)^(-(dimensionDeficit ts p : ℝ)) *
        (((actualReferenceLastTreeRun ts d p h W).compact.clean.map normalizeTreeCleanPacket).map
          (normalizedCleanPacketWeight ρ f)).prod *
        extractedOrdinaryWordWeight ρ f (actualReferenceLastTreeRun ts d p h W).trees := by
  exact actualWickCoefficientWeight_le_generalLast_extracted_streams ts hd p h W
    (actualReferenceLastRootedCode ts d h W) (exceptionalSquareOccurrences p)
    (initialReferenceTreeBlocks ts W)
    (Finset.subset_union_left.trans Finset.subset_union_left)
    (initialReferenceTreeBlocks_subset_unpaired ts d h W) f hcal hρ hρ1

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
