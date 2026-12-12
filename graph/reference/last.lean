import graph.last.initialized_unknown_source
import graph.critical.last_tree_invariants
import graph.varying.prefix
import graph.critical.last_source_candidates
import graph.reference.tagged_directions
import graph.critical.last_next_address
import graph.varying.reference_raw_cut
import graph.varying.reference
import graph.varying.word
import graph.core.prefix_tree

/-!
# Last

This module collects the following parts, each in its own section:

- `last_raw_mode`: The actual general LAST event mode is inferred before tree reads
- `last_source_candidates`: General actual LAST candidate transport from sparse reference records
- `last_next_address`: General source and entering addresses from the actual reference dictionary
- `last_ordinary_read`: One actual general reference ordinary read reconstructs both rows
-/

/-! ## `last_raw_mode` -/

section

/-! # The actual general LAST event mode is inferred before tree reads

Known clean blocks are saturated. Every unknown selected source is R and
has its literal left entry after all S blocks are initialized. The raw
boundary mode test then needs tags and decoded addresses only, without C0.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

theorem reference_last_clean_mode_iff_raw {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (X : PrefixRevealState k)
    (hX : PrefixRevealValid ts d p h W X)
    (hMiddleKnown : ∀ i, MiddleBlockStep p i → i ∈ X.knownBlocks)
    (hsat : KnownCleanSaturated ts d p h X.knownBlocks (prefixDecodedRows ts X.decodedRows))
    (E : Finset (SquareOccurrence (Shapes ts)))
    (hE : ∀ b, b ∉ E ↔ RegularSquare ts p b)
    (b : SquareOccurrence (Shapes ts))
    (hn : nextUndecodedRow ts (regularLastRows ts p) (C0chronologicalRank ts E)
      (prefixDecodedRows ts X.decodedRows) = some b)
    (i : Fin k) (a : Fin (Shapes ts i).squares) (t : RowFiber ts ⟨i,a⟩)
    (hm : W.mate (rowFiberSlot ts b (C0canonicalEnter ts E b)) = rowFiberSlot ts ⟨i,a⟩ t) :
    ChronologicalCleanBlockMode ts p (prefixDecodedRows ts X.decodedRows) i b.1 ↔
      RawPrefixCleanMode (FirstBlockStep p) (LastBlockStep p)
        (initialExceptionalTreeBlocks ts p) X i b.1 := by
  have hb := (Finset.mem_sdiff.mp (nextUndecodedRow_spec ts (regularLastRows ts p)
    (C0chronologicalRank ts E) (prefixDecodedRows ts X.decodedRows) b hn).1).2
  have hprior := next_regular_last_row_prior_decoded ts p E
    (prefixDecodedRows ts X.decodedRows) b hn
  have hnotKnown
      (hc : ChronologicalCleanBlockMode ts p (prefixDecodedRows ts X.decodedRows) i b.1) :
      b.1 ∉ X.knownBlocks := by
    intro hk
    have hlast := (chronological_last_clean_mode_iff_cleanLast ts d p h W
      (prefixDecodedRows ts X.decodedRows) hX.atomic b (C0canonicalEnter ts E b) hb
      hprior i a t hm).mp hc
    exact hb (hsat b.1 hk (Finset.mem_union_right _ hlast) b rfl)
  have hboundary (hk : b.1 ∉ X.knownBlocks) : (C0canonicalEnter ts E b).1.val < 2 := by
    have hl := (next_last_unknown_source_enter_left_of_middle_known ts d p h W X hX hMiddleKnown E hE b hn hk).1
    rw [hl]
    change 0 < 2
    omega
  constructor
  · intro hc
    have hk := hnotKnown hc
    exact ⟨hk,(chronological_last_boundary_mode_iff_raw ts d p h W X hX E b hn i a t hm
      (hboundary hk)).mp hc⟩
  · rintro ⟨hk,hr⟩
    exact (chronological_last_boundary_mode_iff_raw ts d p h W X hX E b hn i a t hm
      (hboundary hk)).mpr hr

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `last_source_candidates` -/

section

/-! # General actual LAST candidate transport from sparse reference records

Shared reference-cut component bytes determine directions. Initialization
covers every S block, so unknown source readiness is exactly its R tag.
No C0 or supplied next-address equality is used.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

/-- This actual candidate transport uses the sparse component projection,
not an assumed equality of the next source or an independently stored row list. -/
theorem reference_last_candidate_transport {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (q : TraceOverlapPattern (Shapes us))
    (hp : overlapMoment d p ≠ 0) (hq : overlapMoment d q ≠ 0)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (E : Finset (SquareOccurrence (Shapes ts))) (F : Finset (SquareOccurrence (Shapes us)))
    (hE : ∀ b, b ∉ E ↔ RegularSquare ts p b)
    (hF : ∀ b, b ∉ F ↔ RegularSquare us q b)
    (hdirs : actualReferenceTaggedDirections ts W = actualReferenceTaggedDirections us V)
    (S : Finset (RawRow k))
    (a : SquareOccurrence (Shapes ts)) (b : SquareOccurrence (Shapes us))
    (hi : a.1 = b.1) (hr : a.2.val = b.2.val)
    (he : C0rawExceptionalRows ts E a.1 = C0rawExceptionalRows us F b.1) :
    a ∈ regularLastRows ts p \ prefixDecodedRows ts S ↔
      b ∈ regularLastRows us q \ prefixDecodedRows us S := by
  have hretain : a ∉ E ↔ b ∉ F := by
    rw [← not_congr (mem_C0rawExceptionalRows ts E a),
      ← not_congr (mem_C0rawExceptionalRows us F b),he,hr]
  have hreg : RegularSquare ts p a ↔ RegularSquare us q b :=
    (hE a).symm.trans (hretain.trans (hF b))
  have hlast (ha : RegularSquare ts p a) : squareLast p a = a.1 ↔ squareLast q b = b.1 := by
    have hb := hreg.mp ha
    have hd : actualReferenceTaggedDirections ts W a.1 a.2.val =
        actualReferenceTaggedDirections us V b.1 b.2.val := by
      have hraw : rawRow a = rawRow b := Prod.ext hi hr
      exact (congrFun (congrFun hdirs a.1) a.2.val).trans
        (congrArg (fun z : RawRow k => actualReferenceTaggedDirections us V z.1 z.2) hraw)
    rw [actualReferenceTaggedDirections_at_regular_row ts d hp W a ha,
      actualReferenceTaggedDirections_at_regular_row us d hq V b hb] at hd
    exact decide_eq_decide.mp hd
  have hrow : rawRow a = rawRow b := Prod.ext hi hr
  rw [last_candidate_iff,last_candidate_iff]
  constructor
  · rintro ⟨ha,hal,haS⟩
    exact ⟨hreg.mp ha,(hlast ha).mp hal,hrow ▸ haS⟩
  · rintro ⟨hb,hbl,hbS⟩
    have ha := hreg.mpr hb
    exact ⟨ha,(hlast ha).mpr hbl,hrow.symm ▸ hbS⟩

theorem PrefixRevealValid.unknown_reference_lastBlockReady_iff_R {k : ℕ}
    {ts : Fin k → Quantitative.DerivationTree} {d : ℕ}
    {p : TraceOverlapPattern (Shapes ts)} {h : overlapMoment d p ≠ 0}
    {W : OverlapWickWitness p} {X : PrefixRevealState k}
    (hX : PrefixRevealValid ts d p h W X)
    (hMiddleKnown : ∀ i, MiddleBlockStep p i → i ∈ X.knownBlocks)
    (i : Fin k) (hi : i ∉ X.knownBlocks) :
    LastBlockReady ts p X.decodedRows i ↔ LastBlockStep p i := by
  constructor
  · rintro ⟨a,ha⟩
    exact hX.unknown_last_source_is_R_of_middle_known hMiddleKnown ⟨i,a⟩ (Finset.mem_sdiff.mp ha).1 hi
  · intro hR
    let a := encodedRootRow ts i
    refine ⟨a,(last_candidate_iff ts p X.decodedRows ⟨i,a⟩).mpr
      ⟨hX.unknown_block_regular i hi a,hR.1 a,?_⟩⟩
    intro ha
    exact hi (hX.raw_source_known (i,a.val) ha)

/-- Actual readiness agrees even when unrevealed original trees differ. -/
theorem reference_lastBlockReady_varying_word {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (q : TraceOverlapPattern (Shapes us))
    (hp : overlapMoment d p ≠ 0) (hq : overlapMoment d q ≠ 0)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (E : Finset (SquareOccurrence (Shapes ts))) (F : Finset (SquareOccurrence (Shapes us)))
    (hE : ∀ b, b ∉ E ↔ RegularSquare ts p b)
    (hF : ∀ b, b ∉ F ↔ RegularSquare us q b)
    (hR : ∀ i, LastBlockStep p i ↔ LastBlockStep q i)
    (hdirs : actualReferenceTaggedDirections ts W = actualReferenceTaggedDirections us V)
    (X : PrefixRevealState k)
    (hX : PrefixRevealValid ts d p hp W X) (hY : PrefixRevealValid us d q hq V X)
    (hMiddleP : ∀ i, MiddleBlockStep p i → i ∈ X.knownBlocks)
    (hMiddleQ : ∀ i, MiddleBlockStep q i → i ∈ X.knownBlocks)
    (hknown : ∀ i ∈ X.knownBlocks, ts i = us i)
    (he : ∀ i, C0rawExceptionalRows ts E i = C0rawExceptionalRows us F i)
    (i : Fin k) : LastBlockReady ts p X.decodedRows i ↔ LastBlockReady us q X.decodedRows i := by
  by_cases hi : i ∈ X.knownBlocks
  · have ht := hknown i hi
    have hsq : (Shapes ts i).squares = (Shapes us i).squares := by
      change (Cactus.encode (ts i)).squares = (Cactus.encode (us i)).squares
      rw [ht]
    constructor
    · rintro ⟨a,ha⟩
      let b : Fin (Shapes us i).squares := ⟨a.val,hsq ▸ a.isLt⟩
      exact ⟨b,(reference_last_candidate_transport ts us d p q hp hq W V E F hE hF hdirs
        X.decodedRows ⟨i,a⟩ ⟨i,b⟩ rfl rfl (he i)).mp ha⟩
    · rintro ⟨b,hb⟩
      let a : Fin (Shapes ts i).squares := ⟨b.val,hsq.symm ▸ b.isLt⟩
      exact ⟨a,(reference_last_candidate_transport ts us d p q hp hq W V E F hE hF hdirs
        X.decodedRows ⟨i,a⟩ ⟨i,b⟩ rfl rfl (he i)).mpr hb⟩
  · rw [hX.unknown_reference_lastBlockReady_iff_R hMiddleP i hi,hY.unknown_reference_lastBlockReady_iff_R hMiddleQ i hi]
    exact hR i

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `last_next_address` -/

section

/-! # General source and entering addresses from the actual reference dictionary

Source readiness, stopping, block, numeric row and entering slot are derived
from reference component bytes and a dictionary containing all S trees.
The source E forest is unchanged, and no C0 restriction is required.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

structure ReferenceLastParserPairData {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (q : TraceOverlapPattern (Shapes us))
    (hp : overlapMoment d p ≠ 0) (hq : overlapMoment d q ≠ 0)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (E : Finset (SquareOccurrence (Shapes ts))) (F : Finset (SquareOccurrence (Shapes us)))
    (X : PrefixRevealState k) : Prop where
  exceptionalLeft : ∀ b, b ∉ E ↔ RegularSquare ts p b
  exceptionalRight : ∀ b, b ∉ F ↔ RegularSquare us q b
  middleKnownLeft : ∀ i, MiddleBlockStep p i → i ∈ X.knownBlocks
  middleKnownRight : ∀ i, MiddleBlockStep q i → i ∈ X.knownBlocks
  lastTags : ∀ i, LastBlockStep p i ↔ LastBlockStep q i
  directions : actualReferenceTaggedDirections ts W = actualReferenceTaggedDirections us V
  validLeft : PrefixRevealValid ts d p hp W X
  validRight : PrefixRevealValid us d q hq V X
  knownTrees : ∀ i ∈ X.knownBlocks, ts i = us i
  rawExceptional : ∀ i, C0rawExceptionalRows ts E i = C0rawExceptionalRows us F i

section


theorem reference_nextLastRow_block_eq_varying_word {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (q : TraceOverlapPattern (Shapes us))
    (hp : overlapMoment d p ≠ 0) (hq : overlapMoment d q ≠ 0)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (E : Finset (SquareOccurrence (Shapes ts))) (F : Finset (SquareOccurrence (Shapes us)))
    (X : PrefixRevealState k)
    (H : ReferenceLastParserPairData ts us d p q hp hq W V E F X)
    (a : SquareOccurrence (Shapes ts)) (b : SquareOccurrence (Shapes us))
    (hn : nextLastRow ts p E X.decodedRows = some a)
    (hm : nextLastRow us q F X.decodedRows = some b) : a.1 = b.1 := by
  have hA := nextLastRow_block_min ts p E X.decodedRows a hn
  have hB := nextLastRow_block_min us q F X.decodedRows b hm
  have hready := reference_lastBlockReady_varying_word ts us d p q hp hq W V E F
    H.exceptionalLeft H.exceptionalRight H.lastTags H.directions X H.validLeft H.validRight
    H.middleKnownLeft H.middleKnownRight H.knownTrees H.rawExceptional
  have hab := hA.2 b.1 ((hready b.1).mpr hB.1)
  have hba := hB.2 a.1 ((hready a.1).mp hA.1)
  exact Fin.ext (by omega)

/-- Equality of actual raw next slots follows from shared metadata and
already revealed trees, including unknown block row0/left-port visits. -/
theorem reference_nextLastRow_raw_address_eq_varying_word {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (q : TraceOverlapPattern (Shapes us))
    (hp : overlapMoment d p ≠ 0) (hq : overlapMoment d q ≠ 0)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (E : Finset (SquareOccurrence (Shapes ts))) (F : Finset (SquareOccurrence (Shapes us)))
    (X : PrefixRevealState k)
    (H : ReferenceLastParserPairData ts us d p q hp hq W V E F X)
    (a : SquareOccurrence (Shapes ts)) (b : SquareOccurrence (Shapes us))
    (hn : nextLastRow ts p E X.decodedRows = some a)
    (hm : nextLastRow us q F X.decodedRows = some b) :
    rawSlot (rowFiberSlot ts a (C0canonicalEnter ts E a)) =
      rawSlot (rowFiberSlot us b (C0canonicalEnter us F b)) := by
  have hblock := reference_nextLastRow_block_eq_varying_word ts us d p q hp hq W V E F X H a b hn hm
  by_cases hI : a.1 ∈ X.knownBlocks
  · have ht : ts a.1 = us b.1 := (H.knownTrees a.1 hI).trans (congrArg us hblock)
    have hbI : b.1 ∈ X.knownBlocks := hblock ▸ hI
    have htb : ts b.1 = us b.1 := H.knownTrees b.1 hbI
    have ha := (nextUndecodedRow_spec ts (regularLastRows ts p) (C0chronologicalRank ts E)
      (prefixDecodedRows ts X.decodedRows) a hn).1
    have hb := (nextUndecodedRow_spec us (regularLastRows us q) (C0chronologicalRank us F)
      (prefixDecodedRows us X.decodedRows) b hm).1
    have hsa : a.2.val < (Shapes us a.1).squares := by
      change a.2.val < (Cactus.encode (us a.1)).squares
      rw [← H.knownTrees a.1 hI]
      exact a.2.isLt
    have hsb : b.2.val < (Shapes ts b.1).squares := by
      change b.2.val < (Cactus.encode (ts b.1)).squares
      have hbound := b.2.isLt
      change b.2.val < (Cactus.encode (us b.1)).squares at hbound
      simpa only [htb] using hbound
    let a' : SquareOccurrence (Shapes us) := ⟨a.1,⟨a.2.val,hsa⟩⟩
    let b' : SquareOccurrence (Shapes ts) := ⟨b.1,⟨b.2.val,hsb⟩⟩
    have ha' := (reference_last_candidate_transport ts us d p q hp hq W V E F H.exceptionalLeft
      H.exceptionalRight H.directions
      X.decodedRows a a' rfl rfl (H.rawExceptional a.1)).mp ha
    have hb' := (reference_last_candidate_transport ts us d p q hp hq W V E F H.exceptionalLeft
      H.exceptionalRight H.directions
      X.decodedRows b' b rfl rfl (H.rawExceptional b.1)).mpr hb
    have hminA := (nextUndecodedRow_spec ts (regularLastRows ts p) (C0chronologicalRank ts E)
      (prefixDecodedRows ts X.decodedRows) a hn).2 b' hb'
    have hminB := (nextUndecodedRow_spec us (regularLastRows us q) (C0chronologicalRank us F)
      (prefixDecodedRows us X.decodedRows) b hm).2 a' ha'
    have hArank := C0canonicalLocalRank_varying_word ts us E F a a'
      (H.knownTrees a.1 hI) rfl (H.rawExceptional a.1)
    have hBrank := C0canonicalLocalRank_varying_word ts us E F b' b htb rfl (H.rawExceptional b.1)
    have hleA : C0canonicalLocalRank ts E a ≤ C0canonicalLocalRank ts E b' := by
      unfold C0chronologicalRank at hminA
      change a.1.val * C0rankScale ts E + C0canonicalLocalRank ts E a ≤
        b.1.val * C0rankScale ts E + C0canonicalLocalRank ts E b' at hminA
      rw [hblock] at hminA
      omega
    have hleB : C0canonicalLocalRank us F b ≤ C0canonicalLocalRank us F a' := by
      unfold C0chronologicalRank at hminB
      change b.1.val * C0rankScale us F + C0canonicalLocalRank us F b ≤
        a.1.val * C0rankScale us F + C0canonicalLocalRank us F a' at hminB
      rw [hblock] at hminB
      omega
    have hranks : C0canonicalLocalRank ts E a = C0canonicalLocalRank ts E b' := by omega
    have hraw : a.2.val = b.2.val := by
      rcases a with ⟨i,r⟩
      rcases b with ⟨j,s⟩
      change i = j at hblock
      subst j
      have har := (last_candidate_iff ts p X.decodedRows ⟨i,r⟩).mp ha
      have hbr := (last_candidate_iff ts p X.decodedRows b').mp hb'
      exact congrArg Fin.val (C0canonicalLocalRank_injective_on_retained_block ts E i r b'.2
        ((H.exceptionalLeft _).mpr har.1) ((H.exceptionalLeft _).mpr hbr.1) hranks)
    exact C0canonicalEnter_varying_word ts us E F a b hblock ht hraw
      ((H.rawExceptional a.1).trans (congrArg (C0rawExceptionalRows us F) hblock))
  · have hbI : b.1 ∉ X.knownBlocks := by simpa only [← hblock] using hI
    have haz := next_last_unknown_source_row_zero_of_middle_known ts d p hp W X H.validLeft H.middleKnownLeft
      E H.exceptionalLeft a hn hI
    have hbz := next_last_unknown_source_row_zero_of_middle_known us d q hq V X H.validRight H.middleKnownRight
      F H.exceptionalRight b hm hbI
    have haenter := next_last_unknown_source_enter_left_of_middle_known ts d p hp W X H.validLeft H.middleKnownLeft
      E H.exceptionalLeft a hn hI
    have hbenter := next_last_unknown_source_enter_left_of_middle_known us d q hq V X H.validRight H.middleKnownRight
      F H.exceptionalRight b hm hbI
    have hcircle : (C0canonicalEnter ts E a).1.val = (C0canonicalEnter us F b).1.val := by
      rw [haenter.1,hbenter.1]
      rfl
    exact Prod.ext hblock (Prod.ext (haz.trans hbz.symm)
      (Prod.ext hcircle (haenter.2.trans hbenter.2.symm)))

end

/-- No word-dependent stopping index or terminating byte is stored. -/
theorem reference_nextLastRow_none_iff_varying_word {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (q : TraceOverlapPattern (Shapes us))
    (hp : overlapMoment d p ≠ 0) (hq : overlapMoment d q ≠ 0)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (E : Finset (SquareOccurrence (Shapes ts))) (F : Finset (SquareOccurrence (Shapes us)))
    (X : PrefixRevealState k) (H : ReferenceLastParserPairData ts us d p q hp hq W V E F X) :
    nextLastRow ts p E X.decodedRows = none ↔ nextLastRow us q F X.decodedRows = none := by
  rw [nextLastRow_none_iff,nextLastRow_none_iff]
  have hready := reference_lastBlockReady_varying_word ts us d p q hp hq W V E F
    H.exceptionalLeft H.exceptionalRight H.lastTags H.directions X H.validLeft H.validRight
    H.middleKnownLeft H.middleKnownRight H.knownTrees H.rawExceptional
  constructor
  · intro hn i hi
    exact hn i ((hready i).mpr hi)
  · intro hn i hi
    exact hn i ((hready i).mp hi)

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `last_ordinary_read` -/

section

/-! # One actual general reference ordinary read reconstructs both rows

Once the next source and actual entering mate have been derived, equal
first-touch tree bytes reveal both endpoint trees. The source recovered-cut
owner test determines the optional ternary branch and the actual mixed code
then reconstructs the full raw row pair and extended dictionary.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

theorem ordinary_reference_last_read_synchronized {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree) (d : ℕ)
    {p : TraceOverlapPattern (Shapes ts)} {q : TraceOverlapPattern (Shapes us)}
    (hp : overlapMoment d p ≠ 0) (hq : overlapMoment d q ≠ 0)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (E : Finset (SquareOccurrence (Shapes ts))) (F : Finset (SquareOccurrence (Shapes us)))
    (X : PrefixRevealState k)
    (htrees : knownTrees ts X.knownBlocks = knownTrees us X.knownBlocks)
    (hcut : ∀ i, prefixRawCuts ts (referenceVertexCuts ts W) i =
      prefixRawCuts us (referenceVertexCuts us V) i)
    (hmates : RawMatesAgree ts us W V X.decodedRows)
    (a : SquareOccurrence (Shapes ts)) (b : SquareOccurrence (Shapes us))
    (hn : nextLastRow ts p E X.decodedRows = some a)
    (hm : nextLastRow us q F X.decodedRows = some b)
    (hsource : rawSlot (rowFiberSlot ts a (C0canonicalEnter ts E a)) =
      rawSlot (rowFiberSlot us b (C0canonicalEnter us F b)))
    (henter : rawSlot (W.mate (rowFiberSlot ts a (C0canonicalEnter ts E a))) =
      rawSlot (V.mate (rowFiberSlot us b (C0canonicalEnter us F b))))
    (hbytes : treeRevealBytes ts X.knownBlocks
        (W.mate (rowFiberSlot ts a (C0canonicalEnter ts E a))).1.1 a.1 =
      treeRevealBytes us X.knownBlocks
        (W.mate (rowFiberSlot ts a (C0canonicalEnter ts E a))).1.1 a.1)
    (hcode : actualReferenceLastRootedCode ts d hp W a (C0canonicalEnter ts E a) =
      actualReferenceLastRootedCode us d hq V b (C0canonicalEnter us F b)) :
    let e := W.mate (rowFiberSlot ts a (C0canonicalEnter ts E a))
    let f := V.mate (rowFiberSlot us b (C0canonicalEnter us F b))
    rawRow a = rawRow b ∧
      rawRow (squareMate ts W a) = rawRow (squareMate us V b) ∧
      prefixRevealedNext X.knownBlocks e.1.1 a.1 = prefixRevealedNext X.knownBlocks f.1.1 b.1 ∧
      knownTrees ts (prefixRevealedNext X.knownBlocks e.1.1 a.1) =
        knownTrees us (prefixRevealedNext X.knownBlocks f.1.1 b.1) ∧
      RawMatesAgree ts us W V
        (insert (rawRow a) (insert (rawRow (squareMate ts W a)) X.decodedRows)) := by
  dsimp only
  let s := C0canonicalEnter ts E a
  let r := C0canonicalEnter us F b
  let e := W.mate (rowFiberSlot ts a s)
  let f := V.mate (rowFiberSlot us b r)
  have hblock : a.1 = b.1 := congrArg Prod.fst hsource
  have hrow : a.2.val = b.2.val := congrArg (fun z : RawSlot k => z.2.1) hsource
  have htarget : e.1.1 = f.1.1 := congrArg Prod.fst henter
  have hnewTrees : knownTrees ts (prefixRevealedNext X.knownBlocks e.1.1 a.1) =
      knownTrees us (prefixRevealedNext X.knownBlocks e.1.1 a.1) := by
    simpa only [prefixRevealedNext_eq_newTreeBlocks] using
      treeRevealBytes_faithful ts us X.knownBlocks e.1.1 a.1 htrees hbytes
  have hka : a.1 ∈ prefixRevealedNext X.knownBlocks e.1.1 a.1 := by simp [prefixRevealedNext]
  have hke : e.1.1 ∈ prefixRevealedNext X.knownBlocks e.1.1 a.1 := by simp [prefixRevealedNext]
  have hsourceTree : ts a.1 = us b.1 :=
    (tree_eq_of_knownTrees hnewTrees a.1 hka).trans (congrArg us hblock)
  have htargetTree : ts e.1.1 = us f.1.1 :=
    (tree_eq_of_knownTrees hnewTrees e.1.1 hke).trans (congrArg us htarget)
  obtain ⟨ha,hal,_⟩ := (last_candidate_iff ts p X.decodedRows a).mp
    (nextUndecodedRow_spec ts (regularLastRows ts p) (C0chronologicalRank ts E)
      (prefixDecodedRows ts X.decodedRows) a hn).1
  obtain ⟨hb,hbl,_⟩ := (last_candidate_iff us q X.decodedRows b).mp
    (nextUndecodedRow_spec us (regularLastRows us q) (C0chronologicalRank us F)
      (prefixDecodedRows us X.decodedRows) b hm).1
  have howner := sourceRowOwnerUncut_varying_word ts us (referenceVertexCuts ts W)
    (referenceVertexCuts us V) a b hsourceTree
    ((hcut a.1).trans (congrArg (prefixRawCuts us (referenceVertexCuts us V)) hblock)) hrow
  change ReferenceOwnerUncut ts W a ↔ ReferenceOwnerUncut us V b at howner
  have hc := hcode
  rw [actualReferenceLastRootedCode_eq_of_regular_last ts d hp W a ha hal,
    actualReferenceLastRootedCode_eq_of_regular_last us d hq V b hb hbl] at hc
  have hfull := raw_row_mates_eq_of_enter_and_referenceMixedCode ts us d hp hq W V a b ha hb
    hal hbl hsourceTree hrow s r (congrArg (fun z : RawSlot k => z.2.2.1) hsource)
    (congrArg (fun z : RawSlot k => z.2.2.2) hsource) henter htargetTree howner hc
  have hw := mate_slotSquare ts W (rowFiberSlot ts a s) ha
  have hv := mate_slotSquare us V (rowFiberSlot us b r) hb
  rw [slotSquare_rowFiberSlot] at hw hv
  have hpartner : rawRow (squareMate ts W a) = rawRow (squareMate us V b) := by
    calc
      _ = rawRow (slotSquare ts e) := (congrArg rawRow hw).symm
      _ = rawRow (slotSquare us f) :=
        Prod.ext htarget (congrArg (fun z : RawSlot k => z.2.1) henter)
      _ = _ := congrArg rawRow hv
  have hrows : rawRow a = rawRow b := Prod.ext hblock hrow
  refine ⟨hrows,hpartner,?_,?_,hmates.extend_pair a b ha hrows hsourceTree hpartner hfull⟩
  · rw [htarget,hblock]
  · exact hnewTrees.trans (congrArg (knownTrees us) (by rw [htarget,hblock]))

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
