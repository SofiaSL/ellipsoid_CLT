import graph.varying.word_tree_coverage
import graph.core.prefix_atomic_event
import graph.varying.joint_exceptional_packet
import graph.core.prefix_raw_state
import graph.chronological.clean_mode_complete

/-!
# Boundary mode

This module collects the following parts, each in its own section:

- `prefix_state`: Initialized invariants for a varying-word prefix parser
- `prefix_seed_images`: Literal seed images complete the varying-word entering decoder
- `boundary_mode`: A literal clean-mode test before the next receiver tree is read
-/

/-! ## `prefix_state` -/

section

/-!
# Initialized invariants for a varying-word prefix parser

The common parser state consists of literal decoded row addresses and a
set of revealed block trees. Its actual invariant derives the unknown-row0
availability and known target-block facts required by cross-word source and
entering-image reconstruction. At actual prefix termination every tree is
revealed. No future source address or whole-word equality is assumed.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

structure PrefixRevealState (k : ℕ) where
  knownBlocks : Finset (Fin k)
  decodedRows : Finset (RawRow k)

structure PrefixRevealValid {k : ℕ} (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (X : PrefixRevealState k) : Prop where
  initialized : initialExceptionalTreeBlocks ts p ⊆ X.knownBlocks
  rowsValid : ∀ z ∈ X.decodedRows, ∃ b : SquareOccurrence (Shapes ts), rawRow b = z
  regular : ∀ b ∈ prefixDecodedRows ts X.decodedRows, RegularSquare ts p b
  atomic : CleanBlockAtomicState ts d p h W (prefixDecodedRows ts X.decodedRows)
  sourceKnown : ∀ b ∈ prefixDecodedRows ts X.decodedRows, b.1 ∈ X.knownBlocks

noncomputable def initialPrefixRevealState {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts)) :
    PrefixRevealState k := ⟨initialExceptionalTreeBlocks ts p,∅⟩

theorem initialPrefixRevealState_valid {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) :
    PrefixRevealValid ts d p h W (initialPrefixRevealState ts p) := by
  refine ⟨fun _ hi => hi,?_,?_,?_,?_⟩
  · intro z hz
    exact False.elim (Finset.notMem_empty _ hz)
  · intro b hb
    have hh := (Finset.mem_filter.mp hb).2
    exact False.elim (Finset.notMem_empty _ hh)
  · simpa [initialPrefixRevealState,prefixDecodedRows] using cleanBlockAtomicState_empty ts d p h W
  · intro b hb
    have hh := (Finset.mem_filter.mp hb).2
    exact False.elim (Finset.notMem_empty _ hh)

/-- A decoded raw row already reveals its source tree, including when its
row was decoded as the inverse partner rather than selected as a source. -/
theorem PrefixRevealValid.raw_source_known {k : ℕ}
    {ts : Fin k → Quantitative.DerivationTree} {d : ℕ}
    {p : TraceOverlapPattern (Shapes ts)} {h : overlapMoment d p ≠ 0}
    {W : OverlapWickWitness p} {X : PrefixRevealState k}
    (hX : PrefixRevealValid ts d p h W X) (z : RawRow k) (hz : z ∈ X.decodedRows) :
    z.1 ∈ X.knownBlocks := by
  obtain ⟨b,hb⟩ := hX.rowsValid z hz
  have hm : b ∈ prefixDecodedRows ts X.decodedRows :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb.symm ▸ hz⟩
  have hk := hX.sourceKnown b hm
  exact (congrArg Prod.fst hb) ▸ hk

/-- Pair closure and complete row decoding reveal each actual mate's
containing tree. This fact is derived, rather than a parser hypothesis. -/
theorem PrefixRevealValid.raw_target_known {k : ℕ}
    {ts : Fin k → Quantitative.DerivationTree} {d : ℕ}
    {p : TraceOverlapPattern (Shapes ts)} {h : overlapMoment d p ≠ 0}
    {W : OverlapWickWitness p} {X : PrefixRevealState k}
    (hX : PrefixRevealValid ts d p h W X) (a : FourierSlotOccurrence (Shapes ts))
    (ha : rawRow (slotSquare ts a) ∈ X.decodedRows) :
    (W.mate a).1.1 ∈ X.knownBlocks := by
  have hb : slotSquare ts a ∈ prefixDecodedRows ts X.decodedRows :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩
  have hm := hX.atomic.1 (slotSquare ts a) hb
  have hk := hX.sourceKnown (squareMate ts W (slotSquare ts a)) hm
  have he := mate_slotSquare ts W a (hX.regular _ hb)
  exact (congrArg Sigma.fst he).symm ▸ hk

/-- An unrevealed block has no exceptional root row and no decoded row0.
Thus the next-source locality test is an initialized state invariant. -/
theorem PrefixRevealValid.unknown_row0_available {k : ℕ}
    {ts : Fin k → Quantitative.DerivationTree} {d : ℕ}
    {p : TraceOverlapPattern (Shapes ts)} {h : overlapMoment d p ≠ 0}
    {W : OverlapWickWitness p} {X : PrefixRevealState k}
    (hX : PrefixRevealValid ts d p h W X)
    (D : Finset (Vertex ts)) (hD : mateVertexCuts ts W = D)
    (j : Fin k) (hj : j ∉ X.knownBlocks) :
    (.inl 0 : ℕ ⊕ ℕ) ∉ prefixRawCuts ts D j ∧ (j,0) ∉ X.decodedRows := by
  constructor
  · intro hcut
    let b := prefixBoundaryRow ts j
    have hglobal : (.inl b : Vertex ts) ∈ D := by
      apply (mem_prefixRawCuts_iff ts D j (.inl b.2)).mp
      exact hcut
    have hnotReg : ¬RegularSquare ts p b := by
      intro hr
      have hn := (square_not_mem_mateVertexCuts_iff ts W b).mpr hr
      rw [hD] at hn
      exact hn hglobal
    have hE : b ∈ exceptionalSquareOccurrences p := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      by_contra hn
      exact hnotReg hn
    exact hj (hX.initialized (Finset.mem_image.mpr ⟨b,hE,rfl⟩))
  · intro hrow
    exact hj (hX.raw_source_known (j,0) hrow)

/-- Actual prefix termination means every regular non-F source row has
been decoded. No word-dependent terminal address is supplied. -/
theorem PrefixRevealValid.nonfirst_rows_decoded_at_none {k : ℕ}
    {ts : Fin k → Quantitative.DerivationTree} {d : ℕ}
    {p : TraceOverlapPattern (Shapes ts)} {h : overlapMoment d p ≠ 0}
    {W : OverlapWickWitness p} {X : PrefixRevealState k}
    (_hX : PrefixRevealValid ts d p h W X)
    (D : Finset (Vertex ts)) (hD : mateVertexCuts ts W = D)
    (hn : nextPrefixRow ts D (fun j => ¬FirstBlockStep p j) X.decodedRows = none)
    (b : SquareOccurrence (Shapes ts)) (hNF : ¬FirstBlockStep p b.1) (hb : RegularSquare ts p b) :
    b ∈ prefixDecodedRows ts X.decodedRows := by
  by_contra hm
  have hraw : rawRow b ∉ X.decodedRows := by
    intro hr
    exact hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr⟩)
  have hret : (.inl b : Vertex ts) ∉ D := by
    rw [← hD]
    exact (square_not_mem_mateVertexCuts_iff ts W b).mpr hb
  have hc : b ∈ prefixSourceRows ts D (fun j => ¬FirstBlockStep p j) \
      prefixDecodedRows ts X.decodedRows :=
    (prefix_candidate_iff ts D _ X.decodedRows b).mpr ⟨hNF,hret,hraw⟩
  exact ((nextPrefixRow_none_iff ts D _ X.decodedRows).mp hn b.1) ⟨b.2,hc⟩

/-- Initialized actual terminal dictionaries contain all trees, including
fully exceptional blocks and F blocks visited only through inverse mates. -/
theorem PrefixRevealValid.all_trees_at_none {k : ℕ}
    {ts : Fin k → Quantitative.DerivationTree} {d : ℕ}
    {p : TraceOverlapPattern (Shapes ts)} {h : overlapMoment d p ≠ 0}
    {W : OverlapWickWitness p} {X : PrefixRevealState k}
    (hX : PrefixRevealValid ts d p h W X)
    (D : Finset (Vertex ts)) (hD : mateVertexCuts ts W = D)
    (hn : nextPrefixRow ts D (fun j => ¬FirstBlockStep p j) X.decodedRows = none) :
    X.knownBlocks = Finset.univ := by
  apply all_blocks_revealed_of_nonfirst_regular_endpoints ts W X.knownBlocks hX.initialized
  intro b hNF hb
  have hm := hX.nonfirst_rows_decoded_at_none D hD hn b hNF hb
  exact ⟨hX.sourceKnown b hm,hX.sourceKnown _ (hX.atomic.1 b hm)⟩

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `prefix_seed_images` -/

section

/-!
# Literal seed images complete the varying-word entering decoder

Each actual prefix seed contributes one raw row address and its actual
entering mate. Equal finite seed records recover seed entering images
without assuming equal seed sets across words. Nonseed images are derived
from already decoded mates. Thus every next entering image is reconstructed
from the actual initialized prefix state and literal root metadata.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

noncomputable def prefixRawSeedImages {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (D : Finset (Vertex ts)) : Finset (RawRow k × RawSlot k) :=
  (prefixSeedRows ts D).image (fun b =>
    (rawRow b,rawSlot (W.mate (rowFiberSlot ts b (prefixCanonicalEnter ts D b)))))

theorem prefixRawSeedImages_card_le {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (D : Finset (Vertex ts)) :
    (prefixRawSeedImages ts W D).card ≤ (prefixSeedRows ts D).card := Finset.card_image_le

/-- A shared literal record identifies the actual matching seed row in the
other word, rather than assuming shared component numbering or roots. -/
theorem raw_seed_entering_mates_eq {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (Shapes ts)} {q : TraceOverlapPattern (Shapes us)}
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (D : Finset (Vertex ts)) (E : Finset (Vertex us))
    (hrecord : prefixRawSeedImages ts W D = prefixRawSeedImages us V E)
    (a : SquareOccurrence (Shapes ts)) (b : SquareOccurrence (Shapes us))
    (ha : a ∈ prefixSeedRows ts D) (hrow : rawRow a = rawRow b) :
    rawSlot (W.mate (rowFiberSlot ts a (prefixCanonicalEnter ts D a))) =
      rawSlot (V.mate (rowFiberSlot us b (prefixCanonicalEnter us E b))) := by
  have hm : (rawRow a,rawSlot (W.mate (rowFiberSlot ts a (prefixCanonicalEnter ts D a)))) ∈
      prefixRawSeedImages us V E := by
    rw [← hrecord]
    exact Finset.mem_image.mpr ⟨a,ha,rfl⟩
  obtain ⟨c,hc,he⟩ := Finset.mem_image.mp hm
  have hcb : c = b := rawRow_injective us ((congrArg Prod.fst he).trans hrow)
  subst c
  exact (congrArg Prod.snd he).symm

/-- Both next-source and entering-target raw addresses are derived from
initialized actual state, shared raw cuts, and the finite actual seed table.
This theorem has no supplied entering equality or decoder compatibility. -/
theorem nextPrefixRow_entering_mates_eq_varying_word {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree) (d : ℕ)
    {p : TraceOverlapPattern (Shapes ts)} {q : TraceOverlapPattern (Shapes us)}
    (hp : overlapMoment d p ≠ 0) (hNo : NoAdjacentFR p) (hNo' : NoAdjacentFR q)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (D : Finset (Vertex ts)) (E : Finset (Vertex us))
    (hD : mateVertexCuts ts W = D) (hE : mateVertexCuts us V = E)
    (X : PrefixRevealState k) (hX : PrefixRevealValid ts d p hp W X)
    (hknown : ∀ j ∈ X.knownBlocks, ts j = us j)
    (hcut : ∀ j, prefixRawCuts ts D j = prefixRawCuts us E j)
    (hrecord : prefixRawSeedImages ts W D = prefixRawSeedImages us V E)
    (hmates : ∀ (x : FourierSlotOccurrence (Shapes ts))
      (y : FourierSlotOccurrence (Shapes us)), rawSlot x = rawSlot y →
        rawRow (slotSquare ts x) ∈ X.decodedRows → rawSlot (W.mate x) = rawSlot (V.mate y))
    (a : SquareOccurrence (Shapes ts)) (b : SquareOccurrence (Shapes us))
    (hn : nextPrefixRow ts D (fun j => ¬FirstBlockStep p j) X.decodedRows = some a)
    (hm : nextPrefixRow us E (fun j => ¬FirstBlockStep p j) X.decodedRows = some b) :
    rawSlot (rowFiberSlot ts a (prefixCanonicalEnter ts D a)) =
      rawSlot (rowFiberSlot us b (prefixCanonicalEnter us E b)) ∧
    rawSlot (W.mate (rowFiberSlot ts a (prefixCanonicalEnter ts D a))) =
      rawSlot (V.mate (rowFiberSlot us b (prefixCanonicalEnter us E b))) := by
  have hunknown : ∀ j ∉ X.knownBlocks, ¬FirstBlockStep p j →
      (.inl 0 : ℕ ⊕ ℕ) ∉ prefixRawCuts ts D j ∧ (j,0) ∉ X.decodedRows := by
    intro j hj _
    exact hX.unknown_row0_available D hD j hj
  have hsource := nextPrefixRow_raw_address_eq_varying_word ts us D E
    (fun j => ¬FirstBlockStep p j) X.decodedRows X.knownBlocks hknown hcut hunknown a b hn hm
  by_cases ha : a ∈ prefixSeedRows ts D
  · have hrow : rawRow a = rawRow b :=
      Prod.ext (congrArg (fun z : RawSlot k => z.1) hsource)
        (congrArg (fun z : RawSlot k => z.2.1) hsource)
    exact ⟨hsource,raw_seed_entering_mates_eq ts us W V D E hrecord a b ha hrow⟩
  · exact nextPrefixRow_nonseed_entering_mates_eq ts us d hp hNo hNo' W V D E hD hE
      X.decodedRows X.knownBlocks hknown hcut hunknown hX.raw_source_known hX.raw_target_known
      hmates a b hn hm ha

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `boundary_mode` -/

section

/-!
# A literal clean-mode test before the next receiver tree is read

At a boundary entering slot the actual clean branch is equivalent to four
raw facts: target F tag, no exceptional row in its block, no decoded row in
its block, and current R tag. Cost equality is derived from the actual
row-closed first-reuse embedding, rather than read from unknown trees.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

def RawBoundaryCleanMode {k : ℕ} (F R : Fin k → Prop) (E : Finset (Fin k))
    (S : Finset (RawRow k)) (i j : Fin k) : Prop :=
  F i ∧ i ∉ E ∧ (∀ z ∈ S, z.1 ≠ i) ∧ R j

theorem regular_block_iff_not_initial {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    (i : Fin k) :
    (∀ r : Fin (Shapes ts i).squares, RegularSquare ts p ⟨i,r⟩) ↔
      i ∉ initialExceptionalTreeBlocks ts p := by
  constructor
  · intro hr hi
    obtain ⟨b,hb,he⟩ := Finset.mem_image.mp hi
    rcases b with ⟨j,r⟩
    change j = i at he
    subst j
    exact hr r (Finset.mem_filter.mp hb).2
  · intro hi r he
    apply hi
    exact Finset.mem_image.mpr ⟨⟨i,r⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩,rfl⟩

private theorem raw_untouched_iff {k : ℕ}
    {ts : Fin k → Quantitative.DerivationTree} {d : ℕ}
    {p : TraceOverlapPattern (Shapes ts)} {h : overlapMoment d p ≠ 0}
    {W : OverlapWickWitness p} {X : PrefixRevealState k}
    (hX : PrefixRevealValid ts d p h W X) (i : Fin k) :
    (∀ r : Fin (Shapes ts i).squares,
      (⟨i,r⟩ : SquareOccurrence (Shapes ts)) ∉ prefixDecodedRows ts X.decodedRows) ↔
      ∀ z ∈ X.decodedRows, z.1 ≠ i := by
  constructor
  · intro ht z hz he
    obtain ⟨b,hb⟩ := hX.rowsValid z hz
    have hm : b ∈ prefixDecodedRows ts X.decodedRows :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb.symm ▸ hz⟩
    have hi : b.1 = i := (congrArg Prod.fst hb).trans he
    rcases b with ⟨j,r⟩
    change j = i at hi
    subst j
    exact ht r hm
  · intro ht r hr
    have hz := (Finset.mem_filter.mp hr).2
    exact ht (i,r.val) hz rfl

/-- This complete boundary test is evaluated from raw metadata before
reading either unknown source/receiver tree. The actual prefix rank proves
all earlier non-F rows have already been decoded. -/
theorem chronological_boundary_mode_iff_raw {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (X : PrefixRevealState k)
    (hX : PrefixRevealValid ts d p h W X)
    (D : Finset (Vertex ts)) (hD : mateVertexCuts ts W = D)
    (b : SquareOccurrence (Shapes ts))
    (hn : nextPrefixRow ts D (fun j => ¬FirstBlockStep p j) X.decodedRows = some b)
    (i : Fin k) (r : Fin (Shapes ts i).squares) (t : RowFiber ts ⟨i,r⟩)
    (hm : W.mate (rowFiberSlot ts b (prefixCanonicalEnter ts D b)) = rowFiberSlot ts ⟨i,r⟩ t)
    (hboundary : (prefixCanonicalEnter ts D b).1.val < 2) :
    ChronologicalCleanBlockMode ts p (prefixDecodedRows ts X.decodedRows) i b.1 ↔
      RawBoundaryCleanMode (FirstBlockStep p) (LastBlockStep p)
        (initialExceptionalTreeBlocks ts p) X.decodedRows i b.1 := by
  have hn' : nextUndecodedRow ts (regularNonfirstRows ts D p) (prefixRank ts D)
      (prefixDecodedRows ts X.decodedRows) = some b := by
    simpa only [nextPrefixRow,prefixSourceRows_nonfirst] using hn
  have hchron : ∀ a ∈ regularNonfirstRows ts D p, ∀ b ∈ regularNonfirstRows ts D p,
      a.1 < b.1 → prefixRank ts D a < prefixRank ts D b := by
    intro a _ b _ hab
    exact prefixRank_lt_of_block_lt ts D a b hab
  have hprior := next_nonfirst_row_prior_decoded ts D W hD (prefixRank ts D)
    hchron (prefixDecodedRows ts X.decodedRows) b hn'
  have hb := (Finset.mem_sdiff.mp (nextUndecodedRow_spec ts
    (regularNonfirstRows ts D p) (prefixRank ts D) (prefixDecodedRows ts X.decodedRows) b hn').1).2
  constructor
  · rintro ⟨hF,hr,ht,hR,hcost⟩
    exact ⟨hF,(regular_block_iff_not_initial ts p i).mp hr,(raw_untouched_iff hX i).mp ht,hR⟩
  · rintro ⟨hF,hE,huntouched,hR⟩
    have hr := (regular_block_iff_not_initial ts p i).mpr hE
    have ht := (raw_untouched_iff hX i).mpr huntouched
    have hback : W.mate (rowFiberSlot ts ⟨i,r⟩ t) =
        rowFiberSlot ts b (prefixCanonicalEnter ts D b) := by
      have hh := congrArg W.mate hm
      rw [W.mate_involutive] at hh
      exact hh.symm
    have hclean := (cleanGoodFirstPositions_iff_R_of_boundary_first_touch ts d p h W i b.1
      hF hr (prefixDecodedRows ts X.decodedRows) hX.atomic.1 hprior ht r t b.2
      (prefixCanonicalEnter ts D b) hboundary hback).mpr hR
    have htarget : (W.mate (rowFiberSlot ts b (prefixCanonicalEnter ts D b))).1.1 = i :=
      congrArg (fun a : FourierSlotOccurrence (Shapes ts) => a.1.1) hm
    have hlast := (cleanLastPositions_iff_entering_target_cleanFirst ts d p h W
      (rowFiberSlot ts b (prefixCanonicalEnter ts D b)) i htarget).mpr hclean
    exact (chronological_clean_mode_iff_cleanLast ts d p h W
      (prefixDecodedRows ts X.decodedRows) hX.atomic b (prefixCanonicalEnter ts D b) hb
      hprior i r t hm).mpr hlast

/-- Equal literal tags, exceptional-block sets and decoded state determine
this branch identically across different tree words. -/
theorem RawBoundaryCleanMode_congr {k : ℕ}
    (F R F' R' : Fin k → Prop) (E E' : Finset (Fin k)) (S : Finset (RawRow k))
    (hF : ∀ i, F i ↔ F' i) (hR : ∀ i, R i ↔ R' i) (hE : E = E') (i j : Fin k) :
    RawBoundaryCleanMode F R E S i j ↔ RawBoundaryCleanMode F' R' E' S i j := by
  unfold RawBoundaryCleanMode
  rw [hF i,hR j,hE]

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
