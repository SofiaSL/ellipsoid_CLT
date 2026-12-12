import graph.core.prefix_tree
import graph.varying.boundary_mode
import graph.varying.reference_raw_cut
import graph.varying.word
import graph.varying.word_tree_coverage

/-!
# Prefix

This module collects the following parts, each in its own section:

- `prefix_atomic_state`: Actual one-step validity of the uniform prefix reveal state
- `prefix_clean_mode`: Every actual prefix event mode is determined before tree reads
- `prefix_mode_sync`: The actual varying-word prefix mode and boundary ports synchronize
- `prefix_ordinary_step`: Actual ordinary prefix reads synchronize the varying-word state
- `prefix_step_sync`: One actual varying-word prefix transition is reconstructed
- `prefix_run_view`: A literal view of the actual prefix tree run
-/

/-! ## `prefix_atomic_state` -/

section

/-!
# Actual one-step validity of the uniform prefix reveal state

The next raw state is formed from the actual atomic transition and the
observed entering-mate endpoints. Prefix validity and known-clean
saturation follow from the actual typed step, including row existence,
regularity, atomic closure and tree coverage. No decoder invariant is
assumed for the new state.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

noncomputable def prefixRevealAtomicNext {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (D : Finset (Vertex ts))
    (X : PrefixRevealState k) (a : SquareOccurrence (Shapes ts)) : PrefixRevealState k :=
  let s := prefixCanonicalEnter ts D a
  let e := W.mate (rowFiberSlot ts a s)
  let T := chronologicalOnlineAtomicStep ts d p h W (prefixDecodedRows ts X.decodedRows) a s
  ⟨prefixRevealedNext X.knownBlocks e.1.1 a.1,T.image rawRow⟩

theorem prefixRevealAtomicNext_valid {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (D : Finset (Vertex ts)) (hD : mateVertexCuts ts W = D)
    (X : PrefixRevealState k) (hX : PrefixRevealValid ts d p h W X)
    (hsat : KnownCleanSaturated ts d p h X.knownBlocks (prefixDecodedRows ts X.decodedRows))
    (a : SquareOccurrence (Shapes ts))
    (hn : nextPrefixRow ts D (fun i => ¬FirstBlockStep p i) X.decodedRows = some a) :
    PrefixRevealValid ts d p h W (prefixRevealAtomicNext ts d p h W D X a) ∧
      KnownCleanSaturated ts d p h
        (prefixRevealAtomicNext ts d p h W D X a).knownBlocks
        (prefixDecodedRows ts (prefixRevealAtomicNext ts d p h W D X a).decodedRows) := by
  let S := prefixDecodedRows ts X.decodedRows
  let s := prefixCanonicalEnter ts D a
  let e := W.mate (rowFiberSlot ts a s)
  let T := chronologicalOnlineAtomicStep ts d p h W S a s
  have hn' : nextUndecodedRow ts (regularNonfirstRows ts D p) (prefixRank ts D) S = some a := by
    unfold nextPrefixRow at hn
    rw [prefixSourceRows_nonfirst] at hn
    exact hn
  have ht := prefixAtomicStep_tree_invariants ts d p h W D hD S hX.atomic X.knownBlocks
    hX.regular hX.sourceKnown hsat a hn'
  have hnew : prefixDecodedRows ts (prefixRevealAtomicNext ts d p h W D X a).decodedRows = T :=
    prefixDecodedRows_image_rawRow ts T
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_⟩
  · exact hX.initialized.trans Finset.subset_union_left
  · intro z hz
    obtain ⟨b,hb,hbz⟩ := Finset.mem_image.mp hz
    exact ⟨b,hbz⟩
  · rw [hnew]
    exact ht.1
  · rw [hnew]
    exact prefixAtomicStep_atomic ts d p h W D hD S hX.atomic a hn'
  · rw [hnew]
    exact ht.2.1
  · rw [hnew]
    exact ht.2.2

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `prefix_clean_mode` -/

section

/-!
# Every actual prefix event mode is determined before tree reads

Already revealed clean blocks are saturated, so a newly selected row in a
known block cannot require a clean packet. An unknown selected block is
entered at canonical row0. Its actual branch is therefore the literal
boundary test, including at component seeds. No independent event mode
bits or unknown tree costs are read.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

def RawPrefixCleanMode {k : ℕ} (F R : Fin k → Prop) (E : Finset (Fin k))
    (X : PrefixRevealState k) (i j : Fin k) : Prop :=
  j ∉ X.knownBlocks ∧ RawBoundaryCleanMode F R E X.decodedRows i j

/-- Dictionary saturation eliminates the known-source clean branch. All
remaining candidates enter the unknown source at a literal boundary slot. -/
theorem actual_prefix_clean_mode_iff_raw {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (X : PrefixRevealState k)
    (hX : PrefixRevealValid ts d p h W X)
    (hsat : KnownCleanSaturated ts d p h X.knownBlocks (prefixDecodedRows ts X.decodedRows))
    (D : Finset (Vertex ts)) (hD : mateVertexCuts ts W = D)
    (b : SquareOccurrence (Shapes ts))
    (hn : nextPrefixRow ts D (fun j => ¬FirstBlockStep p j) X.decodedRows = some b)
    (i : Fin k) (r : Fin (Shapes ts i).squares) (t : RowFiber ts ⟨i,r⟩)
    (hm : W.mate (rowFiberSlot ts b (prefixCanonicalEnter ts D b)) = rowFiberSlot ts ⟨i,r⟩ t) :
    ChronologicalCleanBlockMode ts p (prefixDecodedRows ts X.decodedRows) i b.1 ↔
      RawPrefixCleanMode (FirstBlockStep p) (LastBlockStep p)
        (initialExceptionalTreeBlocks ts p) X i b.1 := by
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
  have hnotKnown
      (hc : ChronologicalCleanBlockMode ts p (prefixDecodedRows ts X.decodedRows) i b.1) :
      b.1 ∉ X.knownBlocks := by
    intro hk
    have hlast := (chronological_clean_mode_iff_cleanLast ts d p h W
      (prefixDecodedRows ts X.decodedRows) hX.atomic b (prefixCanonicalEnter ts D b) hb
      hprior i r t hm).mp hc
    exact hb (hsat b.1 hk (Finset.mem_union_right _ hlast) b rfl)
  have hboundary (hk : b.1 ∉ X.knownBlocks) : (prefixCanonicalEnter ts D b).1.val < 2 := by
    have hz := nextPrefixRow_row_zero_of_available ts D (fun j => ¬FirstBlockStep p j)
      X.decodedRows b hn (fun _ => hX.unknown_row0_available D hD b.1 hk)
    have he := congrArg Prod.fst (prefixCanonicalEnter_zero_raw ts D b hz)
    change (prefixCanonicalEnter ts D b).1.val = 0 at he
    omega
  constructor
  · intro hc
    have hk := hnotKnown hc
    exact ⟨hk,(chronological_boundary_mode_iff_raw ts d p h W X hX D hD b hn i r t hm
      (hboundary hk)).mp hc⟩
  · rintro ⟨hk,hr⟩
    exact (chronological_boundary_mode_iff_raw ts d p h W X hX D hD b hn i r t hm
      (hboundary hk)).mpr hr

/-- Shared stored tags, exceptional block addresses and the common parser
state synchronize every event mode across genuinely varying tree words. -/
theorem RawPrefixCleanMode_congr {k : ℕ}
    (F R F' R' : Fin k → Prop) (E E' : Finset (Fin k)) (X : PrefixRevealState k)
    (hF : ∀ i, F i ↔ F' i) (hR : ∀ i, R i ↔ R' i) (hE : E = E') (i j : Fin k) :
    RawPrefixCleanMode F R E X i j ↔ RawPrefixCleanMode F' R' E' X i j := by
  unfold RawPrefixCleanMode
  rw [RawBoundaryCleanMode_congr F R F' R' E E' X.decodedRows hF hR hE i j]

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `prefix_mode_sync` -/

section

/-!
# The actual varying-word prefix mode and boundary ports synchronize

The next source and entering image follow from literal root data and
already decoded mates. The clean test then uses only the common raw state,
F/R tags and exceptional block addresses. In its clean branch the selected
source is an unknown row0 and its entering circle is the literal left port.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

theorem nextPrefixRow_eq_of_first_tags {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    {p : TraceOverlapPattern (Shapes ts)} {q : TraceOverlapPattern (Shapes ts)}
    (hF : ∀ i, FirstBlockStep p i ↔ FirstBlockStep q i) (S : Finset (RawRow k)) :
    nextPrefixRow ts D (fun i => ¬FirstBlockStep p i) S =
      nextPrefixRow ts D (fun i => ¬FirstBlockStep q i) S := by
  have hf : (fun i => ¬FirstBlockStep p i) = (fun i => ¬FirstBlockStep q i) := by
    funext i
    exact propext (not_congr (hF i))
  rw [hf]

/-- A source-tag change affects the selector only through its predicate.
This form compares the tag of a different ambient tree word as well. -/
theorem nextPrefixRow_eq_of_tag_predicates {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (F G : Fin k → Prop) (hF : ∀ i, F i ↔ G i) (S : Finset (RawRow k)) :
    nextPrefixRow ts D (fun i => ¬F i) S = nextPrefixRow ts D (fun i => ¬G i) S := by
  have hf : (fun i => ¬F i) = (fun i => ¬G i) := by
    funext i
    exact propext (not_congr (hF i))
  rw [hf]

private theorem known_tree_of_dictionary {k : ℕ}
    {ts us : Fin k → Quantitative.DerivationTree} {K : Finset (Fin k)}
    (ht : knownTrees ts K = knownTrees us K) (j : Fin k) (hj : j ∈ K) : ts j = us j := by
  have h := congrFun ht j
  simpa only [knownTrees,ite_eq_left hj,Option.some.injEq] using h

/-- Equality of actual metadata determines the next branch before any
new tree bytes are read. The clean ports are determined as part of this
statement; no event-mode or orientation bit is an input. -/
theorem nextPrefixRow_mode_synchronized {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (q : TraceOverlapPattern (Shapes us))
    (hp : overlapMoment d p ≠ 0) (hq : overlapMoment d q ≠ 0)
    (hNo : NoAdjacentFR p) (hNo' : NoAdjacentFR q)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (D : Finset (Vertex ts)) (E : Finset (Vertex us))
    (hD : mateVertexCuts ts W = D) (hE : mateVertexCuts us V = E)
    (hF : ∀ i, FirstBlockStep p i ↔ FirstBlockStep q i)
    (hR : ∀ i, LastBlockStep p i ↔ LastBlockStep q i)
    (hinit : initialExceptionalTreeBlocks ts p = initialExceptionalTreeBlocks us q)
    (X : PrefixRevealState k)
    (hX : PrefixRevealValid ts d p hp W X) (hY : PrefixRevealValid us d q hq V X)
    (hsat : KnownCleanSaturated ts d p hp X.knownBlocks (prefixDecodedRows ts X.decodedRows))
    (htat : KnownCleanSaturated us d q hq X.knownBlocks (prefixDecodedRows us X.decodedRows))
    (htrees : knownTrees ts X.knownBlocks = knownTrees us X.knownBlocks)
    (hcut : ∀ j, prefixRawCuts ts D j = prefixRawCuts us E j)
    (hseeds : prefixRawSeedImages ts W D = prefixRawSeedImages us V E)
    (hmates : RawMatesAgree ts us W V X.decodedRows)
    (a : SquareOccurrence (Shapes ts)) (b : SquareOccurrence (Shapes us))
    (hn : nextPrefixRow ts D (fun j => ¬FirstBlockStep p j) X.decodedRows = some a)
    (hm : nextPrefixRow us E (fun j => ¬FirstBlockStep q j) X.decodedRows = some b) :
    let s := prefixCanonicalEnter ts D a
    let r := prefixCanonicalEnter us E b
    let e := W.mate (rowFiberSlot ts a s)
    let f := V.mate (rowFiberSlot us b r)
    rawSlot (rowFiberSlot ts a s) = rawSlot (rowFiberSlot us b r) ∧
      rawSlot e = rawSlot f ∧
      (ChronologicalCleanBlockMode ts p (prefixDecodedRows ts X.decodedRows) e.1.1 a.1 ↔
        ChronologicalCleanBlockMode us q (prefixDecodedRows us X.decodedRows) f.1.1 b.1) ∧
      (ChronologicalCleanBlockMode ts p (prefixDecodedRows ts X.decodedRows) e.1.1 a.1 →
        s.1.val = 0 ∧ r.1.val = 0) := by
  dsimp only
  let s := prefixCanonicalEnter ts D a
  let r := prefixCanonicalEnter us E b
  let e := W.mate (rowFiberSlot ts a s)
  let f := V.mate (rowFiberSlot us b r)
  have hm' : nextPrefixRow us E (fun j => ¬FirstBlockStep p j) X.decodedRows = some b :=
    (nextPrefixRow_eq_of_tag_predicates us E (FirstBlockStep p) (FirstBlockStep q) hF
      X.decodedRows).trans hm
  obtain ⟨hsource,henter⟩ := nextPrefixRow_entering_mates_eq_varying_word ts us d hp hNo hNo'
    W V D E hD hE X hX (fun j hj => known_tree_of_dictionary htrees j hj)
    hcut hseeds hmates a b hn hm'
  have hj : a.1 = b.1 := congrArg Prod.fst hsource
  have hi : e.1.1 = f.1.1 := congrArg Prod.fst henter
  let es : RowFiber ts ⟨e.1.1,e.1.2.1⟩ := ⟨e.1.2.2,e.2⟩
  let fs : RowFiber us ⟨f.1.1,f.1.2.1⟩ := ⟨f.1.2.2,f.2⟩
  have hc := actual_prefix_clean_mode_iff_raw ts d p hp W X hX hsat D hD a hn
    e.1.1 e.1.2.1 es (by rfl)
  have hd := actual_prefix_clean_mode_iff_raw us d q hq V X hY htat E hE b hm
    f.1.1 f.1.2.1 fs (by rfl)
  have hmode : ChronologicalCleanBlockMode ts p (prefixDecodedRows ts X.decodedRows) e.1.1 a.1 ↔
      ChronologicalCleanBlockMode us q (prefixDecodedRows us X.decodedRows) f.1.1 b.1 := by
    rw [hc,hd]
    have heq := RawPrefixCleanMode_congr (FirstBlockStep p) (LastBlockStep p)
      (FirstBlockStep q) (LastBlockStep q) _ _ X hF hR hinit e.1.1 a.1
    simpa only [hi,hj] using heq
  refine ⟨hsource,henter,hmode,?_⟩
  intro hclean
  have hk := (hc.mp hclean).1
  have hl := (hd.mp (hmode.mp hclean)).1
  have haz := nextPrefixRow_row_zero_of_available ts D (fun j => ¬FirstBlockStep p j)
    X.decodedRows a hn (fun _ => hX.unknown_row0_available D hD a.1 hk)
  have hbz := nextPrefixRow_row_zero_of_available us E (fun j => ¬FirstBlockStep q j)
    X.decodedRows b hm (fun _ => hY.unknown_row0_available E hE b.1 hl)
  exact ⟨congrArg Prod.fst (prefixCanonicalEnter_zero_raw ts D a haz),
    congrArg Prod.fst (prefixCanonicalEnter_zero_raw us E b hbz)⟩

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `prefix_ordinary_step` -/

section

/-!
# Actual ordinary prefix reads synchronize the varying-word state

The next entering image is derived from literal cuts, actual seed images,
and previously decoded mates. Equal first-touch tree bytes recover the two
local trees, then the actual mixed joint code recovers both complete rows.
No entering address, source/receiver tree placement or partner transport is
supplied as a reconstruction premise.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

theorem tree_eq_of_knownTrees {k : ℕ}
    {ts us : Fin k → Quantitative.DerivationTree} {K : Finset (Fin k)}
    (h : knownTrees ts K = knownTrees us K) (i : Fin k) (hi : i ∈ K) : ts i = us i := by
  have hh := congrFun h i
  simp only [knownTrees,ite_eq_left hi,Option.some.injEq] at hh
  exact hh

/-- One actual ordinary read extends the common raw mate state on both
rows and the common tree dictionary on both observed block addresses. -/
theorem ordinary_prefix_read_synchronized {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree) (d : ℕ)
    {p : TraceOverlapPattern (Shapes ts)} {q : TraceOverlapPattern (Shapes us)}
    (hp : overlapMoment d p ≠ 0) (hNo : NoAdjacentFR p) (hNo' : NoAdjacentFR q)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (D : Finset (Vertex ts)) (E : Finset (Vertex us))
    (hD : mateVertexCuts ts W = D) (hE : mateVertexCuts us V = E)
    (X : PrefixRevealState k) (hX : PrefixRevealValid ts d p hp W X)
    (htrees : knownTrees ts X.knownBlocks = knownTrees us X.knownBlocks)
    (hcut : ∀ j, prefixRawCuts ts D j = prefixRawCuts us E j)
    (hseeds : prefixRawSeedImages ts W D = prefixRawSeedImages us V E)
    (hmates : RawMatesAgree ts us W V X.decodedRows)
    (a : SquareOccurrence (Shapes ts)) (b : SquareOccurrence (Shapes us))
    (hn : nextPrefixRow ts D (fun j => ¬FirstBlockStep p j) X.decodedRows = some a)
    (hm : nextPrefixRow us E (fun j => ¬FirstBlockStep p j) X.decodedRows = some b)
    (hbytes : treeRevealBytes ts X.knownBlocks
        (W.mate (rowFiberSlot ts a (prefixCanonicalEnter ts D a))).1.1 a.1 =
      treeRevealBytes us X.knownBlocks
        (W.mate (rowFiberSlot ts a (prefixCanonicalEnter ts D a))).1.1 a.1)
    (hcode : mixedRawRowCode ts D hNo W hD a (prefixCanonicalEnter ts D a) =
      mixedRawRowCode us E hNo' V hE b (prefixCanonicalEnter us E b)) :
    let e := W.mate (rowFiberSlot ts a (prefixCanonicalEnter ts D a))
    let f := V.mate (rowFiberSlot us b (prefixCanonicalEnter us E b))
    rawRow a = rawRow b ∧
      rawRow (squareMate ts W a) = rawRow (squareMate us V b) ∧
      prefixRevealedNext X.knownBlocks e.1.1 a.1 = prefixRevealedNext X.knownBlocks f.1.1 b.1 ∧
      knownTrees ts (prefixRevealedNext X.knownBlocks e.1.1 a.1) =
        knownTrees us (prefixRevealedNext X.knownBlocks f.1.1 b.1) ∧
      RawMatesAgree ts us W V
        (insert (rawRow a) (insert (rawRow (squareMate ts W a)) X.decodedRows)) := by
  dsimp only
  let s := prefixCanonicalEnter ts D a
  let r := prefixCanonicalEnter us E b
  let e := W.mate (rowFiberSlot ts a s)
  let f := V.mate (rowFiberSlot us b r)
  have hknown : ∀ i ∈ X.knownBlocks, ts i = us i := fun i hi => tree_eq_of_knownTrees htrees i hi
  obtain ⟨hsource,henter⟩ := nextPrefixRow_entering_mates_eq_varying_word ts us d hp hNo hNo'
    W V D E hD hE X hX hknown hcut hseeds hmates a b hn hm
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
  have haD := ((prefix_candidate_iff ts D (fun j => ¬FirstBlockStep p j) X.decodedRows a).mp
    (nextUndecodedRow_spec ts (prefixSourceRows ts D (fun j => ¬FirstBlockStep p j))
      (prefixRank ts D) (prefixDecodedRows ts X.decodedRows) a hn).1).2.1
  have hbD := ((prefix_candidate_iff us E (fun j => ¬FirstBlockStep p j) X.decodedRows b).mp
    (nextUndecodedRow_spec us (prefixSourceRows us E (fun j => ¬FirstBlockStep p j))
      (prefixRank us E) (prefixDecodedRows us X.decodedRows) b hm).1).2.1
  have ha : RegularSquare ts p a :=
    (square_not_mem_mateVertexCuts_iff ts W a).mp (by simpa only [hD] using haD)
  have hb : RegularSquare us q b :=
    (square_not_mem_mateVertexCuts_iff us V b).mp (by simpa only [hE] using hbD)
  have howner := sourceRowOwnerUncut_varying_word ts us D E a b hsourceTree
    ((hcut a.1).trans (congrArg (prefixRawCuts us E) hblock)) hrow
  have hc := hcode
  rw [mixedRawRowCode_eq_of_regular ts D hNo W hD a ha,
    mixedRawRowCode_eq_of_regular us E hNo' V hE b hb] at hc
  have hfull := raw_row_mates_eq_of_enter_and_mixedCode ts us hNo hNo' W V D E hD hE a b ha hb
    hsourceTree hrow s r (congrArg (fun z : RawSlot k => z.2.2.1) hsource)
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
  · change knownTrees ts (prefixRevealedNext X.knownBlocks e.1.1 a.1) =
      knownTrees us (prefixRevealedNext X.knownBlocks f.1.1 b.1)
    calc
      _ = knownTrees us (prefixRevealedNext X.knownBlocks e.1.1 a.1) := hnewTrees
      _ = _ := congrArg (knownTrees us) (by rw [htarget,hblock])

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `prefix_step_sync` -/

section

/-!
# One actual varying-word prefix transition is reconstructed

A visible event is the normalized clean packet in the inferred clean
branch, or the computed first-touch tree read and joint row code in the
ordinary branch. The branch itself is already determined by the common
metadata and state. Equal visible bytes therefore recover the new tree
dictionary, decoded raw rows, and all their actual Wick mates.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

abbrev PrefixVisibleEvent := NormalizedTreeCleanPacket ⊕
  (List Quantitative.DerivationTree × (Fin 2 × Option (Fin 3)))

noncomputable def prefixVisibleEvent {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p)
    (D : Finset (Vertex ts)) (hD : mateVertexCuts ts W = D)
    (X : PrefixRevealState k) (hX : PrefixRevealValid ts d p h W X)
    (a : SquareOccurrence (Shapes ts))
    (hn : nextPrefixRow ts D (fun j => ¬FirstBlockStep p j) X.decodedRows = some a) :
    PrefixVisibleEvent :=
  let S := prefixDecodedRows ts X.decodedRows
  let s := prefixCanonicalEnter ts D a
  let e := W.mate (rowFiberSlot ts a s)
  let hn' : nextUndecodedRow ts (regularNonfirstRows ts D p) (prefixRank ts D) S = some a := by
    simpa only [nextPrefixRow,prefixSourceRows_nonfirst] using hn
  if hm : ChronologicalCleanBlockMode ts p S e.1.1 a.1 then
    .inl (normalizeTreeCleanPacket (actualCleanTreePacket ts d p h W e.1.1 a.1
      (prefix_online_clean_source_receiver ts d p h W D hD S hX.atomic a s hn' e rfl hm).1
      (prefix_online_clean_source_receiver ts d p h W D hD S hX.atomic a s hn' e rfl hm).2))
  else .inr (treeRevealBytes ts X.knownBlocks e.1.1 a.1,mixedRawRowCode ts D hNo W hD a s)

theorem normalized_clean_faithful_at_addresses {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (q : TraceOverlapPattern (Shapes us))
    (hp : overlapMoment d p ≠ 0) (hq : overlapMoment d q ≠ 0)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q) (i j i' j' : Fin k)
    (hii : i = i') (hjj : j = j')
    (hi : i ∈ cleanGoodFirstPositions ts p) (hi' : i' ∈ cleanGoodFirstPositions us q)
    (hj : firstReuseReceiver ts d p hp i = j) (hj' : firstReuseReceiver us d q hq i' = j')
    (r : CleanBlockSlots (Shapes ts j)) (r' : CleanBlockSlots (Shapes us j'))
    (hz : r.2.1.val = 0) (hz' : r'.2.1.val = 0)
    (henter : rawSlot (W.mate (cleanBlockSlotOccurrence j r)) =
      rawSlot (V.mate (cleanBlockSlotOccurrence j' r')))
    (hbytes : normalizeTreeCleanPacket (actualCleanTreePacket ts d p hp W i j hi hj) =
      normalizeTreeCleanPacket (actualCleanTreePacket us d q hq V i' j' hi' hj')) :
    (ts i = us i' ∧ ts j = us j') ∧
      actualPairRawMateGraph ts W i j = actualPairRawMateGraph us V i' j' := by
  subst i'
  subst j'
  have hfaith := normalized_actualCleanTreePacket_faithful ts us d p q hp hq W V i j
    hi hi' hj hj' r r' hz hz' henter hbytes
  exact ⟨hfaith.2.1,hfaith.2.2⟩

theorem revealState_ext {k : ℕ} (X Y : PrefixRevealState k)
    (hK : X.knownBlocks = Y.knownBlocks) (hS : X.decodedRows = Y.decodedRows) : X = Y := by
  cases X
  cases Y
  cases hK
  cases hS
  rfl

/-- This is actual cross-word one-step reconstruction. Incoming addresses,
mode, row geometry, and target tree placement are all derived, rather than
supplied as decoder assumptions. -/
theorem prefixVisibleEvent_step_synchronized {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (q : TraceOverlapPattern (Shapes us))
    (hp : overlapMoment d p ≠ 0) (hq : overlapMoment d q ≠ 0)
    (hNo : NoAdjacentFR p) (hNo' : NoAdjacentFR q)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (D : Finset (Vertex ts)) (E : Finset (Vertex us))
    (hD : mateVertexCuts ts W = D) (hE : mateVertexCuts us V = E)
    (hF : ∀ i, FirstBlockStep p i ↔ FirstBlockStep q i)
    (hR : ∀ i, LastBlockStep p i ↔ LastBlockStep q i)
    (hinit : initialExceptionalTreeBlocks ts p = initialExceptionalTreeBlocks us q)
    (X : PrefixRevealState k)
    (hX : PrefixRevealValid ts d p hp W X) (hY : PrefixRevealValid us d q hq V X)
    (hsat : KnownCleanSaturated ts d p hp X.knownBlocks (prefixDecodedRows ts X.decodedRows))
    (htat : KnownCleanSaturated us d q hq X.knownBlocks (prefixDecodedRows us X.decodedRows))
    (htrees : knownTrees ts X.knownBlocks = knownTrees us X.knownBlocks)
    (hcut : ∀ j, prefixRawCuts ts D j = prefixRawCuts us E j)
    (hseeds : prefixRawSeedImages ts W D = prefixRawSeedImages us V E)
    (hmates : RawMatesAgree ts us W V X.decodedRows)
    (a : SquareOccurrence (Shapes ts)) (b : SquareOccurrence (Shapes us))
    (hn : nextPrefixRow ts D (fun j => ¬FirstBlockStep p j) X.decodedRows = some a)
    (hm : nextPrefixRow us E (fun j => ¬FirstBlockStep q j) X.decodedRows = some b)
    (hbytes : prefixVisibleEvent ts d p hp hNo W D hD X hX a hn =
      prefixVisibleEvent us d q hq hNo' V E hE X hY b hm) :
    prefixRevealAtomicNext ts d p hp W D X a = prefixRevealAtomicNext us d q hq V E X b ∧
      knownTrees ts (prefixRevealAtomicNext ts d p hp W D X a).knownBlocks =
        knownTrees us (prefixRevealAtomicNext us d q hq V E X b).knownBlocks ∧
      RawMatesAgree ts us W V (prefixRevealAtomicNext ts d p hp W D X a).decodedRows := by
  let S := prefixDecodedRows ts X.decodedRows
  let T := prefixDecodedRows us X.decodedRows
  let s := prefixCanonicalEnter ts D a
  let r := prefixCanonicalEnter us E b
  let e := W.mate (rowFiberSlot ts a s)
  let f := V.mate (rowFiberSlot us b r)
  have hn' : nextUndecodedRow ts (regularNonfirstRows ts D p) (prefixRank ts D) S = some a := by
    simpa only [nextPrefixRow,prefixSourceRows_nonfirst] using hn
  have hm' : nextUndecodedRow us (regularNonfirstRows us E q) (prefixRank us E) T = some b := by
    simpa only [nextPrefixRow,prefixSourceRows_nonfirst] using hm
  have hsync := nextPrefixRow_mode_synchronized ts us d p q hp hq hNo hNo' W V D E hD hE
    hF hR hinit X hX hY hsat htat htrees hcut hseeds hmates a b hn hm
  obtain ⟨hsource,henter,hmode,hleft⟩ := hsync
  have hj : a.1 = b.1 := congrArg Prod.fst hsource
  have hi : e.1.1 = f.1.1 := congrArg Prod.fst henter
  have hK : prefixRevealedNext X.knownBlocks e.1.1 a.1 =
      prefixRevealedNext X.knownBlocks f.1.1 b.1 := by rw [hi,hj]
  have hrawS : S.image rawRow = X.decodedRows := by
    apply Finset.Subset.antisymm
    · intro z hz
      obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hz
      exact (Finset.mem_filter.mp hc).2
    · intro z hz
      obtain ⟨c,hc⟩ := hX.rowsValid z hz
      exact Finset.mem_image.mpr ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc.symm ▸ hz⟩,hc⟩
  have hrawT : T.image rawRow = X.decodedRows := by
    apply Finset.Subset.antisymm
    · intro z hz
      obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hz
      exact (Finset.mem_filter.mp hc).2
    · intro z hz
      obtain ⟨c,hc⟩ := hY.rowsValid z hz
      exact Finset.mem_image.mpr ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc.symm ▸ hz⟩,hc⟩
  by_cases hc : ChronologicalCleanBlockMode ts p S e.1.1 a.1
  · have hd : ChronologicalCleanBlockMode us q T f.1.1 b.1 := hmode.mp hc
    have hc0 := hc
    have hd0 := hd
    dsimp only [S,s,e] at hc0
    dsimp only [T,r,f] at hd0
    have hs := prefix_online_clean_source_receiver ts d p hp W D hD S hX.atomic a s hn' e rfl hc
    have ht := prefix_online_clean_source_receiver us d q hq V E hE T hY.atomic b r hm' f rfl hd
    have hpbytes : normalizeTreeCleanPacket (actualCleanTreePacket ts d p hp W e.1.1 a.1 hs.1 hs.2) =
        normalizeTreeCleanPacket (actualCleanTreePacket us d q hq V f.1.1 b.1 ht.1 ht.2) := by
      have hh := hbytes
      simp only [prefixVisibleEvent,dite_eq_left hc0,dite_eq_left hd0] at hh
      exact Sum.inl.inj hh
    let sr : CleanBlockSlots (Shapes ts a.1) := ⟨a.2,⟨s.1,s.2⟩⟩
    let rr : CleanBlockSlots (Shapes us b.1) := ⟨b.2,⟨r.1,r.2⟩⟩
    have hf := normalized_clean_faithful_at_addresses ts us d p q hp hq W V
      e.1.1 a.1 f.1.1 b.1 hi hj hs.1 ht.1 hs.2 ht.2 sr rr (hleft hc).1 (hleft hc).2
      henter hpbytes
    have hgraph := hf.2
    have hrows := rawCleanPairRows_eq_of_rawMateGraph_eq ts us W V e.1.1 a.1
      (by simpa only [←hi,←hj] using hgraph)
    have hstep : (prefixRevealAtomicNext ts d p hp W D X a).decodedRows =
        X.decodedRows ∪ rawCleanPairRows ts e.1.1 a.1 := by
      change (chronologicalOnlineAtomicStep ts d p hp W S a s).image rawRow = _
      unfold chronologicalOnlineAtomicStep
      change (if ChronologicalCleanBlockMode ts p S e.1.1 a.1 then
        advanceCleanBlock ts d p hp S e.1.1 else advancePair ts W S a).image rawRow = _
      rw [ite_eq_left hc]
      simp only [advanceCleanBlock,hs.2,Finset.image_union,hrawS,rawCleanPairRows]
    have htstep : (prefixRevealAtomicNext us d q hq V E X b).decodedRows =
        X.decodedRows ∪ rawCleanPairRows us f.1.1 b.1 := by
      change (chronologicalOnlineAtomicStep us d q hq V T b r).image rawRow = _
      unfold chronologicalOnlineAtomicStep
      change (if ChronologicalCleanBlockMode us q T f.1.1 b.1 then
        advanceCleanBlock us d q hq T f.1.1 else advancePair us V T b).image rawRow = _
      rw [ite_eq_left hd]
      simp only [advanceCleanBlock,ht.2,Finset.image_union,hrawT,rawCleanPairRows]
    have hnewrows : (prefixRevealAtomicNext ts d p hp W D X a).decodedRows =
        (prefixRevealAtomicNext us d q hq V E X b).decodedRows := by
      rw [hstep,htstep,←hi,←hj,hrows]
    have hnewTrees : knownTrees ts (prefixRevealedNext X.knownBlocks e.1.1 a.1) =
        knownTrees us (prefixRevealedNext X.knownBlocks f.1.1 b.1) := by
      have hti : ts e.1.1 = us e.1.1 := hf.1.1.trans (congrArg us hi.symm)
      have htj : ts a.1 = us a.1 := hf.1.2.trans (congrArg us hj.symm)
      rw [←hi,←hj]
      funext z
      by_cases hz : z ∈ X.knownBlocks
      · have hz' : z ∈ prefixRevealedNext X.knownBlocks e.1.1 a.1 := Finset.mem_union_left _ hz
        simpa only [knownTrees,ite_eq_left hz,ite_eq_left hz'] using congrFun htrees z
      · by_cases hzi : z = e.1.1
        · subst z
          simp [knownTrees,prefixRevealedNext,hti]
        · by_cases hzj : z = a.1
          · subst z
            simp [knownTrees,prefixRevealedNext,htj]
          · simp [knownTrees,prefixRevealedNext,hz,hzi,hzj]
    refine ⟨?_,hnewTrees,?_⟩
    · apply revealState_ext
      · exact hK
      · exact hnewrows
    · rw [hstep]
      exact hmates.extend_clean_pair e.1.1 a.1 (by simpa only [←hi,←hj] using hgraph)
  · have hd : ¬ChronologicalCleanBlockMode us q T f.1.1 b.1 := fun hh => hc (hmode.mpr hh)
    have hc0 := hc
    have hd0 := hd
    dsimp only [S,s,e] at hc0
    dsimp only [T,r,f] at hd0
    have hordinary : (treeRevealBytes ts X.knownBlocks e.1.1 a.1,mixedRawRowCode ts D hNo W hD a s) =
        (treeRevealBytes us X.knownBlocks f.1.1 b.1,mixedRawRowCode us E hNo' V hE b r) := by
      have hh := hbytes
      simp only [prefixVisibleEvent,dite_eq_right hc0,dite_eq_right hd0] at hh
      exact Sum.inr.inj hh
    have hmcommon : nextPrefixRow us E (fun j => ¬FirstBlockStep p j) X.decodedRows = some b :=
      (nextPrefixRow_eq_of_tag_predicates us E (FirstBlockStep p) (FirstBlockStep q) hF
        X.decodedRows).trans hm
    have hread := ordinary_prefix_read_synchronized ts us d hp hNo hNo' W V D E hD hE X hX
      htrees hcut hseeds hmates a b hn hmcommon
      (by simpa only [←hi,←hj] using congrArg Prod.fst hordinary) (congrArg Prod.snd hordinary)
    have hstep : (prefixRevealAtomicNext ts d p hp W D X a).decodedRows =
        insert (rawRow a) (insert (rawRow (squareMate ts W a)) X.decodedRows) := by
      change (chronologicalOnlineAtomicStep ts d p hp W S a s).image rawRow = _
      unfold chronologicalOnlineAtomicStep
      change (if ChronologicalCleanBlockMode ts p S e.1.1 a.1 then
        advanceCleanBlock ts d p hp S e.1.1 else advancePair ts W S a).image rawRow = _
      rw [ite_eq_right hc]
      simp only [advancePair,Finset.image_insert,hrawS]
    have htstep : (prefixRevealAtomicNext us d q hq V E X b).decodedRows =
        insert (rawRow b) (insert (rawRow (squareMate us V b)) X.decodedRows) := by
      change (chronologicalOnlineAtomicStep us d q hq V T b r).image rawRow = _
      unfold chronologicalOnlineAtomicStep
      change (if ChronologicalCleanBlockMode us q T f.1.1 b.1 then
        advanceCleanBlock us d q hq T f.1.1 else advancePair us V T b).image rawRow = _
      rw [ite_eq_right hd]
      simp only [advancePair,Finset.image_insert,hrawT]
    refine ⟨?_,hread.2.2.2.1,?_⟩
    · apply revealState_ext
      · exact hK
      · rw [hstep,htstep,hread.1,hread.2.1]
    · rw [hstep]
      exact hread.2.2.2.2

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `prefix_run_view` -/

section

/-!
# A literal view of the actual prefix tree run

This view erases dependent row types and normalizes each actual clean
packet. It is a projection of prefixTreeRun, not a second traversal.
Its recurrence retains the actual four separate byte streams, with no
stored list of event-mode tags.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

structure RawPrefixRunResult (k : ℕ) where
  state : PrefixRevealState k
  clean : List NormalizedTreeCleanPacket
  trees : List Quantitative.DerivationTree
  primary : List (Fin 2)
  secondary : List (Fin 3)

noncomputable def rawPrefixRunResult {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (R : PrefixTreeRunResult ts d p h W) : RawPrefixRunResult k :=
  ⟨⟨R.knownBlocks,R.compact.known.image rawRow⟩,
    R.compact.clean.map normalizeTreeCleanPacket,R.trees,R.compact.primary,R.compact.secondary⟩

noncomputable def rawPrefixTreeRun {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p)
    (D : Finset (Vertex ts)) (hD : mateVertexCuts ts W = D) (n : ℕ)
    (X : PrefixRevealState k) (hX : PrefixRevealValid ts d p h W X) : RawPrefixRunResult k :=
  rawPrefixRunResult ts d p h W (prefixTreeRun ts d p h hNo W D hD n
    (prefixDecodedRows ts X.decodedRows) hX.atomic X.knownBlocks)

noncomputable def prependVisiblePrefixEvent {k : ℕ}
    (c : PrefixVisibleEvent) (R : RawPrefixRunResult k) : RawPrefixRunResult k :=
  match c with
  | .inl P => { R with clean := P :: R.clean }
  | .inr C =>
      { R with
        trees := C.1 ++ R.trees
        primary := C.2.1 :: R.primary
        secondary := C.2.2.toList ++ R.secondary }

@[simp] theorem prependVisiblePrefixEvent_state {k : ℕ}
    (c : PrefixVisibleEvent) (R : RawPrefixRunResult k) :
    (prependVisiblePrefixEvent c R).state = R.state := by
  cases c <;> rfl

/-- Actual valid raw states are exactly the image of their typed rows. -/
theorem PrefixRevealValid.image_decodedRows {k : ℕ}
    {ts : Fin k → Quantitative.DerivationTree} {d : ℕ}
    {p : TraceOverlapPattern (Shapes ts)} {h : overlapMoment d p ≠ 0}
    {W : OverlapWickWitness p} {X : PrefixRevealState k}
    (hX : PrefixRevealValid ts d p h W X) :
    (prefixDecodedRows ts X.decodedRows).image rawRow = X.decodedRows := by
  apply Finset.Subset.antisymm
  · intro z hz
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hz
    exact (Finset.mem_filter.mp hb).2
  · intro z hz
    obtain ⟨b,hb⟩ := hX.rowsValid z hz
    exact Finset.mem_image.mpr ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb.symm ▸ hz⟩,hb⟩

@[simp] theorem rawPrefixTreeRun_zero {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p)
    (D : Finset (Vertex ts)) (hD : mateVertexCuts ts W = D)
    (X : PrefixRevealState k) (hX : PrefixRevealValid ts d p h W X) :
    rawPrefixTreeRun ts d p h hNo W D hD 0 X hX = ⟨X,[],[],[],[]⟩ := by
  have hx := hX.image_decodedRows
  cases X
  simp only [rawPrefixTreeRun,prefixTreeRun,rawPrefixRunResult,List.map_nil,hx]

theorem rawPrefixTreeRun_succ_none {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p)
    (D : Finset (Vertex ts)) (hD : mateVertexCuts ts W = D) (n : ℕ)
    (X : PrefixRevealState k) (hX : PrefixRevealValid ts d p h W X)
    (hn : nextPrefixRow ts D (fun j => ¬FirstBlockStep p j) X.decodedRows = none) :
    rawPrefixTreeRun ts d p h hNo W D hD (n+1) X hX = ⟨X,[],[],[],[]⟩ := by
  have hn' : nextUndecodedRow ts (regularNonfirstRows ts D p) (prefixRank ts D)
      (prefixDecodedRows ts X.decodedRows) = none := by
    simpa only [nextPrefixRow,prefixSourceRows_nonfirst] using hn
  unfold rawPrefixTreeRun
  rw [prefixTreeRun_succ_none ts d p h hNo W D hD n _ hX.atomic X.knownBlocks hn']
  have hx := hX.image_decodedRows
  cases X
  simp only [rawPrefixRunResult,List.map_nil,hx]

/-- The exact actual recurrence in raw states, with a supplied proof only
of the successor validity already derived by prefixRevealAtomicNext_valid. -/
theorem rawPrefixTreeRun_succ_some {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p)
    (D : Finset (Vertex ts)) (hD : mateVertexCuts ts W = D) (n : ℕ)
    (X : PrefixRevealState k) (hX : PrefixRevealValid ts d p h W X)
    (a : SquareOccurrence (Shapes ts))
    (hn : nextPrefixRow ts D (fun j => ¬FirstBlockStep p j) X.decodedRows = some a)
    (hnext : PrefixRevealValid ts d p h W (prefixRevealAtomicNext ts d p h W D X a)) :
    rawPrefixTreeRun ts d p h hNo W D hD (n+1) X hX =
      prependVisiblePrefixEvent (prefixVisibleEvent ts d p h hNo W D hD X hX a hn)
        (rawPrefixTreeRun ts d p h hNo W D hD n
          (prefixRevealAtomicNext ts d p h W D X a) hnext) := by
  let S := prefixDecodedRows ts X.decodedRows
  let s := prefixCanonicalEnter ts D a
  let e := W.mate (rowFiberSlot ts a s)
  have hn' : nextUndecodedRow ts (regularNonfirstRows ts D p) (prefixRank ts D) S = some a := by
    simpa only [nextPrefixRow,prefixSourceRows_nonfirst] using hn
  let T := chronologicalOnlineAtomicStep ts d p h W S a s
  let hT := prefixAtomicStep_atomic ts d p h W D hD S hX.atomic a hn'
  have htail : rawPrefixTreeRun ts d p h hNo W D hD n
      (prefixRevealAtomicNext ts d p h W D X a) hnext =
      rawPrefixRunResult ts d p h W
        (prefixTreeRun ts d p h hNo W D hD n T hT
          (prefixRevealedNext X.knownBlocks e.1.1 a.1)) := by
    unfold rawPrefixTreeRun prefixRevealAtomicNext
    dsimp only
    simp only [prefixDecodedRows_image_rawRow]
    rfl
  change rawPrefixRunResult ts d p h W
    (prefixTreeRun ts d p h hNo W D hD (n+1) S hX.atomic X.knownBlocks) = _
  rw [prefixTreeRun_succ_some ts d p h hNo W D hD n S hX.atomic X.knownBlocks a hn']
  rw [htail]
  by_cases hc : ChronologicalCleanBlockMode ts p S e.1.1 a.1
  · dsimp only [S,s,e,T] at *
    simp only [actualPrefixAtomicEventCode,prefixVisibleEvent,dite_eq_left hc,
      prependPrefixTreeEvent,prependCompactAtomicEvent,rawPrefixRunResult,
      prependVisiblePrefixEvent,List.map_cons,actualCleanTreePacket]
  · dsimp only [S,s,e,T] at *
    simp only [actualPrefixAtomicEventCode,prefixVisibleEvent,dite_eq_right hc,
      prependPrefixTreeEvent,prependCompactAtomicEvent,rawPrefixRunResult,
      prependVisiblePrefixEvent]

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
