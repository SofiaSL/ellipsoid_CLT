import graph.core.prefix_tree
import graph.clean.weighted_fiber_mass
import graph.overlap.reflection_steps
import graph.wick.matching_edge_chart
import graph.sharp.terminal_radius

/-!
# Prefix supported streams

This module collects the following parts, each in its own section:

- `prefix_clean_count`: Exact clean packet count in the actual atomic stream
- `prefix_clean_mass`: Exact tree-pair conservation and coefficient allocation
- `prefix_wick_weight`: Actual single-Wick weight allocated to the extracted streams
- `prefix_supported_streams`: Actual supported finite stream words and cost-sensitive padding
-/

/-! ## `prefix_clean_count` -/

section

/-!
# Exact clean packet count in the actual atomic stream

A clean event introduces exactly its fresh clean source; its receiver
cannot itself be a clean source. An ordinary event introduces no clean
source because both endpoint blocks are unmatched. At actual completion
all clean sources have appeared. This identifies the exact covariance
power without a separate matching or event-position record.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

noncomputable def decodedCleanSources {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    (S : Finset (SquareOccurrence (Shapes ts))) : Finset (Fin k) :=
  (cleanGoodFirstPositions ts p).filter (fun i => ∃ a ∈ S, a.1 = i)

@[simp] theorem mem_decodedCleanSources {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    (S : Finset (SquareOccurrence (Shapes ts))) (i : Fin k) :
    i ∈ decodedCleanSources ts p S ↔
      i ∈ cleanGoodFirstPositions ts p ∧ ∃ a ∈ S, a.1 = i := by
  exact Finset.mem_filter

theorem decodedCleanSources_clean_step {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (D : Finset (Vertex ts)) (hD : mateVertexCuts ts W = D)
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : CleanBlockAtomicState ts d p h W S)
    (b : SquareOccurrence (Shapes ts))
    (hn : nextUndecodedRow ts (regularNonfirstRows ts D p) (prefixRank ts D) S = some b)
    (hm : ChronologicalCleanBlockMode ts p S
      (W.mate (rowFiberSlot ts b (prefixCanonicalEnter ts D b))).1.1 b.1) :
    let i := (W.mate (rowFiberSlot ts b (prefixCanonicalEnter ts D b))).1.1
    i ∉ decodedCleanSources ts p S ∧
      decodedCleanSources ts p
        (chronologicalOnlineAtomicStep ts d p h W S b (prefixCanonicalEnter ts D b)) =
        insert i (decodedCleanSources ts p S) := by
  let s := prefixCanonicalEnter ts D b
  let e := W.mate (rowFiberSlot ts b s)
  have hc := prefix_online_clean_source_receiver ts d p h W D hD S hS b s hn e rfl hm
  have hT : chronologicalOnlineAtomicStep ts d p h W S b s =
      S ∪ cleanPairRowSupport ts e.1.1 b.1 := by
    change (if ChronologicalCleanBlockMode ts p S e.1.1 b.1 then
      advanceCleanBlock ts d p h S e.1.1 else advancePair ts W S b) = _
    rw [ite_eq_left (show ChronologicalCleanBlockMode ts p S e.1.1 b.1 from hm)]
    simp only [advanceCleanBlock,hc.2]
  have hj : b.1 ∈ cleanLastPositions ts d p h := Finset.mem_image.mpr ⟨e.1.1,hc.1,hc.2⟩
  have hjF : b.1 ∉ cleanGoodFirstPositions ts p := fun hb =>
    (Finset.disjoint_left.mp (cleanGoodFirstPositions_disjoint_cleanLastPositions ts d p h)) hb hj
  have hfresh : e.1.1 ∉ decodedCleanSources ts p S := by
    intro hi
    obtain ⟨a,ha,hai⟩ := ((mem_decodedCleanSources ts p S e.1.1).mp hi).2
    rcases a with ⟨j,r⟩
    change j = e.1.1 at hai
    subst j
    exact hm.2.2.1 r ha
  refine ⟨hfresh,?_⟩
  rw [hT]
  ext i
  constructor
  · intro hi
    obtain ⟨hci,a,ha,hai⟩ := (mem_decodedCleanSources ts p _ i).mp hi
    rcases Finset.mem_union.mp ha with ha | ha
    · exact Finset.mem_insert.mpr (Or.inr
        ((mem_decodedCleanSources ts p S i).mpr ⟨hci,a,ha,hai⟩))
    · rcases (mem_cleanPairRowSupport ts e.1.1 b.1 a).mp ha with ha | ha
      · exact Finset.mem_insert.mpr (Or.inl (hai.symm.trans ha))
      · exact False.elim (hjF ((hai.symm.trans ha) ▸ hci))
  · intro hi
    rcases Finset.mem_insert.mp hi with hi | hi
    · subst i
      apply (mem_decodedCleanSources ts p _ e.1.1).mpr
      refine ⟨hc.1,prefixBoundaryRow ts e.1.1,Finset.mem_union_right S ?_,rfl⟩
      exact (mem_cleanPairRowSupport ts e.1.1 b.1 _).mpr (Or.inl rfl)
    · obtain ⟨hci,a,ha,hai⟩ := (mem_decodedCleanSources ts p S i).mp hi
      exact (mem_decodedCleanSources ts p _ i).mpr
        ⟨hci,a,Finset.mem_union_left _ ha,hai⟩

theorem decodedCleanSources_ordinary_step {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (D : Finset (Vertex ts)) (hD : mateVertexCuts ts W = D)
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : CleanBlockAtomicState ts d p h W S)
    (b : SquareOccurrence (Shapes ts))
    (hn : nextUndecodedRow ts (regularNonfirstRows ts D p) (prefixRank ts D) S = some b)
    (hm : ¬ChronologicalCleanBlockMode ts p S
      (W.mate (rowFiberSlot ts b (prefixCanonicalEnter ts D b))).1.1 b.1) :
    decodedCleanSources ts p
      (chronologicalOnlineAtomicStep ts d p h W S b (prefixCanonicalEnter ts D b)) =
      decodedCleanSources ts p S := by
  let s := prefixCanonicalEnter ts D b
  have hu := prefix_ordinary_source_unpaired ts d p h W D hD S hS b hn hm
  have hmU := cleanUnpairedRows_pairClosed ts d p h W b
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩)
  have hmu : (squareMate ts W b).1 ∈ cleanUnpairedPositions ts d p h :=
    (Finset.mem_filter.mp hmU).2
  have hT : chronologicalOnlineAtomicStep ts d p h W S b s = advancePair ts W S b := by
    change (if ChronologicalCleanBlockMode ts p S
      (W.mate (rowFiberSlot ts b s)).1.1 b.1 then
        advanceCleanBlock ts d p h S (W.mate (rowFiberSlot ts b s)).1.1
        else advancePair ts W S b) = _
    exact ite_eq_right (show ¬ChronologicalCleanBlockMode ts p S
      (W.mate (rowFiberSlot ts b s)).1.1 b.1 from hm)
  rw [hT]
  ext i
  constructor
  · intro hi
    obtain ⟨hci,a,ha,hai⟩ := (mem_decodedCleanSources ts p _ i).mp hi
    simp only [advancePair,Finset.mem_insert] at ha
    rcases ha with rfl | rfl | ha
    · exact False.elim ((Finset.mem_sdiff.mp hu).2
        (Finset.mem_union_left _ (hai.symm ▸ hci)))
    · exact False.elim ((Finset.mem_sdiff.mp hmu).2
        (Finset.mem_union_left _ (hai.symm ▸ hci)))
    · exact (mem_decodedCleanSources ts p S i).mpr ⟨hci,a,ha,hai⟩
  · intro hi
    obtain ⟨hci,a,ha,hai⟩ := (mem_decodedCleanSources ts p S i).mp hi
    exact (mem_decodedCleanSources ts p _ i).mpr
      ⟨hci,a,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ha),hai⟩

theorem prefixAtomicRun_clean_count {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p)
    (D : Finset (Vertex ts)) (hD : mateVertexCuts ts W = D) (n : ℕ)
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : CleanBlockAtomicState ts d p h W S) :
    (decodedCleanSources ts p S).card + (prefixAtomicRun ts d p h hNo W D hD n S hS).clean.length =
      (decodedCleanSources ts p (prefixAtomicRun ts d p h hNo W D hD n S hS).known).card := by
  induction n generalizing S with
  | zero => simp [prefixAtomicRun]
  | succ n ih =>
    cases hn : nextUndecodedRow ts (regularNonfirstRows ts D p) (prefixRank ts D) S with
    | none => rw [prefixAtomicRun_succ_none ts d p h hNo W D hD n S hS hn]; simp
    | some b =>
      let T := chronologicalOnlineAtomicStep ts d p h W S b (prefixCanonicalEnter ts D b)
      let hT := prefixAtomicStep_atomic ts d p h W D hD S hS b hn
      have ht := ih T hT
      rw [prefixAtomicRun_succ_some ts d p h hNo W D hD n S hS b hn]
      by_cases hm : ChronologicalCleanBlockMode ts p S
        (W.mate (rowFiberSlot ts b (prefixCanonicalEnter ts D b))).1.1 b.1
      · have hc := decodedCleanSources_clean_step ts d p h W D hD S hS b hn hm
        have hcard : (decodedCleanSources ts p T).card = (decodedCleanSources ts p S).card + 1 := by
          have heq : decodedCleanSources ts p T = insert
              (W.mate (rowFiberSlot ts b (prefixCanonicalEnter ts D b))).1.1
              (decodedCleanSources ts p S) := hc.2
          rw [heq,Finset.card_insert_of_notMem hc.1]
        simp only [actualPrefixAtomicEventCode,dite_eq_left hm,prependCompactAtomicEvent,List.length_cons]
        change (decodedCleanSources ts p S).card +
          ((prefixAtomicRun ts d p h hNo W D hD n T hT).clean.length + 1) =
            (decodedCleanSources ts p (prefixAtomicRun ts d p h hNo W D hD n T hT).known).card
        omega
      · have hc := decodedCleanSources_ordinary_step ts d p h W D hD S hS b hn hm
        simp only [actualPrefixAtomicEventCode,dite_eq_right hm,prependCompactAtomicEvent]
        change (decodedCleanSources ts p S).card +
          (prefixAtomicRun ts d p h hNo W D hD n T hT).clean.length =
            (decodedCleanSources ts p (prefixAtomicRun ts d p h hNo W D hD n T hT).known).card
        change decodedCleanSources ts p T = decodedCleanSources ts p S at hc
        rw [hc] at ht
        exact ht

theorem actualPrefixTreeRun_clean_count {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p) :
    (actualPrefixTreeRun ts d p h hNo W).compact.clean.length = (cleanGoodFirstPositions ts p).card := by
  let R := actualPrefixAtomicRun ts d p h hNo W
  have hh := prefixAtomicRun_clean_count ts d p h hNo W (mateVertexCuts ts W) rfl
    (regularNonfirstRows ts (mateVertexCuts ts W) p).card ∅ (cleanBlockAtomicState_empty ts d p h W)
  have hzero : decodedCleanSources ts p ∅ = ∅ := by simp [decodedCleanSources]
  rw [hzero,Finset.card_empty,zero_add] at hh
  have hcover := actualPrefixAtomicRun_covers_regularRows ts d p h hNo W
  have hfull : decodedCleanSources ts p R.known = cleanGoodFirstPositions ts p := by
    ext i
    constructor
    · intro hi
      exact ((mem_decodedCleanSources ts p R.known i).mp hi).1
    · intro hi
      let b := prefixBoundaryRow ts i
      have hr : RegularSquare ts p b := cleanGoodFirstPositions_square_not_exceptional ts p i hi b.2
      have hbD : b ∈ regularRowsOfCut ts (mateVertexCuts ts W) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,(square_not_mem_mateVertexCuts_iff ts W b).mpr hr⟩
      exact (mem_decodedCleanSources ts p R.known i).mpr ⟨hi,b,hcover hbD,rfl⟩
  change R.clean.length = (decodedCleanSources ts p R.known).card at hh
  rw [hfull] at hh
  rw [actualPrefixTreeRun_compact]
  exact hh

/-- The exact weighted word partition: one covariance per clean packet,
and one coefficient per ordinary tree byte. -/
theorem actualPrefixTreeRun_word_arity {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p) :
    2 * (actualPrefixTreeRun ts d p h hNo W).compact.clean.length +
      (actualPrefixTreeRun ts d p h hNo W).trees.length = k := by
  rw [actualPrefixTreeRun_clean_count,actualPrefixTreeRun_trees_length]
  have hh := cleanUnpairedPositions_card_add_twice_pairs ts d p h
  omega

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `prefix_clean_mass` -/

section

/-!
# Exact tree-pair conservation and coefficient allocation

Each emitted clean packet carries precisely its actual canonical source
and receiver trees. Their multiset is the actual clean-source tree-pair
multiset. Together with exact ordinary-tree conservation this transfers
arbitrary coefficient or aspect products to the real extracted streams;
no variance normalization or new matching is assumed.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

def cleanEventTreePairs (L : List TreeCleanEventPayload) :
    Multiset (Quantitative.DerivationTree × Quantitative.DerivationTree) :=
  L.map (fun P => (P.1,P.2.1))

noncomputable def cleanSourceTreePairBag {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0) (I : Finset (Fin k)) :
    Multiset (Quantitative.DerivationTree × Quantitative.DerivationTree) :=
  I.val.map (fun i => (ts i,ts (firstReuseReceiver ts d p h i)))

theorem cleanSourceTreePairBag_insert {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (I : Finset (Fin k)) (i : Fin k) (hi : i ∉ I) :
    cleanSourceTreePairBag ts d p h (insert i I) =
      {(ts i,ts (firstReuseReceiver ts d p h i))} + cleanSourceTreePairBag ts d p h I := by
  unfold cleanSourceTreePairBag
  simp only [Finset.insert_val_of_notMem hi,Multiset.map_cons,Multiset.singleton_add]

private theorem cleanMass_prepend_clean {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (b : SquareOccurrence (Shapes ts))
    (e : FourierSlotOccurrence (Shapes ts))
    (c : OrientedCleanEventPayload (Shapes ts e.1.1) (Shapes ts b.1) ⊕
      (Fin 2 × Option (Fin 3))) (r : CompactAtomicRunResult ts d p h W) :
    (prependCompactAtomicEvent ts d p h W b e c r).clean =
      match c with
      | .inl P => ⟨ts e.1.1,ts b.1,P⟩ :: r.clean
      | .inr _ => r.clean := by
  cases c <;> rfl

theorem prefixAtomicRun_clean_treePair_balance {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p)
    (D : Finset (Vertex ts)) (hD : mateVertexCuts ts W = D) (n : ℕ)
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : CleanBlockAtomicState ts d p h W S) :
    cleanEventTreePairs (prefixAtomicRun ts d p h hNo W D hD n S hS).clean +
        cleanSourceTreePairBag ts d p h (decodedCleanSources ts p S) =
      cleanSourceTreePairBag ts d p h
        (decodedCleanSources ts p (prefixAtomicRun ts d p h hNo W D hD n S hS).known) := by
  induction n generalizing S with
  | zero => exact zero_add _
  | succ n ih =>
    cases hn : nextUndecodedRow ts (regularNonfirstRows ts D p) (prefixRank ts D) S with
    | none =>
      rw [prefixAtomicRun_succ_none ts d p h hNo W D hD n S hS hn]
      exact zero_add _
    | some b =>
      let s := prefixCanonicalEnter ts D b
      let e := W.mate (rowFiberSlot ts b s)
      let T := chronologicalOnlineAtomicStep ts d p h W S b s
      let hT := prefixAtomicStep_atomic ts d p h W D hD S hS b hn
      let r := prefixAtomicRun ts d p h hNo W D hD n T hT
      have ht := ih T hT
      change cleanEventTreePairs r.clean +
        cleanSourceTreePairBag ts d p h (decodedCleanSources ts p T) =
          cleanSourceTreePairBag ts d p h (decodedCleanSources ts p r.known) at ht
      rw [prefixAtomicRun_succ_some ts d p h hNo W D hD n S hS b hn]
      rw [cleanMass_prepend_clean,prependCompactAtomicEvent_known]
      change cleanEventTreePairs (match actualPrefixAtomicEventCode ts d p h hNo W D hD S hS b s hn e rfl with
        | .inl P => ⟨ts e.1.1,ts b.1,P⟩ :: r.clean
        | .inr _ => r.clean) +
          cleanSourceTreePairBag ts d p h (decodedCleanSources ts p S) =
            cleanSourceTreePairBag ts d p h (decodedCleanSources ts p r.known)
      unfold actualPrefixAtomicEventCode
      split_ifs with hm
      · have hc := decodedCleanSources_clean_step ts d p h W D hD S hS b hn hm
        have hreceiver := (prefix_online_clean_source_receiver ts d p h W D hD S hS
          b s hn e rfl hm).2
        have heq : decodedCleanSources ts p T = insert e.1.1 (decodedCleanSources ts p S) := hc.2
        have hbag : cleanSourceTreePairBag ts d p h (decodedCleanSources ts p T) =
            {(ts e.1.1,ts b.1)} + cleanSourceTreePairBag ts d p h (decodedCleanSources ts p S) := by
          rw [heq,cleanSourceTreePairBag_insert ts d p h _ _ hc.1,hreceiver]
        rw [hbag] at ht
        change ((ts e.1.1,ts b.1) ::ₘ cleanEventTreePairs r.clean) +
          cleanSourceTreePairBag ts d p h (decodedCleanSources ts p S) = _
        rw [← Multiset.singleton_add]
        calc
          _ = cleanEventTreePairs r.clean + ({(ts e.1.1,ts b.1)} +
              cleanSourceTreePairBag ts d p h (decodedCleanSources ts p S)) := by ac_rfl
          _ = _ := ht
      · have hc := decodedCleanSources_ordinary_step ts d p h W D hD S hS b hn hm
        change decodedCleanSources ts p T = decodedCleanSources ts p S at hc
        rw [hc] at ht
        exact ht

/-- Clean packet tree values are exactly the canonical clean-pair values,
with no independently stored pairing or coefficient-position labels. -/
theorem actualPrefixTreeRun_clean_treePairs {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p) :
    cleanEventTreePairs (actualPrefixTreeRun ts d p h hNo W).compact.clean =
      cleanSourceTreePairBag ts d p h (cleanGoodFirstPositions ts p) := by
  let R := actualPrefixAtomicRun ts d p h hNo W
  have hh := prefixAtomicRun_clean_treePair_balance ts d p h hNo W (mateVertexCuts ts W) rfl
    (regularNonfirstRows ts (mateVertexCuts ts W) p).card ∅ (cleanBlockAtomicState_empty ts d p h W)
  have hzero : decodedCleanSources ts p ∅ = ∅ := by simp [decodedCleanSources]
  have hzeroBag : cleanSourceTreePairBag ts d p h ∅ = 0 := rfl
  rw [hzero,hzeroBag,add_zero] at hh
  have hcover := actualPrefixAtomicRun_covers_regularRows ts d p h hNo W
  have hfull : decodedCleanSources ts p R.known = cleanGoodFirstPositions ts p := by
    ext i
    constructor
    · intro hi
      exact ((mem_decodedCleanSources ts p R.known i).mp hi).1
    · intro hi
      let b := prefixBoundaryRow ts i
      have hr : RegularSquare ts p b := cleanGoodFirstPositions_square_not_exceptional ts p i hi b.2
      have hbD : b ∈ regularRowsOfCut ts (mateVertexCuts ts W) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,(square_not_mem_mateVertexCuts_iff ts W b).mpr hr⟩
      exact (mem_decodedCleanSources ts p R.known i).mpr ⟨hi,b,hcover hbD,rfl⟩
  change cleanEventTreePairs R.clean = cleanSourceTreePairBag ts d p h (decodedCleanSources ts p R.known) at hh
  rw [hfull] at hh
  rw [actualPrefixTreeRun_compact]
  exact hh

theorem actualPrefixTreeRun_clean_pair_product {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p)
    (w : Quantitative.DerivationTree → Quantitative.DerivationTree → ℝ) :
    ((actualPrefixTreeRun ts d p h hNo W).compact.clean.map (fun P => w P.1 P.2.1)).prod =
      ∏ i ∈ cleanGoodFirstPositions ts p, w (ts i) (ts (firstReuseReceiver ts d p h i)) := by
  have hh := congrArg (fun B : Multiset (Quantitative.DerivationTree × Quantitative.DerivationTree) =>
    (B.map (fun z => w z.1 z.2)).prod) (actualPrefixTreeRun_clean_treePairs ts d p h hNo W)
  simpa only [cleanEventTreePairs,cleanSourceTreePairBag,Multiset.map_coe,Multiset.map_map,List.map_map,
    Function.comp_def,Multiset.prod_coe,← Finset.prod_eq_multiset_prod] using hh

theorem actualPrefixTreeRun_ordinary_product {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p) (w : Quantitative.DerivationTree → ℝ) :
    ((actualPrefixTreeRun ts d p h hNo W).trees.map w).prod =
      ∏ i ∈ cleanUnpairedPositions ts d p h, w (ts i) := by
  have hh := congrArg (fun B : Multiset Quantitative.DerivationTree => (B.map w).prod)
    (actualPrefixTreeRun_trees_bag ts d p h hNo W)
  simpa only [revealedTreeBag,Multiset.map_coe,Multiset.map_map,Function.comp_def,
    Multiset.prod_coe,← Finset.prod_eq_multiset_prod] using hh

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `prefix_wick_weight` -/

section

/-!
# Actual single-Wick weight allocated to the extracted streams

The finite-label factor is separated from Wick multiplicity. Exact clean
and unmatched tree conservation transfer the original coefficient product
to the actual streams. The only aspect correction is 8^deficit. Clean
payloads are normalized to one orientation alphabet; their weight contains
no independent automorphism or Hermite factor. Those choices already live
in the payload. Ordinary primary symbols are counted later, at their actual
unmatched cost, before replacing gamma/2 by gamma.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

noncomputable def actualWickLabelFactor {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d m : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) : ℝ :=
  (m.descFactorial (Nat.card (Quotient p.square)) : ℝ) *
    (d.descFactorial (Nat.card (Quotient p.circle)) : ℝ) *
      (d : ℝ)⁻¹ ^ (2 * ∑ i, (ts i).cost)

theorem actualWickLabelFactor_nonneg {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d m : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) : 0 ≤ actualWickLabelFactor ts d m p := by
  unfold actualWickLabelFactor
  positivity

theorem overlapWeight_eq_labelFactor_mul_contractionCount {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d m : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) :
    overlapWeight d m p = actualWickLabelFactor ts d m p * (overlapContractionCount p : ℝ) := by
  unfold overlapWeight
  change (m.descFactorial (Nat.card (Quotient p.square)) : ℝ) *
    (d.descFactorial (Nat.card (Quotient p.circle)) : ℝ) * overlapMoment d p = _
  rw [overlapMoment_encoded_eq_contractionCount]
  unfold actualWickLabelFactor
  ring

/-- One actual Wick witness pays its own label factor. The contraction
count cancels here and is not multiplied into the extracted code again. -/
theorem actualWickLabelFactor_le_clean_aspect {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {d m : ℕ} (hd : 0 < d)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) {ρ : ℝ}
    (hcal : (m : ℝ) / (d : ℝ)^2 = ρ) (hρ : 1/8 ≤ ρ) (hρ1 : ρ ≤ 1) :
    actualWickLabelFactor ts d m p ≤
      (d : ℝ) * ((8 : ℝ)^(dimensionDeficit ts p).toNat *
        (ρ^(∑ i ∈ cleanGoodFirstPositions ts p, (ts i).cost) *
          Real.sqrt (ρ^(∑ i ∈ cleanUnpairedPositions ts d p h, (ts i).cost)))) *
        (d : ℝ)^(-(dimensionDeficit ts p : ℝ)) := by
  let : Nonempty (OverlapWickWitness p) := ⟨W⟩
  have hc : 0 < (overlapContractionCount p : ℝ) := by
    have hn : 0 < Nat.card (OverlapWickWitness p) := Nat.card_pos
    rw [overlapWickWitness_card] at hn
    exact_mod_cast hn
  have hh := overlapWeight_le_clean_aspect_allocation ts hd p h hcal hρ hρ1
  rw [overlapWeight_eq_labelFactor_mul_contractionCount ts d m p] at hh
  exact (mul_le_mul_iff_left₀ hc).mp hh

private theorem cleanLastPositions_prod {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (w : Quantitative.DerivationTree → ℝ) :
    (∏ i ∈ cleanLastPositions ts d p h, w (ts i)) =
      ∏ i ∈ cleanGoodFirstPositions ts p, w (ts (firstReuseReceiver ts d p h i)) := by
  unfold cleanLastPositions
  rw [Finset.prod_image]
  intro i hi j hj hij
  obtain ⟨hiF,hig⟩ := (mem_goodFirstPositions ts p i).mp (cleanGoodFirstPositions_subset ts p hi)
  obtain ⟨hjF,hjg⟩ := (mem_goodFirstPositions ts p j).mp (cleanGoodFirstPositions_subset ts p hj)
  exact nonexceptional_firstReuseReceiver_injective ts d p h i j hiF hjF hig hjg hij

theorem actual_clean_unpaired_coefficient_partition {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (w : Quantitative.DerivationTree → ℝ) :
    (∏ i, w (ts i)) =
      (∏ i ∈ cleanGoodFirstPositions ts p, w (ts i) * w (ts (firstReuseReceiver ts d p h i))) *
        ∏ i ∈ cleanUnpairedPositions ts d p h, w (ts i) := by
  have hh : (∏ i ∈ cleanUnpairedPositions ts d p h, w (ts i)) *
      (∏ i ∈ cleanGoodFirstPositions ts p ∪ cleanLastPositions ts d p h, w (ts i)) =
        ∏ i, w (ts i) := Finset.prod_sdiff (Finset.subset_univ _)
  rw [Finset.prod_union (cleanGoodFirstPositions_disjoint_cleanLastPositions ts d p h),
    cleanLastPositions_prod ts d p h w] at hh
  rw [Finset.prod_mul_distrib]
  exact hh.symm.trans (by ring)

noncomputable def normalizedCleanPacketWeight (ρ : ℝ) (f : Quantitative.DerivationTree →₀ ℝ)
    (P : NormalizedTreeCleanPacket) : ℝ := |f P.1| * |f P.2.1| * ρ ^ P.1.cost

noncomputable def extractedOrdinaryWordWeight (ρ : ℝ) (f : Quantitative.DerivationTree →₀ ℝ)
    (L : List Quantitative.DerivationTree) : ℝ :=
  (L.map (fun t => |f t|)).prod * Real.sqrt (ρ ^ (L.map Quantitative.DerivationTree.cost).sum)

theorem normalizedCleanPacketWeight_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ)
    (f : Quantitative.DerivationTree →₀ ℝ) (P : NormalizedTreeCleanPacket) :
    0 ≤ normalizedCleanPacketWeight ρ f P := by
  exact mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (pow_nonneg hρ _)

theorem extractedOrdinaryWordWeight_nonneg (ρ : ℝ) (f : Quantitative.DerivationTree →₀ ℝ)
    (L : List Quantitative.DerivationTree) : 0 ≤ extractedOrdinaryWordWeight ρ f L := by
  apply mul_nonneg
  · apply List.prod_nonneg
    intro a ha
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
    exact abs_nonneg _
  · exact Real.sqrt_nonneg _

theorem actualPrefixTreeRun_normalized_clean_weight {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p)
    (ρ : ℝ) (f : Quantitative.DerivationTree →₀ ℝ) :
    (((actualPrefixTreeRun ts d p h hNo W).compact.clean.map normalizeTreeCleanPacket).map
      (normalizedCleanPacketWeight ρ f)).prod =
      (∏ i ∈ cleanGoodFirstPositions ts p, |f (ts i)| * |f (ts (firstReuseReceiver ts d p h i))|) *
        ρ ^ (∑ i ∈ cleanGoodFirstPositions ts p, (ts i).cost) := by
  have hh := actualPrefixTreeRun_clean_pair_product ts d p h hNo W
    (fun t u => |f t| * |f u| * ρ ^ t.cost)
  simpa only [List.map_map,Function.comp_def,normalizedCleanPacketWeight,normalizeTreeCleanPacket,
    Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum] using hh

theorem actualPrefixTreeRun_ordinary_weight {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p)
    (ρ : ℝ) (f : Quantitative.DerivationTree →₀ ℝ) :
    extractedOrdinaryWordWeight ρ f (actualPrefixTreeRun ts d p h hNo W).trees =
      (∏ i ∈ cleanUnpairedPositions ts d p h, |f (ts i)|) *
        Real.sqrt (ρ ^ (∑ i ∈ cleanUnpairedPositions ts d p h, (ts i).cost)) := by
  unfold extractedOrdinaryWordWeight
  rw [actualPrefixTreeRun_ordinary_product,actualPrefixTreeRun_trees_cost]

/-- Actual original absolute coefficients and one Wick label factor are
bounded by the weights of the REAL emitted normalized packet/ordinary
streams. This is pointwise before any finite alphabet summation. -/
theorem actualWickCoefficientWeight_le_extracted_streams {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {d m : ℕ} (hd : 0 < d)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p)
    (f : Quantitative.DerivationTree →₀ ℝ) {ρ : ℝ}
    (hcal : (m : ℝ) / (d : ℝ)^2 = ρ) (hρ : 1/8 ≤ ρ) (hρ1 : ρ ≤ 1) :
    (∏ i, |f (ts i)|) * actualWickLabelFactor ts d m p ≤
      (d : ℝ) * (8 : ℝ)^(dimensionDeficit ts p).toNat *
        (d : ℝ)^(-(dimensionDeficit ts p : ℝ)) *
        (((actualPrefixTreeRun ts d p h hNo W).compact.clean.map normalizeTreeCleanPacket).map
          (normalizedCleanPacketWeight ρ f)).prod *
        extractedOrdinaryWordWeight ρ f (actualPrefixTreeRun ts d p h hNo W).trees := by
  have hb := actualWickLabelFactor_le_clean_aspect ts hd p h W hcal hρ hρ1
  have hc : 0 ≤ ∏ i, |f (ts i)| := Finset.prod_nonneg (fun _ _ => abs_nonneg _)
  have hh := mul_le_mul_of_nonneg_left hb hc
  rw [actual_clean_unpaired_coefficient_partition ts d p h (fun t => |f t|)] at hh
  rw [actualPrefixTreeRun_normalized_clean_weight,actualPrefixTreeRun_ordinary_weight,
    actual_clean_unpaired_coefficient_partition ts d p h (fun t => |f t|)]
  convert hh using 1
  ring

/-- The actual emitted ordinary values lie in the original coefficient
support; no unrelated tree word is inserted into the weighted alphabet. -/
theorem actualPrefixTreeRun_ordinary_supported {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p)
    (f : Quantitative.DerivationTree →₀ ℝ) (hs : ∀ i, ts i ∈ f.support) :
    ∀ t ∈ (actualPrefixTreeRun ts d p h hNo W).trees, t ∈ f.support := by
  intro t ht
  have ht' : t ∈ ((actualPrefixTreeRun ts d p h hNo W).trees : Multiset Quantitative.DerivationTree) := ht
  rw [actualPrefixTreeRun_trees_bag] at ht'
  obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp ht'
  exact hs i

theorem actualPrefixTreeRun_clean_supported {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p)
    (f : Quantitative.DerivationTree →₀ ℝ) (hs : ∀ i, ts i ∈ f.support) :
    ∀ P ∈ (actualPrefixTreeRun ts d p h hNo W).compact.clean,
      P.1 ∈ f.support ∧ P.2.1 ∈ f.support := by
  intro P hP
  have hmem : (P.1,P.2.1) ∈ cleanEventTreePairs
      (actualPrefixTreeRun ts d p h hNo W).compact.clean := by
    change (P.1,P.2.1) ∈ ((actualPrefixTreeRun ts d p h hNo W).compact.clean.map
      (fun Q => (Q.1,Q.2.1)))
    exact List.mem_map.mpr ⟨P,hP,rfl⟩
  rw [actualPrefixTreeRun_clean_treePairs] at hmem
  obtain ⟨i,hi,he⟩ := Multiset.mem_map.mp hmem
  have hiP : ts i = P.1 := congrArg Prod.fst he
  have hjP : ts (firstReuseReceiver ts d p h i) = P.2.1 := congrArg Prod.snd he
  constructor
  · rw [← hiP]
    exact hs i
  · rw [← hjP]
    exact hs (firstReuseReceiver ts d p h i)

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `prefix_supported_streams` -/

section

/-!
# Actual supported finite stream words and cost-sensitive padding

The actual normalized clean packets and unmatched tree bytes are indexed
by their own finite lengths. Their weights agree exactly with the finite
alphabet weights. Primary padding uses half the actual unmatched cost;
secondary padding uses only the proved positive-deficit owner budget.
Equality of padded words retains literal append-padding equality, which
allows the actual parser to ignore unused suffixes without storing lengths.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

open Quantitative ProperOrbitCoefficientMass CostConstrainedWords

noncomputable def actualSupportedCleanWord {k : ℕ}
    (ts : Fin k → DerivationTree) (d : ℕ) (p : TraceOverlapPattern (Shapes ts))
    (h : overlapMoment d p ≠ 0) (hNo : NoAdjacentFR p) (W : OverlapWickWitness p)
    (f : DerivationTree →₀ ℝ) (hs : ∀ i, ts i ∈ f.support) :
    Fin (actualPrefixTreeRun ts d p h hNo W).compact.clean.length → SupportedCleanPairPayload f :=
  fun i =>
    let P := (actualPrefixTreeRun ts d p h hNo W).compact.clean.get i
    let hP := actualPrefixTreeRun_clean_supported ts d p h hNo W f hs P (List.get_mem _ _)
    ⟨⟨P.1,hP.1⟩,⟨P.2.1,hP.2⟩,normalizeCleanPayload P.2.2⟩

noncomputable def actualSupportedOrdinaryWord {k : ℕ}
    (ts : Fin k → DerivationTree) (d : ℕ) (p : TraceOverlapPattern (Shapes ts))
    (h : overlapMoment d p ≠ 0) (hNo : NoAdjacentFR p) (W : OverlapWickWitness p)
    (f : DerivationTree →₀ ℝ) (hs : ∀ i, ts i ∈ f.support) :
    Fin (actualPrefixTreeRun ts d p h hNo W).trees.length → f.support :=
  fun i => ⟨(actualPrefixTreeRun ts d p h hNo W).trees.get i,
    actualPrefixTreeRun_ordinary_supported ts d p h hNo W f hs _ (List.get_mem _ _)⟩

noncomputable def forgetSupportedCleanPacket {f : DerivationTree →₀ ℝ}
    (P : SupportedCleanPairPayload f) : NormalizedTreeCleanPacket := ⟨P.1.val,P.2.1.val,P.2.2⟩

theorem actualSupportedOrdinaryWord_ofFn {k : ℕ}
    (ts : Fin k → DerivationTree) (d : ℕ) (p : TraceOverlapPattern (Shapes ts))
    (h : overlapMoment d p ≠ 0) (hNo : NoAdjacentFR p) (W : OverlapWickWitness p)
    (f : DerivationTree →₀ ℝ) (hs : ∀ i, ts i ∈ f.support) :
    List.ofFn (fun i => (actualSupportedOrdinaryWord ts d p h hNo W f hs i).val) =
      (actualPrefixTreeRun ts d p h hNo W).trees := by
  exact List.ofFn_get _

theorem actualSupportedCleanWord_ofFn {k : ℕ}
    (ts : Fin k → DerivationTree) (d : ℕ) (p : TraceOverlapPattern (Shapes ts))
    (h : overlapMoment d p ≠ 0) (hNo : NoAdjacentFR p) (W : OverlapWickWitness p)
    (f : DerivationTree →₀ ℝ) (hs : ∀ i, ts i ∈ f.support) :
    List.ofFn (fun i => forgetSupportedCleanPacket (actualSupportedCleanWord ts d p h hNo W f hs i)) =
      (actualPrefixTreeRun ts d p h hNo W).compact.clean.map normalizeTreeCleanPacket := by
  change List.ofFn (fun i => normalizeTreeCleanPacket
    ((actualPrefixTreeRun ts d p h hNo W).compact.clean.get i)) = _
  rw [List.ofFn_comp' (actualPrefixTreeRun ts d p h hNo W).compact.clean.get
    normalizeTreeCleanPacket,List.ofFn_get]

theorem prefix_list_get_sum {α : Type*} (L : List α) (f : α → ℕ) :
    (∑ i : Fin L.length, f (L.get i)) = (L.map f).sum := by
  rw [← Fin.sum_ofFn,List.ofFn_comp' L.get f,List.ofFn_get]

theorem prefix_list_get_prod {α : Type*} (L : List α) (f : α → ℝ) :
    (∏ i : Fin L.length, f (L.get i)) = (L.map f).prod := by
  rw [← Fin.prod_ofFn,List.ofFn_comp' L.get f,List.ofFn_get]

theorem actualSupportedOrdinaryWord_cost {k : ℕ}
    (ts : Fin k → DerivationTree) (d : ℕ) (p : TraceOverlapPattern (Shapes ts))
    (h : overlapMoment d p ≠ 0) (hNo : NoAdjacentFR p) (W : OverlapWickWitness p)
    (f : DerivationTree →₀ ℝ) (hs : ∀ i, ts i ∈ f.support) :
    (∑ i, ((actualSupportedOrdinaryWord ts d p h hNo W f hs i).val).cost) =
      ((actualPrefixTreeRun ts d p h hNo W).trees.map DerivationTree.cost).sum :=
  prefix_list_get_sum _ DerivationTree.cost

theorem actualSupportedOrdinaryWord_cost_le {k T : ℕ}
    (ts : Fin k → DerivationTree) (d : ℕ) (p : TraceOverlapPattern (Shapes ts))
    (h : overlapMoment d p ≠ 0) (hNo : NoAdjacentFR p) (W : OverlapWickWitness p)
    (f : DerivationTree →₀ ℝ) (hs : ∀ i, ts i ∈ f.support) (hsize : ∀ i, (ts i).cost ≤ T) :
    (∑ i, ((actualSupportedOrdinaryWord ts d p h hNo W f hs i).val).cost) ≤
      28*T*(dimensionDeficit ts p).toNat := by
  rw [actualSupportedOrdinaryWord_cost,actualPrefixTreeRun_trees_cost]
  have hh := cleanUnpairedPositions_cost_le_twenty_eight_deficit ts d p h hsize
  rw [← Int.toNat_of_nonneg (dimensionDeficit_nonneg ts d p h)] at hh
  exact_mod_cast hh

theorem actualSupportedCleanWord_weight {k : ℕ}
    (ts : Fin k → DerivationTree) (d : ℕ) (p : TraceOverlapPattern (Shapes ts))
    (h : overlapMoment d p ≠ 0) (hNo : NoAdjacentFR p) (W : OverlapWickWitness p)
    (f : DerivationTree →₀ ℝ) (hs : ∀ i, ts i ∈ f.support) (γ : ℝ) :
    cleanPayloadWordWeight f γ (actualPrefixTreeRun ts d p h hNo W).compact.clean.length
      (actualSupportedCleanWord ts d p h hNo W f hs) =
      (((actualPrefixTreeRun ts d p h hNo W).compact.clean.map normalizeTreeCleanPacket).map
        (normalizedCleanPacketWeight (γ/2) f)).prod := by
  change (∏ i : Fin (actualPrefixTreeRun ts d p h hNo W).compact.clean.length,
    normalizedCleanPacketWeight (γ/2) f (normalizeTreeCleanPacket
      ((actualPrefixTreeRun ts d p h hNo W).compact.clean.get i))) = _
  rw [prefix_list_get_prod (actualPrefixTreeRun ts d p h hNo W).compact.clean
    (fun P => normalizedCleanPacketWeight (γ/2) f (normalizeTreeCleanPacket P)),List.map_map]
  rfl

theorem actualSupportedOrdinaryWord_weight {k : ℕ}
    (ts : Fin k → DerivationTree) (d : ℕ) (p : TraceOverlapPattern (Shapes ts))
    (h : overlapMoment d p ≠ 0) (hNo : NoAdjacentFR p) (W : OverlapWickWitness p)
    (f : DerivationTree →₀ ℝ) (hs : ∀ i, ts i ∈ f.support) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    discountedWord ρ f (actualSupportedOrdinaryWord ts d p h hNo W f hs) =
      extractedOrdinaryWordWeight ρ f (actualPrefixTreeRun ts d p h hNo W).trees := by
  rw [discountedWord_eq_cost_factor hρ,actualSupportedOrdinaryWord_cost]
  change (∏ i : Fin (actualPrefixTreeRun ts d p h hNo W).trees.length,
    |f ((actualPrefixTreeRun ts d p h hNo W).trees.get i)|) * _ = _
  unfold extractedOrdinaryWordWeight
  rw [prefix_list_get_prod (actualPrefixTreeRun ts d p h hNo W).trees (fun t => |f t|)]

/-- Pointwise original coefficient/Wick mass in the exact finite supported
alphabet used by the sharp clean-code sum. -/
theorem actualWickCoefficientWeight_le_supported_streams {k : ℕ}
    (ts : Fin k → DerivationTree) {d m : ℕ} (hd : 0 < d)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p)
    (f : DerivationTree →₀ ℝ) (hs : ∀ i, ts i ∈ f.support) {γ : ℝ}
    (hcal : (m : ℝ)/(d : ℝ)^2 = γ/2) (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 2) :
    (∏ i, |f (ts i)|) * actualWickLabelFactor ts d m p ≤
      (d : ℝ) * (8 : ℝ)^(dimensionDeficit ts p).toNat *
        (d : ℝ)^(-(dimensionDeficit ts p : ℝ)) *
        cleanPayloadWordWeight f γ (actualPrefixTreeRun ts d p h hNo W).compact.clean.length
          (actualSupportedCleanWord ts d p h hNo W f hs) *
        discountedWord (γ/2) f (actualSupportedOrdinaryWord ts d p h hNo W f hs) := by
  rw [actualSupportedCleanWord_weight,actualSupportedOrdinaryWord_weight ts d p h hNo W f hs
    (by linarith : 0 ≤ γ/2)]
  exact actualWickCoefficientWeight_le_extracted_streams ts hd p h hNo W f hcal
    (by linarith) (by linarith)

/-- A finite word representing a literal stream plus a zero suffix. -/
noncomputable def paddedSymbolWord {α : Type*} (zero : α) (L : List α) (n : ℕ)
    (hlen : L.length ≤ n) : Fin n → α := fun i =>
  (L ++ List.replicate (n-L.length) zero).get ⟨i.val,by
    rw [List.length_append,List.length_replicate]
    omega⟩

theorem paddedSymbolWord_ofFn {α : Type*} (zero : α) (L : List α) (n : ℕ)
    (hlen : L.length ≤ n) :
    List.ofFn (paddedSymbolWord zero L n hlen) = L ++ List.replicate (n-L.length) zero := by
  apply List.ext_getElem
  · simp only [List.length_ofFn,List.length_append,List.length_replicate]
    omega
  · intro i hi hj
    simp only [List.getElem_ofFn,paddedSymbolWord,List.get_eq_getElem]

theorem paddedSymbolWord_append_eq_of_eq {α : Type*} (zero : α) (L M : List α) (n : ℕ)
    (hL : L.length ≤ n) (hM : M.length ≤ n)
    (he : paddedSymbolWord zero L n hL = paddedSymbolWord zero M n hM) :
    L ++ List.replicate (n-L.length) zero = M ++ List.replicate (n-M.length) zero := by
  have hh := congrArg List.ofFn he
  simpa only [paddedSymbolWord_ofFn] using hh

theorem actualPrefixTreeRun_primary_half_cost {k : ℕ}
    (ts : Fin k → DerivationTree) (d : ℕ) (p : TraceOverlapPattern (Shapes ts))
    (h : overlapMoment d p ≠ 0) (hNo : NoAdjacentFR p) (W : OverlapWickWitness p)
    (f : DerivationTree →₀ ℝ) (hs : ∀ i, ts i ∈ f.support) :
    (actualPrefixTreeRun ts d p h hNo W).compact.primary.length ≤
      (∑ i, ((actualSupportedOrdinaryWord ts d p h hNo W f hs i).val).cost)/2 := by
  rw [actualSupportedOrdinaryWord_cost]
  have hh := actualPrefixTreeRun_primary_cost_le ts d p h hNo W
  omega

noncomputable def actualPaddedPrimaryWord {k : ℕ}
    (ts : Fin k → DerivationTree) (d : ℕ) (p : TraceOverlapPattern (Shapes ts))
    (h : overlapMoment d p ≠ 0) (hNo : NoAdjacentFR p) (W : OverlapWickWitness p)
    (f : DerivationTree →₀ ℝ) (hs : ∀ i, ts i ∈ f.support) :
    Fin ((∑ i, ((actualSupportedOrdinaryWord ts d p h hNo W f hs i).val).cost)/2) → Fin 2 :=
  paddedSymbolWord 0 _ _ (actualPrefixTreeRun_primary_half_cost ts d p h hNo W f hs)

/-- The actual sparse secondary stream has a positive-deficit bound even
without requiring the pattern to be presented as a particular greedy core. -/
theorem actualPrefixTreeRun_secondary_deficit {k : ℕ}
    (ts : Fin k → DerivationTree) (d : ℕ) (p : TraceOverlapPattern (Shapes ts))
    (h : overlapMoment d p ≠ 0) (hNo : NoAdjacentFR p) (W : OverlapWickWitness p)
    (hδ : 0 < dimensionDeficit ts p) :
    (actualPrefixTreeRun ts d p h hNo W).compact.secondary.length ≤
      96*(dimensionDeficit ts p).toNat := by
  have he := exceptionalSquareOccurrences_card_le_six_deficit ts d p h
  have hm := middleStepCircleOccurrences_card_le_four_deficit ts d p h
  have ht := coreTraceGlueCuts_card_le ts d p h
  have hf := coreFRunStarts_card_le_middle_add_one p hNo
  have hs := middleStepCount_le_twice_deficit ts d p h
  have hc := cuts_card_le ts p
  have ho := actual_sourceBadOwnerRows_card_le ts W
  have hr := actualPrefixAtomicRun_secondary_le ts d p h hNo W
  rw [← actualPrefixTreeRun_compact] at hr
  have htI : ((coreTraceGlueCuts p).card : ℤ) ≤
      1 + 2*(middleStepCount p : ℤ) + (coreFRunStarts p).card := by exact_mod_cast ht
  have hfI : ((coreFRunStarts p).card : ℤ) ≤ (middleStepCount p : ℤ) + 1 := by exact_mod_cast hf
  have hcI : ((cuts ts p).card : ℤ) ≤
      ((middleStepCircleOccurrences p).card : ℤ) + (coreTraceGlueCuts p).card := by exact_mod_cast hc
  have hoI : ((sourceBadOwnerRows ts (mateVertexCuts ts W)).card : ℤ) ≤
      4*((exceptionalSquareOccurrences p).card : ℤ) + 6*((cuts ts p).card : ℤ) := by exact_mod_cast ho
  have hrI : (((actualPrefixTreeRun ts d p h hNo W).compact.secondary.length : ℕ) : ℤ) ≤
      (sourceBadOwnerRows ts (mateVertexCuts ts W)).card := by exact_mod_cast hr
  omega

noncomputable def actualPaddedSecondaryWord {k : ℕ}
    (ts : Fin k → DerivationTree) (d : ℕ) (p : TraceOverlapPattern (Shapes ts))
    (h : overlapMoment d p ≠ 0) (hNo : NoAdjacentFR p) (W : OverlapWickWitness p)
    (hδ : 0 < dimensionDeficit ts p) : Fin (96*(dimensionDeficit ts p).toNat) → Fin 3 :=
  paddedSymbolWord 0 _ _ (actualPrefixTreeRun_secondary_deficit ts d p h hNo W hδ)

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
