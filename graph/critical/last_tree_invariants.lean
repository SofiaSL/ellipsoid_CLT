import graph.critical.last
import graph.varying.boundary_mode
import graph.critical.last_tagged_directions
import graph.core.prefix_supported_streams
import graph.core.prefix_tree

/-!
# Last tree invariants

This module collects the following parts, each in its own section:

- `last_boundary_mode`: The boundary clean test under the actual weak LAST history
- `last_clean_mass`: Exact whole-clean-pair coefficient mass in the actual LAST run
- `last_tree_run`: Actual first-touch tree values in the canonical LAST-only run
- `last_tree_coverage`: The actual LAST tree run reveals its complete original word
- `last_tree_invariants`: Initialized dictionary invariants for the actual LAST traversal
-/

/-! ## `last_boundary_mode` -/

section

/-! # The boundary clean test under the actual weak LAST history

The first receiver is forced by previously decoded LAST rows. At a literal
receiver boundary its row-closed image fills the receiver, deriving equal
cost from the R tag. Thus the raw test needs no unknown tree size or mode bit.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

theorem cleanGoodFirstPositions_iff_R_of_boundary_last_first_touch {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (i j : Fin k) (hF : FirstBlockStep p i)
    (hregular : ∀ a : Fin (Shapes ts i).squares, RegularSquare ts p ⟨i,a⟩)
    (S : Finset (SquareOccurrence (Shapes ts))) (hclosed : PairClosed ts W S)
    (hprior : ∀ a : SquareOccurrence (Shapes ts), a.1 < j →
      RegularSquare ts p a → squareLast p a = a.1 → a ∈ S)
    (huntouched : ∀ a : Fin (Shapes ts i).squares,
      (⟨i,a⟩ : SquareOccurrence (Shapes ts)) ∉ S)
    (a : Fin (Shapes ts i).squares) (s : RowFiber ts ⟨i,a⟩)
    (b : Fin (Shapes ts j).squares) (t : RowFiber ts ⟨j,b⟩)
    (ht : t.1.val < 2)
    (hm : W.mate (rowFiberSlot ts ⟨i,a⟩ s) = rowFiberSlot ts ⟨j,b⟩ t) :
    i ∈ cleanGoodFirstPositions ts p ↔ LastBlockStep p j := by
  have henter : (W.mate (rowFiberSlot ts ⟨i,a⟩ s)).1.1 = j :=
    congrArg (fun x : FourierSlotOccurrence (Shapes ts) => x.1.1) hm
  have hfirst := firstReuseReceiver_eq_of_chronological_last_entering_mate
    ts d p h W i j hF hregular S hclosed hprior huntouched a s henter
  have hclean := cleanGoodFirstPositions_iff_chronological_last_first_touch
    ts d p h W i j hF hregular S hclosed hprior huntouched a s henter
  refine ⟨fun hi => (hclean.mp hi).1, ?_⟩
  intro hR
  obtain ⟨hij,hmin,hshare⟩ := firstReuseReceiver_spec ts d p h i hF
  rw [hfirst] at hij hmin hshare
  have hcircle := W.mate_circle_class (rowFiberSlot ts ⟨i,a⟩ s)
  rw [hm] at hcircle
  change Quotient.mk p.circle ⟨j,t.1⟩ = Quotient.mk p.circle ⟨i,s.1⟩ at hcircle
  have hcost := first_reuse_R_cost_eq_of_boundary_touch
    ts d p h i j hij hF hR hmin hshare s.1 t.1 ht hcircle.symm
  exact hclean.mpr ⟨hR,hcost⟩

private theorem last_raw_untouched_iff {k : ℕ}
    {ts : Fin k → Quantitative.DerivationTree} {d : ℕ}
    {p : TraceOverlapPattern (Shapes ts)} {h : overlapMoment d p ≠ 0}
    {W : OverlapWickWitness p} {X : PrefixRevealState k}
    (hX : PrefixRevealValid ts d p h W X) (i : Fin k) :
    (∀ a : Fin (Shapes ts i).squares,
      (⟨i,a⟩ : SquareOccurrence (Shapes ts)) ∉ prefixDecodedRows ts X.decodedRows) ↔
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

/-- The actual selected LAST source decides its boundary clean branch from
raw block tags, initial exceptional blocks and the decoded raw state. -/
theorem chronological_last_boundary_mode_iff_raw {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (X : PrefixRevealState k)
    (hX : PrefixRevealValid ts d p h W X)
    (E : Finset (SquareOccurrence (Shapes ts)))
    (b : SquareOccurrence (Shapes ts))
    (hn : nextUndecodedRow ts (regularLastRows ts p) (C0chronologicalRank ts E)
      (prefixDecodedRows ts X.decodedRows) = some b)
    (i : Fin k) (a : Fin (Shapes ts i).squares) (t : RowFiber ts ⟨i,a⟩)
    (hm : W.mate (rowFiberSlot ts b (C0canonicalEnter ts E b)) = rowFiberSlot ts ⟨i,a⟩ t)
    (hboundary : (C0canonicalEnter ts E b).1.val < 2) :
    ChronologicalCleanBlockMode ts p (prefixDecodedRows ts X.decodedRows) i b.1 ↔
      RawBoundaryCleanMode (FirstBlockStep p) (LastBlockStep p)
        (initialExceptionalTreeBlocks ts p) X.decodedRows i b.1 := by
  have hprior := next_regular_last_row_prior_decoded ts p E
    (prefixDecodedRows ts X.decodedRows) b hn
  have hb := (Finset.mem_sdiff.mp (nextUndecodedRow_spec ts (regularLastRows ts p)
    (C0chronologicalRank ts E) (prefixDecodedRows ts X.decodedRows) b hn).1).2
  constructor
  · rintro ⟨hF,hr,ht,hR,hcost⟩
    exact ⟨hF,(regular_block_iff_not_initial ts p i).mp hr,
      (last_raw_untouched_iff hX i).mp ht,hR⟩
  · rintro ⟨hF,hE,huntouched,hR⟩
    have hr := (regular_block_iff_not_initial ts p i).mpr hE
    have ht := (last_raw_untouched_iff hX i).mpr huntouched
    have hback : W.mate (rowFiberSlot ts ⟨i,a⟩ t) =
        rowFiberSlot ts b (C0canonicalEnter ts E b) := by
      have hh := congrArg W.mate hm
      rw [W.mate_involutive] at hh
      exact hh.symm
    have hclean := (cleanGoodFirstPositions_iff_R_of_boundary_last_first_touch ts d p h W i b.1
      hF hr (prefixDecodedRows ts X.decodedRows) hX.atomic.1 hprior ht a t b.2
      (C0canonicalEnter ts E b) hboundary hback).mpr hR
    have htarget : (W.mate (rowFiberSlot ts b (C0canonicalEnter ts E b))).1.1 = i :=
      congrArg (fun x : FourierSlotOccurrence (Shapes ts) => x.1.1) hm
    have hlast := (cleanLastPositions_iff_entering_target_cleanFirst ts d p h W
      (rowFiberSlot ts b (C0canonicalEnter ts E b)) i htarget).mpr hclean
    exact (chronological_last_clean_mode_iff_cleanLast ts d p h W
      (prefixDecodedRows ts X.decodedRows) hX.atomic b (C0canonicalEnter ts E b) hb
      hprior i a t hm).mpr hlast

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `last_clean_mass` -/

section

/-! # Exact whole-clean-pair coefficient mass in the actual LAST run

The emitted packet tree pairs are exactly the actual clean canonical pairs,
as a multiset. Thus each clean pair contributes its coefficient and aspect
weight exactly once. Combining this with the existing whole-payload mass
identity gives one covariance, without a second row-star or Hermite factor.
No independent pairing or coefficient-position record is stored.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

theorem last_decodedCleanSources_clean_step {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (E : Finset (SquareOccurrence (Shapes ts)))
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : CleanBlockAtomicState ts d p h W S)
    (b : SquareOccurrence (Shapes ts))
    (hn : nextUndecodedRow ts (regularLastRows ts p) (C0chronologicalRank ts E) S = some b)
    (hm : ChronologicalCleanBlockMode ts p S
      (W.mate (rowFiberSlot ts b (C0canonicalEnter ts E b))).1.1 b.1) :
    let i := (W.mate (rowFiberSlot ts b (C0canonicalEnter ts E b))).1.1
    i ∉ decodedCleanSources ts p S ∧
      decodedCleanSources ts p
        (chronologicalOnlineAtomicStep ts d p h W S b (C0canonicalEnter ts E b)) =
        insert i (decodedCleanSources ts p S) := by
  let s := C0canonicalEnter ts E b
  let e := W.mate (rowFiberSlot ts b s)
  have hc := last_online_clean_source_receiver ts d p h W E S hS b s hn e rfl hm
  have hT : chronologicalOnlineAtomicStep ts d p h W S b s = S ∪ cleanPairRowSupport ts e.1.1 b.1 := by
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
    · exact Finset.mem_insert.mpr (Or.inr ((mem_decodedCleanSources ts p S i).mpr ⟨hci,a,ha,hai⟩))
    · rcases (mem_cleanPairRowSupport ts e.1.1 b.1 a).mp ha with ha | ha
      · exact Finset.mem_insert.mpr (Or.inl (hai.symm.trans ha))
      · exact False.elim (hjF ((hai.symm.trans ha) ▸ hci))
  · intro hi
    rcases Finset.mem_insert.mp hi with hi | hi
    · subst i
      apply (mem_decodedCleanSources ts p _ e.1.1).mpr
      refine ⟨hc.1,⟨e.1.1,encodedRootRow ts e.1.1⟩,Finset.mem_union_right S ?_,rfl⟩
      exact (mem_cleanPairRowSupport ts e.1.1 b.1 _).mpr (Or.inl rfl)
    · obtain ⟨hci,a,ha,hai⟩ := (mem_decodedCleanSources ts p S i).mp hi
      exact (mem_decodedCleanSources ts p _ i).mpr ⟨hci,a,Finset.mem_union_left _ ha,hai⟩

theorem last_decodedCleanSources_ordinary_step {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (E : Finset (SquareOccurrence (Shapes ts)))
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : CleanBlockAtomicState ts d p h W S)
    (b : SquareOccurrence (Shapes ts))
    (hn : nextUndecodedRow ts (regularLastRows ts p) (C0chronologicalRank ts E) S = some b)
    (hm : ¬ChronologicalCleanBlockMode ts p S
      (W.mate (rowFiberSlot ts b (C0canonicalEnter ts E b))).1.1 b.1) :
    decodedCleanSources ts p
      (chronologicalOnlineAtomicStep ts d p h W S b (C0canonicalEnter ts E b)) =
      decodedCleanSources ts p S := by
  let s := C0canonicalEnter ts E b
  have hu := last_ordinary_source_unpaired ts d p h W E S hS b hn hm
  have hmU := cleanUnpairedRows_pairClosed ts d p h W b
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩)
  have hmu : (squareMate ts W b).1 ∈ cleanUnpairedPositions ts d p h := (Finset.mem_filter.mp hmU).2
  have hT : chronologicalOnlineAtomicStep ts d p h W S b s = advancePair ts W S b := by
    change (if ChronologicalCleanBlockMode ts p S
      (W.mate (rowFiberSlot ts b s)).1.1 b.1 then _ else _) = _
    exact ite_eq_right hm
  rw [hT]
  ext i
  constructor
  · intro hi
    obtain ⟨hci,a,ha,hai⟩ := (mem_decodedCleanSources ts p _ i).mp hi
    simp only [advancePair,Finset.mem_insert] at ha
    rcases ha with rfl | rfl | ha
    · exact False.elim ((Finset.mem_sdiff.mp hu).2 (Finset.mem_union_left _ (hai.symm ▸ hci)))
    · exact False.elim ((Finset.mem_sdiff.mp hmu).2 (Finset.mem_union_left _ (hai.symm ▸ hci)))
    · exact (mem_decodedCleanSources ts p S i).mpr ⟨hci,a,ha,hai⟩
  · intro hi
    obtain ⟨hci,a,ha,hai⟩ := (mem_decodedCleanSources ts p S i).mp hi
    exact (mem_decodedCleanSources ts p _ i).mpr
      ⟨hci,a,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ha),hai⟩

theorem lastAtomicRun_clean_treePair_balance {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (hC0 : ∀ i, MiddleBlockStep p i → (middleCircles p i).card = 0)
    (E : Finset (SquareOccurrence (Shapes ts))) (n : ℕ)
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : CleanBlockAtomicState ts d p h W S) :
    cleanEventTreePairs (lastAtomicRun ts d p h W hC0 E n S hS).clean +
        cleanSourceTreePairBag ts d p h (decodedCleanSources ts p S) =
      cleanSourceTreePairBag ts d p h
        (decodedCleanSources ts p (lastAtomicRun ts d p h W hC0 E n S hS).known) := by
  induction n generalizing S with
  | zero => exact zero_add _
  | succ n ih =>
    cases hn : nextUndecodedRow ts (regularLastRows ts p) (C0chronologicalRank ts E) S with
    | none => rw [lastAtomicRun_succ_none ts d p h W hC0 E n S hS hn]; exact zero_add _
    | some b =>
      let s := C0canonicalEnter ts E b
      let e := W.mate (rowFiberSlot ts b s)
      let T := chronologicalOnlineAtomicStep ts d p h W S b s
      let hT := lastAtomicStep_atomic ts d p h W E S hS b hn
      let r := lastAtomicRun ts d p h W hC0 E n T hT
      have ht := ih T hT
      change cleanEventTreePairs r.clean + cleanSourceTreePairBag ts d p h (decodedCleanSources ts p T) =
        cleanSourceTreePairBag ts d p h (decodedCleanSources ts p r.known) at ht
      rw [lastAtomicRun_succ_some ts d p h W hC0 E n S hS b hn]
      by_cases hm : ChronologicalCleanBlockMode ts p S
        (W.mate (rowFiberSlot ts b (C0canonicalEnter ts E b))).1.1 b.1
      · have hc := last_decodedCleanSources_clean_step ts d p h W E S hS b hn hm
        have hreceiver := (last_online_clean_source_receiver ts d p h W E S hS b s hn e rfl hm).2
        have heq : decodedCleanSources ts p T = insert e.1.1 (decodedCleanSources ts p S) := hc.2
        have hbag : cleanSourceTreePairBag ts d p h (decodedCleanSources ts p T) =
            {(ts e.1.1,ts b.1)} + cleanSourceTreePairBag ts d p h (decodedCleanSources ts p S) := by
          rw [heq,cleanSourceTreePairBag_insert ts d p h _ _ hc.1,hreceiver]
        rw [hbag] at ht
        simp only [actualLastAtomicEventCode,dite_eq_left hm,prependCompactAtomicEvent,
          cleanEventTreePairs,List.map_cons]
        change ((ts e.1.1,ts b.1) ::ₘ cleanEventTreePairs r.clean) +
          cleanSourceTreePairBag ts d p h (decodedCleanSources ts p S) = _
        rw [←Multiset.singleton_add]
        calc
          _ = cleanEventTreePairs r.clean + ({(ts e.1.1,ts b.1)} +
            cleanSourceTreePairBag ts d p h (decodedCleanSources ts p S)) := by ac_rfl
          _ = _ := ht
      · have hc := last_decodedCleanSources_ordinary_step ts d p h W E S hS b hn hm
        change decodedCleanSources ts p T = decodedCleanSources ts p S at hc
        rw [hc] at ht
        simpa only [actualLastAtomicEventCode,dite_eq_right hm,prependCompactAtomicEvent] using ht

/-- The actual clean packet tree-pair multiset contains each actual clean
canonical pair exactly once, without storing its time indices. -/
theorem actualLastAtomicRun_clean_treePairs {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (hC0 : ∀ i, MiddleBlockStep p i → (middleCircles p i).card = 0)
    (E : Finset (SquareOccurrence (Shapes ts))) :
    cleanEventTreePairs (actualLastAtomicRun ts d p h W hC0 E).clean =
      cleanSourceTreePairBag ts d p h (cleanGoodFirstPositions ts p) := by
  let R := actualLastAtomicRun ts d p h W hC0 E
  have hh := lastAtomicRun_clean_treePair_balance ts d p h W hC0 E (regularLastRows ts p).card ∅
    (cleanBlockAtomicState_empty ts d p h W)
  have hzero : decodedCleanSources ts p ∅ = ∅ := by simp [decodedCleanSources]
  have hzeroBag : cleanSourceTreePairBag ts d p h ∅ = 0 := rfl
  rw [hzero,hzeroBag,add_zero] at hh
  have hfull : decodedCleanSources ts p R.known = cleanGoodFirstPositions ts p := by
    ext i
    constructor
    · intro hi
      exact ((mem_decodedCleanSources ts p R.known i).mp hi).1
    · intro hi
      let b : SquareOccurrence (Shapes ts) := ⟨i,encodedRootRow ts i⟩
      have hr : RegularSquare ts p b := cleanGoodFirstPositions_square_not_exceptional ts p i hi b.2
      exact (mem_decodedCleanSources ts p R.known i).mpr
        ⟨hi,b,actualLastAtomicRun_covers_regular ts d p h W hC0 E b hr,rfl⟩
  change cleanEventTreePairs R.clean = cleanSourceTreePairBag ts d p h (decodedCleanSources ts p R.known) at hh
  rw [hfull] at hh
  exact hh

theorem actualLastAtomicRun_clean_count {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (hC0 : ∀ i, MiddleBlockStep p i → (middleCircles p i).card = 0)
    (E : Finset (SquareOccurrence (Shapes ts))) :
    (actualLastAtomicRun ts d p h W hC0 E).clean.length = (cleanGoodFirstPositions ts p).card := by
  have hh := congrArg Multiset.card (actualLastAtomicRun_clean_treePairs ts d p h W hC0 E)
  simpa only [cleanEventTreePairs,cleanSourceTreePairBag,Multiset.coe_card,List.length_map,
    Multiset.card_map,Finset.card_val] using hh

theorem actualLastAtomicRun_clean_pair_product {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (hC0 : ∀ i, MiddleBlockStep p i → (middleCircles p i).card = 0)
    (E : Finset (SquareOccurrence (Shapes ts)))
    (w : Quantitative.DerivationTree → Quantitative.DerivationTree → ℝ) :
    ((actualLastAtomicRun ts d p h W hC0 E).clean.map (fun P => w P.1 P.2.1)).prod =
      ∏ i ∈ cleanGoodFirstPositions ts p, w (ts i) (ts (firstReuseReceiver ts d p h i)) := by
  have hh := congrArg (fun B : Multiset (Quantitative.DerivationTree × Quantitative.DerivationTree) =>
    (B.map (fun z => w z.1 z.2)).prod) (actualLastAtomicRun_clean_treePairs ts d p h W hC0 E)
  simpa only [cleanEventTreePairs,cleanSourceTreePairBag,Multiset.map_coe,Multiset.map_map,List.map_map,
    Function.comp_def,Multiset.prod_coe,←Finset.prod_eq_multiset_prod] using hh

/-- The emitted normalized whole payloads carry exactly the clean absolute
coefficient/aspect mass. Their Iso/Hermite choices are already IN the payload,
so summing each whole payload uses the existing single covariance identity. -/
theorem actualLastAtomicRun_normalized_clean_weight {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (hC0 : ∀ i, MiddleBlockStep p i → (middleCircles p i).card = 0)
    (E : Finset (SquareOccurrence (Shapes ts))) (ρ : ℝ) (f : Quantitative.DerivationTree →₀ ℝ) :
    (((actualLastAtomicRun ts d p h W hC0 E).clean.map normalizeTreeCleanPacket).map
      (normalizedCleanPacketWeight ρ f)).prod =
      (∏ i ∈ cleanGoodFirstPositions ts p, |f (ts i)| * |f (ts (firstReuseReceiver ts d p h i))|) *
        ρ ^ (∑ i ∈ cleanGoodFirstPositions ts p, (ts i).cost) := by
  have hh := actualLastAtomicRun_clean_pair_product ts d p h W hC0 E
    (fun t u => |f t| * |f u| * ρ ^ t.cost)
  simpa only [List.map_map,Function.comp_def,normalizedCleanPacketWeight,normalizeTreeCleanPacket,
    Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum] using hh

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `last_tree_run` -/

section

/-! # Actual first-touch tree values in the canonical LAST-only run

The dictionary addresses are computed from the selected source and actual
entering mate. Clean packets carry their complete two-tree payload; ordinary
steps append only previously unknown endpoint tree values. No time/address
byte is stored in the tree stream. Projection is the already constructed
initialized LAST atomic traversal, rather than an assumed weighted parser.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

noncomputable def lastTreeRun {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (hC0 : ∀ i, MiddleBlockStep p i → (middleCircles p i).card = 0)
    (E : Finset (SquareOccurrence (Shapes ts))) :
    ℕ → (S : Finset (SquareOccurrence (Shapes ts))) →
      CleanBlockAtomicState ts d p h W S → Finset (Fin k) → PrefixTreeRunResult ts d p h W
  | 0,S,hS,K => ⟨⟨S,hS,[],[],[]⟩,K,[]⟩
  | n+1,S,hS,K =>
    match hn : nextUndecodedRow ts (regularLastRows ts p) (C0chronologicalRank ts E) S with
    | none => ⟨⟨S,hS,[],[],[]⟩,K,[]⟩
    | some b =>
      let s := C0canonicalEnter ts E b
      let e := W.mate (rowFiberSlot ts b s)
      let T := chronologicalOnlineAtomicStep ts d p h W S b s
      let hT := lastAtomicStep_atomic ts d p h W E S hS b hn
      let c := actualLastAtomicEventCode ts d p h W hC0 E S hS b hn e rfl
      prependPrefixTreeEvent ts d p h W K b e c
        (lastTreeRun ts d p h W hC0 E n T hT (prefixRevealedNext K e.1.1 b.1))

theorem lastTreeRun_succ_none {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (hC0 : ∀ i, MiddleBlockStep p i → (middleCircles p i).card = 0)
    (E : Finset (SquareOccurrence (Shapes ts))) (n : ℕ)
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : CleanBlockAtomicState ts d p h W S)
    (K : Finset (Fin k))
    (hn : nextUndecodedRow ts (regularLastRows ts p) (C0chronologicalRank ts E) S = none) :
    lastTreeRun ts d p h W hC0 E (n+1) S hS K = ⟨⟨S,hS,[],[],[]⟩,K,[]⟩ := by
  simp only [lastTreeRun]
  split
  · rfl
  · rename_i b hb
    rw [hn] at hb
    contradiction

theorem lastTreeRun_succ_some {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (hC0 : ∀ i, MiddleBlockStep p i → (middleCircles p i).card = 0)
    (E : Finset (SquareOccurrence (Shapes ts))) (n : ℕ)
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : CleanBlockAtomicState ts d p h W S)
    (K : Finset (Fin k)) (b : SquareOccurrence (Shapes ts))
    (hn : nextUndecodedRow ts (regularLastRows ts p) (C0chronologicalRank ts E) S = some b) :
    lastTreeRun ts d p h W hC0 E (n+1) S hS K =
      let s := C0canonicalEnter ts E b
      let e := W.mate (rowFiberSlot ts b s)
      prependPrefixTreeEvent ts d p h W K b e
        (actualLastAtomicEventCode ts d p h W hC0 E S hS b hn e rfl)
        (lastTreeRun ts d p h W hC0 E n
          (chronologicalOnlineAtomicStep ts d p h W S b s)
          (lastAtomicStep_atomic ts d p h W E S hS b hn)
          (prefixRevealedNext K e.1.1 b.1)) := by
  simp only [lastTreeRun]
  split
  · rename_i he
    rw [hn] at he
    contradiction
  · rename_i c hc
    have hcb : c = b := Option.some.inj (hc.symm.trans hn)
    subst c
    rfl

/-- Revealing trees does not alter the actual atomic traversal or any
joint clean/primary/secondary stream. -/
theorem lastTreeRun_compact {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (hC0 : ∀ i, MiddleBlockStep p i → (middleCircles p i).card = 0)
    (E : Finset (SquareOccurrence (Shapes ts))) (n : ℕ)
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : CleanBlockAtomicState ts d p h W S)
    (K : Finset (Fin k)) :
    (lastTreeRun ts d p h W hC0 E n S hS K).compact =
      lastAtomicRun ts d p h W hC0 E n S hS := by
  induction n generalizing S K with
  | zero => rfl
  | succ n ih =>
    cases hn : nextUndecodedRow ts (regularLastRows ts p) (C0chronologicalRank ts E) S with
    | none =>
      rw [lastTreeRun_succ_none ts d p h W hC0 E n S hS K hn,
        lastAtomicRun_succ_none ts d p h W hC0 E n S hS hn]
    | some b =>
      rw [lastTreeRun_succ_some ts d p h W hC0 E n S hS K b hn,
        lastAtomicRun_succ_some ts d p h W hC0 E n S hS b hn,
        prependPrefixTreeEvent_compact,ih]

theorem lastTreeRun_knownBlocks_mono {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (hC0 : ∀ i, MiddleBlockStep p i → (middleCircles p i).card = 0)
    (E : Finset (SquareOccurrence (Shapes ts))) (n : ℕ)
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : CleanBlockAtomicState ts d p h W S)
    (K : Finset (Fin k)) :
    K ⊆ (lastTreeRun ts d p h W hC0 E n S hS K).knownBlocks := by
  induction n generalizing S K with
  | zero => exact Finset.Subset.rfl
  | succ n ih =>
    cases hn : nextUndecodedRow ts (regularLastRows ts p) (C0chronologicalRank ts E) S with
    | none =>
      rw [lastTreeRun_succ_none ts d p h W hC0 E n S hS K hn]
    | some b =>
      rw [lastTreeRun_succ_some ts d p h W hC0 E n S hS K b hn,
        prependPrefixTreeEvent_knownBlocks]
      exact Finset.subset_union_left.trans (ih _ _ _)

noncomputable def actualLastTreeRun {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (hC0 : ∀ i, MiddleBlockStep p i → (middleCircles p i).card = 0)
    (E : Finset (SquareOccurrence (Shapes ts))) : PrefixTreeRunResult ts d p h W :=
  let r := lastTreeRun ts d p h W hC0 E (regularLastRows ts p).card ∅
    (cleanBlockAtomicState_empty ts d p h W) (initialExceptionalTreeBlocks ts p)
  { r with trees := initialPrefixTreeBytes ts p ++ r.trees }

theorem actualLastTreeRun_compact {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (hC0 : ∀ i, MiddleBlockStep p i → (middleCircles p i).card = 0)
    (E : Finset (SquareOccurrence (Shapes ts))) :
    (actualLastTreeRun ts d p h W hC0 E).compact = actualLastAtomicRun ts d p h W hC0 E :=
  lastTreeRun_compact ts d p h W hC0 E _ ∅ _ _

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `last_tree_coverage` -/

section

/-! # The actual LAST tree run reveals its complete original word

Every decoded row has its block tree revealed by the same actual event.
Initialization already reveals exceptional blocks. At termination every
regular row is decoded, and every block has an encoded root row; hence the
dictionary is complete. No supplied word-coverage or parser certificate is
used in this finite actual-run statement.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

theorem lastAtomicStep_known_blocks {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (E : Finset (SquareOccurrence (Shapes ts)))
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : CleanBlockAtomicState ts d p h W S)
    (K : Finset (Fin k)) (hknown : ∀ a ∈ S, a.1 ∈ K)
    (b : SquareOccurrence (Shapes ts))
    (hn : nextUndecodedRow ts (regularLastRows ts p) (C0chronologicalRank ts E) S = some b) :
    let s := C0canonicalEnter ts E b
    let e := W.mate (rowFiberSlot ts b s)
    let T := chronologicalOnlineAtomicStep ts d p h W S b s
    ∀ a ∈ T, a.1 ∈ prefixRevealedNext K e.1.1 b.1 := by
  dsimp only
  let s := C0canonicalEnter ts E b
  let e := W.mate (rowFiberSlot ts b s)
  let L := prefixRevealedNext K e.1.1 b.1
  have hK : K ⊆ L := Finset.subset_union_left
  have heL : e.1.1 ∈ L := Finset.mem_union_right _ (Finset.mem_insert_self _ _)
  have hbL : b.1 ∈ L := Finset.mem_union_right _
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hbA := (Finset.mem_sdiff.mp
    (nextUndecodedRow_spec ts (regularLastRows ts p) (C0chronologicalRank ts E) S b hn).1).1
  have hb := ((mem_regularLastRows ts p b).mp hbA).1
  by_cases hm : ChronologicalCleanBlockMode ts p S e.1.1 b.1
  · have hc := last_online_clean_source_receiver ts d p h W E S hS b s hn e rfl hm
    have hT : chronologicalOnlineAtomicStep ts d p h W S b s = S ∪ cleanPairRowSupport ts e.1.1 b.1 := by
      change (if ChronologicalCleanBlockMode ts p S e.1.1 b.1 then _ else _) = _
      rw [ite_eq_left hm]
      change S ∪ cleanPairRowSupport ts e.1.1 (firstReuseReceiver ts d p h e.1.1) =
        S ∪ cleanPairRowSupport ts e.1.1 b.1
      rw [hc.2]
    intro a ha
    rw [hT] at ha
    rcases Finset.mem_union.mp ha with ha | ha
    · exact hK (hknown a ha)
    · rcases (mem_cleanPairRowSupport ts _ _ a).mp ha with he | he
      · exact he.symm ▸ heL
      · exact he.symm ▸ hbL
  · have hT : chronologicalOnlineAtomicStep ts d p h W S b s = advancePair ts W S b := by
      change (if ChronologicalCleanBlockMode ts p S e.1.1 b.1 then _ else _) = _
      exact ite_eq_right hm
    have hmate : (squareMate ts W b).1 = e.1.1 := by
      have hh := mate_slotSquare ts W (rowFiberSlot ts b s) (by
        simpa only [slotSquare_rowFiberSlot] using hb)
      rw [slotSquare_rowFiberSlot] at hh
      exact (congrArg Sigma.fst hh).symm
    intro a ha
    rw [hT] at ha
    simp only [advancePair,Finset.mem_insert] at ha
    rcases ha with rfl | rfl | ha
    · exact hbL
    · exact hmate.symm ▸ heL
    · exact hK (hknown a ha)

theorem lastTreeRun_known_blocks {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (hC0 : ∀ i, MiddleBlockStep p i → (middleCircles p i).card = 0)
    (E : Finset (SquareOccurrence (Shapes ts))) (n : ℕ)
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : CleanBlockAtomicState ts d p h W S)
    (K : Finset (Fin k)) (hknown : ∀ a ∈ S, a.1 ∈ K) :
    ∀ a ∈ (lastTreeRun ts d p h W hC0 E n S hS K).compact.known,
      a.1 ∈ (lastTreeRun ts d p h W hC0 E n S hS K).knownBlocks := by
  induction n generalizing S K with
  | zero => exact hknown
  | succ n ih =>
    cases hn : nextUndecodedRow ts (regularLastRows ts p) (C0chronologicalRank ts E) S with
    | none => rw [lastTreeRun_succ_none ts d p h W hC0 E n S hS K hn]; exact hknown
    | some b =>
      rw [lastTreeRun_succ_some ts d p h W hC0 E n S hS K b hn]
      simp only [prependPrefixTreeEvent_compact,prependPrefixTreeEvent_knownBlocks,
        prependCompactAtomicEvent_known]
      exact ih _ _ _ (lastAtomicStep_known_blocks ts d p h W E S hS K hknown b hn)

/-- Revealed endpoint tree values cover the actual entire input word after
the initialized finite run; fully exceptional blocks are included initially. -/
theorem actualLastTreeRun_all_trees {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (hC0 : ∀ i, MiddleBlockStep p i → (middleCircles p i).card = 0)
    (E : Finset (SquareOccurrence (Shapes ts))) :
    (actualLastTreeRun ts d p h W hC0 E).knownBlocks = Finset.univ := by
  classical
  let K := initialExceptionalTreeBlocks ts p
  let r := lastTreeRun ts d p h W hC0 E (regularLastRows ts p).card ∅
    (cleanBlockAtomicState_empty ts d p h W) K
  have hknown := lastTreeRun_known_blocks ts d p h W hC0 E (regularLastRows ts p).card ∅
    (cleanBlockAtomicState_empty ts d p h W) K (by intro a ha; cases ha)
  have hmono := lastTreeRun_knownBlocks_mono ts d p h W hC0 E (regularLastRows ts p).card ∅
    (cleanBlockAtomicState_empty ts d p h W) K
  have hcompact : r.compact = actualLastAtomicRun ts d p h W hC0 E :=
    lastTreeRun_compact ts d p h W hC0 E _ ∅ _ K
  change r.knownBlocks = Finset.univ
  apply Finset.eq_univ_of_forall
  intro i
  let b : SquareOccurrence (Shapes ts) := ⟨i,encodedRootRow ts i⟩
  by_cases hb : RegularSquare ts p b
  · have hmem := actualLastAtomicRun_covers_regular ts d p h W hC0 E b hb
    rw [←hcompact] at hmem
    exact hknown b hmem
  · have he : b ∈ exceptionalSquareOccurrences p := by
      exact Classical.not_not.mp (by
        simpa only [regularSquare_iff_not_exceptionalOccurrence ts p b] using hb)
    apply hmono
    exact Finset.mem_image.mpr ⟨b,he,rfl⟩

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `last_tree_invariants` -/

section

/-! # Initialized dictionary invariants for the actual LAST traversal

Whole clean reads saturate exactly the two revealed clean blocks. Ordinary
reads reveal only unmatched blocks. These are derived from weak LAST history
and preserved through the actual finite run; no parser certificate is assumed.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

theorem lastAtomicStep_tree_invariants {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (E : Finset (SquareOccurrence (Shapes ts)))
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : CleanBlockAtomicState ts d p h W S)
    (K : Finset (Fin k))
    (hreg : ∀ a ∈ S, RegularSquare ts p a) (hknown : ∀ a ∈ S, a.1 ∈ K)
    (hsat : KnownCleanSaturated ts d p h K S)
    (b : SquareOccurrence (Shapes ts))
    (hn : nextUndecodedRow ts (regularLastRows ts p) (C0chronologicalRank ts E) S = some b) :
    let s := C0canonicalEnter ts E b
    let e := W.mate (rowFiberSlot ts b s)
    let T := chronologicalOnlineAtomicStep ts d p h W S b s
    let L := prefixRevealedNext K e.1.1 b.1
    (∀ a ∈ T, RegularSquare ts p a) ∧ (∀ a ∈ T, a.1 ∈ L) ∧
      KnownCleanSaturated ts d p h L T := by
  dsimp only
  let s := C0canonicalEnter ts E b
  let e := W.mate (rowFiberSlot ts b s)
  let T := chronologicalOnlineAtomicStep ts d p h W S b s
  let L := prefixRevealedNext K e.1.1 b.1
  change (∀ a ∈ T, RegularSquare ts p a) ∧ (∀ a ∈ T, a.1 ∈ L) ∧
    KnownCleanSaturated ts d p h L T
  have hs := last_online_atomic_step_spec ts d p h W E S hS b s hn
  obtain ⟨hbA,hbS⟩ := Finset.mem_sdiff.mp
    (nextUndecodedRow_spec ts (regularLastRows ts p) (C0chronologicalRank ts E) S b hn).1
  obtain ⟨hb,hblast⟩ := (mem_regularLastRows ts p b).mp hbA
  have hmate : (squareMate ts W b).1 = e.1.1 := by
    have hh := mate_slotSquare ts W (rowFiberSlot ts b s) (by
      simpa only [slotSquare_rowFiberSlot] using hb)
    rw [slotSquare_rowFiberSlot] at hh
    change (squareMate ts W b).1 = (slotSquare ts (W.mate (rowFiberSlot ts b s))).1
    exact (congrArg Sigma.fst hh).symm
  have hK : K ⊆ L := Finset.subset_union_left
  by_cases hm : ChronologicalCleanBlockMode ts p S e.1.1 b.1
  · obtain ⟨hclean,hreceiver⟩ := last_online_clean_source_receiver ts d p h W E S hS b s hn e rfl hm
    have hT : T = S ∪ cleanPairRowSupport ts e.1.1 b.1 := by
      change chronologicalOnlineAtomicStep ts d p h W S b s = _
      unfold chronologicalOnlineAtomicStep
      rw [ite_eq_left hm]
      change S ∪ cleanPairRowSupport ts e.1.1 (firstReuseReceiver ts d p h e.1.1) =
        S ∪ cleanPairRowSupport ts e.1.1 b.1
      rw [hreceiver]
    have hnew (a : SquareOccurrence (Shapes ts))
        (ha : a ∈ cleanPairRowSupport ts e.1.1 b.1) :
        RegularSquare ts p a ∧ a.1 ∈ L := by
      rcases (mem_cleanPairRowSupport ts e.1.1 b.1 a).mp ha with ha | ha
      · refine ⟨clean_endpoint_row_regular ts d p h W a
          (Finset.mem_union_left _ (ha.symm ▸ hclean)),?_⟩
        exact Finset.mem_union_right _ (Finset.mem_insert.mpr (Or.inl ha))
      · have hlast : a.1 ∈ cleanLastPositions ts d p h :=
          Finset.mem_image.mpr ⟨e.1.1,hclean,hreceiver.trans ha.symm⟩
        refine ⟨clean_endpoint_row_regular ts d p h W a (Finset.mem_union_right _ hlast),?_⟩
        exact Finset.mem_union_right _ (Finset.mem_insert.mpr
          (Or.inr (Finset.mem_singleton.mpr ha)))
    refine ⟨?_,?_,?_⟩
    · intro a ha
      rw [hT] at ha
      rcases Finset.mem_union.mp ha with ha | ha
      · exact hreg a ha
      · exact (hnew a ha).1
    · intro a ha
      rw [hT] at ha
      rcases Finset.mem_union.mp ha with ha | ha
      · exact hK (hknown a ha)
      · exact (hnew a ha).2
    · intro j hj hjclean a haj
      rcases Finset.mem_union.mp hj with hj | hj
      · exact hs.1 (hsat j hj hjclean a haj)
      · rw [hT]
        apply Finset.mem_union_right
        apply (mem_cleanPairRowSupport ts e.1.1 b.1 a).mpr
        rcases Finset.mem_insert.mp hj with hj | hj
        · exact Or.inl (haj.trans hj)
        · exact Or.inr (haj.trans (Finset.mem_singleton.mp hj))
  · have hT : T = advancePair ts W S b := by
      change chronologicalOnlineAtomicStep ts d p h W S b s = _
      unfold chronologicalOnlineAtomicStep
      exact ite_eq_right hm
    have hu := ordinary_last_touch_both_blocks_unpaired ts d p h W S hS b s hbS
      (last_row_source_not_first ts d h b hblast)
      (next_regular_last_row_prior_decoded ts p E S b hn)
      e.1.1 e.1.2.1 ⟨e.1.2.2,e.2⟩ rfl hm
    have hnew (a : SquareOccurrence (Shapes ts))
        (ha : a = b ∨ a = squareMate ts W b) :
        RegularSquare ts p a ∧ a.1 ∈ L := by
      rcases ha with rfl | rfl
      · exact ⟨hb,Finset.mem_union_right _ (Finset.mem_insert.mpr
          (Or.inr (Finset.mem_singleton.mpr rfl)))⟩
      · refine ⟨(squareMate_regular_iff ts W b).mpr hb,?_⟩
        exact Finset.mem_union_right _ (Finset.mem_insert.mpr (Or.inl hmate))
    refine ⟨?_,?_,?_⟩
    · intro a ha
      rw [hT] at ha
      simp only [advancePair,Finset.mem_insert] at ha
      rcases ha with ha | ha | ha
      · exact (hnew a (Or.inl ha)).1
      · exact (hnew a (Or.inr ha)).1
      · exact hreg a ha
    · intro a ha
      rw [hT] at ha
      simp only [advancePair,Finset.mem_insert] at ha
      rcases ha with ha | ha | ha
      · exact (hnew a (Or.inl ha)).2
      · exact (hnew a (Or.inr ha)).2
      · exact hK (hknown a ha)
    · intro j hj hjclean a haj
      rcases Finset.mem_union.mp hj with hj | hj
      · exact hs.1 (hsat j hj hjclean a haj)
      · have hjU : j ∈ cleanUnpairedPositions ts d p h := by
          rcases Finset.mem_insert.mp hj with hj | hj
          · exact hj.symm ▸ hu.2
          · exact (Finset.mem_singleton.mp hj).symm ▸ hu.1
        exact False.elim ((Finset.mem_sdiff.mp hjU).2 hjclean)

theorem lastTreeRun_tree_invariants {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (hC0 : ∀ i, MiddleBlockStep p i → (middleCircles p i).card = 0)
    (E : Finset (SquareOccurrence (Shapes ts))) (n : ℕ)
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : CleanBlockAtomicState ts d p h W S)
    (K : Finset (Fin k))
    (hreg : ∀ a ∈ S, RegularSquare ts p a) (hknown : ∀ a ∈ S, a.1 ∈ K)
    (hsat : KnownCleanSaturated ts d p h K S) :
    let R := lastTreeRun ts d p h W hC0 E n S hS K
    (∀ a ∈ R.compact.known, RegularSquare ts p a) ∧
      (∀ a ∈ R.compact.known, a.1 ∈ R.knownBlocks) ∧
      KnownCleanSaturated ts d p h R.knownBlocks R.compact.known := by
  induction n generalizing S K with
  | zero => exact ⟨hreg,hknown,hsat⟩
  | succ n ih =>
    cases hn : nextUndecodedRow ts (regularLastRows ts p) (C0chronologicalRank ts E) S with
    | none =>
      rw [lastTreeRun_succ_none ts d p h W hC0 E n S hS K hn]
      exact ⟨hreg,hknown,hsat⟩
    | some b =>
      have ht := lastAtomicStep_tree_invariants ts d p h W E S hS K hreg hknown hsat b hn
      rw [lastTreeRun_succ_some ts d p h W hC0 E n S hS K b hn]
      simp only [prependPrefixTreeEvent_compact,prependCompactAtomicEvent_known,
        prependPrefixTreeEvent_knownBlocks]
      exact ih _ _ _ ht.1 ht.2.1 ht.2.2

theorem actualLastTreeRun_tree_invariants {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (hC0 : ∀ i, MiddleBlockStep p i → (middleCircles p i).card = 0)
    (E : Finset (SquareOccurrence (Shapes ts))) :
    let R := actualLastTreeRun ts d p h W hC0 E
    (∀ a ∈ R.compact.known, RegularSquare ts p a) ∧
      (∀ a ∈ R.compact.known, a.1 ∈ R.knownBlocks) ∧
      KnownCleanSaturated ts d p h R.knownBlocks R.compact.known := by
  exact lastTreeRun_tree_invariants ts d p h W hC0 E _ ∅
    (cleanBlockAtomicState_empty ts d p h W) _
    (by intro a ha; exact False.elim (Finset.notMem_empty a ha))
    (by intro a ha; exact False.elim (Finset.notMem_empty a ha))
    (initialExceptionalTreeBlocks_knownCleanSaturated ts d p h W)

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
