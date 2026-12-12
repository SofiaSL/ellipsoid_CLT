import graph.critical.last_tree_invariants
import graph.critical.last_tagged_directions
import graph.varying.boundary_mode

/-!
# Last source candidates

This module collects the following parts, each in its own section:

- `last_atomic_state`: The actual LAST transition preserves the raw parser state
- `last_tree_mass`: Exact unmatched tree-byte conservation in the actual LAST run
- `last_unknown_source`: Unknown source trees in the actual C0 LAST parser
- `last_source_candidates`: Actual candidate synchronization for the varying-word LAST parser
-/

/-! ## `last_atomic_state` -/

section

/-! # The actual LAST transition preserves the raw parser state

Both typed row validity and clean saturation follow from the actual LAST
step, including inverse rows and initial tree coverage.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

noncomputable def lastRevealAtomicNext {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (E : Finset (SquareOccurrence (Shapes ts)))
    (X : PrefixRevealState k) (a : SquareOccurrence (Shapes ts)) : PrefixRevealState k :=
  let s := C0canonicalEnter ts E a
  let e := W.mate (rowFiberSlot ts a s)
  let T := chronologicalOnlineAtomicStep ts d p h W (prefixDecodedRows ts X.decodedRows) a s
  ⟨prefixRevealedNext X.knownBlocks e.1.1 a.1,T.image rawRow⟩

theorem lastRevealAtomicNext_valid {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (E : Finset (SquareOccurrence (Shapes ts)))
    (X : PrefixRevealState k) (hX : PrefixRevealValid ts d p h W X)
    (hsat : KnownCleanSaturated ts d p h X.knownBlocks (prefixDecodedRows ts X.decodedRows))
    (a : SquareOccurrence (Shapes ts))
    (hn : nextUndecodedRow ts (regularLastRows ts p) (C0chronologicalRank ts E)
      (prefixDecodedRows ts X.decodedRows) = some a) :
    PrefixRevealValid ts d p h W (lastRevealAtomicNext ts d p h W E X a) ∧
      KnownCleanSaturated ts d p h (lastRevealAtomicNext ts d p h W E X a).knownBlocks
        (prefixDecodedRows ts (lastRevealAtomicNext ts d p h W E X a).decodedRows) := by
  let S := prefixDecodedRows ts X.decodedRows
  let s := C0canonicalEnter ts E a
  let T := chronologicalOnlineAtomicStep ts d p h W S a s
  have ht := lastAtomicStep_tree_invariants ts d p h W E S hX.atomic X.knownBlocks
    hX.regular hX.sourceKnown hsat a hn
  have hnew : prefixDecodedRows ts (lastRevealAtomicNext ts d p h W E X a).decodedRows = T :=
    prefixDecodedRows_image_rawRow ts T
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_⟩
  · exact hX.initialized.trans Finset.subset_union_left
  · intro z hz
    obtain ⟨b,hb,hbz⟩ := Finset.mem_image.mp hz
    exact ⟨b,hbz⟩
  · rw [hnew]
    exact ht.1
  · rw [hnew]
    exact lastAtomicStep_atomic ts d p h W E S hX.atomic a hn
  · rw [hnew]
    exact ht.2.1
  · rw [hnew]
    exact ht.2.2

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `last_tree_mass` -/

section

/-! # Exact unmatched tree-byte conservation in the actual LAST run

The ordinary first-touch bytes are exactly the actual clean-unpaired tree
word as a multiset, including initial exceptional reads. Together with the
exact whole-clean-pair mass, this allocates the original coefficient and
single-Wick label weight to the actual emitted streams. No varying-word
faithfulness or finite-alphabet counting bound is assumed or asserted.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

theorem lastTreeRun_treeBag_balance {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (hC0 : ∀ i, MiddleBlockStep p i → (middleCircles p i).card = 0)
    (E : Finset (SquareOccurrence (Shapes ts))) (n : ℕ)
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : CleanBlockAtomicState ts d p h W S)
    (K : Finset (Fin k)) :
    let R := lastTreeRun ts d p h W hC0 E n S hS K
    (R.trees : Multiset Quantitative.DerivationTree) +
        revealedTreeBag ts (cleanUnpairedPositions ts d p h ∩ K) =
      revealedTreeBag ts (cleanUnpairedPositions ts d p h ∩ R.knownBlocks) := by
  let U := cleanUnpairedPositions ts d p h
  induction n generalizing S K with
  | zero => exact zero_add _
  | succ n ih =>
    cases hn : nextUndecodedRow ts (regularLastRows ts p) (C0chronologicalRank ts E) S with
    | none =>
      rw [lastTreeRun_succ_none ts d p h W hC0 E n S hS K hn]
      exact zero_add _
    | some b =>
      let s := C0canonicalEnter ts E b
      let e := W.mate (rowFiberSlot ts b s)
      let T := chronologicalOnlineAtomicStep ts d p h W S b s
      let hT := lastAtomicStep_atomic ts d p h W E S hS b hn
      let L := prefixRevealedNext K e.1.1 b.1
      let r := lastTreeRun ts d p h W hC0 E n T hT L
      have ht := ih T hT L
      change (r.trees : Multiset Quantitative.DerivationTree) +
        revealedTreeBag ts (U ∩ L) = revealedTreeBag ts (U ∩ r.knownBlocks) at ht
      rw [lastTreeRun_succ_some ts d p h W hC0 E n S hS K b hn]
      change (((match actualLastAtomicEventCode ts d p h W hC0 E S hS b hn e rfl with
        | .inl _ => r.trees
        | .inr _ => treeRevealBytes ts K e.1.1 b.1 ++ r.trees) :
          List Quantitative.DerivationTree) :
          Multiset Quantitative.DerivationTree) + revealedTreeBag ts (U ∩ K) =
            revealedTreeBag ts (U ∩ r.knownBlocks)
      unfold actualLastAtomicEventCode
      split_ifs with hm
      · have hc := last_online_clean_source_receiver ts d p h W E S hS b s hn e rfl hm
        have heU : e.1.1 ∉ U := by
          intro hU
          exact (Finset.mem_sdiff.mp hU).2 (Finset.mem_union_left _ hc.1)
        have hbU : b.1 ∉ U := by
          intro hU
          have hj : b.1 ∈ cleanLastPositions ts d p h :=
            Finset.mem_image.mpr ⟨e.1.1,hc.1,hc.2⟩
          exact (Finset.mem_sdiff.mp hU).2 (Finset.mem_union_right _ hj)
        have hset : U ∩ L = U ∩ K := by
          ext j
          constructor
          · intro hj
            obtain ⟨hjU,hjL⟩ := Finset.mem_inter.mp hj
            rcases Finset.mem_union.mp hjL with hjK | hjend
            · exact Finset.mem_inter.mpr ⟨hjU,hjK⟩
            · rcases Finset.mem_insert.mp hjend with hjend | hjend
              · exact False.elim (heU (hjend ▸ hjU))
              · exact False.elim (hbU ((Finset.mem_singleton.mp hjend) ▸ hjU))
          · intro hj
            exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hj).1,
              Finset.mem_union_left _ (Finset.mem_inter.mp hj).2⟩
        change (r.trees : Multiset Quantitative.DerivationTree) +
          revealedTreeBag ts (U ∩ K) = revealedTreeBag ts (U ∩ r.knownBlocks)
        rw [hset] at ht
        exact ht
      · have hbU := last_ordinary_source_unpaired ts d p h W E S hS b hn hm
        have heU : e.1.1 ∈ U :=
          (mate_cleanUnpairedPositions_iff ts d p h W (rowFiberSlot ts b s)).mpr hbU
        let N := newTreeBlocks K e.1.1 b.1
        have hNU : N ⊆ U := by
          intro j hj
          rcases Finset.mem_insert.mp (Finset.mem_sdiff.mp hj).1 with hj | hj
          · exact hj.symm ▸ heU
          · exact (Finset.mem_singleton.mp hj).symm ▸ hbU
        have hdis : Disjoint (U ∩ K) N := by
          apply Finset.disjoint_left.mpr
          intro j hj hn
          exact (Finset.mem_sdiff.mp hn).2 (Finset.mem_inter.mp hj).2
        have hset : U ∩ L = (U ∩ K) ∪ N := by
          ext j
          constructor
          · intro hj
            obtain ⟨hjU,hjL⟩ := Finset.mem_inter.mp hj
            rcases Finset.mem_union.mp hjL with hjK | hjend
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hjU,hjK⟩)
            · by_cases hjK : j ∈ K
              · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hjU,hjK⟩)
              · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hjend,hjK⟩)
          · intro hj
            rcases Finset.mem_union.mp hj with hj | hj
            · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hj).1,
                Finset.mem_union_left _ (Finset.mem_inter.mp hj).2⟩
            · exact Finset.mem_inter.mpr ⟨hNU hj,
                Finset.mem_union_right _ (Finset.mem_sdiff.mp hj).1⟩
        have hbag : revealedTreeBag ts (U ∩ L) =
            revealedTreeBag ts (U ∩ K) + revealedTreeBag ts N := by
          rw [hset,revealedTreeBag_union ts _ _ hdis]
        rw [hbag] at ht
        change ((treeRevealBytes ts K e.1.1 b.1 ++ r.trees) :
          Multiset Quantitative.DerivationTree) + revealedTreeBag ts (U ∩ K) = _
        rw [← Multiset.coe_add,treeRevealBytes_bag]
        calc
          _ = (r.trees : Multiset Quantitative.DerivationTree) +
              (revealedTreeBag ts (U ∩ K) + revealedTreeBag ts N) := by ac_rfl
          _ = _ := ht

/-- The literal ordinary tree bytes are the ACTUAL unmatched coefficient
word as a multiset. No extra word, placement labels or padded tree values
are introduced by the code. -/
theorem actualLastTreeRun_trees_bag {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (hC0 : ∀ i, MiddleBlockStep p i → (middleCircles p i).card = 0)
    (E : Finset (SquareOccurrence (Shapes ts))) :
    ((actualLastTreeRun ts d p h W hC0 E).trees : Multiset Quantitative.DerivationTree) =
      revealedTreeBag ts (cleanUnpairedPositions ts d p h) := by
  let K := initialExceptionalTreeBlocks ts p
  let r := lastTreeRun ts d p h W hC0 E
    (regularLastRows ts p).card ∅
    (cleanBlockAtomicState_empty ts d p h W) K
  have hh := lastTreeRun_treeBag_balance ts d p h W hC0 E
    (regularLastRows ts p).card ∅
    (cleanBlockAtomicState_empty ts d p h W) K
  have hK : cleanUnpairedPositions ts d p h ∩ K = K :=
    Finset.inter_eq_right.mpr (initialExceptionalTreeBlocks_subset_unpaired ts d p h W)
  have hf : r.knownBlocks = Finset.univ := actualLastTreeRun_all_trees ts d p h W hC0 E
  change (r.trees : Multiset Quantitative.DerivationTree) +
    revealedTreeBag ts (cleanUnpairedPositions ts d p h ∩ K) =
      revealedTreeBag ts (cleanUnpairedPositions ts d p h ∩ r.knownBlocks) at hh
  rw [hK,hf,Finset.inter_univ] at hh
  change (initialPrefixTreeBytes ts p ++ r.trees : Multiset Quantitative.DerivationTree) = _
  rw [← Multiset.coe_add,initialPrefixTreeBytes_bag]
  exact (add_comm _ _).trans hh

theorem actualLastTreeRun_trees_length {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (hC0 : ∀ i, MiddleBlockStep p i → (middleCircles p i).card = 0)
    (E : Finset (SquareOccurrence (Shapes ts))) :
    (actualLastTreeRun ts d p h W hC0 E).trees.length =
      (cleanUnpairedPositions ts d p h).card := by
  have hh := congrArg Multiset.card (actualLastTreeRun_trees_bag ts d p h W hC0 E)
  simpa only [Multiset.coe_card,revealedTreeBag,Multiset.card_map,Finset.card_val] using hh

theorem actualLastTreeRun_trees_cost {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (hC0 : ∀ i, MiddleBlockStep p i → (middleCircles p i).card = 0)
    (E : Finset (SquareOccurrence (Shapes ts))) :
    ((actualLastTreeRun ts d p h W hC0 E).trees.map Quantitative.DerivationTree.cost).sum =
      ∑ i ∈ cleanUnpairedPositions ts d p h, (ts i).cost := by
  have hh := congrArg (fun B : Multiset Quantitative.DerivationTree =>
    (B.map Quantitative.DerivationTree.cost).sum) (actualLastTreeRun_trees_bag ts d p h W hC0 E)
  simpa only [revealedTreeBag,Multiset.map_coe,Multiset.sum_coe,Multiset.map_map,
    Function.comp_def,← Finset.sum_eq_multiset_sum] using hh

/-- Padding is budgeted by the emitted unmatched word's EXACT cost. -/
theorem actualLastTreeRun_primary_cost_le {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (hC0 : ∀ i, MiddleBlockStep p i → (middleCircles p i).card = 0)
    (E : Finset (SquareOccurrence (Shapes ts))) :
    2 * (actualLastTreeRun ts d p h W hC0 E).compact.primary.length ≤
      ((actualLastTreeRun ts d p h W hC0 E).trees.map Quantitative.DerivationTree.cost).sum := by
  rw [actualLastTreeRun_compact,actualLastTreeRun_trees_cost]
  exact actualLastAtomicRun_primary_cost_le ts d p h W hC0 E

theorem actualLastTreeRun_clean_treePairs {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (hC0 : ∀ i, MiddleBlockStep p i → (middleCircles p i).card = 0)
    (E : Finset (SquareOccurrence (Shapes ts))) :
    cleanEventTreePairs (actualLastTreeRun ts d p h W hC0 E).compact.clean =
      cleanSourceTreePairBag ts d p h (cleanGoodFirstPositions ts p) := by
  rw [actualLastTreeRun_compact]
  exact actualLastAtomicRun_clean_treePairs ts d p h W hC0 E

theorem actualLastTreeRun_clean_pair_product {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (hC0 : ∀ i, MiddleBlockStep p i → (middleCircles p i).card = 0)
    (E : Finset (SquareOccurrence (Shapes ts)))
    (w : Quantitative.DerivationTree → Quantitative.DerivationTree → ℝ) :
    ((actualLastTreeRun ts d p h W hC0 E).compact.clean.map (fun P => w P.1 P.2.1)).prod =
      ∏ i ∈ cleanGoodFirstPositions ts p, w (ts i) (ts (firstReuseReceiver ts d p h i)) := by
  rw [actualLastTreeRun_compact]
  exact actualLastAtomicRun_clean_pair_product ts d p h W hC0 E w

theorem actualLastTreeRun_ordinary_product {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (hC0 : ∀ i, MiddleBlockStep p i → (middleCircles p i).card = 0)
    (E : Finset (SquareOccurrence (Shapes ts))) (w : Quantitative.DerivationTree → ℝ) :
    ((actualLastTreeRun ts d p h W hC0 E).trees.map w).prod =
      ∏ i ∈ cleanUnpairedPositions ts d p h, w (ts i) := by
  have hh := congrArg (fun B : Multiset Quantitative.DerivationTree => (B.map w).prod)
    (actualLastTreeRun_trees_bag ts d p h W hC0 E)
  simpa only [revealedTreeBag,Multiset.map_coe,Multiset.map_map,Function.comp_def,
    Multiset.prod_coe,←Finset.prod_eq_multiset_prod] using hh

theorem actualLastTreeRun_normalized_clean_weight {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (hC0 : ∀ i, MiddleBlockStep p i → (middleCircles p i).card = 0)
    (E : Finset (SquareOccurrence (Shapes ts)))
    (ρ : ℝ) (f : Quantitative.DerivationTree →₀ ℝ) :
    (((actualLastTreeRun ts d p h W hC0 E).compact.clean.map normalizeTreeCleanPacket).map
      (normalizedCleanPacketWeight ρ f)).prod =
      (∏ i ∈ cleanGoodFirstPositions ts p, |f (ts i)| * |f (ts (firstReuseReceiver ts d p h i))|) *
        ρ ^ (∑ i ∈ cleanGoodFirstPositions ts p, (ts i).cost) := by
  have hh := actualLastTreeRun_clean_pair_product ts d p h W hC0 E
    (fun t u => |f t| * |f u| * ρ ^ t.cost)
  simpa only [List.map_map,Function.comp_def,normalizedCleanPacketWeight,normalizeTreeCleanPacket,
    Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum] using hh

theorem actualLastTreeRun_ordinary_weight {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (hC0 : ∀ i, MiddleBlockStep p i → (middleCircles p i).card = 0)
    (E : Finset (SquareOccurrence (Shapes ts)))
    (ρ : ℝ) (f : Quantitative.DerivationTree →₀ ℝ) :
    extractedOrdinaryWordWeight ρ f (actualLastTreeRun ts d p h W hC0 E).trees =
      (∏ i ∈ cleanUnpairedPositions ts d p h, |f (ts i)|) *
        Real.sqrt (ρ ^ (∑ i ∈ cleanUnpairedPositions ts d p h, (ts i).cost)) := by
  unfold extractedOrdinaryWordWeight
  rw [actualLastTreeRun_ordinary_product,actualLastTreeRun_trees_cost]

/-- Actual original absolute coefficients and one Wick label factor are
bounded by the weights of the REAL emitted normalized packet/ordinary
streams. This is pointwise before any finite alphabet summation. -/
theorem actualWickCoefficientWeight_le_last_extracted_streams {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {d m : ℕ} (hd : 0 < d)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (hC0 : ∀ i, MiddleBlockStep p i → (middleCircles p i).card = 0)
    (E : Finset (SquareOccurrence (Shapes ts)))
    (f : Quantitative.DerivationTree →₀ ℝ) {ρ : ℝ}
    (hcal : (m : ℝ) / (d : ℝ)^2 = ρ) (hρ : 1/8 ≤ ρ) (hρ1 : ρ ≤ 1) :
    (∏ i, |f (ts i)|) * actualWickLabelFactor ts d m p ≤
      (d : ℝ) * (8 : ℝ)^(dimensionDeficit ts p).toNat *
        (d : ℝ)^(-(dimensionDeficit ts p : ℝ)) *
        (((actualLastTreeRun ts d p h W hC0 E).compact.clean.map normalizeTreeCleanPacket).map
          (normalizedCleanPacketWeight ρ f)).prod *
        extractedOrdinaryWordWeight ρ f (actualLastTreeRun ts d p h W hC0 E).trees := by
  have hb := actualWickLabelFactor_le_clean_aspect ts hd p h W hcal hρ hρ1
  have hc : 0 ≤ ∏ i, |f (ts i)| := Finset.prod_nonneg (fun _ _ => abs_nonneg _)
  have hh := mul_le_mul_of_nonneg_left hb hc
  rw [actual_clean_unpaired_coefficient_partition ts d p h (fun t => |f t|)] at hh
  rw [actualLastTreeRun_normalized_clean_weight,actualLastTreeRun_ordinary_weight,
    actual_clean_unpaired_coefficient_partition ts d p h (fun t => |f t|)]
  convert hh using 1
  ring

/-- The actual emitted ordinary values lie in the original coefficient
support; no unrelated tree word is inserted into the weighted alphabet. -/
theorem actualLastTreeRun_ordinary_supported {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (hC0 : ∀ i, MiddleBlockStep p i → (middleCircles p i).card = 0)
    (E : Finset (SquareOccurrence (Shapes ts)))
    (f : Quantitative.DerivationTree →₀ ℝ) (hs : ∀ i, ts i ∈ f.support) :
    ∀ t ∈ (actualLastTreeRun ts d p h W hC0 E).trees, t ∈ f.support := by
  intro t ht
  have ht' : t ∈ ((actualLastTreeRun ts d p h W hC0 E).trees : Multiset Quantitative.DerivationTree) := ht
  rw [actualLastTreeRun_trees_bag] at ht'
  obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp ht'
  exact hs i

theorem actualLastTreeRun_clean_supported {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (hC0 : ∀ i, MiddleBlockStep p i → (middleCircles p i).card = 0)
    (E : Finset (SquareOccurrence (Shapes ts)))
    (f : Quantitative.DerivationTree →₀ ℝ) (hs : ∀ i, ts i ∈ f.support) :
    ∀ P ∈ (actualLastTreeRun ts d p h W hC0 E).compact.clean,
      P.1 ∈ f.support ∧ P.2.1 ∈ f.support := by
  intro P hP
  have hmem : (P.1,P.2.1) ∈ cleanEventTreePairs
      (actualLastTreeRun ts d p h W hC0 E).compact.clean := by
    change (P.1,P.2.1) ∈ ((actualLastTreeRun ts d p h W hC0 E).compact.clean.map
      (fun Q => (Q.1,Q.2.1)))
    exact List.mem_map.mpr ⟨P,hP,rfl⟩
  rw [actualLastTreeRun_clean_treePairs] at hmem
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

/-! ## `last_unknown_source` -/

section

/-! # Unknown source trees in the actual C0 LAST parser

Every S block already reveals its exceptional root tree. A still unknown
selected source is therefore R, all its rows are regular, and row0 is both
available and the unique stable least row. Its entering address is (left,0).
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

/-- Zero-circle middle blocks occur in the actual initial dictionary. -/
theorem C0_middle_block_initial {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hC0 : ∀ i, MiddleBlockStep p i → (middleCircles p i).card = 0)
    (i : Fin k) (hi : MiddleBlockStep p i) :
    i ∈ initialExceptionalTreeBlocks ts p := by
  have he : (⟨i,encodedRootRow ts i⟩ : SquareOccurrence (Shapes ts)) ∈
      exceptionalSquareOccurrences p := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    by_contra hn
    exact S_root_exceptional_of_no_middle_circles ts d p h i hi (hC0 i hi) hn
  exact Finset.mem_image.mpr ⟨⟨i,encodedRootRow ts i⟩,he,rfl⟩

theorem PrefixRevealValid.unknown_last_source_is_R {k : ℕ}
    {ts : Fin k → Quantitative.DerivationTree} {d : ℕ}
    {p : TraceOverlapPattern (Shapes ts)} {h : overlapMoment d p ≠ 0}
    {W : OverlapWickWitness p} {X : PrefixRevealState k}
    (hX : PrefixRevealValid ts d p h W X)
    (hC0 : ∀ i, MiddleBlockStep p i → (middleCircles p i).card = 0)
    (b : SquareOccurrence (Shapes ts)) (hb : b ∈ regularLastRows ts p)
    (hk : b.1 ∉ X.knownBlocks) : LastBlockStep p b.1 := by
  have hNF := last_row_source_not_first ts d h b ((mem_regularLastRows ts p b).mp hb).2
  rcases (blockStep_trichotomy p b.1).resolve_left hNF with hR | hS
  · exact hR
  · exact False.elim (hk (hX.initialized (C0_middle_block_initial ts d p h hC0 b.1 hS)))

theorem PrefixRevealValid.unknown_block_regular {k : ℕ}
    {ts : Fin k → Quantitative.DerivationTree} {d : ℕ}
    {p : TraceOverlapPattern (Shapes ts)} {h : overlapMoment d p ≠ 0}
    {W : OverlapWickWitness p} {X : PrefixRevealState k}
    (hX : PrefixRevealValid ts d p h W X) (i : Fin k) (hi : i ∉ X.knownBlocks) :
    ∀ a : Fin (Shapes ts i).squares, RegularSquare ts p ⟨i,a⟩ := by
  intro a ha
  apply hi
  apply hX.initialized
  exact Finset.mem_image.mpr ⟨⟨i,a⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩,rfl⟩

theorem C0canonicalLocalRank_root_zero_of_no_exceptional {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (E : Finset (SquareOccurrence (Shapes ts))) (i : Fin k)
    (hE : ∀ a : Fin (Shapes ts i).squares, (⟨i,a⟩ : SquareOccurrence (Shapes ts)) ∉ E) :
    C0canonicalLocalRank ts E ⟨i,encodedRootRow ts i⟩ = 0 := by
  let a : CriticalRowForest.Row (ts i) (directionExceptionalRows ts E i) :=
    ⟨encodedRootRow ts i,fun he => hE _ ((mem_directionExceptionalRows ts E i _).mp he)⟩
  have hactive : (Shapes ts i).index a.val (Shapes ts i).left ≠ 0 := by
    have hh := (Cactus.encode_rootedBoundary (ts i) a.val.val).1
    change (Shapes ts i).index a.val (Shapes ts i).left =
      if a.val.val = 0 then 1 else 0 at hh
    rw [hh]
    simp only [a,encodedRootRow,ite_true,ne_eq,one_ne_zero,not_false_eq_true]
  have hseed : CriticalRowForest.Seed (ts i) (directionExceptionalRows ts E i) a :=
    ⟨⟨(Shapes ts i).left,hactive,Or.inl rfl⟩⟩
  unfold C0canonicalLocalRank
  rw [dite_eq_right (hE _)]
  change CriticalRowForest.rank (ts i) (directionExceptionalRows ts E i) a *
    ((Shapes ts i).squares + 1) + 0 = 0
  rw [CriticalRowForest.rank_seed _ _ a hseed]
  simp only [Nat.zero_mul,Nat.zero_add]

/-- The actual unknown source is row0; no tree-dependent address byte is read. -/
theorem next_last_unknown_source_row_zero {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (X : PrefixRevealState k)
    (hX : PrefixRevealValid ts d p h W X)
    (hC0 : ∀ i, MiddleBlockStep p i → (middleCircles p i).card = 0)
    (E : Finset (SquareOccurrence (Shapes ts)))
    (hE : ∀ b, b ∉ E ↔ RegularSquare ts p b)
    (b : SquareOccurrence (Shapes ts))
    (hn : nextUndecodedRow ts (regularLastRows ts p) (C0chronologicalRank ts E)
      (prefixDecodedRows ts X.decodedRows) = some b)
    (hk : b.1 ∉ X.knownBlocks) : b.2.val = 0 := by
  have hb := (Finset.mem_sdiff.mp (nextUndecodedRow_spec ts (regularLastRows ts p)
    (C0chronologicalRank ts E) (prefixDecodedRows ts X.decodedRows) b hn).1).1
  have hR := hX.unknown_last_source_is_R hC0 b hb hk
  have hregular := hX.unknown_block_regular b.1 hk
  let z : SquareOccurrence (Shapes ts) := ⟨b.1,encodedRootRow ts b.1⟩
  have hzA : z ∈ regularLastRows ts p :=
    (mem_regularLastRows ts p z).mpr ⟨hregular z.2,hR.1 z.2⟩
  have hzS : z ∉ prefixDecodedRows ts X.decodedRows := by
    intro hz
    exact hk (hX.sourceKnown z hz)
  have hmin := (nextUndecodedRow_spec ts (regularLastRows ts p) (C0chronologicalRank ts E)
    (prefixDecodedRows ts X.decodedRows) b hn).2 z (Finset.mem_sdiff.mpr ⟨hzA,hzS⟩)
  have hnoE : ∀ a : Fin (Shapes ts b.1).squares,
      (⟨b.1,a⟩ : SquareOccurrence (Shapes ts)) ∉ E := fun a => (hE _).mpr (hregular a)
  have hz0 := C0canonicalLocalRank_root_zero_of_no_exceptional ts E b.1 hnoE
  change b.1.val * C0rankScale ts E + C0canonicalLocalRank ts E b ≤
    b.1.val * C0rankScale ts E + C0canonicalLocalRank ts E z at hmin
  have hl : C0canonicalLocalRank ts E b = 0 := by change C0canonicalLocalRank ts E z = 0 at hz0; omega
  unfold C0canonicalLocalRank at hl
  rw [dite_eq_right (hnoE b.2)] at hl
  omega

/-- Its actual entering circle is left and its Hermite ordinal is zero. -/
theorem next_last_unknown_source_enter_left {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (X : PrefixRevealState k)
    (hX : PrefixRevealValid ts d p h W X)
    (hC0 : ∀ i, MiddleBlockStep p i → (middleCircles p i).card = 0)
    (E : Finset (SquareOccurrence (Shapes ts)))
    (hE : ∀ b, b ∉ E ↔ RegularSquare ts p b)
    (b : SquareOccurrence (Shapes ts))
    (hn : nextUndecodedRow ts (regularLastRows ts p) (C0chronologicalRank ts E)
      (prefixDecodedRows ts X.decodedRows) = some b)
    (hk : b.1 ∉ X.knownBlocks) :
    (C0canonicalEnter ts E b).1 = (Shapes ts b.1).left ∧
      (C0canonicalEnter ts E b).2.val = 0 := by
  have hz := next_last_unknown_source_row_zero ts d p h W X hX hC0 E hE b hn hk
  have hregular := hX.unknown_block_regular b.1 hk
  have hnoE : ∀ a : Fin (Shapes ts b.1).squares,
      a ∉ directionExceptionalRows ts E b.1 := by
    intro a ha
    exact ((hE _).mpr (hregular a)) ((mem_directionExceptionalRows ts E b.1 a).mp ha)
  let a : CriticalRowForest.Row (ts b.1) (directionExceptionalRows ts E b.1) := ⟨b.2,hnoE b.2⟩
  have hactive : (Shapes ts b.1).index a.val (Shapes ts b.1).left ≠ 0 := by
    have hh := (Cactus.encode_rootedBoundary (ts b.1) a.val.val).1
    change (Shapes ts b.1).index a.val (Shapes ts b.1).left =
      if a.val.val = 0 then 1 else 0 at hh
    rw [hh]
    simpa only [a,hz,ite_true] using (one_ne_zero : (1 : ℕ) ≠ 0)
  have hseed : CriticalRowForest.Seed (ts b.1) (directionExceptionalRows ts E b.1) a :=
    ⟨⟨(Shapes ts b.1).left,hactive,Or.inl rfl⟩⟩
  have horigin := CriticalRowForest.seed_enter_origin _ _ a hseed
  have hleft : (CriticalRowForest.enter _ _ a).1 = (Shapes ts b.1).left := by
    rcases horigin with hl | ⟨e,he,_⟩
    · exact hl
    · exact False.elim (hnoE e he)
  have hord : (CriticalRowForest.enter _ _ a).2.val = 0 := by
    unfold CriticalRowForest.enter
    by_cases ha : CriticalRowForest.Seed (ts b.1) (directionExceptionalRows ts E b.1) a
    · rw [dite_eq_left ha]
    · rw [dite_eq_right ha]
  have hret := C0canonicalEnter_of_retained ts E b.1 a
  change C0canonicalEnter ts E b = CriticalRowForest.enter _ _ a at hret
  rw [hret]
  exact ⟨hleft,hord⟩

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `last_source_candidates` -/

section

/-! # Actual candidate synchronization for the varying-word LAST parser

Known blocks use their revealed tree, literal exceptional addresses and
sparse direction record. Unknown block readiness is exactly its R tag,
because S blocks are initialized and row0 remains available.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

noncomputable def nextLastRow {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    (E : Finset (SquareOccurrence (Shapes ts))) (S : Finset (RawRow k)) :
    Option (SquareOccurrence (Shapes ts)) :=
  nextUndecodedRow ts (regularLastRows ts p) (C0chronologicalRank ts E) (prefixDecodedRows ts S)

def LastBlockReady {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    (S : Finset (RawRow k)) (i : Fin k) : Prop :=
  ∃ a : Fin (Shapes ts i).squares,
    (⟨i,a⟩ : SquareOccurrence (Shapes ts)) ∈ regularLastRows ts p \ prefixDecodedRows ts S

@[simp] theorem last_candidate_iff {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    (S : Finset (RawRow k)) (b : SquareOccurrence (Shapes ts)) :
    b ∈ regularLastRows ts p \ prefixDecodedRows ts S ↔
      RegularSquare ts p b ∧ squareLast p b = b.1 ∧ rawRow b ∉ S := by
  simp only [Finset.mem_sdiff,mem_regularLastRows,prefixDecodedRows,
    Finset.mem_filter,Finset.mem_univ,true_and]
  tauto

@[simp] theorem mem_C0rawExceptionalRows {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (E : Finset (SquareOccurrence (Shapes ts))) (b : SquareOccurrence (Shapes ts)) :
    b.2.val ∈ C0rawExceptionalRows ts E b.1 ↔ b ∈ E := by
  simp only [C0rawExceptionalRows,Finset.mem_image,mem_directionExceptionalRows]
  constructor
  · rintro ⟨a,ha,he⟩
    have hab : a = b.2 := Fin.ext he
    rcases b with ⟨i,c⟩
    change a = c at hab
    subst a
    exact ha
  · intro hb
    exact ⟨b.2,hb,rfl⟩

/-- This actual candidate transport uses the sparse component projection,
not an assumed equality of the next source or an independently stored row list. -/
theorem last_candidate_transport {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (q : TraceOverlapPattern (Shapes us))
    (hp : overlapMoment d p ≠ 0) (hq : overlapMoment d q ≠ 0)
    (E : Finset (SquareOccurrence (Shapes ts))) (F : Finset (SquareOccurrence (Shapes us)))
    (hE : ∀ b, b ∉ E ↔ RegularSquare ts p b)
    (hF : ∀ b, b ∉ F ↔ RegularSquare us q b)
    (hCp : ∀ i, MiddleBlockStep p i → (middleCircles p i).card = 0)
    (hCq : ∀ i, MiddleBlockStep q i → (middleCircles q i).card = 0)
    (hdirs : actualC0rawTaggedDirections ts p E = actualC0rawTaggedDirections us q F)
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
    have hd : actualC0rawTaggedDirections ts p E a.1 a.2.val =
        actualC0rawTaggedDirections us q F b.1 b.2.val := by
      have hraw : rawRow a = rawRow b := Prod.ext hi hr
      exact (congrFun (congrFun hdirs a.1) a.2.val).trans
        (congrArg (fun z : RawRow k => actualC0rawTaggedDirections us q F z.1 z.2) hraw)
    rw [actualC0rawTaggedDirections_at_regular_row ts d p hp E hE hCp a ha,
      actualC0rawTaggedDirections_at_regular_row us d q hq F hF hCq b hb] at hd
    exact decide_eq_decide.mp hd
  have hrow : rawRow a = rawRow b := Prod.ext hi hr
  rw [last_candidate_iff,last_candidate_iff]
  constructor
  · rintro ⟨ha,hal,haS⟩
    exact ⟨hreg.mp ha,(hlast ha).mp hal,hrow ▸ haS⟩
  · rintro ⟨hb,hbl,hbS⟩
    have ha := hreg.mpr hb
    exact ⟨ha,(hlast ha).mpr hbl,hrow.symm ▸ hbS⟩

theorem PrefixRevealValid.unknown_lastBlockReady_iff_R {k : ℕ}
    {ts : Fin k → Quantitative.DerivationTree} {d : ℕ}
    {p : TraceOverlapPattern (Shapes ts)} {h : overlapMoment d p ≠ 0}
    {W : OverlapWickWitness p} {X : PrefixRevealState k}
    (hX : PrefixRevealValid ts d p h W X)
    (hC0 : ∀ i, MiddleBlockStep p i → (middleCircles p i).card = 0)
    (i : Fin k) (hi : i ∉ X.knownBlocks) :
    LastBlockReady ts p X.decodedRows i ↔ LastBlockStep p i := by
  constructor
  · rintro ⟨a,ha⟩
    exact hX.unknown_last_source_is_R hC0 ⟨i,a⟩ (Finset.mem_sdiff.mp ha).1 hi
  · intro hR
    let a := encodedRootRow ts i
    refine ⟨a,(last_candidate_iff ts p X.decodedRows ⟨i,a⟩).mpr
      ⟨hX.unknown_block_regular i hi a,hR.1 a,?_⟩⟩
    intro ha
    exact hi (hX.raw_source_known (i,a.val) ha)

/-- Actual readiness agrees even when unrevealed original trees differ. -/
theorem lastBlockReady_varying_word {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (q : TraceOverlapPattern (Shapes us))
    (hp : overlapMoment d p ≠ 0) (hq : overlapMoment d q ≠ 0)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (E : Finset (SquareOccurrence (Shapes ts))) (F : Finset (SquareOccurrence (Shapes us)))
    (hE : ∀ b, b ∉ E ↔ RegularSquare ts p b)
    (hF : ∀ b, b ∉ F ↔ RegularSquare us q b)
    (hCp : ∀ i, MiddleBlockStep p i → (middleCircles p i).card = 0)
    (hCq : ∀ i, MiddleBlockStep q i → (middleCircles q i).card = 0)
    (hR : ∀ i, LastBlockStep p i ↔ LastBlockStep q i)
    (hdirs : actualC0rawTaggedDirections ts p E = actualC0rawTaggedDirections us q F)
    (X : PrefixRevealState k)
    (hX : PrefixRevealValid ts d p hp W X) (hY : PrefixRevealValid us d q hq V X)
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
      exact ⟨b,(last_candidate_transport ts us d p q hp hq E F hE hF hCp hCq hdirs
        X.decodedRows ⟨i,a⟩ ⟨i,b⟩ rfl rfl (he i)).mp ha⟩
    · rintro ⟨b,hb⟩
      let a : Fin (Shapes ts i).squares := ⟨b.val,hsq.symm ▸ b.isLt⟩
      exact ⟨a,(last_candidate_transport ts us d p q hp hq E F hE hF hCp hCq hdirs
        X.decodedRows ⟨i,a⟩ ⟨i,b⟩ rfl rfl (he i)).mpr hb⟩
  · rw [hX.unknown_lastBlockReady_iff_R hCp i hi,hY.unknown_lastBlockReady_iff_R hCq i hi]
    exact hR i

theorem nextLastRow_block_min {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    (E : Finset (SquareOccurrence (Shapes ts))) (S : Finset (RawRow k))
    (a : SquareOccurrence (Shapes ts)) (hn : nextLastRow ts p E S = some a) :
    LastBlockReady ts p S a.1 ∧ ∀ i, LastBlockReady ts p S i → a.1.val ≤ i.val := by
  have hs := nextUndecodedRow_spec ts (regularLastRows ts p) (C0chronologicalRank ts E)
    (prefixDecodedRows ts S) a hn
  refine ⟨⟨a.2,hs.1⟩,?_⟩
  rintro i ⟨r,hr⟩
  have hmin := hs.2 ⟨i,r⟩ hr
  by_contra hnle
  have hlt := C0chronologicalRank_lt_of_block_lt ts E ⟨i,r⟩ a (by change i.val < a.1.val; omega)
  omega

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
