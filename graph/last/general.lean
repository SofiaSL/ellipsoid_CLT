import graph.last.initialized_unknown_source
import graph.critical.last_tree_invariants
import graph.core.prefix_tree

/-!
# General

This module collects the following parts, each in its own section:

- `general_clean_mass`: Whole clean covariance mass in the general actual LAST run
- `general_tree_run`: The general LAST tree stream with an explicit initial dictionary
- `general_tree_coverage`: The general LAST tree stream covers the complete original word
- `general_tree_fuel`: Actual general LAST streams do not depend on excess fuel
- `general_tree_mass`: Exact actual ordinary and whole-clean weights for a general initial dictionary
-/

/-! ## `general_clean_mass` -/

section

/-! # Whole clean covariance mass in the general actual LAST run

The ordinary rooted alphabet does not affect atomic clean-pair saturation.
Each whole normalized clean payload is still emitted exactly once.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

theorem generalLastAtomicRun_clean_treePair_balance {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (rowCode : ∀ b : SquareOccurrence (Shapes ts), RowFiber ts b → Fin 2 × Option (Fin 3))
    (E : Finset (SquareOccurrence (Shapes ts))) (n : ℕ)
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : CleanBlockAtomicState ts d p h W S) :
    cleanEventTreePairs (generalLastAtomicRun ts d p h W rowCode E n S hS).clean +
        cleanSourceTreePairBag ts d p h (decodedCleanSources ts p S) =
      cleanSourceTreePairBag ts d p h
        (decodedCleanSources ts p (generalLastAtomicRun ts d p h W rowCode E n S hS).known) := by
  induction n generalizing S with
  | zero => exact zero_add _
  | succ n ih =>
    cases hn : nextUndecodedRow ts (regularLastRows ts p) (C0chronologicalRank ts E) S with
    | none => rw [generalLastAtomicRun_succ_none ts d p h W rowCode E n S hS hn]; exact zero_add _
    | some b =>
      let s := C0canonicalEnter ts E b
      let e := W.mate (rowFiberSlot ts b s)
      let T := chronologicalOnlineAtomicStep ts d p h W S b s
      let hT := lastAtomicStep_atomic ts d p h W E S hS b hn
      let r := generalLastAtomicRun ts d p h W rowCode E n T hT
      have ht := ih T hT
      change cleanEventTreePairs r.clean + cleanSourceTreePairBag ts d p h (decodedCleanSources ts p T) =
        cleanSourceTreePairBag ts d p h (decodedCleanSources ts p r.known) at ht
      rw [generalLastAtomicRun_succ_some ts d p h W rowCode E n S hS b hn]
      by_cases hm : ChronologicalCleanBlockMode ts p S
        (W.mate (rowFiberSlot ts b (C0canonicalEnter ts E b))).1.1 b.1
      · have hc := last_decodedCleanSources_clean_step ts d p h W E S hS b hn hm
        have hreceiver := (last_online_clean_source_receiver ts d p h W E S hS b s hn e rfl hm).2
        have heq : decodedCleanSources ts p T = insert e.1.1 (decodedCleanSources ts p S) := hc.2
        have hbag : cleanSourceTreePairBag ts d p h (decodedCleanSources ts p T) =
            {(ts e.1.1,ts b.1)} + cleanSourceTreePairBag ts d p h (decodedCleanSources ts p S) := by
          rw [heq,cleanSourceTreePairBag_insert ts d p h _ _ hc.1,hreceiver]
        rw [hbag] at ht
        simp only [generalLastAtomicEventCode,dite_eq_left hm,prependCompactAtomicEvent,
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
        simpa only [generalLastAtomicEventCode,dite_eq_right hm,prependCompactAtomicEvent] using ht

/-- The actual clean packet tree-pair multiset contains each actual clean
canonical pair exactly once, without storing its time indices. -/
theorem actualGeneralLastAtomicRun_clean_treePairs {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (rowCode : ∀ b : SquareOccurrence (Shapes ts), RowFiber ts b → Fin 2 × Option (Fin 3))
    (E : Finset (SquareOccurrence (Shapes ts))) :
    cleanEventTreePairs (actualGeneralLastAtomicRun ts d p h W rowCode E).clean =
      cleanSourceTreePairBag ts d p h (cleanGoodFirstPositions ts p) := by
  let R := actualGeneralLastAtomicRun ts d p h W rowCode E
  have hh := generalLastAtomicRun_clean_treePair_balance ts d p h W rowCode E (regularLastRows ts p).card ∅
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
        ⟨hi,b,actualGeneralLastAtomicRun_covers_regular ts d p h W rowCode E b hr,rfl⟩
  change cleanEventTreePairs R.clean = cleanSourceTreePairBag ts d p h (decodedCleanSources ts p R.known) at hh
  rw [hfull] at hh
  exact hh

theorem actualGeneralLastAtomicRun_clean_count {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (rowCode : ∀ b : SquareOccurrence (Shapes ts), RowFiber ts b → Fin 2 × Option (Fin 3))
    (E : Finset (SquareOccurrence (Shapes ts))) :
    (actualGeneralLastAtomicRun ts d p h W rowCode E).clean.length = (cleanGoodFirstPositions ts p).card := by
  have hh := congrArg Multiset.card (actualGeneralLastAtomicRun_clean_treePairs ts d p h W rowCode E)
  simpa only [cleanEventTreePairs,cleanSourceTreePairBag,Multiset.coe_card,List.length_map,
    Multiset.card_map,Finset.card_val] using hh

theorem actualGeneralLastAtomicRun_clean_pair_product {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (rowCode : ∀ b : SquareOccurrence (Shapes ts), RowFiber ts b → Fin 2 × Option (Fin 3))
    (E : Finset (SquareOccurrence (Shapes ts)))
    (w : Quantitative.DerivationTree → Quantitative.DerivationTree → ℝ) :
    ((actualGeneralLastAtomicRun ts d p h W rowCode E).clean.map (fun P => w P.1 P.2.1)).prod =
      ∏ i ∈ cleanGoodFirstPositions ts p, w (ts i) (ts (firstReuseReceiver ts d p h i)) := by
  have hh := congrArg (fun B : Multiset (Quantitative.DerivationTree × Quantitative.DerivationTree) =>
    (B.map (fun z => w z.1 z.2)).prod) (actualGeneralLastAtomicRun_clean_treePairs ts d p h W rowCode E)
  simpa only [cleanEventTreePairs,cleanSourceTreePairBag,Multiset.map_coe,Multiset.map_map,List.map_map,
    Function.comp_def,Multiset.prod_coe,←Finset.prod_eq_multiset_prod] using hh

/-- The emitted normalized whole payloads carry exactly the clean absolute
coefficient/aspect mass. Their Iso/Hermite choices are already IN the payload,
so summing each whole payload uses the existing single covariance identity. -/
theorem actualGeneralLastAtomicRun_normalized_clean_weight {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (rowCode : ∀ b : SquareOccurrence (Shapes ts), RowFiber ts b → Fin 2 × Option (Fin 3))
    (E : Finset (SquareOccurrence (Shapes ts))) (ρ : ℝ) (f : Quantitative.DerivationTree →₀ ℝ) :
    (((actualGeneralLastAtomicRun ts d p h W rowCode E).clean.map normalizeTreeCleanPacket).map
      (normalizedCleanPacketWeight ρ f)).prod =
      (∏ i ∈ cleanGoodFirstPositions ts p, |f (ts i)| * |f (ts (firstReuseReceiver ts d p h i))|) *
        ρ ^ (∑ i ∈ cleanGoodFirstPositions ts p, (ts i).cost) := by
  have hh := actualGeneralLastAtomicRun_clean_pair_product ts d p h W rowCode E
    (fun t u => |f t| * |f u| * ρ ^ t.cost)
  simpa only [List.map_map,Function.comp_def,normalizedCleanPacketWeight,normalizeTreeCleanPacket,
    Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum] using hh

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `general_tree_run` -/

section

/-! # The general LAST tree stream with an explicit initial dictionary

The ordinary symbol is parameterized, while actual source/mate endpoints
infer tree read addresses. Initial ordinary trees are read once from the
literal initial block set; no C0 or hidden source address is required.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

noncomputable def generalLastTreeRun {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (rowCode : ∀ b : SquareOccurrence (Shapes ts), RowFiber ts b → Fin 2 × Option (Fin 3))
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
      let c := generalLastAtomicEventCode ts d p h W rowCode E S hS b hn e rfl
      prependPrefixTreeEvent ts d p h W K b e c
        (generalLastTreeRun ts d p h W rowCode E n T hT (prefixRevealedNext K e.1.1 b.1))

theorem generalLastTreeRun_succ_none {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (rowCode : ∀ b : SquareOccurrence (Shapes ts), RowFiber ts b → Fin 2 × Option (Fin 3))
    (E : Finset (SquareOccurrence (Shapes ts))) (n : ℕ)
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : CleanBlockAtomicState ts d p h W S)
    (K : Finset (Fin k))
    (hn : nextUndecodedRow ts (regularLastRows ts p) (C0chronologicalRank ts E) S = none) :
    generalLastTreeRun ts d p h W rowCode E (n+1) S hS K = ⟨⟨S,hS,[],[],[]⟩,K,[]⟩ := by
  simp only [generalLastTreeRun]
  split
  · rfl
  · rename_i b hb
    rw [hn] at hb
    contradiction

theorem generalLastTreeRun_succ_some {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (rowCode : ∀ b : SquareOccurrence (Shapes ts), RowFiber ts b → Fin 2 × Option (Fin 3))
    (E : Finset (SquareOccurrence (Shapes ts))) (n : ℕ)
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : CleanBlockAtomicState ts d p h W S)
    (K : Finset (Fin k)) (b : SquareOccurrence (Shapes ts))
    (hn : nextUndecodedRow ts (regularLastRows ts p) (C0chronologicalRank ts E) S = some b) :
    generalLastTreeRun ts d p h W rowCode E (n+1) S hS K =
      let s := C0canonicalEnter ts E b
      let e := W.mate (rowFiberSlot ts b s)
      prependPrefixTreeEvent ts d p h W K b e
        (generalLastAtomicEventCode ts d p h W rowCode E S hS b hn e rfl)
        (generalLastTreeRun ts d p h W rowCode E n
          (chronologicalOnlineAtomicStep ts d p h W S b s)
          (lastAtomicStep_atomic ts d p h W E S hS b hn)
          (prefixRevealedNext K e.1.1 b.1)) := by
  simp only [generalLastTreeRun]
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
theorem generalLastTreeRun_compact {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (rowCode : ∀ b : SquareOccurrence (Shapes ts), RowFiber ts b → Fin 2 × Option (Fin 3))
    (E : Finset (SquareOccurrence (Shapes ts))) (n : ℕ)
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : CleanBlockAtomicState ts d p h W S)
    (K : Finset (Fin k)) :
    (generalLastTreeRun ts d p h W rowCode E n S hS K).compact =
      generalLastAtomicRun ts d p h W rowCode E n S hS := by
  induction n generalizing S K with
  | zero => rfl
  | succ n ih =>
    cases hn : nextUndecodedRow ts (regularLastRows ts p) (C0chronologicalRank ts E) S with
    | none =>
      rw [generalLastTreeRun_succ_none ts d p h W rowCode E n S hS K hn,
        generalLastAtomicRun_succ_none ts d p h W rowCode E n S hS hn]
    | some b =>
      rw [generalLastTreeRun_succ_some ts d p h W rowCode E n S hS K b hn,
        generalLastAtomicRun_succ_some ts d p h W rowCode E n S hS b hn,
        prependPrefixTreeEvent_compact,ih]

theorem generalLastTreeRun_knownBlocks_mono {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (rowCode : ∀ b : SquareOccurrence (Shapes ts), RowFiber ts b → Fin 2 × Option (Fin 3))
    (E : Finset (SquareOccurrence (Shapes ts))) (n : ℕ)
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : CleanBlockAtomicState ts d p h W S)
    (K : Finset (Fin k)) :
    K ⊆ (generalLastTreeRun ts d p h W rowCode E n S hS K).knownBlocks := by
  induction n generalizing S K with
  | zero => exact Finset.Subset.rfl
  | succ n ih =>
    cases hn : nextUndecodedRow ts (regularLastRows ts p) (C0chronologicalRank ts E) S with
    | none =>
      rw [generalLastTreeRun_succ_none ts d p h W rowCode E n S hS K hn]
    | some b =>
      rw [generalLastTreeRun_succ_some ts d p h W rowCode E n S hS K b hn,
        prependPrefixTreeEvent_knownBlocks]
      exact Finset.subset_union_left.trans (ih _ _ _)

noncomputable def actualGeneralLastTreeRun {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (rowCode : ∀ b : SquareOccurrence (Shapes ts), RowFiber ts b → Fin 2 × Option (Fin 3))
    (E : Finset (SquareOccurrence (Shapes ts))) (K : Finset (Fin k)) : PrefixTreeRunResult ts d p h W :=
  let r := generalLastTreeRun ts d p h W rowCode E (regularLastRows ts p).card ∅
    (cleanBlockAtomicState_empty ts d p h W) K
  { r with trees := ((K.sort (· ≤ ·)).map ts) ++ r.trees }

theorem actualGeneralLastTreeRun_compact {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (rowCode : ∀ b : SquareOccurrence (Shapes ts), RowFiber ts b → Fin 2 × Option (Fin 3))
    (E : Finset (SquareOccurrence (Shapes ts))) (K : Finset (Fin k)) :
    (actualGeneralLastTreeRun ts d p h W rowCode E K).compact = actualGeneralLastAtomicRun ts d p h W rowCode E :=
  generalLastTreeRun_compact ts d p h W rowCode E _ ∅ _ K

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `general_tree_coverage` -/

section

/-! # The general LAST tree stream covers the complete original word

Any initial dictionary containing the exceptional blocks is sufficient.
The actual finite LAST run covers all regular rows by mate closure, so
every remaining root tree is revealed by an actual event.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

theorem generalLastTreeRun_known_blocks {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (rowCode : ∀ b : SquareOccurrence (Shapes ts), RowFiber ts b → Fin 2 × Option (Fin 3))
    (E : Finset (SquareOccurrence (Shapes ts))) (n : ℕ)
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : CleanBlockAtomicState ts d p h W S)
    (K : Finset (Fin k)) (hknown : ∀ a ∈ S, a.1 ∈ K) :
    ∀ a ∈ (generalLastTreeRun ts d p h W rowCode E n S hS K).compact.known,
      a.1 ∈ (generalLastTreeRun ts d p h W rowCode E n S hS K).knownBlocks := by
  induction n generalizing S K with
  | zero => exact hknown
  | succ n ih =>
    cases hn : nextUndecodedRow ts (regularLastRows ts p) (C0chronologicalRank ts E) S with
    | none => rw [generalLastTreeRun_succ_none ts d p h W rowCode E n S hS K hn]; exact hknown
    | some b =>
      rw [generalLastTreeRun_succ_some ts d p h W rowCode E n S hS K b hn]
      simp only [prependPrefixTreeEvent_compact,prependPrefixTreeEvent_knownBlocks,
        prependCompactAtomicEvent_known]
      exact ih _ _ _ (lastAtomicStep_known_blocks ts d p h W E S hS K hknown b hn)

/-- Revealed endpoint tree values cover the actual entire input word after
the initialized finite run; fully exceptional blocks are included initially. -/
theorem actualGeneralLastTreeRun_all_trees {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (rowCode : ∀ b : SquareOccurrence (Shapes ts), RowFiber ts b → Fin 2 × Option (Fin 3))
    (E : Finset (SquareOccurrence (Shapes ts))) (K : Finset (Fin k))
    (hK : initialExceptionalTreeBlocks ts p ⊆ K) :
    (actualGeneralLastTreeRun ts d p h W rowCode E K).knownBlocks = Finset.univ := by
  classical
  let r := generalLastTreeRun ts d p h W rowCode E (regularLastRows ts p).card ∅
    (cleanBlockAtomicState_empty ts d p h W) K
  have hknown := generalLastTreeRun_known_blocks ts d p h W rowCode E (regularLastRows ts p).card ∅
    (cleanBlockAtomicState_empty ts d p h W) K (by intro a ha; cases ha)
  have hmono := generalLastTreeRun_knownBlocks_mono ts d p h W rowCode E (regularLastRows ts p).card ∅
    (cleanBlockAtomicState_empty ts d p h W) K
  have hcompact : r.compact = actualGeneralLastAtomicRun ts d p h W rowCode E :=
    generalLastTreeRun_compact ts d p h W rowCode E _ ∅ _ K
  change r.knownBlocks = Finset.univ
  apply Finset.eq_univ_of_forall
  intro i
  let b : SquareOccurrence (Shapes ts) := ⟨i,encodedRootRow ts i⟩
  by_cases hb : RegularSquare ts p b
  · have hmem := actualGeneralLastAtomicRun_covers_regular ts d p h W rowCode E b hb
    rw [←hcompact] at hmem
    exact hknown b hmem
  · have he : b ∈ exceptionalSquareOccurrences p := by
      exact Classical.not_not.mp (by
        simpa only [regularSquare_iff_not_exceptionalOccurrence ts p b] using hb)
    apply hmono
    exact hK (Finset.mem_image.mpr ⟨b,he,rfl⟩)

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `general_tree_fuel` -/

section

/-! # Actual general LAST streams do not depend on excess fuel

Any two sufficient fuel bounds yield identical actual state, dictionary and
four emitted streams. No stopping-time or extra terminal position is stored.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

theorem generalLastTreeRun_add_fuel {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (rowCode : ∀ b : SquareOccurrence (Shapes ts), RowFiber ts b → Fin 2 × Option (Fin 3))
    (E : Finset (SquareOccurrence (Shapes ts))) (n extra : ℕ)
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : CleanBlockAtomicState ts d p h W S)
    (K : Finset (Fin k)) (hfuel : (regularLastRows ts p \ S).card ≤ n) :
    generalLastTreeRun ts d p h W rowCode E (n+extra) S hS K =
      generalLastTreeRun ts d p h W rowCode E n S hS K := by
  let A := regularLastRows ts p
  change (A \ S).card ≤ n at hfuel
  induction n generalizing S K with
  | zero =>
    have he : A \ S = ∅ := Finset.card_eq_zero.mp (by omega)
    have hn : nextUndecodedRow ts A (C0chronologicalRank ts E) S = none :=
      (nextUndecodedRow_none_iff ts A S (C0chronologicalRank ts E)).mpr
        (Finset.sdiff_eq_empty_iff_subset.mp he)
    cases extra with
    | zero => rfl
    | succ e =>
      rw [zero_add,generalLastTreeRun_succ_none ts d p h W rowCode E e S hS K hn]
      rfl
  | succ n ih =>
    have hindex : n+1+extra = (n+extra)+1 := by omega
    rw [hindex]
    cases hn : nextUndecodedRow ts A (C0chronologicalRank ts E) S with
    | none =>
      rw [generalLastTreeRun_succ_none ts d p h W rowCode E (n+extra) S hS K hn,
        generalLastTreeRun_succ_none ts d p h W rowCode E n S hS K hn]
    | some b =>
      obtain ⟨hbA,hbS⟩ := Finset.mem_sdiff.mp
        (nextUndecodedRow_spec ts A (C0chronologicalRank ts E) S b hn).1
      have hs := last_online_atomic_step_spec ts d p h W E S hS b (C0canonicalEnter ts E b) hn
      let T := chronologicalOnlineAtomicStep ts d p h W S b (C0canonicalEnter ts E b)
      have hST : S ⊆ T := hs.1
      have hbT : b ∈ T := hs.2.1
      have hrem : A \ T ⊆ (A \ S).erase b := by
        intro a ha
        obtain ⟨haA,haT⟩ := Finset.mem_sdiff.mp ha
        apply Finset.mem_erase.mpr
        refine ⟨?_,Finset.mem_sdiff.mpr ⟨haA,fun haS => haT (hST haS)⟩⟩
        intro hab
        subst a
        exact haT hbT
      have hc := Finset.card_le_card hrem
      rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hbA,hbS⟩)] at hc
      have hnfuel : (A \ T).card ≤ n := by omega
      rw [generalLastTreeRun_succ_some ts d p h W rowCode E (n+extra) S hS K b hn,
        generalLastTreeRun_succ_some ts d p h W rowCode E n S hS K b hn]
      let s := C0canonicalEnter ts E b
      let e := W.mate (rowFiberSlot ts b s)
      have hr := ih T (lastAtomicStep_atomic ts d p h W E S hS b hn)
        (prefixRevealedNext K e.1.1 b.1) hnfuel
      exact congrArg (fun r : PrefixTreeRunResult ts d p h W =>
        prependPrefixTreeEvent ts d p h W K b e
          (generalLastAtomicEventCode ts d p h W rowCode E S hS b hn e rfl) r) hr

/-- Common sufficient fuel may be used to compare different input words;
the actual stream carries no fuel value or terminal-position certificate. -/
theorem generalLastTreeRun_eq_of_sufficient_fuel {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (rowCode : ∀ b : SquareOccurrence (Shapes ts), RowFiber ts b → Fin 2 × Option (Fin 3))
    (E : Finset (SquareOccurrence (Shapes ts))) (n m : ℕ)
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : CleanBlockAtomicState ts d p h W S)
    (K : Finset (Fin k))
    (hn : (regularLastRows ts p \ S).card ≤ n)
    (hm : (regularLastRows ts p \ S).card ≤ m) :
    generalLastTreeRun ts d p h W rowCode E n S hS K =
      generalLastTreeRun ts d p h W rowCode E m S hS K := by
  let r := (regularLastRows ts p \ S).card
  have hnr := generalLastTreeRun_add_fuel ts d p h W rowCode E r (n-r) S hS K (le_refl r)
  have hmr := generalLastTreeRun_add_fuel ts d p h W rowCode E r (m-r) S hS K (le_refl r)
  have hin : r + (n-r) = n := Nat.add_sub_of_le hn
  have him : r + (m-r) = m := Nat.add_sub_of_le hm
  rw [hin] at hnr
  rw [him] at hmr
  exact hnr.trans hmr.symm

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `general_tree_mass` -/

section

/-! # Exact actual ordinary and whole-clean weights for a general initial dictionary

Every initial dictionary between the exceptional blocks and the unmatched
blocks gives the same emitted unmatched tree multiset. This permits literal
saved-reference initialization without paying a second coefficient word.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

private theorem generalInitialTreeBytes_bag {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (K : Finset (Fin k)) :
    (((K.sort (· ≤ ·)).map ts) : Multiset Quantitative.DerivationTree) = revealedTreeBag ts K := by
  simp only [←Multiset.map_coe,Finset.sort_eq,revealedTreeBag]

theorem generalLastTreeRun_treeBag_balance {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (rowCode : ∀ b : SquareOccurrence (Shapes ts), RowFiber ts b → Fin 2 × Option (Fin 3))
    (E : Finset (SquareOccurrence (Shapes ts))) (n : ℕ)
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : CleanBlockAtomicState ts d p h W S)
    (K : Finset (Fin k)) :
    let R := generalLastTreeRun ts d p h W rowCode E n S hS K
    (R.trees : Multiset Quantitative.DerivationTree) +
        revealedTreeBag ts (cleanUnpairedPositions ts d p h ∩ K) =
      revealedTreeBag ts (cleanUnpairedPositions ts d p h ∩ R.knownBlocks) := by
  let U := cleanUnpairedPositions ts d p h
  induction n generalizing S K with
  | zero => exact zero_add _
  | succ n ih =>
    cases hn : nextUndecodedRow ts (regularLastRows ts p) (C0chronologicalRank ts E) S with
    | none =>
      rw [generalLastTreeRun_succ_none ts d p h W rowCode E n S hS K hn]
      exact zero_add _
    | some b =>
      let s := C0canonicalEnter ts E b
      let e := W.mate (rowFiberSlot ts b s)
      let T := chronologicalOnlineAtomicStep ts d p h W S b s
      let hT := lastAtomicStep_atomic ts d p h W E S hS b hn
      let L := prefixRevealedNext K e.1.1 b.1
      let r := generalLastTreeRun ts d p h W rowCode E n T hT L
      have ht := ih T hT L
      change (r.trees : Multiset Quantitative.DerivationTree) +
        revealedTreeBag ts (U ∩ L) = revealedTreeBag ts (U ∩ r.knownBlocks) at ht
      rw [generalLastTreeRun_succ_some ts d p h W rowCode E n S hS K b hn]
      change (((match generalLastAtomicEventCode ts d p h W rowCode E S hS b hn e rfl with
        | .inl _ => r.trees
        | .inr _ => treeRevealBytes ts K e.1.1 b.1 ++ r.trees) :
          List Quantitative.DerivationTree) :
          Multiset Quantitative.DerivationTree) + revealedTreeBag ts (U ∩ K) =
            revealedTreeBag ts (U ∩ r.knownBlocks)
      unfold generalLastAtomicEventCode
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
theorem actualGeneralLastTreeRun_trees_bag {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (rowCode : ∀ b : SquareOccurrence (Shapes ts), RowFiber ts b → Fin 2 × Option (Fin 3))
    (E : Finset (SquareOccurrence (Shapes ts))) (K : Finset (Fin k))
    (hKE : initialExceptionalTreeBlocks ts p ⊆ K)
    (hKU : K ⊆ cleanUnpairedPositions ts d p h) :
    ((actualGeneralLastTreeRun ts d p h W rowCode E K).trees : Multiset Quantitative.DerivationTree) =
      revealedTreeBag ts (cleanUnpairedPositions ts d p h) := by
  let r := generalLastTreeRun ts d p h W rowCode E
    (regularLastRows ts p).card ∅
    (cleanBlockAtomicState_empty ts d p h W) K
  have hh := generalLastTreeRun_treeBag_balance ts d p h W rowCode E
    (regularLastRows ts p).card ∅
    (cleanBlockAtomicState_empty ts d p h W) K
  have hK : cleanUnpairedPositions ts d p h ∩ K = K :=
    Finset.inter_eq_right.mpr hKU
  have hf : r.knownBlocks = Finset.univ := actualGeneralLastTreeRun_all_trees ts d p h W rowCode E K hKE
  change (r.trees : Multiset Quantitative.DerivationTree) +
    revealedTreeBag ts (cleanUnpairedPositions ts d p h ∩ K) =
      revealedTreeBag ts (cleanUnpairedPositions ts d p h ∩ r.knownBlocks) at hh
  rw [hK,hf,Finset.inter_univ] at hh
  change (((K.sort (· ≤ ·)).map ts) ++ r.trees : Multiset Quantitative.DerivationTree) = _
  rw [← Multiset.coe_add,generalInitialTreeBytes_bag]
  exact (add_comm _ _).trans hh

theorem actualGeneralLastTreeRun_trees_length {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (rowCode : ∀ b : SquareOccurrence (Shapes ts), RowFiber ts b → Fin 2 × Option (Fin 3))
    (E : Finset (SquareOccurrence (Shapes ts))) (K : Finset (Fin k))
    (hKE : initialExceptionalTreeBlocks ts p ⊆ K)
    (hKU : K ⊆ cleanUnpairedPositions ts d p h) :
    (actualGeneralLastTreeRun ts d p h W rowCode E K).trees.length =
      (cleanUnpairedPositions ts d p h).card := by
  have hh := congrArg Multiset.card (actualGeneralLastTreeRun_trees_bag ts d p h W rowCode E K hKE hKU)
  simpa only [Multiset.coe_card,revealedTreeBag,Multiset.card_map,Finset.card_val] using hh

theorem actualGeneralLastTreeRun_trees_cost {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (rowCode : ∀ b : SquareOccurrence (Shapes ts), RowFiber ts b → Fin 2 × Option (Fin 3))
    (E : Finset (SquareOccurrence (Shapes ts))) (K : Finset (Fin k))
    (hKE : initialExceptionalTreeBlocks ts p ⊆ K)
    (hKU : K ⊆ cleanUnpairedPositions ts d p h) :
    ((actualGeneralLastTreeRun ts d p h W rowCode E K).trees.map Quantitative.DerivationTree.cost).sum =
      ∑ i ∈ cleanUnpairedPositions ts d p h, (ts i).cost := by
  have hh := congrArg (fun B : Multiset Quantitative.DerivationTree =>
    (B.map Quantitative.DerivationTree.cost).sum) (actualGeneralLastTreeRun_trees_bag ts d p h W rowCode E K hKE hKU)
  simpa only [revealedTreeBag,Multiset.map_coe,Multiset.sum_coe,Multiset.map_map,
    Function.comp_def,← Finset.sum_eq_multiset_sum] using hh

theorem actualGeneralLastTreeRun_clean_treePairs {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (rowCode : ∀ b : SquareOccurrence (Shapes ts), RowFiber ts b → Fin 2 × Option (Fin 3))
    (E : Finset (SquareOccurrence (Shapes ts))) (K : Finset (Fin k))
    (_hKE : initialExceptionalTreeBlocks ts p ⊆ K)
    (_hKU : K ⊆ cleanUnpairedPositions ts d p h) :
    cleanEventTreePairs (actualGeneralLastTreeRun ts d p h W rowCode E K).compact.clean =
      cleanSourceTreePairBag ts d p h (cleanGoodFirstPositions ts p) := by
  rw [actualGeneralLastTreeRun_compact]
  exact actualGeneralLastAtomicRun_clean_treePairs ts d p h W rowCode E

theorem actualGeneralLastTreeRun_clean_pair_product {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (rowCode : ∀ b : SquareOccurrence (Shapes ts), RowFiber ts b → Fin 2 × Option (Fin 3))
    (E : Finset (SquareOccurrence (Shapes ts))) (K : Finset (Fin k))
    (_hKE : initialExceptionalTreeBlocks ts p ⊆ K)
    (_hKU : K ⊆ cleanUnpairedPositions ts d p h)
    (w : Quantitative.DerivationTree → Quantitative.DerivationTree → ℝ) :
    ((actualGeneralLastTreeRun ts d p h W rowCode E K).compact.clean.map (fun P => w P.1 P.2.1)).prod =
      ∏ i ∈ cleanGoodFirstPositions ts p, w (ts i) (ts (firstReuseReceiver ts d p h i)) := by
  rw [actualGeneralLastTreeRun_compact]
  exact actualGeneralLastAtomicRun_clean_pair_product ts d p h W rowCode E w

theorem actualGeneralLastTreeRun_ordinary_product {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (rowCode : ∀ b : SquareOccurrence (Shapes ts), RowFiber ts b → Fin 2 × Option (Fin 3))
    (E : Finset (SquareOccurrence (Shapes ts))) (K : Finset (Fin k))
    (hKE : initialExceptionalTreeBlocks ts p ⊆ K)
    (hKU : K ⊆ cleanUnpairedPositions ts d p h) (w : Quantitative.DerivationTree → ℝ) :
    ((actualGeneralLastTreeRun ts d p h W rowCode E K).trees.map w).prod =
      ∏ i ∈ cleanUnpairedPositions ts d p h, w (ts i) := by
  have hh := congrArg (fun B : Multiset Quantitative.DerivationTree => (B.map w).prod)
    (actualGeneralLastTreeRun_trees_bag ts d p h W rowCode E K hKE hKU)
  simpa only [revealedTreeBag,Multiset.map_coe,Multiset.map_map,Function.comp_def,
    Multiset.prod_coe,←Finset.prod_eq_multiset_prod] using hh

theorem actualGeneralLastTreeRun_normalized_clean_weight {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (rowCode : ∀ b : SquareOccurrence (Shapes ts), RowFiber ts b → Fin 2 × Option (Fin 3))
    (E : Finset (SquareOccurrence (Shapes ts))) (K : Finset (Fin k))
    (hKE : initialExceptionalTreeBlocks ts p ⊆ K)
    (hKU : K ⊆ cleanUnpairedPositions ts d p h)
    (ρ : ℝ) (f : Quantitative.DerivationTree →₀ ℝ) :
    (((actualGeneralLastTreeRun ts d p h W rowCode E K).compact.clean.map normalizeTreeCleanPacket).map
      (normalizedCleanPacketWeight ρ f)).prod =
      (∏ i ∈ cleanGoodFirstPositions ts p, |f (ts i)| * |f (ts (firstReuseReceiver ts d p h i))|) *
        ρ ^ (∑ i ∈ cleanGoodFirstPositions ts p, (ts i).cost) := by
  have hh := actualGeneralLastTreeRun_clean_pair_product ts d p h W rowCode E K hKE hKU
    (fun t u => |f t| * |f u| * ρ ^ t.cost)
  simpa only [List.map_map,Function.comp_def,normalizedCleanPacketWeight,normalizeTreeCleanPacket,
    Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum] using hh

theorem actualGeneralLastTreeRun_ordinary_weight {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (rowCode : ∀ b : SquareOccurrence (Shapes ts), RowFiber ts b → Fin 2 × Option (Fin 3))
    (E : Finset (SquareOccurrence (Shapes ts))) (K : Finset (Fin k))
    (hKE : initialExceptionalTreeBlocks ts p ⊆ K)
    (hKU : K ⊆ cleanUnpairedPositions ts d p h)
    (ρ : ℝ) (f : Quantitative.DerivationTree →₀ ℝ) :
    extractedOrdinaryWordWeight ρ f (actualGeneralLastTreeRun ts d p h W rowCode E K).trees =
      (∏ i ∈ cleanUnpairedPositions ts d p h, |f (ts i)|) *
        Real.sqrt (ρ ^ (∑ i ∈ cleanUnpairedPositions ts d p h, (ts i).cost)) := by
  unfold extractedOrdinaryWordWeight
  rw [actualGeneralLastTreeRun_ordinary_product ts d p h W rowCode E K hKE hKU,
    actualGeneralLastTreeRun_trees_cost ts d p h W rowCode E K hKE hKU]

/-- Actual original absolute coefficients and one Wick label factor are
bounded by the weights of the REAL emitted normalized packet/ordinary
streams. This is pointwise before any finite alphabet summation. -/
theorem actualWickCoefficientWeight_le_generalLast_extracted_streams {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {d m : ℕ} (hd : 0 < d)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (rowCode : ∀ b : SquareOccurrence (Shapes ts), RowFiber ts b → Fin 2 × Option (Fin 3))
    (E : Finset (SquareOccurrence (Shapes ts))) (K : Finset (Fin k))
    (hKE : initialExceptionalTreeBlocks ts p ⊆ K)
    (hKU : K ⊆ cleanUnpairedPositions ts d p h)
    (f : Quantitative.DerivationTree →₀ ℝ) {ρ : ℝ}
    (hcal : (m : ℝ) / (d : ℝ)^2 = ρ) (hρ : 1/8 ≤ ρ) (hρ1 : ρ ≤ 1) :
    (∏ i, |f (ts i)|) * actualWickLabelFactor ts d m p ≤
      (d : ℝ) * (8 : ℝ)^(dimensionDeficit ts p).toNat *
        (d : ℝ)^(-(dimensionDeficit ts p : ℝ)) *
        (((actualGeneralLastTreeRun ts d p h W rowCode E K).compact.clean.map normalizeTreeCleanPacket).map
          (normalizedCleanPacketWeight ρ f)).prod *
        extractedOrdinaryWordWeight ρ f (actualGeneralLastTreeRun ts d p h W rowCode E K).trees := by
  have hb := actualWickLabelFactor_le_clean_aspect ts hd p h W hcal hρ hρ1
  have hc : 0 ≤ ∏ i, |f (ts i)| := Finset.prod_nonneg (fun _ _ => abs_nonneg _)
  have hh := mul_le_mul_of_nonneg_left hb hc
  rw [actual_clean_unpaired_coefficient_partition ts d p h (fun t => |f t|)] at hh
  rw [actualGeneralLastTreeRun_normalized_clean_weight ts d p h W rowCode E K hKE hKU,
    actualGeneralLastTreeRun_ordinary_weight ts d p h W rowCode E K hKE hKU,
    actual_clean_unpaired_coefficient_partition ts d p h (fun t => |f t|)]
  convert hh using 1
  ring

/-- The actual emitted ordinary values lie in the original coefficient
support; no unrelated tree word is inserted into the weighted alphabet. -/
theorem actualGeneralLastTreeRun_ordinary_supported {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (rowCode : ∀ b : SquareOccurrence (Shapes ts), RowFiber ts b → Fin 2 × Option (Fin 3))
    (E : Finset (SquareOccurrence (Shapes ts))) (K : Finset (Fin k))
    (hKE : initialExceptionalTreeBlocks ts p ⊆ K)
    (hKU : K ⊆ cleanUnpairedPositions ts d p h)
    (f : Quantitative.DerivationTree →₀ ℝ) (hs : ∀ i, ts i ∈ f.support) :
    ∀ t ∈ (actualGeneralLastTreeRun ts d p h W rowCode E K).trees, t ∈ f.support := by
  intro t ht
  have ht' : t ∈ ((actualGeneralLastTreeRun ts d p h W rowCode E K).trees : Multiset Quantitative.DerivationTree) := ht
  rw [actualGeneralLastTreeRun_trees_bag ts d p h W rowCode E K hKE hKU] at ht'
  obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp ht'
  exact hs i

theorem actualGeneralLastTreeRun_clean_supported {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (rowCode : ∀ b : SquareOccurrence (Shapes ts), RowFiber ts b → Fin 2 × Option (Fin 3))
    (E : Finset (SquareOccurrence (Shapes ts))) (K : Finset (Fin k))
    (hKE : initialExceptionalTreeBlocks ts p ⊆ K)
    (hKU : K ⊆ cleanUnpairedPositions ts d p h)
    (f : Quantitative.DerivationTree →₀ ℝ) (hs : ∀ i, ts i ∈ f.support) :
    ∀ P ∈ (actualGeneralLastTreeRun ts d p h W rowCode E K).compact.clean,
      P.1 ∈ f.support ∧ P.2.1 ∈ f.support := by
  intro P hP
  have hmem : (P.1,P.2.1) ∈ cleanEventTreePairs
      (actualGeneralLastTreeRun ts d p h W rowCode E K).compact.clean := by
    change (P.1,P.2.1) ∈ ((actualGeneralLastTreeRun ts d p h W rowCode E K).compact.clean.map
      (fun Q => (Q.1,Q.2.1)))
    exact List.mem_map.mpr ⟨P,hP,rfl⟩
  rw [actualGeneralLastTreeRun_clean_treePairs ts d p h W rowCode E K hKE hKU] at hmem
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
