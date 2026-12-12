import graph.core.prefix_raw_state
import graph.varying.word_tree_coverage
import graph.varying.boundary_mode
import graph.core.prefix_atomic_budget

/-!
# Prefix tree

This module collects the following parts, each in its own section:

- `prefix_tree_run`: The actual prefix-local run with tree revelation
- `prefix_tree_fuel`: Actual prefix streams are independent of excess traversal fuel
- `prefix_tree_invariants`: Actual initialized tree-run invariants
- `prefix_tree_mass`: Exact unmatched tree-word conservation in the actual run
-/

/-! ## `prefix_tree_run` -/

section

/-!
# The actual prefix-local run with tree revelation

The state carries revealed block addresses as well as decoded rows. The
addresses are inferred from the actual source and entering mate. Clean
packets contain their two tree values; ordinary events read only previously
unrevealed endpoint trees, in the fixed order of those observed addresses.
The stream stores no endpoint address. Initialization reads exceptional
block trees at the addresses already present in exceptional metadata.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

structure PrefixTreeRunResult {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) where
  compact : CompactAtomicRunResult ts d p h W
  knownBlocks : Finset (Fin k)
  trees : List Quantitative.DerivationTree

noncomputable def prefixRevealedNext {k : ℕ} (K : Finset (Fin k)) (i j : Fin k) :
    Finset (Fin k) := K ∪ {i,j}

theorem prefixRevealedNext_eq_newTreeBlocks {k : ℕ}
    (K : Finset (Fin k)) (i j : Fin k) :
    prefixRevealedNext K i j = K ∪ newTreeBlocks K i j := by
  ext a
  simp only [prefixRevealedNext,newTreeBlocks,Finset.mem_union,Finset.mem_sdiff,
    Finset.mem_insert,Finset.mem_singleton]
  tauto

noncomputable def prependPrefixTreeEvent {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (K : Finset (Fin k))
    (b : SquareOccurrence (Shapes ts)) (e : FourierSlotOccurrence (Shapes ts))
    (c : OrientedCleanEventPayload (Shapes ts e.1.1) (Shapes ts b.1) ⊕
      (Fin 2 × Option (Fin 3)))
    (r : PrefixTreeRunResult ts d p h W) : PrefixTreeRunResult ts d p h W where
  compact := prependCompactAtomicEvent ts d p h W b e c r.compact
  knownBlocks := r.knownBlocks
  trees := match c with
    | .inl _ => r.trees
    | .inr _ => treeRevealBytes ts K e.1.1 b.1 ++ r.trees

@[simp] theorem prependPrefixTreeEvent_compact {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (K : Finset (Fin k))
    (b : SquareOccurrence (Shapes ts)) (e : FourierSlotOccurrence (Shapes ts))
    (c : OrientedCleanEventPayload (Shapes ts e.1.1) (Shapes ts b.1) ⊕
      (Fin 2 × Option (Fin 3)))
    (r : PrefixTreeRunResult ts d p h W) :
    (prependPrefixTreeEvent ts d p h W K b e c r).compact =
      prependCompactAtomicEvent ts d p h W b e c r.compact := rfl

@[simp] theorem prependPrefixTreeEvent_knownBlocks {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (K : Finset (Fin k))
    (b : SquareOccurrence (Shapes ts)) (e : FourierSlotOccurrence (Shapes ts))
    (c : OrientedCleanEventPayload (Shapes ts e.1.1) (Shapes ts b.1) ⊕
      (Fin 2 × Option (Fin 3)))
    (r : PrefixTreeRunResult ts d p h W) :
    (prependPrefixTreeEvent ts d p h W K b e c r).knownBlocks = r.knownBlocks := rfl

noncomputable def prefixTreeRun {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p)
    (D : Finset (Vertex ts)) (hD : mateVertexCuts ts W = D) :
    ℕ → (S : Finset (SquareOccurrence (Shapes ts))) →
      CleanBlockAtomicState ts d p h W S → Finset (Fin k) → PrefixTreeRunResult ts d p h W
  | 0,S,hS,K => ⟨⟨S,hS,[],[],[]⟩,K,[]⟩
  | n+1,S,hS,K =>
    match hn : nextUndecodedRow ts (regularNonfirstRows ts D p) (prefixRank ts D) S with
    | none => ⟨⟨S,hS,[],[],[]⟩,K,[]⟩
    | some b =>
      let s := prefixCanonicalEnter ts D b
      let e := W.mate (rowFiberSlot ts b s)
      let T := chronologicalOnlineAtomicStep ts d p h W S b s
      let hT := prefixAtomicStep_atomic ts d p h W D hD S hS b hn
      let c := actualPrefixAtomicEventCode ts d p h hNo W D hD S hS b s hn e rfl
      prependPrefixTreeEvent ts d p h W K b e c
        (prefixTreeRun ts d p h hNo W D hD n T hT (prefixRevealedNext K e.1.1 b.1))

theorem prefixTreeRun_succ_none {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p)
    (D : Finset (Vertex ts)) (hD : mateVertexCuts ts W = D) (n : ℕ)
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : CleanBlockAtomicState ts d p h W S)
    (K : Finset (Fin k))
    (hn : nextUndecodedRow ts (regularNonfirstRows ts D p) (prefixRank ts D) S = none) :
    prefixTreeRun ts d p h hNo W D hD (n+1) S hS K = ⟨⟨S,hS,[],[],[]⟩,K,[]⟩ := by
  simp only [prefixTreeRun]
  split
  · rfl
  · rename_i b hb
    rw [hn] at hb
    contradiction

theorem prefixTreeRun_succ_some {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p)
    (D : Finset (Vertex ts)) (hD : mateVertexCuts ts W = D) (n : ℕ)
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : CleanBlockAtomicState ts d p h W S)
    (K : Finset (Fin k)) (b : SquareOccurrence (Shapes ts))
    (hn : nextUndecodedRow ts (regularNonfirstRows ts D p) (prefixRank ts D) S = some b) :
    prefixTreeRun ts d p h hNo W D hD (n+1) S hS K =
      let s := prefixCanonicalEnter ts D b
      let e := W.mate (rowFiberSlot ts b s)
      prependPrefixTreeEvent ts d p h W K b e
        (actualPrefixAtomicEventCode ts d p h hNo W D hD S hS b s hn e rfl)
        (prefixTreeRun ts d p h hNo W D hD n
          (chronologicalOnlineAtomicStep ts d p h W S b s)
          (prefixAtomicStep_atomic ts d p h W D hD S hS b hn)
          (prefixRevealedNext K e.1.1 b.1)) := by
  simp only [prefixTreeRun]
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
theorem prefixTreeRun_compact {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p)
    (D : Finset (Vertex ts)) (hD : mateVertexCuts ts W = D) (n : ℕ)
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : CleanBlockAtomicState ts d p h W S)
    (K : Finset (Fin k)) :
    (prefixTreeRun ts d p h hNo W D hD n S hS K).compact =
      prefixAtomicRun ts d p h hNo W D hD n S hS := by
  induction n generalizing S K with
  | zero => rfl
  | succ n ih =>
    cases hn : nextUndecodedRow ts (regularNonfirstRows ts D p) (prefixRank ts D) S with
    | none =>
      rw [prefixTreeRun_succ_none ts d p h hNo W D hD n S hS K hn,
        prefixAtomicRun_succ_none ts d p h hNo W D hD n S hS hn]
    | some b =>
      rw [prefixTreeRun_succ_some ts d p h hNo W D hD n S hS K b hn,
        prefixAtomicRun_succ_some ts d p h hNo W D hD n S hS b hn,
        prependPrefixTreeEvent_compact,ih]

theorem prefixTreeRun_knownBlocks_mono {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p)
    (D : Finset (Vertex ts)) (hD : mateVertexCuts ts W = D) (n : ℕ)
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : CleanBlockAtomicState ts d p h W S)
    (K : Finset (Fin k)) :
    K ⊆ (prefixTreeRun ts d p h hNo W D hD n S hS K).knownBlocks := by
  induction n generalizing S K with
  | zero => exact Finset.Subset.rfl
  | succ n ih =>
    cases hn : nextUndecodedRow ts (regularNonfirstRows ts D p) (prefixRank ts D) S with
    | none =>
      rw [prefixTreeRun_succ_none ts d p h hNo W D hD n S hS K hn]
    | some b =>
      rw [prefixTreeRun_succ_some ts d p h hNo W D hD n S hS K b hn,
        prependPrefixTreeEvent_knownBlocks]
      exact Finset.subset_union_left.trans (ih _ _ _)

noncomputable def initialPrefixTreeBytes {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts)) :
    List Quantitative.DerivationTree :=
  ((initialExceptionalTreeBlocks ts p).sort (· ≤ ·)).map ts

noncomputable def actualPrefixTreeRun {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p) : PrefixTreeRunResult ts d p h W :=
  let r := prefixTreeRun ts d p h hNo W (mateVertexCuts ts W) rfl
    (regularNonfirstRows ts (mateVertexCuts ts W) p).card ∅
    (cleanBlockAtomicState_empty ts d p h W) (initialExceptionalTreeBlocks ts p)
  { r with trees := initialPrefixTreeBytes ts p ++ r.trees }

theorem actualPrefixTreeRun_compact {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p) :
    (actualPrefixTreeRun ts d p h hNo W).compact = actualPrefixAtomicRun ts d p h hNo W :=
  prefixTreeRun_compact ts d p h hNo W (mateVertexCuts ts W) rfl _ ∅ _ _

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `prefix_tree_fuel` -/

section

/-!
# Actual prefix streams are independent of excess traversal fuel

After all eligible source rows are decoded, the next-row test is none and
no further packet or symbol is emitted. Hence any two sufficient fuel
bounds produce the identical complete result, including decoded state,
revealed dictionary and all four streams. No stopping-time label is stored.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

theorem prefixTreeRun_add_fuel {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p)
    (D : Finset (Vertex ts)) (hD : mateVertexCuts ts W = D) (n extra : ℕ)
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : CleanBlockAtomicState ts d p h W S)
    (K : Finset (Fin k)) (hfuel : (regularNonfirstRows ts D p \ S).card ≤ n) :
    prefixTreeRun ts d p h hNo W D hD (n+extra) S hS K =
      prefixTreeRun ts d p h hNo W D hD n S hS K := by
  let A := regularNonfirstRows ts D p
  change (A \ S).card ≤ n at hfuel
  induction n generalizing S K with
  | zero =>
    have he : A \ S = ∅ := Finset.card_eq_zero.mp (by omega)
    have hn : nextUndecodedRow ts A (prefixRank ts D) S = none :=
      (nextUndecodedRow_none_iff ts A S (prefixRank ts D)).mpr
        (Finset.sdiff_eq_empty_iff_subset.mp he)
    cases extra with
    | zero => rfl
    | succ e =>
      rw [zero_add,prefixTreeRun_succ_none ts d p h hNo W D hD e S hS K hn]
      rfl
  | succ n ih =>
    have hindex : n+1+extra = (n+extra)+1 := by omega
    rw [hindex]
    cases hn : nextUndecodedRow ts A (prefixRank ts D) S with
    | none =>
      rw [prefixTreeRun_succ_none ts d p h hNo W D hD (n+extra) S hS K hn,
        prefixTreeRun_succ_none ts d p h hNo W D hD n S hS K hn]
    | some b =>
      obtain ⟨hbA,hbS⟩ := Finset.mem_sdiff.mp
        (nextUndecodedRow_spec ts A (prefixRank ts D) S b hn).1
      have hs := chronological_online_atomic_step_spec ts d p h W D hD (prefixRank ts D)
        (prefix_atomic_priority ts D p) S hS b (prefixCanonicalEnter ts D b) hn
      let T := chronologicalOnlineAtomicStep ts d p h W S b (prefixCanonicalEnter ts D b)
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
      rw [prefixTreeRun_succ_some ts d p h hNo W D hD (n+extra) S hS K b hn,
        prefixTreeRun_succ_some ts d p h hNo W D hD n S hS K b hn]
      let s := prefixCanonicalEnter ts D b
      let e := W.mate (rowFiberSlot ts b s)
      have hr := ih T (prefixAtomicStep_atomic ts d p h W D hD S hS b hn)
        (prefixRevealedNext K e.1.1 b.1) hnfuel
      exact congrArg (fun r : PrefixTreeRunResult ts d p h W =>
        prependPrefixTreeEvent ts d p h W K b e
          (actualPrefixAtomicEventCode ts d p h hNo W D hD S hS b s hn e rfl) r) hr

/-- Common sufficient fuel may be used to compare different input words;
the actual stream carries no fuel value or terminal-position certificate. -/
theorem prefixTreeRun_eq_of_sufficient_fuel {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p)
    (D : Finset (Vertex ts)) (hD : mateVertexCuts ts W = D) (n m : ℕ)
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : CleanBlockAtomicState ts d p h W S)
    (K : Finset (Fin k))
    (hn : (regularNonfirstRows ts D p \ S).card ≤ n)
    (hm : (regularNonfirstRows ts D p \ S).card ≤ m) :
    prefixTreeRun ts d p h hNo W D hD n S hS K =
      prefixTreeRun ts d p h hNo W D hD m S hS K := by
  let r := (regularNonfirstRows ts D p \ S).card
  have hnr := prefixTreeRun_add_fuel ts d p h hNo W D hD r (n-r) S hS K (le_refl r)
  have hmr := prefixTreeRun_add_fuel ts d p h hNo W D hD r (m-r) S hS K (le_refl r)
  have hin : r + (n-r) = n := Nat.add_sub_of_le hn
  have him : r + (m-r) = m := Nat.add_sub_of_le hm
  rw [hin] at hnr
  rw [him] at hmr
  exact hnr.trans hmr.symm

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `prefix_tree_invariants` -/

section

/-!
# Actual initialized tree-run invariants

Revealed clean blocks are completely decoded. Ordinary reads reveal only
unmatched blocks. Every decoded row is regular and has its tree revealed;
initial exceptional blocks remain revealed. The initialized finite actual
run therefore finishes with the whole input dictionary, without a supplied
chronological state invariant or a supplied word reconstruction property.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

def KnownCleanSaturated {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (K : Finset (Fin k)) (S : Finset (SquareOccurrence (Shapes ts))) : Prop :=
  ∀ i ∈ K, i ∈ cleanGoodFirstPositions ts p ∪ cleanLastPositions ts d p h →
    ∀ b : SquareOccurrence (Shapes ts), b.1 = i → b ∈ S

/-- Both endpoints of an actual ordinary step are unmatched, whereas a
clean step decodes precisely the complete clean pair it reveals. -/
theorem prefixAtomicStep_tree_invariants {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (D : Finset (Vertex ts)) (hD : mateVertexCuts ts W = D)
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : CleanBlockAtomicState ts d p h W S)
    (K : Finset (Fin k))
    (hreg : ∀ a ∈ S, RegularSquare ts p a) (hknown : ∀ a ∈ S, a.1 ∈ K)
    (hsat : KnownCleanSaturated ts d p h K S)
    (b : SquareOccurrence (Shapes ts))
    (hn : nextUndecodedRow ts (regularNonfirstRows ts D p) (prefixRank ts D) S = some b) :
    let s := prefixCanonicalEnter ts D b
    let e := W.mate (rowFiberSlot ts b s)
    let T := chronologicalOnlineAtomicStep ts d p h W S b s
    let L := prefixRevealedNext K e.1.1 b.1
    (∀ a ∈ T, RegularSquare ts p a) ∧ (∀ a ∈ T, a.1 ∈ L) ∧
      KnownCleanSaturated ts d p h L T := by
  dsimp only
  let s := prefixCanonicalEnter ts D b
  let e := W.mate (rowFiberSlot ts b s)
  let T := chronologicalOnlineAtomicStep ts d p h W S b s
  let L := prefixRevealedNext K e.1.1 b.1
  change (∀ a ∈ T, RegularSquare ts p a) ∧ (∀ a ∈ T, a.1 ∈ L) ∧
    KnownCleanSaturated ts d p h L T
  have hs := chronological_online_atomic_step_spec ts d p h W D hD (prefixRank ts D)
    (prefix_atomic_priority ts D p) S hS b s hn
  have hbA := (Finset.mem_sdiff.mp
    (nextUndecodedRow_spec ts (regularNonfirstRows ts D p) (prefixRank ts D) S b hn).1).1
  have hb := regularNonfirstRows_regular_of_cut ts D p W hD b hbA
  have hmate : (squareMate ts W b).1 = e.1.1 := by
    have hh := mate_slotSquare ts W (rowFiberSlot ts b s) (by
      simpa only [slotSquare_rowFiberSlot] using hb)
    rw [slotSquare_rowFiberSlot] at hh
    change (squareMate ts W b).1 = (slotSquare ts (W.mate (rowFiberSlot ts b s))).1
    exact (congrArg Sigma.fst hh).symm
  have hK : K ⊆ L := Finset.subset_union_left
  obtain ⟨i,r,t,he,hcases⟩ := hs.2.2.2
  have hei : e.1.1 = i := congrArg
    (fun z : FourierSlotOccurrence (Shapes ts) => z.1.1) he
  rcases hcases with hc | hu
  · have hclean := hc.2.1
    have hreceiver := hc.2.2.1
    have hT : T = S ∪ cleanPairRowSupport ts i b.1 := by
      change chronologicalOnlineAtomicStep ts d p h W S b s = _
      rw [hc.2.2.2]
      simp only [advanceCleanBlock,hreceiver]
    have hnew (a : SquareOccurrence (Shapes ts))
        (ha : a ∈ cleanPairRowSupport ts i b.1) :
        RegularSquare ts p a ∧ a.1 ∈ L := by
      rcases (mem_cleanPairRowSupport ts i b.1 a).mp ha with ha | ha
      · refine ⟨clean_endpoint_row_regular ts d p h W a
          (Finset.mem_union_left _ (ha.symm ▸ hclean)),?_⟩
        apply Finset.mem_union_right
        apply Finset.mem_insert.mpr
        exact Or.inl (ha.trans hei.symm)
      · have hlast : a.1 ∈ cleanLastPositions ts d p h :=
          Finset.mem_image.mpr ⟨i,hclean,hreceiver.trans ha.symm⟩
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
        apply (mem_cleanPairRowSupport ts i b.1 a).mpr
        rcases Finset.mem_insert.mp hj with hj | hj
        · exact Or.inl (haj.trans (hj.trans hei))
        · exact Or.inr (haj.trans (Finset.mem_singleton.mp hj))
  · have hT : T = advancePair ts W S b := hu.2.2
    have hbU := hu.2.1
    have heU : e.1.1 ∈ cleanUnpairedPositions ts d p h :=
      (mate_cleanUnpairedPositions_iff ts d p h W (rowFiberSlot ts b s)).mpr hbU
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
          · exact hj.symm ▸ heU
          · exact (Finset.mem_singleton.mp hj).symm ▸ hbU
        exact False.elim ((Finset.mem_sdiff.mp hjU).2 hjclean)

theorem prefixTreeRun_tree_invariants {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p)
    (D : Finset (Vertex ts)) (hD : mateVertexCuts ts W = D) (n : ℕ)
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : CleanBlockAtomicState ts d p h W S)
    (K : Finset (Fin k))
    (hreg : ∀ a ∈ S, RegularSquare ts p a) (hknown : ∀ a ∈ S, a.1 ∈ K)
    (hsat : KnownCleanSaturated ts d p h K S) :
    let R := prefixTreeRun ts d p h hNo W D hD n S hS K
    (∀ a ∈ R.compact.known, RegularSquare ts p a) ∧
      (∀ a ∈ R.compact.known, a.1 ∈ R.knownBlocks) ∧
      KnownCleanSaturated ts d p h R.knownBlocks R.compact.known := by
  induction n generalizing S K with
  | zero => exact ⟨hreg,hknown,hsat⟩
  | succ n ih =>
    cases hn : nextUndecodedRow ts (regularNonfirstRows ts D p) (prefixRank ts D) S with
    | none =>
      rw [prefixTreeRun_succ_none ts d p h hNo W D hD n S hS K hn]
      exact ⟨hreg,hknown,hsat⟩
    | some b =>
      have ht := prefixAtomicStep_tree_invariants ts d p h W D hD S hS K hreg hknown hsat b hn
      rw [prefixTreeRun_succ_some ts d p h hNo W D hD n S hS K b hn]
      simp only [prependPrefixTreeEvent_compact,prependCompactAtomicEvent_known,
        prependPrefixTreeEvent_knownBlocks]
      exact ih _ _ _ ht.1 ht.2.1 ht.2.2

theorem initialExceptionalTreeBlocks_knownCleanSaturated {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) :
    KnownCleanSaturated ts d p h (initialExceptionalTreeBlocks ts p) ∅ := by
  intro i hi hc
  exact False.elim ((Finset.mem_sdiff.mp
    (initialExceptionalTreeBlocks_subset_unpaired ts d p h W hi)).2 hc)

theorem actualPrefixTreeRun_tree_invariants {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p) :
    let R := actualPrefixTreeRun ts d p h hNo W
    (∀ a ∈ R.compact.known, RegularSquare ts p a) ∧
      (∀ a ∈ R.compact.known, a.1 ∈ R.knownBlocks) ∧
      KnownCleanSaturated ts d p h R.knownBlocks R.compact.known := by
  exact prefixTreeRun_tree_invariants ts d p h hNo W (mateVertexCuts ts W) rfl _ ∅
    (cleanBlockAtomicState_empty ts d p h W) _
    (by intro a ha; exact False.elim (Finset.notMem_empty a ha))
    (by intro a ha; exact False.elim (Finset.notMem_empty a ha))
    (initialExceptionalTreeBlocks_knownCleanSaturated ts d p h W)

theorem actualPrefixTreeRun_all_trees {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p) :
    (actualPrefixTreeRun ts d p h hNo W).knownBlocks = Finset.univ := by
  have hstate := actualPrefixTreeRun_tree_invariants ts d p h hNo W
  have hcover := actualPrefixAtomicRun_covers_regularRows ts d p h hNo W
  rw [← actualPrefixTreeRun_compact] at hcover
  have hinit := prefixTreeRun_knownBlocks_mono ts d p h hNo W (mateVertexCuts ts W) rfl
    (regularNonfirstRows ts (mateVertexCuts ts W) p).card ∅
    (cleanBlockAtomicState_empty ts d p h W) (initialExceptionalTreeBlocks ts p)
  apply all_blocks_revealed_of_nonfirst_regular_endpoints ts W _ hinit
  intro b _ hb
  have hbD : b ∈ regularRowsOfCut ts (mateVertexCuts ts W) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,(square_not_mem_mateVertexCuts_iff ts W b).mpr hb⟩
  have hbK := hcover hbD
  exact ⟨hstate.2.1 b hbK,hstate.2.1 _
    ((actualPrefixTreeRun ts d p h hNo W).compact.atomic.1 b hbK)⟩

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `prefix_tree_mass` -/

section

/-!
# Exact unmatched tree-word conservation in the actual run

Every ordinary tree value is read once, at its computed first-touch
address. Clean events reveal only clean endpoints. Thus the initialized
ordinary tree stream is exactly the multiset of the actual unmatched
coefficient trees, including the initial exceptional reads. In particular
its exact cost, rather than a global cutoff, budgets primary padding.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

def revealedTreeBag {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    (K : Finset (Fin k)) : Multiset Quantitative.DerivationTree := K.val.map ts

theorem revealedTreeBag_union {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (K L : Finset (Fin k)) (h : Disjoint K L) :
    revealedTreeBag ts (K ∪ L) = revealedTreeBag ts K + revealedTreeBag ts L := by
  rw [← Finset.disjUnion_eq_union K L h]
  exact Multiset.map_add _ _ _

theorem treeRevealBytes_bag {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (K : Finset (Fin k)) (i j : Fin k) :
    (treeRevealBytes ts K i j : Multiset Quantitative.DerivationTree) =
      revealedTreeBag ts (newTreeBlocks K i j) := by
  simp only [treeRevealBytes,treeRevealAddresses,← Multiset.map_coe,Finset.sort_eq,revealedTreeBag]

theorem initialPrefixTreeBytes_bag {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts)) :
    (initialPrefixTreeBytes ts p : Multiset Quantitative.DerivationTree) =
      revealedTreeBag ts (initialExceptionalTreeBlocks ts p) := by
  simp only [initialPrefixTreeBytes,← Multiset.map_coe,Finset.sort_eq,revealedTreeBag]

theorem prefixTreeRun_treeBag_balance {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p)
    (D : Finset (Vertex ts)) (hD : mateVertexCuts ts W = D) (n : ℕ)
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : CleanBlockAtomicState ts d p h W S)
    (K : Finset (Fin k)) :
    let R := prefixTreeRun ts d p h hNo W D hD n S hS K
    (R.trees : Multiset Quantitative.DerivationTree) +
        revealedTreeBag ts (cleanUnpairedPositions ts d p h ∩ K) =
      revealedTreeBag ts (cleanUnpairedPositions ts d p h ∩ R.knownBlocks) := by
  let U := cleanUnpairedPositions ts d p h
  induction n generalizing S K with
  | zero => exact zero_add _
  | succ n ih =>
    cases hn : nextUndecodedRow ts (regularNonfirstRows ts D p) (prefixRank ts D) S with
    | none =>
      rw [prefixTreeRun_succ_none ts d p h hNo W D hD n S hS K hn]
      exact zero_add _
    | some b =>
      let s := prefixCanonicalEnter ts D b
      let e := W.mate (rowFiberSlot ts b s)
      let T := chronologicalOnlineAtomicStep ts d p h W S b s
      let hT := prefixAtomicStep_atomic ts d p h W D hD S hS b hn
      let L := prefixRevealedNext K e.1.1 b.1
      let r := prefixTreeRun ts d p h hNo W D hD n T hT L
      have ht := ih T hT L
      change (r.trees : Multiset Quantitative.DerivationTree) +
        revealedTreeBag ts (U ∩ L) = revealedTreeBag ts (U ∩ r.knownBlocks) at ht
      rw [prefixTreeRun_succ_some ts d p h hNo W D hD n S hS K b hn]
      change (((match actualPrefixAtomicEventCode ts d p h hNo W D hD S hS b s hn e rfl with
        | .inl _ => r.trees
        | .inr _ => treeRevealBytes ts K e.1.1 b.1 ++ r.trees) :
          List Quantitative.DerivationTree) :
          Multiset Quantitative.DerivationTree) + revealedTreeBag ts (U ∩ K) =
            revealedTreeBag ts (U ∩ r.knownBlocks)
      unfold actualPrefixAtomicEventCode
      split_ifs with hm
      · have hc := prefix_online_clean_source_receiver ts d p h W D hD S hS b s hn e rfl hm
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
      · have hbU := prefix_ordinary_source_unpaired ts d p h W D hD S hS b hn hm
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
theorem actualPrefixTreeRun_trees_bag {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p) :
    ((actualPrefixTreeRun ts d p h hNo W).trees : Multiset Quantitative.DerivationTree) =
      revealedTreeBag ts (cleanUnpairedPositions ts d p h) := by
  let K := initialExceptionalTreeBlocks ts p
  let r := prefixTreeRun ts d p h hNo W (mateVertexCuts ts W) rfl
    (regularNonfirstRows ts (mateVertexCuts ts W) p).card ∅
    (cleanBlockAtomicState_empty ts d p h W) K
  have hh := prefixTreeRun_treeBag_balance ts d p h hNo W (mateVertexCuts ts W) rfl
    (regularNonfirstRows ts (mateVertexCuts ts W) p).card ∅
    (cleanBlockAtomicState_empty ts d p h W) K
  have hK : cleanUnpairedPositions ts d p h ∩ K = K :=
    Finset.inter_eq_right.mpr (initialExceptionalTreeBlocks_subset_unpaired ts d p h W)
  have hf : r.knownBlocks = Finset.univ := actualPrefixTreeRun_all_trees ts d p h hNo W
  change (r.trees : Multiset Quantitative.DerivationTree) +
    revealedTreeBag ts (cleanUnpairedPositions ts d p h ∩ K) =
      revealedTreeBag ts (cleanUnpairedPositions ts d p h ∩ r.knownBlocks) at hh
  rw [hK,hf,Finset.inter_univ] at hh
  change (initialPrefixTreeBytes ts p ++ r.trees : Multiset Quantitative.DerivationTree) = _
  rw [← Multiset.coe_add,initialPrefixTreeBytes_bag]
  exact (add_comm _ _).trans hh

theorem actualPrefixTreeRun_trees_length {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p) :
    (actualPrefixTreeRun ts d p h hNo W).trees.length =
      (cleanUnpairedPositions ts d p h).card := by
  have hh := congrArg Multiset.card (actualPrefixTreeRun_trees_bag ts d p h hNo W)
  simpa only [Multiset.coe_card,revealedTreeBag,Multiset.card_map,Finset.card_val] using hh

theorem actualPrefixTreeRun_trees_cost {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p) :
    ((actualPrefixTreeRun ts d p h hNo W).trees.map Quantitative.DerivationTree.cost).sum =
      ∑ i ∈ cleanUnpairedPositions ts d p h, (ts i).cost := by
  have hh := congrArg (fun B : Multiset Quantitative.DerivationTree =>
    (B.map Quantitative.DerivationTree.cost).sum) (actualPrefixTreeRun_trees_bag ts d p h hNo W)
  simpa only [revealedTreeBag,Multiset.map_coe,Multiset.sum_coe,Multiset.map_map,
    Function.comp_def,← Finset.sum_eq_multiset_sum] using hh

/-- Padding is budgeted by the emitted unmatched word's EXACT cost. -/
theorem actualPrefixTreeRun_primary_cost_le {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p) :
    2 * (actualPrefixTreeRun ts d p h hNo W).compact.primary.length ≤
      ((actualPrefixTreeRun ts d p h hNo W).trees.map Quantitative.DerivationTree.cost).sum := by
  rw [actualPrefixTreeRun_compact,actualPrefixTreeRun_trees_cost]
  exact actualPrefixAtomicRun_primary_cost_le ts d p h hNo W

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
