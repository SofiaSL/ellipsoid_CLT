import graph.chronological.compact_atomic_run
import graph.clean.unpaired_cost
import Mathlib.Data.Finset.Sort

/-!
# Compact atomic budget

This module collects the following parts, each in its own section:

- `tree_reveal`: Actual tree placement at a chronological first touch
- `compact_atomic_budget`: Actual ordinary-read and sparse secondary budgets
-/

/-! ## `tree_reveal` -/

section

/-!
# Actual tree placement at a chronological first touch

An ordinary actual slot and its mate belong to the same clean-unpaired
part of the coefficient partition. The only trees read at that touch are
those at its two observed block addresses which were not previously known.
The addresses are computed from the entering image and carry no extra
placement labels. A literal parser consumes these tree values and extends
a partial tree dictionary, even when the two compared input words differ.
A clean packet instead contains both actual trees and one joint payload.

This is the local tree-reveal interface. Equality of incoming raw block
addresses must be supplied by the prefix-local physical exploration; no
global varying-word decoder or weighted count is asserted here.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

/-- Clean endpoints form a union of actual whole mate-stable block pairs. -/
theorem mate_clean_endpoints_iff {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (a : FourierSlotOccurrence (Shapes ts)) :
    (W.mate a).1.1 ∈ cleanGoodFirstPositions ts p ∪ cleanLastPositions ts d p h ↔
      a.1.1 ∈ cleanGoodFirstPositions ts p ∪ cleanLastPositions ts d p h := by
  have forward (b : FourierSlotOccurrence (Shapes ts))
      (hb : b.1.1 ∈ cleanGoodFirstPositions ts p ∪ cleanLastPositions ts d p h) :
      (W.mate b).1.1 ∈ cleanGoodFirstPositions ts p ∪ cleanLastPositions ts d p h := by
    rcases Finset.mem_union.mp hb with hb | hb
    · have hm := (cleanGoodPair_mate_opposite_block ts d p h W b.1.1 hb).1 b rfl
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b.1.1,hb,hm.symm⟩)
    · obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hb
      have hm := (cleanGoodPair_mate_opposite_block ts d p h W i hi).2 b he.symm
      exact Finset.mem_union_left _ (hm.symm ▸ hi)
  constructor
  · intro ha
    have hh := forward (W.mate a) ha
    simpa only [W.mate_involutive a] using hh
  · exact forward a

/-- Every actual mate stays in the clean-unpaired coefficient part whenever
its source is there. This applies to F targets, later non-F targets, and
exceptional slots as well as ordinary regular rows. -/
theorem mate_cleanUnpairedPositions_iff {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (a : FourierSlotOccurrence (Shapes ts)) :
    (W.mate a).1.1 ∈ cleanUnpairedPositions ts d p h ↔
      a.1.1 ∈ cleanUnpairedPositions ts d p h := by
  simpa only [cleanUnpairedPositions,Finset.mem_sdiff,Finset.mem_univ,true_and] using
    not_congr (mate_clean_endpoints_iff ts d p h W a)

/-- Failed actual online mode tests therefore read only trees whose
coefficients are in the bounded unmatched word, on BOTH sides of the row. -/
theorem ordinary_touch_both_blocks_unpaired {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (S : Finset (SquareOccurrence (Shapes ts)))
    (hS : CleanBlockAtomicState ts d p h W S)
    (b : SquareOccurrence (Shapes ts)) (s : RowFiber ts b) (hb : b ∉ S)
    (hn : ¬FirstBlockStep p b.1)
    (hprior : ∀ a : SquareOccurrence (Shapes ts), a.1 < b.1 →
      ¬FirstBlockStep p a.1 → RegularSquare ts p a → a ∈ S)
    (i : Fin k) (r : Fin (Shapes ts i).squares) (t : RowFiber ts ⟨i,r⟩)
    (hm : W.mate (rowFiberSlot ts b s) = rowFiberSlot ts ⟨i,r⟩ t)
    (hmode : ¬ChronologicalCleanBlockMode ts p S i b.1) :
    b.1 ∈ cleanUnpairedPositions ts d p h ∧ i ∈ cleanUnpairedPositions ts d p h := by
  have hu := (chronological_nonfirst_unpaired_iff_mode_failure ts d p h W S hS
    b s hb hn hprior i r t hm).mpr hmode
  refine ⟨hu,?_⟩
  have ht := (mate_cleanUnpairedPositions_iff ts d p h W (rowFiberSlot ts b s)).mpr hu
  have hblock : (W.mate (rowFiberSlot ts b s)).1.1 = i :=
    congrArg (fun a : FourierSlotOccurrence (Shapes ts) => a.1.1) hm
  exact hblock ▸ ht

noncomputable def newTreeBlocks {k : ℕ} (K : Finset (Fin k)) (i j : Fin k) :
    Finset (Fin k) := {i,j} \ K

noncomputable def treeRevealAddresses {k : ℕ} (K : Finset (Fin k)) (i j : Fin k) :
    List (Fin k) := (newTreeBlocks K i j).sort (· ≤ ·)

noncomputable def treeRevealBytes {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    (K : Finset (Fin k)) (i j : Fin k) : List Quantitative.DerivationTree :=
  (treeRevealAddresses K i j).map ts

theorem newTreeBlocks_disjoint_known {k : ℕ} (K : Finset (Fin k)) (i j : Fin k) :
    Disjoint (newTreeBlocks K i j) K := by
  apply Finset.disjoint_left.mpr
  intro b hb hK
  exact (Finset.mem_sdiff.mp hb).2 hK

theorem treeRevealBytes_length {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    (K : Finset (Fin k)) (i j : Fin k) :
    (treeRevealBytes ts K i j).length = (newTreeBlocks K i j).card := by
  simp only [treeRevealBytes,List.length_map,treeRevealAddresses,Finset.length_sort]

noncomputable def knownTrees {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    (K : Finset (Fin k)) : Fin k → Option Quantitative.DerivationTree :=
  fun i => if i ∈ K then some (ts i) else none

/-- The parser reads one tree per COMPUTED first-touch address. It never
reads a block address from the tree-byte stream. -/
def readTreeAddresses {k : ℕ} : List (Fin k) → List Quantitative.DerivationTree →
    (Fin k → Option Quantitative.DerivationTree) →
    Option ((Fin k → Option Quantitative.DerivationTree) × List Quantitative.DerivationTree)
  | [],bytes,known => some (known,bytes)
  | _ :: _,[],_ => none
  | i :: is,t :: bytes,known =>
      readTreeAddresses is bytes (Function.update known i (some t))

private theorem knownTrees_insert {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    (K : Finset (Fin k)) (i : Fin k) :
    Function.update (knownTrees ts K) i (some (ts i)) = knownTrees ts (insert i K) := by
  funext j
  by_cases hji : j = i
  · subst j
    simp [Function.update,knownTrees]
  · simp only [Function.update_of_ne hji,knownTrees,Finset.mem_insert,hji,false_or]

/-- Literal parser correctness, with an arbitrary remaining byte suffix.
No source-tree geometry or reconstruction assumption enters this proof. -/
theorem readTreeAddresses_actual {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    (addresses : List (Fin k)) (K : Finset (Fin k)) (rest : List Quantitative.DerivationTree) :
    readTreeAddresses addresses (addresses.map ts ++ rest) (knownTrees ts K) =
      some (knownTrees ts (K ∪ addresses.toFinset),rest) := by
  induction addresses generalizing K with
  | nil => simp only [List.map_nil,List.nil_append,readTreeAddresses,List.toFinset_nil,
      Finset.union_empty]
  | cons i is ih =>
    simp only [List.map_cons,List.cons_append,readTreeAddresses,knownTrees_insert]
    rw [ih]
    have hset : insert i K ∪ is.toFinset = K ∪ (i :: is).toFinset := by
      ext j
      simp only [Finset.mem_union,Finset.mem_insert,List.toFinset_cons]
      tauto
    rw [hset]

/-- Equal tree bytes at equal observed addresses recover the new partial
tree dictionaries for genuinely different input words. -/
theorem treeRevealBytes_faithful {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree) (K : Finset (Fin k)) (i j : Fin k)
    (hknown : knownTrees ts K = knownTrees us K)
    (hbytes : treeRevealBytes ts K i j = treeRevealBytes us K i j) :
    knownTrees ts (K ∪ newTreeBlocks K i j) = knownTrees us (K ∪ newTreeBlocks K i j) := by
  have hp := readTreeAddresses_actual ts (treeRevealAddresses K i j) K []
  have hq := readTreeAddresses_actual us (treeRevealAddresses K i j) K []
  have hadd : (treeRevealAddresses K i j).toFinset = newTreeBlocks K i j :=
    Finset.sort_toFinset _ _
  rw [hadd] at hp hq
  change readTreeAddresses (treeRevealAddresses K i j) (treeRevealBytes ts K i j ++ [])
      (knownTrees ts K) = _ at hp
  change readTreeAddresses (treeRevealAddresses K i j) (treeRevealBytes us K i j ++ [])
      (knownTrees us K) = _ at hq
  rw [hbytes,hknown,hq] at hp
  have hh := congrArg Prod.fst (Option.some.inj hp)
  exact hh.symm

/-- New addresses are already observed endpoints, and each is read once. -/
theorem newTreeBlocks_subset_unpaired {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (K : Finset (Fin k))
    (a : FourierSlotOccurrence (Shapes ts)) (ha : a.1.1 ∈ cleanUnpairedPositions ts d p h) :
    newTreeBlocks K a.1.1 (W.mate a).1.1 ⊆ cleanUnpairedPositions ts d p h := by
  intro i hi
  have hi' := (Finset.mem_sdiff.mp hi).1
  rcases Finset.mem_insert.mp hi' with rfl | hi'
  · exact ha
  · have he : i = (W.mate a).1.1 := Finset.mem_singleton.mp hi'
    rw [he]
    exact (mate_cleanUnpairedPositions_iff ts d p h W a).mpr ha

/-- The tree dictionary's unmatched part stays within the ACTUAL bounded
coefficient-position set when an ordinary event reveals an unknown partner. -/
theorem ordinary_reveal_preserves_unpaired {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (K : Finset (Fin k))
    (hK : K ⊆ cleanUnpairedPositions ts d p h)
    (a : FourierSlotOccurrence (Shapes ts)) (ha : a.1.1 ∈ cleanUnpairedPositions ts d p h) :
    K ∪ newTreeBlocks K a.1.1 (W.mate a).1.1 ⊆ cleanUnpairedPositions ts d p h :=
  Finset.union_subset hK (newTreeBlocks_subset_unpaired ts d p h W K a ha)

/-- Any accumulated ordinary reveals inherit the existing TOTAL cost cap;
there is no separate cost for when an F tree is first touched. -/
theorem revealed_unpaired_cost_le {k T : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hsize : ∀ i, (ts i).cost ≤ T) (K : Finset (Fin k))
    (hK : K ⊆ cleanUnpairedPositions ts d p h) :
    ((∑ i ∈ K, (ts i).cost : ℕ) : ℤ) ≤ 28 * (T : ℤ) * dimensionDeficit ts p := by
  have hs : (∑ i ∈ K, (ts i).cost) ≤ ∑ i ∈ cleanUnpairedPositions ts d p h, (ts i).cost :=
    Finset.sum_le_sum_of_subset_of_nonneg hK (fun _ _ _ => Nat.zero_le _)
  exact (show ((∑ i ∈ K, (ts i).cost : ℕ) : ℤ) ≤
      ((∑ i ∈ cleanUnpairedPositions ts d p h, (ts i).cost : ℕ) : ℤ) by exact_mod_cast hs).trans
    (cleanUnpairedPositions_cost_le_twenty_eight_deficit ts d p h hsize)

abbrev VaryingCleanTreePacket :=
  Σ t : Quantitative.DerivationTree, Σ u : Quantitative.DerivationTree,
    OrientedCleanEventPayload (Cactus.encode t).toShape (Cactus.encode u).toShape

def writeCleanTreePacket {k : ℕ} (known : Fin k → Option Quantitative.DerivationTree)
    (i j : Fin k) (P : VaryingCleanTreePacket) : Fin k → Option Quantitative.DerivationTree :=
  Function.update (Function.update known i (some P.1)) j (some P.2.1)

theorem writeCleanTreePacket_actual {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (K : Finset (Fin k)) (i j : Fin k)
    (P : OrientedCleanEventPayload (Cactus.encode (ts i)).toShape (Cactus.encode (ts j)).toShape) :
    writeCleanTreePacket (knownTrees ts K) i j ⟨ts i,ts j,P⟩ =
      knownTrees ts (insert j (insert i K)) := by
  change Function.update (Function.update (knownTrees ts K) i (some (ts i))) j
    (some (ts j)) = _
  rw [knownTrees_insert,knownTrees_insert]

/-- A clean first visit reads one joint packet, including both trees. Its
payload alphabet can be summed with their two coefficients as covariance. -/
noncomputable def actualCleanTreePacket {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (i j : Fin k)
    (hi : i ∈ cleanGoodFirstPositions ts p) (hj : firstReuseReceiver ts d p h i = j) :
    VaryingCleanTreePacket :=
  ⟨ts i,ts j,actualCleanEventPayload ts d p h W i j hi hj⟩

/-- Equality of joint clean packets recovers both input tree values before
the dependent payload is interpreted. No common input word is required. -/
theorem actualCleanTreePacket_trees_eq {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (q : TraceOverlapPattern (Shapes us))
    (hp : overlapMoment d p ≠ 0) (hq : overlapMoment d q ≠ 0)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q) (i j : Fin k)
    (hi : i ∈ cleanGoodFirstPositions ts p) (hi' : i ∈ cleanGoodFirstPositions us q)
    (hj : firstReuseReceiver ts d p hp i = j) (hj' : firstReuseReceiver us d q hq i = j)
    (hbytes : actualCleanTreePacket ts d p hp W i j hi hj =
      actualCleanTreePacket us d q hq V i j hi' hj') :
    ts i = us i ∧ ts j = us j := by
  exact ⟨congrArg Sigma.fst hbytes,congrArg (fun P : VaryingCleanTreePacket => P.2.1) hbytes⟩

theorem actualCleanTreePacket_faithful {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (q : TraceOverlapPattern (Shapes us))
    (hp : overlapMoment d p ≠ 0) (hq : overlapMoment d q ≠ 0)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q) (i j : Fin k)
    (hi : i ∈ cleanGoodFirstPositions ts p) (hi' : i ∈ cleanGoodFirstPositions us q)
    (hj : firstReuseReceiver ts d p hp i = j) (hj' : firstReuseReceiver us d q hq i = j)
    (K : Finset (Fin k)) (hknown : knownTrees ts K = knownTrees us K)
    (hbytes : actualCleanTreePacket ts d p hp W i j hi hj =
      actualCleanTreePacket us d q hq V i j hi' hj') :
    knownTrees ts (insert j (insert i K)) = knownTrees us (insert j (insert i K)) := by
  calc
    _ = writeCleanTreePacket (knownTrees ts K) i j
        (actualCleanTreePacket ts d p hp W i j hi hj) :=
      (writeCleanTreePacket_actual ts K i j (actualCleanEventPayload ts d p hp W i j hi hj)).symm
    _ = writeCleanTreePacket (knownTrees us K) i j
        (actualCleanTreePacket us d q hq V i j hi' hj') := by rw [hknown,hbytes]
    _ = _ := writeCleanTreePacket_actual us K i j (actualCleanEventPayload us d q hq V i j hi' hj')

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `compact_atomic_budget` -/

section

/-!
# Actual ordinary-read and sparse secondary budgets

Ordinary reads add two previously unknown rows in the actual clean-unpaired
coefficient part. Clean events add no primary symbol and never invalidate
this charge. Secondary symbols are charged injectively to actual source
bad-owner rows. No separate list of bad-read times is stored.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

noncomputable def cleanUnpairedRows {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0) :
    Finset (SquareOccurrence (Shapes ts)) :=
  Finset.univ.filter (fun b => b.1 ∈ cleanUnpairedPositions ts d p h)

theorem cleanUnpairedRows_pairClosed {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) : PairClosed ts W (cleanUnpairedRows ts d p h) := by
  intro b hb
  have hu := (Finset.mem_filter.mp hb).2
  have hseed : (squareSeed ts b).1.1 = b.1 :=
    congrArg Sigma.fst (slotSquare_squareSeed ts b)
  have hm := (mate_cleanUnpairedPositions_iff ts d p h W (squareSeed ts b)).mpr
    (by simpa only [hseed] using hu)
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_univ _,hm⟩

theorem cleanUnpairedRows_card {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0) :
    (cleanUnpairedRows ts d p h).card =
      ∑ i ∈ cleanUnpairedPositions ts d p h, (ts i).cost := by
  let U := cleanUnpairedPositions ts d p h
  let e : cleanUnpairedRows ts d p h ≃ Σ i : U, Fin (Shapes ts i.val).squares :=
    { toFun := fun b => ⟨⟨b.val.1,(Finset.mem_filter.mp b.property).2⟩,b.val.2⟩
      invFun := fun b => ⟨⟨b.1.val,b.2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,b.1.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc
    _ = Nat.card (cleanUnpairedRows ts d p h) := by
      rw [Nat.card_eq_fintype_card,Fintype.card_coe]
    _ = Nat.card (Σ i : U, Fin (Shapes ts i.val).squares) := Nat.card_congr e
    _ = ∑ i : U, (ts i.val).cost := by
      rw [Nat.card_sigma]
      simp only [Nat.card_eq_fintype_card,Fintype.card_fin,Shapes,
        FramedShape.toShape_squares,Cactus.encode_squares]
    _ = _ := Finset.sum_coe_sort U (fun i => (ts i).cost)

private theorem compact_budget_step_info {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (D : Finset (Vertex ts)) (hD : mateVertexCuts ts W = D)
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : CleanBlockAtomicState ts d p h W S)
    (b : SquareOccurrence (Shapes ts))
    (hn : nextUndecodedRow ts (regularNonfirstRows ts D p) (chronologicalRank ts D) S = some b) :
    S ⊆ chronologicalOnlineAtomicStep ts d p h W S b (chronologicalEnter ts D b) ∧
      b ∈ chronologicalOnlineAtomicStep ts d p h W S b (chronologicalEnter ts D b) := by
  have hs := chronological_online_atomic_step_spec ts d p h W D hD (chronologicalRank ts D)
    (actual_chronological_priority ts D p) S hS b (chronologicalEnter ts D b) hn
  exact ⟨hs.1,hs.2.1⟩

theorem compact_ordinary_source_unpaired {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (D : Finset (Vertex ts)) (hD : mateVertexCuts ts W = D)
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : CleanBlockAtomicState ts d p h W S)
    (b : SquareOccurrence (Shapes ts))
    (hn : nextUndecodedRow ts (regularNonfirstRows ts D p) (chronologicalRank ts D) S = some b)
    (hm : ¬ChronologicalCleanBlockMode ts p S
      (W.mate (rowFiberSlot ts b (chronologicalEnter ts D b))).1.1 b.1) :
    b.1 ∈ cleanUnpairedPositions ts d p h := by
  have hs := chronological_online_atomic_step_spec ts d p h W D hD (chronologicalRank ts D)
    (actual_chronological_priority ts D p) S hS b (chronologicalEnter ts D b) hn
  obtain ⟨i,r,t,he,hcases⟩ := hs.2.2.2
  rcases hcases with hc | hu
  · have hblock : (W.mate (rowFiberSlot ts b (chronologicalEnter ts D b))).1.1 = i :=
      congrArg (fun a : FourierSlotOccurrence (Shapes ts) => a.1.1) he
    exact False.elim (hm (by rw [hblock]; exact hc.1))
  · exact hu.2.1

theorem compact_unpaired_pair_inter_card {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (S : Finset (SquareOccurrence (Shapes ts)))
    (hS : PairClosed ts W S) (b : SquareOccurrence (Shapes ts))
    (hb : RegularSquare ts p b) (hbS : b ∉ S)
    (hu : b.1 ∈ cleanUnpairedPositions ts d p h) :
    ((advancePair ts W S b) ∩ cleanUnpairedRows ts d p h).card =
      (S ∩ cleanUnpairedRows ts d p h).card + 2 := by
  let U := cleanUnpairedRows ts d p h
  have hbU : b ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩
  have hmU : squareMate ts W b ∈ U := cleanUnpairedRows_pairClosed ts d p h W b hbU
  have hclosed : PairClosed ts W (S ∩ U) := by
    intro a ha
    obtain ⟨haS,haU⟩ := Finset.mem_inter.mp ha
    exact Finset.mem_inter.mpr ⟨hS a haS,cleanUnpairedRows_pairClosed ts d p h W a haU⟩
  have hcard := advancePair_card ts W (S ∩ U) hclosed b hb
    (fun hh => hbS (Finset.mem_inter.mp hh).1)
  have heq : advancePair ts W S b ∩ U = advancePair ts W (S ∩ U) b := by
    simp only [advancePair,Finset.insert_inter_of_mem hbU,Finset.insert_inter_of_mem hmU]
  rw [heq]
  exact hcard

/-- Primary symbols are charged twice to distinct actual unmatched rows,
even when intervening clean events decode entire blocks. -/
theorem compactAtomicRun_primary_budget {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p)
    (D : Finset (Vertex ts)) (hD : mateVertexCuts ts W = D) (n : ℕ)
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : CleanBlockAtomicState ts d p h W S) :
    (S ∩ cleanUnpairedRows ts d p h).card +
        2 * (compactAtomicRun ts d p h hNo W D hD n S hS).primary.length ≤
      ((compactAtomicRun ts d p h hNo W D hD n S hS).known ∩ cleanUnpairedRows ts d p h).card := by
  induction n generalizing S with
  | zero => simp [compactAtomicRun]
  | succ n ih =>
    cases hn : nextUndecodedRow ts (regularNonfirstRows ts D p) (chronologicalRank ts D) S with
    | none => rw [compactAtomicRun_succ_none ts d p h hNo W D hD n S hS hn]; simp
    | some b =>
      obtain ⟨hbA,hbS⟩ := Finset.mem_sdiff.mp
        (nextUndecodedRow_spec ts (regularNonfirstRows ts D p) (chronologicalRank ts D) S b hn).1
      let T := chronologicalOnlineAtomicStep ts d p h W S b (chronologicalEnter ts D b)
      let hT := compactAtomicStep_atomic ts d p h W D hD S hS b hn
      have htail := ih T hT
      have hST := (compact_budget_step_info ts d p h W D hD S hS b hn).1
      have hinc : (S ∩ cleanUnpairedRows ts d p h).card ≤
          (T ∩ cleanUnpairedRows ts d p h).card :=
        Finset.card_le_card (Finset.inter_subset_inter hST Finset.Subset.rfl)
      rw [compactAtomicRun_succ_some ts d p h hNo W D hD n S hS b hn]
      by_cases hm : ChronologicalCleanBlockMode ts p S
          (W.mate (rowFiberSlot ts b (chronologicalEnter ts D b))).1.1 b.1
      · simp only [actualCompactAtomicEventCode,dite_eq_left hm,prependCompactAtomicEvent]
        change (S ∩ cleanUnpairedRows ts d p h).card +
            2 * (compactAtomicRun ts d p h hNo W D hD n T hT).primary.length ≤
          ((compactAtomicRun ts d p h hNo W D hD n T hT).known ∩ _).card
        omega
      · have hb := regularNonfirstRows_regular_of_cut ts D p W hD b hbA
        have hu := compact_ordinary_source_unpaired ts d p h W D hD S hS b hn hm
        have hstep : T = advancePair ts W S b := by
          simp only [T,chronologicalOnlineAtomicStep,ite_eq_right hm]
        have hcard : (T ∩ cleanUnpairedRows ts d p h).card =
            (S ∩ cleanUnpairedRows ts d p h).card + 2 := by
          rw [hstep]
          exact compact_unpaired_pair_inter_card ts d p h W S hS.1 b hb hbS hu
        simp only [actualCompactAtomicEventCode,dite_eq_right hm,prependCompactAtomicEvent,
          List.length_cons]
        change (S ∩ cleanUnpairedRows ts d p h).card +
            2 * ((compactAtomicRun ts d p h hNo W D hD n T hT).primary.length + 1) ≤
          ((compactAtomicRun ts d p h hNo W D hD n T hT).known ∩ _).card
        omega

theorem compact_raw_secondary_none_iff {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    {p : TraceOverlapPattern (Shapes ts)} (hNo : NoAdjacentFR p)
    (W : OverlapWickWitness p) (hD : mateVertexCuts ts W = D)
    (b : SquareOccurrence (Shapes ts)) (hb : RegularSquare ts p b) (s : RowFiber ts b) :
    (mixedRawRowCode ts D hNo W hD b s).2 = none ↔ sourceRowOwnerUncut ts D b := by
  rw [mixedRawRowCode_eq_of_regular ts D hNo W hD b hb]
  exact mixedActualRowCode_secondary_none_iff ts D hNo W hD b hb s

theorem compactAtomicRun_secondary_budget {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p)
    (D : Finset (Vertex ts)) (hD : mateVertexCuts ts W = D) (n : ℕ)
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : CleanBlockAtomicState ts d p h W S) :
    (compactAtomicRun ts d p h hNo W D hD n S hS).secondary.length ≤
      (sourceBadOwnerRows ts D \ S).card := by
  induction n generalizing S with
  | zero => simp [compactAtomicRun]
  | succ n ih =>
    cases hn : nextUndecodedRow ts (regularNonfirstRows ts D p) (chronologicalRank ts D) S with
    | none => rw [compactAtomicRun_succ_none ts d p h hNo W D hD n S hS hn]; simp
    | some b =>
      obtain ⟨hbA,hbS⟩ := Finset.mem_sdiff.mp
        (nextUndecodedRow_spec ts (regularNonfirstRows ts D p) (chronologicalRank ts D) S b hn).1
      let T := chronologicalOnlineAtomicStep ts d p h W S b (chronologicalEnter ts D b)
      let hT := compactAtomicStep_atomic ts d p h W D hD S hS b hn
      have htail := ih T hT
      have hstep := compact_budget_step_info ts d p h W D hD S hS b hn
      have hremaining : sourceBadOwnerRows ts D \ T ⊆ sourceBadOwnerRows ts D \ S := by
        intro a ha
        obtain ⟨hab,haT⟩ := Finset.mem_sdiff.mp ha
        exact Finset.mem_sdiff.mpr ⟨hab,fun haS => haT (hstep.1 haS)⟩
      rw [compactAtomicRun_succ_some ts d p h hNo W D hD n S hS b hn]
      by_cases hm : ChronologicalCleanBlockMode ts p S
          (W.mate (rowFiberSlot ts b (chronologicalEnter ts D b))).1.1 b.1
      · simp only [actualCompactAtomicEventCode,dite_eq_left hm,prependCompactAtomicEvent]
        exact htail.trans (Finset.card_le_card hremaining)
      · have hb := regularNonfirstRows_regular_of_cut ts D p W hD b hbA
        simp only [actualCompactAtomicEventCode,dite_eq_right hm,prependCompactAtomicEvent]
        by_cases hg : sourceRowOwnerUncut ts D b
        · have hnone := (compact_raw_secondary_none_iff ts D hNo W hD b hb
            (chronologicalEnter ts D b)).mpr hg
          simp only [hnone,Option.toList_none,List.nil_append]
          exact htail.trans (Finset.card_le_card hremaining)
        · have hbad : b ∈ sourceBadOwnerRows ts D :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg⟩
          have hsub : sourceBadOwnerRows ts D \ T ⊆ (sourceBadOwnerRows ts D \ S).erase b := by
            intro a ha
            apply Finset.mem_erase.mpr
            refine ⟨?_,hremaining ha⟩
            intro he
            subst a
            exact (Finset.mem_sdiff.mp ha).2 hstep.2
          have hc := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hbad,hbS⟩)] at hc
          cases hs : (mixedRawRowCode ts D hNo W hD b (chronologicalEnter ts D b)).2 with
          | none => exact False.elim (hg ((compact_raw_secondary_none_iff ts D hNo W hD b hb
              (chronologicalEnter ts D b)).mp hs))
          | some c =>
            simp only [Option.toList_some,List.singleton_append,List.length_cons]
            change (compactAtomicRun ts d p h hNo W D hD n T hT).secondary.length + 1 ≤
              (sourceBadOwnerRows ts D \ S).card
            have hpos := Finset.card_pos.mpr ⟨b,Finset.mem_sdiff.mpr ⟨hbad,hbS⟩⟩
            omega

/-- The initialized stream pays one primary bit for each pair of ACTUAL
clean-unpaired rows, rather than all rows of the original word. -/
theorem actualCompactAtomicRun_primary_cost_le {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p) :
    2 * (actualCompactAtomicRun ts d p h hNo W).primary.length ≤
      ∑ i ∈ cleanUnpairedPositions ts d p h, (ts i).cost := by
  have hb := compactAtomicRun_primary_budget ts d p h hNo W (mateVertexCuts ts W) rfl
    (regularNonfirstRows ts (mateVertexCuts ts W) p).card ∅
    (cleanBlockAtomicState_empty ts d p h W)
  have hc : ((actualCompactAtomicRun ts d p h hNo W).known ∩
      cleanUnpairedRows ts d p h).card ≤ (cleanUnpairedRows ts d p h).card :=
    Finset.card_le_card Finset.inter_subset_right
  rw [cleanUnpairedRows_card] at hc
  simp only [Finset.empty_inter,Finset.card_empty,zero_add] at hb
  exact hb.trans hc

theorem actualCompactAtomicRun_secondary_le {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p) :
    (actualCompactAtomicRun ts d p h hNo W).secondary.length ≤
      (sourceBadOwnerRows ts (mateVertexCuts ts W)).card := by
  have hb := compactAtomicRun_secondary_budget ts d p h hNo W (mateVertexCuts ts W) rfl
    (regularNonfirstRows ts (mateVertexCuts ts W) p).card ∅
    (cleanBlockAtomicState_empty ts d p h W)
  simpa only [actualCompactAtomicRun,Finset.sdiff_empty] using hb

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
