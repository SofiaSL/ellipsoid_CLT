import graph.chronological.compact_atomic_budget
import graph.varying.word
import graph.clean.weighted_fiber_mass
import graph.varying.reference_raw_cut
import graph.first.source_mate_direction

/-!
# Word tree coverage

This module collects the following parts, each in its own section:

- `clean_packet_transport`: A clean packet recovers both literal block mate tables
- `normalized_clean_step`: A normalized clean packet reconstructs the actual varying-word transition
- `raw_clean_state`: Raw clean-state reconstruction from the actual whole-pair mate graph
- `word_tree_coverage`: Initial exceptional trees and final varying-word dictionary coverage
-/

/-! ## `clean_packet_transport` -/

section

/-!
# A clean packet recovers both literal block mate tables

The two tree values and the single joint payload define a finite mate graph
on raw addresses, with the inverse graph supplying the receiver half.
For an actual clean event this graph is exactly the actual Wick mate table
on both endpoint blocks. Equality of packets therefore compares different
input words directly, without assuming a common ambient tree word.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

def rawBlockSlot {k : ℕ} {τ : BipartiteShape} (i : Fin k)
    (s : CleanBlockSlots τ) : RawSlot k :=
  (i,s.1.val,s.2.1.val,s.2.2.val)

@[simp] theorem rawSlot_cleanBlockSlotOccurrence {k : ℕ}
    {ts : Fin k → Quantitative.DerivationTree} (i : Fin k)
    (s : CleanBlockSlots (Shapes ts i)) :
    rawSlot (cleanBlockSlotOccurrence i s) = rawBlockSlot i s := rfl

noncomputable def actualPairRawMateGraph {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (i j : Fin k) : Finset (RawSlot k × RawSlot k) :=
  (Finset.univ.filter (fun a : FourierSlotOccurrence (Shapes ts) =>
    a.1.1 = i ∨ a.1.1 = j)).image (fun a => (rawSlot a,rawSlot (W.mate a)))

noncomputable def literalPayloadForwardGraph {k : ℕ} {τ σ : BipartiteShape}
    (i j : Fin k) (F : CleanBlockSlots τ ≃ CleanBlockSlots σ) :
    Finset (RawSlot k × RawSlot k) :=
  Finset.univ.image (fun s => (rawBlockSlot i s,rawBlockSlot j (F s)))

noncomputable def literalPayloadFullGraph {k : ℕ} {τ σ : BipartiteShape}
    (i j : Fin k) (F : CleanBlockSlots τ ≃ CleanBlockSlots σ) :
    Finset (RawSlot k × RawSlot k) :=
  literalPayloadForwardGraph i j F ∪ (literalPayloadForwardGraph i j F).image Prod.swap

private theorem cleanBlockSlotOccurrence_exists {k : ℕ}
    {ts : Fin k → Quantitative.DerivationTree} (i : Fin k)
    (a : FourierSlotOccurrence (Shapes ts)) (ha : a.1.1 = i) :
    ∃ s : CleanBlockSlots (Shapes ts i), cleanBlockSlotOccurrence i s = a := by
  rcases a with ⟨⟨t,⟨b,c⟩⟩,n⟩
  change t = i at ha
  subst t
  exact ⟨⟨b,⟨c,n⟩⟩,rfl⟩

/-- Full mate involutivity recovers the partner graph without any second
receiver payload. This is a literal finite-graph identity. -/
theorem actualPairRawMateGraph_eq_payload {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (i j : Fin k)
    (F : CleanBlockSlots (Shapes ts i) ≃ CleanBlockSlots (Shapes ts j))
    (hF : ∀ s, W.mate (cleanBlockSlotOccurrence i s) = cleanBlockSlotOccurrence j (F s)) :
    actualPairRawMateGraph ts W i j = literalPayloadFullGraph i j F := by
  have hback (s : CleanBlockSlots (Shapes ts i)) :
      W.mate (cleanBlockSlotOccurrence j (F s)) = cleanBlockSlotOccurrence i s := by
    rw [← hF s,W.mate_involutive]
  ext z
  constructor
  · intro hz
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
    rcases (Finset.mem_filter.mp ha).2 with hai | haj
    · obtain ⟨s,rfl⟩ := cleanBlockSlotOccurrence_exists i a hai
      apply Finset.mem_union_left
      apply Finset.mem_image.mpr
      refine ⟨s,Finset.mem_univ _,?_⟩
      simp only [hF s,rawSlot_cleanBlockSlotOccurrence]
    · obtain ⟨t,rfl⟩ := cleanBlockSlotOccurrence_exists j a haj
      obtain ⟨s,rfl⟩ := F.surjective t
      apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      refine ⟨(rawBlockSlot i s,rawBlockSlot j (F s)),?_,?_⟩
      · exact Finset.mem_image.mpr ⟨s,Finset.mem_univ _,rfl⟩
      · simp only [Prod.swap,hback s,rawSlot_cleanBlockSlotOccurrence]
  · intro hz
    rcases Finset.mem_union.mp hz with hz | hz
    · obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hz
      apply Finset.mem_image.mpr
      refine ⟨cleanBlockSlotOccurrence i s,?_,?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl rfl⟩
      · simp only [hF s,rawSlot_cleanBlockSlotOccurrence]
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hx
      apply Finset.mem_image.mpr
      refine ⟨cleanBlockSlotOccurrence j (F s),?_,?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr rfl⟩
      · simp only [Prod.swap,hback s,rawSlot_cleanBlockSlotOccurrence]

noncomputable def cleanTreePacketRawMateGraph {k : ℕ} (i j : Fin k)
    (P : VaryingCleanTreePacket) : Finset (RawSlot k × RawSlot k) :=
  literalPayloadFullGraph i j (orientedCleanEventSlotEquiv P.2.2)

/-- The actual two-tree packet produces exactly the actual raw mate table
on the complete clean pair, even for receiver-first exploration. -/
theorem actualCleanTreePacket_rawMateGraph {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (i j : Fin k)
    (hi : i ∈ cleanGoodFirstPositions ts p) (hj : firstReuseReceiver ts d p h i = j) :
    actualPairRawMateGraph ts W i j =
      cleanTreePacketRawMateGraph i j (actualCleanTreePacket ts d p h W i j hi hj) :=
  actualPairRawMateGraph_eq_payload ts W i j
    (orientedCleanEventSlotEquiv (actualCleanEventPayload ts d p h W i j hi hj))
    (actualCleanEventPayload_realizes ts d p h W i j hi hj)

/-- This is the clean transition's cross-word mate-table faithfulness.
Only packet bytes are compared, not ambient dependent slot types. -/
theorem actualCleanTreePacket_rawMates_faithful {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (q : TraceOverlapPattern (Shapes us))
    (hp : overlapMoment d p ≠ 0) (hq : overlapMoment d q ≠ 0)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q) (i j : Fin k)
    (hi : i ∈ cleanGoodFirstPositions ts p) (hi' : i ∈ cleanGoodFirstPositions us q)
    (hj : firstReuseReceiver ts d p hp i = j) (hj' : firstReuseReceiver us d q hq i = j)
    (hbytes : actualCleanTreePacket ts d p hp W i j hi hj =
      actualCleanTreePacket us d q hq V i j hi' hj') :
    actualPairRawMateGraph ts W i j = actualPairRawMateGraph us V i j := by
  rw [actualCleanTreePacket_rawMateGraph ts d p hp W i j hi hj,
    actualCleanTreePacket_rawMateGraph us d q hq V i j hi' hj',hbytes]

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `normalized_clean_step` -/

section

/-!
# A normalized clean packet reconstructs the actual varying-word transition

The already known mate of the receiver's literal left-boundary slot fixes
the original direct/reversed tag. Equal normalized tree/payload bytes then
recover the original packet, both tree placements, and both complete raw
mate tables. There is one covariance alphabet and no orientation bit.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

/-- The actual entering image, rather than a stored flag, determines the
orientation of a clean event whose receiver is entered at its left port. -/
theorem actualCleanTreePacket_tag_of_left_receiver {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (i j : Fin k)
    (hi : i ∈ cleanGoodFirstPositions ts p) (hj : firstReuseReceiver ts d p h i = j)
    (r : CleanBlockSlots (Shapes ts j)) (hz : r.2.1.val = 0) :
    cleanOrientationTag (actualCleanTreePacket ts d p h W i j hi hj).2.2 =
      decide ((W.mate (cleanBlockSlotOccurrence j r)).1.2.2.val = 1) := by
  let P := actualCleanEventPayload ts d p h W i j hi hj
  let F := orientedCleanEventSlotEquiv P
  let s := F.symm r
  have hFs : F s = r := F.apply_symm_apply r
  have hleft : (F s).2.1.val = 0 := by
    have he := congrArg (fun z : CleanBlockSlots (Shapes ts j) => z.2.1.val) hFs
    exact he.trans hz
  have htag := cleanOrientationTag_eq_of_left_boundary_image P s hleft
  have hm := actualCleanEventPayload_realizes ts d p h W i j hi hj s
  change W.mate (cleanBlockSlotOccurrence i s) = cleanBlockSlotOccurrence j (F s) at hm
  have hback : cleanBlockSlotOccurrence i s = W.mate (cleanBlockSlotOccurrence j r) := by
    have hh := congrArg W.mate hm
    rw [W.mate_involutive,hFs] at hh
    exact hh
  have hc : s.2.1.val = (W.mate (cleanBlockSlotOccurrence j r)).1.2.2.val :=
    congrArg (fun z : FourierSlotOccurrence (Shapes ts) => z.1.2.2.val) hback
  change cleanOrientationTag P = _
  rw [htag,hc]

/-- Cross-word clean packet faithfulness uses only the normalized payload
and the already derived left-boundary entering image. -/
theorem normalized_actualCleanTreePacket_faithful {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (q : TraceOverlapPattern (Shapes us))
    (hp : overlapMoment d p ≠ 0) (hq : overlapMoment d q ≠ 0)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q) (i j : Fin k)
    (hi : i ∈ cleanGoodFirstPositions ts p) (hi' : i ∈ cleanGoodFirstPositions us q)
    (hj : firstReuseReceiver ts d p hp i = j) (hj' : firstReuseReceiver us d q hq i = j)
    (r : CleanBlockSlots (Shapes ts j)) (r' : CleanBlockSlots (Shapes us j))
    (hz : r.2.1.val = 0) (hz' : r'.2.1.val = 0)
    (henter : rawSlot (W.mate (cleanBlockSlotOccurrence j r)) =
      rawSlot (V.mate (cleanBlockSlotOccurrence j r')))
    (hbytes : normalizeTreeCleanPacket (actualCleanTreePacket ts d p hp W i j hi hj) =
      normalizeTreeCleanPacket (actualCleanTreePacket us d q hq V i j hi' hj')) :
    actualCleanTreePacket ts d p hp W i j hi hj = actualCleanTreePacket us d q hq V i j hi' hj' ∧
      (ts i = us i ∧ ts j = us j) ∧
      actualPairRawMateGraph ts W i j = actualPairRawMateGraph us V i j := by
  have hc := congrArg (fun z : RawSlot k => z.2.2.1) henter
  change (W.mate (cleanBlockSlotOccurrence j r)).1.2.2.val =
    (V.mate (cleanBlockSlotOccurrence j r')).1.2.2.val at hc
  have htag : cleanOrientationTag (actualCleanTreePacket ts d p hp W i j hi hj).2.2 =
      cleanOrientationTag (actualCleanTreePacket us d q hq V i j hi' hj').2.2 := by
    rw [actualCleanTreePacket_tag_of_left_receiver ts d p hp W i j hi hj r hz,
      actualCleanTreePacket_tag_of_left_receiver us d q hq V i j hi' hj' r' hz',hc]
  have hpacket := normalizeTreeCleanPacket_injective_of_tag _ _ htag hbytes
  exact ⟨hpacket,actualCleanTreePacket_trees_eq ts us d p q hp hq W V i j hi hi' hj hj' hpacket,
    actualCleanTreePacket_rawMates_faithful ts us d p q hp hq W V i j hi hi' hj hj' hpacket⟩

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `raw_clean_state` -/

section

/-! # Raw clean-state reconstruction from the actual whole-pair mate graph -/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

noncomputable def rawCleanPairRows {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (i j : Fin k) : Finset (RawRow k) :=
  (cleanPairRowSupport ts i j).image rawRow

private theorem rawCleanPairRows_subset_of_graph_subset {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (Shapes ts)} {q : TraceOverlapPattern (Shapes us)}
    (W : OverlapWickWitness p) (V : OverlapWickWitness q) (i j : Fin k)
    (hg : actualPairRawMateGraph ts W i j ⊆ actualPairRawMateGraph us V i j) :
    rawCleanPairRows ts i j ⊆ rawCleanPairRows us i j := by
  intro z hz
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hz
  let a := squareSeed ts b
  have hs : a.1.1 = b.1 := congrArg Sigma.fst (slotSquare_squareSeed ts b)
  have hmem : (rawSlot a,rawSlot (W.mate a)) ∈ actualPairRawMateGraph ts W i j := by
    apply Finset.mem_image.mpr
    refine ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩
    rw [hs]
    exact (mem_cleanPairRowSupport ts i j b).mp hb
  obtain ⟨y,hy,he⟩ := Finset.mem_image.mp (hg hmem)
  have hraw : rawRow (slotSquare us y) = rawRow b := by
    have hh := congrArg (fun z : RawSlot k => (z.1,z.2.1)) (congrArg Prod.fst he)
    change rawRow (slotSquare us y) = rawRow (slotSquare ts (squareSeed ts b)) at hh
    rw [slotSquare_squareSeed] at hh
    exact hh
  apply Finset.mem_image.mpr
  refine ⟨slotSquare us y,?_,hraw⟩
  exact (mem_cleanPairRowSupport us i j _).mpr (Finset.mem_filter.mp hy).2

/-- The actual packet graph determines all decoded row addresses, including
both clean blocks. No common ambient tree word is assumed. -/
theorem rawCleanPairRows_eq_of_rawMateGraph_eq {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (Shapes ts)} {q : TraceOverlapPattern (Shapes us)}
    (W : OverlapWickWitness p) (V : OverlapWickWitness q) (i j : Fin k)
    (hg : actualPairRawMateGraph ts W i j = actualPairRawMateGraph us V i j) :
    rawCleanPairRows ts i j = rawCleanPairRows us i j := by
  apply Finset.Subset.antisymm
  · exact rawCleanPairRows_subset_of_graph_subset ts us W V i j (fun _ h => hg ▸ h)
  · exact rawCleanPairRows_subset_of_graph_subset us ts V W i j (fun _ h => hg.symm ▸ h)

/-- Extending the raw state with a whole actual clean pair preserves every
old mate and reconstructs every newly decoded mate from the shared graph. -/
theorem RawMatesAgree.extend_clean_pair {k : ℕ}
    {ts us : Fin k → Quantitative.DerivationTree}
    {p : TraceOverlapPattern (Shapes ts)} {q : TraceOverlapPattern (Shapes us)}
    {W : OverlapWickWitness p} {V : OverlapWickWitness q} {S : Finset (RawRow k)}
    (hS : RawMatesAgree ts us W V S) (i j : Fin k)
    (hg : actualPairRawMateGraph ts W i j = actualPairRawMateGraph us V i j) :
    RawMatesAgree ts us W V (S ∪ rawCleanPairRows ts i j) := by
  intro x y hxy hx
  rcases Finset.mem_union.mp hx with hx | hx
  · exact hS x y hxy hx
  · obtain ⟨b,hb,hbx⟩ := Finset.mem_image.mp hx
    have hbX : slotSquare ts x = b := rawRow_injective ts hbx.symm
    have hend : x.1.1 = i ∨ x.1.1 = j := by
      have hh := (mem_cleanPairRowSupport ts i j b).mp hb
      simpa only [← hbX,slotSquare] using hh
    have hmem : (rawSlot x,rawSlot (W.mate x)) ∈ actualPairRawMateGraph ts W i j :=
      Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hend⟩,rfl⟩
    rw [hg] at hmem
    obtain ⟨z,hz,he⟩ := Finset.mem_image.mp hmem
    have hzy : z = y := rawSlot_injective us ((congrArg Prod.fst he).trans hxy)
    subst z
    exact (congrArg Prod.snd he).symm

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `word_tree_coverage` -/

section

/-!
# Initial exceptional trees and final varying-word dictionary coverage

Every block containing an exceptional row is clean-unpaired, so its tree
can be read at initialization from the same bounded unmatched tree word.
At termination a regular row in an F block is the inverse partner of a
regular non-F row. Thus revealing both endpoints of every regular non-F
row, together with the initial exceptional blocks, reveals every input tree.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

noncomputable def initialExceptionalTreeBlocks {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts)) :
    Finset (Fin k) := (exceptionalSquareOccurrences p).image Sigma.fst

/-- Both endpoint blocks of a genuine clean pair consist entirely of
regular squares. This includes receiver rows without choosing a payload. -/
theorem clean_endpoint_row_regular {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (b : SquareOccurrence (Shapes ts))
    (hb : b.1 ∈ cleanGoodFirstPositions ts p ∪ cleanLastPositions ts d p h) :
    RegularSquare ts p b := by
  rcases Finset.mem_union.mp hb with hb | hb
  · exact cleanGoodFirstPositions_square_not_exceptional ts p b.1 hb b.2
  · obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hb
    have hs : (squareSeed ts b).1.1 = b.1 :=
      congrArg Sigma.fst (slotSquare_squareSeed ts b)
    have hm : (squareMate ts W b).1 = i :=
      (cleanGoodPair_mate_opposite_block ts d p h W i hi).2 (squareSeed ts b)
        (hs.trans he.symm)
    have hr : RegularSquare ts p (squareMate ts W b) := by
      have hfirst : (squareMate ts W b).1 ∈ cleanGoodFirstPositions ts p := by
        rw [hm]
        exact hi
      exact cleanGoodFirstPositions_square_not_exceptional ts p (squareMate ts W b).1
        hfirst (squareMate ts W b).2
    exact (squareMate_regular_iff ts W b).mp hr

/-- Exceptional blocks are genuine unmatched coefficient positions, so
initial tree reads use no additional coefficient mass or position labels. -/
theorem initialExceptionalTreeBlocks_subset_unpaired {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) :
    initialExceptionalTreeBlocks ts p ⊆ cleanUnpairedPositions ts d p h := by
  intro i hi
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hi
  apply Finset.mem_sdiff.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  intro hclean
  have hr := clean_endpoint_row_regular ts d p h W b hclean
  exact hr (Finset.mem_filter.mp hb).2

/-- Any block omitted from the initial reads has at least its actual
root row available as a regular row. No tree is allowed to have zero cost. -/
theorem regular_root_of_not_initial {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    (i : Fin k) (hi : i ∉ initialExceptionalTreeBlocks ts p) :
    ∃ b : SquareOccurrence (Shapes ts), b.1 = i ∧ RegularSquare ts p b := by
  have hroot : 0 < (Shapes ts i).squares := by
    simpa only [Shapes,FramedShape.toShape_squares,Cactus.encode_squares] using (ts i).cost_pos
  let b : SquareOccurrence (Shapes ts) := ⟨i,⟨0,hroot⟩⟩
  refine ⟨b,rfl,?_⟩
  intro hb
  apply hi
  apply Finset.mem_image.mpr
  refine ⟨b,?_,rfl⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩

/-- Actual initialized endpoint coverage reveals every block tree. The
non-F source condition is sufficient because F/F mates are impossible. -/
theorem all_blocks_revealed_of_nonfirst_regular_endpoints {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (K : Finset (Fin k))
    (hinit : initialExceptionalTreeBlocks ts p ⊆ K)
    (hrows : ∀ b : SquareOccurrence (Shapes ts), ¬FirstBlockStep p b.1 →
      RegularSquare ts p b → b.1 ∈ K ∧ (squareMate ts W b).1 ∈ K) :
    K = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro i
  by_cases hi : i ∈ initialExceptionalTreeBlocks ts p
  · exact hinit hi
  · obtain ⟨b,hbi,hb⟩ := regular_root_of_not_initial ts p i hi
    by_cases hF : FirstBlockStep p b.1
    · have hmreg := (squareMate_regular_iff ts W b).mpr hb
      have hmNF := first_source_squareMate_not_first ts W b hF
      have hh := (hrows (squareMate ts W b) hmNF hmreg).2
      rw [squareMate_involutive_of_regular ts W b hb] at hh
      exact hbi ▸ hh
    · exact hbi ▸ (hrows b hF hb).1

/-- At actual traversal completion, equal partial dictionaries recover the
entire varying input word before fixed-word pattern reconstruction is used. -/
theorem varying_word_eq_of_completed_dictionary {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (K : Finset (Fin k))
    (hinit : initialExceptionalTreeBlocks ts p ⊆ K)
    (hrows : ∀ b : SquareOccurrence (Shapes ts), ¬FirstBlockStep p b.1 →
      RegularSquare ts p b → b.1 ∈ K ∧ (squareMate ts W b).1 ∈ K)
    (hknown : knownTrees ts K = knownTrees us K) : ts = us := by
  have hK := all_blocks_revealed_of_nonfirst_regular_endpoints ts W K hinit hrows
  funext i
  have hh := congrFun hknown i
  simp only [knownTrees,hK,Finset.mem_univ,ite_true,Option.some.injEq] at hh
  exact hh

/-- The initializer spends only the actual unmatched total-cost budget. -/
theorem initialExceptionalTreeBlocks_cost_le {k T : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (hsize : ∀ i, (ts i).cost ≤ T) :
    ((∑ i ∈ initialExceptionalTreeBlocks ts p, (ts i).cost : ℕ) : ℤ) ≤
      28 * (T : ℤ) * dimensionDeficit ts p :=
  revealed_unpaired_cost_le ts d p h hsize (initialExceptionalTreeBlocks ts p)
    (initialExceptionalTreeBlocks_subset_unpaired ts d p h W)

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
