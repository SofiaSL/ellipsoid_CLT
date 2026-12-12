import graph.core.global_owner_budget
import graph.core.adaptive_pair_stream
import graph.core.global_row_forest
import graph.core.mate_owner_partition

/-!
# Block clamp

This module collects the following parts, each in its own section:

- `mixed_pair_codes`: Actual mixed two/three-valued rooted row-pair codes
- `nonfirst_source_components`: Actual retained source components have a uniform first-block tag
- `block_clamp`: Localizing actual retained physical paths to one original block
-/

/-! ## `mixed_pair_codes` -/

section

/-!
# Actual mixed two/three-valued rooted row-pair codes

Every row-pair read uses one primary bit. An uncut owner needs nothing
else; a cut owner reads one additional ternary symbol. Source-good status
is a function of the common literal cut. The two decoded rows include all
original Hermite slots, so no partner-side or independent Wick code is paid.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

noncomputable def rootedSixSplit : Fin 6 ≃ Fin 2 × Fin 3 :=
  (finProdFinEquiv (m := 2) (n := 3)).symm

private theorem actual_owner_uncut_of_cut {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    {p : TraceOverlapPattern (Shapes ts)} (W : OverlapWickWitness p)
    (hD : mateVertexCuts ts W = D) (b : SquareOccurrence (Shapes ts))
    (hb : sourceRowOwnerUncut ts D b) : RowOwnerUncut ts W b := by
  rw [← hD] at hb
  exact (sourceRowOwnerUncut_actual ts W b).mp hb

noncomputable def mixedActualRowCode {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    {p : TraceOverlapPattern (Shapes ts)} (hNo : NoAdjacentFR p)
    (W : OverlapWickWitness p) (hD : mateVertexCuts ts W = D)
    (b : SquareOccurrence (Shapes ts)) (hb : RegularSquare ts p b) (enter : RowFiber ts b) :
    Fin 2 × Option (Fin 3) :=
  if hg : sourceRowOwnerUncut ts D b then
    ⟨goodMateStarPairCode ts hNo W b hb (actual_owner_uncut_of_cut ts D W hD b hg) enter,none⟩
  else
    let c := rootedSixSplit (FourSlot.rootedCode (globalPairRowCoordinates ts b enter)
      (normalizedMateStar ts (globalPairRowCoordinates ts) W b hb))
    ⟨c.1,some c.2⟩

@[simp] theorem mixedActualRowCode_secondary_none_iff {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    {p : TraceOverlapPattern (Shapes ts)} (hNo : NoAdjacentFR p)
    (W : OverlapWickWitness p) (hD : mateVertexCuts ts W = D)
    (b : SquareOccurrence (Shapes ts)) (hb : RegularSquare ts p b) (enter : RowFiber ts b) :
    (mixedActualRowCode ts D hNo W hD b hb enter).2 = none ↔ sourceRowOwnerUncut ts D b := by
  by_cases hg : sourceRowOwnerUncut ts D b <;> simp [mixedActualRowCode,hg]

/-- A total row-code function lets the stream recurse without dependent
next-row proof matches. Its default branch is never selected by a valid
actual source support. -/
noncomputable def mixedRawRowCode {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    {p : TraceOverlapPattern (Shapes ts)} (hNo : NoAdjacentFR p)
    (W : OverlapWickWitness p) (hD : mateVertexCuts ts W = D)
    (b : SquareOccurrence (Shapes ts)) (enter : RowFiber ts b) : Fin 2 × Option (Fin 3) :=
  if hb : RegularSquare ts p b then mixedActualRowCode ts D hNo W hD b hb enter else ⟨0,none⟩

theorem mixedRawRowCode_eq_of_regular {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    {p : TraceOverlapPattern (Shapes ts)} (hNo : NoAdjacentFR p)
    (W : OverlapWickWitness p) (hD : mateVertexCuts ts W = D)
    (b : SquareOccurrence (Shapes ts)) (hb : RegularSquare ts p b) (enter : RowFiber ts b) :
    mixedRawRowCode ts D hNo W hD b enter = mixedActualRowCode ts D hNo W hD b hb enter := by
  unfold mixedRawRowCode
  exact dite_eq_left hb

/-- Actual pair preservation supplies the good binary branch. The bad
six-valued star is split bijectively into one binary and one ternary symbol. -/
theorem mixedActualRowCode_determines_pair {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    {p q : TraceOverlapPattern (Shapes ts)} (hNo : NoAdjacentFR p) (hNo' : NoAdjacentFR q)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (hD : mateVertexCuts ts W = D) (hD' : mateVertexCuts ts V = D)
    (b : SquareOccurrence (Shapes ts)) (hb : RegularSquare ts p b) (hb' : RegularSquare ts q b)
    (enter : RowFiber ts b)
    (he : W.mate (rowFiberSlot ts b enter) = V.mate (rowFiberSlot ts b enter))
    (hc : mixedActualRowCode ts D hNo W hD b hb enter =
      mixedActualRowCode ts D hNo' V hD' b hb' enter) :
    squareMate ts W b = squareMate ts V b ∧
      (∀ s : RowFiber ts b, W.mate (rowFiberSlot ts b s) = V.mate (rowFiberSlot ts b s)) ∧
      (∀ s : RowFiber ts (squareMate ts W b),
        W.mate (rowFiberSlot ts (squareMate ts W b) s) =
          V.mate (rowFiberSlot ts (squareMate ts W b) s)) := by
  by_cases hg : sourceRowOwnerUncut ts D b
  · have hpair : goodMateStarPairCode ts hNo W b hb (actual_owner_uncut_of_cut ts D W hD b hg) enter =
        goodMateStarPairCode ts hNo' V b hb' (actual_owner_uncut_of_cut ts D V hD' b hg) enter := by
      simpa [mixedActualRowCode,hg] using congrArg Prod.fst hc
    have hrow := row_mates_eq_of_enter_and_pairCode ts hNo hNo' W V b hb hb'
      (actual_owner_uncut_of_cut ts D W hD b hg) (actual_owner_uncut_of_cut ts D V hD' b hg)
      enter he hpair
    have hsq := congrArg (slotSquare ts) he
    rw [mateRowEquiv_actual_slot ts W b hb,mateRowEquiv_actual_slot ts V b hb',
      slotSquare_rowFiberSlot,slotSquare_rowFiberSlot] at hsq
    exact ⟨hsq,hrow,partner_row_mates_eq_of_row_mates_eq ts W V b hb hrow⟩
  · have hsplit := hc
    simp only [mixedActualRowCode,dite_eq_right hg] at hsplit
    have hfirst := congrArg Prod.fst hsplit
    have hsecond := Option.some.inj (congrArg Prod.snd hsplit)
    have hsix := rootedSixSplit.injective (Prod.ext hfirst hsecond)
    exact row_pair_mates_eq_of_enter_and_rootedCode ts (globalPairRowCoordinates ts)
      W V b hb hb' enter he hsix

/-- One actual mixed read updates both known rows and their complete mates.
The same source-good test controls secondary-symbol consumption on both sides. -/
theorem mixed_pair_step_synchronized {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    {p q : TraceOverlapPattern (Shapes ts)} (hNo : NoAdjacentFR p) (hNo' : NoAdjacentFR q)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (hD : mateVertexCuts ts W = D) (hD' : mateVertexCuts ts V = D)
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : MatesAgreeOnRows ts W V S)
    (b : SquareOccurrence (Shapes ts)) (hb : RegularSquare ts p b) (hb' : RegularSquare ts q b)
    (enter : RowFiber ts b)
    (he : W.mate (rowFiberSlot ts b enter) = V.mate (rowFiberSlot ts b enter))
    (hc : mixedRawRowCode ts D hNo W hD b enter = mixedRawRowCode ts D hNo' V hD' b enter) :
    advancePair ts W S b = advancePair ts V S b ∧
      MatesAgreeOnRows ts W V (advancePair ts W S b) := by
  rw [mixedRawRowCode_eq_of_regular ts D hNo W hD b hb,
    mixedRawRowCode_eq_of_regular ts D hNo' V hD' b hb'] at hc
  obtain ⟨hsq,hrow,hpartner⟩ :=
    mixedActualRowCode_determines_pair ts D hNo hNo' W V hD hD' b hb hb' enter he hc
  refine ⟨by simp only [advancePair,hsq],?_⟩
  intro a ha s
  rcases Finset.mem_insert.mp ha with rfl | ha
  · exact hrow s
  · rcases Finset.mem_insert.mp ha with rfl | ha
    · exact hpartner s
    · exact hS a ha s

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `nonfirst_source_components` -/

section

/-!
# Actual retained source components have a uniform first-block tag

The existing physical cut already removes the cyclic root and every trace
transition except F/F and R/R. Thus removing F components requires no new
cut and incurs no new component seeds. This file proves that assertion on
actual retained row paths; it does not yet construct a chronological rank.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

/-- A retained outgoing physical node is an existing uncut linear trace
boundary, so its two incident blocks are F/F or R/R. -/
theorem retained_outgoing_node_tags {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (Shapes ts)} (hNo : NoAdjacentFR p)
    (W : OverlapWickWitness p) (i : Fin k)
    (hi : (.inr (.inr i) : Vertex ts) ∉ mateVertexCuts ts W) :
    (nextIndex i).val = i.val + 1 ∧
      ((FirstBlockStep p i ∧ FirstBlockStep p (nextIndex i)) ∨
        (LastBlockStep p i ∧ LastBlockStep p (nextIndex i))) := by
  have hiE : (.inr i : CircleNode ts) ∉ expandedCircleCuts ts W :=
    (circle_not_mem_mateVertexCuts_iff ts W (.inr i)).mp hi
  have hiT : i ∉ coreTraceGlueCuts p := by
    intro hm
    have hc : (.inr i : CircleNode ts) ∈ cuts ts p :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
    exact hiE (cuts_subset_expandedCircleCuts ts W hc)
  have hn : (nextIndex i).val ≠ 0 := by
    intro hz
    exact hiT ((mem_coreTraceGlueCuts_iff p i).mpr (Or.inl hz))
  exact ⟨traceNextIndex_successor_of_ne_zero i hn,
    coreTraceGlueCuts_retained_tags p hNo i hiT⟩

/-- Two rows sharing a retained physical circle either belong to one
original block, or their blocks have the same F/F or R/R trace tag. -/
theorem shared_retained_node_same_or_tags {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (Shapes ts)} (hNo : NoAdjacentFR p)
    (W : OverlapWickWitness p) (a b : SquareOccurrence (Shapes ts))
    (x : CircleNode ts) (hx : (.inr x : Vertex ts) ∉ mateVertexCuts ts W)
    (ha : Adjacent ts (.inl a) (.inr x))
    (hb : Adjacent ts (.inl b) (.inr x)) :
    a.1 = b.1 ∨ (FirstBlockStep p a.1 ∧ FirstBlockStep p b.1) ∨
      (LastBlockStep p a.1 ∧ LastBlockStep p b.1) := by
  obtain ⟨c, _, hca⟩ := ha
  obtain ⟨e, _, heb⟩ := hb
  cases x with
  | inl z =>
    have ha' := (occurrenceNode_internal_iff ts ⟨a.1,c⟩ z).mp hca
    have hb' := (occurrenceNode_internal_iff ts ⟨b.1,e⟩ z).mp heb
    exact Or.inl (congrArg (fun r : CircleOccurrence (Shapes ts) => r.1)
      (ha'.trans hb'.symm))
  | inr i =>
    have hat : a.1 = i ∨ a.1 = nextIndex i := by
      rcases (occurrenceNode_outgoing_iff ts ⟨a.1,c⟩ i).mp hca with he | he
      · exact Or.inl (congrArg (fun r : CircleOccurrence (Shapes ts) => r.1) he)
      · exact Or.inr (congrArg (fun r : CircleOccurrence (Shapes ts) => r.1) he)
    have hbt : b.1 = i ∨ b.1 = nextIndex i := by
      rcases (occurrenceNode_outgoing_iff ts ⟨b.1,e⟩ i).mp heb with he | he
      · exact Or.inl (congrArg (fun r : CircleOccurrence (Shapes ts) => r.1) he)
      · exact Or.inr (congrArg (fun r : CircleOccurrence (Shapes ts) => r.1) he)
    rcases (retained_outgoing_node_tags ts hNo W i hx).2 with hF | hR
    · refine Or.inr (Or.inl ⟨?_, ?_⟩)
      · rcases hat with he | he
        · simpa only [he] using hF.1
        · simpa only [he] using hF.2
      · rcases hbt with he | he
        · simpa only [he] using hF.1
        · simpa only [he] using hF.2
    · refine Or.inr (Or.inr ⟨?_, ?_⟩)
      · rcases hat with he | he
        · simpa only [he] using hR.1
        · simpa only [he] using hR.2
      · rcases hbt with he | he
        · simpa only [he] using hR.1
        · simpa only [he] using hR.2

/-- Along a genuine retained physical row edge the F tag is unchanged.
Nonvanishing is used only to exclude a block being both F and R. -/
theorem shared_retained_node_first_iff {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    {p : TraceOverlapPattern (Shapes ts)} (h : overlapMoment d p ≠ 0)
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p)
    (a b : SquareOccurrence (Shapes ts)) (x : CircleNode ts)
    (hx : (.inr x : Vertex ts) ∉ mateVertexCuts ts W)
    (ha : Adjacent ts (.inl a) (.inr x))
    (hb : Adjacent ts (.inl b) (.inr x)) :
    FirstBlockStep p a.1 ↔ FirstBlockStep p b.1 := by
  rcases shared_retained_node_same_or_tags ts hNo W a b x hx ha hb with he | hF | hR
  · rw [he]
  · exact iff_of_true hF.1 hF.2
  · have haN : ¬FirstBlockStep p a.1 := fun hf =>
      encoded_first_last_disjoint ts d p h a.1 ⟨hf, hR.1⟩
    have hbN : ¬FirstBlockStep p b.1 := fun hf =>
      encoded_first_last_disjoint ts d p h b.1 ⟨hf, hR.2⟩
    exact iff_of_false haN hbN

/-- A path in an actual retained physical component cannot cross between
an F block and a non-F block. This is a property of the existing cut,
not an extra cut or an assumed exploration certificate. -/
theorem componentRow_path_first_iff {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    {p : TraceOverlapPattern (Shapes ts)} (h : overlapMoment d p ≠ 0)
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p)
    (root : TraceCut.Retained (mateVertexCuts ts W))
    (a b : ComponentRow ts (mateVertexCuts ts W) root)
    (hab : Relation.ReflTransGen (componentRowStep ts (mateVertexCuts ts W) root) a b) :
    FirstBlockStep p a.val.1 ↔ FirstBlockStep p b.val.1 := by
  induction hab with
  | refl => exact Iff.rfl
  | @tail b c hpath hstep ih =>
    obtain ⟨_, x, hx, hbx, hcx⟩ := hstep
    exact ih.trans (shared_retained_node_first_iff ts d h hNo W b.val c.val x hx hbx hcx)

/-- Every actual physical component containing a non-F row consists solely
of non-F rows. Its source seed is already included in the existing physical
component count. -/
theorem physical_component_nonfirst_of_root {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    {p : TraceOverlapPattern (Shapes ts)} (h : overlapMoment d p ≠ 0)
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p)
    (b0 : SquareOccurrence (Shapes ts))
    (hb0 : (.inl b0 : Vertex ts) ∉ mateVertexCuts ts W)
    (hNF : ¬FirstBlockStep p b0.1)
    (b : ComponentRow ts (mateVertexCuts ts W) ⟨.inl b0,hb0⟩) :
    ¬FirstBlockStep p b.val.1 := by
  let a0 : ComponentRow ts (mateVertexCuts ts W) ⟨.inl b0,hb0⟩ :=
    ⟨b0,hb0,.refl⟩
  have hp := componentRow_connected ts (mateVertexCuts ts W) b0 hb0 b
  have he := componentRow_path_first_iff ts d h hNo W ⟨.inl b0,hb0⟩ a0 b hp
  exact fun hf => hNF (he.mpr hf)

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `block_clamp` -/

section

/-!
# Localizing actual retained physical paths to one original block

Clamp earlier original blocks to the selected block's left boundary and
later blocks to its right boundary. On the actual retained physical graph,
the cyclic-root trace node is absent. Every retained edge therefore either
clamps to a stutter or is a genuine retained edge of the selected block.
The resulting path localization uses the existing actual mate-vertex cut.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

noncomputable def blockClampCircle {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (j : Fin k) :
    CircleNode ts → Fin (Shapes ts j).circles
  | .inl a => if h : a.val.1 = j then
      ⟨a.val.2.val, by simpa only [h] using a.val.2.isLt⟩
    else if a.val.1.val < j.val then (Shapes ts j).left else (Shapes ts j).right
  | .inr i => if i.val < j.val then (Shapes ts j).left else (Shapes ts j).right

noncomputable def blockClamp {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (j : Fin k) :
    Vertex ts → (Shapes ts j).Vertex
  | .inl b => if h : b.1 = j then
      .inl ⟨b.2.val, by simpa only [h] using b.2.isLt⟩
    else .inr (if b.1.val < j.val then (Shapes ts j).left else (Shapes ts j).right)
  | .inr x => .inr (blockClampCircle ts j x)

@[simp] theorem blockClamp_local_square {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (j : Fin k)
    (b : Fin (Shapes ts j).squares) :
    blockClamp ts j (.inl ⟨j,b⟩) = .inl b := by
  simp [blockClamp]
  exact congrArg Sum.inl (Fin.ext rfl)

/-- A retained local vertex is fixed by the clamp. The retention condition
is essential at the cyclic root, where the two physical boundaries meet. -/
theorem blockClamp_localVertex {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (Shapes ts)} (hNo : NoAdjacentFR p)
    (W : OverlapWickWitness p) (j : Fin k) (v : (Shapes ts j).Vertex)
    (hv : localVertex ts j v ∉ mateVertexCuts ts W) :
    blockClamp ts j (localVertex ts j v) = v := by
  cases v with
  | inl b => exact blockClamp_local_square ts j b
  | inr c =>
    by_cases hl : c = (Shapes ts j).left
    · subst c
      let i := (successorEquiv k).symm j
      have hn : occurrenceNode ts ⟨j,(Shapes ts j).left⟩ = .inr i := by
        rw [occurrenceNode, dite_eq_left rfl]
      have hnext : nextIndex i = j := (successorEquiv k).apply_symm_apply j
      have hi : (.inr (.inr i) : Vertex ts) ∉ mateVertexCuts ts W := by
        change (.inr (occurrenceNode ts ⟨j,(Shapes ts j).left⟩) : Vertex ts) ∉
          mateVertexCuts ts W at hv
        rw [hn] at hv
        exact hv
      have hlin := (retained_outgoing_node_tags ts hNo W i hi).1
      rw [hnext] at hlin
      have hij : i.val < j.val := by omega
      change Sum.inr (blockClampCircle ts j
        (occurrenceNode ts ⟨j,(Shapes ts j).left⟩)) = _
      rw [hn]
      simp only [blockClampCircle, ite_eq_left hij]
    · by_cases hr : c = (Shapes ts j).right
      · subst c
        have hn : occurrenceNode ts ⟨j,(Shapes ts j).right⟩ = .inr j :=
          (occurrenceNode_outgoing_iff ts _ j).mpr (Or.inl rfl)
        change Sum.inr (blockClampCircle ts j
          (occurrenceNode ts ⟨j,(Shapes ts j).right⟩)) = _
        rw [hn]
        simp only [blockClampCircle, lt_self_iff_false, ite_false]
      · let z : InternalCircle ts := ⟨⟨j,c⟩,hl,hr⟩
        have hn : occurrenceNode ts ⟨j,c⟩ = .inl z :=
          (occurrenceNode_internal_iff ts _ z).mpr rfl
        change Sum.inr (blockClampCircle ts j (occurrenceNode ts ⟨j,c⟩)) = _
        rw [hn]
        simp [blockClampCircle, z]
        exact congrArg Sum.inr (Fin.ext rfl)

/-- An occurrence in a different original block clamps to the same boundary
as every row of that block, even at an incoming trace boundary. -/
theorem blockClampCircle_foreign_occurrence {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (Shapes ts)} (hNo : NoAdjacentFR p)
    (W : OverlapWickWitness p) (j : Fin k)
    (a : CircleOccurrence (Shapes ts)) (hne : a.1 ≠ j)
    (ha : (.inr (occurrenceNode ts a) : Vertex ts) ∉ mateVertexCuts ts W) :
    blockClampCircle ts j (occurrenceNode ts a) =
      if a.1.val < j.val then (Shapes ts j).left else (Shapes ts j).right := by
  cases hn : occurrenceNode ts a with
  | inl z =>
    have he := (occurrenceNode_internal_iff ts a z).mp hn
    have hblock : a.1 = z.val.1 := congrArg Sigma.fst he
    simp [blockClampCircle, ← hblock, hne]
  | inr i =>
    have hi : (.inr (.inr i) : Vertex ts) ∉ mateVertexCuts ts W := by
      rw [hn] at ha
      exact ha
    have hlin := (retained_outgoing_node_tags ts hNo W i hi).1
    rcases (occurrenceNode_outgoing_iff ts a i).mp hn with he | he
    · have hblock : a.1 = i := congrArg Sigma.fst he
      simp only [blockClampCircle, hblock]
    · have hblock : a.1 = nextIndex i := congrArg Sigma.fst he
      have hval : a.1.val = i.val + 1 := by rw [hblock]; exact hlin
      have hneq : a.1.val ≠ j.val := fun h => hne (Fin.ext h)
      have hcmp : (i.val < j.val) ↔ a.1.val < j.val := by omega
      simp only [blockClampCircle, hcmp]

/-- The row/circle form of the clamp's actual edge property. The second
branch identifies both original endpoints with genuine local vertices. -/
theorem blockClamp_row_circle_edge {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (Shapes ts)} (hNo : NoAdjacentFR p)
    (W : OverlapWickWitness p) (j : Fin k)
    (a : SquareOccurrence (Shapes ts)) (x : CircleNode ts)
    (ha : (.inl a : Vertex ts) ∉ mateVertexCuts ts W)
    (hx : (.inr x : Vertex ts) ∉ mateVertexCuts ts W)
    (hax : Adjacent ts (.inl a) (.inr x)) :
    blockClamp ts j (.inl a) = blockClamp ts j (.inr x) ∨
      (localVertex ts j (blockClamp ts j (.inl a)) = .inl a ∧
        localVertex ts j (blockClamp ts j (.inr x)) = .inr x ∧
        (Shapes ts j).Adjacent (blockClamp ts j (.inl a))
          (blockClamp ts j (.inr x))) := by
  rcases a with ⟨i,b⟩
  obtain ⟨c,hindex,hnode⟩ := hax
  by_cases hij : i = j
  · subst i
    have hlocal : localVertex ts j (.inr c) = .inr x := congrArg Sum.inr hnode
    have hcret : localVertex ts j (.inr c) ∉ mateVertexCuts ts W := by
      rw [hlocal]
      exact hx
    have hc : blockClamp ts j (.inr x) = .inr c := by
      rw [← hlocal]
      exact blockClamp_localVertex ts hNo W j (.inr c) hcret
    refine Or.inr ?_
    rw [blockClamp_local_square, hc]
    exact ⟨rfl,hlocal,hindex⟩
  · have hc : blockClampCircle ts j x =
        if i.val < j.val then (Shapes ts j).left else (Shapes ts j).right := by
      have hret : (.inr (occurrenceNode ts ⟨i,c⟩) : Vertex ts) ∉
          mateVertexCuts ts W := by rw [hnode]; exact hx
      have hh := blockClampCircle_foreign_occurrence ts hNo W j ⟨i,c⟩ hij hret
      rw [hnode] at hh
      exact hh
    exact Or.inl (by simp only [blockClamp, dite_eq_right hij, hc])

/-- Every actual retained physical edge clamps either to a stutter or to
an actual local edge whose endpoints are the original physical endpoints. -/
theorem blockClamp_retained_edge {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (Shapes ts)} (hNo : NoAdjacentFR p)
    (W : OverlapWickWitness p) (j : Fin k) (x y : Vertex ts)
    (hx : x ∉ mateVertexCuts ts W) (hy : y ∉ mateVertexCuts ts W)
    (hxy : Adjacent ts x y) :
    blockClamp ts j x = blockClamp ts j y ∨
      (localVertex ts j (blockClamp ts j x) = x ∧
        localVertex ts j (blockClamp ts j y) = y ∧
        (Shapes ts j).Adjacent (blockClamp ts j x) (blockClamp ts j y)) := by
  cases x with
  | inl a =>
    cases y with
    | inl b => exact False.elim hxy
    | inr z => exact blockClamp_row_circle_edge ts hNo W j a z hx hy hxy
  | inr z =>
    cases y with
    | inr t => exact False.elim hxy
    | inl b =>
      rcases blockClamp_row_circle_edge ts hNo W j b z hy hx hxy with he | he
      · exact Or.inl he.symm
      · exact Or.inr ⟨he.2.1,he.1,he.2.2.symm⟩

/-- An unbundled local retained edge; the cut is the literal pullback of
`mateVertexCuts` to the selected original block. -/
def BlockLocalRetainedStep {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts)) (j : Fin k)
    (v w : (Shapes ts j).Vertex) : Prop :=
  (Shapes ts j).Adjacent v w ∧ localVertex ts j v ∉ D ∧ localVertex ts j w ∉ D

/-- Clamp an actual retained path beginning at a local vertex. Stutters
preserve the previously established local retention fact. -/
theorem blockClamp_retained_path {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (Shapes ts)} (hNo : NoAdjacentFR p)
    (W : OverlapWickWitness p) (j : Fin k) (v : (Shapes ts j).Vertex)
    (hv : localVertex ts j v ∉ mateVertexCuts ts W)
    (y : TraceCut.Retained (mateVertexCuts ts W))
    (hpath : Relation.ReflTransGen (TraceCut.retainedStep (Adjacent ts) (mateVertexCuts ts W))
      ⟨localVertex ts j v,hv⟩ y) :
    localVertex ts j (blockClamp ts j y.val) ∉ mateVertexCuts ts W ∧
      Relation.ReflTransGen (BlockLocalRetainedStep ts (mateVertexCuts ts W) j)
        v (blockClamp ts j y.val) := by
  induction hpath with
  | refl =>
    rw [blockClamp_localVertex ts hNo W j v hv]
    exact ⟨hv,.refl⟩
  | @tail y z hprev hstep ih =>
    rcases blockClamp_retained_edge ts hNo W j y.val z.val y.property z.property hstep with
      he | ⟨_,hz,hlocal⟩
    · rw [← he]
      exact ih
    · have hzret : localVertex ts j (blockClamp ts j z.val) ∉ mateVertexCuts ts W := by
        rw [hz]
        exact z.property
      exact ⟨hzret, ih.2.tail ⟨hlocal,ih.1,hzret⟩⟩

/-- A global retained physical path between two vertices of one original
block yields a retained path entirely in that original block. No excursions
or newly deleted vertices remain in the conclusion. -/
theorem retained_physical_path_localizes_to_block {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (Shapes ts)} (hNo : NoAdjacentFR p)
    (W : OverlapWickWitness p) (j : Fin k) (v w : (Shapes ts j).Vertex)
    (hv : localVertex ts j v ∉ mateVertexCuts ts W)
    (hw : localVertex ts j w ∉ mateVertexCuts ts W)
    (hpath : Relation.ReflTransGen (TraceCut.retainedStep (Adjacent ts) (mateVertexCuts ts W))
      ⟨localVertex ts j v,hv⟩ ⟨localVertex ts j w,hw⟩) :
    Relation.ReflTransGen (BlockLocalRetainedStep ts (mateVertexCuts ts W) j) v w := by
  have hp := (blockClamp_retained_path ts hNo W j v hv ⟨localVertex ts j w,hw⟩ hpath).2
  rw [blockClamp_localVertex ts hNo W j w hw] at hp
  exact hp

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
