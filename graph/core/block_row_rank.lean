import graph.core.block_clamp

/-!
# Block row rank

This module collects the following parts, each in its own section:

- `chronological_ports`: Actual local components and incoming ports for chronological exploration
- `block_row_rank`: Fixed source ranks inside one physical-component/block fiber
-/

/-! ## `chronological_ports` -/

section

/-!
# Actual local components and incoming ports for chronological exploration

The rows of a retained physical component inside one original block are
locally connected, by the checked block clamp. If the component also has an
earlier-block row, an actual retained row edge crosses the incoming port of
this block. These are source-geometry facts for the original physical cut;
no ranks, ports, decoder, or target transport are supplied as assumptions.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

/-- Distinct original blocks sharing one retained physical circle are
consecutive in the ordinary linear order, with that circle their prescribed
trace boundary. The cyclic-root edge has already been cut. -/
theorem shared_retained_node_linear_crossing {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (Shapes ts)} (hNo : NoAdjacentFR p)
    (W : OverlapWickWitness p) (a b : SquareOccurrence (Shapes ts))
    (x : CircleNode ts) (hx : (.inr x : Vertex ts) ∉ mateVertexCuts ts W)
    (ha : Adjacent ts (.inl a) (.inr x))
    (hb : Adjacent ts (.inl b) (.inr x)) (hne : a.1 ≠ b.1) :
    ∃ i : Fin k, x = .inr i ∧ (nextIndex i).val = i.val + 1 ∧
      ((a.1 = i ∧ b.1 = nextIndex i) ∨ (b.1 = i ∧ a.1 = nextIndex i)) := by
  obtain ⟨c,_,hca⟩ := ha
  obtain ⟨e,_,heb⟩ := hb
  cases x with
  | inl z =>
    have ha' := (occurrenceNode_internal_iff ts ⟨a.1,c⟩ z).mp hca
    have hb' := (occurrenceNode_internal_iff ts ⟨b.1,e⟩ z).mp heb
    exact False.elim (hne (congrArg (fun r : CircleOccurrence (Shapes ts) => r.1)
      (ha'.trans hb'.symm)))
  | inr i =>
    have hat : a.1 = i ∨ a.1 = nextIndex i := by
      rcases (occurrenceNode_outgoing_iff ts ⟨a.1,c⟩ i).mp hca with he | he
      · exact Or.inl (congrArg (fun r : CircleOccurrence (Shapes ts) => r.1) he)
      · exact Or.inr (congrArg (fun r : CircleOccurrence (Shapes ts) => r.1) he)
    have hbt : b.1 = i ∨ b.1 = nextIndex i := by
      rcases (occurrenceNode_outgoing_iff ts ⟨b.1,e⟩ i).mp heb with he | he
      · exact Or.inl (congrArg (fun r : CircleOccurrence (Shapes ts) => r.1) he)
      · exact Or.inr (congrArg (fun r : CircleOccurrence (Shapes ts) => r.1) he)
    refine ⟨i,rfl,(retained_outgoing_node_tags ts hNo W i hx).1,?_⟩
    rcases hat with ha' | ha' <;> rcases hbt with hb' | hb'
    · exact False.elim (hne (ha'.trans hb'.symm))
    · exact Or.inl ⟨ha',hb'⟩
    · exact Or.inr ⟨hb',ha'⟩
    · exact False.elim (hne (ha'.trans hb'.symm))

/-- A global-component row path may be reversed using the actual symmetric
retained graph. This keeps all retained endpoint proof data explicit. -/
private theorem component_rows_physical_path {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (root : TraceCut.Retained D) (a b : ComponentRow ts D root) :
    Relation.ReflTransGen (TraceCut.retainedStep (Adjacent ts) D)
      ⟨.inl a.val,a.property.choose⟩ ⟨.inl b.val,b.property.choose⟩ := by
  have ha := a.property.choose_spec
  have hb := b.property.choose_spec
  have har := (TraceCut.componentSetoid (Adjacent ts) (adjacent_symm ts) D).symm ha
  exact har.trans hb

/-- Any two rows of one actual retained physical component and one original
block belong to one retained local component of that original block. -/
theorem same_component_block_rows_localpath {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (Shapes ts)} (hNo : NoAdjacentFR p)
    (W : OverlapWickWitness p) (root : TraceCut.Retained (mateVertexCuts ts W))
    (j : Fin k) (a b : Fin (Shapes ts j).squares)
    (ha : InPhysicalComponent ts (mateVertexCuts ts W) root (.inl ⟨j,a⟩))
    (hb : InPhysicalComponent ts (mateVertexCuts ts W) root (.inl ⟨j,b⟩)) :
    Relation.ReflTransGen (BlockLocalRetainedStep ts (mateVertexCuts ts W) j)
      (.inl a) (.inl b) := by
  let a' : ComponentRow ts (mateVertexCuts ts W) root := ⟨⟨j,a⟩,ha⟩
  let b' : ComponentRow ts (mateVertexCuts ts W) root := ⟨⟨j,b⟩,hb⟩
  exact retained_physical_path_localizes_to_block ts hNo W j (.inl a) (.inl b)
    ha.choose hb.choose (component_rows_physical_path ts (mateVertexCuts ts W) root a' b')

/-- If an actual component has an earlier-block row, every row of block j
in that component reaches j's retained incoming boundary entirely locally. -/
theorem component_block_row_reaches_left_of_earlier {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (Shapes ts)} (hNo : NoAdjacentFR p)
    (W : OverlapWickWitness p) (root : TraceCut.Retained (mateVertexCuts ts W))
    (a b : ComponentRow ts (mateVertexCuts ts W) root)
    (hab : a.val.1.val < b.val.1.val) :
    localVertex ts b.val.1 (.inr (Shapes ts b.val.1).left) ∉ mateVertexCuts ts W ∧
      Relation.ReflTransGen (BlockLocalRetainedStep ts (mateVertexCuts ts W) b.val.1)
        (.inl b.val.2) (.inr (Shapes ts b.val.1).left) := by
  have hne : a.val.1 ≠ b.val.1 := fun he => (ne_of_lt hab) (congrArg Fin.val he)
  have hclamp : blockClamp ts b.val.1 (.inl a.val) = .inr (Shapes ts b.val.1).left := by
    simp [blockClamp,hne,hab]
    rfl
  have hp := blockClamp_retained_path ts hNo W b.val.1 (.inl b.val.2) b.property.choose
    ⟨.inl a.val,a.property.choose⟩
    (component_rows_physical_path ts (mateVertexCuts ts W) root b a)
  rw [hclamp] at hp
  exact hp

/-- A path starting below a numerical block threshold and ending at or
above it contains a genuine row edge crossing that threshold. -/
private theorem componentRow_path_threshold_crossing {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (root : TraceCut.Retained D) (a b : ComponentRow ts D root) (j : Fin k)
    (hpath : Relation.ReflTransGen (componentRowStep ts D root) a b)
    (ha : a.val.1.val < j.val) (hb : j.val ≤ b.val.1.val) :
    ∃ u v : ComponentRow ts D root, componentRowStep ts D root u v ∧
      u.val.1.val < j.val ∧ j.val ≤ v.val.1.val := by
  have hcross : ∀ (c : ComponentRow ts D root),
      Relation.ReflTransGen (componentRowStep ts D root) a c →
      j.val ≤ c.val.1.val →
      ∃ u v : ComponentRow ts D root, componentRowStep ts D root u v ∧
        u.val.1.val < j.val ∧ j.val ≤ v.val.1.val := by
    intro c hp
    induction hp with
    | refl => intro hc; omega
    | @tail u v hprev hstep ih =>
      intro hv
      by_cases hu : j.val ≤ u.val.1.val
      · exact ih hu
      · exact ⟨u,v,hstep,by omega,hv⟩
  exact hcross b hpath hb

/-- A component with a row before block j and a row in j has an actual
retained incidence on each side of j's incoming trace boundary. In
particular the predecessor row lies in block j-1, without a stored port. -/
theorem component_has_incoming_row_port {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (Shapes ts)} (hNo : NoAdjacentFR p)
    (W : OverlapWickWitness p) (root : TraceCut.Retained (mateVertexCuts ts W))
    (a b : ComponentRow ts (mateVertexCuts ts W) root)
    (hab : a.val.1.val < b.val.1.val) :
    ∃ u v : ComponentRow ts (mateVertexCuts ts W) root,
      u.val.1.val + 1 = b.val.1.val ∧ v.val.1 = b.val.1 ∧
      (.inr (occurrenceNode ts ⟨b.val.1,(Shapes ts b.val.1).left⟩) : Vertex ts) ∉
        mateVertexCuts ts W ∧
      Adjacent ts (.inl u.val)
        (.inr (occurrenceNode ts ⟨b.val.1,(Shapes ts b.val.1).left⟩)) ∧
      Adjacent ts (.inl v.val)
        (.inr (occurrenceNode ts ⟨b.val.1,(Shapes ts b.val.1).left⟩)) := by
  have har := componentRow_connected ts (mateVertexCuts ts W) a.val a.property.choose
    (⟨b.val,⟨b.property.choose,
      component_rows_physical_path ts (mateVertexCuts ts W) root a b⟩⟩)
  let root' : TraceCut.Retained (mateVertexCuts ts W) := ⟨.inl a.val,a.property.choose⟩
  let a' : ComponentRow ts (mateVertexCuts ts W) root' := ⟨a.val,a.property.choose,.refl⟩
  let b' : ComponentRow ts (mateVertexCuts ts W) root' :=
    ⟨b.val,b.property.choose,component_rows_physical_path ts (mateVertexCuts ts W) root a b⟩
  obtain ⟨u,v,hstep,hu,hv⟩ := componentRow_path_threshold_crossing ts
    (mateVertexCuts ts W) root' a' b' b.val.1 har hab (le_refl _)
  obtain ⟨_,x,hx,hux,hvx⟩ := hstep
  have hne : u.val.1 ≠ v.val.1 := by
    intro he
    have hval := congrArg Fin.val he
    omega
  obtain ⟨i,hxi,hlin,hor⟩ :=
    shared_retained_node_linear_crossing ts hNo W u.val v.val x hx hux hvx hne
  have hui : u.val.1 = i := by
    rcases hor with hforward | hback
    · exact hforward.1
    · have huv : u.val.1.val = i.val + 1 := by rw [hback.2]; exact hlin
      have hvi : v.val.1.val = i.val := congrArg Fin.val hback.1
      omega
  have hvi : v.val.1 = nextIndex i := by
    rcases hor with hforward | hback
    · exact hforward.2
    · have huv : u.val.1.val = i.val + 1 := by rw [hback.2]; exact hlin
      have hvi : v.val.1.val = i.val := congrArg Fin.val hback.1
      omega
  have hvb : v.val.1 = b.val.1 := by
    apply Fin.ext
    have huval : u.val.1.val = i.val := congrArg Fin.val hui
    have hvval : v.val.1.val = i.val + 1 := by rw [hvi]; exact hlin
    omega
  have hup : u.val.1.val + 1 = b.val.1.val := by
    have huval : u.val.1.val = i.val := congrArg Fin.val hui
    have hvval : b.val.1.val = (nextIndex i).val :=
      congrArg Fin.val (hvb.symm.trans hvi)
    omega
  have hnext : nextIndex i = b.val.1 := hvi.symm.trans hvb
  have hoc : (⟨b.val.1,(Shapes ts b.val.1).left⟩ : CircleOccurrence (Shapes ts)) =
      ⟨nextIndex i,(Shapes ts (nextIndex i)).left⟩ :=
    congrArg (fun j : Fin k => (⟨j,(Shapes ts j).left⟩ : CircleOccurrence (Shapes ts)))
      hnext.symm
  have hnode : occurrenceNode ts ⟨b.val.1,(Shapes ts b.val.1).left⟩ = x :=
    (congrArg (occurrenceNode ts) hoc).trans
      (((occurrenceNode_outgoing_iff ts _ i).mpr (Or.inr rfl)).trans hxi.symm)
  let u' : ComponentRow ts (mateVertexCuts ts W) root :=
    ⟨u.val, u.property.choose, a.property.choose_spec.trans u.property.choose_spec⟩
  let v' : ComponentRow ts (mateVertexCuts ts W) root :=
    ⟨v.val, v.property.choose, a.property.choose_spec.trans v.property.choose_spec⟩
  refine ⟨u',v',hup,hvb,?_,?_,?_⟩
  · rw [hnode]
    exact hx
  · rw [hnode]
    exact hux
  · rw [hnode]
    exact hvx

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `block_row_rank` -/

section

/-!
# Fixed source ranks inside one physical-component/block fiber

Project an actual local retained bipartite path onto distinct square rows.
This proves connectivity of the rows belonging to one physical component
and one original block. The ranks and entering slots below are chosen only
from the source graph, physical cut, physical root, block, and local row
root. Actual overlap hypotheses are used solely to prove their properties.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

abbrev BlockPhysicalRows {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (root : TraceCut.Retained D) (j : Fin k) :=
  {b : Fin (Shapes ts j).squares // InPhysicalComponent ts D root (localVertex ts j (.inl b))}

def blockPhysicalRowStep {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (root : TraceCut.Retained D) (j : Fin k)
    (a b : BlockPhysicalRows ts D root j) : Prop :=
  a ≠ b ∧ ∃ c : Fin (Shapes ts j).circles,
    localVertex ts j (.inr c) ∉ D ∧
      (Shapes ts j).index a.val c ≠ 0 ∧ (Shapes ts j).index b.val c ≠ 0

/-- Lift a retained local path without changing its literal physical cut. -/
theorem block_local_retained_path_lift {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts)) (j : Fin k)
    (v w : (Shapes ts j).Vertex) (hv : localVertex ts j v ∉ D)
    (hpath : Relation.ReflTransGen (BlockLocalRetainedStep ts D j) v w)
    (hw : localVertex ts j w ∉ D) :
    Relation.ReflTransGen (TraceCut.retainedStep (Adjacent ts) D)
      ⟨localVertex ts j v,hv⟩ ⟨localVertex ts j w,hw⟩ := by
  revert hw
  induction hpath with
  | refl => intro hw; exact .refl
  | @tail z w hprev hstep ih =>
    intro hw
    exact (ih hstep.2.1).tail (localVertex_adjacent ts j hstep.1)

/-- The actual local bipartite path projects to same-block row edges,
retaining every component membership and common-circle witness. -/
theorem block_local_path_projects_rows {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (root : TraceCut.Retained D) (j : Fin k)
    (a b : BlockPhysicalRows ts D root j)
    (hpath : Relation.ReflTransGen (BlockLocalRetainedStep ts D j)
      (.inl a.val) (.inl b.val)) :
    Relation.ReflTransGen (blockPhysicalRowStep ts D root j) a b := by
  have hmember {x : (Shapes ts j).Vertex}
      (hp : Relation.ReflTransGen (BlockLocalRetainedStep ts D j) (.inl a.val) x)
      (hx : localVertex ts j x ∉ D) : InPhysicalComponent ts D root (localVertex ts j x) :=
    ⟨hx,a.property.choose_spec.trans
      (block_local_retained_path_lift ts D j (.inl a.val) x a.property.choose hp hx)⟩
  have hproject {x : (Shapes ts j).Vertex}
      (hp : Relation.ReflTransGen (BlockLocalRetainedStep ts D j) (.inl a.val) x) :
      match x with
      | .inl c => ∃ hc : InPhysicalComponent ts D root (localVertex ts j (.inl c)),
          Relation.ReflTransGen (blockPhysicalRowStep ts D root j) a ⟨c,hc⟩
      | .inr c => ∃ r : BlockPhysicalRows ts D root j,
          Relation.ReflTransGen (blockPhysicalRowStep ts D root j) a r ∧
            (Shapes ts j).index r.val c ≠ 0 := by
    induction hp with
    | refl => exact ⟨a.property,.refl⟩
    | @tail z w hprev hstep ih =>
      cases z with
      | inl r =>
        cases w with
        | inl s => exact False.elim hstep.1
        | inr c =>
          obtain ⟨hr,hreach⟩ := ih
          exact ⟨⟨r,hr⟩,hreach,hstep.1⟩
      | inr c =>
        cases w with
        | inr e => exact False.elim hstep.1
        | inl s =>
          obtain ⟨r,hreach,hrc⟩ := ih
          have hs : InPhysicalComponent ts D root (localVertex ts j (.inl s)) :=
            hmember (hprev.tail hstep) hstep.2.2
          by_cases hrs : r.val = s
          · have heq : r = (⟨s,hs⟩ : BlockPhysicalRows ts D root j) := Subtype.ext hrs
            exact ⟨hs,heq ▸ hreach⟩
          · exact ⟨hs,hreach.tail ⟨fun he => hrs (congrArg Subtype.val he),
              c,hstep.2.1,hrc,hstep.1⟩⟩
  obtain ⟨_,hp⟩ := hproject hpath
  exact hp

/-- In the actual retained graph, each component/block row fiber is
connected. No local component label is required as additional data. -/
theorem actual_block_physical_rows_connected {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (Shapes ts)} (hNo : NoAdjacentFR p)
    (W : OverlapWickWitness p) (root : TraceCut.Retained (mateVertexCuts ts W))
    (j : Fin k) (a b : BlockPhysicalRows ts (mateVertexCuts ts W) root j) :
    Relation.ReflTransGen (blockPhysicalRowStep ts (mateVertexCuts ts W) root j) a b :=
  block_local_path_projects_rows ts (mateVertexCuts ts W) root j a b
    (same_component_block_rows_localpath ts hNo W root j a.val b.val a.property b.property)

/-- Source-only fixed rank. The existence test and selected shortest-rank
function mention only the physical graph, cut, root, block, and local root. -/
noncomputable def blockFixedSourceRank {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (root : TraceCut.Retained D) (j : Fin k)
    (a0 : BlockPhysicalRows ts D root j) : BlockPhysicalRows ts D root j → ℕ :=
  if hc : ∀ a, Relation.ReflTransGen (blockPhysicalRowStep ts D root j) a0 a then
    (TraceTransport.exists_source_rank (blockPhysicalRowStep ts D root j) a0 hc).choose
  else fun _ => 0

/-- The data in the fixed rank remain source-only; actual overlap geometry
is needed only to show the connectedness branch is selected. -/
theorem blockFixedSourceRank_spec {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (Shapes ts)} (hNo : NoAdjacentFR p)
    (W : OverlapWickWitness p) (root : TraceCut.Retained (mateVertexCuts ts W))
    (j : Fin k) (a0 : BlockPhysicalRows ts (mateVertexCuts ts W) root j) :
    blockFixedSourceRank ts (mateVertexCuts ts W) root j a0 a0 = 0 ∧
      ∀ a, a ≠ a0 → ∃ b,
        blockFixedSourceRank ts (mateVertexCuts ts W) root j a0 b <
          blockFixedSourceRank ts (mateVertexCuts ts W) root j a0 a ∧
        blockPhysicalRowStep ts (mateVertexCuts ts W) root j b a := by
  have hc := actual_block_physical_rows_connected ts hNo W root j a0
  unfold blockFixedSourceRank
  rw [dite_eq_left hc]
  exact (TraceTransport.exists_source_rank
    (blockPhysicalRowStep ts (mateVertexCuts ts W) root j) a0 hc).choose_spec

/-- Fix the entering slot from the selected lower-rank source edge; a root
uses a fixed original slot and therefore needs its one component seed. -/
noncomputable def blockFixedSourceEnter {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (root : TraceCut.Retained D) (j : Fin k)
    (a0 a : BlockPhysicalRows ts D root j) : RowFiber ts ⟨j,a.val⟩ :=
  if hp : ∃ b : BlockPhysicalRows ts D root j,
      blockFixedSourceRank ts D root j a0 b < blockFixedSourceRank ts D root j a0 a ∧
        blockPhysicalRowStep ts D root j b a then
    ⟨hp.choose_spec.2.2.choose,
      ⟨0,Nat.pos_of_ne_zero hp.choose_spec.2.2.choose_spec.2.2⟩⟩
  else (rowFiberNumbering ts ⟨j,a.val⟩).symm 0

/-- Actual local forest geometry with no caller-supplied ranks or entering
slots. Its original row root can later be chosen at an incoming trace port. -/
theorem blockFixedSourceEnter_spec {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (Shapes ts)} (hNo : NoAdjacentFR p)
    (W : OverlapWickWitness p) (root : TraceCut.Retained (mateVertexCuts ts W))
    (j : Fin k) (a0 a : BlockPhysicalRows ts (mateVertexCuts ts W) root j)
    (ha : a ≠ a0) :
    ∃ b : BlockPhysicalRows ts (mateVertexCuts ts W) root j,
      blockFixedSourceRank ts (mateVertexCuts ts W) root j a0 b <
        blockFixedSourceRank ts (mateVertexCuts ts W) root j a0 a ∧
      b ≠ a ∧ ∃ s : RowFiber ts ⟨j,b.val⟩,
        slotNode ts (rowFiberSlot ts ⟨j,b.val⟩ s) =
          slotNode ts (rowFiberSlot ts ⟨j,a.val⟩
            (blockFixedSourceEnter ts (mateVertexCuts ts W) root j a0 a)) ∧
        (.inr (slotNode ts (rowFiberSlot ts ⟨j,a.val⟩
            (blockFixedSourceEnter ts (mateVertexCuts ts W) root j a0 a))) : Vertex ts) ∉
          mateVertexCuts ts W := by
  have hp := (blockFixedSourceRank_spec ts hNo W root j a0).2 a ha
  let b := hp.choose
  let c := hp.choose_spec.2.2.choose
  let s : RowFiber ts ⟨j,b.val⟩ :=
    ⟨c,⟨0,Nat.pos_of_ne_zero hp.choose_spec.2.2.choose_spec.2.1⟩⟩
  refine ⟨b,hp.choose_spec.1,hp.choose_spec.2.1,s,?_,?_⟩
  · unfold blockFixedSourceEnter
    rw [dite_eq_left hp]
    rfl
  · unfold blockFixedSourceEnter
    rw [dite_eq_left hp]
    exact hp.choose_spec.2.2.choose_spec.1

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
