import graph.core.block_row_rank

/-!
# Chronological component

This module collects the following parts, each in its own section:

- `chronological_component_data`: Source-only least-block roots and chronological component data
- `chronological_component_forest`: Actual chronological source forest inside one physical component
-/

/-! ## `chronological_component_data` -/

section

/-!
# Source-only least-block roots and chronological component data

Each square-containing physical component has one least-block source row.
Within each block, prefer a row incident to the incoming physical trace
boundary as local root. Every choice below depends only on `ts` and the
literal physical cut. The finite weighted lexicographic rank gives earlier
blocks strict priority over all internal source ranks.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

noncomputable abbrev sourceComponentPhysicalRoot {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (C : SquarePhysicalComponent ts D) : TraceCut.Retained D :=
  ⟨.inl (physicalComponentRowRoot ts D C).val,
    (physicalComponentRowRoot ts D C).property⟩

noncomputable def componentLeastRow {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (C : SquarePhysicalComponent ts D) : SourceComponentRows ts D C :=
  (Finset.exists_min_image Finset.univ (fun a : SourceComponentRows ts D C => a.val.1.val)
    ⟨sourceComponentRootRow ts D C,Finset.mem_univ _⟩).choose

theorem componentLeastRow_min {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (C : SquarePhysicalComponent ts D) (a : SourceComponentRows ts D C) :
    (componentLeastRow ts D C).val.1.val ≤ a.val.1.val :=
  (Finset.exists_min_image Finset.univ (fun b : SourceComponentRows ts D C => b.val.1.val)
    ⟨sourceComponentRootRow ts D C,Finset.mem_univ _⟩).choose_spec.2 a (Finset.mem_univ _)

def componentLocalRow {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (C : SquarePhysicalComponent ts D) (a : SourceComponentRows ts D C) :
    BlockPhysicalRows ts D (sourceComponentPhysicalRoot ts D C) a.val.1 :=
  ⟨a.val.2,a.property⟩

def componentRowOfLocal {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (C : SquarePhysicalComponent ts D) (j : Fin k)
    (a : BlockPhysicalRows ts D (sourceComponentPhysicalRoot ts D C) j) :
    SourceComponentRows ts D C := ⟨⟨j,a.val⟩,a.property⟩

def BlockIncomingRow {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (root : TraceCut.Retained D) (j : Fin k)
    (a : BlockPhysicalRows ts D root j) : Prop :=
  Adjacent ts (.inl ⟨j,a.val⟩)
    (.inr (occurrenceNode ts ⟨j,(Shapes ts j).left⟩))

noncomputable def blockPortRoot {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (root : TraceCut.Retained D) (j : Fin k)
    (hne : Nonempty (BlockPhysicalRows ts D root j)) : BlockPhysicalRows ts D root j :=
  if hp : ∃ a : BlockPhysicalRows ts D root j, BlockIncomingRow ts D root j a then hp.choose
  else Classical.choice hne

theorem blockPortRoot_incoming {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (root : TraceCut.Retained D) (j : Fin k)
    (hne : Nonempty (BlockPhysicalRows ts D root j))
    (hp : ∃ a : BlockPhysicalRows ts D root j, BlockIncomingRow ts D root j a) :
    BlockIncomingRow ts D root j (blockPortRoot ts D root j hne) := by
  unfold blockPortRoot
  rw [dite_eq_left hp]
  exact hp.choose_spec

/-- A total source-only function of the block index. The unused empty-block
branch avoids transporting local row roots across dependent types. -/
noncomputable def componentPortRootRow {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (C : SquarePhysicalComponent ts D) (j : Fin k) : SourceComponentRows ts D C :=
  if hn : Nonempty (BlockPhysicalRows ts D (sourceComponentPhysicalRoot ts D C) j) then
    componentRowOfLocal ts D C j
      (blockPortRoot ts D (sourceComponentPhysicalRoot ts D C) j hn)
  else sourceComponentRootRow ts D C

noncomputable def chronologicalComponentRoot {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (C : SquarePhysicalComponent ts D) : SourceComponentRows ts D C :=
  componentPortRootRow ts D C (componentLeastRow ts D C).val.1

theorem componentPortRootRow_block {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (C : SquarePhysicalComponent ts D) (j : Fin k)
    (hn : Nonempty (BlockPhysicalRows ts D (sourceComponentPhysicalRoot ts D C) j)) :
    (componentPortRootRow ts D C j).val.1 = j := by
  unfold componentPortRootRow
  rw [dite_eq_left hn]
  rfl

theorem chronologicalComponentRoot_block {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (C : SquarePhysicalComponent ts D) :
    (chronologicalComponentRoot ts D C).val.1 = (componentLeastRow ts D C).val.1 :=
  componentPortRootRow_block ts D C _ ⟨componentLocalRow ts D C (componentLeastRow ts D C)⟩

noncomputable def componentLocalRoot {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (C : SquarePhysicalComponent ts D) (a : SourceComponentRows ts D C) :=
  blockPortRoot ts D (sourceComponentPhysicalRoot ts D C) a.val.1
    ⟨componentLocalRow ts D C a⟩

noncomputable def chronologicalComponentLocalRank {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (C : SquarePhysicalComponent ts D) (a : SourceComponentRows ts D C) : ℕ :=
  blockFixedSourceRank ts D (sourceComponentPhysicalRoot ts D C) a.val.1
    (componentLocalRoot ts D C a) (componentLocalRow ts D C a)

noncomputable def chronologicalComponentRankBound {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (C : SquarePhysicalComponent ts D) : ℕ :=
  ∑ a : SourceComponentRows ts D C, chronologicalComponentLocalRank ts D C a

noncomputable def chronologicalComponentRank {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (C : SquarePhysicalComponent ts D) (a : SourceComponentRows ts D C) : ℕ :=
  a.val.1.val * (chronologicalComponentRankBound ts D C + 1) +
    chronologicalComponentLocalRank ts D C a

theorem chronologicalComponentLocalRank_le_bound {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (C : SquarePhysicalComponent ts D) (a : SourceComponentRows ts D C) :
    chronologicalComponentLocalRank ts D C a ≤ chronologicalComponentRankBound ts D C := by
  exact Finset.single_le_sum (f := chronologicalComponentLocalRank ts D C)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)

/-- All earlier original blocks precede every internal source rank in the
later block; no moment or lower bound on variance is involved. -/
theorem chronologicalComponentRank_lt_of_block_lt {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (C : SquarePhysicalComponent ts D) (a b : SourceComponentRows ts D C)
    (hab : a.val.1.val < b.val.1.val) :
    chronologicalComponentRank ts D C a < chronologicalComponentRank ts D C b := by
  let B := chronologicalComponentRankBound ts D C
  have hA : chronologicalComponentLocalRank ts D C a ≤ B :=
    chronologicalComponentLocalRank_le_bound ts D C a
  have hblocks : a.val.1.val + 1 ≤ b.val.1.val := hab
  unfold chronologicalComponentRank
  change a.val.1.val * (B+1) + chronologicalComponentLocalRank ts D C a <
    b.val.1.val * (B+1) + chronologicalComponentLocalRank ts D C b
  calc
    _ ≤ a.val.1.val * (B+1) + B := Nat.add_le_add_left hA _
    _ < (a.val.1.val + 1) * (B+1) := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    _ ≤ b.val.1.val * (B+1) := Nat.mul_le_mul_right (B+1) hblocks
    _ ≤ _ := Nat.le_add_right _ _

/-- A row which is its local root and lies in the component's least block
is precisely the single component root chosen for the global seed record. -/
theorem eq_chronologicalComponentRoot_of_local_root {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (C : SquarePhysicalComponent ts D) (a : SourceComponentRows ts D C)
    (ha : componentLocalRow ts D C a = componentLocalRoot ts D C a)
    (hblock : a.val.1 = (componentLeastRow ts D C).val.1) :
    a = chronologicalComponentRoot ts D C := by
  have hrow : a = componentPortRootRow ts D C a.val.1 := by
    unfold componentPortRootRow
    rw [dite_eq_left (show Nonempty (BlockPhysicalRows ts D
      (sourceComponentPhysicalRoot ts D C) a.val.1) from ⟨componentLocalRow ts D C a⟩)]
    exact congrArg (componentRowOfLocal ts D C a.val.1) ha
  exact hrow.trans (congrArg (componentPortRootRow ts D C) hblock)

/-- One least-block root per actual square-containing physical component.
These replace the old arbitrary component row roots without extra seeds. -/
noncomputable def chronologicalRoots {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts)) :
    Finset (SquareOccurrence (Shapes ts)) :=
  Finset.univ.filter (fun b => ∃ C : SquarePhysicalComponent ts D,
    (chronologicalComponentRoot ts D C).val = b)

theorem chronologicalRoots_card_le_components {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts)) :
    (chronologicalRoots ts D).card ≤ Nat.card (PhysicalComponent ts D) := by
  let selected (b : chronologicalRoots ts D) : SquarePhysicalComponent ts D :=
    ((Finset.mem_filter.mp b.property).2).choose
  have hselected (b : chronologicalRoots ts D) :
      (chronologicalComponentRoot ts D (selected b)).val = b.val :=
    ((Finset.mem_filter.mp b.property).2).choose_spec
  let f : chronologicalRoots ts D → PhysicalComponent ts D := fun b => (selected b).val
  have hf : Function.Injective f := by
    intro a b hab
    have hcomp : selected a = selected b := Subtype.ext hab
    have hroot := congrArg (fun C => (chronologicalComponentRoot ts D C).val) hcomp
    apply Subtype.ext
    exact (hselected a).symm.trans (hroot.trans (hselected b))
  have hc := Nat.card_le_card_of_injective f hf
  have hcard : Nat.card (chronologicalRoots ts D) = (chronologicalRoots ts D).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [hcard] at hc
  exact hc

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `chronological_component_forest` -/

section

/-!
# Actual chronological source forest inside one physical component

The single component seed is its preferred row in the least original
block. Every later block is entered from its actual incoming trace port;
its other rows follow the source-only local rank. Thus the finite source
rank is chronological in the original block order, with one seed per
existing physical component and no target-dependent geometry.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

noncomputable def componentIncomingEnter {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (C : SquarePhysicalComponent ts D) (a : SourceComponentRows ts D C) : RowFiber ts a.val :=
  if hp : BlockIncomingRow ts D (sourceComponentPhysicalRoot ts D C) a.val.1
      (componentLocalRow ts D C a) then
    ⟨hp.choose,⟨0,Nat.pos_of_ne_zero hp.choose_spec.1⟩⟩
  else (rowFiberNumbering ts a.val).symm 0

noncomputable def chronologicalComponentEnter {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (C : SquarePhysicalComponent ts D) (a : SourceComponentRows ts D C) : RowFiber ts a.val :=
  if _ha : componentLocalRow ts D C a = componentLocalRoot ts D C a then
    componentIncomingEnter ts D C a
  else blockFixedSourceEnter ts D (sourceComponentPhysicalRoot ts D C) a.val.1
    (componentLocalRoot ts D C a) (componentLocalRow ts D C a)

theorem componentIncomingEnter_node {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (C : SquarePhysicalComponent ts D) (a : SourceComponentRows ts D C)
    (hp : BlockIncomingRow ts D (sourceComponentPhysicalRoot ts D C) a.val.1
      (componentLocalRow ts D C a)) :
    slotNode ts (rowFiberSlot ts a.val (componentIncomingEnter ts D C a)) =
      occurrenceNode ts ⟨a.val.1,(Shapes ts a.val.1).left⟩ := by
  have he : componentIncomingEnter ts D C a =
      (⟨hp.choose,⟨0,Nat.pos_of_ne_zero hp.choose_spec.1⟩⟩ : RowFiber ts a.val) := by
    unfold componentIncomingEnter
    exact dite_eq_left (α := RowFiber ts a.val) hp
  exact (congrArg (fun s : RowFiber ts a.val => slotNode ts (rowFiberSlot ts a.val s)) he).trans
    hp.choose_spec.2

/-- Every non-minimal component block has a genuine incoming row, so its
source-only preferred local root is a row incident to that incoming node. -/
theorem actual_component_local_root_incoming {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (Shapes ts)} (hNo : NoAdjacentFR p)
    (W : OverlapWickWitness p) (C : SquarePhysicalComponent ts (mateVertexCuts ts W))
    (a : SourceComponentRows ts (mateVertexCuts ts W) C)
    (hlt : (componentLeastRow ts (mateVertexCuts ts W) C).val.1.val < a.val.1.val) :
    BlockIncomingRow ts (mateVertexCuts ts W)
      (sourceComponentPhysicalRoot ts (mateVertexCuts ts W) C) a.val.1
      (componentLocalRoot ts (mateVertexCuts ts W) C a) := by
  let D := mateVertexCuts ts W
  let root := sourceComponentPhysicalRoot ts D C
  obtain ⟨_,v,_,hv,_,_,hvadj⟩ := component_has_incoming_row_port ts hNo W root
    (componentLeastRow ts D C) a hlt
  have hex : ∃ r : BlockPhysicalRows ts D root a.val.1, BlockIncomingRow ts D root a.val.1 r := by
    rcases v with ⟨⟨j,b⟩,hb⟩
    change j = a.val.1 at hv
    subst j
    exact ⟨⟨b,hb⟩,hvadj⟩
  exact blockPortRoot_incoming ts D root a.val.1 ⟨componentLocalRow ts D C a⟩ hex

/-- The component data form an actual retained predecessor forest. The
single exceptional row is the source-only least-block component root. -/
theorem chronological_component_source_geometry {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (Shapes ts)} (hNo : NoAdjacentFR p)
    (W : OverlapWickWitness p) (C : SquarePhysicalComponent ts (mateVertexCuts ts W))
    (a : SourceComponentRows ts (mateVertexCuts ts W) C)
    (ha : a ≠ chronologicalComponentRoot ts (mateVertexCuts ts W) C) :
    ∃ b : SourceComponentRows ts (mateVertexCuts ts W) C,
      chronologicalComponentRank ts (mateVertexCuts ts W) C b <
        chronologicalComponentRank ts (mateVertexCuts ts W) C a ∧
      ∃ s : RowFiber ts b.val,
        slotNode ts (rowFiberSlot ts b.val s) =
          slotNode ts (rowFiberSlot ts a.val (chronologicalComponentEnter ts (mateVertexCuts ts W) C a)) ∧
        (.inr (slotNode ts (rowFiberSlot ts a.val
          (chronologicalComponentEnter ts (mateVertexCuts ts W) C a))) : Vertex ts) ∉
          mateVertexCuts ts W := by
  let D := mateVertexCuts ts W
  let root := sourceComponentPhysicalRoot ts D C
  let j := a.val.1
  let aj := componentLocalRow ts D C a
  let a0 := componentLocalRoot ts D C a
  by_cases hlocal : aj = a0
  · have hne : a.val.1 ≠ (componentLeastRow ts D C).val.1 := by
      intro he
      exact ha (eq_chronologicalComponentRoot_of_local_root ts D C a hlocal he)
    have hmin := componentLeastRow_min ts D C a
    have hlt : (componentLeastRow ts D C).val.1.val < a.val.1.val := by
      have hn : a.val.1.val ≠ (componentLeastRow ts D C).val.1.val :=
        fun he => hne (Fin.ext he)
      omega
    have hrootInc := actual_component_local_root_incoming ts hNo W C a hlt
    have haInc : BlockIncomingRow ts D root j aj := by
      rw [hlocal]
      exact hrootInc
    have henter : chronologicalComponentEnter ts D C a = componentIncomingEnter ts D C a := by
      unfold chronologicalComponentEnter
      exact dite_eq_left (α := RowFiber ts a.val) hlocal
    have hnode : slotNode ts (rowFiberSlot ts a.val (chronologicalComponentEnter ts D C a)) =
        occurrenceNode ts ⟨j,(Shapes ts j).left⟩ :=
      (congrArg (fun s : RowFiber ts a.val => slotNode ts (rowFiberSlot ts a.val s)) henter).trans
        (componentIncomingEnter_node ts D C a haInc)
    obtain ⟨b,_,hb,_,hret,hbadj,_⟩ := component_has_incoming_row_port ts hNo W root
      (componentLeastRow ts D C) a hlt
    obtain ⟨c,hindex,hcircle⟩ := hbadj
    let s : RowFiber ts b.val := ⟨c,⟨0,Nat.pos_of_ne_zero hindex⟩⟩
    refine ⟨b,?_,s,?_,?_⟩
    · apply chronologicalComponentRank_lt_of_block_lt
      change b.val.1.val + 1 = a.val.1.val at hb
      omega
    · exact hcircle.trans hnode.symm
    · rw [hnode]
      exact hret
  · obtain ⟨b,hrank,_,s,hnode,hret⟩ :=
      blockFixedSourceEnter_spec ts hNo W root j a0 aj hlocal
    let bg := componentRowOfLocal ts D C j b
    have henter : chronologicalComponentEnter ts D C a =
        blockFixedSourceEnter ts D root j a0 aj := by
      unfold chronologicalComponentEnter
      exact dite_eq_right (α := RowFiber ts a.val) hlocal
    have henterNode : slotNode ts (rowFiberSlot ts a.val (chronologicalComponentEnter ts D C a)) =
        slotNode ts (rowFiberSlot ts ⟨j,aj.val⟩ (blockFixedSourceEnter ts D root j a0 aj)) := by
      calc
        _ = slotNode ts (rowFiberSlot ts a.val (blockFixedSourceEnter ts D root j a0 aj)) :=
          congrArg (fun s : RowFiber ts a.val => slotNode ts (rowFiberSlot ts a.val s)) henter
        _ = _ := rfl
    refine ⟨bg,?_,s,?_,?_⟩
    · change j.val * (chronologicalComponentRankBound ts D C + 1) +
          blockFixedSourceRank ts D root j a0 b <
        j.val * (chronologicalComponentRankBound ts D C + 1) +
          blockFixedSourceRank ts D root j a0 aj
      exact Nat.add_lt_add_left hrank _
    · exact hnode.trans henterNode.symm
    · rw [henterNode]
      exact hret

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
