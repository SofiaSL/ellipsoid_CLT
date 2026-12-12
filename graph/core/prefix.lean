import graph.core.prefix_local_bfs
import graph.core.chronological_global_forest

/-!
# Prefix

This module collects the following parts, each in its own section:

- `prefix_local_forest`: Prefix-local forest data and actual component seed injection
- `prefix_seed_budget`: Actual seed budget for the block-local prefix forest
- `prefix_raw_data`: Literal raw addresses for the prefix-local source forest
-/

/-! ## `prefix_local_forest` -/

section

/-!
# Prefix-local forest data and actual component seed injection

A block's row forest is computed from that block's shape and the pullback
of the literal cut.  A local component root uses its incoming trace port
exactly when a retained row in the preceding block meets that port.  Other
local roots use one seed.  The data never choose a global component root.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

noncomputable def prefixBlockCut {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts)) (j : Fin k) :
    Finset (Shapes ts j).Vertex := Finset.univ.filter (fun v => localVertex ts j v ∈ D)

@[simp] theorem mem_prefixBlockCut {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts)) (j : Fin k)
    (v : (Shapes ts j).Vertex) : v ∈ prefixBlockCut ts D j ↔ localVertex ts j v ∈ D := by
  constructor
  · intro h; exact (Finset.mem_filter.mp h).2
  · intro h; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩

noncomputable def prefixLocalRow {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (b : SquareOccurrence (Shapes ts)) (hb : (.inl b : Vertex ts) ∉ D) :
    PrefixLocal.Rows (Shapes ts b.1) (prefixBlockCut ts D b.1) :=
  ⟨b.2,fun h => hb ((mem_prefixBlockCut ts D b.1 (.inl b.2)).mp h)⟩

/-- Only the immediately preceding block can witness this test.  Its
entering circle is fixed even when several original slots meet that node. -/
def PrefixIncoming {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (b : SquareOccurrence (Shapes ts)) : Prop :=
  ∃ u : SquareOccurrence (Shapes ts), u.1.val + 1 = b.1.val ∧
    (.inl u : Vertex ts) ∉ D ∧
    (.inr (occurrenceNode ts ⟨b.1,(Shapes ts b.1).left⟩) : Vertex ts) ∉ D ∧
    Adjacent ts (.inl u) (.inr (occurrenceNode ts ⟨b.1,(Shapes ts b.1).left⟩)) ∧
    (Shapes ts b.1).index b.2 (Shapes ts b.1).left ≠ 0

noncomputable def prefixLocalRoot {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (b : SquareOccurrence (Shapes ts)) : Fin (Shapes ts b.1).squares :=
  if hb : (.inl b : Vertex ts) ∉ D then
    (PrefixLocal.root _ _ (prefixLocalRow ts D b hb)).val else b.2

noncomputable def prefixLocalRank {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (b : SquareOccurrence (Shapes ts)) : ℕ :=
  if hb : (.inl b : Vertex ts) ∉ D then
    PrefixLocal.rank _ _ (prefixLocalRow ts D b hb) else 0

noncomputable def prefixLocalEnter {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (b : SquareOccurrence (Shapes ts)) : RowFiber ts b :=
  if hb : (.inl b : Vertex ts) ∉ D then
    if hi : PrefixIncoming ts D b then
      ⟨(Shapes ts b.1).left,⟨0,Nat.pos_of_ne_zero hi.choose_spec.2.2.2.2⟩⟩
    else PrefixLocal.enter _ _ (fun a => (rowFiberNumbering ts ⟨b.1,a⟩).symm 0)
      (prefixLocalRow ts D b hb)
  else (rowFiberNumbering ts b).symm 0

noncomputable def prefixSeedRows {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts)) :
    Finset (SquareOccurrence (Shapes ts)) := Finset.univ.filter (fun b =>
      (.inl b : Vertex ts) ∉ D ∧ b.2 = prefixLocalRoot ts D b ∧ ¬PrefixIncoming ts D b)

noncomputable def prefixRankBound {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts)) : ℕ :=
  ∑ b : SquareOccurrence (Shapes ts), prefixLocalRank ts D b

noncomputable def prefixRank {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (b : SquareOccurrence (Shapes ts)) : ℕ :=
  b.1.val * (prefixRankBound ts D + 1) + prefixLocalRank ts D b

theorem prefixLocalRank_le_bound {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (b : SquareOccurrence (Shapes ts)) : prefixLocalRank ts D b ≤ prefixRankBound ts D :=
  Finset.single_le_sum (f := prefixLocalRank ts D) (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)

theorem prefixRank_lt_of_block_lt {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (a b : SquareOccurrence (Shapes ts)) (hab : a.1.val < b.1.val) :
    prefixRank ts D a < prefixRank ts D b := by
  let B := prefixRankBound ts D
  have ha := prefixLocalRank_le_bound ts D a
  change prefixLocalRank ts D a ≤ B at ha
  have hblocks : a.1.val + 1 ≤ b.1.val := hab
  unfold prefixRank
  change a.1.val * (B+1) + prefixLocalRank ts D a <
    b.1.val * (B+1) + prefixLocalRank ts D b
  calc
    _ ≤ a.1.val * (B+1) + B := Nat.add_le_add_left ha _
    _ < (a.1.val + 1) * (B+1) := by rw [Nat.add_mul,Nat.one_mul]; omega
    _ ≤ b.1.val * (B+1) := Nat.mul_le_mul_right _ hblocks
    _ ≤ _ := Nat.le_add_right _ _

/-- The global scale affects no comparison: only block indices and the
current block's canonical local data determine source order. -/
theorem prefixRank_lt_iff {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (a b : SquareOccurrence (Shapes ts)) :
    prefixRank ts D a < prefixRank ts D b ↔
      a.1.val < b.1.val ∨ (a.1 = b.1 ∧ prefixLocalRank ts D a < prefixLocalRank ts D b) := by
  constructor
  · intro h
    by_cases hlt : a.1.val < b.1.val
    · exact Or.inl hlt
    · by_cases he : a.1 = b.1
      · right
        refine ⟨he,?_⟩
        unfold prefixRank at h
        rw [he] at h
        exact Nat.lt_of_add_lt_add_left h
      · have hv : a.1.val ≠ b.1.val := fun hv => he (Fin.ext hv)
        exact False.elim (lt_asymm h (prefixRank_lt_of_block_lt ts D b a (by omega)))
  · rintro (h | ⟨he,h⟩)
    · exact prefixRank_lt_of_block_lt ts D a b h
    · unfold prefixRank
      rw [he]
      exact Nat.add_lt_add_left h _

theorem prefixBoundaryAdjacent_row_zero {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (a : SquareOccurrence (Shapes ts))
    (j : Fin k) (ha : Adjacent ts (.inl a)
      (.inr (occurrenceNode ts ⟨j,(Shapes ts j).left⟩))) : a.2.val = 0 := by
  obtain ⟨c,hc,hn⟩ := ha
  have hboundary : c = (Shapes ts a.1).left ∨ c = (Shapes ts a.1).right := by
    have hout : occurrenceNode ts ⟨j,(Shapes ts j).left⟩ =
        .inr ((successorEquiv k).symm j) := by
      unfold occurrenceNode
      rw [dite_eq_left rfl]
    rw [hout] at hn
    rcases (occurrenceNode_outgoing_iff ts ⟨a.1,c⟩ _).mp hn with h | h
    · right
      apply Fin.ext
      exact congrArg (fun z : CircleOccurrence (Shapes ts) => z.2.val) h
    · left
      apply Fin.ext
      exact congrArg (fun z : CircleOccurrence (Shapes ts) => z.2.val) h
  have hidx := Cactus.encode_rootedBoundary (ts a.1) a.2.val
  rcases hboundary with h | h
  · subst c
    have hi := hidx.1
    change (Shapes ts a.1).index a.2 (Shapes ts a.1).left =
      if a.2.val = 0 then 1 else 0 at hi
    by_contra hz
    simp only [hi,ite_eq_right hz,ne_eq,not_true_eq_false] at hc
  · subst c
    have hi := hidx.2
    change (Shapes ts a.1).index a.2 (Shapes ts a.1).right =
      if a.2.val = 0 then 1 else 0 at hi
    by_contra hz
    simp only [hi,ite_eq_right hz,ne_eq,not_true_eq_false] at hc

/-- Any row incident to the incoming boundary is the least raw row in
its local component. This proof uses only the encoded boundary index. -/
theorem prefixIncoming_is_local_root {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (b : SquareOccurrence (Shapes ts)) (hb : (.inl b : Vertex ts) ∉ D)
    (hi : PrefixIncoming ts D b) : b.2 = prefixLocalRoot ts D b := by
  have hzero : b.2.val = 0 := by
    have hidx := (Cactus.encode_rootedBoundary (ts b.1) b.2.val).1
    change (Shapes ts b.1).index b.2 (Shapes ts b.1).left =
      if b.2.val = 0 then 1 else 0 at hidx
    by_contra hz
    have hn := hi.choose_spec.2.2.2.2
    simp only [hidx,ite_eq_right hz,ne_eq,not_true_eq_false] at hn
  have hle := PrefixLocal.root_le _ _ (prefixLocalRow ts D b hb) _ Relation.ReflTransGen.refl
  have hroot : prefixLocalRoot ts D b =
      (PrefixLocal.root _ _ (prefixLocalRow ts D b hb)).val := by
    unfold prefixLocalRoot
    exact dite_eq_left (α := Fin (Shapes ts b.1).squares) hb
  rw [hroot]
  apply Fin.ext
  have hv : (PrefixLocal.root _ _ (prefixLocalRow ts D b hb)).val.val ≤ b.2.val := hle
  omega

/-- Every nonseed regular row has an actual retained predecessor: a
lower local BFS row, or a row in the immediately preceding block. -/
theorem prefix_source_geometry {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (a : SquareOccurrence (Shapes ts)) (ha : (.inl a : Vertex ts) ∉ D)
    (hseed : a ∉ prefixSeedRows ts D) :
    ∃ b : SquareOccurrence (Shapes ts), (.inl b : Vertex ts) ∉ D ∧
      prefixRank ts D b < prefixRank ts D a ∧
      ∃ c : CircleNode ts, (.inr c : Vertex ts) ∉ D ∧
        Adjacent ts (.inl b) (.inr c) ∧
        slotNode ts (rowFiberSlot ts a (prefixLocalEnter ts D a)) = c := by
  by_cases hi : PrefixIncoming ts D a
  · have hi' := hi
    obtain ⟨b,hba,hb,hc,hbc,hai⟩ := hi'
    refine ⟨b,hb,prefixRank_lt_of_block_lt ts D b a (by omega),
      occurrenceNode ts ⟨a.1,(Shapes ts a.1).left⟩,hc,hbc,?_⟩
    have he : prefixLocalEnter ts D a =
        (⟨(Shapes ts a.1).left,⟨0,Nat.pos_of_ne_zero hai⟩⟩ : RowFiber ts a) := by
      unfold prefixLocalEnter
      exact (dite_eq_left (α := RowFiber ts a) ha).trans
        (dite_eq_left (α := RowFiber ts a) hi)
    exact congrArg (fun s : RowFiber ts a => slotNode ts (rowFiberSlot ts a s)) he
  · have hroot : a.2 ≠ prefixLocalRoot ts D a := by
      intro he
      exact hseed (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha,he,hi⟩)
    have hlocal : prefixLocalRow ts D a ha ≠
        PrefixLocal.root _ _ (prefixLocalRow ts D a ha) := by
      intro he
      apply hroot
      unfold prefixLocalRoot
      rw [dite_eq_left ha]
      exact congrArg Subtype.val he
    let fallback := fun b : Fin (Shapes ts a.1).squares =>
      (rowFiberNumbering ts ⟨a.1,b⟩).symm 0
    obtain ⟨hc,b,hr,hbi⟩ := PrefixLocal.enter_spec _ _ fallback (prefixLocalRow ts D a ha) hlocal
    have hb : (.inl (⟨a.1,b.val⟩ : SquareOccurrence (Shapes ts)) : Vertex ts) ∉ D :=
      fun hm => b.property ((mem_prefixBlockCut ts D a.1 (.inl b.val)).mpr hm)
    have henter : prefixLocalEnter ts D a =
        PrefixLocal.enter _ _ fallback (prefixLocalRow ts D a ha) := by
      unfold prefixLocalEnter
      exact (dite_eq_left (α := RowFiber ts a) ha).trans
        (dite_eq_right (α := RowFiber ts a) hi)
    let c := (PrefixLocal.enter _ _ fallback (prefixLocalRow ts D a ha)).1
    have hret : (.inr (occurrenceNode ts ⟨a.1,c⟩) : Vertex ts) ∉ D :=
      fun hm => hc ((mem_prefixBlockCut ts D a.1 (.inr c)).mpr hm)
    have hrank : prefixLocalRank ts D ⟨a.1,b.val⟩ < prefixLocalRank ts D a := by
      unfold prefixLocalRank
      rw [dite_eq_left hb,dite_eq_left ha]
      exact hr
    refine ⟨⟨a.1,b.val⟩,hb,(prefixRank_lt_iff ts D _ a).mpr (Or.inr ⟨rfl,hrank⟩),
      occurrenceNode ts ⟨a.1,c⟩,hret,⟨c,hbi,rfl⟩,?_⟩
    exact congrArg (fun s : RowFiber ts a => slotNode ts (rowFiberSlot ts a s)) henter

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `prefix_seed_budget` -/

section

/-!
# Actual seed budget for the block-local prefix forest

The block-local forest introduces no extra component seeds. Clamp
localization identifies the local connected rows of each actual physical
component. Every later block in such a component has a retained incoming
port, so its least local row uses that already decoded predecessor.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

private theorem prefix_local_connected_of_component {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (Shapes ts)} (hNo : NoAdjacentFR p)
    (W : OverlapWickWitness p) (root : TraceCut.Retained (mateVertexCuts ts W))
    (j : Fin k) (a b : BlockPhysicalRows ts (mateVertexCuts ts W) root j) :
    PrefixLocal.Connected (Shapes ts j) (prefixBlockCut ts (mateVertexCuts ts W) j)
      (prefixLocalRow ts (mateVertexCuts ts W) ⟨j,a.val⟩ a.property.choose)
      (prefixLocalRow ts (mateVertexCuts ts W) ⟨j,b.val⟩ b.property.choose) := by
  have hp := actual_block_physical_rows_connected ts hNo W root j a b
  induction hp with
  | refl => exact .refl
  | @tail u v hp huv ih =>
    apply ih.tail
    obtain ⟨hne,c,hc,hu,hv⟩ := huv
    refine ⟨?_,c,?_,hu,hv⟩
    · intro he
      apply hne
      apply Subtype.ext
      exact congrArg (fun z : PrefixLocal.Rows (Shapes ts j)
        (prefixBlockCut ts (mateVertexCuts ts W) j) => z.val) he
    · intro hm
      exact hc ((mem_prefixBlockCut ts (mateVertexCuts ts W) j (.inr c)).mp hm)

/-- In one actual component, two local seed roots of the same original
block have the same raw row. -/
private theorem prefix_seeds_same_block_eq {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (Shapes ts)} (hNo : NoAdjacentFR p)
    (W : OverlapWickWitness p) (root : TraceCut.Retained (mateVertexCuts ts W))
    (j : Fin k) (a b : BlockPhysicalRows ts (mateVertexCuts ts W) root j)
    (ha : a.val = prefixLocalRoot ts (mateVertexCuts ts W) ⟨j,a.val⟩)
    (hb : b.val = prefixLocalRoot ts (mateVertexCuts ts W) ⟨j,b.val⟩) : a = b := by
  have hc := prefix_local_connected_of_component ts hNo W root j a b
  have hr := congrArg Subtype.val (PrefixLocal.root_eq_of_connected _ _ hc)
  have hrootA : prefixLocalRoot ts (mateVertexCuts ts W) ⟨j,a.val⟩ =
      (PrefixLocal.root _ _ (prefixLocalRow ts (mateVertexCuts ts W)
        ⟨j,a.val⟩ a.property.choose)).val := by
    unfold prefixLocalRoot
    exact dite_eq_left (α := Fin (Shapes ts j).squares) a.property.choose
  have hrootB : prefixLocalRoot ts (mateVertexCuts ts W) ⟨j,b.val⟩ =
      (PrefixLocal.root _ _ (prefixLocalRow ts (mateVertexCuts ts W)
        ⟨j,b.val⟩ b.property.choose)).val := by
    unfold prefixLocalRoot
    exact dite_eq_left (α := Fin (Shapes ts j).squares) b.property.choose
  exact Subtype.ext (ha.trans (hrootA.trans (hr.trans (hrootB.symm.trans hb.symm))))

/-- A least local row in a later component block is row zero and has an
actual immediately preceding retained row at its incoming boundary. -/
private theorem prefix_local_root_incoming_of_earlier {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (Shapes ts)} (hNo : NoAdjacentFR p)
    (W : OverlapWickWitness p) (root : TraceCut.Retained (mateVertexCuts ts W))
    (a b : ComponentRow ts (mateVertexCuts ts W) root)
    (hab : a.val.1.val < b.val.1.val)
    (hbroot : b.val.2 = prefixLocalRoot ts (mateVertexCuts ts W) b.val) :
    PrefixIncoming ts (mateVertexCuts ts W) b.val := by
  let D := mateVertexCuts ts W
  obtain ⟨u,v,hu,hv,hret,hua,hva⟩ := component_has_incoming_row_port ts hNo W root a b hab
  have hvzero : v.val.2.val = 0 := prefixBoundaryAdjacent_row_zero ts v.val b.val.1 hva
  have hzero : b.val.2.val = 0 := by
    rcases b with ⟨⟨j,r⟩,hb⟩
    rcases v with ⟨⟨l,s⟩,hvprop⟩
    change l = j at hv
    subst l
    let br : BlockPhysicalRows ts D root j := ⟨r,hb⟩
    let vr : BlockPhysicalRows ts D root j := ⟨s,hvprop⟩
    have hconn := prefix_local_connected_of_component ts hNo W root j br vr
    have hmin := PrefixLocal.root_le _ _
      (prefixLocalRow ts D ⟨j,r⟩ hb.choose)
      (prefixLocalRow ts D ⟨j,s⟩ hvprop.choose) hconn
    have hroot : prefixLocalRoot ts D ⟨j,r⟩ =
        (PrefixLocal.root _ _ (prefixLocalRow ts D ⟨j,r⟩ hb.choose)).val := by
      unfold prefixLocalRoot
      exact dite_eq_left (α := Fin (Shapes ts j).squares) hb.choose
    have hval : r.val ≤ s.val := by
      change (PrefixLocal.root _ _ (prefixLocalRow ts D ⟨j,r⟩ hb.choose)).val.val ≤ s.val at hmin
      rw [← hroot,← hbroot] at hmin
      exact hmin
    change s.val = 0 at hvzero
    change r.val = 0
    omega
  have hidx := (Cactus.encode_rootedBoundary (ts b.val.1) b.val.2.val).1
  change (Shapes ts b.val.1).index b.val.2 (Shapes ts b.val.1).left =
    if b.val.2.val = 0 then 1 else 0 at hidx
  refine ⟨u.val,hu,u.property.choose,hret,hua,?_⟩
  rw [hidx,ite_eq_left hzero]
  decide

/-- Literal local seed rows inject into the ALREADY budgeted actual
physical components; no labels for local components or their positions
are stored in the decoder. -/
theorem prefixSeedRows_card_le_components {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (Shapes ts)} (hNo : NoAdjacentFR p)
    (W : OverlapWickWitness p) :
    (prefixSeedRows ts (mateVertexCuts ts W)).card ≤
      Nat.card (PhysicalComponent ts (mateVertexCuts ts W)) := by
  let D := mateVertexCuts ts W
  let f : prefixSeedRows ts D → PhysicalComponent ts D := fun a =>
    retainedRowClass ts D ⟨a.val,(Finset.mem_filter.mp a.property).2.1⟩
  have hf : Function.Injective f := by
    intro a b hab
    obtain ⟨ha,haroot,haIn⟩ := (Finset.mem_filter.mp a.property).2
    obtain ⟨hb,hbroot,hbIn⟩ := (Finset.mem_filter.mp b.property).2
    have hp : Relation.ReflTransGen (TraceCut.retainedStep (Adjacent ts) D)
        ⟨.inl a.val,ha⟩ ⟨.inl b.val,hb⟩ := Quotient.exact hab
    let root : TraceCut.Retained D := ⟨.inl a.val,ha⟩
    let ar : ComponentRow ts D root := ⟨a.val,ha,.refl⟩
    let br : ComponentRow ts D root := ⟨b.val,hb,hp⟩
    have hblock : a.val.1 = b.val.1 := by
      by_contra hne
      have hval : a.val.1.val ≠ b.val.1.val := fun he => hne (Fin.ext he)
      rcases lt_or_gt_of_ne hval with hlt | hlt
      · exact hbIn (prefix_local_root_incoming_of_earlier ts hNo W root ar br hlt hbroot)
      · exact haIn (prefix_local_root_incoming_of_earlier ts hNo W root br ar hlt haroot)
    apply Subtype.ext
    rcases a with ⟨⟨i,r⟩,ha'⟩
    rcases b with ⟨⟨j,s⟩,hb'⟩
    change i = j at hblock
    subst j
    have hrows : (⟨r,ar.property⟩ : BlockPhysicalRows ts D root i) = ⟨s,br.property⟩ :=
      prefix_seeds_same_block_eq ts hNo W root i _ _ haroot hbroot
    exact congrArg (fun q : BlockPhysicalRows ts D root i =>
      (⟨i,q.val⟩ : SquareOccurrence (Shapes ts))) hrows
  have hc := Nat.card_le_card_of_injective f hf
  rw [Nat.card_eq_fintype_card (α := prefixSeedRows ts D),Fintype.card_coe] at hc
  exact hc

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `prefix_raw_data` -/

section

/-!
# Literal raw addresses for the prefix-local source forest

A block cut is represented by raw square/circle indices.  Its local forest
can be reconstructed from this finite set and the revealed tree.  The
incoming-port test uses only raw metadata of the current and previous
blocks, including when the current R tree has not yet been revealed.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.PrefixLocal

def rawVertex (τ : BipartiteShape) : τ.Vertex → ℕ ⊕ ℕ :=
  Sum.map Fin.val Fin.val

theorem rawVertex_injective (τ : BipartiteShape) : Function.Injective (rawVertex τ) := by
  intro a b h
  cases a with
  | inl a =>
    cases b with
    | inl b => exact congrArg Sum.inl (Fin.ext (Sum.inl.inj h))
    | inr b =>
      change (Sum.inl a.val : ℕ ⊕ ℕ) = Sum.inr b.val at h
      cases h
  | inr a =>
    cases b with
    | inl b =>
      change (Sum.inr a.val : ℕ ⊕ ℕ) = Sum.inl b.val at h
      cases h
    | inr b => exact congrArg Sum.inr (Fin.ext (Sum.inr.inj h))

noncomputable def rawCut (τ : BipartiteShape) (E : Finset τ.Vertex) : Finset (ℕ ⊕ ℕ) :=
  E.image (rawVertex τ)

noncomputable def cutOfRaw (τ : BipartiteShape) (K : Finset (ℕ ⊕ ℕ)) : Finset τ.Vertex :=
  Finset.univ.filter (fun v => rawVertex τ v ∈ K)

theorem mem_rawCut_iff (τ : BipartiteShape) (E : Finset τ.Vertex) (v : τ.Vertex) :
    rawVertex τ v ∈ rawCut τ E ↔ v ∈ E := by
  constructor
  · intro h
    obtain ⟨w,hw,he⟩ := Finset.mem_image.mp h
    exact rawVertex_injective τ he ▸ hw
  · intro h
    exact Finset.mem_image.mpr ⟨v,h,rfl⟩

@[simp] theorem cutOfRaw_rawCut (τ : BipartiteShape) (E : Finset τ.Vertex) :
    cutOfRaw τ (rawCut τ E) = E := by
  ext v
  constructor
  · intro h
    exact (mem_rawCut_iff τ E v).mp (Finset.mem_filter.mp h).2
  · intro h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(mem_rawCut_iff τ E v).mpr h⟩

end EllipsoidFitting.Graph.OriginalEstimatesProof.PrefixLocal

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

noncomputable def prefixRawCuts {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts)) (j : Fin k) :
    Finset (ℕ ⊕ ℕ) := PrefixLocal.rawCut (Shapes ts j) (prefixBlockCut ts D j)

@[simp] theorem mem_prefixRawCuts_iff {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts)) (j : Fin k)
    (v : (Shapes ts j).Vertex) :
    PrefixLocal.rawVertex (Shapes ts j) v ∈ prefixRawCuts ts D j ↔ localVertex ts j v ∈ D :=
  (PrefixLocal.mem_rawCut_iff _ _ v).trans (mem_prefixBlockCut ts D j v)

noncomputable def prefixBoundaryRow {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (j : Fin k) : SquareOccurrence (Shapes ts) :=
  ⟨j,⟨0,by
    change 0 < (Cactus.encode (ts j)).squares
    rw [Cactus.encode_squares]
    exact (ts j).cost_pos⟩⟩

/-- A metadata-only incoming test: raw row0, raw incoming circle0,
and the immediately preceding block's raw row0. -/
def RawPrefixIncoming {k : ℕ} (K : Fin k → Finset (ℕ ⊕ ℕ)) (j : Fin k) (r : ℕ) : Prop :=
  r = 0 ∧ (.inr 0 : ℕ ⊕ ℕ) ∉ K j ∧
    ∃ i : Fin k, i.val + 1 = j.val ∧ (.inl 0 : ℕ ⊕ ℕ) ∉ K i

theorem prefixIncoming_iff_raw {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (b : SquareOccurrence (Shapes ts)) :
    PrefixIncoming ts D b ↔ RawPrefixIncoming (prefixRawCuts ts D) b.1 b.2.val := by
  constructor
  · rintro ⟨u,hu,huD,hleft,hadj,hidx⟩
    have hbzero : b.2.val = 0 :=
      prefixBoundaryAdjacent_row_zero ts b b.1 ⟨(Shapes ts b.1).left,hidx,rfl⟩
    have huzero := prefixBoundaryAdjacent_row_zero ts u b.1 hadj
    refine ⟨hbzero,?_,u.1,hu,?_⟩
    · have hraw := (mem_prefixRawCuts_iff ts D b.1 (.inr (Shapes ts b.1).left)).not
      change ((.inr 0 : ℕ ⊕ ℕ) ∉ prefixRawCuts ts D b.1 ↔ _) at hraw
      exact hraw.mpr hleft
    · have heq : prefixBoundaryRow ts u.1 = u := by
        rcases u with ⟨i,r⟩
        have hr : (prefixBoundaryRow ts i).2 = r := Fin.ext huzero.symm
        exact congrArg (fun a : Fin (Shapes ts i).squares =>
          (⟨i,a⟩ : SquareOccurrence (Shapes ts))) hr
      have hraw := (mem_prefixRawCuts_iff ts D u.1 (.inl (prefixBoundaryRow ts u.1).2)).not
      change ((.inl 0 : ℕ ⊕ ℕ) ∉ prefixRawCuts ts D u.1 ↔
        (.inl (prefixBoundaryRow ts u.1) : Vertex ts) ∉ D) at hraw
      exact hraw.mpr (heq.symm ▸ huD)
  · rintro ⟨hbzero,hleft,i,hi,hiD⟩
    let u := prefixBoundaryRow ts i
    have hnext : nextIndex i = b.1 := by
      apply Fin.ext
      change (i.val + 1) % k = b.1.val
      have hiLt : i.val + 1 < k := by omega
      rw [Nat.mod_eq_of_lt hiLt]
      exact hi
    have huD : (.inl u : Vertex ts) ∉ D := by
      have hraw := (mem_prefixRawCuts_iff ts D i (.inl u.2)).not
      change ((.inl 0 : ℕ ⊕ ℕ) ∉ prefixRawCuts ts D i ↔ (.inl u : Vertex ts) ∉ D) at hraw
      exact hraw.mp hiD
    have hleftD : (.inr (occurrenceNode ts ⟨b.1,(Shapes ts b.1).left⟩) : Vertex ts) ∉ D := by
      have hraw := (mem_prefixRawCuts_iff ts D b.1 (.inr (Shapes ts b.1).left)).not
      change ((.inr 0 : ℕ ⊕ ℕ) ∉ prefixRawCuts ts D b.1 ↔ _) at hraw
      exact hraw.mp hleft
    have huindex := (Cactus.encode_rootedBoundary (ts i) u.2.val).2
    change (Shapes ts i).index u.2 (Shapes ts i).right = 1 at huindex
    have hnode : occurrenceNode ts ⟨i,(Shapes ts i).right⟩ =
        occurrenceNode ts ⟨b.1,(Shapes ts b.1).left⟩ := by
      have htrace := localVertex_trace_glue ts i
      change (Sum.inr (occurrenceNode ts ⟨i,(Shapes ts i).right⟩) : Vertex ts) = _ at htrace
      rw [hnext] at htrace
      exact Sum.inr.inj htrace
    have hbindex := (Cactus.encode_rootedBoundary (ts b.1) b.2.val).1
    change (Shapes ts b.1).index b.2 (Shapes ts b.1).left =
      if b.2.val = 0 then 1 else 0 at hbindex
    have huPos : (Shapes ts i).index u.2 (Shapes ts i).right ≠ 0 :=
      fun hzero => Nat.one_ne_zero (huindex.symm.trans hzero)
    refine ⟨u,hi,huD,hleftD,⟨(Shapes ts i).right,huPos,hnode⟩,?_⟩
    rw [hbindex,ite_eq_left hbzero]
    decide

/-- Equal raw cuts make the unrevealed-tree incoming test identical. -/
theorem rawPrefixIncoming_congr {k : ℕ} (K L : Fin k → Finset (ℕ ⊕ ℕ))
    (j : Fin k) (r : ℕ) (h : ∀ i, i.val ≤ j.val → K i = L i) :
    RawPrefixIncoming K j r ↔ RawPrefixIncoming L j r := by
  unfold RawPrefixIncoming
  rw [h j (le_refl _)]
  constructor
  · rintro ⟨hr,hj,i,hi,hiK⟩
    exact ⟨hr,hj,i,hi,by simpa only [h i (by omega)] using hiK⟩
  · rintro ⟨hr,hj,i,hi,hiL⟩
    exact ⟨hr,hj,i,hi,by simpa only [h i (by omega)] using hiL⟩

/-- When row0 is selected before its tree is revealed, its source address
is the literal left boundary and Hermite ordinal0. -/
noncomputable def prefixZeroSlot {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (b : SquareOccurrence (Shapes ts))
    (hz : b.2.val = 0) : RowFiber ts b :=
  ⟨(Shapes ts b.1).left,⟨0,by
    have hi := (Cactus.encode_rootedBoundary (ts b.1) b.2.val).1
    change (Shapes ts b.1).index b.2 (Shapes ts b.1).left =
      if b.2.val = 0 then 1 else 0 at hi
    rw [hi,ite_eq_left hz]
    decide⟩⟩

noncomputable def prefixCanonicalEnter {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (b : SquareOccurrence (Shapes ts)) : RowFiber ts b :=
  if hz : b.2.val = 0 then prefixZeroSlot ts b hz else prefixLocalEnter ts D b

@[simp] theorem prefixCanonicalEnter_zero_raw {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (b : SquareOccurrence (Shapes ts)) (hz : b.2.val = 0) :
    ((prefixCanonicalEnter ts D b).1.val,(prefixCanonicalEnter ts D b).2.val) = (0,0) := by
  unfold prefixCanonicalEnter
  rw [dite_eq_left hz]
  rfl

/-- Changing a component seed's default slot changes no nonseed forest
edge. Row0 nonseeds have precisely the raw incoming port proved above. -/
theorem prefixCanonicalEnter_eq_of_not_seed {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (b : SquareOccurrence (Shapes ts)) (hb : (.inl b : Vertex ts) ∉ D)
    (hs : b ∉ prefixSeedRows ts D) : prefixCanonicalEnter ts D b = prefixLocalEnter ts D b := by
  by_cases hz : b.2.val = 0
  · have hroot : b.2 = prefixLocalRoot ts D b := by
      have hle := PrefixLocal.root_le _ _ (prefixLocalRow ts D b hb) _ Relation.ReflTransGen.refl
      unfold prefixLocalRoot
      rw [dite_eq_left hb]
      apply Fin.ext
      have hv : (PrefixLocal.root _ _ (prefixLocalRow ts D b hb)).val.val ≤ b.2.val := hle
      omega
    have hi : PrefixIncoming ts D b := by
      by_contra hn
      exact hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb,hroot,hn⟩)
    have he : prefixLocalEnter ts D b = prefixZeroSlot ts b hz := by
      unfold prefixLocalEnter
      exact (dite_eq_left (α := RowFiber ts b) hb).trans
        (dite_eq_left (α := RowFiber ts b) hi)
    unfold prefixCanonicalEnter
    rw [dite_eq_left hz]
    exact he.symm
  · exact dite_eq_right (α := RowFiber ts b) hz

theorem prefix_canonical_source_geometry {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (a : SquareOccurrence (Shapes ts)) (ha : (.inl a : Vertex ts) ∉ D)
    (hseed : a ∉ prefixSeedRows ts D) :
    ∃ b : SquareOccurrence (Shapes ts), (.inl b : Vertex ts) ∉ D ∧
      prefixRank ts D b < prefixRank ts D a ∧
      ∃ c : CircleNode ts, (.inr c : Vertex ts) ∉ D ∧
        Adjacent ts (.inl b) (.inr c) ∧
        slotNode ts (rowFiberSlot ts a (prefixCanonicalEnter ts D a)) = c := by
  rw [prefixCanonicalEnter_eq_of_not_seed ts D a ha hseed]
  exact prefix_source_geometry ts D a ha hseed

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
