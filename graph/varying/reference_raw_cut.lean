import graph.varying.word
import graph.core.prefix_raw_state
import graph.critical.reference_owner_budget
import graph.varying.last_circle_history
import graph.core.prefix

/-!
# Reference raw cut

This module collects the following parts, each in its own section:

- `raw_pair_state`: Literal decoded-row state extension by one actual joint row pair
- `reference_raw_cut`: Reference physical cuts determine every raw local cut across words
-/

/-! ## `raw_pair_state` -/

section

/-! # Literal decoded-row state extension by one actual joint row pair -/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

def RawMatesAgree {k : ℕ} (ts us : Fin k → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (Shapes ts)} {q : TraceOverlapPattern (Shapes us)}
    (W : OverlapWickWitness p) (V : OverlapWickWitness q) (S : Finset (RawRow k)) : Prop :=
  ∀ (x : FourierSlotOccurrence (Shapes ts)) (y : FourierSlotOccurrence (Shapes us)),
    rawSlot x = rawSlot y → rawRow (slotSquare ts x) ∈ S →
      rawSlot (W.mate x) = rawSlot (V.mate y)

private theorem rowFiberSlot_exists_of_rawRow {k : ℕ}
    {ts : Fin k → Quantitative.DerivationTree} (a : SquareOccurrence (Shapes ts))
    (x : FourierSlotOccurrence (Shapes ts)) (hx : rawRow (slotSquare ts x) = rawRow a) :
    ∃ s : RowFiber ts a, rowFiberSlot ts a s = x := by
  rcases a with ⟨i,r⟩
  rcases x with ⟨⟨j,⟨t,c⟩⟩,n⟩
  have hji : j = i := congrArg Prod.fst hx
  subst j
  have htr : t = r := Fin.ext (congrArg Prod.snd hx)
  subst t
  exact ⟨⟨c,n⟩,rfl⟩

private theorem rawRow_slotSquare_eq_of_rawSlot {k : ℕ}
    {ts us : Fin k → Quantitative.DerivationTree}
    (x : FourierSlotOccurrence (Shapes ts)) (y : FourierSlotOccurrence (Shapes us))
    (he : rawSlot x = rawSlot y) : rawRow (slotSquare ts x) = rawRow (slotSquare us y) :=
  Prod.ext (congrArg (fun z : RawSlot k => z.1) he)
    (congrArg (fun z : RawSlot k => z.2.1) he)

/-- One complete actual source row and involutivity extend decoded mate
agreement to both rows of the joint pair, across different tree words. -/
theorem RawMatesAgree.extend_pair {k : ℕ}
    {ts us : Fin k → Quantitative.DerivationTree}
    {p : TraceOverlapPattern (Shapes ts)} {q : TraceOverlapPattern (Shapes us)}
    {W : OverlapWickWitness p} {V : OverlapWickWitness q} {S : Finset (RawRow k)}
    (hS : RawMatesAgree ts us W V S)
    (a : SquareOccurrence (Shapes ts)) (b : SquareOccurrence (Shapes us))
    (ha : RegularSquare ts p a) (hrow : rawRow a = rawRow b)
    (htree : ts a.1 = us b.1)
    (hpartner : rawRow (squareMate ts W a) = rawRow (squareMate us V b))
    (hsource : ∀ (s : RowFiber ts a) (r : RowFiber us b),
      s.1.val = r.1.val → s.2.val = r.2.val →
      rawSlot (W.mate (rowFiberSlot ts a s)) = rawSlot (V.mate (rowFiberSlot us b r))) :
    RawMatesAgree ts us W V (insert (rawRow a) (insert (rawRow (squareMate ts W a)) S)) := by
  have hinverse := raw_partner_mates_eq_of_source_row_mates ts us W V a b ha
    (congrArg Prod.fst hrow) (congrArg Prod.snd hrow) htree hsource
  intro x y hxy hx
  have hrows := rawRow_slotSquare_eq_of_rawSlot x y hxy
  rcases Finset.mem_insert.mp hx with hxa | hx
  · obtain ⟨s,rfl⟩ := rowFiberSlot_exists_of_rawRow a x hxa
    obtain ⟨r,rfl⟩ := rowFiberSlot_exists_of_rawRow b y (hrows.symm.trans (hxa.trans hrow))
    exact hsource s r (congrArg (fun z : RawSlot k => z.2.2.1) hxy)
      (congrArg (fun z : RawSlot k => z.2.2.2) hxy)
  · rcases Finset.mem_insert.mp hx with hxp | hx
    · obtain ⟨s,rfl⟩ := rowFiberSlot_exists_of_rawRow (squareMate ts W a) x hxp
      obtain ⟨r,rfl⟩ := rowFiberSlot_exists_of_rawRow (squareMate us V b) y
        (hrows.symm.trans (hxp.trans hpartner))
      exact hinverse s r hxy
    · exact hS x y hxy hx

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `reference_raw_cut` -/

section

/-!
# Reference physical cuts determine every raw local cut across words

A raw physical square address already supplies its literal source row. A
raw internal circle supplies its actual block/circle occurrence, while a
boundary physical node always supplies the universal incoming/outgoing
boundary occurrences. Thus common physical cut addresses reconstruct all
local raw cuts even in blocks whose trees have not yet been revealed.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

abbrev RawPhysicalVertex (k : ℕ) := RawRow k ⊕ RawCircleNode k

def rawPhysicalVertex {k : ℕ} (ts : Fin k → Quantitative.DerivationTree) :
    Vertex ts → RawPhysicalVertex k
  | .inl b => .inl (rawRow b)
  | .inr c => .inr (rawCircleNode ts c)

noncomputable def rawCircleAddressNode {k : ℕ} (a : Fin k × ℕ) : RawCircleNode k :=
  if a.2 = 0 then .inr ((successorEquiv k).symm a.1)
  else if a.2 = 1 then .inr a.1 else .inl a

theorem rawCircleNode_occurrenceNode {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (a : CircleOccurrence (Shapes ts)) :
    rawCircleNode ts (occurrenceNode ts a) = rawCircleAddressNode (a.1,a.2.val) := by
  rcases a with ⟨i,c⟩
  have hleft : c = (Shapes ts i).left ↔ c.val = 0 := Fin.ext_iff
  have hright : c = (Shapes ts i).right ↔ c.val = 1 := Fin.ext_iff
  unfold occurrenceNode rawCircleAddressNode
  by_cases hl : c = (Shapes ts i).left
  · rw [dite_eq_left hl,ite_eq_left (hleft.mp hl)]
    rfl
  · rw [dite_eq_right hl,ite_eq_right (fun hh => hl (hleft.mpr hh))]
    by_cases hr : c = (Shapes ts i).right
    · rw [dite_eq_left hr,ite_eq_left (hright.mp hr)]
      rfl
    · rw [dite_eq_right hr,ite_eq_right (fun hh => hr (hright.mpr hh))]
      rfl

/-- A common raw node supplies the needed actual occurrence; no target
whole tree is read to manufacture an incoming/outgoing boundary slot. -/
theorem circle_occurrence_exists_of_raw_node {k : ℕ}
    (us : Fin k → Quantitative.DerivationTree) (i : Fin k) (c : ℕ)
    (node : CircleNode us) (hn : rawCircleAddressNode (i,c) = rawCircleNode us node) :
    ∃ d : Fin (Shapes us i).circles, d.val = c ∧ occurrenceNode us ⟨i,d⟩ = node := by
  by_cases hc0 : c = 0
  · refine ⟨(Shapes us i).left,hc0.symm,?_⟩
    apply rawCircleNode_injective us
    rw [rawCircleNode_occurrenceNode]
    change rawCircleAddressNode (i,0) = rawCircleNode us node
    simpa only [hc0] using hn
  by_cases hc1 : c = 1
  · refine ⟨(Shapes us i).right,hc1.symm,?_⟩
    apply rawCircleNode_injective us
    rw [rawCircleNode_occurrenceNode]
    change rawCircleAddressNode (i,1) = rawCircleNode us node
    simpa only [hc1] using hn
  cases node with
  | inr j =>
    simp only [rawCircleAddressNode,hc0,hc1,ite_false,rawCircleNode] at hn
    cases hn
  | inl a =>
    rcases a with ⟨⟨j,d⟩,ha⟩
    have he : (i,c) = (j,d.val) := by
      apply Sum.inl.inj
      simpa only [rawCircleAddressNode,hc0,hc1,ite_false,rawCircleNode] using hn
    have hij : i = j := congrArg Prod.fst he
    subst j
    refine ⟨d,(congrArg Prod.snd he).symm,?_⟩
    exact (occurrenceNode_internal_iff us _ ⟨⟨i,d⟩,ha⟩).mpr rfl

private theorem raw_local_cut_vertex_transport {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree)
    (D : Finset (Vertex ts)) (E : Finset (Vertex us))
    (hcut : D.image (rawPhysicalVertex ts) = E.image (rawPhysicalVertex us))
    (i : Fin k) (v : (Shapes ts i).Vertex) (hv : localVertex ts i v ∈ D) :
    ∃ w : (Shapes us i).Vertex,
      PrefixLocal.rawVertex (Shapes ts i) v = PrefixLocal.rawVertex (Shapes us i) w ∧
      localVertex us i w ∈ E := by
  have him : rawPhysicalVertex ts (localVertex ts i v) ∈ E.image (rawPhysicalVertex us) := by
    rw [← hcut]
    exact Finset.mem_image.mpr ⟨_,hv,rfl⟩
  obtain ⟨u,hu,heu⟩ := Finset.mem_image.mp him
  cases v with
  | inl a =>
    cases u with
    | inr node => cases heu
    | inl b =>
      rcases b with ⟨j,b⟩
      change (Sum.inl (j,b.val) : RawPhysicalVertex k) = Sum.inl (i,a.val) at heu
      have he : (j,b.val) = (i,a.val) := Sum.inl.inj heu
      have hji : j = i := congrArg Prod.fst he
      subst j
      exact ⟨.inl b,congrArg Sum.inl (congrArg Prod.snd he).symm,hu⟩
  | inr c =>
    cases u with
    | inl b => cases heu
    | inr node =>
      change (Sum.inr (rawCircleNode us node) : RawPhysicalVertex k) =
        Sum.inr (rawCircleNode ts (occurrenceNode ts ⟨i,c⟩)) at heu
      have he : rawCircleAddressNode (i,c.val) = rawCircleNode us node := by
        have hh := (Sum.inr.inj heu).symm
        simpa only [rawCircleNode_occurrenceNode] using hh
      obtain ⟨d,hd,hn⟩ := circle_occurrence_exists_of_raw_node us i c.val node he
      refine ⟨.inr d,congrArg Sum.inr hd.symm,?_⟩
      change (Sum.inr (occurrenceNode us ⟨i,d⟩) : Vertex us) ∈ E
      rwa [hn]

/-- Raw physical cut equality implies every actual raw local cut equality,
without requiring equality of any unrevealed tree. -/
theorem prefixRawCuts_eq_of_raw_physical_cut {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree)
    (D : Finset (Vertex ts)) (E : Finset (Vertex us))
    (hcut : D.image (rawPhysicalVertex ts) = E.image (rawPhysicalVertex us)) :
    ∀ i, prefixRawCuts ts D i = prefixRawCuts us E i := by
  intro i
  apply Finset.Subset.antisymm
  · intro z hz
    obtain ⟨v,hv,hvz⟩ := Finset.mem_image.mp hz
    have hvD := (mem_prefixBlockCut ts D i v).mp hv
    obtain ⟨w,hw,hwe⟩ := raw_local_cut_vertex_transport ts us D E hcut i v hvD
    exact Finset.mem_image.mpr ⟨w,(mem_prefixBlockCut us E i w).mpr hwe,hw.symm.trans hvz⟩
  · intro z hz
    obtain ⟨v,hv,hvz⟩ := Finset.mem_image.mp hz
    have hvE := (mem_prefixBlockCut us E i v).mp hv
    obtain ⟨w,hw,hwd⟩ := raw_local_cut_vertex_transport us ts E D hcut.symm i v hvE
    exact Finset.mem_image.mpr ⟨w,(mem_prefixBlockCut ts D i w).mpr hwd,hw.symm.trans hvz⟩

theorem raw_reference_vertex_cut_image {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) :
    (referenceVertexCuts ts W).image (rawPhysicalVertex ts) =
      ((exceptionalSquareOccurrences p).image rawRow).disjSum
        ((referenceCircleNodes ts W).image (rawCircleNode ts)) := by
  classical
  have he : referenceVertexCuts ts W =
      (exceptionalSquareOccurrences p).disjSum (referenceCircleNodes ts W) := by
    rw [← referenceVertexCuts_toLeft ts W,← referenceVertexCuts_toRight ts W]
    exact (Finset.toLeft_disjSum_toRight (u := referenceVertexCuts ts W)).symm
  rw [he]
  ext z
  cases z with
  | inl b => simp [Finset.mem_image,rawPhysicalVertex]
  | inr c => simp [Finset.mem_image,rawPhysicalVertex]

/-- Exactly the raw exceptional and saved source/mate node fields of the
sparse record suffice for the parser's common rawcut hypothesis. -/
theorem reference_prefixRawCuts_eq_of_sparse_raw_data {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (Shapes ts)} {q : TraceOverlapPattern (Shapes us)}
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (hE : (exceptionalSquareOccurrences p).image rawRow =
      (exceptionalSquareOccurrences q).image rawRow)
    (hC : (referenceCircleNodes ts W).image (rawCircleNode ts) =
      (referenceCircleNodes us V).image (rawCircleNode us)) :
    ∀ i, prefixRawCuts ts (referenceVertexCuts ts W) i =
      prefixRawCuts us (referenceVertexCuts us V) i := by
  apply prefixRawCuts_eq_of_raw_physical_cut
  rw [raw_reference_vertex_cut_image,raw_reference_vertex_cut_image,hE,hC]

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
