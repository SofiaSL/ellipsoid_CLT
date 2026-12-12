import graph.offdiag.gram.intrinsic.core_ports
import graph.vertical.initial.root.skeleton_sample
import Mathlib.Combinatorics.SimpleGraph.Dart
import Mathlib.Combinatorics.SimpleGraph.Matching

/-!
# Core segments

This module collects the following parts, each in its own section:

- `core_darts`: Literal intrinsic-core darts and exact degree-two suppression
- `core_pure_cycle`: The entire nonempty intrinsic core when no attachments remain
- `core_segments`: Actual alternating segments of the intrinsic core
-/

/-! ## `core_darts` -/

section

/-! # Literal intrinsic-core darts and exact degree-two suppression

The source and target of every dart are the original typed core vertices.
Edge reversal is a plain matching. Each nonattachment vertex has exactly
two outgoing darts; its fixed pair is suppressed by the checked matching
surgery. The full record retains closed components and all original edges.
No sharp bound for that record or simple-path reconstruction is asserted.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open InitialRootedWick.RootSkeleton

noncomputable local instance coreDartQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance coreDartVertexFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

abbrev GramIntrinsicCoreDart {k : ℕ} (p : GramWickPattern k) :=
  (gramIntrinsicCoreGraph p).Dart

abbrev GramIntrinsicCoreBoundaryDart {k : ℕ} (p : GramWickPattern k) :=
  {d : GramIntrinsicCoreDart p // d.fst∈gramIntrinsicCoreAttachments p}

abbrev GramIntrinsicCoreInternalVertex {k : ℕ} (p : GramWickPattern k) :=
  {v : GramIntrinsicCoreVertex p // v∉gramIntrinsicCoreAttachments p}

noncomputable def gramIntrinsicCoreNeighborBool {k : ℕ} (p : GramWickPattern k)
    (v : GramIntrinsicCoreInternalVertex p) :
    (gramIntrinsicCoreGraph p).neighborSet v.val ≃ Bool := by
  classical
  apply Fintype.equivOfCardEq
  rw [SimpleGraph.card_neighborSet_eq_degree,Fintype.card_bool]
  exact gramIntrinsicCore_degree_two_of_not_attachment p v.val v.property

noncomputable def gramIntrinsicCoreInternalDartEquiv {k : ℕ} (p : GramWickPattern k) :
    {d : GramIntrinsicCoreDart p // d.fst∉gramIntrinsicCoreAttachments p} ≃
      (GramIntrinsicCoreInternalVertex p×Bool) where
  toFun d := (⟨d.val.fst,d.property⟩,
    gramIntrinsicCoreNeighborBool p ⟨d.val.fst,d.property⟩ ⟨d.val.snd,d.val.adj⟩)
  invFun z := ⟨⟨(z.1.val,((gramIntrinsicCoreNeighborBool p z.1).symm z.2).val),
    ((gramIntrinsicCoreNeighborBool p z.1).symm z.2).property⟩,z.1.property⟩
  left_inv d := by
    apply Subtype.ext
    apply SimpleGraph.Dart.ext
    change (d.val.fst,((gramIntrinsicCoreNeighborBool p ⟨d.val.fst,d.property⟩).symm
      (gramIntrinsicCoreNeighborBool p ⟨d.val.fst,d.property⟩ ⟨d.val.snd,d.val.adj⟩)).val)=d.val.toProd
    rw [Equiv.symm_apply_apply]
  right_inv z := by
    rcases z with ⟨v,b⟩
    change (v,gramIntrinsicCoreNeighborBool p v
      ((gramIntrinsicCoreNeighborBool p v).symm b))=(v,b)
    rw [Equiv.apply_symm_apply]

noncomputable def gramIntrinsicCoreDartCoordinates {k : ℕ} (p : GramWickPattern k) :
    GramIntrinsicCoreDart p ≃
      GramIntrinsicCoreBoundaryDart p ⊕ (GramIntrinsicCoreInternalVertex p×Bool) :=
  (Equiv.sumCompl (fun d : GramIntrinsicCoreDart p =>
    d.fst∈gramIntrinsicCoreAttachments p)).symm.trans
      (Equiv.sumCongr (Equiv.refl _) (gramIntrinsicCoreInternalDartEquiv p))

@[simp] theorem gramIntrinsicCoreDartCoordinates_boundary {k : ℕ} (p : GramWickPattern k)
    (d : GramIntrinsicCoreBoundaryDart p) :
    gramIntrinsicCoreDartCoordinates p d.val=Sum.inl d := by
  simp only [gramIntrinsicCoreDartCoordinates,Equiv.trans_apply,
    Equiv.sumCompl_symm_apply_pos,Equiv.sumCongr_apply,Sum.map_inl,Equiv.refl_apply]

@[simp] theorem gramIntrinsicCoreDartCoordinates_internal {k : ℕ} (p : GramWickPattern k)
    (v : GramIntrinsicCoreInternalVertex p) (b : Bool) :
    (gramIntrinsicCoreDartCoordinates p).symm (Sum.inr (v,b))=
      ⟨(v.val,((gramIntrinsicCoreNeighborBool p v).symm b).val),
        ((gramIntrinsicCoreNeighborBool p v).symm b).property⟩ := rfl

/-- The fixed pair at an interior vertex never changes that original vertex. -/
theorem gramIntrinsicCoreDartCoordinates_internal_fst {k : ℕ} (p : GramWickPattern k)
    (v : GramIntrinsicCoreInternalVertex p) (b : Bool) :
    ((gramIntrinsicCoreDartCoordinates p).symm (Sum.inr (v,b))).fst=v.val := rfl

noncomputable def gramIntrinsicCoreBoundaryDartEquiv {k : ℕ} (p : GramWickPattern k) :
    GramIntrinsicCoreBoundaryDart p ≃
      (Σ v : gramIntrinsicCoreAttachments p,(gramIntrinsicCoreGraph p).neighborSet v.val) where
  toFun d := ⟨⟨d.val.fst,d.property⟩,⟨d.val.snd,d.val.adj⟩⟩
  invFun z := ⟨⟨(z.1.val,z.2.val),z.2.property⟩,z.1.property⟩
  left_inv d := by apply Subtype.ext;apply SimpleGraph.Dart.ext;rfl
  right_inv z := by rcases z with ⟨v,w⟩;rfl

/-- Boundary halfedges are counted with multiplicity, including two distinct
ports at one attachment when a segment returns to that same attachment. -/
theorem gramIntrinsicCoreBoundaryDart_card {k : ℕ} (p : GramWickPattern k) :
    Nat.card (GramIntrinsicCoreBoundaryDart p)=
      ∑ v∈gramIntrinsicCoreAttachments p,(gramIntrinsicCoreGraph p).degree v := by
  classical
  rw [Nat.card_congr (gramIntrinsicCoreBoundaryDartEquiv p)]
  simp only [Nat.card_eq_fintype_card,Fintype.card_sigma,
    SimpleGraph.card_neighborSet_eq_degree]
  exact Finset.sum_coe_sort (gramIntrinsicCoreAttachments p)
    (fun v : GramIntrinsicCoreVertex p => (gramIntrinsicCoreGraph p).degree v)

theorem gramIntrinsicCoreBoundaryDart_card_le {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hcoord : gramCoordinateSetoid W.val=p.coordinate) (hk : 0 < k) :
    Nat.card (GramIntrinsicCoreBoundaryDart p)≤28*(gramDimensionDeficit p).toNat := by
  rw [gramIntrinsicCoreBoundaryDart_card]
  exact gramIntrinsicCoreAttachments_degree_sum_le p W hcoord hk

noncomputable def gramIntrinsicCoreDartMatching {k : ℕ} (p : GramWickPattern k) :
    PlainMatching (GramIntrinsicCoreDart p) :=
  ⟨{toFun := SimpleGraph.Dart.symm,invFun := SimpleGraph.Dart.symm,
      left_inv := SimpleGraph.Dart.symm_symm,right_inv := SimpleGraph.Dart.symm_symm},
    SimpleGraph.Dart.symm_symm,fun d h => SimpleGraph.Dart.symm_ne d h⟩

@[simp] theorem gramIntrinsicCoreDartMatching_apply {k : ℕ} (p : GramWickPattern k)
    (d : GramIntrinsicCoreDart p) : (gramIntrinsicCoreDartMatching p).val d=d.symm := rfl

noncomputable def gramIntrinsicCoreInteriorOrder {k : ℕ} (p : GramWickPattern k) :
    GramIntrinsicCoreInternalVertex p ≃ Fin (Nat.card (GramIntrinsicCoreInternalVertex p)) :=
  (Fintype.equivFin _).trans (finCongr (Nat.card_eq_fintype_card.symm))

noncomputable def gramIntrinsicCoreIteratedDartCoordinates {k : ℕ} (p : GramWickPattern k) :
    GramIntrinsicCoreDart p ≃ IteratedSlots (GramIntrinsicCoreBoundaryDart p)
      (Nat.card (GramIntrinsicCoreInternalVertex p)) :=
  (gramIntrinsicCoreDartCoordinates p).trans
    ((Equiv.sumCongr (Equiv.refl _)
      (Equiv.prodCongr (gramIntrinsicCoreInteriorOrder p) (Equiv.refl Bool))).trans
        (iteratedSlotsEquiv (GramIntrinsicCoreBoundaryDart p)
          (Nat.card (GramIntrinsicCoreInternalVertex p))).symm)

@[simp] theorem gramIntrinsicCoreIteratedDartCoordinates_boundary {k : ℕ}
    (p : GramWickPattern k) (d : GramIntrinsicCoreBoundaryDart p) :
    iteratedSlotsEquiv (GramIntrinsicCoreBoundaryDart p)
      (Nat.card (GramIntrinsicCoreInternalVertex p))
      (gramIntrinsicCoreIteratedDartCoordinates p d.val)=Sum.inl d := by
  simp only [gramIntrinsicCoreIteratedDartCoordinates,Equiv.trans_apply,
    Equiv.apply_symm_apply,gramIntrinsicCoreDartCoordinates_boundary,
    Equiv.sumCongr_apply,Sum.map_inl,Equiv.refl_apply]

@[simp] theorem gramIntrinsicCoreIteratedDartCoordinates_internal {k : ℕ}
    (p : GramWickPattern k) (v : GramIntrinsicCoreInternalVertex p) (b : Bool) :
    iteratedSlotsEquiv (GramIntrinsicCoreBoundaryDart p)
      (Nat.card (GramIntrinsicCoreInternalVertex p))
      (gramIntrinsicCoreIteratedDartCoordinates p
        ((gramIntrinsicCoreDartCoordinates p).symm (Sum.inr (v,b))))=
          Sum.inr (gramIntrinsicCoreInteriorOrder p v,b) := by
  simp only [gramIntrinsicCoreIteratedDartCoordinates,Equiv.trans_apply,
    Equiv.apply_symm_apply,Equiv.sumCongr_apply,Sum.map_inr,
    Equiv.prodCongr_apply,Prod.map_apply,Equiv.refl_apply]

noncomputable def gramIntrinsicCoreDartPruningRecord {k : ℕ} (p : GramWickPattern k) :
    PruningRecord (GramIntrinsicCoreBoundaryDart p) (Nat.card (GramIntrinsicCoreInternalVertex p)) :=
  pruneRecord _ _ (plainMatchingEquiv (gramIntrinsicCoreIteratedDartCoordinates p)
    (gramIntrinsicCoreDartMatching p))

/-- Retaining the whole record recovers every original core adjacency, not
merely the two endpoint vertices of each reduced segment. -/
theorem restore_gramIntrinsicCoreDartPruningRecord {k : ℕ} (p : GramWickPattern k) :
    restoreRecord _ _ (gramIntrinsicCoreDartPruningRecord p)=
      plainMatchingEquiv (gramIntrinsicCoreIteratedDartCoordinates p)
        (gramIntrinsicCoreDartMatching p) := restore_pruneRecord _ _ _

noncomputable def gramIntrinsicCoreBoundaryMatching {k : ℕ} (p : GramWickPattern k) :
    PlainMatching (GramIntrinsicCoreBoundaryDart p) :=
  recordRootMatching _ _ (gramIntrinsicCoreDartPruningRecord p)

/-- The empty-boundary case is retained explicitly: every core vertex then
has degree two, and its closed darts remain in the full pruning record. -/
theorem gramIntrinsicCore_degree_two_of_no_attachments {k : ℕ} (p : GramWickPattern k)
    (hA : gramIntrinsicCoreAttachments p=∅) (v : GramIntrinsicCoreVertex p) :
    (gramIntrinsicCoreGraph p).degree v=2 :=
  gramIntrinsicCore_degree_two_of_not_attachment p v (by rw [hA];simp)

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `core_pure_cycle` -/

section

/-! # The entire nonempty intrinsic core when no attachments remain

The witness is a literal original typed graph cycle, covering ALL core
vertices and edges. Closed components are not discarded by projecting the
dart suppression record onto its empty boundary. No all-clean assertion
or analytic transfer formula is built into this graph classification.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance pureCycleQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance pureCycleCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

/-- No chosen traversal or replacement incidence graph is required. -/
theorem gramIntrinsicCoreGraph_isCycles_of_no_attachments {k : ℕ} (p : GramWickPattern k)
    (hA : gramIntrinsicCoreAttachments p=∅) : (gramIntrinsicCoreGraph p).IsCycles := by
  intro v _
  rw [SimpleGraph.ncard_neighborSet]
  exact gramIntrinsicCore_degree_two_of_no_attachments p hA v

/-- Every nonempty attachment-free core is ONE actual cycle, with original
sample/block types and original incidences. Its graph-walk order is not
asserted equal to the original Fin k trace chronology. -/
theorem gramIntrinsicCore_full_cycle_of_no_attachments {k : ℕ} (p : GramWickPattern k)
    (hk : 0 < k) (hA : gramIntrinsicCoreAttachments p=∅) (v : GramIntrinsicCoreVertex p) :
    ∃ w : (gramIntrinsicCoreGraph p).Walk v v,w.IsCycle ∧
      w.toSubgraph.verts=Set.univ ∧ w.toSubgraph.spanningCoe=gramIntrinsicCoreGraph p := by
  classical
  let G := gramIntrinsicCoreGraph p
  have hcyc := gramIntrinsicCoreGraph_isCycles_of_no_attachments p hA
  have hconn := gramIntrinsicCoreGraph_connected p hk ⟨v.val,v.property⟩
  have hn : (G.neighborSet v).Nonempty := by
    have hd := gramIntrinsicCore_degree_two_of_no_attachments p hA v
    have hp : 0 < (G.neighborFinset v).card := by
      change 0 < G.degree v
      change G.degree v=2 at hd
      omega
    obtain ⟨u,hu⟩ := Finset.card_pos.mp hp
    exact ⟨u,(SimpleGraph.mem_neighborFinset (G := G) v u).mp hu⟩
  obtain ⟨w,hw,hV⟩ := hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := G.connectedComponentMk v) (show v∈(G.connectedComponentMk v).supp from rfl) hn
  have hC : (G.connectedComponentMk v).supp=Set.univ := by
    ext u
    simp only [SimpleGraph.ConnectedComponent.mem_supp_iff,Set.mem_univ,iff_true]
    exact SimpleGraph.ConnectedComponent.sound (hconn u v)
  have hU : w.toSubgraph.verts=Set.univ := hV.trans hC
  refine ⟨w,hw,hU,?_⟩
  ext a b
  change w.toSubgraph.Adj a b↔G.Adj a b
  exact hw.adj_toSubgraph_iff_of_isCycles hcyc (by rw [hU];trivial) b

/-- All incidence edges in this case remain as closed-core data. -/
theorem gramIntrinsicCore_edge_card_eq_vertex_card_of_no_attachments {k : ℕ}
    (p : GramWickPattern k) (hA : gramIntrinsicCoreAttachments p=∅) :
    Nat.card (gramIntrinsicCoreGraph p).edgeSet=Nat.card (GramIntrinsicCoreVertex p) := by
  classical
  have hs : (∑ v : GramIntrinsicCoreVertex p,(gramIntrinsicCoreGraph p).degree v)=
      2*Nat.card (gramIntrinsicCoreGraph p).edgeSet := by
    simpa only [SimpleGraph.edgeFinset_card,←Nat.card_eq_fintype_card] using
      (gramIntrinsicCoreGraph p).sum_degrees_eq_twice_card_edges
  have hd : (∑ v : GramIntrinsicCoreVertex p,(gramIntrinsicCoreGraph p).degree v)=
      2*Nat.card (GramIntrinsicCoreVertex p) := by
    simp only [gramIntrinsicCore_degree_two_of_no_attachments p hA,
      Finset.sum_const,Finset.card_univ,smul_eq_mul,←Nat.card_eq_fintype_card]
    omega
  omega

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `core_segments` -/

section

/-! # Actual alternating segments of the intrinsic core

The relation allows original edge reversal and turns only at actual
NONATTACHMENT vertices. The reduced boundary matching stays in precisely
this relation, retaining same-attachment returns. No simple-path or
independent endpoint-choice assertion is used.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open InitialRootedWick.RootSkeleton

noncomputable local instance coreSegmentQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance coreSegmentVertexFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

def GramIntrinsicCoreDartStep {k : ℕ} (p : GramWickPattern k)
    (d e : GramIntrinsicCoreDart p) : Prop :=
  e=d.symm ∨ (d.fst=e.fst ∧ d.fst∉gramIntrinsicCoreAttachments p)

def gramIntrinsicCoreSegmentSetoid {k : ℕ} (p : GramWickPattern k) :
    Setoid (GramIntrinsicCoreDart p) := Relation.EqvGen.setoid (GramIntrinsicCoreDartStep p)

noncomputable def gramIntrinsicCoreDartCoordinateLabel {k : ℕ} (p : GramWickPattern k)
    {L : Type} (label : GramIntrinsicCoreDart p→ L) :
    IteratedSlots (GramIntrinsicCoreBoundaryDart p) (Nat.card (GramIntrinsicCoreInternalVertex p))→ L :=
  fun z => Sum.elim (fun d : GramIntrinsicCoreBoundaryDart p => label d.val)
    (fun a : Fin (Nat.card (GramIntrinsicCoreInternalVertex p))×Bool =>
      label ((gramIntrinsicCoreDartCoordinates p).symm
        (Sum.inr ((gramIntrinsicCoreInteriorOrder p).symm a.1,false))))
    (iteratedSlotsEquiv (GramIntrinsicCoreBoundaryDart p)
      (Nat.card (GramIntrinsicCoreInternalVertex p)) z)

theorem gramIntrinsicCoreDartCoordinateLabel_full {k : ℕ} (p : GramWickPattern k)
    {L : Type} (label : GramIntrinsicCoreDart p→ L)
    (hI : ∀ d e : GramIntrinsicCoreDart p,d.fst=e.fst →
      d.fst∉gramIntrinsicCoreAttachments p → label d=label e)
    (d : GramIntrinsicCoreDart p) :
    gramIntrinsicCoreDartCoordinateLabel p label (gramIntrinsicCoreIteratedDartCoordinates p d)=
      label d := by
  obtain ⟨a,rfl⟩ := (gramIntrinsicCoreDartCoordinates p).symm.surjective d
  rcases a with r|⟨v,b⟩
  · have he : (gramIntrinsicCoreDartCoordinates p).symm (Sum.inl r)=r.val := by
      apply (gramIntrinsicCoreDartCoordinates p).injective
      rw [Equiv.apply_symm_apply,gramIntrinsicCoreDartCoordinates_boundary]
    rw [he]
    simp only [gramIntrinsicCoreDartCoordinateLabel,
      gramIntrinsicCoreIteratedDartCoordinates_boundary,Sum.elim_inl]
  · simp only [gramIntrinsicCoreDartCoordinateLabel,
      gramIntrinsicCoreIteratedDartCoordinates_internal,Sum.elim_inr,Equiv.symm_apply_apply]
    exact hI _ _ rfl v.property

/-- Ordinary label invariants are transported through exact suppression;
the fixed pairs are the two original outgoing darts at one interior vertex. -/
theorem gramIntrinsicCoreBoundaryMatching_preserves_label {k : ℕ} (p : GramWickPattern k)
    {L : Type} (label : GramIntrinsicCoreDart p→ L)
    (hP : ∀ d : GramIntrinsicCoreDart p,label d.symm=label d)
    (hI : ∀ d e : GramIntrinsicCoreDart p,d.fst=e.fst →
      d.fst∉gramIntrinsicCoreAttachments p → label d=label e)
    (d : GramIntrinsicCoreBoundaryDart p) :
    label ((gramIntrinsicCoreBoundaryMatching p).val d).val=label d.val := by
  let E := gramIntrinsicCoreIteratedDartCoordinates p
  let P := plainMatchingEquiv E (gramIntrinsicCoreDartMatching p)
  let l := gramIntrinsicCoreDartCoordinateLabel p label
  have hlP (z : IteratedSlots (GramIntrinsicCoreBoundaryDart p)
      (Nat.card (GramIntrinsicCoreInternalVertex p))) : l (P.val z)=l z := by
    obtain ⟨a,rfl⟩ := E.surjective z
    rw [show P.val (E a)=E a.symm from plainMatchingEquiv_apply E _ a]
    exact (gramIntrinsicCoreDartCoordinateLabel_full p label hI a.symm).trans
      ((hP a).trans (gramIntrinsicCoreDartCoordinateLabel_full p label hI a).symm)
  have hlQ : FixedPairConstant (GramIntrinsicCoreBoundaryDart p)
      (Nat.card (GramIntrinsicCoreInternalVertex p)) l :=
    fixedPairConstant_coordinateLabel _ (fun r : GramIntrinsicCoreBoundaryDart p => label r.val) _
      (fun i => label ((gramIntrinsicCoreDartCoordinates p).symm
        (Sum.inr ((gramIntrinsicCoreInteriorOrder p).symm i,false))))
  have h := prunedRootMatching_preserves_label (GramIntrinsicCoreBoundaryDart p)
    (Nat.card (GramIntrinsicCoreInternalVertex p)) P l hlP hlQ d
  change l (rootInclusion (GramIntrinsicCoreBoundaryDart p)
    (Nat.card (GramIntrinsicCoreInternalVertex p)) ((gramIntrinsicCoreBoundaryMatching p).val d))=
      l (rootInclusion (GramIntrinsicCoreBoundaryDart p)
        (Nat.card (GramIntrinsicCoreInternalVertex p)) d) at h
  simpa only [l,gramIntrinsicCoreDartCoordinateLabel,
    iteratedSlotsEquiv_rootInclusion,Sum.elim_inl] using h

/-- Every reduced matched pair is connected by ORIGINAL edges and turns
at degree-two interiors only. Attachment vertices are never used as turns. -/
theorem gramIntrinsicCoreBoundaryMatching_same_segment {k : ℕ} (p : GramWickPattern k)
    (d : GramIntrinsicCoreBoundaryDart p) :
    (gramIntrinsicCoreSegmentSetoid p).r
      ((gramIntrinsicCoreBoundaryMatching p).val d).val d.val := by
  let label : GramIntrinsicCoreDart p→ Quotient (gramIntrinsicCoreSegmentSetoid p) :=
    Quotient.mk _
  have hP (a : GramIntrinsicCoreDart p) : label a.symm=label a := by
    apply Eq.symm
    exact Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl rfl))
  have hI (a b : GramIntrinsicCoreDart p) (hab : a.fst=b.fst)
      (ha : a.fst∉gramIntrinsicCoreAttachments p) : label a=label b :=
    Quotient.sound (Relation.EqvGen.rel _ _ (Or.inr ⟨hab,ha⟩))
  exact Quotient.exact (gramIntrinsicCoreBoundaryMatching_preserves_label p label hP hI d)

end EllipsoidFitting.Graph.CompressedLiftGram

end
