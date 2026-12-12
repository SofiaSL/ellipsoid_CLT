import graph.offdiag.gram.piece_boundary_core
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Core

This module collects the following parts, each in its own section:

- `core_tree`: The literal boundary core is a finite tree with boundary leaves
- `core_count`: Linear branch budget for the actual boundary core
- `core_attachments`: A small true attachment set and unchanged degree-two core paths
-/

/-! ## `core_tree` -/

section

/-! # The literal boundary core is a finite tree with boundary leaves

The core uses the retained original incidence tree. All its low-degree
vertices are literal interval endpoint sample classes. The full degree-two
paths are kept, rather than replaced by independent boundary identifications.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance coreQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

abbrev GramBoundaryCoreVertex {k : ℕ} (p : GramWickPattern k) (hk : 0 < k)
    (B : Finset (Quotient p.sample)) :=
  {v : GramDamagedVertex p // GramBoundaryCutCore p hk B v}

noncomputable def gramBoundaryCoreGraph {k : ℕ} (p : GramWickPattern k) (hk : 0 < k)
    (B : Finset (Quotient p.sample)) : SimpleGraph (GramBoundaryCoreVertex p hk B) :=
  (gramDamagedSpanningTree p hk).induce {v | GramBoundaryCutCore p hk B v}

noncomputable local instance boundaryCoreFintype {k : ℕ} (p : GramWickPattern k)
    (hk : 0 < k) (B : Finset (Quotient p.sample)) :
    Fintype (GramBoundaryCoreVertex p hk B) := Fintype.ofFinite _

theorem gramBoundaryCoreGraph_isTree {k : ℕ} (p : GramWickPattern k) (hk : 0 < k)
    (B : Finset (Quotient p.sample)) (hB : B.Nonempty) :
    (gramBoundaryCoreGraph p hk B).IsTree := by
  classical
  have hT := gramDamagedSpanningTree_isTree p hk
  refine ⟨?_,hT.isAcyclic.induce _⟩
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  obtain ⟨S,hS⟩ := hB
  let u : GramBoundaryCoreVertex p hk B :=
    ⟨.inl S,gramBoundaryCutCore_boundary_mem p hk B S hS⟩
  refine ⟨u,?_⟩
  intro v
  obtain ⟨w,hw⟩ := hT.connected.exists_isPath u.val v.val
  have hc : ∀ z∈w.support,GramBoundaryCutCore p hk B z :=
    fun z hz => gramBoundaryCutCore_path_convex p hk B u.property v.property w hw hz
  exact ⟨w.induce {z | GramBoundaryCutCore p hk B z} hc⟩

/-- Every non-boundary core vertex has two different actual core neighbors. -/
theorem gramBoundaryCoreGraph_degree_ge_two_of_not_boundary {k : ℕ}
    (p : GramWickPattern k) (hk : 0 < k) (B : Finset (Quotient p.sample))
    (hB : B.Nonempty) (v : GramBoundaryCoreVertex p hk B)
    (hv : ∀ S∈B,v.val≠Sum.inl S) :
    2≤(gramBoundaryCoreGraph p hk B).degree v := by
  classical
  let T := gramDamagedSpanningTree p hk
  let H := gramBoundaryCoreGraph p hk B
  have hH := gramBoundaryCoreGraph_isTree p hk B hB
  obtain ⟨S,hS⟩ := hB
  let b : GramBoundaryCoreVertex p hk B :=
    ⟨.inl S,gramBoundaryCutCore_boundary_mem p hk B S hS⟩
  have hvb : v≠b := fun he => hv S hS (congrArg Subtype.val he)
  obtain ⟨w,hw⟩ := hH.connected.exists_isPath v b
  obtain ⟨c,hvc,w',hew⟩ := w.exists_eq_cons_of_ne hvb
  have hvcT : T.Adj v.val c.val := hvc
  obtain ⟨R,hR,hr⟩ := v.property v.val c.val hvcT
  have hvR : v.val≠Sum.inl R := hv R hR
  obtain ⟨q,hq⟩ := hr.exists_isPath
  obtain ⟨d,hvd,q',heq⟩ := q.exists_eq_cons_of_ne hvR
  have hdcore : GramBoundaryCutCore p hk B d := by
    apply gramBoundaryCutCore_path_convex p hk B v.property
      (gramBoundaryCutCore_boundary_mem p hk B R hR)
      (q.mapLe (T.deleteEdges_le {s(v.val,c.val)}))
      (hq.mapLe (T.deleteEdges_le {s(v.val,c.val)}))
    rw [SimpleGraph.Walk.support_mapLe_eq_support,heq]
    simp
  let d' : GramBoundaryCoreVertex p hk B := ⟨d,hdcore⟩
  have hvdH : H.Adj v d' := (SimpleGraph.deleteEdges_adj.mp hvd).1
  have hdc : d'≠c := by
    intro h
    have hdv : d=c.val := congrArg Subtype.val h
    have hn := (SimpleGraph.deleteEdges_adj.mp hvd).2
    exact hn (by simp [hdv])
  have hsub : ({c,d'} : Finset (GramBoundaryCoreVertex p hk B))⊆H.neighborFinset v := by
    intro x hx
    rcases Finset.mem_insert.mp hx with he|he
    · subst x;simpa only [SimpleGraph.mem_neighborFinset] using hvc
    · have he' : x=d' := Finset.mem_singleton.mp he
      subst x;simpa only [SimpleGraph.mem_neighborFinset] using hvdH
  have hc := Finset.card_le_card hsub
  simpa [H,hdc.symm] using hc

/-- Core leaves (including a possible single isolated core vertex) are
literal boundary samples. -/
theorem gramBoundaryCoreGraph_low_degree_is_boundary {k : ℕ}
    (p : GramWickPattern k) (hk : 0 < k) (B : Finset (Quotient p.sample))
    (hB : B.Nonempty) (v : GramBoundaryCoreVertex p hk B)
    (hdeg : (gramBoundaryCoreGraph p hk B).degree v≤1) :
    ∃ S∈B,v.val=Sum.inl S := by
  by_contra hn
  push Not at hn
  have htwo := gramBoundaryCoreGraph_degree_ge_two_of_not_boundary p hk B hB v hn
  omega

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `core_count` -/

section

/-! # Linear branch budget for the actual boundary core

This finite-tree estimate only counts true core branch vertices. It retains
all original vertices and edges on degree-two paths for later signed
component summation; their lengths are not bounded or discarded.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance countQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance countCoreFintype {k : ℕ} (p : GramWickPattern k)
    (hk : 0 < k) (B : Finset (Quotient p.sample)) :
    Fintype (GramBoundaryCoreVertex p hk B) := Fintype.ofFinite _

/-- A conservative handshaking bound, valid also for the one-vertex tree. -/
theorem tree_branch_card_add_two_le_twice_low_card {A : Type*} [Fintype A]
    (G : SimpleGraph A) (hG : G.IsTree) :
    (Finset.univ.filter (fun v : A => 3≤ G.degree v)).card+2≤
      2*(Finset.univ.filter (fun v : A => G.degree v≤1)).card := by
  classical
  have hp (v : A) :
      2+(if 3≤ G.degree v then 1 else 0)≤ G.degree v+2*(if G.degree v≤1 then 1 else 0) := by
    split_ifs <;> omega
  have hs := Finset.sum_le_sum (fun v (_ : v∈(Finset.univ : Finset A)) => hp v)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul,
    ←Finset.mul_sum,Finset.sum_boole,Nat.cast_id] at hs
  have he := hG.card_edgeFinset
  have hd := G.sum_degrees_eq_twice_card_edges
  omega

theorem gramBoundaryCoreGraph_low_card_le {k : ℕ} (p : GramWickPattern k)
    (hk : 0 < k) (B : Finset (Quotient p.sample)) (hB : B.Nonempty) :
    (Finset.univ.filter (fun v : GramBoundaryCoreVertex p hk B =>
      (gramBoundaryCoreGraph p hk B).degree v≤1)).card≤ B.card := by
  classical
  let L := Finset.univ.filter (fun v : GramBoundaryCoreVertex p hk B =>
      (gramBoundaryCoreGraph p hk B).degree v≤1)
  have hsub : L.image Subtype.val⊆B.image (fun S => (Sum.inl S : GramDamagedVertex p)) := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨S,hS,he⟩ := gramBoundaryCoreGraph_low_degree_is_boundary p hk B hB v
      (Finset.mem_filter.mp hv).2
    exact Finset.mem_image.mpr ⟨S,hS,he.symm⟩
  calc
    _=(L.image Subtype.val).card := (Finset.card_image_of_injective _ Subtype.val_injective).symm
    _≤(B.image (fun S => (Sum.inl S : GramDamagedVertex p))).card := Finset.card_le_card hsub
    _=B.card := Finset.card_image_of_injective _ Sum.inl_injective

theorem gramBoundaryCoreGraph_branch_card_le {k : ℕ} (p : GramWickPattern k)
    (hk : 0 < k) (B : Finset (Quotient p.sample)) (hB : B.Nonempty) :
    (Finset.univ.filter (fun v : GramBoundaryCoreVertex p hk B =>
      3≤(gramBoundaryCoreGraph p hk B).degree v)).card+2≤2*B.card := by
  have h := tree_branch_card_add_two_le_twice_low_card _ (gramBoundaryCoreGraph_isTree p hk B hB)
  have hl := gramBoundaryCoreGraph_low_card_le p hk B hB
  omega

theorem gramPieceBoundaryClasses_nonempty {k : ℕ} (p : GramWickPattern k) (hk : 0 < k) :
    (gramPieceBoundaryClasses p hk).Nonempty := by
  let i : Fin k := ⟨0,hk⟩
  let j := gramCleanPieceIndex p hk i
  have hi : i∈gramCleanPiecePositions p hk j := (mem_gramCleanPiecePositions p hk j i).mpr rfl
  have hj : (gramCleanPiecePositions p hk j).Nonempty := ⟨i,hi⟩
  exact ⟨_,gramPieceBoundaryClasses_min_mem p hk j hj⟩

/-- The branch skeleton has linear actual defect size. All long original
core degree-two paths remain available as exact attachment segments. -/
theorem gramPieceBoundaryCore_branch_card_le {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) :
    (Finset.univ.filter (fun v : GramBoundaryCoreVertex p hk (gramPieceBoundaryClasses p hk) =>
      3≤(gramBoundaryCoreGraph p hk (gramPieceBoundaryClasses p hk)).degree v)).card≤
      16*(gramDimensionDeficit p).toNat+2 := by
  have h := gramBoundaryCoreGraph_branch_card_le p hk (gramPieceBoundaryClasses p hk)
    (gramPieceBoundaryClasses_nonempty p hk)
  have hb := gramPieceBoundaryClasses_card_le p W hk
  omega

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `core_attachments` -/

section

/-! # A small true attachment set and unchanged degree-two core paths

Only literal boundary vertices and actual branch vertices are attachments.
All other retained core vertices have degree exactly two. No path length,
class identification, or source/target attachment port is changed.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
noncomputable local instance attachmentQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance attachmentCoreFintype {k : ℕ} (p : GramWickPattern k)
    (hk : 0 < k) (B : Finset (Quotient p.sample)) :
    Fintype (GramBoundaryCoreVertex p hk B) := Fintype.ofFinite _

noncomputable def gramBoundaryCoreBoundaryVertex {k : ℕ} (p : GramWickPattern k)
    (hk : 0 < k) (B : Finset (Quotient p.sample)) (S : B) : GramBoundaryCoreVertex p hk B :=
  ⟨Sum.inl S.val,gramBoundaryCutCore_boundary_mem p hk B S.val S.property⟩

noncomputable def gramBoundaryCoreBoundaryVertices {k : ℕ} (p : GramWickPattern k)
    (hk : 0 < k) (B : Finset (Quotient p.sample)) : Finset (GramBoundaryCoreVertex p hk B) :=
  Finset.univ.image (gramBoundaryCoreBoundaryVertex p hk B)

noncomputable def gramBoundaryCoreBranches {k : ℕ} (p : GramWickPattern k)
    (hk : 0 < k) (B : Finset (Quotient p.sample)) : Finset (GramBoundaryCoreVertex p hk B) :=
  Finset.univ.filter (fun v => 3≤(gramBoundaryCoreGraph p hk B).degree v)

noncomputable def gramBoundaryCoreAttachments {k : ℕ} (p : GramWickPattern k)
    (hk : 0 < k) (B : Finset (Quotient p.sample)) : Finset (GramBoundaryCoreVertex p hk B) :=
  gramBoundaryCoreBoundaryVertices p hk B∪gramBoundaryCoreBranches p hk B

theorem gramBoundaryCoreBoundaryVertices_card {k : ℕ} (p : GramWickPattern k)
    (hk : 0 < k) (B : Finset (Quotient p.sample)) :
    (gramBoundaryCoreBoundaryVertices p hk B).card=B.card := by
  have hi : Function.Injective (gramBoundaryCoreBoundaryVertex p hk B) := by
    intro S T h
    apply Subtype.ext
    exact Sum.inl_injective (congrArg Subtype.val h)
  rw [gramBoundaryCoreBoundaryVertices,Finset.card_image_of_injective _ hi]
  simp only [Finset.card_univ,Fintype.card_coe]

theorem gramBoundaryCoreAttachments_card_le {k : ℕ} (p : GramWickPattern k)
    (hk : 0 < k) (B : Finset (Quotient p.sample)) :
    (gramBoundaryCoreAttachments p hk B).card≤ B.card+(gramBoundaryCoreBranches p hk B).card := by
  exact (Finset.card_union_le _ _).trans (by rw [gramBoundaryCoreBoundaryVertices_card])

theorem gramBoundaryCore_degree_two_of_not_attachment {k : ℕ} (p : GramWickPattern k)
    (hk : 0 < k) (B : Finset (Quotient p.sample)) (hB : B.Nonempty)
    (v : GramBoundaryCoreVertex p hk B) (hv : v∉gramBoundaryCoreAttachments p hk B) :
    (gramBoundaryCoreGraph p hk B).degree v=2 := by
  have hn : v∉gramBoundaryCoreBoundaryVertices p hk B ∧ v∉gramBoundaryCoreBranches p hk B :=
    Finset.notMem_union.mp hv
  have hnb : ∀ S∈B,v.val≠Sum.inl S := by
    intro S hS he
    apply hn.1
    apply Finset.mem_image.mpr
    refine ⟨⟨S,hS⟩,Finset.mem_univ _,?_⟩
    exact Subtype.ext he.symm
  have hlo := gramBoundaryCoreGraph_degree_ge_two_of_not_boundary p hk B hB v hnb
  have hhi : ¬3≤(gramBoundaryCoreGraph p hk B).degree v := by
    intro h
    exact hn.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  omega

theorem gramPieceBoundaryCore_attachments_card_le {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) :
    (gramBoundaryCoreAttachments p hk (gramPieceBoundaryClasses p hk)).card≤
      24*(gramDimensionDeficit p).toNat+4 := by
  have h := gramBoundaryCoreAttachments_card_le p hk (gramPieceBoundaryClasses p hk)
  have hb := gramPieceBoundaryClasses_card_le p W hk
  have hj := gramPieceBoundaryCore_branch_card_le p W hk
  change (gramBoundaryCoreBranches p hk (gramPieceBoundaryClasses p hk)).card≤_ at hj
  omega

end EllipsoidFitting.Graph.CompressedLiftGram

end
