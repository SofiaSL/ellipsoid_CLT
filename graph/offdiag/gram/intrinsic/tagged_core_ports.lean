import graph.offdiag.gram.intrinsic.core
import graph.offdiag.gram.intrinsic.bridge_core
import graph.offdiag.gram.zero.deficit
import graph.offdiag.gram.singleton_sample_mates
import graph.offdiag.gram.intrinsic.core_ports

/-!
# Tagged core ports

This module collects the following parts, each in its own section:

- `pattern_eq_iso`: Literal original vertices under equality of generated patterns
- `sample_incidence_counts`: Exact original sample-position and intrinsic incidence counts
- `tagged_core_ports`: Attachment-tagged original core ports
-/

/-! ## `pattern_eq_iso` -/

section

/-! # Literal original vertices under equality of generated patterns -/

namespace EllipsoidFitting.Graph.CompressedLiftGram

 def gramIntrinsicDamagedGraphIsoOfEq {k : ℕ} {p q : GramWickPattern k} (h : p=q) :
    gramIntrinsicDamagedGraph p ≃g gramIntrinsicDamagedGraph q :=
  h ▸ (SimpleGraph.Iso.refl : gramIntrinsicDamagedGraph p ≃g gramIntrinsicDamagedGraph p)

@[simp] theorem gramIntrinsicDamagedGraphIsoOfEq_sample {k : ℕ}
    {p q : GramWickPattern k} (h : p=q) (i : Fin k) :
    gramIntrinsicDamagedGraphIsoOfEq h (.inl (Quotient.mk p.sample i))=
      .inl (Quotient.mk q.sample i) := by
  cases h
  rfl

@[simp] theorem gramIntrinsicDamagedGraphIsoOfEq_core_iff {k : ℕ}
    {p q : GramWickPattern k} (h : p=q) (v : GramIntrinsicDamagedVertex p) :
    GramIntrinsicBridgeCore q (gramIntrinsicDamagedGraphIsoOfEq h v) ↔
      GramIntrinsicBridgeCore p v := by
  cases h
  rfl

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `sample_incidence_counts` -/

section

/-! # Exact original sample-position and intrinsic incidence counts

These identities count literal original edges and endpoint occurrences.
They apply before imposing a pure-core or nonbacktracking condition.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance sampleIncidenceQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

noncomputable def gramIntrinsicSampleNeighborBlocks {k : ℕ} (p : GramWickPattern k)
    (S : Quotient p.sample) : Finset (GramIntrinsicDamagedBlock p) :=
  Finset.univ.filter (fun b => S∈gramIntrinsicDamagedBlockSamples p b)

theorem gramIntrinsic_block_neighborFinset {k : ℕ} (p : GramWickPattern k)
    (b : GramIntrinsicDamagedBlock p) :
    (gramIntrinsicDamagedGraph p).neighborFinset (Sum.inr b)=
      (gramIntrinsicDamagedBlockSamples p b).image Sum.inl := by
  classical
  ext z
  simp only [SimpleGraph.mem_neighborFinset,Finset.mem_image]
  cases z <;> simp [gramIntrinsicDamagedGraph]

theorem gramIntrinsic_sample_neighborFinset {k : ℕ} (p : GramWickPattern k)
    (S : Quotient p.sample) :
    (gramIntrinsicDamagedGraph p).neighborFinset (Sum.inl S)=
      (gramIntrinsicSampleNeighborBlocks p S).image Sum.inr := by
  classical
  ext z
  simp only [SimpleGraph.mem_neighborFinset,Finset.mem_image]
  cases z <;> simp [gramIntrinsicDamagedGraph,gramIntrinsicSampleNeighborBlocks]

theorem gramIntrinsic_block_degree {k : ℕ} (p : GramWickPattern k)
    (b : GramIntrinsicDamagedBlock p) :
    (gramIntrinsicDamagedGraph p).degree (Sum.inr b)=
      (gramIntrinsicDamagedBlockSamples p b).card := by
  rw [←SimpleGraph.card_neighborFinset_eq_degree,gramIntrinsic_block_neighborFinset,
    Finset.card_image_of_injective _ Sum.inl_injective]

theorem gramIntrinsic_sample_degree {k : ℕ} (p : GramWickPattern k)
    (S : Quotient p.sample) :
    (gramIntrinsicDamagedGraph p).degree (Sum.inl S)=
      (gramIntrinsicSampleNeighborBlocks p S).card := by
  rw [←SimpleGraph.card_neighborFinset_eq_degree,gramIntrinsic_sample_neighborFinset,
    Finset.card_image_of_injective _ Sum.inr_injective]

/-- Each original cyclic position contributes its incoming AND outgoing
endpoint, including a loop's two distinct endpoint tags. -/
theorem gramSampleDegree_univ_eq_twice_positions {k : ℕ} (p : GramWickPattern k)
    (S : Quotient p.sample) :
    gramSampleDegree p Finset.univ S=2*(gramSamplePositions p S).card := by
  unfold gramSampleDegree
  simp only [Finset.mem_univ,ite_true,Finset.sum_add_distrib]
  have hn := Equiv.sum_comp (gramSuccessorEquiv k)
    (fun i : Fin k => if Quotient.mk p.sample i=S then (1 : ℕ) else 0)
  change (∑ i : Fin k,if Quotient.mk p.sample (nextIndex i)=S then (1 : ℕ) else 0)=
    ∑ i : Fin k,if Quotient.mk p.sample i=S then (1 : ℕ) else 0 at hn
  have hc : (∑ i : Fin k,if Quotient.mk p.sample i=S then (1 : ℕ) else 0)=
      (gramSamplePositions p S).card := (Finset.card_filter _ _).symm
  rw [hn,hc]
  omega

/-- The actual whole intrinsic blocks partition ORIGINAL edges; sample
endpoint multiplicities therefore add exactly, without an entropy bound. -/
theorem sum_gramIntrinsicBlock_sample_degree {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (S : Quotient p.sample) :
    (∑ b : GramIntrinsicDamagedBlock p,gramSampleDegree p (gramIntrinsicDamagedBlockEdges p b) S)=
      gramSampleDegree p Finset.univ S := by
  unfold gramSampleDegree
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  have hmem (b : GramIntrinsicDamagedBlock p) :
      e∈gramIntrinsicDamagedBlockEdges p b ↔ b=gramIntrinsicDamagedBlockOfEdge p e := by
    constructor
    · intro hb
      exact gramIntrinsicDamagedBlock_mem_unique p W e b (gramIntrinsicDamagedBlockOfEdge p e)
        hb (gramIntrinsicDamagedBlockOfEdge_mem p e)
    · intro hb
      subst b
      exact gramIntrinsicDamagedBlockOfEdge_mem p e
  simp only [hmem,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `tagged_core_ports` -/

section

/-! # Attachment-tagged original core ports

The tag is an actual attachment vertex. Two tags may project to the SAME
original endpoint when both ends of one core incidence are attachments.
They remain distinct: subdivision may separate that zero-length corner.
No deduplication over attachments enters this cardinal budget.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance taggedCorePortQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance taggedCorePortVertexFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

abbrev GramIntrinsicTaggedCorePort {k : ℕ} (p : GramWickPattern k) :=
  Σ u : gramIntrinsicCoreAttachments p,
    {a : GramSampleEndpoint k // a∈gramIntrinsicCoreAttachmentPortsAt p u.val}

def gramIntrinsicTaggedCorePort_attachment {k : ℕ} {p : GramWickPattern k}
    (z : GramIntrinsicTaggedCorePort p) : GramIntrinsicCoreVertex p := z.1.val

def gramIntrinsicTaggedCorePort_original {k : ℕ} {p : GramWickPattern k}
    (z : GramIntrinsicTaggedCorePort p) : GramSampleEndpoint k := z.2.val

theorem gramIntrinsicTaggedCorePort_original_mem {k : ℕ} {p : GramWickPattern k}
    (z : GramIntrinsicTaggedCorePort p) :
    gramIntrinsicTaggedCorePort_original z∈gramIntrinsicCoreAttachmentPorts p :=
  Finset.mem_biUnion.mpr ⟨z.1.val,z.1.property,z.2.property⟩

/-- The source attachment and exact original retained incidence coexist
in each tag, including the original sample/block endpoint types. -/
theorem gramIntrinsicTaggedCorePort_incidence {k : ℕ} {p : GramWickPattern k}
    (z : GramIntrinsicTaggedCorePort p) :
    ∃ v : GramIntrinsicCoreVertex p,
      (gramIntrinsicCoreGraph p).Adj (gramIntrinsicTaggedCorePort_attachment z) v ∧
      gramIntrinsicEndpointEdge p (gramIntrinsicTaggedCorePort_original z)=
        s((gramIntrinsicTaggedCorePort_attachment z).val,v.val) := by
  obtain ⟨v,hv,ha⟩ := Finset.mem_biUnion.mp z.2.property
  refine ⟨v,(SimpleGraph.mem_neighborFinset (G := gramIntrinsicCoreGraph p) z.1.val v).mp hv,?_⟩
  exact (Finset.mem_filter.mp ha).2

theorem gramIntrinsicTaggedCorePort_card {k : ℕ} (p : GramWickPattern k) :
    Nat.card (GramIntrinsicTaggedCorePort p)=
      ∑ u∈gramIntrinsicCoreAttachments p,(gramIntrinsicCoreAttachmentPortsAt p u).card := by
  classical
  simp only [GramIntrinsicTaggedCorePort,Nat.card_eq_fintype_card,Fintype.card_sigma,
    Fintype.card_coe]
  exact Finset.sum_coe_sort (gramIntrinsicCoreAttachments p)
    (fun u : GramIntrinsicCoreVertex p => (gramIntrinsicCoreAttachmentPortsAt p u).card)

/-- Unlike the Finset union bound, this counts every attachment tag even
when two attachments currently share the same literal original endpoint. -/
theorem gramIntrinsicTaggedCorePort_card_le_degree_sum {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) :
    Nat.card (GramIntrinsicTaggedCorePort p)≤
      2*∑ u∈gramIntrinsicCoreAttachments p,(gramIntrinsicCoreGraph p).degree u := by
  rw [gramIntrinsicTaggedCorePort_card,Finset.mul_sum]
  exact Finset.sum_le_sum (fun u _ => gramIntrinsicCoreAttachmentPortsAt_card_le p W u)

theorem gramIntrinsicTaggedCorePort_card_le {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hcoord : gramCoordinateSetoid W.val=p.coordinate) (hk : 0 < k) :
    Nat.card (GramIntrinsicTaggedCorePort p)≤56*(gramDimensionDeficit p).toNat := by
  have ht := gramIntrinsicTaggedCorePort_card_le_degree_sum p W
  have hd := gramIntrinsicCoreAttachments_degree_sum_le p W hcoord hk
  omega

end EllipsoidFitting.Graph.CompressedLiftGram

end
