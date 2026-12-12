import graph.offdiag.gram.core.sample_dirty
import graph.offdiag.gram.intrinsic.tagged_core_ports

/-!
# Dirty strip outgoing

This module collects the following parts, each in its own section:

- `segment_coordinate_pair_local`: One actual coordinate pair through an unmarked dirty sample
- `segment_dirty_neighbors`: Actual dirty-neighbor exhaustion at an unmarked core sample
- `dirty_strip_singleton`: Genuine original singleton at a bare dirty-strip sample
- `dirty_strip_outgoing`: Actual dirty outgoing edge at a bare dirty-strip singleton
-/

/-! ## `segment_coordinate_pair_local` -/

section

/-! # One actual coordinate pair through an unmarked dirty sample

This adapter starts from the two ACTUAL dirty block incidences, extracts
original endpoint occurrences using the checked mate-derived fibers, and
then uses the original two-state coordinate transport. No endpoint cover,
coordinate-pair agreement, or strip homogeneity is supplied as a premise.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance segmentLocalPairQuotientFintype
    {X : Type*} [Finite X] (r : Setoid X) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance segmentLocalPairCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

noncomputable def gramIntrinsicDirtyEdgePair {k : ℕ} (p : GramWickPattern k)
    (e : gramIntrinsicDirtyOriginalEdges p) : Finset (Quotient p.coordinate) :=
  {Quotient.mk p.coordinate (e.val,0),Quotient.mk p.coordinate (e.val,1)}

theorem gramIntrinsicDirtyEdgePair_card {k : ℕ} (p : GramWickPattern k)
    (e : gramIntrinsicDirtyOriginalEdges p) : (gramIntrinsicDirtyEdgePair p e).card=2 := by
  apply Finset.card_pair
  intro h
  exact p.coordinate_distinct e.val (Quotient.exact h)

theorem gramIntrinsicDirtyEdgePair_subset_dirty {k : ℕ} (p : GramWickPattern k)
    (e : gramIntrinsicDirtyOriginalEdges p) :
    gramIntrinsicDirtyEdgePair p e⊆gramIntrinsicDirtyCoordinateClasses p := by
  intro C hC
  rcases Finset.mem_insert.mp hC with h|h
  · rw [h]
    exact (gramIntrinsicDirtyOriginalEdges_iff_dirty_class p e.val 0).mp e.property
  · rw [Finset.mem_singleton.mp h]
    exact (gramIntrinsicDirtyOriginalEdges_iff_dirty_class p e.val 1).mp e.property

/-- The actual block-incidence hypotheses determine the same unordered
GLOBAL coordinate pair at an unmarked sample, including hanging clean
excursions at that sample. -/
theorem gramIntrinsicCoreSample_dirty_neighbor_pair_eq {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (v : GramIntrinsicCoreVertex p) (S : Quotient p.sample)
    (hS : v.val=Sum.inl S) (hv : v∉gramIntrinsicCoreAttachments p)
    (e f : gramIntrinsicDirtyOriginalEdges p)
    (he : S∈gramIntrinsicDamagedBlockSamples p (Sum.inr e))
    (hf : S∈gramIntrinsicDamagedBlockSamples p (Sum.inr f)) :
    gramIntrinsicDirtyEdgePair p e=gramIntrinsicDirtyEdgePair p f := by
  by_cases hef : e=f
  · rw [hef]
  obtain ⟨a,b,ha,hsa,hb,hsb,hbe,hfiber⟩ :=
    gramIntrinsicCoreSample_incident_dirty_endpoint_fiber p W v S hS hv e he
  obtain ⟨c,d,hc,hsc,hd,hsd,hde,hfiber'⟩ :=
    gramIntrinsicCoreSample_incident_dirty_endpoint_fiber p W v S hS hv f hf
  have haD : a.1∈gramIntrinsicDirtyOriginalEdges p := ha.symm ▸ e.property
  have hcD : c.1∈gramIntrinsicDirtyOriginalEdges p := hc.symm ▸ f.property
  have hca : c.1≠a.1 := by
    intro h
    apply hef
    apply Subtype.ext
    exact ha.symm.trans (h.symm.trans hc)
  have hpair := gramIntrinsicCoreSample_dirty_pair_propagates p W v S hS hv
    a c haD hcD hsa hsc hca
  simpa only [gramIntrinsicDirtyEdgePair,ha,hc] using hpair

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `segment_dirty_neighbors` -/

section

/-! # Actual dirty-neighbor exhaustion at an unmarked core sample

A dirty incidence has a second dirty endpoint supplied by its actual Wick
mate. The two distinct dirty block neighbors exhaust the real core degree2.
Thus no unmarked sample can turn between a clean and a dirty core block.
Loop-neighbor samples remain in the enriched attachment set throughout.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance segmentDirtyNeighborQuotientFintype
    {X : Type*} [Finite X] (r : Setoid X) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance segmentDirtyNeighborCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

def GramIntrinsicCoreVertexIsDirty {k : ℕ} (p : GramWickPattern k)
    (v : GramIntrinsicCoreVertex p) : Prop :=
  ∃ e : gramIntrinsicDirtyOriginalEdges p,v.val=Sum.inr (Sum.inr e)

/-- Any actual core neighbor of an unmarked sample is dirty once ONE
neighbor is dirty. No desired neighbor cover is supplied. -/
theorem gramIntrinsicCoreSample_neighbors_dirty_of_one {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (v : GramIntrinsicCoreVertex p) (S : Quotient p.sample)
    (hS : v.val=Sum.inl S) (hv : v∉gramIntrinsicCoreAttachments p)
    (e : gramIntrinsicDirtyOriginalEdges p)
    (he : (gramIntrinsicCoreGraph p).Adj v (gramIntrinsicCoreDirtyBlockVertex p e))
    (u : GramIntrinsicCoreVertex p) (hu : (gramIntrinsicCoreGraph p).Adj v u) :
    GramIntrinsicCoreVertexIsDirty p u := by
  have heS : S∈gramIntrinsicDamagedBlockSamples p (Sum.inr e) := by
    change (gramIntrinsicDamagedGraph p).Adj v.val (Sum.inr (Sum.inr e)) at he
    rw [hS] at he
    exact he
  obtain ⟨a,b,ha,hsa,hb,hsb,hbe,hfiber⟩ :=
    gramIntrinsicCoreSample_incident_dirty_endpoint_fiber p W v S hS hv e heS
  let t := gramIntrinsicCoreDirtyBlockVertex p ⟨b.1,hb⟩
  let w := gramIntrinsicCoreDirtyBlockVertex p e
  have ht : (gramIntrinsicCoreGraph p).Adj v t :=
    gramIntrinsicCoreSample_dirty_endpoint_neighbor p v S hS b hb hsb
  have hne : w≠t := by
    intro h
    have hh := congrArg Subtype.val (gramIntrinsicCoreDirtyBlockVertex_injective p h)
    exact hbe (hh.symm.trans ha.symm)
  have hwF : w∈(gramIntrinsicCoreGraph p).neighborFinset v :=
    (SimpleGraph.mem_neighborFinset (G := gramIntrinsicCoreGraph p) _ _).mpr he
  have htF : t∈(gramIntrinsicCoreGraph p).neighborFinset v :=
    (SimpleGraph.mem_neighborFinset (G := gramIntrinsicCoreGraph p) _ _).mpr ht
  have hsub : ({w,t} : Finset (GramIntrinsicCoreVertex p))⊆
      (gramIntrinsicCoreGraph p).neighborFinset v := by
    intro z hz
    rcases Finset.mem_insert.mp hz with h|h
    · exact h.symm ▸ hwF
    · exact (Finset.mem_singleton.mp h).symm ▸ htF
  have hc : ({w,t} : Finset (GramIntrinsicCoreVertex p)).card=2 := Finset.card_pair hne
  have hd := gramIntrinsicCore_degree_two_of_not_attachment p v hv
  have hEq : ({w,t} : Finset (GramIntrinsicCoreVertex p))=
      (gramIntrinsicCoreGraph p).neighborFinset v :=
    Finset.eq_of_subset_of_card_le hsub (by
      change (gramIntrinsicCoreGraph p).degree v≤({w,t} : Finset _).card
      rw [hd,hc])
  have huF := (SimpleGraph.mem_neighborFinset (G := gramIntrinsicCoreGraph p) _ _).mpr hu
  rw [←hEq] at huF
  rcases Finset.mem_insert.mp huF with h|h
  · exact ⟨e,congrArg Subtype.val h⟩
  · exact ⟨⟨b.1,hb⟩,congrArg Subtype.val (Finset.mem_singleton.mp h)⟩

/-- Bipartiteness is derived from the actual incidence graph: a neighbor
of a dirty block is an actual sample vertex. -/
theorem gramIntrinsicCore_adj_dirty_implies_sample {k : ℕ} (p : GramWickPattern k)
    (u v : GramIntrinsicCoreVertex p) (huv : (gramIntrinsicCoreGraph p).Adj u v)
    (hv : GramIntrinsicCoreVertexIsDirty p v) :
    ∃ S : Quotient p.sample,u.val=Sum.inl S := by
  obtain ⟨e,he⟩ := hv
  rcases hu : u.val with S|b
  · exact ⟨S,rfl⟩
  · change (gramIntrinsicDamagedGraph p).Adj u.val v.val at huv
    rw [hu,he] at huv
    exact False.elim huv

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `dirty_strip_singleton` -/

section

/-! # Genuine original singleton at a bare dirty-strip sample

The FULL damaged-graph degree2 hypothesis is explicit: it is the condition
remaining after hanging branches have been erased, not merely core degree2.
The actual Wick mate supplies two distinct nonloop dirty neighbors. Their
full block degrees sum to the whole original degree2, hence exactly one
original cyclic sample position. No singleton or endpoint count is assumed.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance dirtyStripSingletonQuotientFintype
    {X : Type*} [Finite X] (r : Setoid X) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance dirtyStripSingletonCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

private theorem dirtyStrip_nonloop_degree_one {k : ℕ} (p : GramWickPattern k)
    (e : gramIntrinsicDirtyOriginalEdges p) (S : Quotient p.sample)
    (he : S∈gramIntrinsicDamagedBlockSamples p (Sum.inr e))
    (hn : ¬GramIntrinsicDirtyLoop p e) : gramSampleDegree p {e.val} S=1 := by
  have hpos := (mem_gramActiveSamples p {e.val} S).mp he
  have hd : gramSampleDegree p {e.val} S=
      (if Quotient.mk p.sample e.val=S then 1 else 0)+
      (if Quotient.mk p.sample (nextIndex e.val)=S then 1 else 0) := by
    simp [gramSampleDegree]
  rw [hd] at hpos ⊢
  by_cases hs : Quotient.mk p.sample e.val=S
  · have ht : Quotient.mk p.sample (nextIndex e.val)≠S := by
      intro ht
      exact hn (hs.trans ht.symm)
    simp [hs,ht]
  · have ht : Quotient.mk p.sample (nextIndex e.val)=S := by
      by_contra ht
      simp [hs,ht] at hpos
    simp [hs,ht]

/-- The full original degree is derived from two ACTUAL nonloop dirty
blocks and their exhaustion of the FULL graph neighborhood. -/
theorem gramIntrinsicDirtyStripSample_full_degree {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (v : GramIntrinsicCoreVertex p) (S : Quotient p.sample)
    (hS : v.val=Sum.inl S) (hv : v∉gramIntrinsicCoreAttachments p)
    (e : gramIntrinsicDirtyOriginalEdges p)
    (he : (gramIntrinsicCoreGraph p).Adj v (gramIntrinsicCoreDirtyBlockVertex p e))
    (hfull : (gramIntrinsicDamagedGraph p).degree (Sum.inl S)=2) :
    gramSampleDegree p Finset.univ S=2 := by
  have heS : S∈gramIntrinsicDamagedBlockSamples p (Sum.inr e) := by
    change (gramIntrinsicDamagedGraph p).Adj v.val (Sum.inr (Sum.inr e)) at he
    rw [hS] at he
    exact he
  obtain ⟨a,b,ha,hsa,hb,hsb,hbe,hfiber⟩ :=
    gramIntrinsicCoreSample_incident_dirty_endpoint_fiber p W v S hS hv e heS
  have haD : a.1∈gramIntrinsicDirtyOriginalEdges p := ha.symm ▸ e.property
  let f : gramIntrinsicDirtyOriginalEdges p := ⟨b.1,hb⟩
  have hfS : S∈gramIntrinsicDamagedBlockSamples p (Sum.inr f) := by
    have h := gramIntrinsicCoreSample_dirty_endpoint_neighbor p v S hS b hb hsb
    change (gramIntrinsicDamagedGraph p).Adj v.val (Sum.inr (Sum.inr f)) at h
    rw [hS] at h
    exact h
  have heN : ¬GramIntrinsicDirtyLoop p e := by
    intro h
    have hn := gramIntrinsicCoreSample_dirty_endpoint_not_loop p v S hS hv a haD hsa
    apply hn
    change Quotient.mk p.sample a.1=Quotient.mk p.sample (nextIndex a.1)
    change Quotient.mk p.sample e.val=Quotient.mk p.sample (nextIndex e.val) at h
    simpa only [ha] using h
  have hfN : ¬GramIntrinsicDirtyLoop p f :=
    gramIntrinsicCoreSample_dirty_endpoint_not_loop p v S hS hv b hb hsb
  have hef : (Sum.inr e : GramIntrinsicDamagedBlock p)≠Sum.inr f := by
    intro h
    have hh := congrArg Subtype.val (Sum.inr.inj h)
    exact hbe (hh.symm.trans ha.symm)
  have heF : Sum.inr e∈gramIntrinsicSampleNeighborBlocks p S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,heS⟩
  have hfF : Sum.inr f∈gramIntrinsicSampleNeighborBlocks p S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hfS⟩
  have hsub : ({Sum.inr e,Sum.inr f} : Finset (GramIntrinsicDamagedBlock p))⊆
      gramIntrinsicSampleNeighborBlocks p S := by
    intro c hc
    rcases Finset.mem_insert.mp hc with h|h
    · exact h.symm ▸ heF
    · exact (Finset.mem_singleton.mp h).symm ▸ hfF
  have hcard : (gramIntrinsicSampleNeighborBlocks p S).card=2 :=
    (gramIntrinsic_sample_degree p S).symm.trans hfull
  have hEq : ({Sum.inr e,Sum.inr f} : Finset (GramIntrinsicDamagedBlock p))=
      gramIntrinsicSampleNeighborBlocks p S :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hef,hcard])
  have hsumN : (∑ c∈gramIntrinsicSampleNeighborBlocks p S,
      gramSampleDegree p (gramIntrinsicDamagedBlockEdges p c) S)=
      ∑ c : GramIntrinsicDamagedBlock p,gramSampleDegree p (gramIntrinsicDamagedBlockEdges p c) S := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro c _ hc
    apply Nat.eq_zero_of_not_pos
    intro hpos
    apply hc
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(mem_gramActiveSamples p _ _).mpr hpos⟩
  have hsum := sum_gramIntrinsicBlock_sample_degree p W S
  rw [←hsumN,←hEq,Finset.sum_pair hef] at hsum
  change gramSampleDegree p {e.val} S+gramSampleDegree p {f.val} S=
    gramSampleDegree p Finset.univ S at hsum
  rw [dirtyStrip_nonloop_degree_one p e S heS heN,
    dirtyStrip_nonloop_degree_one p f S hfS hfN] at hsum
  exact hsum.symm

/-- One original cyclic position remains. This uses FULL original sample
degree; core-degree2 alone, with hanging clean corners, would be insufficient. -/
theorem gramIntrinsicDirtyStripSample_positions_card {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (v : GramIntrinsicCoreVertex p) (S : Quotient p.sample)
    (hS : v.val=Sum.inl S) (hv : v∉gramIntrinsicCoreAttachments p)
    (e : gramIntrinsicDirtyOriginalEdges p)
    (he : (gramIntrinsicCoreGraph p).Adj v (gramIntrinsicCoreDirtyBlockVertex p e))
    (hfull : (gramIntrinsicDamagedGraph p).degree (Sum.inl S)=2) :
    (gramSamplePositions p S).card=1 := by
  have h := gramIntrinsicDirtyStripSample_full_degree p W v S hS hv e he hfull
  rw [gramSampleDegree_univ_eq_twice_positions] at h
  omega

/-- The exact ORIGINAL singleton predicate required by literal fresh
sample erasure, with its actual surviving trace position. -/
theorem gramIntrinsicDirtyStripSample_original_singleton {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (v : GramIntrinsicCoreVertex p) (S : Quotient p.sample)
    (hS : v.val=Sum.inl S) (hv : v∉gramIntrinsicCoreAttachments p)
    (e : gramIntrinsicDirtyOriginalEdges p)
    (he : (gramIntrinsicCoreGraph p).Adj v (gramIntrinsicCoreDirtyBlockVertex p e))
    (hfull : (gramIntrinsicDamagedGraph p).degree (Sum.inl S)=2) :
    ∃ i : Fin k,Quotient.mk p.sample i=S ∧ ∀ j,p.sample.r i j → j=i := by
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp
    (gramIntrinsicDirtyStripSample_positions_card p W v S hS hv e he hfull)
  have hiS : Quotient.mk p.sample i=S := by
    apply (mem_gramSamplePositions p S i).mp
    rw [hi]
    exact Finset.mem_singleton_self _
  refine ⟨i,hiS,?_⟩
  intro j hij
  have hj : j∈gramSamplePositions p S :=
    (mem_gramSamplePositions p S j).mpr ((Quotient.sound hij).symm.trans hiS)
  rw [hi] at hj
  exact Finset.mem_singleton.mp hj

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `dirty_strip_outgoing` -/

section

/-! # Actual dirty outgoing edge at a bare dirty-strip singleton

The original singleton is combined with the two DISTINCT original dirty
endpoint edges supplied by the actual Wick mate. Thus one endpoint is
outgoing. Singleton membership alone is not used as a dirty-edge premise.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

private theorem dirtyStrip_endpoint_at_singleton {k : ℕ} (p : GramWickPattern k)
    (i : Fin k) (hsingle : ∀ j,p.sample.r i j → j=i)
    (a : GramSampleEndpoint k)
    (ha : gramSampleEndpointClass p a=Quotient.mk p.sample i) :
    a.1=i ∨ nextIndex a.1=i := by
  by_cases hside : a.2=0
  · left
    have h : Quotient.mk p.sample a.1=Quotient.mk p.sample i := by
      simpa only [gramSampleEndpointClass,ite_eq_left hside] using ha
    exact hsingle _ (p.sample.symm (Quotient.exact h))
  · right
    have h : Quotient.mk p.sample (nextIndex a.1)=Quotient.mk p.sample i := by
      simpa only [gramSampleEndpointClass,ite_eq_right hside] using ha
    exact hsingle _ (p.sample.symm (Quotient.exact h))

/-- Actual dirty-strip incidence plus a genuine original singleton forces
its outgoing original edge to be dirty. The argument retains both actual
original dirty endpoint edges and their inequality. -/
theorem gramIntrinsicDirtyStripSample_outgoing_dirty {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (v : GramIntrinsicCoreVertex p) (S : Quotient p.sample)
    (hS : v.val=Sum.inl S) (hv : v∉gramIntrinsicCoreAttachments p)
    (e : gramIntrinsicDirtyOriginalEdges p)
    (he : (gramIntrinsicCoreGraph p).Adj v (gramIntrinsicCoreDirtyBlockVertex p e))
    (i : Fin k) (hiS : Quotient.mk p.sample i=S)
    (hsingle : ∀ j,p.sample.r i j → j=i) :
    i∈gramIntrinsicDirtyOriginalEdges p := by
  have heS : S∈gramIntrinsicDamagedBlockSamples p (Sum.inr e) := by
    change (gramIntrinsicDamagedGraph p).Adj v.val (Sum.inr (Sum.inr e)) at he
    rw [hS] at he
    exact he
  obtain ⟨a,b,ha,hsa,hb,hsb,hbe,_⟩ :=
    gramIntrinsicCoreSample_incident_dirty_endpoint_fiber p W v S hS hv e heS
  have haD : a.1∈gramIntrinsicDirtyOriginalEdges p := ha.symm ▸ e.property
  rcases dirtyStrip_endpoint_at_singleton p i hsingle a (hsa.trans hiS.symm) with h|h
  · exact h ▸ haD
  · rcases dirtyStrip_endpoint_at_singleton p i hsingle b (hsb.trans hiS.symm) with h'|h'
    · exact h' ▸ hb
    · exact False.elim (hbe (traceNextIndex_injective (h'.trans h.symm)))

/-- The post-erasure FULL degree-two condition supplies both the genuine
original singleton and its dirty outgoing edge; no covered-edge selector
or additional endpoint address is assumed. -/
theorem gramIntrinsicDirtyStripSample_original_dirty_singleton {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p)
    (v : GramIntrinsicCoreVertex p) (S : Quotient p.sample)
    (hS : v.val=Sum.inl S) (hv : v∉gramIntrinsicCoreAttachments p)
    (e : gramIntrinsicDirtyOriginalEdges p)
    (he : (gramIntrinsicCoreGraph p).Adj v (gramIntrinsicCoreDirtyBlockVertex p e))
    (hfull : (gramIntrinsicDamagedGraph p).degree (Sum.inl S)=2) :
    ∃ i : Fin k,Quotient.mk p.sample i=S ∧
      (∀ j,p.sample.r i j → j=i) ∧ i∈gramIntrinsicDirtyOriginalEdges p := by
  obtain ⟨i,hiS,hsingle⟩ :=
    gramIntrinsicDirtyStripSample_original_singleton p W v S hS hv e he (by
      rw [←SimpleGraph.ncard_neighborSet] at hfull ⊢
      exact hfull)
  exact ⟨i,hiS,hsingle,
    gramIntrinsicDirtyStripSample_outgoing_dirty p W v S hS hv e he i hiS hsingle⟩

end EllipsoidFitting.Graph.CompressedLiftGram

end
