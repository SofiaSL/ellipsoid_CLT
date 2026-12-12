import graph.offdiag.gram.bare.core
import graph.offdiag.gram.intrinsic.segment_coordinates
import graph.offdiag.gram.intrinsic.segment_pivot_geometry
import graph.offdiag.gram.intrinsic.dirty_strip_outgoing
import graph.offdiag.gram.intrinsic.segment

/-!
# Core

This module collects the following parts, each in its own section:

- `core_size`: Literal original length is controlled by actual all-core incidence size
- `core_strip_pivot`: Genuine clean or dirty contraction pivots in a long all-core strip
-/

/-! ## `core_size` -/

section

/-! # Literal original length is controlled by actual all-core incidence size

Clean support length equals its actual sample-incidence count. Dirty
original loops contribute the explicit one-incidence correction already
present in the checked ledger. Thus this is an occurrence bound, not an
inference that a small quotient alone forces a short original word.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance allCoreSizeQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance allCoreSizeVertexFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _
noncomputable local instance allCoreSizeEdgeFintype
    {A : Type*} [Finite A] (G : SimpleGraph A) : Fintype G.edgeSet := Fintype.ofFinite _

 theorem gramIntrinsic_length_le_damaged_incidences {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) :
    k≤ Nat.card (GramIntrinsicDamagedIncidence p) := by
  have hI := gramIntrinsicDamagedIncidence_card_add_loops p W
  have hloop := Finset.card_le_card (Finset.subset_univ (gramIntrinsicDirtyLoopEdges p))
  simp only [Finset.card_univ,Fintype.card_coe] at hloop
  omega

 theorem gramIntrinsic_length_le_full_edges {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) :
    k≤(gramIntrinsicDamagedGraph p).edgeFinset.card := by
  have hE : (gramIntrinsicDamagedGraph p).edgeFinset.card=
      Nat.card (GramIntrinsicDamagedIncidence p) := by
    rw [SimpleGraph.edgeFinset_card,←Nat.card_eq_fintype_card]
    exact (Nat.card_congr (gramIntrinsicDamagedIncidenceEdgeEquiv p)).symm
  rw [hE]
  exact gramIntrinsic_length_le_damaged_incidences p W

/-- A genuine all-core minimum retains enough actual physical incidences
to control every original edge occurrence. -/
theorem gramAllCore_length_le_core_edges {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p)
    (_hmin : gramMinimalPattern W=p) (_hk : 0< k)
    (hfull : ∀v : GramIntrinsicDamagedVertex p,GramIntrinsicBridgeCore p v) :
    k≤(gramIntrinsicCoreGraph p).edgeFinset.card := by
  rw [(gramBareCoreGraphIso p hfull).card_edgeFinset_eq]
  exact gramIntrinsic_length_le_full_edges p W

 theorem gramAllCore_length_le_core_physical_edges {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p)
    (hmin : gramMinimalPattern W=p) (hk : 0< k)
    (hfull : ∀v : GramIntrinsicDamagedVertex p,GramIntrinsicBridgeCore p v) :
    k≤ Nat.card (GramIntrinsicCorePhysicalEdge p) := by
  simpa only [GramIntrinsicCorePhysicalEdge,SimpleGraph.edgeFinset_card,
    ←Nat.card_eq_fintype_card] using gramAllCore_length_le_core_edges p W hmin hk hfull

/-- The actual loop-corrected Euler ledger also gives a conservative
vertex-plus-deficit bound, with no bound on label dimensions supplied. -/
theorem gramAllCore_length_add_one_le_core_vertices_add_deficit {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p)
    (hmin : gramMinimalPattern W=p) (hk : 0< k)
    (hfull : ∀v : GramIntrinsicDamagedVertex p,GramIntrinsicBridgeCore p v) :
    k+1≤ Nat.card (GramIntrinsicCoreVertex p)+2*(gramDimensionDeficit p).toNat := by
  have hcoord : gramCoordinateSetoid W.val=p.coordinate :=
    congrArg GramWickPattern.coordinate hmin
  have hD := gramIntrinsicDirtyCoordinateClasses_card_le_three_deficit p W hcoord hk
  have hn := gram_dimension_deficit_nonneg p W hk
  have hδ : gramDimensionDeficit p=((gramDimensionDeficit p).toNat : ℤ) :=
    (Int.toNat_of_nonneg hn).symm
  have hledger := gramIntrinsicDamaged_loop_ledger p W
  rw [hδ] at hledger
  have hV : Nat.card (GramIntrinsicDamagedVertex p)=Nat.card (GramIntrinsicCoreVertex p) :=
    (Nat.card_congr (gramBareCoreGraphIso p hfull).toEquiv).symm
  rw [hV] at hledger
  have hI := gramIntrinsic_length_le_damaged_incidences p W
  omega

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `core_strip_pivot` -/

section

/-! # Genuine clean or dirty contraction pivots in a long all-core strip

Every datum is chosen from original incidences. The clean alternative
contains the actual full sample neighbor fiber and a two-edge intrinsic
clean block; the dirty alternative is an actual original singleton with
a dirty outgoing edge. No endpoint cover or old-clean inverse is assumed.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance stripPivotQuotientFintype
    {Y : Type*} [Finite Y] (r : Setoid Y) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance stripPivotCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

structure GramCleanLongStripPivot {k : ℕ} (p : GramWickPattern k)
    (C : GramIntrinsicCoreSegmentClass p) where
  B : GramIntrinsicCleanBlocks p
  N : GramIntrinsicCleanBlocks p
  S : Quotient p.sample
  X : Quotient p.sample
  s : GramIntrinsicCoreVertex p
  n : GramIntrinsicCoreVertex p
  x : GramIntrinsicCoreVertex p
  b : GramIntrinsicCoreVertex p
  sample_left : s.val=Sum.inl S
  block_unit : n.val=Sum.inr (Sum.inl N)
  sample_fresh : x.val=Sum.inl X
  block_retained : b.val=Sum.inr (Sum.inl B)
  left_adj : (gramIntrinsicCoreGraph p).Adj s n
  middle_adj : (gramIntrinsicCoreGraph p).Adj n x
  right_adj : (gramIntrinsicCoreGraph p).Adj x b
  sample_ne : S≠X
  block_ne : B≠N
  unit_unmarked : n∉gramIntrinsicCoreAttachments p
  sample_unmarked : x∉gramIntrinsicCoreAttachments p
  component : Quotient.mk (gramIntrinsicCoreDartGraph p).reachableSetoid
    (⟨(n,x),middle_adj⟩ : GramIntrinsicCoreDart p)=C
  full_neighbors : (gramIntrinsicDamagedGraph p).neighborFinset (Sum.inl X)=
    {Sum.inr (Sum.inl B),Sum.inr (Sum.inl N)}
  unit_card : (gramIntrinsicCleanBlockEdges p N).card=2
  no_fold : S∉gramActiveSamples p (gramIntrinsicCleanBlockEdges p B)

/-- The selected original singleton retains its true long-component
location, so later nonloop exclusion can use the actual four-cycle lemma. -/
structure GramDirtyLongStripPivot {k : ℕ} (p : GramWickPattern k)
    (C : GramIntrinsicCoreSegmentClass p) where
  incidence : GramInternalBlockSampleDart p C
  edge : gramIntrinsicDirtyOriginalEdges p
  block_eq : incidence.block=Sum.inr edge
  index : Fin k
  sample_eq : Quotient.mk p.sample index=incidence.sample
  singleton : ∀j,p.sample.r index j → j=index
  outgoing_dirty : index∈gramIntrinsicDirtyOriginalEdges p

private theorem clean_pivot_of_internal_dart {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p)
    (hfull : ∀v : GramIntrinsicDamagedVertex p,GramIntrinsicBridgeCore p v)
    (C : GramIntrinsicCoreSegmentClass p)
    (hlong : 4 < Nat.card (GramIntrinsicSegmentPhysicalEdge p C))
    (D : GramInternalBlockSampleDart p C) (N : GramIntrinsicCleanBlocks p)
    (hN : D.block=Sum.inl N) : Nonempty (GramCleanLongStripPivot p C) := by
  let n := D.dart.fst
  let x := D.dart.snd
  let X := D.sample
  have hn : n.val=Sum.inr (Sum.inl N) := D.source.trans (congrArg Sum.inr hN)
  have hx : x.val=Sum.inl X := D.target
  have hnx : (gramIntrinsicCoreGraph p).Adj n x := D.dart.adj
  obtain ⟨s,hns,hsx⟩ := gramIntrinsicCore_other_neighbor p n x D.source_unmarked
  obtain ⟨b,hxb,hbn⟩ := gramIntrinsicCore_other_neighbor p x n D.target_unmarked
  have hsLabel : ∃S : Quotient p.sample,s.val=Sum.inl S := by
    rcases hs : s.val with S|c
    · exact ⟨S,rfl⟩
    · have h := hns
      change (gramIntrinsicDamagedGraph p).Adj n.val s.val at h
      rw [hn,hs] at h
      exact False.elim h
  obtain ⟨S,hs⟩ := hsLabel
  have hbLabel : ∃B : GramIntrinsicCleanBlocks p,b.val=Sum.inr (Sum.inl B) := by
    rcases hb : b.val with T|c
    · have h := hxb
      change (gramIntrinsicDamagedGraph p).Adj x.val b.val at h
      rw [hx,hb] at h
      exact False.elim h
    · rcases c with B|e
      · exact ⟨B,rfl⟩
      · have hbEq : b=gramIntrinsicCoreDirtyBlockVertex p e := Subtype.ext hb
        have he : (gramIntrinsicCoreGraph p).Adj x (gramIntrinsicCoreDirtyBlockVertex p e) :=
          hbEq ▸ hxb
        obtain ⟨f,hf⟩ := gramIntrinsicCoreSample_neighbors_dirty_of_one p W x X hx
          D.target_unmarked e he n hnx.symm
        have hh := hn.symm.trans hf
        cases Sum.inr.inj hh
  obtain ⟨B,hb⟩ := hbLabel
  have hBN : B≠N := by
    intro h
    apply hbn
    apply Subtype.ext
    rw [hb,hn,h]
  have hSX : S≠X := by
    intro h
    apply hsx
    apply Subtype.ext
    rw [hs,hx,h]
  have hcomponent : Quotient.mk (gramIntrinsicCoreDartGraph p).reachableSetoid
      (⟨(n,x),hnx⟩ : GramIntrinsicCoreDart p)=C := D.component
  have hlong' : 4 < Nat.card (GramIntrinsicSegmentPhysicalEdge p
      (Quotient.mk (gramIntrinsicCoreDartGraph p).reachableSetoid
        (⟨(n,x),hnx⟩ : GramIntrinsicCoreDart p))) := by
    rw [hcomponent]
    exact hlong
  have hfold := gramIntrinsicCoreSegment_long_chain_no_fold p s n x b hns.symm hnx hxb
    hsx (Ne.symm hbn) hlong'
  have hno : S∉gramActiveSamples p (gramIntrinsicCleanBlockEdges p B) := by
    intro h
    apply hfold
    change (gramIntrinsicDamagedGraph p).Adj b.val s.val
    rw [hb,hs]
    exact h
  have hdX : (gramIntrinsicDamagedGraph p).degree (Sum.inl X)=2 := by
    have h := gramAllCore_unmarked_full_degree p hfull x D.target_unmarked
    rw [hx] at h
    exact h
  have hNF : Sum.inr (Sum.inl N)∈(gramIntrinsicDamagedGraph p).neighborFinset (Sum.inl X) := by
    apply (SimpleGraph.mem_neighborFinset (G := gramIntrinsicDamagedGraph p)
      (Sum.inl X) (Sum.inr (Sum.inl N))).mpr
    have h := hnx.symm
    change (gramIntrinsicDamagedGraph p).Adj x.val n.val at h
    rw [hx,hn] at h
    exact h
  have hBF : Sum.inr (Sum.inl B)∈(gramIntrinsicDamagedGraph p).neighborFinset (Sum.inl X) := by
    apply (SimpleGraph.mem_neighborFinset (G := gramIntrinsicDamagedGraph p)
      (Sum.inl X) (Sum.inr (Sum.inl B))).mpr
    have h := hxb
    change (gramIntrinsicDamagedGraph p).Adj x.val b.val at h
    rw [hx,hb] at h
    exact h
  have hblockNe : (Sum.inr (Sum.inl B) : GramIntrinsicDamagedVertex p)≠Sum.inr (Sum.inl N) := by
    intro h
    exact hBN (Sum.inl.inj (Sum.inr.inj h))
  have hsub : ({Sum.inr (Sum.inl B),Sum.inr (Sum.inl N)} :
      Finset (GramIntrinsicDamagedVertex p))⊆
      (gramIntrinsicDamagedGraph p).neighborFinset (Sum.inl X) := by
    intro z hz
    rcases Finset.mem_insert.mp hz with h|h
    · exact h.symm ▸ hBF
    · exact (Finset.mem_singleton.mp h).symm ▸ hNF
  have hneighbors : (gramIntrinsicDamagedGraph p).neighborFinset (Sum.inl X)=
      {Sum.inr (Sum.inl B),Sum.inr (Sum.inl N)} := by
    symm
    apply Finset.eq_of_subset_of_card_le hsub
    change (gramIntrinsicDamagedGraph p).degree (Sum.inl X)≤
      ({Sum.inr (Sum.inl B),Sum.inr (Sum.inl N)} : Finset _).card
    rw [hdX,Finset.card_pair hblockNe]
  have hdN : (gramIntrinsicDamagedGraph p).degree (Sum.inr (Sum.inl N))=2 := by
    have h := gramAllCore_unmarked_full_degree p hfull n D.source_unmarked
    rw [hn] at h
    exact h
  have hactive : (gramActiveSamples p (gramIntrinsicCleanBlockEdges p N)).card=2 :=
    (gramIntrinsic_block_degree p (Sum.inl N)).symm.trans hdN
  have hcard : (gramIntrinsicCleanBlockEdges p N).card=2 :=
    (gramIntrinsicCleanBlock_active_card p W N).symm.trans hactive
  exact ⟨⟨B,N,S,X,s,n,x,b,hs,hn,hx,hb,hns.symm,hnx,hxb,hSX,hBN,
    D.source_unmarked,D.target_unmarked,hcomponent,hneighbors,hcard,hno⟩⟩

/-- A real long marked segment at an actual all-core word supplies a
safe clean-unit pivot OR an original dirty singleton outgoing edge.
The full-degree and neighbor-cover facts are derived, not supplied. -/
theorem gramAllCore_long_segment_pivot_data {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k)
    (hfull : ∀v : GramIntrinsicDamagedVertex p,GramIntrinsicBridgeCore p v)
    (hA : (gramIntrinsicCoreAttachments p).Nonempty)
    (C : GramIntrinsicCoreSegmentClass p)
    (hlong : 4 < Nat.card (GramIntrinsicSegmentPhysicalEdge p C)) :
    Nonempty (GramCleanLongStripPivot p C) ∨ Nonempty (GramDirtyLongStripPivot p C) := by
  obtain ⟨D⟩ := exists_gramInternalBlockSampleDart p hk hA C (by omega)
  rcases hb : D.block with N|e
  · exact Or.inl (clean_pivot_of_internal_dart p W hfull C hlong D N hb)
  · right
    have hn : D.dart.fst=gramIntrinsicCoreDirtyBlockVertex p e :=
      Subtype.ext (D.source.trans (congrArg Sum.inr hb))
    have he : (gramIntrinsicCoreGraph p).Adj D.dart.snd (gramIntrinsicCoreDirtyBlockVertex p e) :=
      hn ▸ D.dart.adj.symm
    have hd : (gramIntrinsicDamagedGraph p).degree (Sum.inl D.sample)=2 := by
      have h := gramAllCore_unmarked_full_degree p hfull D.dart.snd D.target_unmarked
      rw [D.target] at h
      exact h
    obtain ⟨i,hi,hsingle,hdirty⟩ := gramIntrinsicDirtyStripSample_original_dirty_singleton p W
      D.dart.snd D.sample D.target D.target_unmarked e he (by
        rw [←SimpleGraph.ncard_neighborSet] at hd ⊢
        exact hd)
    exact ⟨⟨D,e,hb,i,hi,hsingle,hdirty⟩⟩

/-- The original singleton projection, when only its literal index is needed. -/
theorem gramAllCore_long_segment_pivot {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k)
    (hfull : ∀v : GramIntrinsicDamagedVertex p,GramIntrinsicBridgeCore p v)
    (hA : (gramIntrinsicCoreAttachments p).Nonempty)
    (C : GramIntrinsicCoreSegmentClass p)
    (hlong : 4 < Nat.card (GramIntrinsicSegmentPhysicalEdge p C)) :
    Nonempty (GramCleanLongStripPivot p C) ∨
      ∃i : Fin k,(∀j,p.sample.r i j → j=i) ∧ i∈gramIntrinsicDirtyOriginalEdges p := by
  rcases gramAllCore_long_segment_pivot_data p W hk hfull hA C hlong with h|h
  · exact Or.inl h
  · obtain ⟨D⟩ := h
    exact Or.inr ⟨D.index,D.singleton,D.outgoing_dirty⟩

end EllipsoidFitting.Graph.CompressedLiftGram

end
