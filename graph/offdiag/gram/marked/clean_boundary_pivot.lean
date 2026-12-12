import graph.offdiag.gram.marked.dirty_boundary_pivot
import graph.offdiag.gram.canonical.clean_port_insert

/-! # A safe clean pivot at the supplied original attachment tag

Both inner vertices are computed actual whole-path positions. The sample
and block tag cases use different chain orientations; neither selects an
extra pivot position or deduplicates the original attachment tags.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance boundaryCleanQuotientFintype
    {Y : Type*} [Finite Y] (r : Setoid Y) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance boundaryCleanCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

private noncomputable def cleanPivotAtChain {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p)
    (hfull : ∀v : GramIntrinsicDamagedVertex p,GramIntrinsicBridgeCore p v)
    (C : GramIntrinsicCoreSegmentClass p)
    (hlong : 4 < Nat.card (GramIntrinsicSegmentPhysicalEdge p C))
    (B N : GramIntrinsicCleanBlocks p) (S X : Quotient p.sample)
    (s n x b : GramIntrinsicCoreVertex p)
    (hs : s.val=Sum.inl S) (hn : n.val=Sum.inr (Sum.inl N))
    (hx : x.val=Sum.inl X) (hb : b.val=Sum.inr (Sum.inl B))
    (hsn : (gramIntrinsicCoreGraph p).Adj s n)
    (hnx : (gramIntrinsicCoreGraph p).Adj n x)
    (hxb : (gramIntrinsicCoreGraph p).Adj x b) (hSX : S≠X) (hBN : B≠N)
    (hnu : n∉gramIntrinsicCoreAttachments p) (hxu : x∉gramIntrinsicCoreAttachments p)
    (hcomponent : Quotient.mk (gramIntrinsicCoreDartGraph p).reachableSetoid
      (⟨(n,x),hnx⟩ : GramIntrinsicCoreDart p)=C) : GramCleanLongStripPivot p C := by
  have hBF : Sum.inr (Sum.inl B)∈(gramIntrinsicDamagedGraph p).neighborFinset (.inl X) := by
    apply (SimpleGraph.mem_neighborFinset (G := gramIntrinsicDamagedGraph p) _ _).mpr
    have h := hxb
    change (gramIntrinsicDamagedGraph p).Adj x.val b.val at h
    rw [hx,hb] at h
    exact h
  have hNF : Sum.inr (Sum.inl N)∈(gramIntrinsicDamagedGraph p).neighborFinset (.inl X) := by
    apply (SimpleGraph.mem_neighborFinset (G := gramIntrinsicDamagedGraph p) _ _).mpr
    have h := hnx.symm
    change (gramIntrinsicDamagedGraph p).Adj x.val n.val at h
    rw [hx,hn] at h
    exact h
  have hsub : ({Sum.inr (Sum.inl B),Sum.inr (Sum.inl N)} : Finset (GramIntrinsicDamagedVertex p))⊆
      (gramIntrinsicDamagedGraph p).neighborFinset (.inl X) := by
    intro z hz
    rcases Finset.mem_insert.mp hz with h|h
    · exact h.symm ▸ hBF
    · exact (Finset.mem_singleton.mp h).symm ▸ hNF
  have hne : (Sum.inr (Sum.inl B) : GramIntrinsicDamagedVertex p)≠Sum.inr (Sum.inl N) := by
    intro h
    exact hBN (Sum.inl.inj (Sum.inr.inj h))
  have hdX : (gramIntrinsicDamagedGraph p).degree (.inl X)=2 := by
    have h := gramAllCore_unmarked_full_degree p hfull x hxu
    rw [hx] at h
    exact h
  have hneighbors : (gramIntrinsicDamagedGraph p).neighborFinset (.inl X)=
      {Sum.inr (Sum.inl B),Sum.inr (Sum.inl N)} := by
    symm
    apply Finset.eq_of_subset_of_card_le hsub
    change (gramIntrinsicDamagedGraph p).degree (.inl X)≤
      ({Sum.inr (Sum.inl B),Sum.inr (Sum.inl N)} : Finset _).card
    rw [hdX,Finset.card_pair hne]
  have hdN : (gramIntrinsicDamagedGraph p).degree (.inr (.inl N))=2 := by
    have h := gramAllCore_unmarked_full_degree p hfull n hnu
    rw [hn] at h
    exact h
  have hcard : (gramIntrinsicCleanBlockEdges p N).card=2 :=
    (gramIntrinsicCleanBlock_active_card p W N).symm.trans
      ((gramIntrinsic_block_degree p (.inl N)).symm.trans hdN)
  have hsx : s≠x := by
    intro h
    have he := congrArg Subtype.val h
    rw [hs,hx] at he
    exact hSX (Sum.inl.inj he)
  have hnb : n≠b := by
    intro h
    have he := congrArg Subtype.val h
    rw [hn,hb] at he
    exact hBN (Sum.inl.inj (Sum.inr.inj he)).symm
  have hl : 4 < Nat.card (GramIntrinsicSegmentPhysicalEdge p
      (Quotient.mk (gramIntrinsicCoreDartGraph p).reachableSetoid
        (⟨(n,x),hnx⟩ : GramIntrinsicCoreDart p))) := by
    rw [hcomponent]
    exact hlong
  have hf := gramIntrinsicCoreSegment_long_chain_no_fold p s n x b hsn hnx hxb hsx hnb hl
  have hno : S∉gramActiveSamples p (gramIntrinsicCleanBlockEdges p B) := by
    intro h
    apply hf
    change (gramIntrinsicDamagedGraph p).Adj b.val s.val
    rw [hb,hs]
    exact h
  exact ⟨B,N,S,X,s,n,x,b,hs,hn,hx,hb,hsn,hnx,hxb,hSX,hBN,hnu,hxu,
    hcomponent,hneighbors,hcard,hno⟩

/-- A real clean tagged boundary supplies a safe pivot at that same mark.
The two endpoint marks may lie at one physical attachment vertex. -/
theorem exists_gramMarkedCleanBoundaryPivot_data {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p)
    (hfull : ∀v : GramIntrinsicDamagedVertex p,GramIntrinsicBridgeCore p v)
    (z : GramIntrinsicTaggedCorePort p)
    (hc : (gramIntrinsicTaggedCorePort_original z).1∈gramIntrinsicCoveredEdges p)
    (hlong : 4 < Nat.card (GramIntrinsicSegmentPhysicalEdge p
      (gramIntrinsicCoreBoundarySegmentProjection p (gramIntrinsicTaggedCorePortBoundary p z)))) :
    ∃P : GramCleanLongStripPivot p
      (gramIntrinsicCoreBoundarySegmentProjection p (gramIntrinsicTaggedCorePortBoundary p z)),
      (P.s=gramIntrinsicTaggedCorePort_attachment z ∧
        (gramIntrinsicTaggedCorePort_original z).1∈gramIntrinsicCleanBlockEdges p P.N ∧
        gramSampleEndpointClass p (gramIntrinsicTaggedCorePort_original z)=P.S) ∨
      (P.b=gramIntrinsicTaggedCorePort_attachment z ∧
        (gramIntrinsicTaggedCorePort_original z).1∈gramIntrinsicCleanBlockEdges p P.B ∧
        gramSampleEndpointClass p (gramIntrinsicTaggedCorePort_original z)=P.X) := by
  let d := gramIntrinsicTaggedCorePortBoundary p z
  let d2 := gramMarkedBoundarySecondDart p d
  let d4 := gramMarkedBoundaryThirdDart p d
  let C := gramIntrinsicCoreBoundarySegmentProjection p d
  obtain ⟨h2,h4,hn1,hn2,hne0,hne1,hcomp⟩ := gramMarkedBoundary_first_three p d hlong
  let a : GramCleanIncidencePort p := ⟨gramIntrinsicTaggedCorePort_original z,hc⟩
  let B0 := gramCleanIncidencePortBlock p a
  let S0 := gramSampleEndpointClass p a.val
  have hblock : gramIntrinsicDamagedBlockOfEdge p a.val.1=Sum.inl B0 :=
    gramIntrinsicDamagedBlock_mem_unique p W a.val.1 _ _
      (gramIntrinsicDamagedBlockOfEdge_mem p a.val.1) (gramCleanIncidencePortBlock_mem p a)
  have hedge := gramIntrinsicTaggedCorePortBoundary_edge p z
  change s(Sum.inl S0,Sum.inr (gramIntrinsicDamagedBlockOfEdge p a.val.1))=
    s(d.val.fst.val,d.val.snd.val) at hedge
  rw [hblock] at hedge
  rcases Sym2.eq_iff.mp hedge with ⟨hs0,hn0⟩|⟨hx0,hb0⟩
  · have hn : d.val.snd.val=Sum.inr (Sum.inl B0) := hn0.symm
    have hs : d.val.fst.val=Sum.inl S0 := hs0.symm
    have hnx : (gramIntrinsicCoreGraph p).Adj d.val.snd d2.snd := by
      have h := d2.adj
      rw [h2] at h
      exact h
    have hxb : (gramIntrinsicCoreGraph p).Adj d2.snd d4.snd := by
      have h := d4.adj
      rw [h4] at h
      exact h
    have hxLabel : ∃X : Quotient p.sample,d2.snd.val=Sum.inl X := by
      rcases hx : d2.snd.val with X|c
      · exact ⟨X,rfl⟩
      · have h := hnx
        change (gramIntrinsicDamagedGraph p).Adj d.val.snd.val d2.snd.val at h
        rw [hn,hx] at h
        exact False.elim h
    obtain ⟨X,hx⟩ := hxLabel
    have hbLabel : ∃B : GramIntrinsicCleanBlocks p,d4.snd.val=Sum.inr (Sum.inl B) := by
      rcases hb : d4.snd.val with T|c
      · have h := hxb
        change (gramIntrinsicDamagedGraph p).Adj d2.snd.val d4.snd.val at h
        rw [hx,hb] at h
        exact False.elim h
      · rcases c with B|e
        · exact ⟨B,rfl⟩
        · have he : d4.snd=gramIntrinsicCoreDirtyBlockVertex p e := Subtype.ext hb
          obtain ⟨f,hf⟩ := gramIntrinsicCoreSample_neighbors_dirty_of_one p W d2.snd X hx hn2 e
            (he ▸ hxb) d.val.snd hnx.symm
          have hh := hn.symm.trans hf
          cases Sum.inr.inj hh
    obtain ⟨B,hb⟩ := hbLabel
    have hSX : S0≠X := by
      intro h
      apply hne0
      apply Subtype.ext
      rw [hs,hx,h]
    have hBN : B≠B0 := by
      intro h
      apply hne1
      apply Subtype.ext
      rw [hn,hb,h]
    have hd : (⟨(d.val.snd,d2.snd),hnx⟩ : GramIntrinsicCoreDart p)=d2 := by
      apply SimpleGraph.Dart.ext
      exact Prod.ext h2.symm rfl
    have hcomponent : Quotient.mk (gramIntrinsicCoreDartGraph p).reachableSetoid
        (⟨(d.val.snd,d2.snd),hnx⟩ : GramIntrinsicCoreDart p)=C := by
      rw [hd]
      exact hcomp
    let P := cleanPivotAtChain p W hfull C hlong B B0 S0 X
      d.val.fst d.val.snd d2.snd d4.snd hs hn hx hb d.val.adj hnx hxb
      hSX hBN hn1 hn2 hcomponent
    exact ⟨P,Or.inl ⟨rfl,gramCleanIncidencePortBlock_mem p a,rfl⟩⟩
  · have hx : d.val.snd.val=Sum.inl S0 := hx0.symm
    have hb : d.val.fst.val=Sum.inr (Sum.inl B0) := hb0.symm
    have hxn : (gramIntrinsicCoreGraph p).Adj d.val.snd d2.snd := by
      have h := d2.adj
      rw [h2] at h
      exact h
    have hns : (gramIntrinsicCoreGraph p).Adj d2.snd d4.snd := by
      have h := d4.adj
      rw [h4] at h
      exact h
    have hnLabel : ∃N : GramIntrinsicCleanBlocks p,d2.snd.val=Sum.inr (Sum.inl N) := by
      rcases hn : d2.snd.val with T|c
      · have h := hxn
        change (gramIntrinsicDamagedGraph p).Adj d.val.snd.val d2.snd.val at h
        rw [hx,hn] at h
        exact False.elim h
      · rcases c with N|e
        · exact ⟨N,rfl⟩
        · have he : d2.snd=gramIntrinsicCoreDirtyBlockVertex p e := Subtype.ext hn
          obtain ⟨f,hf⟩ := gramIntrinsicCoreSample_neighbors_dirty_of_one p W d.val.snd S0 hx hn1 e
            (he ▸ hxn) d.val.fst d.val.adj.symm
          have hh := hb.symm.trans hf
          cases Sum.inr.inj hh
    obtain ⟨N,hn⟩ := hnLabel
    have hsLabel : ∃S : Quotient p.sample,d4.snd.val=Sum.inl S := by
      rcases hs : d4.snd.val with S|c
      · exact ⟨S,rfl⟩
      · have h := hns
        change (gramIntrinsicDamagedGraph p).Adj d2.snd.val d4.snd.val at h
        rw [hn,hs] at h
        exact False.elim h
    obtain ⟨S,hs⟩ := hsLabel
    have hSX : S≠S0 := by
      intro h
      apply hne1
      apply Subtype.ext
      rw [hx,hs,h]
    have hBN : B0≠N := by
      intro h
      apply hne0
      apply Subtype.ext
      rw [hb,hn,h]
    have hd : (⟨(d2.snd,d.val.snd),hxn.symm⟩ : GramIntrinsicCoreDart p)=d2.symm := by
      apply SimpleGraph.Dart.ext
      exact Prod.ext rfl h2.symm
    have hcomponent : Quotient.mk (gramIntrinsicCoreDartGraph p).reachableSetoid
        (⟨(d2.snd,d.val.snd),hxn.symm⟩ : GramIntrinsicCoreDart p)=C := by
      rw [hd,gramIntrinsicCoreDart_class_symm]
      exact hcomp
    let P := cleanPivotAtChain p W hfull C hlong B0 N S S0
      d4.snd d2.snd d.val.snd d.val.fst hs hn hx hb hns.symm hxn.symm d.val.adj.symm
      hSX hBN hn2 hn1 hcomponent
    exact ⟨P,Or.inr ⟨rfl,gramCleanIncidencePortBlock_mem p a,rfl⟩⟩

/-- The attachment-only projection; the data theorem above additionally
retains the selected original incidence and sample class. -/
theorem exists_gramMarkedCleanBoundaryPivot {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p)
    (hfull : ∀v : GramIntrinsicDamagedVertex p,GramIntrinsicBridgeCore p v)
    (z : GramIntrinsicTaggedCorePort p)
    (hc : (gramIntrinsicTaggedCorePort_original z).1∈gramIntrinsicCoveredEdges p)
    (hlong : 4 < Nat.card (GramIntrinsicSegmentPhysicalEdge p
      (gramIntrinsicCoreBoundarySegmentProjection p (gramIntrinsicTaggedCorePortBoundary p z)))) :
    ∃P : GramCleanLongStripPivot p
      (gramIntrinsicCoreBoundarySegmentProjection p (gramIntrinsicTaggedCorePortBoundary p z)),
      P.s=gramIntrinsicTaggedCorePort_attachment z ∨ P.b=gramIntrinsicTaggedCorePort_attachment z := by
  obtain ⟨P,h⟩ := exists_gramMarkedCleanBoundaryPivot_data p W hfull z hc hlong
  rcases h with h|h
  · exact ⟨P,Or.inl h.1⟩
  · exact ⟨P,Or.inr h.1⟩

end EllipsoidFitting.Graph.CompressedLiftGram
