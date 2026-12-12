import graph.offdiag.gram.marked.dirty_boundary_pivot

/-! # The literal chart at a long dirty target root

A dirty block can be an attachment only at a dirty loop, whose sample
neighbor is itself marked. Consequently a long dirty tagged boundary is
rooted at its actual sample endpoint. The original target side then
identifies the erased singleton with the literal tagged original edge.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance dirtyRootChartQuotientFintype
    {Y : Type*} [Finite Y] (r : Setoid Y) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance dirtyRootChartCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

private theorem dirtyBlock_core_degree_le_two {k : ℕ} (p : GramWickPattern k)
    (hfull : ∀v : GramIntrinsicDamagedVertex p,GramIntrinsicBridgeCore p v)
    (v : GramIntrinsicCoreVertex p) (e : gramIntrinsicDirtyOriginalEdges p)
    (hv : v.val=Sum.inr (Sum.inr e)) :
    (gramIntrinsicCoreGraph p).degree v≤2 := by
  have hf : (gramIntrinsicDamagedGraph p).degree (Sum.inr (Sum.inr e))≤2 := by
    rw [gramIntrinsic_block_degree]
    change (gramActiveSamples p {e.val}).card≤2
    have h := gramIntrinsic_single_edge_active_card p e
    omega
  have he := (gramBareCoreGraphIso p hfull).degree_eq v
  change (gramIntrinsicDamagedGraph p).degree v.val=(gramIntrinsicCoreGraph p).degree v at he
  rw [hv] at he
  omega

/-- Marked dirty blocks cannot have an unmarked sample neighbor.
The dirty-loop correction is used explicitly. -/
theorem gramMarkedDirtyBlock_neighbor_marked {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k)
    (hfull : ∀v : GramIntrinsicDamagedVertex p,GramIntrinsicBridgeCore p v)
    (v u : GramIntrinsicCoreVertex p) (e : gramIntrinsicDirtyOriginalEdges p)
    (hv : v.val=Sum.inr (Sum.inr e)) (hm : v∈gramIntrinsicCoreAttachments p)
    (hu : (gramIntrinsicCoreGraph p).Adj v u) :
    u∈gramIntrinsicCoreAttachments p := by
  have hd := dirtyBlock_core_degree_le_two p hfull v e hv
  have hlow : (gramIntrinsicCoreGraph p).degree v≤1 := by
    rcases Finset.mem_union.mp hm with hb|hn
    · have h := (Finset.mem_filter.mp hb).2
      rcases h with h|h
      · exact h
      · omega
    · obtain ⟨f,hf,hvS⟩ := (Finset.mem_filter.mp hn).2
      rw [hv] at hvS
      cases hvS
  obtain ⟨f,hf,hvf⟩ := gramIntrinsicCoreGraph_low_is_dirty_loop p W hk v hlow
  have hl : Quotient.mk p.sample f.val=Quotient.mk p.sample (nextIndex f.val) :=
    (Finset.mem_filter.mp hf).2
  have hadj : (gramIntrinsicDamagedGraph p).Adj (Sum.inr (Sum.inr f)) u.val := by
    change (gramIntrinsicDamagedGraph p).Adj v.val u.val at hu
    rw [hvf] at hu
    exact hu
  have hlabel : u.val=Sum.inl (Quotient.mk p.sample f.val) := by
    cases hU : u.val with
    | inl S =>
      rw [hU] at hadj
      change S∈gramActiveSamples p {f.val} at hadj
      rw [gramIntrinsic_single_edge_active] at hadj
      have hs : S=Quotient.mk p.sample f.val := by
        rcases Finset.mem_insert.mp hadj with h|h
        · exact h
        · exact (Finset.mem_singleton.mp h).trans hl.symm
      exact congrArg Sum.inl hs
    | inr b =>
      rw [hU] at hadj
      exact False.elim hadj
  exact Finset.mem_union_right _ (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,f,hf,hlabel⟩)

section
variable {k : ℕ} (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0 < k)
  (hfull : ∀v : GramIntrinsicDamagedVertex p,GramIntrinsicBridgeCore p v)
  (z : GramIntrinsicTaggedCorePort p)
  (hd : (gramIntrinsicTaggedCorePort_original z).1∈gramIntrinsicDirtyOriginalEdges p)
  (hlong : 4 < Nat.card (GramIntrinsicSegmentPhysicalEdge p
    (gramIntrinsicCoreBoundarySegmentProjection p (gramIntrinsicTaggedCorePortBoundary p z))))

include W hk hfull hd hlong

/-- The actual tag at a long dirty strip is sample-rooted; its sample
is the endpoint carried by the same original tag. -/
theorem gramMarkedDirtyBoundary_root_sample :
    (gramIntrinsicTaggedCorePort_attachment z).val=
      Sum.inl (gramSampleEndpointClass p (gramIntrinsicTaggedCorePort_original z)) := by
  let d := gramIntrinsicTaggedCorePortBoundary p z
  let a := gramIntrinsicTaggedCorePort_original z
  let e : gramIntrinsicDirtyOriginalEdges p := ⟨a.1,hd⟩
  have hblock : gramIntrinsicDamagedBlockOfEdge p a.1=Sum.inr e :=
    gramIntrinsicDamagedBlock_mem_unique p W a.1 _ _
      (gramIntrinsicDamagedBlockOfEdge_mem p a.1) (Finset.mem_singleton_self _)
  have hedge := gramIntrinsicTaggedCorePortBoundary_edge p z
  change s(Sum.inl (gramSampleEndpointClass p a),
    Sum.inr (gramIntrinsicDamagedBlockOfEdge p a.1))=s(d.val.fst.val,d.val.snd.val) at hedge
  rw [hblock] at hedge
  rcases Sym2.eq_iff.mp hedge with ⟨hs,hb⟩|⟨hs,hb⟩
  · exact hs.symm
  · have hn := (gramMarkedBoundary_first_three p d hlong).2.2.1
    exact False.elim (hn (gramMarkedDirtyBlock_neighbor_marked p W hk hfull d.val.fst
      d.val.snd e hb.symm d.property d.val.adj))

/-- For a genuine target-rooted dirty strip, the actual singleton chart
is at that literal original edge. No cyclic chart address is supplied. -/
theorem gramMarkedDirtyBoundary_target_index
    (ht : (gramIntrinsicTaggedCorePort_original z).2=1) :
    (gramMarkedDirtyBoundaryPivot p W hfull z hd hlong).index=
      (gramIntrinsicTaggedCorePort_original z).1 := by
  let d := gramIntrinsicTaggedCorePortBoundary p z
  let d2 := gramMarkedBoundarySecondDart p d
  let a := gramIntrinsicTaggedCorePort_original z
  let e : gramIntrinsicDirtyOriginalEdges p := ⟨a.1,hd⟩
  let D := gramMarkedDirtyBoundaryPivot p W hfull z hd hlong
  obtain ⟨h2,h4,hn1,hn2,hne0,hne1,hcomp⟩ := gramMarkedBoundary_first_three p d hlong
  have hs : d.val.fst.val=Sum.inl (gramSampleEndpointClass p a) :=
    gramMarkedDirtyBoundary_root_sample p W hk hfull z hd hlong
  have hblock : gramIntrinsicDamagedBlockOfEdge p a.1=Sum.inr e :=
    gramIntrinsicDamagedBlock_mem_unique p W a.1 _ _
      (gramIntrinsicDamagedBlockOfEdge_mem p a.1) (Finset.mem_singleton_self _)
  have hedge := gramIntrinsicTaggedCorePortBoundary_edge p z
  change s(Sum.inl (gramSampleEndpointClass p a),
    Sum.inr (gramIntrinsicDamagedBlockOfEdge p a.1))=s(d.val.fst.val,d.val.snd.val) at hedge
  rw [hblock,hs] at hedge
  have hb : d.val.snd.val=Sum.inr (Sum.inr e) := (Sym2.congr_right.mp hedge).symm
  have hm : gramMarkedDirtyBoundarySample p z=d2.snd := by
    change (match d.val.snd.val with | .inl _ => d.val.snd | .inr _ => d2.snd)=d2.snd
    rw [hb]
  have hi : d2.snd.val=Sum.inl (Quotient.mk p.sample D.index) := by
    have htarg := D.incidence.target
    rw [←D.sample_eq] at htarg
    have hD := gramMarkedDirtyBoundaryPivot_sample p W hfull z hd hlong
    change D.incidence.dart.snd=gramMarkedDirtyBoundarySample p z at hD
    rw [hD,hm] at htarg
    exact htarg
  have ha2 := d2.adj
  change (gramIntrinsicDamagedGraph p).Adj d2.fst.val d2.snd.val at ha2
  rw [h2,hb,hi] at ha2
  change Quotient.mk p.sample D.index∈gramActiveSamples p {e.val} at ha2
  rw [gramIntrinsic_single_edge_active] at ha2
  have htarget : gramSampleEndpointClass p a=Quotient.mk p.sample (nextIndex e.val) := by
    change gramSampleEndpointClass p (a.1,a.2)=_
    rw [show a.2=1 from ht]
    rfl
  have hnot : Quotient.mk p.sample D.index≠Quotient.mk p.sample (nextIndex e.val) := by
    intro h
    apply hne0
    apply Subtype.ext
    exact hs.trans ((congrArg Sum.inl htarget).trans (hi.trans (congrArg Sum.inl h)).symm)
  have hsource : Quotient.mk p.sample D.index=Quotient.mk p.sample e.val := by
    rcases Finset.mem_insert.mp ha2 with h|h
    · exact h
    · exact False.elim (hnot (Finset.mem_singleton.mp h))
  exact (D.singleton e.val (Quotient.exact hsource)).symm

end
end EllipsoidFitting.Graph.CompressedLiftGram
