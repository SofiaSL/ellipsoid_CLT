import graph.offdiag.gram.attachment.degree_budget
import graph.offdiag.gram.general
import graph.walk_bridge_single_excursion

/-!
# Interval

This module collects the following parts, each in its own section:

- `interval_far_visits`: Whole-component visits in the actual full cyclic Gram trace
- `interval_edges`: Exact whole-edge support of a sample-side attachment
-/

/-! ## `interval_far_visits` -/

section

/-! # Whole-component visits in the actual full cyclic Gram trace

The full original chronology covers every original edge. Both endpoints
of every removed incidence are in the general boundary; consequently the
far component for the retained bridge is also the full-graph cut component.
Its visits form one interval using the actual global traversal budget two.
No selected clean-piece coverage or local closure premise is supplied.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof OriginalEstimatesProof.CyclicCutCount

/-- A sample-side attachment is one actual interval in the full original
cyclic word. The even and odd formulas retain ALL original sample and block
occurrences and the final range describes exactly the whole far component. -/
theorem exists_gramSampleAttachmentFullTraceInterval {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0 < k)
    (a : Fin k) (y : GramDamagedVertex p)
    (hxy : (gramDamagedSpanningTree p hk).Adj (.inl (Quotient.mk p.sample a)) y)
    (hx : GramGeneralBoundaryCore p hk (.inl (Quotient.mk p.sample a)))
    (hy : ¬GramGeneralBoundaryCore p hk y)
    (hS : ∃ S : Quotient p.sample,
      GramGeneralFarComponent p hk (.inl (Quotient.mk p.sample a)) y (.inl S)) :
    ∃ w : (gramDamagedGraph p).Walk (.inl (Quotient.mk p.sample a))
        (.inl (Quotient.mk p.sample a)),
      w.edges=gramChronologicalEndpointTrace p hk a k ∧ w.length=2*k ∧
      (∀ t : ℕ,t ≤ k → w.getVert (2*t)=
        .inl (Quotient.mk p.sample (gramChronologicalEdgeAt hk a t))) ∧
      (∀ t : ℕ,t < k → w.getVert (2*t+1)=
        .inr (gramDamagedBlockOfEdge p (gramChronologicalEdgeAt hk a t))) ∧
      ∃ lo hi : Fin (w.length+1),0 < lo ∧ hi < Fin.last w.length ∧ lo ≤ hi ∧
        ∀ j : Fin (w.length+1),
          GramGeneralFarComponent p hk (.inl (Quotient.mk p.sample a)) y
            (w.getVert j.val) ↔ lo ≤ j ∧ j ≤ hi := by
  classical
  let x : GramDamagedVertex p := .inl (Quotient.mk p.sample a)
  obtain ⟨v,hv,hlen,heven,hodd⟩ := exists_gramOriginalTraceWalk p hk a k
  let w := v.copy rfl
    (congrArg (fun i : Fin k => Sum.inl (Quotient.mk p.sample i))
      (gramChronologicalEdgeAt_period hk a))
  have hw : w.edges=gramChronologicalEndpointTrace p hk a k := by
    simpa only [w,SimpleGraph.Walk.edges_copy] using hv
  have hwlen : w.length=2*k := by
    simpa only [w,SimpleGraph.Walk.length_copy] using hlen
  have hweven (t : ℕ) (ht : t ≤ k) : w.getVert (2*t)=
      .inl (Quotient.mk p.sample (gramChronologicalEdgeAt hk a t)) := by
    simpa only [w,SimpleGraph.Walk.getVert_copy] using heven t ht
  have hwodd (t : ℕ) (ht : t < k) : w.getVert (2*t+1)=
      .inr (gramDamagedBlockOfEdge p (gramChronologicalEdgeAt hk a t)) := by
    simpa only [w,SimpleGraph.Walk.getVert_copy] using hodd t ht
  have hG : s(x,y)∈(gramDamagedGraph p).edgeSet :=
    SimpleGraph.edgeSet_mono (gramDamagedSpanningTree_le p hk) hxy
  let cut := (gramDamagedIncidenceEdgeEquiv p).symm ⟨s(x,y),hG⟩
  have hcut := congrArg Subtype.val
    ((gramDamagedIncidenceEdgeEquiv p).apply_symm_apply ⟨s(x,y),hG⟩)
  change s(Sum.inl cut.2.val,Sum.inr cut.1)=s(x,y) at hcut
  have hcount := gramChronologicalEndpointTrace_count_le_two_rotated p W hk a k
    (Nat.le_refl k) cut
  rw [hcut,←hw] at hcount
  have hxnotU : ¬GramGeneralFarComponent p hk x y x := by
    intro hu
    exact gramGeneralFar_not_core p hk x y hxy hx hy x hu hx
  have hxnot : ¬((gramDamagedGraph p).deleteEdges {s(x,y)}).Reachable y x := by
    intro hu
    exact hxnotU ((gramGeneralFar_iff_full_cut_reachable p hk x y hxy hx hy x).mpr hu)
  have hvisit : (bridgeVisitPositions (gramDamagedGraph p) s(x,y) y w).Nonempty := by
    obtain ⟨S,hSU⟩ := hS
    obtain ⟨i,rfl⟩ := Quotient.exists_rep S
    obtain ⟨t,ht⟩ := (gramChronologicalIndexEquiv hk a).surjective i
    have ht' : gramChronologicalEdgeAt hk a t.val=i := ht
    let j : Fin (w.length+1) := ⟨2*t.val,by rw [hwlen];omega⟩
    refine ⟨j,(mem_truePositions _ _).mpr ?_⟩
    simp only [walkColorWord,bridgeSide,decide_eq_true_eq]
    have hj : w.getVert j.val=.inl (Quotient.mk p.sample i) := by
      change w.getVert (2*t.val)=_
      rw [hweven t.val (by omega),ht']
    rw [hj]
    exact (gramGeneralFar_iff_full_cut_reachable p hk x y hxy hx hy _).mp hSU
  obtain ⟨lo,hi,hlo,hhi,hset,hrange⟩ := bridgeVisitPositions_single_interval
    (gramDamagedGraph p) s(x,y) y w hxnot hxnot hcount hvisit
  have hlohi : lo ≤ hi := by
    obtain ⟨j,hj⟩ := hvisit
    rw [hset] at hj
    exact (Finset.mem_Icc.mp hj).1.trans (Finset.mem_Icc.mp hj).2
  refine ⟨w,hw,hwlen,hweven,hwodd,lo,hi,hlo,hhi,hlohi,?_⟩
  intro j
  exact (gramGeneralFar_iff_full_cut_reachable p hk x y hxy hx hy _).trans (hrange j)

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `interval_edges` -/

section

/-! # Exact whole-edge support of a sample-side attachment

The first and last far vertices are the block-side endpoint of the literal
bridge. Thus their chronological positions are odd. The surrounding even
positions are the same actual core sample, and an original edge belongs to
the far component exactly when its rotated index lies in the resulting
half-open interval. This is whole-component coverage, not a chosen subword.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

private theorem gramGeneralFar_crossing_endpoints {k : ℕ}
    (p : GramWickPattern k) (hk : 0 < k) (x y : GramDamagedVertex p)
    (hxy : (gramDamagedSpanningTree p hk).Adj x y)
    (hx : GramGeneralBoundaryCore p hk x) (hy : ¬GramGeneralBoundaryCore p hk y)
    (u v : GramDamagedVertex p) (hu : GramGeneralFarComponent p hk x y u)
    (hv : ¬GramGeneralFarComponent p hk x y v) (huv : (gramDamagedGraph p).Adj u v) :
    u=y ∧ v=x := by
  classical
  have he : s(u,v)=s(x,y) := by
    by_contra hn
    have hadj : ((gramDamagedGraph p).deleteEdges {s(x,y)}).Adj u v :=
      SimpleGraph.deleteEdges_adj.mpr ⟨huv,by simpa only [Set.mem_singleton_iff] using hn⟩
    have hru := (gramGeneralFar_iff_full_cut_reachable p hk x y hxy hx hy u).mp hu
    exact hv ((gramGeneralFar_iff_full_cut_reachable p hk x y hxy hx hy v).mpr
      (hru.trans hadj.reachable))
  rcases Sym2.eq_iff.mp he with ⟨hux,hvy⟩|⟨huy,hvx⟩
  · exact False.elim (gramGeneralFar_not_core p hk x y hxy hx hy u hu (hux.symm ▸ hx))
  · exact ⟨huy,hvx⟩

/-- Convert the actual far-visit interval to original whole-edge indices.
All range and closure conclusions are derived from the actual walk. -/
theorem gramSampleAttachmentFarInterval_edges {k : ℕ}
    (p : GramWickPattern k) (hk : 0 < k) (a : Fin k) (y : GramDamagedVertex p)
    (hxy : (gramDamagedSpanningTree p hk).Adj (.inl (Quotient.mk p.sample a)) y)
    (hx : GramGeneralBoundaryCore p hk (.inl (Quotient.mk p.sample a)))
    (hy : ¬GramGeneralBoundaryCore p hk y)
    (w : (gramDamagedGraph p).Walk (.inl (Quotient.mk p.sample a))
      (.inl (Quotient.mk p.sample a)))
    (hlen : w.length=2*k)
    (heven : ∀ t : ℕ,t ≤ k → w.getVert (2*t)=
      .inl (Quotient.mk p.sample (gramChronologicalEdgeAt hk a t)))
    (hodd : ∀ t : ℕ,t < k → w.getVert (2*t+1)=
      .inr (gramDamagedBlockOfEdge p (gramChronologicalEdgeAt hk a t)))
    (lo hi : Fin (w.length+1)) (hlo : 0 < lo) (hhi : hi < Fin.last w.length)
    (hlohi : lo ≤ hi)
    (hrange : ∀ j : Fin (w.length+1),
      GramGeneralFarComponent p hk (.inl (Quotient.mk p.sample a)) y
        (w.getVert j.val) ↔ lo ≤ j ∧ j ≤ hi) :
    ∃ α β : ℕ,α < β ∧ β ≤ k ∧
      p.sample.r (gramChronologicalEdgeAt hk a α) a ∧
      p.sample.r (gramChronologicalEdgeAt hk a β) a ∧
      ∀ t : Fin k,
        GramGeneralFarComponent p hk (.inl (Quotient.mk p.sample a)) y
          (.inr (gramDamagedBlockOfEdge p (gramChronologicalEdgeAt hk a t.val))) ↔
          α ≤ t.val ∧ t.val < β := by
  classical
  let x : GramDamagedVertex p := .inl (Quotient.mk p.sample a)
  have hyblock : ∃ b : GramDamagedBlock p,y=Sum.inr b := by
    have hG := gramDamagedSpanningTree_le p hk hxy
    cases y with
    | inl S => contradiction
    | inr b => exact ⟨b,rfl⟩
  obtain ⟨b,hyb⟩ := hyblock
  have hloNat : 0 < lo.val := hlo
  have hhiNat : hi.val < w.length := hhi
  let prev : Fin (w.length+1) := ⟨lo.val-1,by omega⟩
  let next : Fin (w.length+1) := ⟨hi.val+1,by omega⟩
  have hLo : GramGeneralFarComponent p hk x y (w.getVert lo.val) :=
    (hrange lo).mpr ⟨le_rfl,hlohi⟩
  have hHi : GramGeneralFarComponent p hk x y (w.getVert hi.val) :=
    (hrange hi).mpr ⟨hlohi,le_rfl⟩
  have hPrev : ¬GramGeneralFarComponent p hk x y (w.getVert prev.val) := by
    intro h
    have hle := (hrange prev).mp h
    change lo.val ≤ lo.val-1 ∧ lo.val-1 ≤ hi.val at hle
    omega
  have hNext : ¬GramGeneralFarComponent p hk x y (w.getVert next.val) := by
    intro h
    have hle := (hrange next).mp h
    change lo.val ≤ hi.val+1 ∧ hi.val+1 ≤ hi.val at hle
    omega
  have hAdjLo : (gramDamagedGraph p).Adj (w.getVert lo.val) (w.getVert prev.val) := by
    have h := w.adj_getVert_succ (i := lo.val-1) (by omega)
    have he : lo.val-1+1=lo.val := by omega
    rw [he] at h
    exact h.symm
  have hAdjHi : (gramDamagedGraph p).Adj (w.getVert hi.val) (w.getVert next.val) :=
    w.adj_getVert_succ hhiNat
  obtain ⟨hloY,hprevX⟩ := gramGeneralFar_crossing_endpoints p hk x y hxy hx hy
    _ _ hLo hPrev hAdjLo
  obtain ⟨hhiY,hnextX⟩ := gramGeneralFar_crossing_endpoints p hk x y hxy hx hy
    _ _ hHi hNext hAdjHi
  have hloOdd : lo.val%2=1 := by
    by_contra hn
    have hmod := Nat.mod_lt lo.val (by decide : 0 < 2)
    have he : lo.val=2*(lo.val/2) := by omega
    have h := heven (lo.val/2) (by omega)
    rw [←he,hloY,hyb] at h
    cases h
  have hhiOdd : hi.val%2=1 := by
    by_contra hn
    have hmod := Nat.mod_lt hi.val (by decide : 0 < 2)
    have he : hi.val=2*(hi.val/2) := by omega
    have h := heven (hi.val/2) (by omega)
    rw [←he,hhiY,hyb] at h
    cases h
  let α := lo.val/2
  let β := hi.val/2+1
  have hαβ : α < β := by dsimp [α,β];omega
  have hβk : β ≤ k := by dsimp [β];omega
  have hstart : w.getVert (2*α)=x := by
    have hp : prev.val=2*α := by dsimp [prev,α];omega
    rw [←hp]
    exact hprevX
  have hend : w.getVert (2*β)=x := by
    have hn : next.val=2*β := by dsimp [next,β];omega
    rw [←hn]
    exact hnextX
  have hstartClass : p.sample.r (gramChronologicalEdgeAt hk a α) a := by
    have h := heven α (by omega)
    rw [hstart] at h
    exact Quotient.exact (Sum.inl.inj h).symm
  have hendClass : p.sample.r (gramChronologicalEdgeAt hk a β) a := by
    have h := heven β hβk
    rw [hend] at h
    exact Quotient.exact (Sum.inl.inj h).symm
  refine ⟨α,β,hαβ,hβk,hstartClass,hendClass,?_⟩
  intro t
  let j : Fin (w.length+1) := ⟨2*t.val+1,by omega⟩
  have h := hrange j
  change GramGeneralFarComponent p hk x y (w.getVert (2*t.val+1)) ↔
    lo.val ≤ 2*t.val+1 ∧ 2*t.val+1 ≤ hi.val at h
  rw [hodd t.val t.isLt] at h
  constructor
  · intro hu
    have hj := h.mp hu
    dsimp [α,β]
    omega
  · intro ht
    apply h.mpr
    dsimp [α,β] at ht
    omega

/-- Genuine sample-containing far components therefore determine a closed
nonempty original cyclic edge interval with exact whole-block membership. -/
theorem exists_gramSampleAttachmentWholeEdgeInterval {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0 < k)
    (a : Fin k) (y : GramDamagedVertex p)
    (hxy : (gramDamagedSpanningTree p hk).Adj (.inl (Quotient.mk p.sample a)) y)
    (hx : GramGeneralBoundaryCore p hk (.inl (Quotient.mk p.sample a)))
    (hy : ¬GramGeneralBoundaryCore p hk y)
    (hS : ∃ S : Quotient p.sample,
      GramGeneralFarComponent p hk (.inl (Quotient.mk p.sample a)) y (.inl S)) :
    ∃ α β : ℕ,α < β ∧ β ≤ k ∧
      p.sample.r (gramChronologicalEdgeAt hk a α) a ∧
      p.sample.r (gramChronologicalEdgeAt hk a β) a ∧
      ∀ t : Fin k,
        GramGeneralFarComponent p hk (.inl (Quotient.mk p.sample a)) y
          (.inr (gramDamagedBlockOfEdge p (gramChronologicalEdgeAt hk a t.val))) ↔
          α ≤ t.val ∧ t.val < β := by
  obtain ⟨w,_,hlen,heven,hodd,lo,hi,hlo,hhi,hlohi,hrange⟩ :=
    exists_gramSampleAttachmentFullTraceInterval p W hk a y hxy hx hy hS
  exact gramSampleAttachmentFarInterval_edges p hk a y hxy hx hy w hlen heven hodd
    lo hi hlo hhi hlohi hrange

end EllipsoidFitting.Graph.CompressedLiftGram

end
