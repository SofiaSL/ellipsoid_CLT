import graph.offdiag.gram.attachment.degree_budget
import graph.offdiag.gram.intrinsic.core_ports
import graph.offdiag.gram.intrinsic.far
import graph.walk_bridge_single_excursion

/-!
# Far interval edges

This module collects the following parts, each in its own section:

- `trace_walk`: The actual chronology in the canonical intrinsic incidence graph
- `far_trace_interval`: A canonical offcore component is one literal chronological interval
- `far_interval_edges`: Exact whole-edge interval of an intrinsic sample-side branch
-/

/-! ## `trace_walk` -/

section

/-! # The actual chronology in the canonical intrinsic incidence graph

The original closed trace is retained literally, including all hanging
incidences. Every intrinsic incidence is traversed at most twice by one
full original chronology.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable def gramIntrinsicChronologicalEndpointTrace {k : ℕ} (p : GramWickPattern k)
    (hk : 0 < k) (a : Fin k) (n : ℕ) : List (Sym2 (GramIntrinsicDamagedVertex p)) :=
  (List.range n).flatMap (fun t =>
    [gramIntrinsicEndpointEdge p (gramChronologicalEdgeAt hk a t,0),
      gramIntrinsicEndpointEdge p (gramChronologicalEdgeAt hk a t,1)])

theorem gramIntrinsicChronologicalEndpointTrace_succ {k : ℕ} (p : GramWickPattern k)
    (hk : 0 < k) (a : Fin k) (n : ℕ) :
    gramIntrinsicChronologicalEndpointTrace p hk a (n+1)=
      gramIntrinsicChronologicalEndpointTrace p hk a n++
        [gramIntrinsicEndpointEdge p (gramChronologicalEdgeAt hk a n,0),
          gramIntrinsicEndpointEdge p (gramChronologicalEdgeAt hk a n,1)] := by
  simp [gramIntrinsicChronologicalEndpointTrace,List.range_succ,List.flatMap_append]

theorem gramIntrinsicChronologicalEndpointTrace_eq_map_ports {k : ℕ} (p : GramWickPattern k)
    (hk : 0 < k) (a : Fin k) (n : ℕ) :
    gramIntrinsicChronologicalEndpointTrace p hk a n=
      (gramChronologicalPorts hk a n).map (gramIntrinsicEndpointEdge p) := by
  simp [gramIntrinsicChronologicalEndpointTrace,gramChronologicalPorts,SProd.sprod,List.product,
    List.map_flatMap]

noncomputable def gramIntrinsicOriginalEdgeWalk {k : ℕ} (p : GramWickPattern k) (e : Fin k) :
    (gramIntrinsicDamagedGraph p).Walk (.inl (Quotient.mk p.sample e))
      (.inl (Quotient.mk p.sample (nextIndex e))) := by
  have he := gramIntrinsicDamagedBlockOfEdge_mem p e
  have hs : (gramIntrinsicDamagedGraph p).Adj (.inl (Quotient.mk p.sample e))
      (.inr (gramIntrinsicDamagedBlockOfEdge p e)) :=
    (mem_gramActiveSamples p _ _).mpr (gramSampleDegree_source_pos p _ e he)
  have ht : (gramIntrinsicDamagedGraph p).Adj (.inl (Quotient.mk p.sample (nextIndex e)))
      (.inr (gramIntrinsicDamagedBlockOfEdge p e)) :=
    (mem_gramActiveSamples p _ _).mpr (gramSampleDegree_target_pos p _ e he)
  exact .cons hs (.cons ht.symm .nil)

@[simp] theorem gramIntrinsicOriginalEdgeWalk_edges {k : ℕ} (p : GramWickPattern k) (e : Fin k) :
    (gramIntrinsicOriginalEdgeWalk p e).edges=
      [gramIntrinsicEndpointEdge p (e,0),gramIntrinsicEndpointEdge p (e,1)] := by
  change [s(Sum.inl (Quotient.mk p.sample e),Sum.inr (gramIntrinsicDamagedBlockOfEdge p e)),
      s(Sum.inr (gramIntrinsicDamagedBlockOfEdge p e),Sum.inl (Quotient.mk p.sample (nextIndex e)))]=
    [s(Sum.inl (Quotient.mk p.sample e),Sum.inr (gramIntrinsicDamagedBlockOfEdge p e)),
      s(Sum.inl (Quotient.mk p.sample (nextIndex e)),Sum.inr (gramIntrinsicDamagedBlockOfEdge p e))]
  exact congrArg (fun z =>
    [s(Sum.inl (Quotient.mk p.sample e),Sum.inr (gramIntrinsicDamagedBlockOfEdge p e)),z]) Sym2.eq_swap

/-- Actual original chronology, now in the FULL graph, with literal
sample/block vertex parity and no interval-cleanliness premise. -/
theorem exists_gramIntrinsicOriginalTraceWalk {k : ℕ} (p : GramWickPattern k)
    (hk : 0 < k) (a : Fin k) (n : ℕ) :
    ∃ w : (gramIntrinsicDamagedGraph p).Walk (.inl (Quotient.mk p.sample a))
        (.inl (Quotient.mk p.sample (gramChronologicalEdgeAt hk a n))),
      w.edges=gramIntrinsicChronologicalEndpointTrace p hk a n ∧ w.length=2*n ∧
      (∀ t : ℕ,t ≤ n → w.getVert (2*t)=
        .inl (Quotient.mk p.sample (gramChronologicalEdgeAt hk a t))) ∧
      (∀ t : ℕ,t < n → w.getVert (2*t+1)=
        .inr (gramIntrinsicDamagedBlockOfEdge p (gramChronologicalEdgeAt hk a t))) := by
  induction n with
  | zero =>
    let w : (gramIntrinsicDamagedGraph p).Walk (.inl (Quotient.mk p.sample a))
        (.inl (Quotient.mk p.sample (gramChronologicalEdgeAt hk a 0))) :=
      SimpleGraph.Walk.nil.copy rfl
        (congrArg (fun i : Fin k => Sum.inl (Quotient.mk p.sample i))
          (gramChronologicalEdgeAt_zero hk a).symm)
    refine ⟨w,by simp [w,gramIntrinsicChronologicalEndpointTrace],by simp [w],?_,?_⟩
    · intro t ht
      have ht0 : t=0 := by omega
      subst t
      simp [w]
    · intro t ht
      omega
  | succ n ih =>
    obtain ⟨w,hw,hlen,heven,hodd⟩ := ih
    let e := gramChronologicalEdgeAt hk a n
    let step := gramIntrinsicOriginalEdgeWalk p e
    let step' := step.copy rfl
      (congrArg (fun i : Fin k => Sum.inl (Quotient.mk p.sample i))
        (gramChronologicalEdgeAt_next hk a n))
    have hstep : step'.length=2 := by
      simpa only [step',SimpleGraph.Walk.length_copy] using (show step.length=2 from rfl)
    refine ⟨w.append step',?_,?_,?_,?_⟩
    · rw [SimpleGraph.Walk.edges_append]
      simp only [step',SimpleGraph.Walk.edges_copy,step,gramIntrinsicOriginalEdgeWalk_edges,hw]
      exact (gramIntrinsicChronologicalEndpointTrace_succ p hk a n).symm
    · rw [SimpleGraph.Walk.length_append,hlen,hstep]
      omega
    · intro t ht
      by_cases ht0 : t ≤ n
      · rw [SimpleGraph.Walk.getVert_append',hlen,ite_eq_left (by omega : 2*t ≤ 2*n)]
        exact heven t ht0
      · have htlast : t=n+1 := by omega
        subst t
        exact SimpleGraph.Walk.getVert_of_length_le _ (by
          rw [SimpleGraph.Walk.length_append,hlen,hstep]
          omega)
    · intro t ht
      by_cases ht0 : t < n
      · rw [SimpleGraph.Walk.getVert_append,hlen,
          ite_eq_left (by omega : 2*t+1 < 2*n)]
        exact hodd t ht0
      · have htlast : t=n := by omega
        subst t
        rw [SimpleGraph.Walk.getVert_append,hlen,
          ite_eq_right (by omega : ¬2*n+1 < 2*n)]
        have hs : 2*n+1-2*n=1 := by omega
        rw [hs]
        simp [step',step,e,gramIntrinsicOriginalEdgeWalk,SimpleGraph.Walk.getVert]

theorem gramIntrinsicChronologicalEndpointTrace_count_le_two_rotated {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0 < k)
    (a : Fin k) (n : ℕ) (hn : n ≤ k) (i : GramIntrinsicDamagedIncidence p) :
    (gramIntrinsicChronologicalEndpointTrace p hk a n).count
      s(Sum.inl i.2.val,Sum.inr i.1) ≤ 2 := by
  classical
  rw [gramIntrinsicChronologicalEndpointTrace_eq_map_ports,
    rotated_count_map_eq_filter_card _ (gramChronologicalPorts_nodup_rotated hk a n hn)]
  have hsub : (gramChronologicalPorts hk a n).toFinset.filter
      (fun x => gramIntrinsicEndpointEdge p x=s(Sum.inl i.2.val,Sum.inr i.1)) ⊆
    Finset.univ.filter (fun x : GramSampleEndpoint k =>
      gramIntrinsicEndpointEdge p x=s(Sum.inl i.2.val,Sum.inr i.1)) := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hx).2⟩
  exact (Finset.card_le_card hsub).trans
    (gramIntrinsic_global_endpoint_traversals_le_two p W i)

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `far_trace_interval` -/

section

/-! # A canonical offcore component is one literal chronological interval

The original global traversal count proves the single interval, with all
original sample/block visits retained. Its boundary is the genuine intrinsic
bridge, independent of any selected spanning tree.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof OriginalEstimatesProof.CyclicCutCount

/-- A sample-side attachment is one actual interval in the full original
cyclic word. The even and odd formulas retain ALL original sample and block
occurrences and the final range describes exactly the whole far component. -/
theorem exists_gramIntrinsicSampleAttachmentFullTraceInterval {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0 < k)
    (a : Fin k) (y : GramIntrinsicDamagedVertex p)
    (hxy : (gramIntrinsicDamagedGraph p).Adj (.inl (Quotient.mk p.sample a)) y)
    (hx : GramIntrinsicBridgeCore p (.inl (Quotient.mk p.sample a)))
    (hy : ¬GramIntrinsicBridgeCore p y) :
    ∃ w : (gramIntrinsicDamagedGraph p).Walk (.inl (Quotient.mk p.sample a))
        (.inl (Quotient.mk p.sample a)),
      w.edges=gramIntrinsicChronologicalEndpointTrace p hk a k ∧ w.length=2*k ∧
      (∀ t : ℕ,t ≤ k → w.getVert (2*t)=
        .inl (Quotient.mk p.sample (gramChronologicalEdgeAt hk a t))) ∧
      (∀ t : ℕ,t < k → w.getVert (2*t+1)=
        .inr (gramIntrinsicDamagedBlockOfEdge p (gramChronologicalEdgeAt hk a t))) ∧
      ∃ lo hi : Fin (w.length+1),0 < lo ∧ hi < Fin.last w.length ∧ lo ≤ hi ∧
        ∀ j : Fin (w.length+1),
          GramIntrinsicFarComponent p (.inl (Quotient.mk p.sample a)) y
            (w.getVert j.val) ↔ lo ≤ j ∧ j ≤ hi := by
  classical
  let x : GramIntrinsicDamagedVertex p := .inl (Quotient.mk p.sample a)
  obtain ⟨v,hv,hlen,heven,hodd⟩ := exists_gramIntrinsicOriginalTraceWalk p hk a k
  let w := v.copy rfl
    (congrArg (fun i : Fin k => Sum.inl (Quotient.mk p.sample i))
      (gramChronologicalEdgeAt_period hk a))
  have hw : w.edges=gramIntrinsicChronologicalEndpointTrace p hk a k := by
    simpa only [w,SimpleGraph.Walk.edges_copy] using hv
  have hwlen : w.length=2*k := by
    simpa only [w,SimpleGraph.Walk.length_copy] using hlen
  have hweven (t : ℕ) (ht : t ≤ k) : w.getVert (2*t)=
      .inl (Quotient.mk p.sample (gramChronologicalEdgeAt hk a t)) := by
    simpa only [w,SimpleGraph.Walk.getVert_copy] using heven t ht
  have hwodd (t : ℕ) (ht : t < k) : w.getVert (2*t+1)=
      .inr (gramIntrinsicDamagedBlockOfEdge p (gramChronologicalEdgeAt hk a t)) := by
    simpa only [w,SimpleGraph.Walk.getVert_copy] using hodd t ht
  have hG : s(x,y)∈(gramIntrinsicDamagedGraph p).edgeSet := hxy
  let cut := (gramIntrinsicDamagedIncidenceEdgeEquiv p).symm ⟨s(x,y),hG⟩
  have hcut := congrArg Subtype.val
    ((gramIntrinsicDamagedIncidenceEdgeEquiv p).apply_symm_apply ⟨s(x,y),hG⟩)
  change s(Sum.inl cut.2.val,Sum.inr cut.1)=s(x,y) at hcut
  have hcount := gramIntrinsicChronologicalEndpointTrace_count_le_two_rotated p W hk a k
    (Nat.le_refl k) cut
  rw [hcut,←hw] at hcount
  have hxnotU : ¬GramIntrinsicFarComponent p x y x := by
    intro hu
    exact gramIntrinsicFar_not_core p hk x y hxy hx hy x hu hx
  have hxnot : ¬((gramIntrinsicDamagedGraph p).deleteEdges {s(x,y)}).Reachable y x := by
    intro hu
    exact hxnotU hu
  have hvisit : (bridgeVisitPositions (gramIntrinsicDamagedGraph p) s(x,y) y w).Nonempty := by
    obtain ⟨b,hb⟩ : ∃ b : GramIntrinsicDamagedBlock p,y=Sum.inr b := by
      cases y with
      | inl S => contradiction
      | inr b => exact ⟨b,rfl⟩
    obtain ⟨i,hi⟩ : (gramIntrinsicDamagedBlockEdges p b).Nonempty := by
      cases b with
      | inl B => exact gramIntrinsicCleanBlockEdges_nonempty p B
      | inr d => exact Finset.singleton_nonempty d.val
    have hbi : gramIntrinsicDamagedBlockOfEdge p i=b :=
      gramIntrinsicDamagedBlock_mem_unique p W i _ b
        (gramIntrinsicDamagedBlockOfEdge_mem p i) hi
    obtain ⟨t,ht⟩ := (gramChronologicalIndexEquiv hk a).surjective i
    have ht' : gramChronologicalEdgeAt hk a t.val=i := ht
    let j : Fin (w.length+1) := ⟨2*t.val+1,by rw [hwlen];omega⟩
    refine ⟨j,(mem_truePositions _ _).mpr ?_⟩
    simp only [walkColorWord,bridgeSide,decide_eq_true_eq]
    have hj : w.getVert j.val=y := by
      change w.getVert (2*t.val+1)=_
      rw [hwodd t.val t.isLt,ht',hbi,←hb]
    rw [hj]
  obtain ⟨lo,hi,hlo,hhi,hset,hrange⟩ := bridgeVisitPositions_single_interval
    (gramIntrinsicDamagedGraph p) s(x,y) y w hxnot hxnot
      (by simpa only [List.count_eq_countP,Bool.beq_eq_decide_eq] using hcount) hvisit
  have hlohi : lo ≤ hi := by
    obtain ⟨j,hj⟩ := hvisit
    rw [hset] at hj
    exact (Finset.mem_Icc.mp hj).1.trans (Finset.mem_Icc.mp hj).2
  refine ⟨w,hw,hwlen,hweven,hwodd,lo,hi,hlo,hhi,hlohi,?_⟩
  intro j
  exact hrange j

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `far_interval_edges` -/

section

/-! # Exact whole-edge interval of an intrinsic sample-side branch

Both chronological cut positions are derived from the full original trace.
The resulting half-open interval covers the whole genuine far-block union.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

private theorem gramIntrinsicFar_crossing_endpoints {k : ℕ}
    (p : GramWickPattern k) (hk : 0 < k) (x y : GramIntrinsicDamagedVertex p)
    (hxy : (gramIntrinsicDamagedGraph p).Adj x y)
    (hx : GramIntrinsicBridgeCore p x) (hy : ¬GramIntrinsicBridgeCore p y)
    (u v : GramIntrinsicDamagedVertex p) (hu : GramIntrinsicFarComponent p x y u)
    (hv : ¬GramIntrinsicFarComponent p x y v) (huv : (gramIntrinsicDamagedGraph p).Adj u v) :
    u=y ∧ v=x := by
  classical
  have he : s(u,v)=s(x,y) := by
    by_contra hn
    have hadj : ((gramIntrinsicDamagedGraph p).deleteEdges {s(x,y)}).Adj u v :=
      SimpleGraph.deleteEdges_adj.mpr ⟨huv,by simpa only [Set.mem_singleton_iff] using hn⟩
    exact hv (hu.trans hadj.reachable)
  rcases Sym2.eq_iff.mp he with ⟨hux,hvy⟩|⟨huy,hvx⟩
  · exact False.elim (gramIntrinsicFar_not_core p hk x y hxy hx hy u hu (hux.symm ▸ hx))
  · exact ⟨huy,hvx⟩

/-- Convert the actual far-visit interval to original whole-edge indices.
All range and closure conclusions are derived from the actual walk. -/
theorem gramIntrinsicSampleAttachmentFarInterval_edges {k : ℕ}
    (p : GramWickPattern k) (hk : 0 < k) (a : Fin k) (y : GramIntrinsicDamagedVertex p)
    (hxy : (gramIntrinsicDamagedGraph p).Adj (.inl (Quotient.mk p.sample a)) y)
    (hx : GramIntrinsicBridgeCore p (.inl (Quotient.mk p.sample a)))
    (hy : ¬GramIntrinsicBridgeCore p y)
    (w : (gramIntrinsicDamagedGraph p).Walk (.inl (Quotient.mk p.sample a))
      (.inl (Quotient.mk p.sample a)))
    (hlen : w.length=2*k)
    (heven : ∀ t : ℕ,t ≤ k → w.getVert (2*t)=
      .inl (Quotient.mk p.sample (gramChronologicalEdgeAt hk a t)))
    (hodd : ∀ t : ℕ,t < k → w.getVert (2*t+1)=
      .inr (gramIntrinsicDamagedBlockOfEdge p (gramChronologicalEdgeAt hk a t)))
    (lo hi : Fin (w.length+1)) (hlo : 0 < lo) (hhi : hi < Fin.last w.length)
    (hlohi : lo ≤ hi)
    (hrange : ∀ j : Fin (w.length+1),
      GramIntrinsicFarComponent p (.inl (Quotient.mk p.sample a)) y
        (w.getVert j.val) ↔ lo ≤ j ∧ j ≤ hi) :
    ∃ α β : ℕ,α < β ∧ β ≤ k ∧
      p.sample.r (gramChronologicalEdgeAt hk a α) a ∧
      p.sample.r (gramChronologicalEdgeAt hk a β) a ∧
      ∀ t : Fin k,
        GramIntrinsicFarComponent p (.inl (Quotient.mk p.sample a)) y
          (.inr (gramIntrinsicDamagedBlockOfEdge p (gramChronologicalEdgeAt hk a t.val))) ↔
          α ≤ t.val ∧ t.val < β := by
  classical
  let x : GramIntrinsicDamagedVertex p := .inl (Quotient.mk p.sample a)
  have hyblock : ∃ b : GramIntrinsicDamagedBlock p,y=Sum.inr b := by
    have hG := hxy
    cases y with
    | inl S => contradiction
    | inr b => exact ⟨b,rfl⟩
  obtain ⟨b,hyb⟩ := hyblock
  have hloNat : 0 < lo.val := hlo
  have hhiNat : hi.val < w.length := hhi
  let prev : Fin (w.length+1) := ⟨lo.val-1,by omega⟩
  let next : Fin (w.length+1) := ⟨hi.val+1,by omega⟩
  have hLo : GramIntrinsicFarComponent p x y (w.getVert lo.val) :=
    (hrange lo).mpr ⟨le_rfl,hlohi⟩
  have hHi : GramIntrinsicFarComponent p x y (w.getVert hi.val) :=
    (hrange hi).mpr ⟨hlohi,le_rfl⟩
  have hPrev : ¬GramIntrinsicFarComponent p x y (w.getVert prev.val) := by
    intro h
    have hle := (hrange prev).mp h
    change lo.val ≤ lo.val-1 ∧ lo.val-1 ≤ hi.val at hle
    omega
  have hNext : ¬GramIntrinsicFarComponent p x y (w.getVert next.val) := by
    intro h
    have hle := (hrange next).mp h
    change lo.val ≤ hi.val+1 ∧ hi.val+1 ≤ hi.val at hle
    omega
  have hAdjLo : (gramIntrinsicDamagedGraph p).Adj (w.getVert lo.val) (w.getVert prev.val) := by
    have h := w.adj_getVert_succ (i := lo.val-1) (by omega)
    have he : lo.val-1+1=lo.val := by omega
    rw [he] at h
    exact h.symm
  have hAdjHi : (gramIntrinsicDamagedGraph p).Adj (w.getVert hi.val) (w.getVert next.val) :=
    w.adj_getVert_succ hhiNat
  obtain ⟨hloY,hprevX⟩ := gramIntrinsicFar_crossing_endpoints p hk x y hxy hx hy
    _ _ hLo hPrev hAdjLo
  obtain ⟨hhiY,hnextX⟩ := gramIntrinsicFar_crossing_endpoints p hk x y hxy hx hy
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
  change GramIntrinsicFarComponent p x y (w.getVert (2*t.val+1)) ↔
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
theorem exists_gramIntrinsicSampleAttachmentWholeEdgeInterval {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0 < k)
    (a : Fin k) (y : GramIntrinsicDamagedVertex p)
    (hxy : (gramIntrinsicDamagedGraph p).Adj (.inl (Quotient.mk p.sample a)) y)
    (hx : GramIntrinsicBridgeCore p (.inl (Quotient.mk p.sample a)))
    (hy : ¬GramIntrinsicBridgeCore p y) :
    ∃ α β : ℕ,α < β ∧ β ≤ k ∧
      p.sample.r (gramChronologicalEdgeAt hk a α) a ∧
      p.sample.r (gramChronologicalEdgeAt hk a β) a ∧
      ∀ t : Fin k,
        GramIntrinsicFarComponent p (.inl (Quotient.mk p.sample a)) y
          (.inr (gramIntrinsicDamagedBlockOfEdge p (gramChronologicalEdgeAt hk a t.val))) ↔
          α ≤ t.val ∧ t.val < β := by
  obtain ⟨w,_,hlen,heven,hodd,lo,hi,hlo,hhi,hlohi,hrange⟩ :=
    exists_gramIntrinsicSampleAttachmentFullTraceInterval p W hk a y hxy hx hy
  exact gramIntrinsicSampleAttachmentFarInterval_edges p hk a y hxy hx hy w hlen heven hodd
    lo hi hlo hhi hlohi hrange

end EllipsoidFitting.Graph.CompressedLiftGram

end
