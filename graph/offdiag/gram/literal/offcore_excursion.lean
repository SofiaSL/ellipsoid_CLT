import graph.walk_bridge_single_excursion
import graph.offdiag.gram.boundary.cut_core

/-! # Actual off-core sample visits are one chronological excursion

The separating retained edge comes from the definition of the concrete
boundary cut core. The walk has the original clean interval's exact edge
list, whose bridge multiplicity is bounded by the original global endpoint
budget. Thus no cut-count, coverage, or replacement-walk premise is supplied.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof OriginalEstimatesProof.CyclicCutCount

/-- An actual sample outside the boundary core determines a single strict
middle interval of far-component visits in the original chronological walk.
The statement retains the separating original tree edge and literal indices. -/
theorem exists_gramLiteralOffcoreExcursion {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) (B : Finset (Quotient p.sample))
    (a d : Fin k) (had : a ≤ d) (hclean : GramDamagedCleanInterval p hk a d)
    (haB : Quotient.mk p.sample a∈B) (hdB : Quotient.mk p.sample d∈B)
    (i : Fin k) (hai : a ≤ i) (hid : i ≤ d)
    (hn : ¬GramBoundaryCutCore p hk B (.inl (Quotient.mk p.sample i))) :
    ∃ w : (gramDamagedSpanningTree p hk).Walk (.inl (Quotient.mk p.sample a))
        (.inl (Quotient.mk p.sample d)),
      w.edges=gramChronologicalEndpointTrace p hk a (d.val-a.val) ∧
      ∃ x y : GramDamagedVertex p,(gramDamagedSpanningTree p hk).Adj x y ∧
        ∃ lo hi : Fin (w.length+1),0 < lo ∧ hi < Fin.last w.length ∧
          ∀ j : Fin (w.length+1),
            ((gramDamagedSpanningTree p hk).deleteEdges {s(x,y)}).Reachable
              (.inl (Quotient.mk p.sample i)) (w.getVert j.val) ↔ lo ≤ j ∧ j ≤ hi := by
  classical
  unfold GramBoundaryCutCore at hn
  push Not at hn
  obtain ⟨x,y,hxy,hfar⟩ := hn
  obtain ⟨w,hw⟩ := exists_gramLiteralCleanIntervalWalk p hk a d had hclean
  have hi := gramLiteralIntervalWalk_sample_mem_support p hk a d had w hw i hai hid
  have heG : s(x,y)∈(gramDamagedGraph p).edgeSet :=
    SimpleGraph.edgeSet_mono (gramDamagedSpanningTree_le p hk) hxy
  let cut := (gramDamagedIncidenceEdgeEquiv p).symm ⟨s(x,y),heG⟩
  have hcut := congrArg Subtype.val
    ((gramDamagedIncidenceEdgeEquiv p).apply_symm_apply ⟨s(x,y),heG⟩)
  change s(Sum.inl cut.2.val,Sum.inr cut.1)=s(x,y) at hcut
  have hcount := gramChronologicalEndpointTrace_count_le_two p W hk a
    (d.val-a.val) (by omega) cut
  rw [hcut,←hw] at hcount
  have hvisit : (bridgeVisitPositions (gramDamagedSpanningTree p hk) s(x,y)
      (.inl (Quotient.mk p.sample i)) w).Nonempty := by
    obtain ⟨n,hn,hle⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hi
    refine ⟨⟨n,by omega⟩,?_⟩
    apply (mem_truePositions _ _).mpr
    change walkColorWord (bridgeSide (gramDamagedSpanningTree p hk) s(x,y)
      (.inl (Quotient.mk p.sample i))) w ⟨n,by omega⟩=true
    simp only [walkColorWord,bridgeSide,hn,decide_eq_true_eq]
    exact SimpleGraph.Reachable.refl _
  obtain ⟨lo,hi',hlo,hhi,_,hrange⟩ := bridgeVisitPositions_single_interval
    (gramDamagedSpanningTree p hk) s(x,y) (.inl (Quotient.mk p.sample i)) w
    (hfar _ haB) (hfar _ hdB) hcount hvisit
  exact ⟨w,hw,x,y,hxy,lo,hi',hlo,hhi,hrange⟩

end EllipsoidFitting.Graph.CompressedLiftGram
