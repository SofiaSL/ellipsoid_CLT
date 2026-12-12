import graph.offdiag.gram.literal.traversal_counts
import graph.graph.root_wedge_transport

/-! # Cross-piece sample identifications lie in the actual boundary cut core

The concrete boundary cut core consists of vertices that no single retained
tree edge can separate from all boundary samples. A hanging cut forces any
visiting boundary-to-boundary walk to use its bridge at least twice. Two
disjoint original intervals therefore cannot share a sample outside the
core, since their ORIGINAL endpoint ports have a joint traversal budget two.
No independent sample gluing or desired coverage premise is supplied.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance boundaryCoreQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

def GramBoundaryCutCore {k : ℕ} (p : GramWickPattern k) (hk : 0 < k)
    (B : Finset (Quotient p.sample)) (v : GramDamagedVertex p) : Prop :=
  ∀ x y : GramDamagedVertex p,(gramDamagedSpanningTree p hk).Adj x y →
    ∃ S∈B,((gramDamagedSpanningTree p hk).deleteEdges {s(x,y)}).Reachable v (.inl S)

theorem gramBoundaryCutCore_boundary_mem {k : ℕ} (p : GramWickPattern k) (hk : 0 < k)
    (B : Finset (Quotient p.sample)) (S : Quotient p.sample) (hS : S∈B) :
    GramBoundaryCutCore p hk B (.inl S) := by
  intro x y _
  exact ⟨S,hS,SimpleGraph.Reachable.refl _⟩

/-- The concrete core is path-convex in the retained tree. In particular
all unique paths between boundary samples lie in it. -/
theorem gramBoundaryCutCore_path_convex {k : ℕ} (p : GramWickPattern k) (hk : 0 < k)
    (B : Finset (Quotient p.sample)) {u v z : GramDamagedVertex p}
    (hu : GramBoundaryCutCore p hk B u) (hv : GramBoundaryCutCore p hk B v)
    (w : (gramDamagedSpanningTree p hk).Walk u v) (hw : w.IsPath) (hz : z∈w.support) :
    GramBoundaryCutCore p hk B z := by
  classical
  intro x y hxy
  by_contra hn
  push Not at hn
  obtain ⟨S,hSB,hSu⟩ := hu x y hxy
  obtain ⟨T,hTB,hTv⟩ := hv x y hxy
  have huN : ¬((gramDamagedSpanningTree p hk).deleteEdges {s(x,y)}).Reachable u z :=
    fun h => hn S hSB (h.symm.trans hSu)
  have hvN : ¬((gramDamagedSpanningTree p hk).deleteEdges {s(x,y)}).Reachable v z :=
    fun h => hn T hTB (h.symm.trans hTv)
  have htwo := graphHull_walk_cut_count_ge_two _ w hz huN hvN
  have hone := hw.isTrail.count_edges_le_one s(x,y)
  omega

/-- The walk realizing the literal edge list visits every sample position
of its original interval, including the final endpoint. -/
theorem gramLiteralIntervalWalk_sample_mem_support {k : ℕ} (p : GramWickPattern k)
    (hk : 0 < k) (a d : Fin k) (had : a≤ d)
    (w : (gramDamagedSpanningTree p hk).Walk (.inl (Quotient.mk p.sample a))
      (.inl (Quotient.mk p.sample d)))
    (hw : w.edges=gramChronologicalEndpointTrace p hk a (d.val-a.val))
    (i : Fin k) (hai : a ≤ i) (hid : i ≤ d) :
    Sum.inl (Quotient.mk p.sample i)∈w.support := by
  classical
  by_cases heq : i=d
  · subst i;exact w.end_mem_support
  · have hit : i < d := by omega
    let t := i.val-a.val
    have ht : t < d.val-a.val := by dsimp [t];omega
    have hchron : gramChronologicalEdgeAt hk a t=i := by
      apply Fin.ext
      change (a.val+(i.val-a.val))%k=i.val
      have he : a.val+(i.val-a.val)=i.val := by omega
      rw [he,Nat.mod_eq_of_lt i.isLt]
    have hm : gramDamagedEndpointEdge p (i,0)∈gramChronologicalEndpointTrace p hk a (d.val-a.val) := by
      apply List.mem_flatMap.mpr
      refine ⟨t,List.mem_range.mpr ht,?_⟩
      rw [hchron]
      simp
    rw [←hw] at hm
    have hm' : s(Sum.inl (Quotient.mk p.sample i),Sum.inr (gramDamagedBlockOfEdge p i))∈w.edges := by
      simpa only [gramDamagedEndpointEdge,gramSampleEndpointClass,ite_true] using hm
    exact w.fst_mem_support_of_mem_edges hm'

/-- Any repeated sample shared by two DISJOINT original clean intervals
must lie in the concrete boundary core. All endpoint boundary premises are
literal original sample classes, not an assumed reconstruction map. -/
theorem gram_shared_sample_of_disjoint_clean_intervals_mem_cutCore {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0 < k)
    (B : Finset (Quotient p.sample)) (a d b f : Fin k)
    (had : a≤ d) (hdb : d≤ b) (hbf : b≤ f)
    (hclean1 : GramDamagedCleanInterval p hk a d)
    (hclean2 : GramDamagedCleanInterval p hk b f)
    (haB : Quotient.mk p.sample a∈B) (hdB : Quotient.mk p.sample d∈B)
    (hbB : Quotient.mk p.sample b∈B) (hfB : Quotient.mk p.sample f∈B)
    (i j : Fin k) (hai : a ≤ i) (hid : i ≤ d) (hbj : b ≤ j) (hjf : j ≤ f)
    (hij : p.sample.r i j) :
    GramBoundaryCutCore p hk B (.inl (Quotient.mk p.sample i)) := by
  classical
  obtain ⟨w,hw⟩ := exists_gramLiteralCleanIntervalWalk p hk a d had hclean1
  obtain ⟨q,hq⟩ := exists_gramLiteralCleanIntervalWalk p hk b f hbf hclean2
  have hi := gramLiteralIntervalWalk_sample_mem_support p hk a d had w hw i hai hid
  have hj := gramLiteralIntervalWalk_sample_mem_support p hk b f hbf q hq j hbj hjf
  have hj' : Sum.inl (Quotient.mk p.sample i)∈q.support :=
    (congrArg (fun S : Quotient p.sample => (Sum.inl S : GramDamagedVertex p)) (Quotient.sound hij)).symm ▸ hj
  intro x y hxy
  by_contra hn
  push Not at hn
  have haN : ¬((gramDamagedSpanningTree p hk).deleteEdges {s(x,y)}).Reachable
      (.inl (Quotient.mk p.sample a)) (.inl (Quotient.mk p.sample i)) :=
    fun h => hn _ haB h.symm
  have hdN : ¬((gramDamagedSpanningTree p hk).deleteEdges {s(x,y)}).Reachable
      (.inl (Quotient.mk p.sample d)) (.inl (Quotient.mk p.sample i)) :=
    fun h => hn _ hdB h.symm
  have hbN : ¬((gramDamagedSpanningTree p hk).deleteEdges {s(x,y)}).Reachable
      (.inl (Quotient.mk p.sample b)) (.inl (Quotient.mk p.sample i)) :=
    fun h => hn _ hbB h.symm
  have hfN : ¬((gramDamagedSpanningTree p hk).deleteEdges {s(x,y)}).Reachable
      (.inl (Quotient.mk p.sample f)) (.inl (Quotient.mk p.sample i)) :=
    fun h => hn _ hfB h.symm
  have hcount1 := graphHull_walk_cut_count_ge_two _ w hi haN hdN
  have hcount2 := graphHull_walk_cut_count_ge_two _ q hj' hbN hfN
  have heT : s(x,y)∈(gramDamagedSpanningTree p hk).edgeSet := hxy
  have heG : s(x,y)∈(gramDamagedGraph p).edgeSet :=
    SimpleGraph.edgeSet_mono (gramDamagedSpanningTree_le p hk) heT
  let cut := (gramDamagedIncidenceEdgeEquiv p).symm ⟨s(x,y),heG⟩
  have hcut := congrArg Subtype.val ((gramDamagedIncidenceEdgeEquiv p).apply_symm_apply ⟨s(x,y),heG⟩)
  change s(Sum.inl cut.2.val,Sum.inr cut.1)=s(x,y) at hcut
  have htotal := gramChronologicalEndpointTrace_count_add_le_two p W hk a b
    (d.val-a.val) (f.val-b.val) (by omega) (by omega) cut
  rw [hcut,←hw,←hq] at htotal
  omega

end EllipsoidFitting.Graph.CompressedLiftGram
