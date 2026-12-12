import graph.offdiag.gram.dirty.support_core

/-! # Off-core sample excursions use genuine clean blocks

Every dirty sample endpoint is in the enriched core. A dirty block outside
that core must be an explicitly recorded removed block or a collapsed
self-loop. There are at most four delta such literal decorations.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof
noncomputable local instance offcoreQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

theorem gramCleanClass_occurrence_edge_covered {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (e : Fin k) (u : Fin 2)
    (hc : Quotient.mk p.coordinate (e,u)∈gramCleanCoordinateClasses p) :
    e∈gramCleanCoveredEdges p := by
  obtain ⟨⟨a,v⟩,hv⟩ := (mem_gramCleanCoordinateClasses p _).mp hc
  have hm : e∈coordinateEdgeSupport p (Quotient.mk p.coordinate (a.val,v)) :=
    (mem_coordinateEdgeSupport_iff_exists p _ e).mpr ⟨u,hv.symm⟩
  have ha : e∈gramCleanSupport p a.val := by
    fin_cases v
    · exact hm
    · change e∈coordinateEdgeSupport p (Quotient.mk p.coordinate (a.val,1)) at hm
      rw [←gramCleanSupport_twins p W a.val a.property] at hm
      exact hm
  exact Finset.mem_biUnion.mpr ⟨a.val,a.property,ha⟩

theorem gramDirtyOriginal_coordinate_class_dirty {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (e : Fin k) (he : e∈gramDirtyOriginalEdges p) (u : Fin 2) :
    Quotient.mk p.coordinate (e,u)∈gramDirtyCoordinateClasses p := by
  apply (mem_gramDirtyCoordinateClasses p _).mpr
  intro hc
  exact (Finset.mem_sdiff.mp he).2 (gramCleanClass_occurrence_edge_covered p W e u hc)

/-- An unchanged original edge meeting an off-core sample belongs to a
true clean coordinate block, with its original sample classes and ports. -/
theorem gramOriginalEdge_clean_of_endpoint_offcore {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) (e : Fin k) (u : Fin 2)
    (hn : ¬GramBoundaryCutCore p hk (gramEnrichedBoundaryClasses p hk)
      (.inl (gramSampleEndpointClass p (e,u)))) :
    e∈gramCleanCoveredEdges p := by
  by_contra he
  let C : GramDirtyCoordinateClass p :=
    ⟨Quotient.mk p.coordinate (e,0),gramDirtyOriginal_coordinate_class_dirty p W e
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,he⟩) 0⟩
  have hm : e∈coordinateEdgeSupport p C.val :=
    (mem_coordinateEdgeSupport_iff_exists p _ e).mpr ⟨0,rfl⟩
  exact hn (gramDirtyCoordinateEndpoint_mem_enrichedCore p W hk C e hm u)

noncomputable def gramDirtyBlockDecorations {k : ℕ} (p : GramWickPattern k) (hk : 0 < k) :
    Finset (Fin k) := gramDirtyLoopEdges p∪gramRemovedDirtyEdges p hk

theorem gramDirtyBlockDecorations_card_le_four_deficit {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) :
    (gramDirtyBlockDecorations p hk).card≤4*(gramDimensionDeficit p).toNat := by
  have h := Finset.card_union_le (gramDirtyLoopEdges p) (gramRemovedDirtyEdges p hk)
  have h0 := gramDirtyLoopEdges_card_le_two_deficit p W hk
  have h1 := gramRemovedDirtyEdges_card_le_two_deficit p W hk
  exact h.trans (by omega)

/-- A non-loop dirty block with both incidences retained lies on the exact
core path joining its two original sample endpoints. -/
theorem gramDirtyBlock_mem_core_of_not_decoration {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) (e : Fin k)
    (he : e∈gramDirtyOriginalEdges p) (hn : e∉gramDirtyBlockDecorations p hk) :
    GramBoundaryCutCore p hk (gramEnrichedBoundaryClasses p hk)
      (.inr (gramDamagedBlockOfEdge p e)) := by
  have hparts : e∉gramDirtyLoopEdges p ∧ e∉gramRemovedDirtyEdges p hk := Finset.notMem_union.mp hn
  have hne : Quotient.mk p.sample e≠Quotient.mk p.sample (nextIndex e) := by
    intro h
    exact hparts.1 (Finset.mem_filter.mpr ⟨he,Quotient.exact h⟩)
  let C : GramDirtyCoordinateClass p :=
    ⟨Quotient.mk p.coordinate (e,0),gramDirtyOriginal_coordinate_class_dirty p W e he 0⟩
  have hm : e∈coordinateEdgeSupport p C.val :=
    (mem_coordinateEdgeSupport_iff_exists p _ e).mpr ⟨0,rfl⟩
  have hsource := gramDirtyCoordinateEndpoint_mem_enrichedCore p W hk C e hm 0
  have htarget := gramDirtyCoordinateEndpoint_mem_enrichedCore p W hk C e hm 1
  have h0 := gramDirtyOriginalEndpoint_retained_of_not_removed p W hk e he hparts.2 0
  have h1 := gramDirtyOriginalEndpoint_retained_of_not_removed p W hk e he hparts.2 1
  change (gramDamagedSpanningTree p hk).Adj (.inl (Quotient.mk p.sample e))
    (.inr (gramDamagedBlockOfEdge p e)) at h0
  change (gramDamagedSpanningTree p hk).Adj (.inl (Quotient.mk p.sample (nextIndex e)))
    (.inr (gramDamagedBlockOfEdge p e)) at h1
  let w := SimpleGraph.Walk.cons h0 (SimpleGraph.Walk.cons h1.symm SimpleGraph.Walk.nil)
  have hw : w.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    simp [w,SimpleGraph.Walk.support,hne]
  apply gramBoundaryCutCore_path_convex p hk (gramEnrichedBoundaryClasses p hk)
    hsource htarget w hw
  simp [w,SimpleGraph.Walk.support]

theorem gramDirtyBlock_offcore_is_decoration {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) (e : Fin k)
    (he : e∈gramDirtyOriginalEdges p)
    (hn : ¬GramBoundaryCutCore p hk (gramEnrichedBoundaryClasses p hk)
      (.inr (gramDamagedBlockOfEdge p e))) : e∈gramDirtyBlockDecorations p hk := by
  by_contra hd
  exact hn (gramDirtyBlock_mem_core_of_not_decoration p W hk e he hd)

end EllipsoidFitting.Graph.CompressedLiftGram
