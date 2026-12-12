import graph.offdiag.gram.intrinsic.bridge_core
import graph.offdiag.gram.endpoint_slots
import graph.offdiag.gram.one_edge_loop
import graph.offdiag.gram.pairing_fiber_uniqueness

/-!
# Support core

This module collects the following parts, each in its own section:

- `sample_mates`: Actual two-state mates at a sample with two dirty endpoints
- `support_core`: Actual dirty sample endpoints belong to the enriched boundary core
-/

/-! ## `sample_mates` -/

section

/-! # Actual two-state mates at a sample with two dirty endpoints

Only the dirty endpoint fiber is restricted. The sample may also carry
arbitrary hanging clean excursions. Every displayed mate is the original
raw colored mate; no new compatible matching is chosen.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable def gramDirtyEndpointPortMap {k : ℕ} {p : GramWickPattern k}
    (W : GramPatternPairing p) (a : GramSampleEndpoint k) (u : Fin 2) : Fin 2 :=
  gramSlotPort (W.val.val (gramEndpointSlot a u))

theorem gram_same_endpoint_mate_impossible {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (a : GramSampleEndpoint k) (u : Fin 2) :
    gramSlotEndpoint (W.val.val (gramEndpointSlot a u))≠a := by
  intro ha
  have hm : W.val.val (gramEndpointSlot a u)=
      gramEndpointSlot a (gramDirtyEndpointPortMap W a u) := by
    have hh := gramEndpointSlot_eta (W.val.val (gramEndpointSlot a u))
    rw [ha] at hh
    exact hh.symm
  have hc := congrArg Prod.snd (W.property (gramEndpointSlot a u))
  change Quotient.mk p.coordinate (gramFactorCoordinate (W.val.val (gramEndpointSlot a u)).1)=
    Quotient.mk p.coordinate (gramFactorCoordinate (gramEndpointSlot a u).1) at hc
  rw [hm,gramEndpointSlot_coordinate,gramEndpointSlot_coordinate] at hc
  have he := gramCoordinateClass_port_injective p a.1 hc
  have hraw : W.val.val (gramEndpointSlot a u)=gramEndpointSlot a u := by rw [hm,he]
  exact W.val.property.2 (gramEndpointSlot a u) (congrArg Sigma.fst hraw)

/-- The two actual dirty endpoint occurrences can have the same edge
position (the two ends of an original loop). Their endpoint tags stay
distinct, and the original mate must cross to the other occurrence. -/
theorem gram_dirty_endpoint_mate {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (S : Quotient p.sample) (a b : GramSampleEndpoint k)
    (ha : a.1∈gramIntrinsicDirtyOriginalEdges p) (hS : gramSampleEndpointClass p a=S)
    (hcover : ∀ c : GramSampleEndpoint k,c.1∈gramIntrinsicDirtyOriginalEdges p →
      gramSampleEndpointClass p c=S → c=a ∨ c=b) (u : Fin 2) :
    W.val.val (gramEndpointSlot a u)=
      gramEndpointSlot b (gramDirtyEndpointPortMap W a u) := by
  let y := W.val.val (gramEndpointSlot a u)
  have hdy : y.1.1∈gramIntrinsicDirtyOriginalEdges p := by
    apply (gramIntrinsicDirtyOriginalSlots_mate_mem_iff p W (gramEndpointSlot a u)).mpr
    simpa only [gramEndpointSlot_edge] using ha
  have hsy : gramSampleEndpointClass p (gramSlotEndpoint y)=S := by
    rw [gramSlotEndpoint_sample_class]
    have hs := congrArg Prod.fst (W.property (gramEndpointSlot a u))
    change Quotient.mk p.sample (gramFactorSample y.1)=
      Quotient.mk p.sample (gramFactorSample (gramEndpointSlot a u).1) at hs
    rw [gramEndpointSlot_sample_class] at hs
    exact hs.trans hS
  have hy : gramSlotEndpoint y=b := by
    rcases hcover (gramSlotEndpoint y) hdy hsy with hh|hh
    · exact False.elim (gram_same_endpoint_mate_impossible p W a u hh)
    · exact hh
  have hh := gramEndpointSlot_eta y
  rw [hy] at hh
  exact hh.symm

theorem gramDirtyEndpointPortMap_injective {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (S : Quotient p.sample) (a b : GramSampleEndpoint k)
    (ha : a.1∈gramIntrinsicDirtyOriginalEdges p) (hS : gramSampleEndpointClass p a=S)
    (hcover : ∀ c : GramSampleEndpoint k,c.1∈gramIntrinsicDirtyOriginalEdges p →
      gramSampleEndpointClass p c=S → c=a ∨ c=b) :
    Function.Injective (gramDirtyEndpointPortMap W a) := by
  intro u v h
  have hm : W.val.val (gramEndpointSlot a u)=W.val.val (gramEndpointSlot a v) := by
    rw [gram_dirty_endpoint_mate p W S a b ha hS hcover u,
      gram_dirty_endpoint_mate p W S a b ha hS hcover v,h]
  have he := W.val.val.injective hm
  simpa only [gramEndpointSlot_port] using congrArg gramSlotPort he

noncomputable def gramDirtyEndpointPortEquiv {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (S : Quotient p.sample) (a b : GramSampleEndpoint k)
    (ha : a.1∈gramIntrinsicDirtyOriginalEdges p) (hS : gramSampleEndpointClass p a=S)
    (hcover : ∀ c : GramSampleEndpoint k,c.1∈gramIntrinsicDirtyOriginalEdges p →
      gramSampleEndpointClass p c=S → c=a ∨ c=b) : Equiv.Perm (Fin 2) :=
  Equiv.ofBijective (gramDirtyEndpointPortMap W a)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨gramDirtyEndpointPortMap_injective p W S a b ha hS hcover,rfl⟩)

theorem gram_dirty_endpoint_reverse_mate {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (S : Quotient p.sample) (a b : GramSampleEndpoint k)
    (ha : a.1∈gramIntrinsicDirtyOriginalEdges p) (hS : gramSampleEndpointClass p a=S)
    (hcover : ∀ c : GramSampleEndpoint k,c.1∈gramIntrinsicDirtyOriginalEdges p →
      gramSampleEndpointClass p c=S → c=a ∨ c=b) (v : Fin 2) :
    W.val.val (gramEndpointSlot b v)=
      gramEndpointSlot a ((gramDirtyEndpointPortEquiv p W S a b ha hS hcover).symm v) := by
  let E := gramDirtyEndpointPortEquiv p W S a b ha hS hcover
  have hh := gram_dirty_endpoint_mate p W S a b ha hS hcover (E.symm v)
  change W.val.val (gramEndpointSlot a (E.symm v))=gramEndpointSlot b (E (E.symm v)) at hh
  rw [E.apply_symm_apply] at hh
  rw [←hh]
  exact W.val.property.1 (gramEndpointSlot a (E.symm v))

theorem gram_dirty_endpoint_coordinate_eq {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (S : Quotient p.sample) (a b : GramSampleEndpoint k)
    (ha : a.1∈gramIntrinsicDirtyOriginalEdges p) (hS : gramSampleEndpointClass p a=S)
    (hcover : ∀ c : GramSampleEndpoint k,c.1∈gramIntrinsicDirtyOriginalEdges p →
      gramSampleEndpointClass p c=S → c=a ∨ c=b) (u : Fin 2) :
    Quotient.mk p.coordinate (b.1,gramDirtyEndpointPortEquiv p W S a b ha hS hcover u)=
      Quotient.mk p.coordinate (a.1,u) := by
  have hc := congrArg Prod.snd (W.property (gramEndpointSlot a u))
  change Quotient.mk p.coordinate (gramFactorCoordinate (W.val.val (gramEndpointSlot a u)).1)=
    Quotient.mk p.coordinate (gramFactorCoordinate (gramEndpointSlot a u).1) at hc
  rw [gram_dirty_endpoint_mate p W S a b ha hS hcover u,
    gramEndpointSlot_coordinate,gramEndpointSlot_coordinate] at hc
  exact hc

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `support_core` -/

section

/-! # Actual dirty sample endpoints belong to the enriched boundary core

The argument uses the original even coordinate support, the literal dirty
singleton block, and the actual retained-tree cut. At most one original
support edge can cross a boundary-free cut. The original discovery forest
kernel then excludes every support endpoint from that component. Collapsed
dirty loop blocks remain explicit decorations; their sample endpoints are
included without assigning those simple leaf blocks false even degree.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof
noncomputable local instance dirtyCoreQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance dirtyCoreEdgeFintype
    {A : Type*} [Finite A] (G : SimpleGraph A) : Fintype G.edgeSet := Fintype.ofFinite _

theorem gramDirtyCoordinateSupport_edge_dirty {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (C : GramDirtyCoordinateClass p) (e : Fin k)
    (he : e∈coordinateEdgeSupport p C.val) : e∈gramDirtyOriginalEdges p := by
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
  intro hc
  obtain ⟨a,ha,hea⟩ := Finset.mem_biUnion.mp hc
  obtain ⟨u,hu⟩ := (mem_coordinateEdgeSupport_iff_exists p C.val e).mp he
  have hpair := gramCleanSupport_twin_capacity p W a ha e hea
  have hm : C.val∈({Quotient.mk p.coordinate (e,0),Quotient.mk p.coordinate (e,1)} :
      Finset (Quotient p.coordinate)) := by
    fin_cases u
    · rw [←hu];exact Finset.mem_insert_self _ _
    · rw [←hu];exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  rw [hpair] at hm
  have hclean : C.val∈gramCleanCoordinateClasses p := by
    rcases Finset.mem_insert.mp hm with h|h
    · exact (mem_gramCleanCoordinateClasses p _).mpr ⟨(⟨a,ha⟩,0),h.symm⟩
    · exact (mem_gramCleanCoordinateClasses p _).mpr
        ⟨(⟨a,ha⟩,1),(Finset.mem_singleton.mp h).symm⟩
  exact (mem_gramDirtyCoordinateClasses p _).mp C.property hclean

theorem gramDamagedBlockOfEdge_dirty {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (e : Fin k) (he : e∈gramDirtyOriginalEdges p) :
    gramDamagedBlockOfEdge p e=Sum.inr ⟨e,he⟩ :=
  gramDamagedBlock_mem_unique p W e _ _ (gramDamagedBlockOfEdge_mem p e)
    (Finset.mem_singleton_self _)

theorem gramDirtyOriginalEndpoint_retained_of_not_removed {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0 < k)
    (e : Fin k) (he : e∈gramDirtyOriginalEdges p) (hn : e∉gramRemovedDirtyEdges p hk) (u : Fin 2) :
    (gramDamagedSpanningTree p hk).Adj (.inl (gramSampleEndpointClass p (e,u)))
      (.inr (gramDamagedBlockOfEdge p e)) := by
  classical
  let i := gramDamagedEndpointIncidence p (e,u)
  have hG : (gramDamagedGraph p).Adj (.inl (gramSampleEndpointClass p (e,u)))
      (.inr (gramDamagedBlockOfEdge p e)) := i.2.property
  by_contra hT
  have hm : i∈gramDamagedExtraIncidences p hk := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨?_,?_⟩⟩
    · exact SimpleGraph.mem_edgeFinset.mpr hG
    · exact fun ht => hT (SimpleGraph.mem_edgeFinset.mp ht)
  exact hn (gramRemovedDirtyEdges_of_extra p hk i hm ⟨e,he⟩ (gramDamagedBlockOfEdge_dirty p W e he))

theorem gramOriginalEndpoint_dirtyAnchor_mem_enriched {k : ℕ} (p : GramWickPattern k)
    (hk : 0 < k) (e : Fin k) (he : e∈gramDirtyAnchorEdges p) (u : Fin 2) :
    gramSampleEndpointClass p (e,u)∈gramEnrichedBoundaryClasses p hk := by
  apply Finset.mem_union_left
  apply Finset.mem_union_right
  apply Finset.mem_biUnion.mpr
  refine ⟨e,he,?_⟩
  fin_cases u <;> simp [gramSampleEndpointClass,gramOriginalEndpointClasses]

theorem gramOriginalEndpoint_removedDirty_mem_enriched {k : ℕ} (p : GramWickPattern k)
    (hk : 0 < k) (e : Fin k) (he : e∈gramRemovedDirtyEdges p hk) (u : Fin 2) :
    gramSampleEndpointClass p (e,u)∈gramEnrichedBoundaryClasses p hk := by
  apply Finset.mem_union_right
  apply Finset.mem_biUnion.mpr
  refine ⟨e,he,?_⟩
  fin_cases u <;> simp [gramSampleEndpointClass,gramOriginalEndpointClasses]

noncomputable def gramDamagedCutSampleComponent {k : ℕ} (p : GramWickPattern k) (hk : 0 < k)
    (cut : GramDamagedIncidence p) (root : GramDamagedVertex p) : Finset (Quotient p.sample) :=
  Finset.univ.filter (fun S => gramDamagedTreeCutColor p hk cut root (.inl S)=true)

theorem mem_gramDamagedCutSampleComponent {k : ℕ} (p : GramWickPattern k) (hk : 0 < k)
    (cut : GramDamagedIncidence p) (root : GramDamagedVertex p) (S : Quotient p.sample) :
    S∈gramDamagedCutSampleComponent p hk cut root ↔
      gramDamagedTreeCutColor p hk cut root (.inl S)=true := by
  simp only [gramDamagedCutSampleComponent,Finset.mem_filter,Finset.mem_univ,true_and]

theorem gramDirtySupport_cut_crossings_card_le_one {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) (C : GramDirtyCoordinateClass p)
    (cut : GramDamagedIncidence p) (root : GramDamagedVertex p)
    (hB : ∀ S∈gramEnrichedBoundaryClasses p hk,
      gramDamagedTreeCutColor p hk cut root (.inl S)=false) :
    (gramSupportCrossing p (coordinateEdgeSupport p C.val)
      (gramDamagedCutSampleComponent p hk cut root)).card≤1 := by
  classical
  have hblock (e : Fin k) (he : e∈gramSupportCrossing p (coordinateEdgeSupport p C.val)
      (gramDamagedCutSampleComponent p hk cut root)) : gramDamagedBlockOfEdge p e=cut.1 := by
    obtain ⟨hF,hcross⟩ := Finset.mem_filter.mp he
    have hed := gramDirtyCoordinateSupport_edge_dirty p W C e hF
    have hnr : e∉gramRemovedDirtyEdges p hk := by
      intro hr
      have h0 := hB _ (gramOriginalEndpoint_removedDirty_mem_enriched p hk e hr 0)
      have h1 := hB _ (gramOriginalEndpoint_removedDirty_mem_enriched p hk e hr 1)
      change gramDamagedTreeCutColor p hk cut root (.inl (Quotient.mk p.sample e))=false at h0
      change gramDamagedTreeCutColor p hk cut root (.inl (Quotient.mk p.sample (nextIndex e)))=false at h1
      exact hcross (by simp only [mem_gramDamagedCutSampleComponent,h0,h1,Bool.false_eq_true,iff_self])
    have h0 := gramDirtyOriginalEndpoint_retained_of_not_removed p W hk e hed hnr 0
    have h1 := gramDirtyOriginalEndpoint_retained_of_not_removed p W hk e hed hnr 1
    change (gramDamagedSpanningTree p hk).Adj (.inl (Quotient.mk p.sample e))
      (.inr (gramDamagedBlockOfEdge p e)) at h0
    change (gramDamagedSpanningTree p hk).Adj (.inl (Quotient.mk p.sample (nextIndex e)))
      (.inr (gramDamagedBlockOfEdge p e)) at h1
    by_contra hb
    have hs := gramDamagedTreeCutColor_eq_of_other p hk cut root _ _ h0 (fun h => hb h.2)
    have ht := gramDamagedTreeCutColor_eq_of_other p hk cut root _ _ h1 (fun h => hb h.2)
    exact hcross (by rw [mem_gramDamagedCutSampleComponent,mem_gramDamagedCutSampleComponent,hs,ht])
  apply Finset.card_le_one.mpr
  intro e he f hf
  have hed := gramDirtyCoordinateSupport_edge_dirty p W C e (Finset.mem_filter.mp he).1
  have hfd := gramDirtyCoordinateSupport_edge_dirty p W C f (Finset.mem_filter.mp hf).1
  have hb := (hblock e he).trans (hblock f hf).symm
  rw [gramDamagedBlockOfEdge_dirty p W e hed,gramDamagedBlockOfEdge_dirty p W f hfd] at hb
  exact congrArg Subtype.val (Sum.inr.inj hb)

/-- Every original endpoint of a genuinely dirty coordinate support lies
in the augmented sample boundary core, including dirty self-loop samples.
No minimum-pattern premise or replacement of original mates is required. -/
theorem gramDirtyCoordinateEndpoint_mem_enrichedCore {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) (C : GramDirtyCoordinateClass p)
    (e : Fin k) (he : e∈coordinateEdgeSupport p C.val) (u : Fin 2) :
    GramBoundaryCutCore p hk (gramEnrichedBoundaryClasses p hk)
      (.inl (gramSampleEndpointClass p (e,u))) := by
  classical
  intro x y hxy
  by_contra hn
  push Not at hn
  have heG : s(x,y)∈(gramDamagedGraph p).edgeSet :=
    SimpleGraph.edgeSet_mono (gramDamagedSpanningTree_le p hk) hxy
  let cut := (gramDamagedIncidenceEdgeEquiv p).symm ⟨s(x,y),heG⟩
  let root : GramDamagedVertex p := .inl (gramSampleEndpointClass p (e,u))
  have hcut := congrArg Subtype.val ((gramDamagedIncidenceEdgeEquiv p).apply_symm_apply ⟨s(x,y),heG⟩)
  change s(Sum.inl cut.2.val,Sum.inr cut.1)=s(x,y) at hcut
  have hB (S : Quotient p.sample) (hS : S∈gramEnrichedBoundaryClasses p hk) :
      gramDamagedTreeCutColor p hk cut root (.inl S)=false := by
    apply decide_eq_false_iff_not.mpr
    change ¬((gramDamagedSpanningTree p hk).deleteEdges
      {s(Sum.inl cut.2.val,Sum.inr cut.1)}).Reachable root (.inl S)
    rw [hcut]
    exact hn S hS
  have hnon : ∀ f∈coordinateEdgeSupport p C.val,f∉gramDiscoveryTreeEdges p →
      Quotient.mk p.sample f∉gramDamagedCutSampleComponent p hk cut root ∧
      Quotient.mk p.sample (nextIndex f)∉gramDamagedCutSampleComponent p hk cut root := by
    intro f hf ht
    have ha := gramDirtyCoordinate_nonTree_edge_dirtyAnchor p C f (Finset.mem_sdiff.mpr ⟨hf,ht⟩)
    have h0 := hB _ (gramOriginalEndpoint_dirtyAnchor_mem_enriched p hk f ha 0)
    have h1 := hB _ (gramOriginalEndpoint_dirtyAnchor_mem_enriched p hk f ha 1)
    change gramDamagedTreeCutColor p hk cut root (.inl (Quotient.mk p.sample f))=false at h0
    change gramDamagedTreeCutColor p hk cut root (.inl (Quotient.mk p.sample (nextIndex f)))=false at h1
    constructor <;> simp only [mem_gramDamagedCutSampleComponent,h0,h1,Bool.false_eq_true,not_false_eq_true]
  have hnone := gramEvenSupport_no_endpoint_inside p (coordinateEdgeSupport p C.val)
    (gramCoordinateSupport_boundary_zero p W C.val) (gramDamagedCutSampleComponent p hk cut root)
    hnon (gramDirtySupport_cut_crossings_card_le_one p W hk C cut root hB) e he
  have hroot : gramSampleEndpointClass p (e,u)∈gramDamagedCutSampleComponent p hk cut root := by
    rw [mem_gramDamagedCutSampleComponent]
    exact decide_eq_true (SimpleGraph.Reachable.refl root)
  fin_cases u
  · exact hnone.1 hroot
  · exact hnone.2 hroot

end EllipsoidFitting.Graph.CompressedLiftGram

end
