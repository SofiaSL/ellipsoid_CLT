import graph.offdiag.gram.core.sample_dirty
import graph.offdiag.gram.intrinsic.cyclic_ports
import graph.offdiag.gram.intrinsic.core
import graph.offdiag.gram.intrinsic.core_segments

/-!
# Core

This module collects the following parts, each in its own section:

- `core_dirty_geometry`: Actual dirty mates in an attachment-free intrinsic core
- `core_clean`: An actual attachment-free intrinsic core has no dirty classes
- `core_deficit`: The exact deficit of a nonempty attachment-free intrinsic core
-/

/-! ## `core_dirty_geometry` -/

section

/-! # Actual dirty mates in an attachment-free intrinsic core

Dirty loops would give a low-degree core attachment. Every remaining dirty
endpoint sample is therefore a core vertex outside the attachments, where
the checked ORIGINAL two-state propagation applies. No replacement cycle
order, clean-excursion cutoff, or scheme reconstruction is used.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance pureDirtyGeometryQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance pureDirtyGeometryCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

/-- A literal dirty loop has only its one sample neighbor even in the
full incidence graph; hence it is a low-degree core attachment. -/
theorem gramPureCore_dirty_edge_nonloop {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hcoord : gramCoordinateSetoid W.val=p.coordinate) (hk : 0 < k)
    (hA : gramIntrinsicCoreAttachments p=∅) (e : gramIntrinsicDirtyOriginalEdges p) :
    Quotient.mk p.sample e.val≠Quotient.mk p.sample (nextIndex e.val) := by
  classical
  intro hl
  have hloop : GramIntrinsicDirtyLoop p e := hl
  have hs := gramIntrinsicDirtyLoop_sample_mem_core p W hcoord hk e hloop
  let v := gramIntrinsicCoreDirtyBlockVertex p e
  let u : GramIntrinsicCoreVertex p := ⟨Sum.inl (Quotient.mk p.sample e.val),hs⟩
  have hsub : (gramIntrinsicCoreGraph p).neighborFinset v⊆{u} := by
    intro z hz
    have hadj : (gramIntrinsicDamagedGraph p).Adj (Sum.inr (Sum.inr e)) z.val :=
      (SimpleGraph.mem_neighborFinset (G := gramIntrinsicCoreGraph p) v z).mp hz
    have heq : z.val=Sum.inl (Quotient.mk p.sample e.val) := by
      cases hzv : z.val with
      | inl S =>
        simp only [hzv] at hadj
        change S∈gramActiveSamples p {e.val} at hadj
        have hS : S=Quotient.mk p.sample e.val := by
          simpa [gramIntrinsic_single_edge_active,←hl] using hadj
        exact congrArg Sum.inl hS
      | inr b => simp only [hzv] at hadj;contradiction
    exact Finset.mem_singleton.mpr (Subtype.ext heq)
  have hlow : (gramIntrinsicCoreGraph p).degree v≤1 := by
    have h := Finset.card_le_card hsub
    simpa only [Finset.card_singleton, SimpleGraph.card_neighborFinset_eq_degree] using h
  have hm : v∈gramIntrinsicCoreBasicAttachments p :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl hlow⟩
  have hmem : v∈gramIntrinsicCoreAttachments p := Finset.mem_union_left _ hm
  rw [hA] at hmem
  simp at hmem

/-- All original dirty endpoint samples lie in the ACTUAL intrinsic core. -/
theorem gramPureCore_dirty_endpoint_sample_core {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hcoord : gramCoordinateSetoid W.val=p.coordinate) (hk : 0 < k)
    (hA : gramIntrinsicCoreAttachments p=∅) (a : GramSampleEndpoint k)
    (ha : a.1∈gramIntrinsicDirtyOriginalEdges p) :
    GramIntrinsicBridgeCore p (Sum.inl (gramSampleEndpointClass p a)) := by
  have hn := gramPureCore_dirty_edge_nonloop p W hcoord hk hA ⟨a.1,ha⟩
  have he := gramIntrinsicDirty_nonloop_endpoints_mem_core p W ⟨a.1,ha⟩ hn
  rcases a with ⟨e,u⟩
  fin_cases u
  · exact he.1
  · exact he.2

/-- The actual original mate generators transport the entire unordered
coordinate pair, not merely the one coordinate carried by that slot. -/
theorem gramPureCore_dirty_mate_coordinate_pair {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hcoord : gramCoordinateSetoid W.val=p.coordinate) (hk : 0 < k)
    (hA : gramIntrinsicCoreAttachments p=∅) (x : GramWickSlot k)
    (hx : x.1.1∈gramIntrinsicDirtyOriginalEdges p) :
    ({Quotient.mk p.coordinate ((W.val.val x).1.1,0),
      Quotient.mk p.coordinate ((W.val.val x).1.1,1)} : Finset _) =
      {Quotient.mk p.coordinate (x.1.1,0),Quotient.mk p.coordinate (x.1.1,1)} := by
  classical
  by_cases he : (W.val.val x).1.1=x.1.1
  · rw [he]
  let a := gramSlotEndpoint x
  let b := gramSlotEndpoint (W.val.val x)
  let S := gramSampleEndpointClass p a
  have ha : a.1∈gramIntrinsicDirtyOriginalEdges p := hx
  have hb : b.1∈gramIntrinsicDirtyOriginalEdges p :=
    (gramIntrinsicDirtyOriginalSlots_mate_mem_iff p W x).mpr hx
  have hsb : gramSampleEndpointClass p b=S := by
    change gramSampleEndpointClass p (gramSlotEndpoint (W.val.val x))=
      gramSampleEndpointClass p (gramSlotEndpoint x)
    rw [gramSlotEndpoint_sample_class,gramSlotEndpoint_sample_class]
    exact congrArg Prod.fst (W.property x)
  let v : GramIntrinsicCoreVertex p :=
    ⟨Sum.inl S,gramPureCore_dirty_endpoint_sample_core p W hcoord hk hA a ha⟩
  have hv : v∉gramIntrinsicCoreAttachments p := by rw [hA];simp
  exact (gramIntrinsicCoreSample_dirty_pair_propagates p W v S rfl hv a b ha hb rfl hsb he).symm

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `core_clean` -/

section

/-! # An actual attachment-free intrinsic core has no dirty classes

Original coordinate mate generators preserve the entire literal edge pair
by actual two-state propagation. Generated coordinate minimality gives
common twin supports; every dirty support sample has exactly two original
endpoint occurrences. The genuine intrinsic-clean criterion contradicts
any dirty original edge. No coordinate pairing or reconstruction is assumed.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance pureCleanQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance pureCleanCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

/-- A dirty coordinate support has actual sample degree zero or two.
Its two endpoint occurrences come from the original raw mate permutation. -/
theorem gramPureCore_dirty_class_degree_zero_or_two {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hcoord : gramCoordinateSetoid W.val=p.coordinate) (hk : 0 < k)
    (hA : gramIntrinsicCoreAttachments p=∅) (C : Quotient p.coordinate)
    (hC : C∈gramIntrinsicDirtyCoordinateClasses p) (S : Quotient p.sample) :
    gramSampleDegree p (coordinateEdgeSupport p C) S=0 ∨
      gramSampleDegree p (coordinateEdgeSupport p C) S=2 := by
  classical
  by_cases hz : gramSampleDegree p (coordinateEdgeSupport p C) S=0
  · exact Or.inl hz
  have hp : 0 < gramSampleDegree p (coordinateEdgeSupport p C) S := by omega
  obtain ⟨f,hf,hfs⟩ := gramActiveSample_exists_endpoint p (coordinateEdgeSupport p C) S
    ((mem_gramActiveSamples p _ _).mpr hp)
  obtain ⟨u,hu⟩ := (mem_coordinateEdgeSupport_iff_exists p C f).mp hf
  have hfd : f∈gramIntrinsicDirtyOriginalEdges p :=
    (gramIntrinsicDirtyOriginalEdges_iff_dirty_class p f u).mpr (by rw [hu];exact hC)
  obtain ⟨a,hae,hsa⟩ : ∃ a : GramSampleEndpoint k,a.1=f ∧ gramSampleEndpointClass p a=S := by
    rcases hfs with hsrc|htgt
    · exact ⟨(f,0),rfl,hsrc⟩
    · exact ⟨(f,1),rfl,htgt⟩
  have ha : a.1∈gramIntrinsicDirtyOriginalEdges p := hae.symm ▸ hfd
  have hua : Quotient.mk p.coordinate (a.1,u)=C := hae.symm ▸ hu
  let v : GramIntrinsicCoreVertex p :=
    ⟨Sum.inl S,hsa ▸ gramPureCore_dirty_endpoint_sample_core p W hcoord hk hA a ha⟩
  have hv : v∉gramIntrinsicCoreAttachments p := by rw [hA];simp
  obtain ⟨b,hb,hsb,hbe,E,hcover,_,_,htrans,_⟩ :=
    gramIntrinsicCoreSample_dirty_two_state_mates p W v S rfl hv a ha hsa
  have haF : a.1∈coordinateEdgeSupport p C :=
    (mem_coordinateEdgeSupport_iff_exists p C a.1).mpr ⟨u,hua⟩
  have hbF : b.1∈coordinateEdgeSupport p C :=
    (mem_coordinateEdgeSupport_iff_exists p C b.1).mpr ⟨E u,(htrans u).trans hua⟩
  let F := Finset.univ.filter (fun c : GramSampleEndpoint k =>
    c.1∈coordinateEdgeSupport p C ∧ gramSampleEndpointClass p c=S)
  have hF : F={a,b} := by
    ext c
    simp only [F,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨hc,hsc⟩
      obtain ⟨t,ht⟩ := (mem_coordinateEdgeSupport_iff_exists p C c.1).mp hc
      have hcd : c.1∈gramIntrinsicDirtyOriginalEdges p :=
        (gramIntrinsicDirtyOriginalEdges_iff_dirty_class p c.1 t).mpr (by rw [ht];exact hC)
      exact hcover c hcd hsc
    · rintro (rfl|rfl)
      · exact ⟨haF,hsa⟩
      · exact ⟨hbF,hsb⟩
  have hc := gramSampleEndpointFiber_card p (coordinateEdgeSupport p C) S
  change F.card=gramSampleDegree p (coordinateEdgeSupport p C) S at hc
  right
  calc
    _=F.card := hc.symm
    _=({a,b} : Finset (GramSampleEndpoint k)).card := congrArg Finset.card hF
    _=2 := Finset.card_pair (fun h => hbe (congrArg Prod.fst h.symm))

/-- Exact actual coordinate generators, rather than a guessed graph-cycle
order, propagate the whole unordered pair through a dirty class. -/
theorem gramPureCore_dirty_shared_coordinate_pair {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hcoord : gramCoordinateSetoid W.val=p.coordinate) (hk : 0 < k)
    (hA : gramIntrinsicCoreAttachments p=∅) (e f : Fin k) (u v : Fin 2)
    (he : e∈gramIntrinsicDirtyOriginalEdges p)
    (hclass : Quotient.mk p.coordinate (e,u)=Quotient.mk p.coordinate (f,v)) :
    ({Quotient.mk p.coordinate (e,0),Quotient.mk p.coordinate (e,1)} : Finset _) =
      {Quotient.mk p.coordinate (f,0),Quotient.mk p.coordinate (f,1)} := by
  classical
  let label : GramCoordinateOccurrence k→ Option (Finset (Quotient p.coordinate)) := fun a =>
    if a.1∈gramIntrinsicDirtyOriginalEdges p then
      some {Quotient.mk p.coordinate (a.1,0),Quotient.mk p.coordinate (a.1,1)} else none
  have hgen : gramCoordinateSetoid W.val≤ Setoid.ker label := by
    apply Setoid.eqvGen_le
    intro a b hab
    cases hab with
    | mate x =>
      change label (gramFactorCoordinate (W.val.val x).1)=label (gramFactorCoordinate x.1)
      by_cases hx : x.1.1∈gramIntrinsicDirtyOriginalEdges p
      · have hy := (gramIntrinsicDirtyOriginalSlots_mate_mem_iff p W x).mpr hx
        simp only [label,gramFactorCoordinate,ite_eq_left hx,ite_eq_left hy]
        exact congrArg some (gramPureCore_dirty_mate_coordinate_pair p W hcoord hk hA x hx)
      · have hy : (W.val.val x).1.1∉gramIntrinsicDirtyOriginalEdges p :=
          fun hy => hx ((gramIntrinsicDirtyOriginalSlots_mate_mem_iff p W x).mp hy)
        simp only [label,gramFactorCoordinate,ite_eq_right hx,ite_eq_right hy]
  have hf : f∈gramIntrinsicDirtyOriginalEdges p :=
    (gramIntrinsicDirtyOriginalEdges_iff_dirty_class p f v).mpr (by
      rw [←hclass]
      exact (gramIntrinsicDirtyOriginalEdges_iff_dirty_class p e u).mp he)
  have hrel : (gramCoordinateSetoid W.val).r (e,u) (f,v) := by
    rw [hcoord]
    exact Quotient.exact hclass
  have hh := hgen hrel
  change label (e,u)=label (f,v) at hh
  simp only [label,ite_eq_left he,ite_eq_left hf] at hh
  exact Option.some.inj hh

private theorem edge_mem_support_of_pair_mem {k : ℕ} (p : GramWickPattern k)
    (e : Fin k) (C : Quotient p.coordinate)
    (h : C∈({Quotient.mk p.coordinate (e,0),Quotient.mk p.coordinate (e,1)} : Finset _)) :
    e∈coordinateEdgeSupport p C := by
  apply (mem_coordinateEdgeSupport_iff_exists p C e).mpr
  rcases Finset.mem_insert.mp h with h|h
  · exact ⟨0,h.symm⟩
  · exact ⟨1,(Finset.mem_singleton.mp h).symm⟩

theorem gramPureCore_dirty_edge_twins {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hcoord : gramCoordinateSetoid W.val=p.coordinate) (hk : 0 < k)
    (hA : gramIntrinsicCoreAttachments p=∅) (e : gramIntrinsicDirtyOriginalEdges p) :
    coordinateEdgeSupport p (Quotient.mk p.coordinate (e.val,0))=
      coordinateEdgeSupport p (Quotient.mk p.coordinate (e.val,1)) := by
  ext f
  constructor
  · intro hf
    obtain ⟨u,hu⟩ := (mem_coordinateEdgeSupport_iff_exists p _ f).mp hf
    have hpair := gramPureCore_dirty_shared_coordinate_pair p W hcoord hk hA e.val f 0 u e.property hu.symm
    exact edge_mem_support_of_pair_mem p f _ (hpair ▸
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  · intro hf
    obtain ⟨u,hu⟩ := (mem_coordinateEdgeSupport_iff_exists p _ f).mp hf
    have hpair := gramPureCore_dirty_shared_coordinate_pair p W hcoord hk hA e.val f 1 u e.property hu.symm
    exact edge_mem_support_of_pair_mem p f _ (hpair ▸ Finset.mem_insert_self _ _)

/-- GLOBAL dirty original edges vanish. No assumption that offcore blocks
are already clean, or that a graph cycle equals trace chronology, is used. -/
theorem gramPureCore_dirty_original_edges_eq_empty {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hcoord : gramCoordinateSetoid W.val=p.coordinate) (hk : 0 < k)
    (hA : gramIntrinsicCoreAttachments p=∅) : gramIntrinsicDirtyOriginalEdges p=∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  have hC := (gramIntrinsicDirtyOriginalEdges_iff_dirty_class p e 0).mp he
  have hpair : GramIntrinsicCleanBlock p
      {Quotient.mk p.coordinate (e,0),Quotient.mk p.coordinate (e,1)} :=
    (gramIntrinsicCleanBlock_pair_iff p W hcoord e).mpr
      ⟨gramPureCore_dirty_edge_twins p W hcoord hk hA ⟨e,he⟩,
        gramPureCore_dirty_class_degree_zero_or_two p W hcoord hk hA _ hC⟩
  exact (mem_gramIntrinsicDirtyCoordinateClasses p _).mp hC
    ((gramIntrinsicCleanCoordinateClass_at_edge_iff p e 0).mpr hpair)

theorem gramPureCore_dirty_coordinate_classes_eq_empty {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hcoord : gramCoordinateSetoid W.val=p.coordinate) (hk : 0 < k)
    (hA : gramIntrinsicCoreAttachments p=∅) : gramIntrinsicDirtyCoordinateClasses p=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro C hC
  induction C using Quotient.inductionOn with
  | h a =>
    have he := (gramIntrinsicDirtyOriginalEdges_iff_dirty_class p a.1 a.2).mpr hC
    rw [gramPureCore_dirty_original_edges_eq_empty p W hcoord hk hA] at he
    simp at he

theorem gramPureCore_clean_coordinate_classes_eq_univ {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hcoord : gramCoordinateSetoid W.val=p.coordinate) (hk : 0 < k)
    (hA : gramIntrinsicCoreAttachments p=∅) : gramIntrinsicCleanCoordinateClasses p=Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro C
  by_contra hn
  have hC := (mem_gramIntrinsicDirtyCoordinateClasses p C).mpr hn
  rw [gramPureCore_dirty_coordinate_classes_eq_empty p W hcoord hk hA] at hC
  simp at hC

theorem gramPureCore_covered_edges_eq_univ {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hcoord : gramCoordinateSetoid W.val=p.coordinate) (hk : 0 < k)
    (hA : gramIntrinsicCoreAttachments p=∅) : gramIntrinsicCoveredEdges p=Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro e
  by_contra hn
  have he : e∈gramIntrinsicDirtyOriginalEdges p :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hn⟩
  rw [gramPureCore_dirty_original_edges_eq_empty p W hcoord hk hA] at he
  simp at he

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `core_deficit` -/

section

/-! # The exact deficit of a nonempty attachment-free intrinsic core

The actual full graph has no dirty original edges or coordinate classes.
Any full spanning tree restricts to a tree on the core and all omitted
incidences remain there. The actual cycle has exactly one such omitted
incidence, so the original loop-corrected ledger gives deficit two.
This argument does not identify graph cycle order with trace chronology.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance pureDeficitQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance pureDeficitCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

/-- A nonempty attachment-free actual core leaves exactly one original
incidence outside any full spanning tree. All pendants are accounted for. -/
theorem gramPureCore_spanning_tree_extra_eq_one {k : ℕ} (p : GramWickPattern k)
    (hA : gramIntrinsicCoreAttachments p=∅) (v0 : GramIntrinsicCoreVertex p)
    (T : SimpleGraph (GramIntrinsicDamagedVertex p))
    (hT : T≤ gramIntrinsicDamagedGraph p) (htree : T.IsTree) :
    ((gramIntrinsicDamagedGraph p).edgeFinset\T.edgeFinset).card=1 := by
  classical
  let TC : SimpleGraph (GramIntrinsicCoreVertex p) := T.induce {v | GramIntrinsicBridgeCore p v}
  have hTC : TC≤ gramIntrinsicCoreGraph p := by
    intro a b hab
    exact hT hab
  have htreeC : TC.IsTree := gramIntrinsicCore_induced_spanning_tree p T hT htree v0
  have htc : TC.edgeFinset.card+1=Nat.card (GramIntrinsicCoreVertex p) := by
    simpa only [SimpleGraph.edgeFinset_card,←Nat.card_eq_fintype_card] using htreeC.card_edgeFinset
  have hgc : (gramIntrinsicCoreGraph p).edgeFinset.card=
      Nat.card (GramIntrinsicCoreVertex p) := by
    simpa only [SimpleGraph.edgeFinset_card,←Nat.card_eq_fintype_card] using
      gramIntrinsicCore_edge_card_eq_vertex_card_of_no_attachments p hA
  have hc := Finset.card_sdiff_add_card_eq_card (SimpleGraph.edgeFinset_mono hTC)
  simp only [SimpleGraph.edgeFinset_card,←Nat.card_eq_fintype_card] at htc hgc hc
  have he := gramIntrinsicCore_omitted_edges_card p T hT htree.connected
  have he' : ((gramIntrinsicDamagedGraph p).edgeFinset\T.edgeFinset).card=
      ((gramIntrinsicCoreGraph p).edgeFinset\TC.edgeFinset).card := by
    convert he using 1
    congr!
  omega

/-- The genuine nonempty pure core is an all-clean deficit-two case.
The assumptions concern the actual original pairing and generated
coordinate relation, never a supplied scheme or desired graph estimate. -/
theorem gramPureCore_dimensionDeficit_eq_two {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hcoord : gramCoordinateSetoid W.val=p.coordinate) (hk : 0 < k)
    (hA : gramIntrinsicCoreAttachments p=∅) (v0 : GramIntrinsicCoreVertex p) :
    gramDimensionDeficit p=2 := by
  classical
  obtain ⟨T,hT,htree⟩ := (gramIntrinsicDamagedGraph_connected p hk).exists_isTree_le
  have he := gramPureCore_spanning_tree_extra_eq_one p hA v0 T hT htree
  have hc := Finset.card_sdiff_add_card_eq_card (SimpleGraph.edgeFinset_mono hT)
  have ht : T.edgeFinset.card+1=Nat.card (GramIntrinsicDamagedVertex p) := by
    simpa only [←Nat.card_eq_fintype_card] using htree.card_edgeFinset
  have hg : (gramIntrinsicDamagedGraph p).edgeFinset.card=
      Nat.card (GramIntrinsicDamagedIncidence p) := by
    rw [SimpleGraph.edgeFinset_card,←Nat.card_eq_fintype_card]
    exact (Nat.card_congr (gramIntrinsicDamagedIncidenceEdgeEquiv p)).symm
  have hIV : Nat.card (GramIntrinsicDamagedIncidence p)=
      Nat.card (GramIntrinsicDamagedVertex p) := by omega
  have hdirty := gramPureCore_dirty_original_edges_eq_empty p W hcoord hk hA
  have hloop : gramIntrinsicDirtyLoopEdges p=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e _
    have hz : (gramIntrinsicDirtyOriginalEdges p).card=0 := by
      simpa only [Finset.card_empty] using congrArg Finset.card hdirty
    have hp : 0 < (gramIntrinsicDirtyOriginalEdges p).card :=
      Finset.card_pos.mpr ⟨e.val,e.property⟩
    omega
  have hC := gramPureCore_dirty_coordinate_classes_eq_empty p W hcoord hk hA
  have hledger := gramIntrinsicDamaged_loop_ledger p W
  rw [hIV,hloop,hC] at hledger
  simp only [Finset.card_empty] at hledger
  omega

end EllipsoidFitting.Graph.CompressedLiftGram

end
