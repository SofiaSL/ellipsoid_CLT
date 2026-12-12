import graph.offdiag.gram.intrinsic.cyclic_ports
import graph.offdiag.gram.bare.cycle_family_weight
import graph.offdiag.gram.cyclic.support_transport
import graph.offdiag.gram.core.attachment_marks
import graph.offdiag.gram.intrinsic.segment
import graph.offdiag.gram.bare.core

/-!
# Segment pivot geometry

This module collects the following parts, each in its own section:

- `core_source_ports`: Actual outgoing original ports of the intrinsic core
- `core_retraction`: Collapsing actual hanging components onto the intrinsic core
- `segment_pivot_geometry`: Actual internal sample/block incidences and their other neighbors
-/

/-! ## `core_source_ports` -/

section

/-! # Actual outgoing original ports of the intrinsic core

Only the source endpoint of an original trace edge is marked. A hanging
edge incident to a core sample is excluded unless its block is also in
the core. These literal ports retain their outgoing side under insertion.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable def gramIntrinsicCoreSourcePorts {k : ℕ} (p : GramWickPattern k) :
    Finset (Fin k) :=
  Finset.univ.filter (fun i =>
    GramIntrinsicBridgeCore p (.inl (Quotient.mk p.sample i)) ∧
      GramIntrinsicBridgeCore p (.inr (gramIntrinsicDamagedBlockOfEdge p i)))

theorem mem_gramIntrinsicCoreSourcePorts {k : ℕ} (p : GramWickPattern k) (i : Fin k) :
    i∈gramIntrinsicCoreSourcePorts p ↔
      GramIntrinsicBridgeCore p (.inl (Quotient.mk p.sample i)) ∧
        GramIntrinsicBridgeCore p (.inr (gramIntrinsicDamagedBlockOfEdge p i)) := by
  simp only [gramIntrinsicCoreSourcePorts,Finset.mem_filter,Finset.mem_univ,true_and]

/-- The marked port is the actual original source incidence, with both
endpoints in the core. No next-index change of its side is made. -/
theorem mem_gramIntrinsicCoreSourcePorts_iff_endpoint {k : ℕ}
    (p : GramWickPattern k) (i : Fin k) :
    i∈gramIntrinsicCoreSourcePorts p ↔
      ∃ u v : GramIntrinsicCoreVertex p,
        gramIntrinsicEndpointEdge p (i,0)=s(u.val,v.val) := by
  rw [mem_gramIntrinsicCoreSourcePorts]
  constructor
  · rintro ⟨hS,hB⟩
    exact ⟨⟨.inl (Quotient.mk p.sample i),hS⟩,
      ⟨.inr (gramIntrinsicDamagedBlockOfEdge p i),hB⟩,rfl⟩
  · rintro ⟨u,v,he⟩
    change s(Sum.inl (Quotient.mk p.sample i),
      Sum.inr (gramIntrinsicDamagedBlockOfEdge p i))=s(u.val,v.val) at he
    rcases Sym2.eq_iff.mp he with ⟨hS,hB⟩|⟨hS,hB⟩
    · exact ⟨hS.symm ▸ u.property,hB.symm ▸ v.property⟩
    · exact ⟨hS.symm ▸ v.property,hB.symm ▸ u.property⟩

theorem gramIntrinsicCoreSourcePorts_cyclic_mem {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p)
    (e : Equiv.Perm (Fin k)) (he : ∀ i,e (nextIndex i)=nextIndex (e i)) (i : Fin k) :
    i∈gramIntrinsicCoreSourcePorts (p.cyclicReindex e) ↔
      e i∈gramIntrinsicCoreSourcePorts p := by
  rw [mem_gramIntrinsicCoreSourcePorts,mem_gramIntrinsicCoreSourcePorts]
  have hS := gramIntrinsicBridgeCore_cyclic_iff p e he
    (.inl (Quotient.mk (p.cyclicReindex e).sample i))
  change GramIntrinsicBridgeCore (p.cyclicReindex e)
    (.inl (Quotient.mk (p.cyclicReindex e).sample i)) ↔
      GramIntrinsicBridgeCore p (.inl (Quotient.mk p.sample (e i))) at hS
  have hB := gramIntrinsicBridgeCore_cyclic_iff p e he
    (.inr (gramIntrinsicDamagedBlockOfEdge (p.cyclicReindex e) i))
  change GramIntrinsicBridgeCore (p.cyclicReindex e)
    (.inr (gramIntrinsicDamagedBlockOfEdge (p.cyclicReindex e) i)) ↔
      GramIntrinsicBridgeCore p (.inr (gramIntrinsicDamagedBlockCyclicEquiv p e he
        (gramIntrinsicDamagedBlockOfEdge (p.cyclicReindex e) i))) at hB
  rw [gramIntrinsicDamagedBlockOfEdge_cyclic p W e he i] at hB
  exact and_congr hS hB

theorem gramIntrinsicCoreSourcePorts_rotate {k : ℕ} [NeZero k]
    (A : GramMinimalConfiguration k) (s : Fin k) :
    s∈gramIntrinsicCoreSourcePorts A.1 ↔
      (0 : Fin k)∈gramIntrinsicCoreSourcePorts (gramMinimalRotate s A).1 := by
  change s∈gramIntrinsicCoreSourcePorts A.1 ↔
    (0 : Fin k)∈gramIntrinsicCoreSourcePorts (A.1.cyclicReindex (finCycle s))
  have hh := gramIntrinsicCoreSourcePorts_cyclic_mem A.1 A.2.val
    (finCycle s) (finCycle_nextIndex s) (0 : Fin k)
  simpa only [finCycle_apply,zero_add] using hh.symm

theorem gramIntrinsicCoreSourcePorts_eq_univ {k : ℕ} (p : GramWickPattern k)
    (hfull : ∀ v : GramIntrinsicDamagedVertex p,GramIntrinsicBridgeCore p v) :
    gramIntrinsicCoreSourcePorts p=Finset.univ := by
  ext i
  simp only [mem_gramIntrinsicCoreSourcePorts,Finset.mem_univ,iff_true]
  exact ⟨hfull _,hfull _⟩

theorem gramBareCycle_coreSourcePorts_card (ell : ℕ) (C : GramBareCycleConfiguration ell) :
    (gramIntrinsicCoreSourcePorts C.val.1).card=2*ell := by
  rw [gramIntrinsicCoreSourcePorts_eq_univ C.val.1 C.property.1]
  simp only [Finset.card_univ,Fintype.card_fin]
  omega

/-- Exact cyclic double counting on original configurations, including
periodic configurations with nontrivial stabilizers. -/
theorem gram_actual_core_source_port_root_count {k : ℕ} [NeZero k] (d m : ℕ) :
    (∑ A : GramMinimalConfiguration k,
      (gramIntrinsicCoreSourcePorts A.1).card*gramMinimalColorWeight A d m)=
      (k : ℝ)*∑ A : GramMinimalConfiguration k,
        if (0 : Fin k)∈gramIntrinsicCoreSourcePorts A.1
        then gramMinimalColorWeight A d m else 0 :=
  gram_actual_cyclic_weighted_root_count
    (fun A => gramIntrinsicCoreSourcePorts A.1) gramIntrinsicCoreSourcePorts_rotate d m

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `core_retraction` -/

section

/-! # Collapsing actual hanging components onto the intrinsic core

Connectedness supplies a first core hit from every offcore vertex. The
literal bridge confinement makes that attachment unique. Thus the map is
an actual retraction and every original adjacency either collapses or is
an original core incidence. No phase or contour is supplied as a premise.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

 def GramIntrinsicOffcoreAttachment {k : ℕ} (p : GramWickPattern k)
    (z : GramIntrinsicDamagedVertex p) (c : GramIntrinsicCoreVertex p) : Prop :=
  ∃ y : GramIntrinsicDamagedVertex p,¬GramIntrinsicBridgeCore p y ∧
    (gramIntrinsicOffcoreGraph p).Reachable z y ∧ (gramIntrinsicDamagedGraph p).Adj y c.val

private theorem intrinsic_walk_first_core_hit {k : ℕ} (p : GramWickPattern k)
    {u v : GramIntrinsicDamagedVertex p} (w : (gramIntrinsicDamagedGraph p).Walk u v)
    (hu : ¬GramIntrinsicBridgeCore p u) (hv : GramIntrinsicBridgeCore p v) :
    ∃ c : GramIntrinsicCoreVertex p,GramIntrinsicOffcoreAttachment p u c := by
  revert hu hv
  induction w with
  | nil => intro hu hv;exact False.elim (hu hv)
  | @cons u y v huy w ih =>
    intro hu hv
    by_cases hy : GramIntrinsicBridgeCore p y
    · exact ⟨⟨y,hy⟩,u,hu,SimpleGraph.Reachable.refl u,huy⟩
    · obtain ⟨c,z,hz,hyz,hzc⟩ := ih hy hv
      have hstep : (gramIntrinsicOffcoreGraph p).Adj u y := ⟨huy,hu,hy⟩
      exact ⟨c,z,hz,hstep.reachable.trans hyz,hzc⟩

 theorem gramIntrinsicOffcoreAttachment_exists {k : ℕ} (p : GramWickPattern k)
    (hk : 0< k) (v0 : GramIntrinsicCoreVertex p) (z : GramIntrinsicDamagedVertex p)
    (hz : ¬GramIntrinsicBridgeCore p z) :
    ∃ c : GramIntrinsicCoreVertex p,GramIntrinsicOffcoreAttachment p z c := by
  obtain ⟨w⟩ := (gramIntrinsicDamagedGraph_connected p hk) z v0.val
  exact intrinsic_walk_first_core_hit p w hz v0.property

 theorem gramIntrinsicOffcoreAttachment_unique {k : ℕ} (p : GramWickPattern k)
    (hk : 0< k) (z : GramIntrinsicDamagedVertex p) (c d : GramIntrinsicCoreVertex p)
    (hc : GramIntrinsicOffcoreAttachment p z c)
    (hd : GramIntrinsicOffcoreAttachment p z d) : c=d := by
  obtain ⟨y,hy,hzy,hyc⟩ := hc
  obtain ⟨t,ht,hzt,htd⟩ := hd
  apply Subtype.ext
  exact (gramIntrinsicOffcore_component_core_neighbor_unique p hk c.val y t d.val
    c.property hy hyc.symm (hzy.symm.trans hzt) htd d.property).symm

noncomputable def gramIntrinsicCoreRetraction {k : ℕ} (p : GramWickPattern k)
    (hk : 0< k) (v0 : GramIntrinsicCoreVertex p) (v : GramIntrinsicDamagedVertex p) :
    GramIntrinsicCoreVertex p :=
  if hv : GramIntrinsicBridgeCore p v then ⟨v,hv⟩
  else Classical.choose (gramIntrinsicOffcoreAttachment_exists p hk v0 v hv)

 theorem gramIntrinsicCoreRetraction_of_core {k : ℕ} (p : GramWickPattern k)
    (hk : 0< k) (v0 : GramIntrinsicCoreVertex p) (v : GramIntrinsicDamagedVertex p)
    (hv : GramIntrinsicBridgeCore p v) : (gramIntrinsicCoreRetraction p hk v0 v).val=v := by
  simp only [gramIntrinsicCoreRetraction,dite_eq_left hv]

 theorem gramIntrinsicCoreRetraction_offcore_spec {k : ℕ} (p : GramWickPattern k)
    (hk : 0< k) (v0 : GramIntrinsicCoreVertex p) (v : GramIntrinsicDamagedVertex p)
    (hv : ¬GramIntrinsicBridgeCore p v) :
    GramIntrinsicOffcoreAttachment p v (gramIntrinsicCoreRetraction p hk v0 v) := by
  rw [gramIntrinsicCoreRetraction,dite_eq_right hv]
  exact Classical.choose_spec (gramIntrinsicOffcoreAttachment_exists p hk v0 v hv)

/-- A physical edge with an offcore endpoint makes no movement after
collapsing the actual pendant component. -/
 theorem gramIntrinsicCoreRetraction_eq_of_offcore_adj {k : ℕ} (p : GramWickPattern k)
    (hk : 0< k) (v0 : GramIntrinsicCoreVertex p) (u v : GramIntrinsicDamagedVertex p)
    (hu : ¬GramIntrinsicBridgeCore p u) (huv : (gramIntrinsicDamagedGraph p).Adj u v) :
    gramIntrinsicCoreRetraction p hk v0 u=gramIntrinsicCoreRetraction p hk v0 v := by
  have hc := gramIntrinsicCoreRetraction_offcore_spec p hk v0 u hu
  apply gramIntrinsicOffcoreAttachment_unique p hk u _ _ hc
  by_cases hv : GramIntrinsicBridgeCore p v
  · refine ⟨u,hu,SimpleGraph.Reachable.refl u,?_⟩
    rw [gramIntrinsicCoreRetraction_of_core p hk v0 v hv]
    exact huv
  · obtain ⟨y,hy,hvy,hyc⟩ := gramIntrinsicCoreRetraction_offcore_spec p hk v0 v hv
    have hstep : (gramIntrinsicOffcoreGraph p).Adj u v := ⟨huv,hu,hv⟩
    exact ⟨y,hy,hstep.reachable.trans hvy,hyc⟩

 theorem gramIntrinsicCoreRetraction_eq_of_not_both_core {k : ℕ} (p : GramWickPattern k)
    (hk : 0< k) (v0 : GramIntrinsicCoreVertex p) (u v : GramIntrinsicDamagedVertex p)
    (huv : (gramIntrinsicDamagedGraph p).Adj u v)
    (hnot : ¬(GramIntrinsicBridgeCore p u ∧ GramIntrinsicBridgeCore p v)) :
    gramIntrinsicCoreRetraction p hk v0 u=gramIntrinsicCoreRetraction p hk v0 v := by
  by_cases hu : GramIntrinsicBridgeCore p u
  · have hv : ¬GramIntrinsicBridgeCore p v := fun hv => hnot ⟨hu,hv⟩
    exact (gramIntrinsicCoreRetraction_eq_of_offcore_adj p hk v0 v u hv huv.symm).symm
  · exact gramIntrinsicCoreRetraction_eq_of_offcore_adj p hk v0 u v hu huv

 theorem gramIntrinsicCoreRetraction_source_eq_of_not_source {k : ℕ}
    (p : GramWickPattern k) (hk : 0< k) (v0 : GramIntrinsicCoreVertex p) (e : Fin k)
    (he : e∉gramIntrinsicCoreSourcePorts p) :
    gramIntrinsicCoreRetraction p hk v0 (.inl (Quotient.mk p.sample e))=
      gramIntrinsicCoreRetraction p hk v0 (.inr (gramIntrinsicDamagedBlockOfEdge p e)) := by
  have hadj : (gramIntrinsicDamagedGraph p).Adj (.inl (Quotient.mk p.sample e))
      (.inr (gramIntrinsicDamagedBlockOfEdge p e)) :=
    (mem_gramActiveSamples p _ _).mpr
      (gramSampleDegree_source_pos p _ e (gramIntrinsicDamagedBlockOfEdge_mem p e))
  exact gramIntrinsicCoreRetraction_eq_of_not_both_core p hk v0 _ _ hadj
    (fun h => he ((mem_gramIntrinsicCoreSourcePorts p e).mpr h))

/-- The only nonconstant target transition is an actual core block to an
actual core sample. This is the precise input to the B/S gap phase proof. -/
 theorem gramIntrinsicCoreRetraction_target_step {k : ℕ}
    (p : GramWickPattern k) (hk : 0< k) (v0 : GramIntrinsicCoreVertex p) (e : Fin k) :
    (gramIntrinsicCoreRetraction p hk v0 (.inr (gramIntrinsicDamagedBlockOfEdge p e))).val=
      (gramIntrinsicCoreRetraction p hk v0 (.inl (Quotient.mk p.sample (nextIndex e)))).val ∨
    ((gramIntrinsicCoreRetraction p hk v0 (.inr (gramIntrinsicDamagedBlockOfEdge p e))).val=
        .inr (gramIntrinsicDamagedBlockOfEdge p e) ∧
      (gramIntrinsicCoreRetraction p hk v0 (.inl (Quotient.mk p.sample (nextIndex e)))).val=
        .inl (Quotient.mk p.sample (nextIndex e))) := by
  by_cases hboth : GramIntrinsicBridgeCore p (.inr (gramIntrinsicDamagedBlockOfEdge p e)) ∧
      GramIntrinsicBridgeCore p (.inl (Quotient.mk p.sample (nextIndex e)))
  · exact Or.inr ⟨gramIntrinsicCoreRetraction_of_core p hk v0 _ hboth.1,
      gramIntrinsicCoreRetraction_of_core p hk v0 _ hboth.2⟩
  · have hforward : (gramIntrinsicDamagedGraph p).Adj (.inl (Quotient.mk p.sample (nextIndex e)))
        (.inr (gramIntrinsicDamagedBlockOfEdge p e)) :=
      (mem_gramActiveSamples p _ _).mpr
        (gramSampleDegree_target_pos p _ e (gramIntrinsicDamagedBlockOfEdge_mem p e))
    have hadj := hforward.symm
    exact Or.inl (congrArg Subtype.val
      (gramIntrinsicCoreRetraction_eq_of_not_both_core p hk v0 _ _ hadj hboth))

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `segment_pivot_geometry` -/

section

/-! # Actual internal sample/block incidences and their other neighbors

These are constructions in the original marked core. Full degree two is
transported from a genuine all-core hypothesis, rather than inferred from
core degree at a graph with hanging branches.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance pivotGeometryQuotientFintype
    {Y : Type*} [Finite Y] (r : Setoid Y) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance pivotGeometryCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

structure GramInternalBlockSampleDart {k : ℕ} (p : GramWickPattern k)
    (C : GramIntrinsicCoreSegmentClass p) where
  dart : GramIntrinsicCoreDart p
  block : GramIntrinsicDamagedBlock p
  sample : Quotient p.sample
  source : dart.fst.val=Sum.inr block
  target : dart.snd.val=Sum.inl sample
  component : Quotient.mk (gramIntrinsicCoreDartGraph p).reachableSetoid dart=C
  source_unmarked : dart.fst∉gramIntrinsicCoreAttachments p
  target_unmarked : dart.snd∉gramIntrinsicCoreAttachments p

/-- Actual incidence bipartiteness orients the internal original edge.
Reversal preserves its true component by the checked literal dart graph. -/
theorem exists_gramInternalBlockSampleDart {k : ℕ} (p : GramWickPattern k)
    (hk : 0 < k) (hA : (gramIntrinsicCoreAttachments p).Nonempty)
    (C : GramIntrinsicCoreSegmentClass p)
    (hlong : 2 < Nat.card (GramIntrinsicSegmentPhysicalEdge p C)) :
    Nonempty (GramInternalBlockSampleDart p C) := by
  obtain ⟨d,hd,hs,ht⟩ := gramIntrinsicSegment_exists_internal_dart p hk hA C hlong
  have ha := d.adj
  change (gramIntrinsicDamagedGraph p).Adj d.fst.val d.snd.val at ha
  rcases hu : d.fst.val with S|b
  · rcases hv : d.snd.val with T|c
    · rw [hu,hv] at ha
      exact False.elim ha
    · exact ⟨⟨d.symm,c,S,hv,hu,
        (gramIntrinsicCoreDart_class_symm p d).trans hd,ht,hs⟩⟩
  · rcases hv : d.snd.val with T|c
    · exact ⟨⟨d,b,T,hu,hv,hd,hs,ht⟩⟩
    · rw [hu,hv] at ha
      exact False.elim ha

/-- The other neighbor is selected from the actual two-element
neighborhood. No local neighbor-cover data are supplied. -/
theorem gramIntrinsicCore_other_neighbor {k : ℕ} (p : GramWickPattern k)
    (v x : GramIntrinsicCoreVertex p) (hv : v∉gramIntrinsicCoreAttachments p) :
    ∃u : GramIntrinsicCoreVertex p,(gramIntrinsicCoreGraph p).Adj v u ∧ u≠x := by
  have hd := gramIntrinsicCore_degree_two_of_not_attachment p v hv
  have hc : 1 < ((gramIntrinsicCoreGraph p).neighborFinset v).card := by
    change 1 < (gramIntrinsicCoreGraph p).degree v
    omega
  obtain ⟨u,hu,hne⟩ := Finset.exists_mem_ne hc x
  exact ⟨u,(SimpleGraph.mem_neighborFinset (G := gramIntrinsicCoreGraph p) v u).mp hu,hne⟩

/-- Both physical endpoints are retained in a real all-core word, so the
full original graph has the same degree as the induced core. -/
theorem gramAllCore_unmarked_full_degree {k : ℕ} (p : GramWickPattern k)
    (hfull : ∀v : GramIntrinsicDamagedVertex p,GramIntrinsicBridgeCore p v)
    (v : GramIntrinsicCoreVertex p) (hv : v∉gramIntrinsicCoreAttachments p) :
    (gramIntrinsicDamagedGraph p).degree v.val=2 := by
  have he := (gramBareCoreGraphIso p hfull).degree_eq v
  exact he.trans (gramIntrinsicCore_degree_two_of_not_attachment p v hv)

end EllipsoidFitting.Graph.CompressedLiftGram

end
