import graph.offdiag.gram.intrinsic.cyclic_ports
import graph.offdiag.gram.cyclic.support_transport
import graph.offdiag.gram.intrinsic.tagged_core_ports
import graph.offdiag.gram.intrinsic.bridge_core
import graph.offdiag.gram.zero.deficit_minimal

/-!
# Zero deficit tree

This module collects the following parts, each in its own section:

- `port_root_count`: Actual intrinsic tagged ports satisfy weighted cyclic root counting
- `tagged_ports_nonempty`: Actual nonempty attachments have nonempty tagged original ports
- `zero_deficit_tree`: The actual intrinsic incidence network of a leading word is a tree
-/

/-! ## `port_root_count` -/

section

/-! # Actual intrinsic tagged ports satisfy weighted cyclic root counting

Several tags can project to one original edge position. The exact count
retains every tag and includes periodic original Wick configurations.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable def gramIntrinsicCorePortMultiplicity {k : ℕ} (p : GramWickPattern k)
    (i : Fin k) : ℕ :=
  Nat.card {z : GramIntrinsicTaggedCorePort p // (gramIntrinsicTaggedCorePort_original z).1=i}

theorem gramIntrinsicCorePortMultiplicity_sum {k : ℕ} (p : GramWickPattern k) :
    (∑ i : Fin k,gramIntrinsicCorePortMultiplicity p i)=
      Nat.card (GramIntrinsicTaggedCorePort p) := by
  symm
  rw [←Nat.card_congr (Equiv.sigmaFiberEquiv
    (fun z : GramIntrinsicTaggedCorePort p => (gramIntrinsicTaggedCorePort_original z).1)),
    Nat.card_sigma]
  rfl

noncomputable def gramIntrinsicCorePortPositionCyclicEquiv {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (e : Equiv.Perm (Fin k))
    (he : ∀ i,e (nextIndex i)=nextIndex (e i)) (i : Fin k) :
    {z : GramIntrinsicTaggedCorePort (p.cyclicReindex e) //
      (gramIntrinsicTaggedCorePort_original z).1=i} ≃
      {z : GramIntrinsicTaggedCorePort p // (gramIntrinsicTaggedCorePort_original z).1=e i} :=
  Equiv.subtypeEquiv (gramIntrinsicTaggedCorePortCyclicEquiv p W e he) (fun z => by
    rw [gramIntrinsicTaggedCorePortCyclicEquiv_original]
    change (gramIntrinsicTaggedCorePort_original z).1=i ↔
      e (gramIntrinsicTaggedCorePort_original z).1=e i
    exact e.injective.eq_iff.symm)

theorem gramIntrinsicCorePortMultiplicity_cyclic {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (e : Equiv.Perm (Fin k))
    (he : ∀ i,e (nextIndex i)=nextIndex (e i)) (i : Fin k) :
    gramIntrinsicCorePortMultiplicity (p.cyclicReindex e) i=
      gramIntrinsicCorePortMultiplicity p (e i) :=
  Nat.card_congr (gramIntrinsicCorePortPositionCyclicEquiv p W e he i)

theorem gramIntrinsicCorePortMultiplicity_rotate {k : ℕ} [NeZero k]
    (A : GramMinimalConfiguration k) (s : Fin k) :
    gramIntrinsicCorePortMultiplicity A.1 s=
      gramIntrinsicCorePortMultiplicity (gramMinimalRotate s A).1 0 := by
  change gramIntrinsicCorePortMultiplicity A.1 s=
    gramIntrinsicCorePortMultiplicity (A.1.cyclicReindex (finCycle s)) (0 : Fin k)
  have hh := gramIntrinsicCorePortMultiplicity_cyclic A.1 A.2.val
    (finCycle s) (finCycle_nextIndex s) (0 : Fin k)
  simpa only [finCycle_apply,zero_add] using hh.symm

/-- A direct identity on the actual original configurations. Its root
factor is the number of tagged ports, not the number of marked positions. -/
theorem gram_actual_intrinsic_tagged_port_root_count {k : ℕ} [NeZero k] (d m : ℕ) :
    (∑ A : GramMinimalConfiguration k,
      (Nat.card (GramIntrinsicTaggedCorePort A.1) : ℝ)*gramMinimalColorWeight A d m)=
      (k : ℝ)*∑ A : GramMinimalConfiguration k,
        (gramIntrinsicCorePortMultiplicity A.1 0 : ℝ)*gramMinimalColorWeight A d m := by
  have hh := gram_actual_cyclic_port_root_count (k := k)
    (fun (A : GramMinimalConfiguration k) (i : Fin k) => gramIntrinsicCorePortMultiplicity A.1 i)
    (fun A s => gramIntrinsicCorePortMultiplicity_rotate A s) d m
  simpa only [gramIntrinsicCorePortMultiplicity_sum] using hh

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `tagged_ports_nonempty` -/

section

/-! # Actual nonempty attachments have nonempty tagged original ports

The witness is an original Fin k × Fin 2 endpoint on an actual retained
core incidence, tagged by its actual attachment. No positivity of an
abstract port budget or artificial root mark is assumed. The checked
56 delta cardinal bound and the tagged-port type are unchanged.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance nonemptyTaggedPortQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance nonemptyTaggedPortCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

/-- Every actual retained core incidence has an original endpoint port;
active-sample degree is the exact cardinal of that literal fiber. -/
theorem gramIntrinsicCorePortFiber_nonempty {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (u v : GramIntrinsicCoreVertex p)
    (huv : (gramIntrinsicCoreGraph p).Adj u v) :
    (gramIntrinsicCorePortFiber p u v).Nonempty := by
  classical
  have hG : s(u.val,v.val)∈(gramIntrinsicDamagedGraph p).edgeSet := huv
  let i := (gramIntrinsicDamagedIncidenceEdgeEquiv p).symm ⟨s(u.val,v.val),hG⟩
  have hi := congrArg Subtype.val
    ((gramIntrinsicDamagedIncidenceEdgeEquiv p).apply_symm_apply ⟨s(u.val,v.val),hG⟩)
  change s(Sum.inl i.2.val,Sum.inr i.1)=s(u.val,v.val) at hi
  have hpos : 0 < (Finset.univ.filter (fun a : GramSampleEndpoint k =>
      a.1∈gramIntrinsicDamagedBlockEdges p i.1 ∧ gramSampleEndpointClass p a=i.2.val)).card := by
    rw [gramSampleEndpointFiber_card]
    exact (mem_gramActiveSamples p _ _).mp i.2.property
  obtain ⟨a,ha⟩ := Finset.card_pos.mp hpos
  have he : gramIntrinsicEndpointEdge p a=s(u.val,v.val) :=
    ((gramIntrinsicEndpointEdge_eq_iff p W a i).mpr (Finset.mem_filter.mp ha).2).trans hi
  exact ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩⟩

/-- This nonempty witness retains an attachment even when several tags
project to the same original endpoint on a zero-length corner. -/
theorem gramIntrinsicTaggedCorePort_nonempty {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hcoord : gramCoordinateSetoid W.val=p.coordinate) (hk : 0 < k)
    (hA : (gramIntrinsicCoreAttachments p).Nonempty) :
    Nonempty (GramIntrinsicTaggedCorePort p) := by
  classical
  obtain ⟨u,hu⟩ := hA
  have hpos := gramIntrinsicCoreGraph_degree_pos p W hcoord hk u
  have hn : ((gramIntrinsicCoreGraph p).neighborFinset u).Nonempty :=
    Finset.card_pos.mp hpos
  obtain ⟨v,hv⟩ := hn
  have hadj : (gramIntrinsicCoreGraph p).Adj u v := by
    simpa only [SimpleGraph.mem_neighborFinset] using hv
  obtain ⟨a,ha⟩ := gramIntrinsicCorePortFiber_nonempty p W u v hadj
  have hAt : a∈gramIntrinsicCoreAttachmentPortsAt p u :=
    Finset.mem_biUnion.mpr ⟨v,hv,ha⟩
  exact ⟨⟨⟨u,hu⟩,⟨a,hAt⟩⟩⟩

theorem gramIntrinsicTaggedCorePort_nonempty_iff {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hcoord : gramCoordinateSetoid W.val=p.coordinate) (hk : 0 < k) :
    Nonempty (GramIntrinsicTaggedCorePort p) ↔ (gramIntrinsicCoreAttachments p).Nonempty := by
  constructor
  · rintro ⟨z⟩
    exact ⟨z.1.val,z.1.property⟩
  · exact gramIntrinsicTaggedCorePort_nonempty p W hcoord hk

theorem gramIntrinsicTaggedCorePort_card_pos {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hcoord : gramCoordinateSetoid W.val=p.coordinate) (hk : 0 < k)
    (hA : (gramIntrinsicCoreAttachments p).Nonempty) :
    0 < Nat.card (GramIntrinsicTaggedCorePort p) := by
  let : Nonempty (GramIntrinsicTaggedCorePort p) :=
    gramIntrinsicTaggedCorePort_nonempty p W hcoord hk hA
  exact Nat.card_pos

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `zero_deficit_tree` -/

section

/-! # The actual intrinsic incidence network of a leading word is a tree

A genuine spanning tree omits no original incidence when the actual
weighted deficit is zero. The generated-coordinate condition needed by
the ledger follows from the proved minimality of every leading matching.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance intrinsicZeroTreeQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

theorem gramIntrinsicDamagedGraph_isTree_of_zero_deficit {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0 < k)
    (hδ : gramDimensionDeficit p=0) : (gramIntrinsicDamagedGraph p).IsTree := by
  classical
  have hmin := gramMinimalPattern_eq_of_zero_deficit p W hk hδ
  have hcoord : gramCoordinateSetoid W.val=p.coordinate :=
    congrArg GramWickPattern.coordinate hmin
  obtain ⟨T,hTG,hT⟩ := (gramIntrinsicDamagedGraph_connected p hk).exists_isTree_le
  have hb := gramIntrinsicDamaged_tree_extra_add_loops_le p W hcoord hk T hTG hT
  rw [hδ] at hb
  simp only [Int.toNat_zero,mul_zero] at hb
  have hzOld := Nat.eq_zero_of_le_zero ((Nat.le_add_right _ _).trans hb)
  have hz : ((gramIntrinsicDamagedGraph p).edgeFinset\T.edgeFinset).card=0 := by
    convert hzOld using 1
    congr 1
    ext e
    simp only [Finset.mem_sdiff,SimpleGraph.mem_edgeFinset]
  have hsub : (gramIntrinsicDamagedGraph p).edgeFinset⊆T.edgeFinset :=
    Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hz)
  have hGT : gramIntrinsicDamagedGraph p≤ T := by
    intro x y h
    have he : s(x,y)∈(gramIntrinsicDamagedGraph p).edgeFinset :=
      (SimpleGraph.mem_edgeFinset (G := gramIntrinsicDamagedGraph p)).mpr
        (show s(x,y)∈(gramIntrinsicDamagedGraph p).edgeSet from h)
    exact (show s(x,y)∈T.edgeSet from (SimpleGraph.mem_edgeFinset (G := T)).mp (hsub he))
  have heq : gramIntrinsicDamagedGraph p=T := le_antisymm hGT hTG
  rw [heq]
  exact hT

end EllipsoidFitting.Graph.CompressedLiftGram

end
