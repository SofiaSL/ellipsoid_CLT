import graph.offdiag.gram.intrinsic.tagged_core_ports
import graph.offdiag.gram.pure.core
import graph.offdiag.gram.clean.sample_leaf_singleton
import graph.offdiag.gram.intrinsic.far_interval_edges
import Mathlib.Algebra.Ring.Periodic
import graph.anchored_walk_discovery_forest
import graph.offdiag.gram.clean.pair_mates

/-!
# Core

This module collects the following parts, each in its own section:

- `core_fibers`: Actual original fibers of a bare attachment-free core
- `core_nonbacktracking`: Literal full-trace turns in a bare actual pure core
- `core_cardinalities`: Exact original bare-core cardinalities
- `core_trace_sequence`: The original Gram trace as a literal infinite cyclic sequence
- `core_period`: Actual original bare trace follows its covering cycle
- `core_antipodal_mates`: The actual raw mates at antipodal original bare-cycle edges
-/

/-! ## `core_fibers` -/

section

/-! # Actual original fibers of a bare attachment-free core

The explicit full-core premise is essential: arbitrary attachment-free
cores may still have hanging original branches. Here every full graph
vertex is retained, so degree two really holds in the FULL graph. Whole
clean-block supports and original sample-position fibers then both have
cardinality two, before any cycle-period representation is asserted.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance bareFiberQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance bareFiberCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

noncomputable def gramBareCoreGraphIso {k : ℕ} (p : GramWickPattern k)
    (hfull : ∀ v : GramIntrinsicDamagedVertex p,GramIntrinsicBridgeCore p v) :
    gramIntrinsicCoreGraph p≃g gramIntrinsicDamagedGraph p where
  toEquiv := {
    toFun := Subtype.val
    invFun := fun v => ⟨v,hfull v⟩
    left_inv := fun v => by cases v;rfl
    right_inv := fun _ => rfl }
  map_rel_iff' := by intro u v;rfl

theorem gramBareCore_full_degree_two {k : ℕ} (p : GramWickPattern k)
    (hfull : ∀ v : GramIntrinsicDamagedVertex p,GramIntrinsicBridgeCore p v)
    (hA : gramIntrinsicCoreAttachments p=∅) (v : GramIntrinsicDamagedVertex p) :
    (gramIntrinsicDamagedGraph p).degree v=2 := by
  let u : GramIntrinsicCoreVertex p := ⟨v,hfull v⟩
  have he := (gramBareCoreGraphIso p hfull).degree_eq u
  change (gramIntrinsicDamagedGraph p).degree v=(gramIntrinsicCoreGraph p).degree u at he
  exact he.trans (gramIntrinsicCore_degree_two_of_no_attachments p hA u)

/-- The whole original support of each actual intrinsic clean block has
exactly two original edges. No chronological order has been substituted. -/
theorem gramBareCore_clean_block_support_card_two {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p)
    (hfull : ∀ v : GramIntrinsicDamagedVertex p,GramIntrinsicBridgeCore p v)
    (hA : gramIntrinsicCoreAttachments p=∅) (B : GramIntrinsicCleanBlocks p) :
    (gramIntrinsicCleanBlockEdges p B).card=2 := by
  have hd := gramBareCore_full_degree_two p hfull hA (Sum.inr (Sum.inl B))
  rw [gramIntrinsic_block_degree] at hd
  change (gramActiveSamples p (gramIntrinsicCleanBlockEdges p B)).card=2 at hd
  exact (gramIntrinsicCleanBlock_active_card p W B).symm.trans hd

/-- All actual blocks are clean in this case; the proof is the checked
original-mate generated-pair argument, rather than a supplied clean premise. -/
theorem gramBareCore_block_clean {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hcoord : gramCoordinateSetoid W.val=p.coordinate) (hk : 0 < k)
    (hA : gramIntrinsicCoreAttachments p=∅) (b : GramIntrinsicDamagedBlock p) :
    ∃ B : GramIntrinsicCleanBlocks p,b=Sum.inl B := by
  cases b with
  | inl B => exact ⟨B,rfl⟩
  | inr e =>
    have hz : (gramIntrinsicDirtyOriginalEdges p).card=0 := by
      simpa only [Finset.card_empty] using congrArg Finset.card
        (gramPureCore_dirty_original_edges_eq_empty p W hcoord hk hA)
    have hp : 0 < (gramIntrinsicDirtyOriginalEdges p).card :=
      Finset.card_pos.mpr ⟨e.val,e.property⟩
    exact False.elim (by omega)

theorem gramBareCore_block_sample_degree {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hcoord : gramCoordinateSetoid W.val=p.coordinate) (hk : 0 < k)
    (hA : gramIntrinsicCoreAttachments p=∅) (S : Quotient p.sample)
    (b : GramIntrinsicDamagedBlock p) :
    gramSampleDegree p (gramIntrinsicDamagedBlockEdges p b) S=
      if b∈gramIntrinsicSampleNeighborBlocks p S then 2 else 0 := by
  obtain ⟨B,rfl⟩ := gramBareCore_block_clean p W hcoord hk hA b
  have hmem : (Sum.inl B : GramIntrinsicDamagedBlock p)∈gramIntrinsicSampleNeighborBlocks p S ↔
      S∈gramIntrinsicDamagedBlockSamples p (Sum.inl B) := by
    simp only [gramIntrinsicSampleNeighborBlocks,Finset.mem_filter,Finset.mem_univ,true_and]
  simp only [hmem]
  change gramSampleDegree p (gramIntrinsicCleanBlockEdges p B) S=
    if S∈gramActiveSamples p (gramIntrinsicCleanBlockEdges p B) then 2 else 0
  have hd := gramIntrinsicCleanBlockEdges_degree_zero_or_two p B S
  by_cases hm : S∈gramActiveSamples p (gramIntrinsicCleanBlockEdges p B)
  · rw [ite_eq_left hm]
    have hp := (mem_gramActiveSamples p _ _).mp hm
    omega
  · rw [ite_eq_right hm]
    have hz : gramSampleDegree p (gramIntrinsicCleanBlockEdges p B) S=0 := by
      by_contra hz
      exact hm ((mem_gramActiveSamples p _ _).mpr (by omega))
    exact hz

/-- Exact original endpoint accounting at an actual sample. -/
theorem gramBareCore_sample_endpoint_degree {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hcoord : gramCoordinateSetoid W.val=p.coordinate) (hk : 0 < k)
    (hfull : ∀ v : GramIntrinsicDamagedVertex p,GramIntrinsicBridgeCore p v)
    (hA : gramIntrinsicCoreAttachments p=∅) (S : Quotient p.sample) :
    gramSampleDegree p Finset.univ S=4 := by
  have hsum : (∑ b : GramIntrinsicDamagedBlock p,
      gramSampleDegree p (gramIntrinsicDamagedBlockEdges p b) S)=
        2*(gramIntrinsicSampleNeighborBlocks p S).card := by
    simp_rw [gramBareCore_block_sample_degree p W hcoord hk hA S]
    rw [←Finset.sum_filter]
    simp [Nat.mul_comm]
  have hpart := sum_gramIntrinsicBlock_sample_degree p W S
  have hn := gramBareCore_full_degree_two p hfull hA (Sum.inl S)
  rw [gramIntrinsic_sample_degree] at hn
  omega

/-- Every actual sample quotient class has exactly TWO original cyclic
positions in the bare case. Multiplicities and loop endpoints were kept. -/
theorem gramBareCore_sample_positions_card_two {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hcoord : gramCoordinateSetoid W.val=p.coordinate) (hk : 0 < k)
    (hfull : ∀ v : GramIntrinsicDamagedVertex p,GramIntrinsicBridgeCore p v)
    (hA : gramIntrinsicCoreAttachments p=∅) (S : Quotient p.sample) :
    (gramSamplePositions p S).card=2 := by
  have hd := gramBareCore_sample_endpoint_degree p W hcoord hk hfull hA S
  have hp := gramSampleDegree_univ_eq_twice_positions p S
  omega

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `core_nonbacktracking` -/

section

/-! # Literal full-trace turns in a bare actual pure core

A block-side backtrack is a sample loop. Two-regular connected intrinsic
clean support makes such a loop an entire singleton clean component,
contradicting its full graph degree two. A sample-side backtrack isolates
the literal sample in the actual generated minimum, contradicting its two
original representatives. These are original edge/position assertions;
no graph cycle order or raw-family parametrization is substituted.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance bareTurnQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

/-- A literal loop already exhausts a connected two-regular clean block's
incidence at its sample. Connectivity forces every active sample to be it. -/
theorem gramIntrinsicCleanBlock_loop_active_singleton {k : ℕ} (p : GramWickPattern k)
    (B : GramIntrinsicCleanBlocks p) (e : Fin k)
    (he : e∈gramIntrinsicCleanBlockEdges p B)
    (hloop : Quotient.mk p.sample e=Quotient.mk p.sample (nextIndex e)) :
    gramActiveSamples p (gramIntrinsicCleanBlockEdges p B)={Quotient.mk p.sample e} := by
  classical
  let S := Quotient.mk p.sample e
  let F := Finset.univ.filter (fun a : GramSampleEndpoint k =>
    a.1∈gramIntrinsicCleanBlockEdges p B ∧ gramSampleEndpointClass p a=S)
  have hcard : F.card≤2 := by
    rw [gramSampleEndpointFiber_card]
    rcases gramIntrinsicCleanBlockEdges_degree_zero_or_two p B S with h|h <;> omega
  have hne : (e,(0 : Fin 2))≠(e,(1 : Fin 2)) := by
    intro h
    have hh := congrArg Prod.snd h
    norm_num at hh
  have hsub : ({(e,0),(e,1)} : Finset (GramSampleEndpoint k))⊆F := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl|ha
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,he,by simp [gramSampleEndpointClass,S]⟩
    · have ha' := Finset.mem_singleton.mp ha
      subst a
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,he,by
        simpa [gramSampleEndpointClass,S] using hloop.symm⟩
  have hF : ({(e,0),(e,1)} : Finset (GramSampleEndpoint k))=F :=
    Finset.eq_of_subset_of_card_le hsub (by simpa only [Finset.card_pair hne] using hcard)
  have hcover (a : GramSampleEndpoint k) (ha : a.1∈gramIntrinsicCleanBlockEdges p B)
      (hs : gramSampleEndpointClass p a=S) : a.1=e := by
    have hm : a∈F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha,hs⟩
    rw [←hF] at hm
    rcases Finset.mem_insert.mp hm with hm|hm
    · exact congrArg Prod.fst hm
    · exact congrArg Prod.fst (Finset.mem_singleton.mp hm)
  have hker : gramSupportSampleSetoid p (gramIntrinsicCleanBlockEdges p B)≤
      Setoid.ker (fun T : Quotient p.sample => T=S) := by
    apply Setoid.eqvGen_le
    intro a b hab
    cases hab with
    | edge f hf =>
      apply propext
      constructor
      · intro hs
        have hfe := hcover (f,0) hf (by simpa [gramSampleEndpointClass] using hs)
        change f=e at hfe
        subst f
        exact hloop.symm
      · intro hs
        have hfe := hcover (f,1) hf (by simpa [gramSampleEndpointClass] using hs)
        change f=e at hfe
        subst f
        rfl
  have hS : S∈gramActiveSamples p (gramIntrinsicCleanBlockEdges p B) :=
    (mem_gramActiveSamples p _ _).mpr (gramSampleDegree_source_pos p _ e he)
  ext T
  rw [Finset.mem_singleton]
  constructor
  · intro hT
    have hr := gramIntrinsicCleanBlockEdges_connected p B S hS T hT
    have hh : (S=S)=(T=S) := hker hr
    exact hh.mp rfl
  · intro hT
    subst T
    exact hS

theorem gramBareCore_original_edge_not_loop {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hcoord : gramCoordinateSetoid W.val=p.coordinate) (hk : 0 < k)
    (hfull : ∀ v : GramIntrinsicDamagedVertex p,GramIntrinsicBridgeCore p v)
    (hA : gramIntrinsicCoreAttachments p=∅) (e : Fin k) :
    Quotient.mk p.sample e≠Quotient.mk p.sample (nextIndex e) := by
  intro hl
  obtain ⟨B,hB⟩ := gramBareCore_block_clean p W hcoord hk hA
    (gramIntrinsicDamagedBlockOfEdge p e)
  have he := gramIntrinsicDamagedBlockOfEdge_mem p e
  rw [hB] at he
  have hactive := gramIntrinsicCleanBlock_loop_active_singleton p B e he hl
  have hd := gramBareCore_full_degree_two p hfull hA (Sum.inr (Sum.inl B))
  rw [gramIntrinsic_block_degree] at hd
  change (gramActiveSamples p (gramIntrinsicCleanBlockEdges p B)).card=2 at hd
  rw [hactive,Finset.card_singleton] at hd
  omega

/-- Incoming and outgoing original edges belong to DIFFERENT actual
blocks at every sample position of the genuine generated minimum. -/
theorem gramBareCore_original_sample_turn {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hmin : gramMinimalPattern W=p) (hk : 0 < k)
    (hfull : ∀ v : GramIntrinsicDamagedVertex p,GramIntrinsicBridgeCore p v)
    (hA : gramIntrinsicCoreAttachments p=∅) (i : Fin k) :
    gramIntrinsicDamagedBlockOfEdge p (gramPrevIndex i)≠gramIntrinsicDamagedBlockOfEdge p i := by
  intro hi
  have hcoord : gramCoordinateSetoid W.val=p.coordinate := congrArg GramWickPattern.coordinate hmin
  obtain ⟨B,hB⟩ := gramBareCore_block_clean p W hcoord hk hA
    (gramIntrinsicDamagedBlockOfEdge p i)
  have hout := gramIntrinsicDamagedBlockOfEdge_mem p i
  rw [hB] at hout
  have hin := gramIntrinsicDamagedBlockOfEdge_mem p (gramPrevIndex i)
  rw [hi,hB] at hin
  have hsingle := gramIntrinsicCleanBlock_backtrack_sample_singleton p W hmin i B hout hin
  have hpositions : gramSamplePositions p (Quotient.mk p.sample i)={i} := by
    ext j
    rw [mem_gramSamplePositions,Finset.mem_singleton]
    constructor
    · intro hj
      exact hsingle j (p.sample.symm (Quotient.exact hj))
    · rintro rfl
      rfl
  have hc := gramBareCore_sample_positions_card_two p W hcoord hk hfull hA
    (Quotient.mk p.sample i)
  rw [hpositions,Finset.card_singleton] at hc
  omega

/-- Both types of turns of the ORIGINAL cyclic alternating trace avoid
backtracking. Full cycle period and raw mate family are separate claims. -/
theorem gramBareCore_original_trace_nonbacktracking {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hmin : gramMinimalPattern W=p) (hk : 0 < k)
    (hfull : ∀ v : GramIntrinsicDamagedVertex p,GramIntrinsicBridgeCore p v)
    (hA : gramIntrinsicCoreAttachments p=∅) :
    (∀ e : Fin k,Quotient.mk p.sample e≠Quotient.mk p.sample (nextIndex e)) ∧
      (∀ i : Fin k,gramIntrinsicDamagedBlockOfEdge p (gramPrevIndex i)≠
        gramIntrinsicDamagedBlockOfEdge p i) := by
  have hcoord : gramCoordinateSetoid W.val=p.coordinate := congrArg GramWickPattern.coordinate hmin
  exact ⟨gramBareCore_original_edge_not_loop p W hcoord hk hfull hA,
    gramBareCore_original_sample_turn p W hmin hk hfull hA⟩

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `core_cardinalities` -/

section

/-! # Exact original bare-core cardinalities

These are consequences of the checked ORIGINAL position/support fibers,
not assumptions that a graph-cycle order represents trace chronology.
The explicit full-core premise keeps hanging branches out of this case.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance bareCardQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance bareCardCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

/-- The actual sample fibers partition the original k cyclic positions. -/
theorem gramBareCore_twice_sample_card {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hcoord : gramCoordinateSetoid W.val=p.coordinate) (hk : 0 < k)
    (hfull : ∀ v : GramIntrinsicDamagedVertex p,GramIntrinsicBridgeCore p v)
    (hA : gramIntrinsicCoreAttachments p=∅) : 2*Nat.card (Quotient p.sample)=k := by
  classical
  have hs : (∑ S : Quotient p.sample,(gramSamplePositions p S).card)=k := by
    have h := Fintype.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk p.sample))
    rw [Fintype.card_sigma] at h
    simpa only [gramSamplePositions,Fintype.card_subtype,Fintype.card_fin] using h
  simp_rw [gramBareCore_sample_positions_card_two p W hcoord hk hfull hA] at hs
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,←Nat.card_eq_fintype_card] at hs
  omega

/-- Every original edge belongs to exactly one clean block of size two. -/
theorem gramBareCore_twice_clean_block_card {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hcoord : gramCoordinateSetoid W.val=p.coordinate) (hk : 0 < k)
    (hfull : ∀ v : GramIntrinsicDamagedVertex p,GramIntrinsicBridgeCore p v)
    (hA : gramIntrinsicCoreAttachments p=∅) : 2*Nat.card (GramIntrinsicCleanBlocks p)=k := by
  have hs := gramIntrinsicDamagedBlockEdges_card_sum p W
  have hs' : (∑ B : GramIntrinsicCleanBlocks p,(gramIntrinsicCleanBlockEdges p B).card)+
      (gramIntrinsicDirtyOriginalEdges p).card=k := by
    simpa only [Fintype.sum_sum_type,gramIntrinsicDamagedBlockEdges,Finset.card_singleton,
      Finset.sum_const,Finset.card_univ,Fintype.card_coe,smul_eq_mul,mul_one] using hs
  simp_rw [gramBareCore_clean_block_support_card_two p W hfull hA] at hs'
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,←Nat.card_eq_fintype_card] at hs'
  have hz : (gramIntrinsicDirtyOriginalEdges p).card=0 := by
    simpa only [Finset.card_empty] using congrArg Finset.card
      (gramPureCore_dirty_original_edges_eq_empty p W hcoord hk hA)
  omega

theorem gramBareCore_full_vertex_card {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hcoord : gramCoordinateSetoid W.val=p.coordinate) (hk : 0 < k)
    (hfull : ∀ v : GramIntrinsicDamagedVertex p,GramIntrinsicBridgeCore p v)
    (hA : gramIntrinsicCoreAttachments p=∅) : Nat.card (GramIntrinsicDamagedVertex p)=k := by
  have hs := gramBareCore_twice_sample_card p W hcoord hk hfull hA
  have hb := gramBareCore_twice_clean_block_card p W hcoord hk hfull hA
  have hv := gramIntrinsicDamagedVertex_card p
  have hz : (gramIntrinsicDirtyOriginalEdges p).card=0 := by
    simpa only [Finset.card_empty] using congrArg Finset.card
      (gramPureCore_dirty_original_edges_eq_empty p W hcoord hk hA)
  omega

theorem gramBareCore_core_vertex_card {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hcoord : gramCoordinateSetoid W.val=p.coordinate) (hk : 0 < k)
    (hfull : ∀ v : GramIntrinsicDamagedVertex p,GramIntrinsicBridgeCore p v)
    (hA : gramIntrinsicCoreAttachments p=∅) : Nat.card (GramIntrinsicCoreVertex p)=k :=
  (Nat.card_congr (gramBareCoreGraphIso p hfull).toEquiv).trans
    (gramBareCore_full_vertex_card p W hcoord hk hfull hA)

/-- At least two distinct sample classes occur in an actual bare block. -/
theorem gramBareCore_sample_card_ge_two {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hcoord : gramCoordinateSetoid W.val=p.coordinate) (hk : 0 < k)
    (hfull : ∀ v : GramIntrinsicDamagedVertex p,GramIntrinsicBridgeCore p v)
    (hA : gramIntrinsicCoreAttachments p=∅) : 2≤ Nat.card (Quotient p.sample) := by
  let e : Fin k := ⟨0,hk⟩
  obtain ⟨B,_⟩ := gramBareCore_block_clean p W hcoord hk hA
    (gramIntrinsicDamagedBlockOfEdge p e)
  have hB := gramBareCore_clean_block_support_card_two p W hfull hA B
  have hactive := gramIntrinsicCleanBlock_active_card p W B
  have hc := Finset.card_le_univ (gramActiveSamples p (gramIntrinsicCleanBlockEdges p B))
  simp only [←Nat.card_eq_fintype_card] at hc
  omega

/-- The half length is the actual sample-class cardinal, and is at least
 two. No half-period map on original positions is asserted by this result. -/
theorem gramBareCore_even_original_length {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hcoord : gramCoordinateSetoid W.val=p.coordinate) (hk : 0 < k)
    (hfull : ∀ v : GramIntrinsicDamagedVertex p,GramIntrinsicBridgeCore p v)
    (hA : gramIntrinsicCoreAttachments p=∅) :
    ∃ ell : ℕ,2≤ ell ∧ k=2*ell :=
  ⟨Nat.card (Quotient p.sample),gramBareCore_sample_card_ge_two p W hcoord hk hfull hA,
    (gramBareCore_twice_sample_card p W hcoord hk hfull hA).symm⟩

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `core_trace_sequence` -/

section

/-! # The original Gram trace as a literal infinite cyclic sequence

Even positions are original sample classes and odd positions are the
actual block address of the same original edge. Its evident 2k period is
proved directly from original chronological indices; the shorter pure
cycle period is NOT assumed here.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable def gramOriginalIntrinsicSequence {k : ℕ} (p : GramWickPattern k)
    (hk : 0 < k) (a : Fin k) (t : ℕ) : GramIntrinsicDamagedVertex p :=
  if t%2=0 then Sum.inl (Quotient.mk p.sample (gramChronologicalEdgeAt hk a (t/2)))
  else Sum.inr (gramIntrinsicDamagedBlockOfEdge p (gramChronologicalEdgeAt hk a (t/2)))

@[simp] theorem gramOriginalIntrinsicSequence_even {k : ℕ} (p : GramWickPattern k)
    (hk : 0 < k) (a : Fin k) (t : ℕ) :
    gramOriginalIntrinsicSequence p hk a (2*t)=
      Sum.inl (Quotient.mk p.sample (gramChronologicalEdgeAt hk a t)) := by
  have hr : (2*t)%2=0 := by omega
  have hd : (2*t)/2=t := by omega
  simp only [gramOriginalIntrinsicSequence,hr,ite_true,hd]

@[simp] theorem gramOriginalIntrinsicSequence_odd {k : ℕ} (p : GramWickPattern k)
    (hk : 0 < k) (a : Fin k) (t : ℕ) :
    gramOriginalIntrinsicSequence p hk a (2*t+1)=
      Sum.inr (gramIntrinsicDamagedBlockOfEdge p (gramChronologicalEdgeAt hk a t)) := by
  have hr : (2*t+1)%2=1 := by omega
  have hd : (2*t+1)/2=t := by omega
  simp only [gramOriginalIntrinsicSequence,hr,ite_eq_right (by decide : (1 : ℕ)≠0),hd]

@[simp] theorem gramOriginalIntrinsicSequence_zero {k : ℕ} (p : GramWickPattern k)
    (hk : 0 < k) (a : Fin k) :
    gramOriginalIntrinsicSequence p hk a 0=Sum.inl (Quotient.mk p.sample a) := by
  simpa only [Nat.mul_zero,gramChronologicalEdgeAt_zero] using
    gramOriginalIntrinsicSequence_even p hk a 0

@[simp] theorem gramOriginalIntrinsicSequence_one {k : ℕ} (p : GramWickPattern k)
    (hk : 0 < k) (a : Fin k) :
    gramOriginalIntrinsicSequence p hk a 1=Sum.inr (gramIntrinsicDamagedBlockOfEdge p a) := by
  simpa only [Nat.mul_zero,Nat.zero_add,gramChronologicalEdgeAt_zero] using
    gramOriginalIntrinsicSequence_odd p hk a 0

/-- Every step is the ORIGINAL source or target incidence of its actual
original edge. This includes loops for arbitrary input configurations. -/
theorem gramOriginalIntrinsicSequence_adj {k : ℕ} (p : GramWickPattern k)
    (hk : 0 < k) (a : Fin k) (t : ℕ) :
    (gramIntrinsicDamagedGraph p).Adj (gramOriginalIntrinsicSequence p hk a t)
      (gramOriginalIntrinsicSequence p hk a (t+1)) := by
  let n := t/2
  by_cases ht : t%2=0
  · have he : t=2*n := by dsimp [n];omega
    rw [he,gramOriginalIntrinsicSequence_even,gramOriginalIntrinsicSequence_odd]
    exact (mem_gramActiveSamples p _ _).mpr (gramSampleDegree_source_pos p _ _
      (gramIntrinsicDamagedBlockOfEdge_mem p _))
  · have he : t=2*n+1 := by dsimp [n];omega
    have hn : (2*n+1)+1=2*(n+1) := by omega
    rw [he,hn,gramOriginalIntrinsicSequence_odd,gramOriginalIntrinsicSequence_even]
    have h := (mem_gramActiveSamples p _ _).mpr (gramSampleDegree_target_pos p _ _
      (gramIntrinsicDamagedBlockOfEdge_mem p (gramChronologicalEdgeAt hk a n)))
    rw [gramChronologicalEdgeAt_next] at h
    exact h

/-- Both actual turn inequalities apply at their literal parity in the
original chronology. No independently chosen cycle order is supplied. -/
theorem gramBareCore_original_sequence_nonbacktracking {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hmin : gramMinimalPattern W=p) (hk : 0 < k)
    (hfull : ∀ v : GramIntrinsicDamagedVertex p,GramIntrinsicBridgeCore p v)
    (hA : gramIntrinsicCoreAttachments p=∅) (a : Fin k) (t : ℕ) :
    gramOriginalIntrinsicSequence p hk a (t+2)≠gramOriginalIntrinsicSequence p hk a t := by
  have hcoord : gramCoordinateSetoid W.val=p.coordinate := congrArg GramWickPattern.coordinate hmin
  let n := t/2
  by_cases ht : t%2=0
  · have he : t=2*n := by dsimp [n];omega
    have hn : 2*n+2=2*(n+1) := by omega
    rw [he,hn,gramOriginalIntrinsicSequence_even,gramOriginalIntrinsicSequence_even]
    intro h
    have hne := gramBareCore_original_edge_not_loop p W hcoord hk hfull hA
      (gramChronologicalEdgeAt hk a n)
    rw [gramChronologicalEdgeAt_next] at hne
    exact hne (Sum.inl.inj h).symm
  · have he : t=2*n+1 := by dsimp [n];omega
    have hn : (2*n+1)+2=2*(n+1)+1 := by omega
    rw [he,hn,gramOriginalIntrinsicSequence_odd,gramOriginalIntrinsicSequence_odd]
    intro h
    have hne := gramBareCore_original_sample_turn p W hmin hk hfull hA
      (gramChronologicalEdgeAt hk a (n+1))
    have hprev : gramPrevIndex (gramChronologicalEdgeAt hk a (n+1))=
        gramChronologicalEdgeAt hk a n := by
      rw [←gramChronologicalEdgeAt_next,gram_prev_next]
    rw [hprev] at hne
    exact hne (Sum.inr.inj h).symm

/-- This is the evident original full-trace period 2k, not the desired
shorter k period of the bare pure cycle. -/
theorem gramOriginalIntrinsicSequence_full_period {k : ℕ} (p : GramWickPattern k)
    (hk : 0 < k) (a : Fin k) : Function.Periodic (gramOriginalIntrinsicSequence p hk a) (2*k) := by
  intro t
  have hr : (t+2*k)%2=t%2 := by omega
  have hd : (t+2*k)/2=t/2+k := by omega
  have he : gramChronologicalEdgeAt hk a (t/2+k)=gramChronologicalEdgeAt hk a (t/2) := by
    apply Fin.ext
    simp only [gramChronologicalEdgeAt,Fin.val_mk,Nat.add_mod,Nat.mod_self,Nat.add_zero,
      Nat.mod_mod]
  simp only [gramOriginalIntrinsicSequence,hr,hd,he]

/-- Root's checked finite original walk has this same explicit chronology. -/
theorem gramOriginalIntrinsicSequence_finite_walk {k : ℕ} (p : GramWickPattern k)
    (hk : 0 < k) (a : Fin k) (n : ℕ) :
    ∃ w : (gramIntrinsicDamagedGraph p).Walk (.inl (Quotient.mk p.sample a))
        (.inl (Quotient.mk p.sample (gramChronologicalEdgeAt hk a n))),
      w.length=2*n ∧ ∀ t : ℕ,t≤2*n → w.getVert t=gramOriginalIntrinsicSequence p hk a t := by
  obtain ⟨w,_,hlen,heven,hodd⟩ := exists_gramIntrinsicOriginalTraceWalk p hk a n
  refine ⟨w,hlen,?_⟩
  intro t ht
  let j := t/2
  by_cases he : t%2=0
  · have hj : t=2*j := by dsimp [j];omega
    rw [hj,gramOriginalIntrinsicSequence_even]
    exact heven j (by omega)
  · have hj : t=2*j+1 := by dsimp [j];omega
    rw [hj,gramOriginalIntrinsicSequence_odd]
    exact hodd j (by omega)

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `core_period` -/

section

/-! # Actual original bare trace follows its covering cycle

The original sequence has proved incidence adjacency and nonbacktracking.
An actual covering IsCycle is oriented by the first ORIGINAL incidence.
Its length is computed using the actual original fibers, and the checked
unique-other-neighbor induction identifies the complete original sequence.
No raw Wick-family cardinality or analytic cycle formula is asserted here.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance barePeriodQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

theorem gramBareCore_full_graph_isCycles {k : ℕ} (p : GramWickPattern k)
    (hfull : ∀ v : GramIntrinsicDamagedVertex p,GramIntrinsicBridgeCore p v)
    (hA : gramIntrinsicCoreAttachments p=∅) : (gramIntrinsicDamagedGraph p).IsCycles := by
  intro v _
  rw [SimpleGraph.ncard_neighborSet]
  exact gramBareCore_full_degree_two p hfull hA v

/-- The actual covering cycle has precisely k vertices. Its Fin-indexed
vertex map is bijective by IsCycle and the ORIGINAL fiber cardinalities. -/
theorem gramBareCore_covering_cycle_length {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hcoord : gramCoordinateSetoid W.val=p.coordinate) (hk : 0 < k)
    (hfull : ∀ v : GramIntrinsicDamagedVertex p,GramIntrinsicBridgeCore p v)
    (hA : gramIntrinsicCoreAttachments p=∅) (u : GramIntrinsicDamagedVertex p)
    (w : (gramIntrinsicDamagedGraph p).Walk u u) (hw : w.IsCycle)
    (hcover : w.toSubgraph.verts=Set.univ) : w.length=k := by
  classical
  let f : Fin w.length→ GramIntrinsicDamagedVertex p := fun i => w.getVert i.val
  have hpos : 0 < w.length := by have h := hw.three_le_length;omega
  have hinj : Function.Injective f := by
    intro i j h
    apply Fin.ext
    exact hw.getVert_injOn' (by change i.val≤ w.length-1;omega)
      (by change j.val≤ w.length-1;omega) h
  have hsurj : Function.Surjective f := by
    intro v
    have hv : v∈w.support := w.mem_verts_toSubgraph.mp (by rw [hcover];trivial)
    obtain ⟨n,hn,hnle⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hv
    by_cases hnl : n < w.length
    · exact ⟨⟨n,hnl⟩,hn⟩
    · have he : n=w.length := by omega
      subst n
      refine ⟨⟨0,hpos⟩,?_⟩
      simpa only [f,SimpleGraph.Walk.getVert_zero,SimpleGraph.Walk.getVert_length] using hn
  have hcard := Nat.card_congr (Equiv.ofBijective f ⟨hinj,hsurj⟩)
  have hV := gramBareCore_full_vertex_card p W hcoord hk hfull hA
  simpa only [Nat.card_fin] using hcard.trans hV

/-- Orient a genuine covering cycle by the first actual original edge,
using only its two real endpoint neighbors. -/
theorem exists_gramBareCore_aligned_cycle {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hcoord : gramCoordinateSetoid W.val=p.coordinate) (hk : 0 < k)
    (hfull : ∀ v : GramIntrinsicDamagedVertex p,GramIntrinsicBridgeCore p v)
    (hA : gramIntrinsicCoreAttachments p=∅) (a : Fin k) :
    ∃ w : (gramIntrinsicDamagedGraph p).Walk (.inl (Quotient.mk p.sample a))
        (.inl (Quotient.mk p.sample a)),w.IsCycle ∧
      w.getVert 1=Sum.inr (gramIntrinsicDamagedBlockOfEdge p a) ∧
      w.length=k ∧ w.toSubgraph.verts=Set.univ := by
  classical
  let G := gramIntrinsicDamagedGraph p
  let u : GramIntrinsicDamagedVertex p := Sum.inl (Quotient.mk p.sample a)
  let b : GramIntrinsicDamagedVertex p := Sum.inr (gramIntrinsicDamagedBlockOfEdge p a)
  have hadj : G.Adj u b := (mem_gramActiveSamples p _ _).mpr
    (gramSampleDegree_source_pos p _ a (gramIntrinsicDamagedBlockOfEdge_mem p a))
  have hcyc := gramBareCore_full_graph_isCycles p hfull hA
  have hconn := gramIntrinsicDamagedGraph_connected p hk
  have hn : (G.neighborSet u).Nonempty := ⟨b,hadj⟩
  obtain ⟨w,hw,hV⟩ := hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := G.connectedComponentMk u) (show u∈(G.connectedComponentMk u).supp from rfl) hn
  have hC : (G.connectedComponentMk u).supp=Set.univ := by
    ext v
    simp only [SimpleGraph.ConnectedComponent.mem_supp_iff,Set.mem_univ,iff_true]
    exact SimpleGraph.ConnectedComponent.sound (hconn v u)
  have hU : w.toSubgraph.verts=Set.univ := hV.trans hC
  have hsub : w.toSubgraph.Adj u b :=
    (hw.adj_toSubgraph_iff_of_isCycles hcyc (by rw [hU];trivial) b).mpr hadj
  obtain ⟨q,hq,hsnd,hqV⟩ := hw.exists_isCycle_snd_verts_eq hsub
  have hqU : q.toSubgraph.verts=Set.univ := hqV.trans hU
  change q.getVert 1=b at hsnd
  exact ⟨q,hq,hsnd,gramBareCore_covering_cycle_length p W hcoord hk hfull hA u q hq hqU,hqU⟩

/-- The ORIGINAL infinite chronology has the actual k period; comparison
with a graph-cycle order is now a proved equality of sequences. -/
theorem gramBareCore_original_sequence_period {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hmin : gramMinimalPattern W=p) (hk : 0 < k)
    (hfull : ∀ v : GramIntrinsicDamagedVertex p,GramIntrinsicBridgeCore p v)
    (hA : gramIntrinsicCoreAttachments p=∅) (a : Fin k) :
    Function.Periodic (gramOriginalIntrinsicSequence p hk a) k := by
  have hcoord : gramCoordinateSetoid W.val=p.coordinate := congrArg GramWickPattern.coordinate hmin
  obtain ⟨w,hw,hfirst,hlen,_⟩ := exists_gramBareCore_aligned_cycle p W hcoord hk hfull hA a
  have heq := twoRegular_sequence_eq_cycleWalkSequence
    (gramBareCore_full_graph_isCycles p hfull hA) w hw (gramOriginalIntrinsicSequence p hk a)
    (gramOriginalIntrinsicSequence_adj p hk a)
    (gramBareCore_original_sequence_nonbacktracking p W hmin hk hfull hA a)
    (gramOriginalIntrinsicSequence_zero p hk a)
    ((gramOriginalIntrinsicSequence_one p hk a).trans hfirst.symm)
  intro t
  rw [heq (t+k),heq t]
  simpa only [hlen] using cycleWalkSequence_periodic w t

/-- Literal sample and block addresses repeat after the actual half number
of original Gram edges. No additional identifications are guessed. -/
theorem gramBareCore_original_half_period_addresses {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hmin : gramMinimalPattern W=p) (hk : 0 < k)
    (hfull : ∀ v : GramIntrinsicDamagedVertex p,GramIntrinsicBridgeCore p v)
    (hA : gramIntrinsicCoreAttachments p=∅) (a : Fin k) :
    ∃ ell : ℕ,2≤ ell ∧ k=2*ell ∧ ∀ n : ℕ,
      Quotient.mk p.sample (gramChronologicalEdgeAt hk a (n+ell))=
        Quotient.mk p.sample (gramChronologicalEdgeAt hk a n) ∧
      gramIntrinsicDamagedBlockOfEdge p (gramChronologicalEdgeAt hk a (n+ell))=
        gramIntrinsicDamagedBlockOfEdge p (gramChronologicalEdgeAt hk a n) := by
  have hcoord : gramCoordinateSetoid W.val=p.coordinate := congrArg GramWickPattern.coordinate hmin
  obtain ⟨ell,hell,hkell⟩ := gramBareCore_even_original_length p W hcoord hk hfull hA
  have hp := gramBareCore_original_sequence_period p W hmin hk hfull hA a
  refine ⟨ell,hell,hkell,?_⟩
  intro n
  have hs := hp (2*n)
  have hb := hp (2*n+1)
  have hse : 2*n+k=2*(n+ell) := by omega
  have hbe : 2*n+1+k=2*(n+ell)+1 := by omega
  rw [hse,gramOriginalIntrinsicSequence_even,gramOriginalIntrinsicSequence_even] at hs
  rw [hbe,gramOriginalIntrinsicSequence_odd,gramOriginalIntrinsicSequence_odd] at hb
  exact ⟨Sum.inl.inj hs,Sum.inr.inj hb⟩

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `core_antipodal_mates` -/

section

/-! # The actual raw mates at antipodal original bare-cycle edges

Half-period addresses and original supportcard2 identify each genuine
clean block with its two antipodal ORIGINAL edges. Both original sample
endpoints align, so the checked clean-pair mate theorem yields the SAME
actual Fin2 permutation at source and target, in both directions.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

/-- This statement retains all original source/target tags and factor
colors. The two-state choices are read from the original W, not supplied. -/
theorem gramBareCore_actual_antipodal_mates {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hmin : gramMinimalPattern W=p) (hk : 0 < k)
    (hfull : ∀ v : GramIntrinsicDamagedVertex p,GramIntrinsicBridgeCore p v)
    (hA : gramIntrinsicCoreAttachments p=∅) (a : Fin k) :
    ∃ ell : ℕ,2≤ ell ∧ k=2*ell ∧ ∀ n : Fin ell,
      let i := gramChronologicalEdgeAt hk a n.val
      let j := gramChronologicalEdgeAt hk a (n.val+ell)
      ∃ E : Equiv.Perm (Fin 2),
        (∀ s u : Fin 2,W.val.val (gramEndpointSlot (i,s) u)=gramEndpointSlot (j,s) (E u)) ∧
        (∀ s u : Fin 2,W.val.val (gramEndpointSlot (j,s) u)=gramEndpointSlot (i,s) (E.symm u)) ∧
        (∀ u : Fin 2,Quotient.mk p.coordinate (j,E u)=Quotient.mk p.coordinate (i,u)) ∧
        ({Quotient.mk p.coordinate (i,0),Quotient.mk p.coordinate (i,1)} : Finset _)=
          {Quotient.mk p.coordinate (j,0),Quotient.mk p.coordinate (j,1)} := by
  classical
  have hcoord : gramCoordinateSetoid W.val=p.coordinate := congrArg GramWickPattern.coordinate hmin
  obtain ⟨ell,hell,hkell,hper⟩ :=
    gramBareCore_original_half_period_addresses p W hmin hk hfull hA a
  refine ⟨ell,hell,hkell,?_⟩
  intro n
  let i := gramChronologicalEdgeAt hk a n.val
  let j := gramChronologicalEdgeAt hk a (n.val+ell)
  have hni : n.val < k := by have h := n.isLt;omega
  have hnj : n.val+ell < k := by have h := n.isLt;omega
  have hne : j≠i := by
    intro h
    have hi : (⟨n.val+ell,hnj⟩ : Fin k)=⟨n.val,hni⟩ :=
      gramChronologicalEdgeAt_injective hk a h
    have hv := congrArg Fin.val hi
    change n.val+ell=n.val at hv
    omega
  have hsrc : Quotient.mk p.sample j=Quotient.mk p.sample i := (hper n.val).1
  have hblock : gramIntrinsicDamagedBlockOfEdge p j=gramIntrinsicDamagedBlockOfEdge p i :=
    (hper n.val).2
  obtain ⟨B,hB⟩ := gramBareCore_block_clean p W hcoord hk hA
    (gramIntrinsicDamagedBlockOfEdge p i)
  have hiB := gramIntrinsicDamagedBlockOfEdge_mem p i
  rw [hB] at hiB
  have hjB := gramIntrinsicDamagedBlockOfEdge_mem p j
  rw [hblock,hB] at hjB
  have hsub : ({i,j} : Finset (Fin k))⊆gramIntrinsicCleanBlockEdges p B := by
    intro e he
    rcases Finset.mem_insert.mp he with he|he
    · subst e;exact hiB
    · have hej : e=j := Finset.mem_singleton.mp he
      subst e;exact hjB
  have hsupport : gramIntrinsicCleanBlockEdges p B={i,j} :=
    (Finset.eq_of_subset_of_card_le hsub (by
      have hcard := gramBareCore_clean_block_support_card_two p W hfull hA B
      have hpair := Finset.card_pair hne.symm
      omega)).symm
  have hn : Quotient.mk p.sample i≠Quotient.mk p.sample (nextIndex i) :=
    gramBareCore_original_edge_not_loop p W hcoord hk hfull hA i
  have htgt : Quotient.mk p.sample (nextIndex j)=Quotient.mk p.sample (nextIndex i) := by
    change Quotient.mk p.sample (nextIndex (gramChronologicalEdgeAt hk a (n.val+ell)))=
      Quotient.mk p.sample (nextIndex (gramChronologicalEdgeAt hk a n.val))
    rw [gramChronologicalEdgeAt_next,gramChronologicalEdgeAt_next]
    have he : (n.val+ell)+1=(n.val+1)+ell := by omega
    rw [he]
    exact (hper (n.val+1)).1
  let E := gramCleanPairPortEquiv p W B i j hsupport hn hsrc htgt
  have hf (s u : Fin 2) : W.val.val (gramEndpointSlot (i,s) u)=gramEndpointSlot (j,s) (E u) :=
    gramCleanPair_same_port_mates p W B i j hsupport hn hsrc htgt s u
  refine ⟨E,hf,?_,?_,?_⟩
  · exact gramCleanPair_reverse_same_port_mates p W B i j hsupport hn hsrc htgt
  · intro u
    have hh := congrArg Prod.snd (W.property (gramEndpointSlot (i,0) u))
    change Quotient.mk p.coordinate (gramFactorCoordinate (W.val.val (gramEndpointSlot (i,0) u)).1)=
      Quotient.mk p.coordinate (gramFactorCoordinate (gramEndpointSlot (i,0) u).1) at hh
    rw [hf,gramEndpointSlot_coordinate,gramEndpointSlot_coordinate] at hh
    exact hh
  · exact (gramIntrinsicCleanBlock_edge_pair p B i hiB).trans
      (gramIntrinsicCleanBlock_edge_pair p B j hjB).symm

end EllipsoidFitting.Graph.CompressedLiftGram

end
