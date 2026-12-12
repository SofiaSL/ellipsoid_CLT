import graph.offdiag.gram.sample.attachment_normalization_step
import graph.offdiag.gram.local.closed
import graph.offdiag.gram.intrinsic.cyclic_segment_metadata
import graph.offdiag.gram.local.generated_interval
import graph.offdiag.gram.zero.deficit_minimal
import graph.offdiag.gram.glued.intrinsic_tagged_ports
import graph.offdiag.gram.intrinsic.cyclic_ports
import graph.offdiag.gram.glued.support_degrees
import graph.offdiag.gram.clean.pivot_erasure
import graph.offdiag.gram.one_edge_loop_weight
import graph.offdiag.gram.original.singleton_erasure

/-!
# Sample unit weight

This module collects the following parts, each in its own section:

- `offcore_sample_interval`: One original closed interval containing all branches at an offcore sample
- `offcore_sample_leading`: A whole actual offcore sample decoration is a generated leading word
- `offcore_sample_erasure`: Erasing an actual canonical sample attachment preserves the core
- `sample_exterior_singleton`: Erasing all branches at an actual offcore sample leaves an original singleton
- `sample_exterior_covered`: The actual exterior singleton belongs to the retained clean cut block
- `sample_unit_erasure`: Removing a complete original offcore sample unit
- `sample_unit_weight`: Exact whole-unit weight, including the genuine M0 constant
-/

/-! ## `offcore_sample_interval` -/

section

/-! # One original closed interval containing all branches at an offcore sample

The opposite, core-side bridge interval is already canonical. Its actual
complement contains every branch at the same offcore sample at once. It
may be empty, precisely the case subsequently treated by singleton erasure.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

structure GramWholeOffcoreSampleInterval {k : ℕ} (p : GramWickPattern k) (hk : 0< k)
    (a : Fin k) (B : GramIntrinsicDamagedBlock p) where
  length : ℕ
  length_lt : length< k
  start : Fin k
  edges_eq : gramLocalCyclicEdges hk start (Nat.le_of_lt length_lt)=
    gramIntrinsicFarEdges p (.inr B) (.inl (Quotient.mk p.sample a))
  starts_at_root : p.sample.r start a
  closes : p.sample.r (gramChronologicalEdgeAt hk start length) start

noncomputable def gramWholeOffcoreSampleInterval {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0< k) (a : Fin k) (B : GramIntrinsicDamagedBlock p)
    (hSB : (gramIntrinsicDamagedGraph p).Adj (.inl (Quotient.mk p.sample a)) (.inr B))
    (hbridge : (gramIntrinsicDamagedGraph p).IsBridge s(Sum.inl (Quotient.mk p.sample a),Sum.inr B)) :
    GramWholeOffcoreSampleInterval p hk a B := by
  let I := gramSampleBridgeClosedInterval p W hk a (.inr B) hSB hbridge
  refine ⟨k-I.length,by have := I.positive;omega,
    gramChronologicalEdgeAt hk I.start I.length,?_,?_,?_⟩
  · exact I.complement_edges p W hk a (.inr B) hbridge
  · exact p.sample.trans I.closes I.starts_at_root
  · exact gramLocalInterval_closing_complement p hk I.start I.bound I.closes

 theorem GramWholeOffcoreSampleInterval.length_eq_farEdges_card {k : ℕ}
    (p : GramWickPattern k) (hk : 0< k) (a : Fin k) (B : GramIntrinsicDamagedBlock p)
    (I : GramWholeOffcoreSampleInterval p hk a B) :
    I.length=(gramIntrinsicFarEdges p (.inr B) (.inl (Quotient.mk p.sample a))).card := by
  rw [←I.edges_eq,gramLocalCyclicEdges_card]

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `offcore_sample_leading` -/

section

/-! # A whole actual offcore sample decoration is a generated leading word -/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

section
variable {k : ℕ} (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0< k)
variable (a : Fin k) (B : GramIntrinsicDamagedBlock p)
variable (hBS : (gramIntrinsicDamagedGraph p).Adj (.inr B) (.inl (Quotient.mk p.sample a)))
variable (hB : GramIntrinsicBridgeCore p (.inr B))
variable (hS : ¬GramIntrinsicBridgeCore p (.inl (Quotient.mk p.sample a)))
variable (I : GramWholeOffcoreSampleInterval p hk a B) (hn0 : 0< I.length)

include hBS hB hS in
/-- All original mate partners remain in the actual whole clean far union. -/
theorem GramWholeOffcoreSampleInterval.mate_closed :
    GramLocalIntervalMateClosed hk I.start (Nat.le_of_lt I.length_lt) W.val := by
  intro u hu
  rw [I.edges_eq] at hu ⊢
  exact gramIntrinsicFarEdges_mate_mem p W hk (.inr B) (.inl (Quotient.mk p.sample a))
    hBS hB hS u hu

noncomputable def GramWholeOffcoreSampleInterval.pairing :
    GramPatternPairing (gramLocalClosedPattern p hk I.start (Nat.le_of_lt I.length_lt)) :=
  gramLocalClosedPairing p W hk I.start (Nat.le_of_lt I.length_lt) I.closes
    (I.mate_closed p W hk a B hBS hB hS)

include W hBS hB hS hn0 in
/-- The exact whole tree Euler identity has no duplicated sample root. -/
theorem GramWholeOffcoreSampleInterval.zero_deficit :
    gramDimensionDeficit (gramLocalClosedPattern p hk I.start (Nat.le_of_lt I.length_lt))=0 := by
  have hs := gramLocalClosedPattern_sample_card_of_block_far p W hk I.start
    (Nat.le_of_lt I.length_lt) hn0 a B hBS hB hS I.starts_at_root I.edges_eq
  have hc := gramLocalClosedPattern_coordinate_card_of_clean_far p W hk I.start
    (Nat.le_of_lt I.length_lt) (.inr B) (.inl (Quotient.mk p.sample a)) hBS hB hS I.edges_eq
  have hE := gramIntrinsicBlockRootFar_euler p W hk B (Quotient.mk p.sample a) hBS hB hS
  rw [←I.length_eq_farEdges_card p hk a B] at hE
  have hEi : (I.length : ℤ)+1=
      ((gramIntrinsicFarSampleClasses p (.inr B) (.inl (Quotient.mk p.sample a))).card : ℤ)+
      ((gramIntrinsicFarBlocks p (.inr B) (.inl (Quotient.mk p.sample a))).card : ℤ) := by
    exact_mod_cast hE
  unfold gramDimensionDeficit
  rw [hs,hc]
  push_cast
  omega

include hn0 in
/-- Both full local kernels are generated by the same retained original mate. -/
theorem GramWholeOffcoreSampleInterval.minimal :
    gramMinimalPattern (I.pairing p W hk a B hBS hB hS)=
      gramLocalClosedPattern p hk I.start (Nat.le_of_lt I.length_lt) :=
  gramMinimalPattern_eq_of_zero_deficit _ (I.pairing p W hk a B hBS hB hS)
    hn0 (I.zero_deficit p W hk a B hBS hB hS hn0)

noncomputable def GramWholeOffcoreSampleInterval.minimalConfiguration : GramMinimalConfiguration I.length :=
  ⟨gramLocalClosedPattern p hk I.start (Nat.le_of_lt I.length_lt),
    I.pairing p W hk a B hBS hB hS,I.minimal p W hk a B hBS hB hS hn0⟩

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `offcore_sample_erasure` -/

section

/-! # Erasing an actual canonical sample attachment preserves the core

The removed component is a derived genuine leading word. Restricting the
same original mate to it and its complementary interval, then gluing,
recovers the original generated pattern. Thus the canonical core of its
actual exterior is isomorphic to the original core; no stability premise
is supplied.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance wholeSampleErasureQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance wholeSampleErasureCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

section
variable {k : ℕ} (p : GramWickPattern k) (W : GramPatternPairing p)
variable (hmin : gramMinimalPattern W=p) (hk : 0< k) (a : Fin k)
variable (B : GramIntrinsicDamagedBlock p)
variable (hBS : (gramIntrinsicDamagedGraph p).Adj (.inr B) (.inl (Quotient.mk p.sample a)))
variable (hB : GramIntrinsicBridgeCore p (.inr B))
variable (hS : ¬GramIntrinsicBridgeCore p (.inl (Quotient.mk p.sample a)))
variable (I : GramWholeOffcoreSampleInterval p hk a B) (hn0 : 0< I.length)

noncomputable def GramWholeOffcoreSampleInterval.exteriorPairing :
    GramPatternPairing (gramLocalClosedPattern p hk
      (gramChronologicalEdgeAt hk I.start I.length) (Nat.sub_le k I.length)) :=
  gramLocalExteriorPairing p W hk I.start (Nat.le_of_lt I.length_lt) I.closes
    (I.mate_closed p W hk a B hBS hB hS)

/-- The exact original colored mate is recovered, not merely its graph. -/
theorem GramWholeOffcoreSampleInterval.rebuild_raw :
    gramClosedIntervalGlue hk I.start (Nat.le_of_lt I.length_lt)
      (I.pairing p W hk a B hBS hB hS).val
      (I.exteriorPairing p W hk a B hBS hB hS).val=W.val :=
  gramClosedIntervalGlue_restrictions_eq hk I.start (Nat.le_of_lt I.length_lt) W.val
    (I.mate_closed p W hk a B hBS hB hS)

include hmin in
/-- Generation of the original kernels identifies the entire rebuilt pattern. -/
theorem GramWholeOffcoreSampleInterval.rebuild_pattern :
    gramClosedIntervalGluedPattern hk I.start (Nat.le_of_lt I.length_lt)
      (gramLocalClosedPattern p hk I.start (Nat.le_of_lt I.length_lt))
      (gramLocalClosedPattern p hk (gramChronologicalEdgeAt hk I.start I.length)
        (Nat.sub_le k I.length))
      (I.pairing p W hk a B hBS hB hS)
      (I.exteriorPairing p W hk a B hBS hB hS)=p := by
  apply GramWickPattern.ext
  · change gramSampleSetoid (gramClosedIntervalGlue hk I.start (Nat.le_of_lt I.length_lt) _ _)=p.sample
    rw [I.rebuild_raw p W hk a B hBS hB hS]
    exact congrArg GramWickPattern.sample hmin
  · change gramCoordinateSetoid (gramClosedIntervalGlue hk I.start (Nat.le_of_lt I.length_lt) _ _)=p.coordinate
    rw [I.rebuild_raw p W hk a B hBS hB hS]
    exact congrArg GramWickPattern.coordinate hmin

noncomputable def GramWholeOffcoreSampleInterval.exteriorCoreGraphIso :
    gramIntrinsicCoreGraph (gramMinimalPattern (I.exteriorPairing p W hk a B hBS hB hS)) ≃g
      gramIntrinsicCoreGraph p := by
  have hG := I.rebuild_pattern p W hmin hk a B hBS hB hS
  have hδ := I.zero_deficit p W hk a B hBS hB hS hn0
  have hq : 0< k-I.length := by have hh := I.length_lt;omega
  have e := gramGluedIntrinsicCoreGraphIso hk I.start (Nat.le_of_lt I.length_lt) hn0 hq
    (gramLocalClosedPattern p hk I.start (Nat.le_of_lt I.length_lt))
    (gramLocalClosedPattern p hk (gramChronologicalEdgeAt hk I.start I.length)
      (Nat.sub_le k I.length))
    (I.pairing p W hk a B hBS hB hS) (I.exteriorPairing p W hk a B hBS hB hS) hδ
  exact (congrArg (fun G : GramWickPattern k =>
    gramIntrinsicCoreGraph (gramMinimalPattern (I.exteriorPairing p W hk a B hBS hB hS)) ≃g
      gramIntrinsicCoreGraph G) hG).mp e

include hmin hn0 in
/-- The literal exterior retains exactly the original dimension deficit. -/
theorem GramWholeOffcoreSampleInterval.deficit_eq_exterior :
    gramDimensionDeficit p=
      gramDimensionDeficit (gramMinimalPattern (I.exteriorPairing p W hk a B hBS hB hS)) := by
  have hδ := I.zero_deficit p W hk a B hBS hB hS hn0
  have hq : 0< k-I.length := by have hh := I.length_lt;omega
  have h := gramClosedIntervalGluedPattern_deficit_of_zero_deficit hk I.start (Nat.le_of_lt I.length_lt) hn0 hq
    (gramLocalClosedPattern p hk I.start (Nat.le_of_lt I.length_lt))
    (gramLocalClosedPattern p hk (gramChronologicalEdgeAt hk I.start I.length)
      (Nat.sub_le k I.length))
    (I.pairing p W hk a B hBS hB hS) (I.exteriorPairing p W hk a B hBS hB hS) hδ
  rw [I.rebuild_pattern p W hmin hk a B hBS hB hS] at h
  exact h

include hmin hn0 in
/-- Exact factorization of the original generated numerical weight after
one actual canonical erasure. The exterior owns the shared root label. -/
theorem GramWholeOffcoreSampleInterval.generated_weight_factorization (d m : ℕ) :
    gramGeneratedColorWeight W.val d m=
      gramRootedGeneratedColorWeight (I.pairing p W hk a B hBS hB hS).val hn0 d m*
        gramGeneratedColorWeight (I.exteriorPairing p W hk a B hBS hB hS).val d m := by
  have hδ := I.zero_deficit p W hk a B hBS hB hS hn0
  have hq : 0< k-I.length := by have hh := I.length_lt;omega
  have h := gramClosedIntervalGeneratedColorWeight_of_zero_deficit (d := d) (m := m)
    hk I.start (Nat.le_of_lt I.length_lt) hn0 hq (gramLocalClosedPattern p hk I.start (Nat.le_of_lt I.length_lt))
    (I.pairing p W hk a B hBS hB hS) hδ (I.exteriorPairing p W hk a B hBS hB hS).val
  rw [I.rebuild_raw p W hk a B hBS hB hS] at h
  exact h

include hmin hn0 in
/-- Signed deficit weights remain on the whole reconstructed word. -/
theorem GramWholeOffcoreSampleInterval.signed_weight_factorization (d m : ℕ) (f : ℤ → ℝ) :
    gramGeneratedColorWeight W.val d m*f (gramDimensionDeficit p)=
      gramRootedGeneratedColorWeight (I.pairing p W hk a B hBS hB hS).val hn0 d m*
        (gramGeneratedColorWeight (I.exteriorPairing p W hk a B hBS hB hS).val d m*
          f (gramDimensionDeficit (gramMinimalPattern (I.exteriorPairing p W hk a B hBS hB hS)))) := by
  rw [I.generated_weight_factorization p W hmin hk a B hBS hB hS hn0 d m,
    I.deficit_eq_exterior p W hmin hk a B hBS hB hS hn0]
  ring

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `sample_exterior_singleton` -/

section

/-! # Erasing all branches at an actual offcore sample leaves an original singleton -/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance wholeSingletonQuotientFintype {A : Type*} [Finite A]
    (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance wholeSingletonCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

 theorem gramIntrinsicCleanCoreBlock_offcore_neighbor_support_two_le {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hmin : gramMinimalPattern W=p)
    (hk : 0< k) (a : Fin k) (B : GramIntrinsicCleanBlocks p)
    (hBS : (gramIntrinsicDamagedGraph p).Adj (.inr (.inl B)) (.inl (Quotient.mk p.sample a)))
    (hB : GramIntrinsicBridgeCore p (.inr (.inl B)))
    (hS : ¬GramIntrinsicBridgeCore p (.inl (Quotient.mk p.sample a))) :
    2≤(gramIntrinsicCleanBlockEdges p B).card := by
  let b : GramIntrinsicCoreVertex p := ⟨.inr (.inl B),hB⟩
  have hd := gramIntrinsicCoreGraph_degree_pos p W (congrArg GramWickPattern.coordinate hmin) hk b
  have hn : ((gramIntrinsicCoreGraph p).neighborFinset b).Nonempty := by
    apply Finset.card_pos.mp
    simpa only [SimpleGraph.card_neighborFinset_eq_degree] using hd
  obtain ⟨v,hv⟩ := hn
  have hadj : (gramIntrinsicDamagedGraph p).Adj (.inr (.inl B)) v.val := by
    have h : (gramIntrinsicCoreGraph p).Adj b v := by
      simpa only [SimpleGraph.mem_neighborFinset] using hv
    exact h
  obtain ⟨T,hT⟩ : ∃T : Quotient p.sample,v.val=.inl T := by
    cases he : v.val with
    | inl T => exact ⟨T,rfl⟩
    | inr C => rw [he] at hadj;contradiction
  have hTc : GramIntrinsicBridgeCore p (.inl T) := hT ▸ v.property
  have hne : Quotient.mk p.sample a≠T := by
    intro he
    exact hS (he.symm ▸ hTc)
  have hSA : Quotient.mk p.sample a∈gramActiveSamples p (gramIntrinsicCleanBlockEdges p B) := hBS
  have hTA : T∈gramActiveSamples p (gramIntrinsicCleanBlockEdges p B) := by
    rw [hT] at hadj
    exact hadj
  have hsub : {Quotient.mk p.sample a,T}⊆gramActiveSamples p (gramIntrinsicCleanBlockEdges p B) := by
    intro R hR
    rcases Finset.mem_insert.mp hR with h|h
    · exact h.symm ▸ hSA
    · have hr := Finset.mem_singleton.mp h
      exact hr.symm ▸ hTA
  have hc := Finset.card_le_card hsub
  rw [Finset.card_pair hne,gramIntrinsicCleanBlock_active_card p W B] at hc
  exact hc

section
variable {k : ℕ} (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0< k)
variable (a : Fin k) (B : GramIntrinsicCleanBlocks p)
variable (hBS : (gramIntrinsicDamagedGraph p).Adj (.inr (.inl B)) (.inl (Quotient.mk p.sample a)))
variable (hB : GramIntrinsicBridgeCore p (.inr (.inl B)))
variable (hS : ¬GramIntrinsicBridgeCore p (.inl (Quotient.mk p.sample a)))
variable (I : GramWholeOffcoreSampleInterval p hk a (.inl B))

include W hBS hB hS in
 theorem GramWholeOffcoreSampleInterval.exterior_edges_eq_core_side :
    gramLocalCyclicEdges hk (gramChronologicalEdgeAt hk I.start I.length) (Nat.sub_le k I.length)=
      gramIntrinsicFarEdges p (.inl (Quotient.mk p.sample a)) (.inr (.inl B)) := by
  rw [gramLocalCyclicComplementEdges hk I.start (Nat.le_of_lt I.length_lt),I.edges_eq]
  symm
  have hbr : (gramIntrinsicDamagedGraph p).IsBridge
      s(Sum.inl (Quotient.mk p.sample a),Sum.inr (Sum.inl B)) := by
    simpa only [Sym2.eq_swap] using gramIntrinsicCore_boundary_isBridge p _ _ hBS hS
  exact gramIntrinsicFarEdges_swap_complement p W hk _ _ hbr

/-- Every original position of the actual generated exterior root is its
first position. This includes an empty removed decoration (the M0 case). -/
 theorem GramWholeOffcoreSampleInterval.exterior_root_singleton :
    ∀j : Fin (k-I.length),
      (gramSampleSetoid (I.exteriorPairing p W hk a (.inl B) hBS hB hS).val).r
        (⟨0,Nat.sub_pos_of_lt I.length_lt⟩ : Fin (k-I.length)) j →
      j=⟨0,Nat.sub_pos_of_lt I.length_lt⟩ := by
  have hbr : (gramIntrinsicDamagedGraph p).IsBridge
      s(Sum.inl (Quotient.mk p.sample a),Sum.inr (Sum.inl B)) := by
    simpa only [Sym2.eq_swap] using gramIntrinsicCore_boundary_isBridge p _ _ hBS hS
  have hstart : p.sample.r (gramChronologicalEdgeAt hk I.start I.length) a :=
    p.sample.trans I.closes I.starts_at_root
  exact gramCleanBridgeClosedInterval_generated_root_singleton p W hk
    (gramChronologicalEdgeAt hk I.start I.length) (Nat.sub_le k I.length)
    (Nat.sub_pos_of_lt I.length_lt) a B hBS.symm hbr hstart
    (gramLocalInterval_closing_complement p hk I.start (Nat.le_of_lt I.length_lt) I.closes)
    (I.exterior_edges_eq_core_side p W hk a B hBS hB hS)
    (I.exteriorPairing p W hk a (.inl B) hBS hB hS)

include hBS hB hS in
/-- The retained original core block has at least two edges, so the exact
singleton erasure applies to the exterior's genuine positive old word. -/
 theorem GramWholeOffcoreSampleInterval.exterior_length_two_le (hmin : gramMinimalPattern W=p) :
    2≤ k-I.length := by
  have hb := gramIntrinsicCleanCoreBlock_offcore_neighbor_support_two_le p W hmin hk a B hBS hB hS
  have he : gramIntrinsicCleanBlockEdges p B⊆
      gramLocalCyclicEdges hk (gramChronologicalEdgeAt hk I.start I.length) (Nat.sub_le k I.length) := by
    intro e hem
    rw [I.exterior_edges_eq_core_side p W hk a B hBS hB hS]
    exact (mem_gramIntrinsicFarEdges p _ _ e).mpr ⟨.inl B,.refl _,hem⟩
  have hc := Finset.card_le_card he
  rw [gramLocalCyclicEdges_card] at hc
  omega

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `sample_exterior_covered` -/

section

/-! # The actual exterior singleton belongs to the retained clean cut block

Coverage is derived from the genuine bridge and exact original interval.
It is not inferred from the singleton sample property. Both the empty and
nonempty removed-word cases retain the original clean coordinate support.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

section
variable {k : ℕ} (p : GramWickPattern k) (W : GramPatternPairing p)
variable (hmin : gramMinimalPattern W=p) (hk : 0< k) (a : Fin k)
variable (B : GramIntrinsicCleanBlocks p)
variable (hBS : (gramIntrinsicDamagedGraph p).Adj (.inr (.inl B)) (.inl (Quotient.mk p.sample a)))
variable (hB : GramIntrinsicBridgeCore p (.inr (.inl B)))
variable (hS : ¬GramIntrinsicBridgeCore p (.inl (Quotient.mk p.sample a)))
variable (I : GramWholeOffcoreSampleInterval p hk a (.inl B))

local notation "s" => gramChronologicalEdgeAt hk I.start I.length
local notation "r" => (Fin.mk 0 (Nat.sub_pos_of_lt I.length_lt) : Fin (k-I.length))
local notation "V" => I.exteriorPairing p W hk a (Sum.inl B) hBS hB hS

include W hBS hB hS in
 theorem GramWholeOffcoreSampleInterval.exterior_start_mem_clean_cut :
    s∈gramIntrinsicCleanBlockEdges p B := by
  let S := Quotient.mk p.sample a
  let C := gramIntrinsicDamagedBlockOfEdge p s
  have hbridge : (gramIntrinsicDamagedGraph p).IsBridge s(Sum.inl S,Sum.inr (Sum.inl B)) := by
    simpa only [Sym2.eq_swap] using gramIntrinsicCore_boundary_isBridge p _ _ hBS hS
  have he : s∈gramIntrinsicFarEdges p (.inl S) (.inr (.inl B)) := by
    rw [←I.exterior_edges_eq_core_side p W hk a B hBS hB hS]
    exact Finset.mem_image.mpr ⟨r,Finset.mem_univ _,gramChronologicalEdgeAt_zero hk s⟩
  have hC : GramIntrinsicFarComponent p (.inl S) (.inr (.inl B)) (.inr C) :=
    (mem_gramIntrinsicFarEdges_iff_blockOfEdge p W _ _ s).mp he
  have hstart : Quotient.mk p.sample s=S :=
    Quotient.sound (p.sample.trans I.closes I.starts_at_root)
  have hCS : (gramIntrinsicDamagedGraph p).Adj (.inr C) (.inl S) := by
    apply (mem_gramActiveSamples p _ _).mpr
    have h := gramSampleDegree_source_pos p _ s (gramIntrinsicDamagedBlockOfEdge_mem p s)
    rw [hstart] at h
    exact h
  have hcut : s(Sum.inr C,Sum.inl S)=s(Sum.inl S,Sum.inr (Sum.inl B)) := by
    by_contra hn
    have hd : ((gramIntrinsicDamagedGraph p).deleteEdges {s(Sum.inl S,Sum.inr (Sum.inl B))}).Adj
        (.inr C) (.inl S) := SimpleGraph.deleteEdges_adj.mpr
      ⟨hCS,by simpa only [Set.mem_singleton_iff] using hn⟩
    exact gramSampleBridgeFar_root_not_mem p (.inl S) (.inr (.inl B)) hbridge
      (hC.trans hd.reachable)
  have hCB : C=.inl B := by
    rcases Sym2.eq_iff.mp hcut with ⟨hbad,_⟩|⟨hh,_⟩
    · cases hbad
    · exact Sum.inr.inj hh
  have hm := gramIntrinsicDamagedBlockOfEdge_mem p s
  change s∈gramIntrinsicDamagedBlockEdges p C at hm
  rw [hCB] at hm
  exact hm

include W hBS hB hS in
 theorem GramWholeOffcoreSampleInterval.exterior_start_covered :
    s∈gramIntrinsicCoveredEdges p :=
  Finset.mem_biUnion.mpr ⟨B,Finset.mem_univ _,I.exterior_start_mem_clean_cut p W hk a B hBS hB hS⟩

include hmin in
 theorem GramWholeOffcoreSampleInterval.exterior_root_covered :
    r∈gramIntrinsicCoveredEdges (gramMinimalPattern V) := by
  have hc := I.exterior_start_covered p W hk a B hBS hB hS
  have hr : gramLocalCyclicEdge hk s (Nat.sub_le k I.length) r=s :=
    gramChronologicalEdgeAt_zero hk s
  by_cases hn0 : 0< I.length
  · have hδ := I.zero_deficit p W hk a (.inl B) hBS hB hS hn0
    have hq : 0< k-I.length := Nat.sub_pos_of_lt I.length_lt
    have hG := I.rebuild_pattern p W hmin hk a (.inl B) hBS hB hS
    let L := I.pairing p W hk a (.inl B) hBS hB hS
    have hclose := gramClosedIntervalGlue_root_connected_of_zero_deficit hk I.start
      (Nat.le_of_lt I.length_lt) hn0
      (gramLocalClosedPattern p hk I.start (Nat.le_of_lt I.length_lt)) L hδ (V).val
    by_contra hn
    have hd : r∈gramIntrinsicDirtyOriginalEdges (gramMinimalPattern V) :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hn⟩
    have hg := (gramGluedExteriorDirtyEdge_iff hk I.start (Nat.le_of_lt I.length_lt) hn0 hq
      (gramLocalClosedPattern p hk I.start (Nat.le_of_lt I.length_lt))
      (gramLocalClosedPattern p hk s (Nat.sub_le k I.length)) L V hclose r).mpr hd
    rw [hG,hr] at hg
    exact (Finset.mem_sdiff.mp hg).2 hc
  · have hzero : I.length=0 := by omega
    apply (gramLocalExteriorPairing_empty_covered_iff p W hmin hk I.start
      (Nat.le_of_lt I.length_lt) (Nat.sub_pos_of_lt I.length_lt) I.closes
      (I.mate_closed p W hk a (.inl B) hBS hB hS) hzero r).mpr
    rw [hr]
    exact hc

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `sample_unit_erasure` -/

section

/-! # Removing a complete original offcore sample unit

The complete rooted leading word is removed first. Its actual exterior
root is a singleton, so its actual orientation and remaining colored mate
suffice for exact reconstruction. Empty leading words remain admissible
for the raw decoder; the positive-length weight identity is separate.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

section
variable {k : ℕ} (p : GramWickPattern k) (W : GramPatternPairing p)
variable (hmin : gramMinimalPattern W=p) (hk : 0< k) (a : Fin k)
variable (B : GramIntrinsicCleanBlocks p)
variable (hBS : (gramIntrinsicDamagedGraph p).Adj (.inr (.inl B)) (.inl (Quotient.mk p.sample a)))
variable (hB : GramIntrinsicBridgeCore p (.inr (.inl B)))
variable (hS : ¬GramIntrinsicBridgeCore p (.inl (Quotient.mk p.sample a)))
variable (I : GramWholeOffcoreSampleInterval p hk a (.inl B))

local notation "V" => I.exteriorPairing p W hk a (Sum.inl B) hBS hB hS
local notation "Q" => gramMinimalPattern V
local notation "qW" => gramMinimalPairing V
local notation "hqlen" => I.exterior_length_two_le p W hk a B hBS hB hS hmin
local notation "qroot" => (Fin.mk 0 (Nat.sub_pos_of_lt I.length_lt) : Fin (k-I.length))
local notation "hqsingle" => I.exterior_root_singleton p W hk a B hBS hB hS

noncomputable def GramWholeOffcoreSampleInterval.unitErasedRaw :
    GramRawPairing (k-I.length-1) :=
  gramOriginalSingletonErasedRaw Q qW hqlen qroot hqsingle

noncomputable def GramWholeOffcoreSampleInterval.unitErasedPattern :
    GramWickPattern (k-I.length-1) :=
  gramOriginalSingletonErasedPattern Q qW hqlen qroot hqsingle

noncomputable def GramWholeOffcoreSampleInterval.unitErasedPairing :
    GramPatternPairing (I.unitErasedPattern p W hmin hk a B hBS hB hS) :=
  gramOriginalSingletonErasedPairing Q qW hqlen qroot hqsingle

noncomputable def GramWholeOffcoreSampleInterval.unitOrientation : Equiv.Perm (Fin 2) :=
  gramOriginalSingletonOrientation Q qW hqlen qroot hqsingle

 theorem GramWholeOffcoreSampleInterval.unitErasedPairing_raw :
    (I.unitErasedPairing p W hmin hk a B hBS hB hS).val=
      I.unitErasedRaw p W hmin hk a B hBS hB hS :=
  gramOriginalSingletonErasedPairing_raw Q qW hqlen qroot hqsingle

 theorem GramWholeOffcoreSampleInterval.unitErasedPairing_minimal :
    gramMinimalPattern (I.unitErasedPairing p W hmin hk a B hBS hB hS)=
      I.unitErasedPattern p W hmin hk a B hBS hB hS :=
  gramOriginalSingletonErasedPairing_minimal Q qW hqlen qroot hqsingle

/-- Actual original-color reconstruction, including the empty M0 word. -/
 theorem GramWholeOffcoreSampleInterval.unit_rebuild_raw :
    gramClosedIntervalGlue hk I.start (Nat.le_of_lt I.length_lt)
      (I.pairing p W hk a (.inl B) hBS hB hS).val
      (gramOriginalSingletonReinsert hqlen qroot
        (I.unitOrientation p W hmin hk a B hBS hB hS)
        (I.unitErasedRaw p W hmin hk a B hBS hB hS))=W.val := by
  have h := gramOriginalSingletonErasedRaw_reinsert Q qW hqlen qroot hqsingle
  change gramOriginalSingletonReinsert hqlen qroot
    (I.unitOrientation p W hmin hk a B hBS hB hS)
    (I.unitErasedRaw p W hmin hk a B hBS hB hS)=(V).val at h
  rw [h]
  exact I.rebuild_raw p W hk a (.inl B) hBS hB hS

 theorem GramWholeOffcoreSampleInterval.unit_erasure_decreases :
    k-I.length-1< k := by
  have h := I.length_lt
  omega

include W hmin hBS hB hS in
 theorem GramWholeOffcoreSampleInterval.unit_erased_length_positive :
    0< k-I.length-1 := by
  have h := hqlen
  omega

include hmin in
 theorem GramWholeOffcoreSampleInterval.unit_deficit_eq (hn0 : 0< I.length) :
    gramDimensionDeficit p=
      gramDimensionDeficit (I.unitErasedPattern p W hmin hk a B hBS hB hS) := by
  exact (I.deficit_eq_exterior p W hmin hk a (.inl B) hBS hB hS hn0).trans
    (gramOriginalSingletonErasedPattern_deficit Q qW hqlen qroot hqsingle rfl)

include hmin in
 theorem GramWholeOffcoreSampleInterval.unit_weight_factorization
    (hn0 : 0< I.length) (d m : ℕ) :
    gramGeneratedColorWeight W.val d m=
      gramRootedGeneratedColorWeight (I.pairing p W hk a (.inl B) hBS hB hS).val hn0 d m*
        (((m : ℝ)*(d : ℝ)⁻¹^2)*
          gramGeneratedColorWeight (I.unitErasedRaw p W hmin hk a B hBS hB hS) d m) := by
  have h := gramOriginalSingletonErased_weight Q qW hqlen qroot hqsingle rfl d m
  change gramGeneratedColorWeight (V).val d m=
    ((m : ℝ)*(d : ℝ)⁻¹^2)*
      gramGeneratedColorWeight (I.unitErasedRaw p W hmin hk a B hBS hB hS) d m at h
  rw [I.generated_weight_factorization p W hmin hk a (.inl B) hBS hB hS hn0 d m,h]

include hmin in
 theorem GramWholeOffcoreSampleInterval.unit_signed_weight_factorization
    (hn0 : 0< I.length) (d m : ℕ) (f : ℤ→ℝ) :
    gramGeneratedColorWeight W.val d m*f (gramDimensionDeficit p)=
      gramRootedGeneratedColorWeight (I.pairing p W hk a (.inl B) hBS hB hS).val hn0 d m*
        (((m : ℝ)*(d : ℝ)⁻¹^2)*
          (gramGeneratedColorWeight (I.unitErasedRaw p W hmin hk a B hBS hB hS) d m*
            f (gramDimensionDeficit (I.unitErasedPattern p W hmin hk a B hBS hB hS)))) := by
  rw [I.unit_weight_factorization p W hmin hk a B hBS hB hS hn0 d m,
    I.unit_deficit_eq p W hmin hk a B hBS hB hS hn0]
  ring

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `sample_unit_weight` -/

section

/-! # Exact whole-unit weight, including the genuine M0 constant

An empty removed tree contributes one. Every nonempty tree contributes
its actual rooted generated color weight. Both cases have the same
retained singleton factor and exact signed-deficit weight identity.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

section
variable {k : ℕ} (p : GramWickPattern k) (W : GramPatternPairing p)
variable (hmin : gramMinimalPattern W=p) (hk : 0< k) (a : Fin k)
variable (B : GramIntrinsicCleanBlocks p)
variable (hBS : (gramIntrinsicDamagedGraph p).Adj (.inr (.inl B)) (.inl (Quotient.mk p.sample a)))
variable (hB : GramIntrinsicBridgeCore p (.inr (.inl B)))
variable (hS : ¬GramIntrinsicBridgeCore p (.inl (Quotient.mk p.sample a)))
variable (I : GramWholeOffcoreSampleInterval p hk a (.inl B))

local notation "V" => I.exteriorPairing p W hk a (Sum.inl B) hBS hB hS
local notation "Q" => gramMinimalPattern V
local notation "qW" => gramMinimalPairing V
local notation "hqlen" => I.exterior_length_two_le p W hk a B hBS hB hS hmin
local notation "qroot" => (Fin.mk 0 (Nat.sub_pos_of_lt I.length_lt) : Fin (k-I.length))
local notation "hqsingle" => I.exterior_root_singleton p W hk a B hBS hB hS

noncomputable def GramWholeOffcoreSampleInterval.localUnitWeight (d m : ℕ) : ℝ :=
  if hn0 : 0< I.length then
    gramRootedGeneratedColorWeight (I.pairing p W hk a (.inl B) hBS hB hS).val hn0 d m
  else 1

 theorem GramWholeOffcoreSampleInterval.unit_deficit_eq_all :
    gramDimensionDeficit p=
      gramDimensionDeficit (I.unitErasedPattern p W hmin hk a B hBS hB hS) := by
  by_cases hn0 : 0< I.length
  · exact I.unit_deficit_eq p W hmin hk a B hBS hB hS hn0
  · have hzero : I.length=0 := by omega
    have he := gramLocalExteriorPairing_empty_deficit p W hmin hk I.start
      (Nat.le_of_lt I.length_lt) (Nat.sub_pos_of_lt I.length_lt) I.closes
      (I.mate_closed p W hk a (.inl B) hBS hB hS) hzero
    exact he.symm.trans
      (gramOriginalSingletonErasedPattern_deficit Q qW hqlen qroot hqsingle rfl)

 theorem GramWholeOffcoreSampleInterval.unit_weight_factorization_all (d m : ℕ) :
    gramGeneratedColorWeight W.val d m=
      I.localUnitWeight p W hk a B hBS hB hS d m*
        (((m : ℝ)*(d : ℝ)⁻¹^2)*
          gramGeneratedColorWeight (I.unitErasedRaw p W hmin hk a B hBS hB hS) d m) := by
  by_cases hn0 : 0< I.length
  · rw [GramWholeOffcoreSampleInterval.localUnitWeight,dite_eq_left hn0]
    exact I.unit_weight_factorization p W hmin hk a B hBS hB hS hn0 d m
  · have hzero : I.length=0 := by omega
    have he := gramLocalExteriorPairing_empty_weight p W hmin hk I.start
      (Nat.le_of_lt I.length_lt) I.closes
      (I.mate_closed p W hk a (.inl B) hBS hB hS) hzero d m
    have hs := gramOriginalSingletonErased_weight Q qW hqlen qroot hqsingle rfl d m
    change gramGeneratedColorWeight (V).val d m=
      ((m : ℝ)*(d : ℝ)⁻¹^2)*
        gramGeneratedColorWeight (I.unitErasedRaw p W hmin hk a B hBS hB hS) d m at hs
    rw [GramWholeOffcoreSampleInterval.localUnitWeight,dite_eq_right hn0,one_mul,←he]
    exact hs

 theorem GramWholeOffcoreSampleInterval.unit_signed_weight_factorization_all
    (d m : ℕ) (f : ℤ→ℝ) :
    gramGeneratedColorWeight W.val d m*f (gramDimensionDeficit p)=
      I.localUnitWeight p W hk a B hBS hB hS d m*
        (((m : ℝ)*(d : ℝ)⁻¹^2)*
          (gramGeneratedColorWeight (I.unitErasedRaw p W hmin hk a B hBS hB hS) d m*
            f (gramDimensionDeficit (I.unitErasedPattern p W hmin hk a B hBS hB hS)))) := by
  rw [I.unit_weight_factorization_all p W hmin hk a B hBS hB hS d m,
    I.unit_deficit_eq_all p W hmin hk a B hBS hB hS]
  ring

end
end EllipsoidFitting.Graph.CompressedLiftGram

end
