import graph.offdiag.gram.closed.interval_singleton_root
import graph.offdiag.gram.sample.bridge
import graph.offdiag.gram.all.core
import graph.offdiag.gram.cyclic.unit_erasure
import graph.offdiag.gram.safe.unit
import graph.offdiag.gram.safe.unit_forward
import graph.offdiag.gram.core.path_endpoint_ports
import graph.offdiag.gram.intrinsic.cyclic_ports

/-!
# Pivot erasure

This module collects the following parts, each in its own section:

- `bridge_root_degree`: The real core-side bridge interval leaves one original root position
- `pivot_erasure`: Actual safe erasure chosen from a long clean-strip pivot
-/

/-! ## `bridge_root_degree` -/

section

/-! # The real core-side bridge interval leaves one original root position -/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof
noncomputable local instance cleanBridgeRootQuotientFintype {A : Type*} [Finite A]
    (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

private theorem gramFarBlock_adjacent_root_eq {k : ℕ} (p : GramWickPattern k)
    (S : Quotient p.sample) (B : GramIntrinsicCleanBlocks p)
    (hbridge : (gramIntrinsicDamagedGraph p).IsBridge s(Sum.inl S,Sum.inr (Sum.inl B)))
    (C : GramIntrinsicDamagedBlock p)
    (hC : GramIntrinsicFarComponent p (.inl S) (.inr (.inl B)) (.inr C))
    (hCS : (gramIntrinsicDamagedGraph p).Adj (.inr C) (.inl S)) : C=.inl B := by
  have he : s(Sum.inr C,Sum.inl S)=s(Sum.inl S,Sum.inr (Sum.inl B)) := by
    by_contra hn
    have hd : ((gramIntrinsicDamagedGraph p).deleteEdges {s(Sum.inl S,Sum.inr (Sum.inl B))}).Adj
        (.inr C) (.inl S) := SimpleGraph.deleteEdges_adj.mpr
      ⟨hCS,by simpa only [Set.mem_singleton_iff] using hn⟩
    exact gramSampleBridgeFar_root_not_mem p (.inl S) (.inr (.inl B)) hbridge
      (hC.trans hd.reachable)
  rcases Sym2.eq_iff.mp he with ⟨hbad,_⟩|⟨hCB,_⟩
  · cases hbad
  · exact Sum.inr.inj hCB

/-- Every original endpoint at the outside root belongs to the unique
clean cut block, so the full far union has at most its two incidences. -/
 theorem gramIntrinsicCleanBridgeRoot_degree_le_two {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (S : Quotient p.sample) (B : GramIntrinsicCleanBlocks p)
    (hSB : (gramIntrinsicDamagedGraph p).Adj (.inl S) (.inr (.inl B)))
    (hbridge : (gramIntrinsicDamagedGraph p).IsBridge s(Sum.inl S,Sum.inr (Sum.inl B))) :
    gramSampleDegree p (gramIntrinsicFarEdges p (.inl S) (.inr (.inl B))) S≤2 := by
  let F := gramIntrinsicFarEdges p (.inl S) (.inr (.inl B))
  have keep (e : Fin k) (he : e∈F)
      (hroot : Quotient.mk p.sample e=S ∨ Quotient.mk p.sample (nextIndex e)=S) :
      e∈gramIntrinsicCleanBlockEdges p B := by
    let C := gramIntrinsicDamagedBlockOfEdge p e
    have hC : GramIntrinsicFarComponent p (.inl S) (.inr (.inl B)) (.inr C) :=
      (mem_gramIntrinsicFarEdges_iff_blockOfEdge p W _ _ e).mp he
    have hpos : 0< gramSampleDegree p (gramIntrinsicDamagedBlockEdges p C) S := by
      rcases hroot with hs|ht
      · have h := gramSampleDegree_source_pos p _ e (gramIntrinsicDamagedBlockOfEdge_mem p e)
        rw [hs] at h
        exact h
      · have h := gramSampleDegree_target_pos p _ e (gramIntrinsicDamagedBlockOfEdge_mem p e)
        rw [ht] at h
        exact h
    have hCS : (gramIntrinsicDamagedGraph p).Adj (.inr C) (.inl S) :=
      (mem_gramActiveSamples p _ _).mpr hpos
    have hCB := gramFarBlock_adjacent_root_eq p S B hbridge C hC hCS
    have hm := gramIntrinsicDamagedBlockOfEdge_mem p e
    change e∈gramIntrinsicDamagedBlockEdges p C at hm
    rw [hCB] at hm
    exact hm
  have hle : gramSampleDegree p F S≤ gramSampleDegree p (gramIntrinsicCleanBlockEdges p B) S := by
    unfold gramSampleDegree
    apply Finset.sum_le_sum
    intro e _
    by_cases he : e∈F
    · by_cases hb : e∈gramIntrinsicCleanBlockEdges p B
      · simp only [he,hb,ite_true]
        exact le_rfl
      · have hs : Quotient.mk p.sample e≠S := fun h => hb (keep e he (Or.inl h))
        have ht : Quotient.mk p.sample (nextIndex e)≠S := fun h => hb (keep e he (Or.inr h))
        simp only [he,hb,hs,ht,ite_true,ite_false,zero_add]
        exact le_rfl
    · simp only [he,ite_false]
      exact Nat.zero_le _
  have hp : 0< gramSampleDegree p (gramIntrinsicCleanBlockEdges p B) S :=
    (mem_gramActiveSamples p _ _).mp hSB
  have htwo : gramSampleDegree p (gramIntrinsicCleanBlockEdges p B) S=2 := by
    rcases gramIntrinsicCleanBlockEdges_degree_zero_or_two p B S with h|h
    · omega
    · exact h
  exact htwo ▸ hle

/-- Apply the genuine cut-degree bound to the same original restricted mate.
No singleton, generated-kernel equality, or local deficit is supplied. -/
 theorem gramCleanBridgeClosedInterval_generated_root_singleton {k n : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0< k)
    (b : Fin k) (hn : n≤ k) (hn0 : 0< n) (a : Fin k) (B : GramIntrinsicCleanBlocks p)
    (hSB : (gramIntrinsicDamagedGraph p).Adj (.inl (Quotient.mk p.sample a)) (.inr (.inl B)))
    (hbridge : (gramIntrinsicDamagedGraph p).IsBridge s(Sum.inl (Quotient.mk p.sample a),Sum.inr (Sum.inl B)))
    (hstart : p.sample.r b a) (hclose : p.sample.r (gramChronologicalEdgeAt hk b n) b)
    (hE : gramLocalCyclicEdges hk b hn=
      gramIntrinsicFarEdges p (.inl (Quotient.mk p.sample a)) (.inr (.inl B)))
    (V : GramPatternPairing (gramLocalClosedPattern p hk b hn)) :
    ∀j : Fin n,(gramSampleSetoid V.val).r (⟨0,hn0⟩ : Fin n) j → j=⟨0,hn0⟩ := by
  have hd := gramIntrinsicCleanBridgeRoot_degree_le_two p W (Quotient.mk p.sample a) B hSB hbridge
  rw [←hE] at hd
  have hroot : Quotient.mk p.sample b=Quotient.mk p.sample a := Quotient.sound hstart
  rw [←hroot] at hd
  exact gramLocalClosedPairing_generated_root_singleton p hk b hn hn0 hclose hd V

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `pivot_erasure` -/

section

/-! # Actual safe erasure chosen from a long clean-strip pivot

The original full-neighbor data construct the literal cyclic chart.
Its computed retained sample is the other original neighbor of the unit,
so the proven no-fold property gives genuine old intrinsic cleanliness.
Unconditional old protected-core reflection then proves that a real
all-core input has an all-core erased minimum. No old-core, alignment or
old-clean hypothesis is supplied to this construction.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance cleanPivotErasureQuotientFintype
    {Y : Type*} [Finite Y] (r : Setoid Y) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance cleanPivotErasureCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

namespace GramCleanLongStripPivot
variable {k : ℕ} {p : GramWickPattern (k+2)} {C : GramIntrinsicCoreSegmentClass p}
  (P : GramCleanLongStripPivot p C)

noncomputable def chart : GramCyclicUnitChart p P.N P.X :=
  GramCyclicUnitChart.ofTwoCleanNeighbors p P.B P.N P.block_ne P.X P.full_neighbors P.unit_card

noncomputable abbrev rotatedRetainedSample : Quotient P.chart.rotatedPattern.sample :=
  (p.cyclicSampleEquiv P.chart.rotation).symm P.S

 theorem rotatedRetainedSample_ne : P.rotatedRetainedSample≠P.chart.rotatedSample := by
  intro h
  exact P.sample_ne ((p.cyclicSampleEquiv P.chart.rotation).symm.injective h)

 theorem rotatedRetainedSample_mem_unit :
    P.rotatedRetainedSample∈gramActiveSamples P.chart.rotatedPattern
      (gramIntrinsicCleanBlockEdges P.chart.rotatedPattern P.chart.rotatedBlock) := by
  have h := P.left_adj
  change (gramIntrinsicDamagedGraph p).Adj P.s.val P.n.val at h
  rw [P.sample_left,P.block_unit] at h
  exact gramIntrinsicCleanBlock_cyclicPullback_active p P.chart.rotation
    (gramSingletonRotation_next P.chart.retained) P.N P.S h

 theorem rotatedRetainedSample_inactive :
    P.rotatedRetainedSample∉gramActiveSamples P.chart.rotatedPattern
      (gramIntrinsicCleanBlockEdges P.chart.rotatedPattern (P.chart.rotatedOther P.B)) := by
  intro h
  have hm := (gramIntrinsicDamagedBlockCyclicEquiv_sample_mem p P.chart.rotation
    (gramSingletonRotation_next P.chart.retained)
    (.inl (P.chart.rotatedOther P.B)) P.rotatedRetainedSample).mp h
  apply P.no_fold
  change p.cyclicSampleEquiv P.chart.rotation
      ((p.cyclicSampleEquiv P.chart.rotation).symm P.S)∈
    gramActiveSamples p (gramIntrinsicCleanBlockEdges p
      (gramIntrinsicCleanBlockCyclicEquiv p P.chart.rotation
        (gramSingletonRotation_next P.chart.retained)
        ((gramIntrinsicCleanBlockCyclicEquiv p P.chart.rotation
          (gramSingletonRotation_next P.chart.retained)).symm P.B))) at hm
  simpa only [Equiv.apply_symm_apply] using hm

variable (W : GramPatternPairing p) (hmin : gramMinimalPattern W=p)

/-- The exact no-fold predicate required by the aligned safe inverse is
derived from the original pivot, after its actual cyclic rotation. -/
 theorem retained_inactive :
    GramSafeUnitErasure.retainedSample P.chart.layout P.chart.rotatedPattern
      (P.chart.rotatedPairing W) (P.chart.rotatedPairing_minimal W hmin)
      (P.chart.rotatedOther P.B) P.chart.rotatedBlock (P.chart.rotatedOther_ne P.B P.block_ne)
      P.chart.rotatedSample (P.chart.rotatedNeighbors P.B P.full_neighbors)
      P.chart.edges_eq P.chart.boundary∉
    gramActiveSamples P.chart.rotatedPattern
      (gramIntrinsicCleanBlockEdges P.chart.rotatedPattern (P.chart.rotatedOther P.B)) := by
  have h := GramSafeUnitErasure.other_N_sample_eq_retained P.chart.layout P.chart.rotatedPattern
    (P.chart.rotatedPairing W) (P.chart.rotatedPairing_minimal W hmin)
    (P.chart.rotatedOther P.B) P.chart.rotatedBlock (P.chart.rotatedOther_ne P.B P.block_ne)
    P.chart.rotatedSample (P.chart.rotatedNeighbors P.B P.full_neighbors)
    P.chart.edges_eq P.chart.boundary P.rotatedRetainedSample
    P.rotatedRetainedSample_ne P.rotatedRetainedSample_mem_unit
  exact h ▸ P.rotatedRetainedSample_inactive

/-- The retained declared coordinate pair is a real intrinsic old block,
not an annotation assumed clean after contraction. -/
noncomputable def oldBlock : GramIntrinsicCleanBlocks (P.chart.erasedPattern W) :=
  GramSafeUnitErasure.oldBlock P.chart.layout P.chart.rotatedPattern
    (P.chart.rotatedPairing W) (P.chart.rotatedPairing_minimal W hmin)
    (P.chart.rotatedOther P.B) P.chart.rotatedBlock (P.chart.rotatedOther_ne P.B P.block_ne)
    P.chart.rotatedSample (P.chart.rotatedNeighbors P.B P.full_neighbors)
    P.chart.edges_eq P.chart.boundary (P.retained_inactive W hmin)

include hmin in
/-- A genuine all-core input stays all-core after this safe actual
contraction. Reflection of old vertices uses the exact rebuilt raw word. -/
 theorem erased_all_core
    (hfull : ∀v : GramIntrinsicDamagedVertex p,GramIntrinsicBridgeCore p v) :
    ∀v : GramIntrinsicDamagedVertex (P.chart.erasedPattern W),
      GramIntrinsicBridgeCore (P.chart.erasedPattern W) v := by
  have hrot : ∀v : GramIntrinsicDamagedVertex P.chart.rotatedPattern,
      GramIntrinsicBridgeCore P.chart.rotatedPattern v := by
    intro v
    exact (gramIntrinsicBridgeCore_cyclic_iff p P.chart.rotation
      (gramSingletonRotation_next P.chart.retained) v).mpr (hfull _)
  have hforward : ∀v : GramIntrinsicDamagedVertex
      (GramSafeUnitErasure.forwardPattern P.chart.layout P.chart.rotatedPattern
        (P.chart.rotatedPairing W) (P.chart.rotatedPairing_minimal W hmin)
        (P.chart.rotatedOther P.B) P.chart.rotatedBlock (P.chart.rotatedOther_ne P.B P.block_ne)
        P.chart.rotatedSample (P.chart.rotatedNeighbors P.B P.full_neighbors)
        P.chart.edges_eq P.chart.boundary (P.retained_inactive W hmin)),
      GramIntrinsicBridgeCore _ v := by
    rw [GramSafeUnitErasure.forwardPattern_eq]
    exact hrot
  exact gramCorePath_all_core_old_of_inserted
    (gramCorePathRestrictedOldEnvelope P.chart.layout P.chart.rotatedPattern)
    (gramCorePathRestrictedOldEnvelopePairing P.chart.layout P.chart.rotatedPattern
      (P.chart.rotatedPairing W) P.chart.rotatedBlock P.chart.edges_eq)
    (P.oldBlock W hmin)
    (GramSafeUnitErasure.retainedPair P.chart.layout P.chart.rotatedPattern
      (P.chart.rotatedPairing W) (P.chart.rotatedPairing_minimal W hmin)
      (P.chart.rotatedOther P.B) P.chart.rotatedBlock (P.chart.rotatedOther_ne P.B P.block_ne)
      P.chart.rotatedSample (P.chart.rotatedNeighbors P.B P.full_neighbors)
      P.chart.edges_eq P.chart.boundary).sampleClass
    (GramSafeUnitErasure.oldBoundary P.chart.layout P.chart.rotatedPattern
      (P.chart.rotatedPairing W) (P.chart.rotatedPairing_minimal W hmin)
      (P.chart.rotatedOther P.B) P.chart.rotatedBlock (P.chart.rotatedOther_ne P.B P.block_ne)
      P.chart.rotatedSample (P.chart.rotatedNeighbors P.B P.full_neighbors)
      P.chart.edges_eq P.chart.boundary (P.retained_inactive W hmin))
    (P.chart.permutation W) hforward

end GramCleanLongStripPivot
end EllipsoidFitting.Graph.CompressedLiftGram

end
