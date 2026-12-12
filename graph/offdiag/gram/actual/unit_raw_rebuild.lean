import graph.offdiag.gram.physical_boundary_mates
import graph.offdiag.gram.restricted.opposite_pair
import graph.offdiag.gram.clean.two_edge_permutation_independent
import graph.offdiag.gram.core.path_state_flip

/-!
# Unit raw rebuild

This module collects the following parts, each in its own section:

- `erasure_chart_sides`: Actual side alignment at a two-clean-neighbor erasure
- `unit_raw_rebuild`: Genuine raw reconstruction in the retained endpoint chart
-/

/-! ## `erasure_chart_sides` -/

section

/-! # Actual side alignment at a two-clean-neighbor erasure

When the two erased edges share a literal gap, their common chronological
sample cannot be the fresh two-neighbor sample: that would backtrack in N.
Consequently the retained opposite endpoints have exactly the required
incoming-before-outgoing side pattern. No side/kernel premise is supplied.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance actualErasureChartQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

private theorem erasureSide_fin_two_cases (j : Fin 2) : j=0 ∨ j=1 := by
  by_cases h : j=0
  · exact Or.inl h
  · right
    apply Fin.ext
    have hn : j.val≠0 := fun hh => h (Fin.ext hh)
    have hj := j.isLt
    omega

noncomputable def gramCorePathRetainedSide {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (p : GramWickPattern (k+2)) (W : GramPatternPairing p) (N : GramIntrinsicCleanBlocks p)
    (hN : gramIntrinsicCleanBlockEdges p N={FiniteDoubleGap.left L,FiniteDoubleGap.right L})
    (X : Quotient p.sample) (A : GramCorePathBoundary p N X) (j : Fin 2) : Fin 2 :=
  gramCorePathSidePerm (gramCorePathFreshBoundarySide L p W N hN X A j) 1

theorem gramTwoCleanNeighbors_equal_gap_sample_ne {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (p : GramWickPattern (k+2)) (W : GramPatternPairing p) (hmin : gramMinimalPattern W=p)
    (B N : GramIntrinsicCleanBlocks p) (hne : B≠N) (X : Quotient p.sample)
    (hneighbors : (gramIntrinsicDamagedGraph p).neighborFinset (.inl X)=
      {Sum.inr (Sum.inl B),Sum.inr (Sum.inl N)})
    (hN : gramIntrinsicCleanBlockEdges p N={FiniteDoubleGap.left L,FiniteDoubleGap.right L})
    (hg : L.leftGap=L.rightGap) :
    Quotient.mk p.sample (FiniteDoubleGap.right L)≠X := by
  intro hi
  have hprev : gramPrevIndex (FiniteDoubleGap.right L)=FiniteDoubleGap.left L := by
    apply traceNextIndex_injective
    rw [gram_next_prev,FiniteDoubleGap.next_left,ite_eq_left hg]
  have hout : FiniteDoubleGap.right L∈gramIntrinsicCleanBlockEdges p N := by
    rw [hN]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hin : gramPrevIndex (FiniteDoubleGap.right L)∈gramIntrinsicCleanBlockEdges p N := by
    rw [hprev,hN]
    exact Finset.mem_insert_self _ _
  have hd := gramIntrinsicCleanBlockEdges_disjoint p B N hne
  rcases gramTwoCleanNeighbors_corner p W hmin B N hne X hneighbors (FiniteDoubleGap.right L) hi with h|h
  · exact (Finset.disjoint_left.mp hd) h.1 hout
  · exact (Finset.disjoint_left.mp hd) h.2 hin

theorem gramCorePathFreshSide_equal_gap {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (p : GramWickPattern (k+2)) (W : GramPatternPairing p) (hmin : gramMinimalPattern W=p)
    (B N : GramIntrinsicCleanBlocks p) (hne : B≠N) (X : Quotient p.sample)
    (hneighbors : (gramIntrinsicDamagedGraph p).neighborFinset (.inl X)=
      {Sum.inr (Sum.inl B),Sum.inr (Sum.inl N)})
    (hN : gramIntrinsicCleanBlockEdges p N={FiniteDoubleGap.left L,FiniteDoubleGap.right L})
    (A : GramCorePathBoundary p N X) (hg : L.leftGap=L.rightGap) :
    gramCorePathFreshBoundarySide L p W N hN X A 0=0 ∧
      gramCorePathFreshBoundarySide L p W N hN X A 1=1 := by
  let sx := gramCorePathFreshBoundarySide L p W N hN X A
  have hnot := gramTwoCleanNeighbors_equal_gap_sample_ne L p W hmin B N hne X hneighbors hN hg
  change sx 0=0 ∧ sx 1=1
  constructor
  · rcases erasureSide_fin_two_cases (sx 0) with h0|h0
    · exact h0
    · exfalso
      apply hnot
      have hs := gramCorePathFreshBoundarySide_sample L p W N hN X A 0
      change gramSampleEndpointClass p (FiniteDoubleGap.edgeEquiv L (.inr (0 : Fin 2)),sx 0)=X at hs
      rw [FiniteDoubleGap.edgeEquiv_left,h0] at hs
      simpa [gramSampleEndpointClass,FiniteDoubleGap.next_left,hg] using hs
  · rcases erasureSide_fin_two_cases (sx 1) with h1|h1
    · exfalso
      apply hnot
      have hs := gramCorePathFreshBoundarySide_sample L p W N hN X A 1
      change gramSampleEndpointClass p (FiniteDoubleGap.edgeEquiv L (.inr (1 : Fin 2)),sx 1)=X at hs
      rw [FiniteDoubleGap.edgeEquiv_right,h1] at hs
      simpa [gramSampleEndpointClass] using hs
    · exact h1

/-- This is the real equal-gap input needed by the literal old chart. -/
theorem gramCorePathRetainedSide_equal_gap {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (p : GramWickPattern (k+2)) (W : GramPatternPairing p) (hmin : gramMinimalPattern W=p)
    (B N : GramIntrinsicCleanBlocks p) (hne : B≠N) (X : Quotient p.sample)
    (hneighbors : (gramIntrinsicDamagedGraph p).neighborFinset (.inl X)=
      {Sum.inr (Sum.inl B),Sum.inr (Sum.inl N)})
    (hN : gramIntrinsicCleanBlockEdges p N={FiniteDoubleGap.left L,FiniteDoubleGap.right L})
    (A : GramCorePathBoundary p N X) (hg : L.leftGap=L.rightGap) :
    gramCorePathRetainedSide L p W N hN X A 0=1 ∧ gramCorePathRetainedSide L p W N hN X A 1=0 := by
  have hs := gramCorePathFreshSide_equal_gap L p W hmin B N hne X hneighbors hN A hg
  simp [gramCorePathRetainedSide,gramCorePathSidePerm_one,hs.1,hs.2]

/-- Genuine generated specialization; no minimum equality is supplied. -/
theorem gramGeneratedCorePathRetainedSide_equal_gap {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (p : GramWickPattern (k+2)) (W : GramPatternPairing p)
    (B N : GramIntrinsicCleanBlocks (gramMinimalPattern W)) (hne : B≠N)
    (X : Quotient (gramMinimalPattern W).sample)
    (hneighbors : (gramIntrinsicDamagedGraph (gramMinimalPattern W)).neighborFinset (.inl X)=
      {Sum.inr (Sum.inl B),Sum.inr (Sum.inl N)})
    (hN : gramIntrinsicCleanBlockEdges (gramMinimalPattern W) N=
      {FiniteDoubleGap.left L,FiniteDoubleGap.right L})
    (A : GramCorePathBoundary (gramMinimalPattern W) N X) (hg : L.leftGap=L.rightGap) :
    gramCorePathRetainedSide L (gramMinimalPattern W) (gramMinimalPairing W) N hN X A 0=1 ∧
      gramCorePathRetainedSide L (gramMinimalPattern W) (gramMinimalPairing W) N hN X A 1=0 :=
  gramCorePathRetainedSide_equal_gap L (gramMinimalPattern W) (gramMinimalPairing W) rfl
    B N hne X hneighbors hN A hg

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `unit_raw_rebuild` -/

section

/-! # Genuine raw reconstruction in the retained endpoint chart

The original clean two-edge unit derives the real permutation and side
array. Simultaneously flipping its two endpoint states preserves every
raw mate, so the same original W is rebuilt in the retained opposite-pair
chart. The actual old proper pairing has precisely the restricted raw
value. No old intrinsic clean support or sample-kernel premise is used.
A literal Layout leaves the last edge old; wrapping pairs require reindexing.
-/

namespace EllipsoidFitting.Graph.CompressedLiftGram

/-- This is equality of the full original colored mate permutations. -/
theorem gramActualUnitRaw_rebuild_retained {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (p : GramWickPattern (k+2)) (W : GramPatternPairing p) (N : GramIntrinsicCleanBlocks p)
    (hN : gramIntrinsicCleanBlockEdges p N={FiniteDoubleGap.left L,FiniteDoubleGap.right L})
    (X : Quotient p.sample) (A : GramCorePathBoundary p N X) :
    W.val=gramCorePathInsert L (gramCorePathRetainedSide L p W N hN X A)
      (gramCorePathFreshPermutation L p W N hN X A) (gramCorePathRestrictedOldRaw L p W N hN) := by
  exact (gramCorePathFreshRaw_rebuild L p W N hN X A).trans
    (gramCorePathInsert_flipSides L (gramCorePathFreshBoundarySide L p W N hN X A)
      (gramCorePathFreshPermutation L p W N hN X A) (gramCorePathRestrictedOldRaw L p W N hN)).symm

/-- The reconstructed old raw is the value of the genuine generated proper
old pairing; no freely chosen old graph or old minimum is supplied. -/
theorem gramActualUnitProperRaw_rebuild_retained {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (p : GramWickPattern (k+2)) (W : GramPatternPairing p) (N : GramIntrinsicCleanBlocks p)
    (hN : gramIntrinsicCleanBlockEdges p N={FiniteDoubleGap.left L,FiniteDoubleGap.right L})
    (X : Quotient p.sample) (A : GramCorePathBoundary p N X) :
    W.val=gramCorePathInsert L (gramCorePathRetainedSide L p W N hN X A)
      (gramCorePathFreshPermutation L p W N hN X A) (gramCorePathRestrictedOldPairing L p W N hN).val := by
  rw [gramCorePathRestrictedOldPairing_val]
  exact gramActualUnitRaw_rebuild_retained L p W N hN X A

end EllipsoidFitting.Graph.CompressedLiftGram

end
