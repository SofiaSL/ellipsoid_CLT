import graph.offdiag.gram.cyclic.permutation_uniqueness
import graph.offdiag.gram.fresh.core_source_ports
import graph.offdiag.gram.rooted.local_word_family
import graph.offdiag.gram.intrinsic.cyclic_ports
import graph.offdiag.gram.clean.two_edge_permutation_independent

/-!
# Unit chart

This module collects the following parts, each in its own section:

- `singleton_erasure`: Genuine original singleton erasure at any chronological position
- `unit_chart`: A genuine cyclic chart for an arbitrary clean two-edge unit
-/

/-! ## `singleton_erasure` -/

section

/-! # Genuine original singleton erasure at any chronological position -/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

 def gramSingletonRotation {n : ℕ} (i : Fin (n+2)) : Equiv.Perm (Fin (n+2)) :=
  finCycle (nextIndex i)

 theorem gramSingletonRotation_next {n : ℕ} (i j : Fin (n+2)) :
    gramSingletonRotation i (nextIndex j)=nextIndex (gramSingletonRotation i j) :=
  finCycle_nextIndex _ _

 theorem gramSingletonRotation_last {n : ℕ} (i : Fin (n+2)) :
    gramSingletonRotation i (Fin.last (n+1))=i := by
  have hl : Fin.last (n+1)=-(1 : Fin (n+2)) :=
    neg_eq_iff_eq_neg.mp (Fin.neg_last (n+1))
  simp only [gramSingletonRotation,finCycle_apply,nextIndex_eq_add_one,hl]
  abel

 theorem gramSingletonRotation_preserves_singleton {n : ℕ} (p : GramWickPattern (n+2))
    (i : Fin (n+2)) (hsingle : ∀j,p.sample.r i j → j=i) :
    ∀j,(p.cyclicReindex (gramSingletonRotation i)).sample.r (Fin.last (n+1)) j →
      j=Fin.last (n+1) := by
  intro j hj
  change p.sample.r (gramSingletonRotation i (Fin.last (n+1))) (gramSingletonRotation i j) at hj
  rw [gramSingletonRotation_last] at hj
  apply (gramSingletonRotation i).injective
  rw [gramSingletonRotation_last]
  exact hsingle _ hj

section
variable {n : ℕ} (p : GramWickPattern (n+2)) (W : GramPatternPairing p)
variable (i : Fin (n+2)) (hsingle : ∀j,p.sample.r i j → j=i)

noncomputable def gramCyclicSingletonErasedRaw : GramRawPairing (n+1) :=
  gramFreshSingletonErasedRaw (p.cyclicReindex (gramSingletonRotation i))
    (gramPatternPairingReindex W (gramSingletonRotation i) (gramSingletonRotation_next i))
    (gramSingletonRotation_preserves_singleton p i hsingle)

noncomputable def gramCyclicSingletonErasedPattern : GramWickPattern (n+1) :=
  gramFreshSingletonErasedPattern (p.cyclicReindex (gramSingletonRotation i))
    (gramPatternPairingReindex W (gramSingletonRotation i) (gramSingletonRotation_next i))
    (gramSingletonRotation_preserves_singleton p i hsingle)

noncomputable def gramCyclicSingletonErasedPairing : GramPatternPairing
    (gramCyclicSingletonErasedPattern p W i hsingle) :=
  gramFreshSingletonErasedPairing (p.cyclicReindex (gramSingletonRotation i))
    (gramPatternPairingReindex W (gramSingletonRotation i) (gramSingletonRotation_next i))
    (gramSingletonRotation_preserves_singleton p i hsingle)

@[simp] theorem gramCyclicSingletonErasedPairing_minimal :
    gramMinimalPattern (gramCyclicSingletonErasedPairing p W i hsingle)=
      gramCyclicSingletonErasedPattern p W i hsingle := rfl

noncomputable def gramCyclicSingletonErasureOrientation : Equiv.Perm (Fin 2) :=
  gramFreshRestrictionOrientation (p.cyclicReindex (gramSingletonRotation i))
    (gramPatternPairingReindex W (gramSingletonRotation i) (gramSingletonRotation_next i))
    (gramSingletonRotation_preserves_singleton p i hsingle)

/-- Reinserting the actual retained original orientation, then undoing the
literal cyclic rotation, recovers every original colored mate. -/
 theorem gramCyclicSingletonErasedRaw_reinsert :
    gramRawPairingReindex
      (gramFreshInsert n (gramCyclicSingletonErasureOrientation p W i hsingle)
        (gramCyclicSingletonErasedRaw p W i hsingle))
      (gramSingletonRotation i).symm=W.val := by
  have h := gramFreshSingletonErasedRaw_reinsert (p.cyclicReindex (gramSingletonRotation i))
    (gramPatternPairingReindex W (gramSingletonRotation i) (gramSingletonRotation_next i))
    (gramSingletonRotation_preserves_singleton p i hsingle)
  change gramFreshInsert n (gramCyclicSingletonErasureOrientation p W i hsingle)
    (gramCyclicSingletonErasedRaw p W i hsingle)=
      gramRawPairingReindex W.val (gramSingletonRotation i) at h
  rw [h,gramRawPairingReindex_symm]

 theorem gramCyclicSingletonErasedPattern_deficit (hmin : gramMinimalPattern W=p) :
    gramDimensionDeficit p=gramDimensionDeficit (gramCyclicSingletonErasedPattern p W i hsingle) := by
  have h := gramFreshSingletonErasedPattern_deficit (p.cyclicReindex (gramSingletonRotation i))
    (gramPatternPairingReindex W (gramSingletonRotation i) (gramSingletonRotation_next i))
    (gramSingletonRotation_preserves_singleton p i hsingle)
  have hrot := (gramMinimalConfigurationReindex (⟨p,W,hmin⟩ : GramMinimalConfiguration (n+2))
    (gramSingletonRotation i) (gramSingletonRotation_next i)).2.2
  change gramMinimalPattern (gramPatternPairingReindex W (gramSingletonRotation i)
    (gramSingletonRotation_next i))=p.cyclicReindex (gramSingletonRotation i) at hrot
  rw [hrot,gramDimensionDeficit_cyclicReindex] at h
  exact h

 theorem gramCyclicSingletonErased_weight (hmin : gramMinimalPattern W=p) (d m : ℕ) :
    gramGeneratedColorWeight W.val d m=
      ((m : ℝ)*(d : ℝ)⁻¹^2)*gramGeneratedColorWeight (gramCyclicSingletonErasedRaw p W i hsingle) d m := by
  have h := gramFreshSingletonErased_weight (p.cyclicReindex (gramSingletonRotation i))
    (gramPatternPairingReindex W (gramSingletonRotation i) (gramSingletonRotation_next i))
    (gramSingletonRotation_preserves_singleton p i hsingle) d m
  have hrot := gramMinimalColorWeight_reindex (⟨p,W,hmin⟩ : GramMinimalConfiguration (n+2))
    (gramSingletonRotation i) (gramSingletonRotation_next i) d m
  simp only [gramMinimalColorWeight_eq_generated] at hrot
  change gramGeneratedColorWeight (gramRawPairingReindex W.val (gramSingletonRotation i)) d m=
    gramGeneratedColorWeight W.val d m at hrot
  change gramGeneratedColorWeight (gramRawPairingReindex W.val (gramSingletonRotation i)) d m=
    ((m : ℝ)*(d : ℝ)⁻¹^2)*gramGeneratedColorWeight (gramCyclicSingletonErasedRaw p W i hsingle) d m at h
  rw [hrot] at h
  exact h

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `unit_chart` -/

section

/-! # A genuine cyclic chart for an arbitrary clean two-edge unit

A retained original edge is kept as part of the chart and is rotated to
literal last. Thus the actual erased support avoids last and determines
a real double-gap layout. Full sample-neighbor and clean-block relations
are transported by the actual cyclic graph isomorphism. No cyclic orbit
is assumed free, and no old intrinsic-clean status is asserted.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance cyclicUnitChartQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

theorem gramIntrinsicCleanBlock_cyclicPullback_edge_mem {n : ℕ} (p : GramWickPattern n)
    (e : Equiv.Perm (Fin n)) (he : ∀i,e (nextIndex i)=nextIndex (e i))
    (B : GramIntrinsicCleanBlocks p) (i : Fin n) :
    i∈gramIntrinsicCleanBlockEdges (p.cyclicReindex e)
      ((gramIntrinsicCleanBlockCyclicEquiv p e he).symm B) ↔ e i∈ gramIntrinsicCleanBlockEdges p B := by
  simpa only [Equiv.apply_symm_apply] using
    gramIntrinsicCleanBlockCyclicEquiv_edge_mem p e he
      ((gramIntrinsicCleanBlockCyclicEquiv p e he).symm B) i

theorem gramIntrinsicCleanBlock_cyclicPullback_edges_card {n : ℕ} (p : GramWickPattern n)
    (e : Equiv.Perm (Fin n)) (he : ∀i,e (nextIndex i)=nextIndex (e i))
    (B : GramIntrinsicCleanBlocks p) :
    (gramIntrinsicCleanBlockEdges (p.cyclicReindex e)
      ((gramIntrinsicCleanBlockCyclicEquiv p e he).symm B)).card=
      (gramIntrinsicCleanBlockEdges p B).card := by
  have hmap : (gramIntrinsicCleanBlockEdges (p.cyclicReindex e)
      ((gramIntrinsicCleanBlockCyclicEquiv p e he).symm B)).map e.toEmbedding=
        gramIntrinsicCleanBlockEdges p B := by
    ext i
    constructor
    · intro hi
      obtain ⟨j,hj,hji⟩ := Finset.mem_map.mp hi
      subst i
      exact (gramIntrinsicCleanBlock_cyclicPullback_edge_mem p e he B j).mp hj
    · intro hi
      apply Finset.mem_map.mpr
      refine ⟨e.symm i,?_,e.apply_symm_apply i⟩
      apply (gramIntrinsicCleanBlock_cyclicPullback_edge_mem p e he B _).mpr
      simpa only [Equiv.apply_symm_apply] using hi
  have hc := congrArg Finset.card hmap
  simpa only [Finset.card_map] using hc

theorem gramIntrinsicCleanBlock_cyclicPullback_active {n : ℕ} (p : GramWickPattern n)
    (e : Equiv.Perm (Fin n)) (he : ∀i,e (nextIndex i)=nextIndex (e i))
    (B : GramIntrinsicCleanBlocks p) (X : Quotient p.sample)
    (hX : X∈gramActiveSamples p (gramIntrinsicCleanBlockEdges p B)) :
    (p.cyclicSampleEquiv e).symm X∈gramActiveSamples (p.cyclicReindex e)
      (gramIntrinsicCleanBlockEdges (p.cyclicReindex e)
        ((gramIntrinsicCleanBlockCyclicEquiv p e he).symm B)) := by
  have hh := gramIntrinsicDamagedBlockCyclicEquiv_sample_mem p e he
    (.inl ((gramIntrinsicCleanBlockCyclicEquiv p e he).symm B)) ((p.cyclicSampleEquiv e).symm X)
  apply hh.mpr
  change p.cyclicSampleEquiv e ((p.cyclicSampleEquiv e).symm X)∈
    gramActiveSamples p (gramIntrinsicCleanBlockEdges p
      (gramIntrinsicCleanBlockCyclicEquiv p e he ((gramIntrinsicCleanBlockCyclicEquiv p e he).symm B)))
  simpa only [Equiv.apply_symm_apply] using hX

/-- Exact FULL neighbor transport, including absence of other neighbors. -/
theorem gramTwoCleanNeighbors_cyclicPullback {n : ℕ} (p : GramWickPattern n)
    (e : Equiv.Perm (Fin n)) (he : ∀i,e (nextIndex i)=nextIndex (e i))
    (B N : GramIntrinsicCleanBlocks p) (X : Quotient p.sample)
    (hX : (gramIntrinsicDamagedGraph p).neighborFinset (.inl X)=
      {Sum.inr (Sum.inl B),Sum.inr (Sum.inl N)}) :
    (gramIntrinsicDamagedGraph (p.cyclicReindex e)).neighborFinset
      (.inl ((p.cyclicSampleEquiv e).symm X))=
        {Sum.inr (Sum.inl ((gramIntrinsicCleanBlockCyclicEquiv p e he).symm B)),
         Sum.inr (Sum.inl ((gramIntrinsicCleanBlockCyclicEquiv p e he).symm N))} := by
  let f := gramIntrinsicDamagedGraphCyclicIso p e he
  let X' := (p.cyclicSampleEquiv e).symm X
  let B' := (gramIntrinsicCleanBlockCyclicEquiv p e he).symm B
  let N' := (gramIntrinsicCleanBlockCyclicEquiv p e he).symm N
  have hfX : f (.inl X')=Sum.inl X := by
    change Sum.inl (p.cyclicSampleEquiv e ((p.cyclicSampleEquiv e).symm X))=Sum.inl X
    rw [Equiv.apply_symm_apply]
  have hfB : f (.inr (.inl B'))=Sum.inr (Sum.inl B) := by
    change Sum.inr (Sum.inl (gramIntrinsicCleanBlockCyclicEquiv p e he B'))=Sum.inr (Sum.inl B)
    dsimp only [B']
    rw [Equiv.apply_symm_apply]
  have hfN : f (.inr (.inl N'))=Sum.inr (Sum.inl N) := by
    change Sum.inr (Sum.inl (gramIntrinsicCleanBlockCyclicEquiv p e he N'))=Sum.inr (Sum.inl N)
    dsimp only [N']
    rw [Equiv.apply_symm_apply]
  apply Finset.ext
  intro v
  constructor
  · intro hv
    have ha := (SimpleGraph.mem_neighborFinset
      (G:=gramIntrinsicDamagedGraph (p.cyclicReindex e)) (.inl X') v).mp hv
    have hb := f.map_rel_iff.mpr ha
    rw [hfX] at hb
    have hm := (SimpleGraph.mem_neighborFinset (G:=gramIntrinsicDamagedGraph p) (.inl X) (f v)).mpr hb
    rw [hX] at hm
    rcases Finset.mem_insert.mp hm with hB|hN
    · apply Finset.mem_insert.mpr
      exact Or.inl (f.injective (hB.trans hfB.symm))
    · apply Finset.mem_insert.mpr
      exact Or.inr (Finset.mem_singleton.mpr (f.injective ((Finset.mem_singleton.mp hN).trans hfN.symm)))
  · intro hv
    rcases Finset.mem_insert.mp hv with hB|hN
    · have hmem : Sum.inr (Sum.inl B)∈(gramIntrinsicDamagedGraph p).neighborFinset (.inl X) := by
        rw [hX]
        exact Finset.mem_insert_self _ _
      have ha := (SimpleGraph.mem_neighborFinset (G:=gramIntrinsicDamagedGraph p) (.inl X) _).mp hmem
      rw [←hfX,←hfB] at ha
      have hb := f.map_rel_iff.mp ha
      apply (SimpleGraph.mem_neighborFinset
        (G:=gramIntrinsicDamagedGraph (p.cyclicReindex e)) (.inl X') v).mpr
      simpa only [hB] using hb
    · have hvN := Finset.mem_singleton.mp hN
      have hmem : Sum.inr (Sum.inl N)∈(gramIntrinsicDamagedGraph p).neighborFinset (.inl X) := by
        rw [hX]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have ha := (SimpleGraph.mem_neighborFinset (G:=gramIntrinsicDamagedGraph p) (.inl X) _).mp hmem
      rw [←hfX,←hfN] at ha
      have hb := f.map_rel_iff.mp ha
      apply (SimpleGraph.mem_neighborFinset
        (G:=gramIntrinsicDamagedGraph (p.cyclicReindex e)) (.inl X') v).mpr
      simpa only [hvN] using hb

/-- The retained original edge and its rotation remain explicit data. -/
structure GramCyclicUnitChart {k : ℕ} (p : GramWickPattern (k+2))
    (N : GramIntrinsicCleanBlocks p) (X : Quotient p.sample) where
  retained : Fin (k+2)
  retained_not : retained∉gramIntrinsicCleanBlockEdges p N
  layout : FiniteDoubleGap.Layout k
  edges_eq : gramIntrinsicCleanBlockEdges (p.cyclicReindex (gramSingletonRotation retained))
    ((gramIntrinsicCleanBlockCyclicEquiv p (gramSingletonRotation retained)
      (gramSingletonRotation_next retained)).symm N)=
        {FiniteDoubleGap.left layout,FiniteDoubleGap.right layout}
  boundary : GramCorePathBoundary (p.cyclicReindex (gramSingletonRotation retained))
    ((gramIntrinsicCleanBlockCyclicEquiv p (gramSingletonRotation retained)
      (gramSingletonRotation_next retained)).symm N)
    ((p.cyclicSampleEquiv (gramSingletonRotation retained)).symm X)

namespace GramCyclicUnitChart

noncomputable def ofRetained {k : ℕ} (p : GramWickPattern (k+2))
    (N : GramIntrinsicCleanBlocks p) (X : Quotient p.sample)
    (hcard : (gramIntrinsicCleanBlockEdges p N).card=2)
    (hX : X∈gramActiveSamples p (gramIntrinsicCleanBlockEdges p N))
    (i : Fin (k+2)) (hi : i∉gramIntrinsicCleanBlockEdges p N) : GramCyclicUnitChart p N X := by
  let e := gramSingletonRotation i
  let he := gramSingletonRotation_next i
  let N' := (gramIntrinsicCleanBlockCyclicEquiv p e he).symm N
  have hc : (gramIntrinsicCleanBlockEdges (p.cyclicReindex e) N').card=2 :=
    (gramIntrinsicCleanBlock_cyclicPullback_edges_card p e he N).trans hcard
  have hl : Fin.last (k+1)∉gramIntrinsicCleanBlockEdges (p.cyclicReindex e) N' := by
    intro h
    have hh := (gramIntrinsicCleanBlock_cyclicPullback_edge_mem p e he N _).mp h
    change gramSingletonRotation i (Fin.last (k+1))∈gramIntrinsicCleanBlockEdges p N at hh
    rw [gramSingletonRotation_last] at hh
    exact hi hh
  let hL := FiniteDoubleGap.exists_layout_of_two_edges (gramIntrinsicCleanBlockEdges (p.cyclicReindex e) N') hc hl
  let L := Classical.choose hL
  have hN := Classical.choose_spec hL
  exact ⟨i,hi,L,hN,gramCorePathBoundaryOfIncidence (p.cyclicReindex e) N'
    ((p.cyclicSampleEquiv e).symm X) (gramIntrinsicCleanBlock_cyclicPullback_active p e he N X hX)⟩

/-- A distinct genuine retained clean block supplies a retained edge;
the full-neighbor premise also supplies the actual erased-unit boundary. -/
noncomputable def ofTwoCleanNeighbors {k : ℕ} (p : GramWickPattern (k+2))
    (B N : GramIntrinsicCleanBlocks p) (hne : B≠N) (X : Quotient p.sample)
    (hneighbors : (gramIntrinsicDamagedGraph p).neighborFinset (.inl X)=
      {Sum.inr (Sum.inl B),Sum.inr (Sum.inl N)})
    (hcard : (gramIntrinsicCleanBlockEdges p N).card=2) : GramCyclicUnitChart p N X := by
  have hnonempty := gramIntrinsicCleanBlockEdges_nonempty p B
  let i := Classical.choose hnonempty
  have hiB := Classical.choose_spec hnonempty
  have hiN : i∉gramIntrinsicCleanBlockEdges p N := fun hi =>
    (Finset.disjoint_left.mp (gramIntrinsicCleanBlockEdges_disjoint p B N hne)) hiB hi
  have hXN : Sum.inr (Sum.inl N)∈(gramIntrinsicDamagedGraph p).neighborFinset (.inl X) := by
    rw [hneighbors]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hX := (SimpleGraph.mem_neighborFinset (G:=gramIntrinsicDamagedGraph p)
    (.inl X) (Sum.inr (Sum.inl N))).mp hXN
  change X∈gramActiveSamples p (gramIntrinsicCleanBlockEdges p N) at hX
  exact ofRetained p N X hcard hX i hiN

end GramCyclicUnitChart
end EllipsoidFitting.Graph.CompressedLiftGram

end
