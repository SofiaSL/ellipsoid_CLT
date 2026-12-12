import graph.offdiag.gram.clean.two_edge_permutation_independent
import graph.offdiag.gram.core.path_finite_weight
import graph.offdiag.gram.actual.unit_raw_rebuild
import graph.offdiag.gram.retained_coordinate_pair
import graph.offdiag.gram.mate.endpoint_pair_weight

/-!
# Unit erasure weight

This module collects the following parts, each in its own section:

- `unit_coordinate_colors`: Actual coordinate split and proper color factor after unit erasure
- `erasure_kernel`: Genuine quotient and deficit transport after actual unit erasure
- `unit_erasure_weight`: Exact finite numerical weight after genuine charted unit erasure
-/

/-! ## `unit_coordinate_colors` -/

section

/-! # Actual coordinate split and proper color factor after unit erasure

The real clean two-edge unit supplies its raw reconstruction. The old raw
pairing is arbitrary in the already proved coordinate split and proper
color equivalence, so it may have dirty contracted supports. No old
intrinsic-clean status, sample-kernel identity, or color factor is assumed.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

/-- The actual global generated coordinate classes consist of the old
classes and the two original new port classes. -/
noncomputable def gramActualUnitCoordinateQuotientEquiv {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (p : GramWickPattern (k+2)) (W : GramPatternPairing p) (N : GramIntrinsicCleanBlocks p)
    (hN : gramIntrinsicCleanBlockEdges p N={FiniteDoubleGap.left L,FiniteDoubleGap.right L})
    (X : Quotient p.sample) (A : GramCorePathBoundary p N X) :
    Quotient (gramCoordinateSetoid W.val) ≃
      Quotient (gramCoordinateSetoid (gramCorePathRestrictedOldRaw L p W N hN))⊕Fin 2 := by
  have hraw := gramCorePathFreshRaw_rebuild L p W N hN X A
  rw [hraw]
  exact gramCorePathCoordinateQuotientEquiv L (gramCorePathFreshBoundarySide L p W N hN X A)
    (gramCorePathFreshPermutation L p W N hN X A) (gramCorePathRestrictedOldRaw L p W N hN)

/-- Actual generated proper numerical colors, allowing equality across
independent classes, split as old proper colors times one unequal pair. -/
noncomputable def gramActualUnitCoordinateColorsEquiv {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (p : GramWickPattern (k+2)) (W : GramPatternPairing p) (N : GramIntrinsicCleanBlocks p)
    (hN : gramIntrinsicCleanBlockEdges p N={FiniteDoubleGap.left L,FiniteDoubleGap.right L})
    (X : Quotient p.sample) (A : GramCorePathBoundary p N X) (d : ℕ) :
    GramGeneratedCoordinateClassLabels W.val d ≃
      GramGeneratedCoordinateClassLabels (gramCorePathRestrictedOldRaw L p W N hN) d × (Fin 2↪Fin d) := by
  have hraw := gramCorePathFreshRaw_rebuild L p W N hN X A
  rw [hraw]
  exact gramCorePathCoordinateColorsEquiv L (gramCorePathFreshBoundarySide L p W N hN X A)
    (gramCorePathFreshPermutation L p W N hN X A) (gramCorePathRestrictedOldRaw L p W N hN) d

theorem gramActualUnitCoordinateClasses_card {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (p : GramWickPattern (k+2)) (W : GramPatternPairing p) (N : GramIntrinsicCleanBlocks p)
    (hN : gramIntrinsicCleanBlockEdges p N={FiniteDoubleGap.left L,FiniteDoubleGap.right L})
    (X : Quotient p.sample) (A : GramCorePathBoundary p N X) :
    Nat.card (Quotient (gramCoordinateSetoid W.val))=
      Nat.card (Quotient (gramCoordinateSetoid (gramCorePathRestrictedOldRaw L p W N hN)))+2 := by
  rw [Nat.card_congr (gramActualUnitCoordinateQuotientEquiv L p W N hN X A),Nat.card_sum]
  simp only [Nat.card_fin]

/-- Exact d(d-1) color factor from a genuine original unit, with no oldclean
premise and no freely supplied coloring count. -/
theorem gramActualUnitCoordinateColors_card {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (p : GramWickPattern (k+2)) (W : GramPatternPairing p) (N : GramIntrinsicCleanBlocks p)
    (hN : gramIntrinsicCleanBlockEdges p N={FiniteDoubleGap.left L,FiniteDoubleGap.right L})
    (X : Quotient p.sample) (A : GramCorePathBoundary p N X) (d : ℕ) :
    Nat.card (GramGeneratedCoordinateClassLabels W.val d)=
      Nat.card (GramGeneratedCoordinateClassLabels (gramCorePathRestrictedOldRaw L p W N hN) d)*d.descFactorial 2 := by
  rw [Nat.card_congr (gramActualUnitCoordinateColorsEquiv L p W N hN X A d),Nat.card_prod]
  congr 1
  rw [Nat.card_eq_fintype_card,Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin]

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `erasure_kernel` -/

section

/-! # Genuine quotient and deficit transport after actual unit erasure

The actual retained-side raw rebuild identifies the global generated
sample kernel with the aligned insertion. Its true proper old pattern
has the actual restricted raw kernels. Thus one sample class and two
coordinate classes are removed, preserving the exact dimension deficit.
Contracted old supports may be dirty; no oldclean or kernel oracle is used.
The chart remains nonwrapping: arbitrary last-edge erasures need reindexing.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance actualErasureKernelQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

namespace GramActualErasure
variable {k : ℕ} (L : FiniteDoubleGap.Layout k) (p : GramWickPattern (k+2))
  (W : GramPatternPairing p) (hmin : gramMinimalPattern W=p)
  (B N : GramIntrinsicCleanBlocks p) (hne : B≠N) (X : Quotient p.sample)
  (hneighbors : (gramIntrinsicDamagedGraph p).neighborFinset (.inl X)=
    {Sum.inr (Sum.inl B),Sum.inr (Sum.inl N)})
  (hN : gramIntrinsicCleanBlockEdges p N={FiniteDoubleGap.left L,FiniteDoubleGap.right L})
  (A : GramCorePathBoundary p N X)
include L p W hmin B N hne X hneighbors hN A

theorem sample_eq_aligned_insert :
    p.sample=gramSampleSetoid (gramCorePathInsert L (gramCorePathRetainedSide L p W N hN X A)
      (gramCorePathFreshPermutation L p W N hN X A) (gramCorePathRestrictedOldRaw L p W N hN)) := by
  calc
    p.sample=(gramMinimalPattern W).sample := congrArg GramWickPattern.sample hmin.symm
    _=gramSampleSetoid W.val := rfl
    _=_ := congrArg gramSampleSetoid (gramActualUnitRaw_rebuild_retained L p W N hN X A)

/-- Exact quotient of the original global generated sample relation. -/
noncomputable def sampleQuotientEquiv :
    Quotient p.sample ≃ Quotient (gramCorePathRestrictedOldPattern L p W N hN).sample⊕Unit := by
  rw [sample_eq_aligned_insert L p W hmin B N hne X hneighbors hN A,
    gramCorePathRestrictedOldPattern_sample]
  exact GramAlignedErasure.sampleQuotientEquiv L p W hmin B N hne X hneighbors hN A
    (gramCorePathFreshPermutation L p W N hN X A)

/-- Actual coordinate classes, independent of old intrinsic-clean status. -/
noncomputable def coordinateQuotientEquiv :
    Quotient p.coordinate ≃ Quotient (gramCorePathRestrictedOldPattern L p W N hN).coordinate⊕Fin 2 := by
  have hc : p.coordinate=gramCoordinateSetoid W.val :=
    congrArg GramWickPattern.coordinate hmin.symm
  rw [hc,gramCorePathRestrictedOldPattern_coordinate]
  exact gramActualUnitCoordinateQuotientEquiv L p W N hN X A

theorem sampleClasses_card :
    Nat.card (Quotient p.sample)=Nat.card (Quotient (gramCorePathRestrictedOldPattern L p W N hN).sample)+1 := by
  rw [Nat.card_congr (sampleQuotientEquiv L p W hmin B N hne X hneighbors hN A),Nat.card_sum]
  simp only [show Nat.card Unit=1 from Nat.card_unique]

theorem coordinateClasses_card :
    Nat.card (Quotient p.coordinate)=
      Nat.card (Quotient (gramCorePathRestrictedOldPattern L p W N hN).coordinate)+2 := by
  rw [Nat.card_congr (coordinateQuotientEquiv L p W hmin N X hN A),Nat.card_sum,Nat.card_fin]

/-- This is exact deficit preservation for the actual restricted minimum. -/
theorem deficit_eq :
    gramDimensionDeficit p=gramDimensionDeficit (gramCorePathRestrictedOldPattern L p W N hN) := by
  have hC := sampleClasses_card L p W hmin B N hne X hneighbors hN A
  have hD := coordinateClasses_card L p W hmin B N hne X hneighbors hN A
  unfold gramDimensionDeficit
  rw [hC,hD]
  push_cast
  ring

end GramActualErasure

/-- Generated specialization supplies the global minimum by construction;
the old proper generated pattern is constructed internally as well. -/
noncomputable def gramGeneratedUnitErasureSampleEquiv {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (p : GramWickPattern (k+2)) (W : GramPatternPairing p)
    (B N : GramIntrinsicCleanBlocks (gramMinimalPattern W)) (hne : B≠N)
    (X : Quotient (gramMinimalPattern W).sample)
    (hneighbors : (gramIntrinsicDamagedGraph (gramMinimalPattern W)).neighborFinset (.inl X)=
      {Sum.inr (Sum.inl B),Sum.inr (Sum.inl N)})
    (hN : gramIntrinsicCleanBlockEdges (gramMinimalPattern W) N=
      {FiniteDoubleGap.left L,FiniteDoubleGap.right L})
    (A : GramCorePathBoundary (gramMinimalPattern W) N X) :
    Quotient (gramMinimalPattern W).sample ≃
      Quotient (gramCorePathRestrictedOldPattern L (gramMinimalPattern W) (gramMinimalPairing W) N hN).sample⊕Unit :=
  GramActualErasure.sampleQuotientEquiv L (gramMinimalPattern W) (gramMinimalPairing W) rfl
    B N hne X hneighbors hN A

theorem gramGeneratedUnitErasure_deficit_eq {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (p : GramWickPattern (k+2)) (W : GramPatternPairing p)
    (B N : GramIntrinsicCleanBlocks (gramMinimalPattern W)) (hne : B≠N)
    (X : Quotient (gramMinimalPattern W).sample)
    (hneighbors : (gramIntrinsicDamagedGraph (gramMinimalPattern W)).neighborFinset (.inl X)=
      {Sum.inr (Sum.inl B),Sum.inr (Sum.inl N)})
    (hN : gramIntrinsicCleanBlockEdges (gramMinimalPattern W) N=
      {FiniteDoubleGap.left L,FiniteDoubleGap.right L})
    (A : GramCorePathBoundary (gramMinimalPattern W) N X) :
    gramDimensionDeficit (gramMinimalPattern W)=
      gramDimensionDeficit (gramCorePathRestrictedOldPattern L (gramMinimalPattern W) (gramMinimalPairing W) N hN) :=
  GramActualErasure.deficit_eq L (gramMinimalPattern W) (gramMinimalPairing W) rfl
    B N hne X hneighbors hN A

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `unit_erasure_weight` -/

section

/-! # Exact finite numerical weight after genuine charted unit erasure

The erased unit and its actual retained endpoint pair determine the raw
rebuild. Its original generated class labels split with the exact factor
m*d(d-1), even when the contracted old support is dirty. The optional sum
below runs over the two actual insertion orientations; it is not a claim
that arbitrary global scheme fibers have already been enumerated.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance actualUnitErasureWeightQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

namespace GramActualErasure

variable {k : ℕ} (L : FiniteDoubleGap.Layout k) (p : GramWickPattern (k+2))
  (W : GramPatternPairing p) (hmin : gramMinimalPattern W=p)
  (B N : GramIntrinsicCleanBlocks p) (hne : B≠N) (X : Quotient p.sample)
  (hneighbors : (gramIntrinsicDamagedGraph p).neighborFinset (.inl X)=
    {Sum.inr (Sum.inl B),Sum.inr (Sum.inl N)})
  (hN : gramIntrinsicCleanBlockEdges p N={FiniteDoubleGap.left L,FiniteDoubleGap.right L})
  (A : GramCorePathBoundary p N X)
include L p W hmin B N hne X hneighbors hN A

/-- The actual global labels gain one free sample and one unequal color pair. -/
theorem generatedClassLabels_card (d m : ℕ) :
    Nat.card (GramGeneratedClassLabels W.val d m)=
      m*d.descFactorial 2*
        Nat.card (GramGeneratedClassLabels (gramCorePathRestrictedOldRaw L p W N hN) d m) := by
  have hL := GramAlignedErasure.pair_layout L p W hmin B N hne X hneighbors hN A
  have hs := GramAlignedErasure.pair_side L p W hmin B N hne X hneighbors hN A
  have hh := (GramAlignedErasure.pair L p W hmin B N hne X hneighbors hN A).generatedClassLabels_card
    (gramCorePathFreshPermutation L p W N hN X A) d m
  rw [hL,hs] at hh
  rw [gramActualUnitRaw_rebuild_retained L p W N hN X A]
  exact hh

/-- Exact d^(-2k) transport for the original actual raw pairing. -/
theorem generatedColorWeight (d m : ℕ) :
    gramGeneratedColorWeight W.val d m=
      ((m : ℝ)*(d.descFactorial 2 : ℝ)*(d : ℝ)⁻¹^4)*
        gramGeneratedColorWeight (gramCorePathRestrictedOldRaw L p W N hN) d m := by
  have hL := GramAlignedErasure.pair_layout L p W hmin B N hne X hneighbors hN A
  have hs := GramAlignedErasure.pair_side L p W hmin B N hne X hneighbors hN A
  have hh := (GramAlignedErasure.pair L p W hmin B N hne X hneighbors hN A).generatedColorWeight
    (gramCorePathFreshPermutation L p W N hN X A) d m
  rw [hL,hs] at hh
  rw [gramActualUnitRaw_rebuild_retained L p W N hN X A]
  exact hh

/-- The true proper old pairing has the same numerical weight. -/
theorem generatedColorWeight_properOld (d m : ℕ) :
    gramGeneratedColorWeight W.val d m=
      ((m : ℝ)*(d.descFactorial 2 : ℝ)*(d : ℝ)⁻¹^4)*
        gramGeneratedColorWeight (gramCorePathRestrictedOldPairing L p W N hN).val d m := by
  rw [gramCorePathRestrictedOldPairing_val]
  exact generatedColorWeight L p W hmin B N hne X hneighbors hN A d m

/-- Summing the actual two orientations in this derived chart gives aγ.
No old intrinsic-clean status is needed for the restricted raw input. -/
theorem insertionWeight_sum_eq_featureScale_mul (d m : ℕ) (hd : 0< d)
    {γ : ℝ} (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) :
    (∑ π : Equiv.Perm (Fin 2),gramGeneratedColorWeight
      (gramCorePathInsert L (gramCorePathRetainedSide L p W N hN X A) π
        (gramCorePathRestrictedOldRaw L p W N hN)) d m)=
      (gramFiniteFeatureScale d*γ)*
        gramGeneratedColorWeight (gramCorePathRestrictedOldRaw L p W N hN) d m := by
  have hL := GramAlignedErasure.pair_layout L p W hmin B N hne X hneighbors hN A
  have hs := GramAlignedErasure.pair_side L p W hmin B N hne X hneighbors hN A
  simpa only [hL,hs] using
    (GramAlignedErasure.pair L p W hmin B N hne X hneighbors hN A).generatedColorWeight_sum_eq_featureScale_mul
      d m hd hcal

end GramActualErasure
end EllipsoidFitting.Graph.CompressedLiftGram

end
