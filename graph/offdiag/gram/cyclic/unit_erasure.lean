import graph.offdiag.gram.cyclic.unit_chart
import graph.offdiag.gram.actual.unit_erasure_weight

/-! # Genuine erasure of a clean two-edge unit at any cyclic position

The chart retains its actual original edge/rotation. Erasure constructs the
proper old generated pattern, and insertion followed by inverse cyclic
reindex recovers every original colored mate. Full original neighbor data
proves the exact sample split and deficit/finite-weight transport; no old
intrinsic-clean premise or cyclic-orbit freeness is used.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance cyclicUnitErasureQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

open OriginalEstimatesProof
namespace GramCyclicUnitChart

variable {k : ℕ} {p : GramWickPattern (k+2)} {N : GramIntrinsicCleanBlocks p}
  {X : Quotient p.sample} (C : GramCyclicUnitChart p N X)

abbrev rotation : Equiv.Perm (Fin (k+2)) := gramSingletonRotation C.retained

abbrev rotatedPattern : GramWickPattern (k+2) := p.cyclicReindex C.rotation

def rotatedPairing (W : GramPatternPairing p) : GramPatternPairing C.rotatedPattern :=
  gramPatternPairingReindex W C.rotation (gramSingletonRotation_next C.retained)

noncomputable abbrev rotatedBlock : GramIntrinsicCleanBlocks C.rotatedPattern :=
  (gramIntrinsicCleanBlockCyclicEquiv p C.rotation (gramSingletonRotation_next C.retained)).symm N

noncomputable abbrev rotatedOther (B : GramIntrinsicCleanBlocks p) :
    GramIntrinsicCleanBlocks C.rotatedPattern :=
  (gramIntrinsicCleanBlockCyclicEquiv p C.rotation (gramSingletonRotation_next C.retained)).symm B

noncomputable abbrev rotatedSample : Quotient C.rotatedPattern.sample :=
  (p.cyclicSampleEquiv C.rotation).symm X

noncomputable def erasedRaw (W : GramPatternPairing p) : GramRawPairing k :=
  gramCorePathRestrictedOldRaw C.layout C.rotatedPattern (C.rotatedPairing W) C.rotatedBlock C.edges_eq

noncomputable def erasedPattern (W : GramPatternPairing p) : GramWickPattern k :=
  gramCorePathRestrictedOldPattern C.layout C.rotatedPattern (C.rotatedPairing W) C.rotatedBlock C.edges_eq

noncomputable def erasedPairing (W : GramPatternPairing p) : GramPatternPairing (C.erasedPattern W) :=
  gramCorePathRestrictedOldPairing C.layout C.rotatedPattern (C.rotatedPairing W) C.rotatedBlock C.edges_eq

@[simp] theorem erasedPairing_val (W : GramPatternPairing p) :
    (C.erasedPairing W).val=C.erasedRaw W := rfl

@[simp] theorem erasedPairing_minimal (W : GramPatternPairing p) :
    gramMinimalPattern (C.erasedPairing W)=C.erasedPattern W := rfl

noncomputable def permutation (W : GramPatternPairing p) : Equiv.Perm (Fin 2) :=
  gramCorePathFreshPermutation C.layout C.rotatedPattern (C.rotatedPairing W)
    C.rotatedBlock C.edges_eq C.rotatedSample C.boundary

noncomputable def retainedSide (W : GramPatternPairing p) : Fin 2→ Fin 2 :=
  gramCorePathRetainedSide C.layout C.rotatedPattern (C.rotatedPairing W)
    C.rotatedBlock C.edges_eq C.rotatedSample C.boundary

/-- Inverse rotation is retained explicitly, including when the erased
unit met literal last in the original word. -/
theorem raw_rebuild (W : GramPatternPairing p) :
    gramRawPairingReindex
      (gramCorePathInsert C.layout (C.retainedSide W) (C.permutation W) (C.erasedRaw W))
      C.rotation.symm=W.val := by
  have h := gramActualUnitRaw_rebuild_retained C.layout C.rotatedPattern (C.rotatedPairing W)
    C.rotatedBlock C.edges_eq C.rotatedSample C.boundary
  change gramRawPairingReindex W.val C.rotation=
    gramCorePathInsert C.layout (C.retainedSide W) (C.permutation W) (C.erasedRaw W) at h
  rw [←h,gramRawPairingReindex_symm]

theorem rotatedPairing_minimal (W : GramPatternPairing p) (hmin : gramMinimalPattern W=p) :
    gramMinimalPattern (C.rotatedPairing W)=C.rotatedPattern := by
  exact (gramMinimalConfigurationReindex (⟨p,W,hmin⟩ : GramMinimalConfiguration (k+2))
    C.rotation (gramSingletonRotation_next C.retained)).2.2

theorem rotatedOther_ne (B : GramIntrinsicCleanBlocks p) (hne : B≠N) :
    C.rotatedOther B≠C.rotatedBlock := by
  intro h
  exact hne ((gramIntrinsicCleanBlockCyclicEquiv p C.rotation
    (gramSingletonRotation_next C.retained)).symm.injective h)

theorem rotatedNeighbors (B : GramIntrinsicCleanBlocks p)
    (hneighbors : (gramIntrinsicDamagedGraph p).neighborFinset (.inl X)=
      {Sum.inr (Sum.inl B),Sum.inr (Sum.inl N)}) :
    (gramIntrinsicDamagedGraph C.rotatedPattern).neighborFinset (.inl C.rotatedSample)=
      {Sum.inr (Sum.inl (C.rotatedOther B)),Sum.inr (Sum.inl C.rotatedBlock)} :=
  gramTwoCleanNeighbors_cyclicPullback p C.rotation (gramSingletonRotation_next C.retained)
    B N X hneighbors

/-- Actual quotient classes, without suppressing the literal rotation. -/
noncomputable def sampleQuotientEquiv (W : GramPatternPairing p) (hmin : gramMinimalPattern W=p)
    (B : GramIntrinsicCleanBlocks p) (hne : B≠N)
    (hneighbors : (gramIntrinsicDamagedGraph p).neighborFinset (.inl X)=
      {Sum.inr (Sum.inl B),Sum.inr (Sum.inl N)}) :
    Quotient p.sample ≃ Quotient (C.erasedPattern W).sample⊕Unit :=
  (p.cyclicSampleEquiv C.rotation).symm.trans
    (GramActualErasure.sampleQuotientEquiv C.layout C.rotatedPattern (C.rotatedPairing W)
      (C.rotatedPairing_minimal W hmin) (C.rotatedOther B) C.rotatedBlock (C.rotatedOther_ne B hne)
      C.rotatedSample (C.rotatedNeighbors B hneighbors) C.edges_eq C.boundary)

noncomputable def coordinateQuotientEquiv (W : GramPatternPairing p) (hmin : gramMinimalPattern W=p)
    (B : GramIntrinsicCleanBlocks p) (_hne : B≠N)
    (_hneighbors : (gramIntrinsicDamagedGraph p).neighborFinset (.inl X)=
      {Sum.inr (Sum.inl B),Sum.inr (Sum.inl N)}) :
    Quotient p.coordinate ≃ Quotient (C.erasedPattern W).coordinate⊕Fin 2 :=
  (p.cyclicCoordinateEquiv C.rotation).symm.trans
    (GramActualErasure.coordinateQuotientEquiv C.layout C.rotatedPattern (C.rotatedPairing W)
      (C.rotatedPairing_minimal W hmin) C.rotatedBlock C.rotatedSample C.edges_eq C.boundary)

theorem deficit_eq (W : GramPatternPairing p) (hmin : gramMinimalPattern W=p)
    (B : GramIntrinsicCleanBlocks p) (hne : B≠N)
    (hneighbors : (gramIntrinsicDamagedGraph p).neighborFinset (.inl X)=
      {Sum.inr (Sum.inl B),Sum.inr (Sum.inl N)}) :
    gramDimensionDeficit p=gramDimensionDeficit (C.erasedPattern W) := by
  have h := GramActualErasure.deficit_eq C.layout C.rotatedPattern (C.rotatedPairing W)
    (C.rotatedPairing_minimal W hmin) (C.rotatedOther B) C.rotatedBlock (C.rotatedOther_ne B hne)
    C.rotatedSample (C.rotatedNeighbors B hneighbors) C.edges_eq C.boundary
  change gramDimensionDeficit (p.cyclicReindex C.rotation)=gramDimensionDeficit (C.erasedPattern W) at h
  rw [gramDimensionDeficit_cyclicReindex] at h
  exact h

/-- The finite numerical label weight is independent of the chosen cyclic
root; the erased old support is allowed to be dirty. -/
theorem generatedColorWeight (W : GramPatternPairing p) (hmin : gramMinimalPattern W=p)
    (B : GramIntrinsicCleanBlocks p) (hne : B≠N)
    (hneighbors : (gramIntrinsicDamagedGraph p).neighborFinset (.inl X)=
      {Sum.inr (Sum.inl B),Sum.inr (Sum.inl N)}) (d m : ℕ) :
    gramGeneratedColorWeight W.val d m=
      ((m : ℝ)*(d.descFactorial 2 : ℝ)*(d : ℝ)⁻¹^4)*gramGeneratedColorWeight (C.erasedRaw W) d m := by
  have h := GramActualErasure.generatedColorWeight C.layout C.rotatedPattern (C.rotatedPairing W)
    (C.rotatedPairing_minimal W hmin) (C.rotatedOther B) C.rotatedBlock (C.rotatedOther_ne B hne)
    C.rotatedSample (C.rotatedNeighbors B hneighbors) C.edges_eq C.boundary d m
  have hrot := gramMinimalColorWeight_reindex (⟨p,W,hmin⟩ : GramMinimalConfiguration (k+2))
    C.rotation (gramSingletonRotation_next C.retained) d m
  simp only [gramMinimalColorWeight_eq_generated] at hrot
  change gramGeneratedColorWeight (gramRawPairingReindex W.val C.rotation) d m=
    gramGeneratedColorWeight W.val d m at hrot
  change gramGeneratedColorWeight (gramRawPairingReindex W.val C.rotation) d m=
    ((m : ℝ)*(d.descFactorial 2 : ℝ)*(d : ℝ)⁻¹^4)*gramGeneratedColorWeight (C.erasedRaw W) d m at h
  rw [hrot] at h
  exact h

end GramCyclicUnitChart
end EllipsoidFitting.Graph.CompressedLiftGram
