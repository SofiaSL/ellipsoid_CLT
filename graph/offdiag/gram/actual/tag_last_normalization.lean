import graph.offdiag.gram.intrinsic.cyclic_segment_metadata
import graph.offdiag.gram.tagged.last_state_ext
import graph.offdiag.gram.cyclic.permutation_uniqueness

/-! # Computed normalization of any genuine tag to the literal last edge

Every original tag is transported by the actual cyclic tag equivalence.
The normalizing permutation is computed from the selected tag; no cyclic
address or new labeling choice is part of the output.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

/-- The unique successor-commuting permutation sending last to i. -/
def gramActualLastRotation {n : ℕ} (i : Fin (n+1)) : Equiv.Perm (Fin (n+1)):=
  finCycle (i-Fin.last n)

theorem gramActualLastRotation_next {n : ℕ} (i j : Fin (n+1)) :
    gramActualLastRotation i (nextIndex j)=nextIndex (gramActualLastRotation i j):=
  finCycle_nextIndex _ _

@[simp] theorem gramActualLastRotation_last {n : ℕ} (i : Fin (n+1)) :
    gramActualLastRotation i (Fin.last n)=i:=by
  simp only [gramActualLastRotation,finCycle_apply]
  abel

theorem gramActualLastRotation_eq_of_last {n : ℕ} (i : Fin (n+1))
    (e : Equiv.Perm (Fin (n+1)))
    (he : ∀j,e (nextIndex j)=nextIndex (e j)) (hi : e (Fin.last n)=i) :
    gramActualLastRotation i=e:=
  gramNextCommutingPerm_eq_of_apply_eq _ _ (gramActualLastRotation_next i) he
    (Fin.last n) ((gramActualLastRotation_last i).trans hi.symm)

section
variable {n : ℕ} (A : GramMinimalConfiguration (n+1))
  (z : GramIntrinsicTaggedCorePort A.1)

noncomputable abbrev gramActualTagLastNormalizedMinimal : GramMinimalConfiguration (n+1):=
  gramMinimalConfigurationReindex A
    (gramActualLastRotation (gramIntrinsicTaggedCorePort_original z).1)
    (gramActualLastRotation_next (gramIntrinsicTaggedCorePort_original z).1)

noncomputable def gramActualTagLastNormalizationTags :
    GramIntrinsicTaggedCorePort A.1 ≃
      GramIntrinsicTaggedCorePort (gramActualTagLastNormalizedMinimal A z).1:=
  (gramIntrinsicTaggedCorePortCyclicEquiv A.1 A.2.val
    (gramActualLastRotation (gramIntrinsicTaggedCorePort_original z).1)
    (gramActualLastRotation_next (gramIntrinsicTaggedCorePort_original z).1)).symm

theorem gramActualTagLastNormalizationTags_original (a : GramIntrinsicTaggedCorePort A.1) :
    gramIntrinsicTaggedCorePort_original (gramActualTagLastNormalizationTags A z a)=
      ((gramActualLastRotation (gramIntrinsicTaggedCorePort_original z).1).symm
        (gramIntrinsicTaggedCorePort_original a).1,(gramIntrinsicTaggedCorePort_original a).2):=by
  have h:=gramIntrinsicTaggedCorePortCyclicEquiv_original A.1 A.2.val
    (gramActualLastRotation (gramIntrinsicTaggedCorePort_original z).1)
    (gramActualLastRotation_next (gramIntrinsicTaggedCorePort_original z).1)
    (gramActualTagLastNormalizationTags A z a)
  have hc : (gramIntrinsicTaggedCorePortCyclicEquiv A.1 A.2.val
      (gramActualLastRotation (gramIntrinsicTaggedCorePort_original z).1)
      (gramActualLastRotation_next (gramIntrinsicTaggedCorePort_original z).1))
      (gramActualTagLastNormalizationTags A z a)=a:=
    Equiv.apply_symm_apply _ a
  have hh := (congrArg gramIntrinsicTaggedCorePort_original hc).symm.trans h
  apply Prod.ext
  · apply (gramActualLastRotation (gramIntrinsicTaggedCorePort_original z).1).injective
    exact (congrArg Prod.fst hh).symm.trans (Equiv.apply_symm_apply _ _).symm
  · exact (congrArg Prod.snd hh).symm

@[simp] theorem gramActualTagLastNormalizationTags_root :
    (gramIntrinsicTaggedCorePort_original (gramActualTagLastNormalizationTags A z z)).1=
      Fin.last n:=by
  rw [gramActualTagLastNormalizationTags_original]
  exact (Equiv.symm_apply_eq _).mpr (gramActualLastRotation_last _).symm

@[simp] theorem gramActualTagLastNormalizationTags_kind (a : GramIntrinsicTaggedCorePort A.1) :
    gramIntrinsicTaggedCorePortKind (gramActualTagLastNormalizationTags A z a)=
      gramIntrinsicTaggedCorePortKind a:=
  gramIntrinsicTaggedCorePortCyclicEquiv_symm_kind _ _ _ _ _

noncomputable def gramActualTagLastNormalize : GramActualTaggedLastRootConfiguration n:=
  ⟨gramActualTagLastNormalizedMinimal A z,
    ⟨gramActualTagLastNormalizationTags A z z,gramActualTagLastNormalizationTags_root A z⟩⟩

@[simp] theorem gramActualTagLastNormalizedMinimal_raw :
    (gramActualTagLastNormalizedMinimal A z).2.val.val=
      gramRawPairingReindex A.2.val.val
        (gramActualLastRotation (gramIntrinsicTaggedCorePort_original z).1):=rfl

@[simp] theorem gramActualTagLastNormalizedMinimal_deficit :
    gramDimensionDeficit (gramActualTagLastNormalizedMinimal A z).1=gramDimensionDeficit A.1:=
  gramDimensionDeficit_cyclicReindex _ _

@[simp] theorem gramActualTagLastNormalizedMinimal_weight (d m : ℕ) :
    gramGeneratedColorWeight (gramActualTagLastNormalizedMinimal A z).2.val.val d m=
      gramGeneratedColorWeight A.2.val.val d m:=by
  have h:=gramMinimalColorWeight_reindex A
    (gramActualLastRotation (gramIntrinsicTaggedCorePort_original z).1)
    (gramActualLastRotation_next (gramIntrinsicTaggedCorePort_original z).1) d m
  simp only [gramMinimalColorWeight_eq_generated] at h
  change gramGeneratedColorWeight
    (gramRawPairingReindex A.2.val.val
      (gramActualLastRotation (gramIntrinsicTaggedCorePort_original z).1)) d m=
      gramGeneratedColorWeight A.2.val.val d m at h
  exact h

theorem gramActualTagLastNormalizedMinimal_all_core
    (hc : ∀v : GramIntrinsicDamagedVertex A.1,GramIntrinsicBridgeCore A.1 v) :
    ∀v : GramIntrinsicDamagedVertex (gramActualTagLastNormalizedMinimal A z).1,
      GramIntrinsicBridgeCore (gramActualTagLastNormalizedMinimal A z).1 v:=by
  intro v
  exact (gramIntrinsicBridgeCore_cyclic_iff A.1
    (gramActualLastRotation (gramIntrinsicTaggedCorePort_original z).1)
    (gramActualLastRotation_next (gramIntrinsicTaggedCorePort_original z).1) v).mpr (hc _)

theorem gramActualTagLastNormalizationTags_segment (a : GramIntrinsicTaggedCorePort A.1) :
    gramIntrinsicCoreSegmentCyclicEquiv A.1
      (gramActualLastRotation (gramIntrinsicTaggedCorePort_original z).1)
      (gramActualLastRotation_next (gramIntrinsicTaggedCorePort_original z).1)
      (gramIntrinsicTaggedCorePortSegment (gramActualTagLastNormalizedMinimal A z).1
        (gramActualTagLastNormalizationTags A z a))=
      gramIntrinsicTaggedCorePortSegment A.1 a:=by
  have h:=gramIntrinsicTaggedCorePort_segment_cyclic A.1
    (gramActualLastRotation (gramIntrinsicTaggedCorePort_original z).1)
    (gramActualLastRotation_next (gramIntrinsicTaggedCorePort_original z).1) A.2.val
    (gramActualTagLastNormalizationTags A z a)
  have hc : (gramIntrinsicTaggedCorePortCyclicEquiv A.1 A.2.val
      (gramActualLastRotation (gramIntrinsicTaggedCorePort_original z).1)
      (gramActualLastRotation_next (gramIntrinsicTaggedCorePort_original z).1))
      (gramActualTagLastNormalizationTags A z a)=a:=
    Equiv.apply_symm_apply _ a
  exact h.symm.trans (congrArg (gramIntrinsicTaggedCorePortSegment A.1) hc)

theorem gramActualTagLastNormalizationTags_length (a : GramIntrinsicTaggedCorePort A.1) :
    Nat.card (GramIntrinsicSegmentPhysicalEdge (gramActualTagLastNormalizedMinimal A z).1
      (gramIntrinsicTaggedCorePortSegment (gramActualTagLastNormalizedMinimal A z).1
        (gramActualTagLastNormalizationTags A z a)))=
      Nat.card (GramIntrinsicSegmentPhysicalEdge A.1 (gramIntrinsicTaggedCorePortSegment A.1 a)):=by
  have h:=gramIntrinsicSegmentPhysicalEdge_card_cyclic A.1
    (gramActualLastRotation (gramIntrinsicTaggedCorePort_original z).1)
    (gramActualLastRotation_next (gramIntrinsicTaggedCorePort_original z).1)
    (gramIntrinsicTaggedCorePortSegment (gramActualTagLastNormalizedMinimal A z).1
      (gramActualTagLastNormalizationTags A z a))
  rw [gramActualTagLastNormalizationTags_segment] at h
  exact h

end
end EllipsoidFitting.Graph.CompressedLiftGram
