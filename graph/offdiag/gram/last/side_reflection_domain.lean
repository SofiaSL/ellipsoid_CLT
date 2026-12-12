import graph.offdiag.gram.dirty.last
import graph.offdiag.gram.intrinsic.reflected_segments
import graph.offdiag.gram.intrinsic.cyclic_segment_metadata

/-! # The fixed source/target reflection preserves the real domain

The actual enriched root keeps its physical segment length and all-core
membership under the fixed reflection and root restoration. The inverse
has the same properties. No independent side, length or rotation record
is introduced.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable def gramIntrinsicTaggedCorePortPhysicalLength {k : ℕ}
    (p : GramWickPattern k) (z : GramIntrinsicTaggedCorePort p) : ℕ :=
  Nat.card (GramIntrinsicSegmentPhysicalEdge p
    (gramIntrinsicCoreBoundarySegmentProjection p (gramIntrinsicTaggedCorePortBoundary p z)))

theorem gramIntrinsicTaggedCorePortPhysicalLength_cyclic {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p)
    (e : Equiv.Perm (Fin k)) (he : ∀i,e (nextIndex i)=nextIndex (e i))
    (z : GramIntrinsicTaggedCorePort (p.cyclicReindex e)) :
    gramIntrinsicTaggedCorePortPhysicalLength (p.cyclicReindex e) z=
      gramIntrinsicTaggedCorePortPhysicalLength p
        (gramIntrinsicTaggedCorePortCyclicEquiv p W e he z) := by
  unfold gramIntrinsicTaggedCorePortPhysicalLength
  rw [gramIntrinsicTaggedCorePort_segment_cyclic p e he W z]
  exact gramIntrinsicSegmentPhysicalEdge_card_cyclic p e he _

theorem gramIntrinsicTaggedCorePortPhysicalLength_reflected {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p)
    (z : GramIntrinsicTaggedCorePort p.reflected) :
    gramIntrinsicTaggedCorePortPhysicalLength p.reflected z=
      gramIntrinsicTaggedCorePortPhysicalLength p
        (gramIntrinsicTaggedCorePortReflectionEquiv p W z) := by
  unfold gramIntrinsicTaggedCorePortPhysicalLength
  rw [gramIntrinsicTaggedCorePort_segment_reflected p W z]
  exact gramIntrinsicSegmentPhysicalEdge_card_reflected p _

theorem gramActualTaggedLastRootEquiv_root_length (n : ℕ)
    (X : GramActualTaggedLastRootConfiguration n) :
    gramIntrinsicTaggedCorePortPhysicalLength
        (gramActualTaggedLastRootEquiv n X).1.1
        (gramActualTaggedLastRootEquiv n X).2.val=
      gramIntrinsicTaggedCorePortPhysicalLength X.1.1 X.2.val := by
  let e := finCycle (Fin.last n)
  let E := gramIntrinsicTaggedCorePortCyclicEquiv X.1.1 X.1.2.val e
    (finCycle_nextIndex (Fin.last n))
  change gramIntrinsicTaggedCorePortPhysicalLength (X.1.1.cyclicReindex e) (E.symm X.2.val)=_
  have h := gramIntrinsicTaggedCorePortPhysicalLength_cyclic X.1.1 X.1.2.val e
    (finCycle_nextIndex (Fin.last n)) (E.symm X.2.val)
  rw [Equiv.apply_symm_apply] at h
  exact h

theorem gramActualTaggedLastRootEquiv_symm_root_length (n : ℕ)
    (X : GramActualTaggedRootConfiguration (n+1)) :
    gramIntrinsicTaggedCorePortPhysicalLength
        ((gramActualTaggedLastRootEquiv n).symm X).1.1
        ((gramActualTaggedLastRootEquiv n).symm X).2.val=
      gramIntrinsicTaggedCorePortPhysicalLength X.1.1 X.2.val := by
  have h := gramActualTaggedLastRootEquiv_root_length n ((gramActualTaggedLastRootEquiv n).symm X)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

theorem gramActualTaggedLastReflectionToZeroEquiv_root_length (n : ℕ)
    (X : GramActualTaggedLastRootConfiguration n) :
    gramIntrinsicTaggedCorePortPhysicalLength
        (gramActualTaggedLastReflectionToZeroEquiv n X).1.1
        (gramActualTaggedLastReflectionToZeroEquiv n X).2.val=
      gramIntrinsicTaggedCorePortPhysicalLength X.1.1 X.2.val := by
  let E := gramIntrinsicTaggedCorePortReflectionEquiv X.1.1 X.1.2.val
  change gramIntrinsicTaggedCorePortPhysicalLength X.1.1.reflected (E.symm X.2.val)=_
  have h := gramIntrinsicTaggedCorePortPhysicalLength_reflected X.1.1 X.1.2.val (E.symm X.2.val)
  rw [Equiv.apply_symm_apply] at h
  exact h

theorem gramActualTaggedLastSideReflection_root_length (n : ℕ)
    (X : GramActualTaggedLastRootConfiguration n) :
    gramIntrinsicTaggedCorePortPhysicalLength
        (gramActualTaggedLastSideReflection n X).1.1
        (gramActualTaggedLastSideReflection n X).2.val=
      gramIntrinsicTaggedCorePortPhysicalLength X.1.1 X.2.val :=
  (gramActualTaggedLastRootEquiv_symm_root_length n
    (gramActualTaggedLastReflectionToZeroEquiv n X)).trans
      (gramActualTaggedLastReflectionToZeroEquiv_root_length n X)

theorem gramActualTaggedLastSideReflection_symm_root_length (n : ℕ)
    (X : GramActualTaggedLastRootConfiguration n) :
    gramIntrinsicTaggedCorePortPhysicalLength
        ((gramActualTaggedLastSideReflection n).symm X).1.1
        ((gramActualTaggedLastSideReflection n).symm X).2.val=
      gramIntrinsicTaggedCorePortPhysicalLength X.1.1 X.2.val := by
  have h := gramActualTaggedLastSideReflection_root_length n
    ((gramActualTaggedLastSideReflection n).symm X)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

theorem gramActualTaggedLastSideReflection_all_core_iff (n : ℕ)
    (X : GramActualTaggedLastRootConfiguration n) :
    (∀v : GramIntrinsicDamagedVertex (gramActualTaggedLastSideReflection n X).1.1,
      GramIntrinsicBridgeCore (gramActualTaggedLastSideReflection n X).1.1 v) ↔
    (∀v : GramIntrinsicDamagedVertex X.1.1,GramIntrinsicBridgeCore X.1.1 v) := by
  let e := (finCycle (Fin.last n)).symm
  have he := gramReindex_symm_next (finCycle (Fin.last n)) (finCycle_nextIndex (Fin.last n))
  change (∀v : GramIntrinsicDamagedVertex (X.1.1.reflected.cyclicReindex e),
    GramIntrinsicBridgeCore (X.1.1.reflected.cyclicReindex e) v) ↔ _
  constructor
  · intro h v
    obtain ⟨u,hu⟩ := (gramIntrinsicDamagedVertexReflectionEquiv X.1.1).surjective v
    obtain ⟨w,hw⟩ := (gramIntrinsicDamagedVertexCyclicEquiv X.1.1.reflected e he).surjective u
    have hc := (gramIntrinsicBridgeCore_cyclic_iff X.1.1.reflected e he w).mp (h w)
    rw [hw] at hc
    have hr := (gramIntrinsicBridgeCore_reflected_iff X.1.1 u).mp hc
    rw [hu] at hr
    exact hr
  · intro h v
    apply (gramIntrinsicBridgeCore_cyclic_iff X.1.1.reflected e he v).mpr
    apply (gramIntrinsicBridgeCore_reflected_iff X.1.1 _).mpr
    exact h _

theorem gramActualTaggedLastSideReflection_symm_all_core_iff (n : ℕ)
    (X : GramActualTaggedLastRootConfiguration n) :
    (∀v : GramIntrinsicDamagedVertex ((gramActualTaggedLastSideReflection n).symm X).1.1,
      GramIntrinsicBridgeCore ((gramActualTaggedLastSideReflection n).symm X).1.1 v) ↔
    (∀v : GramIntrinsicDamagedVertex X.1.1,GramIntrinsicBridgeCore X.1.1 v) := by
  have h := gramActualTaggedLastSideReflection_all_core_iff n
    ((gramActualTaggedLastSideReflection n).symm X)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

theorem gramActualTaggedLastSideReflection_symm_side (n : ℕ)
    (X : GramActualTaggedLastRootConfiguration n) :
    (gramIntrinsicTaggedCorePort_original
      ((gramActualTaggedLastSideReflection n).symm X).2.val).2=
      Fin.rev (gramIntrinsicTaggedCorePort_original X.2.val).2 := by
  have h := gramActualTaggedLastSideReflection_side n ((gramActualTaggedLastSideReflection n).symm X)
  rw [Equiv.apply_symm_apply] at h
  have h' := congrArg (Fin.rev : Fin 2→ Fin 2) h
  simpa only [Fin.rev_rev] using h'.symm

theorem gramActualTaggedLastSideReflection_symm_dirty (n : ℕ)
    (X : GramActualTaggedLastRootConfiguration n) :
    Fin.last n∈gramIntrinsicDirtyOriginalEdges ((gramActualTaggedLastSideReflection n).symm X).1.1 ↔
      Fin.last n∈gramIntrinsicDirtyOriginalEdges X.1.1 := by
  have h := gramActualTaggedLastSideReflection_dirty n ((gramActualTaggedLastSideReflection n).symm X)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

@[simp] theorem gramActualTaggedLastSideReflection_symm_weight (n : ℕ)
    (X : GramActualTaggedLastRootConfiguration n) (d m : ℕ) :
    gramMinimalColorWeight ((gramActualTaggedLastSideReflection n).symm X).1 d m=
      gramMinimalColorWeight X.1 d m := by
  have h := gramActualTaggedLastSideReflection_weight n ((gramActualTaggedLastSideReflection n).symm X) d m
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

@[simp] theorem gramActualTaggedLastSideReflection_symm_deficit (n : ℕ)
    (X : GramActualTaggedLastRootConfiguration n) :
    gramDimensionDeficit ((gramActualTaggedLastSideReflection n).symm X).1.1=
      gramDimensionDeficit X.1.1 := by
  have h := gramActualTaggedLastSideReflection_deficit n ((gramActualTaggedLastSideReflection n).symm X)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

end EllipsoidFitting.Graph.CompressedLiftGram
