import graph.offdiag.gram.tagged.short_core_mass
import graph.offdiag.gram.last.tagged
import graph.offdiag.gram.core.path_tagged_ports
import graph.offdiag.gram.safe.unit_forward

/-! # Faithful literal state data for last-rooted tagged configurations

The raw mate word determines the actual generated minimum. The literal
last root, its original endpoint side, and its S/B attachment kind then
determine the genuine tag. This retains the distinct tagged copies of one
original endpoint and makes no global strip-fiber assertion.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

/-- Equality of actual last-rooted states can be checked on raw mates,
endpoint side and attachment kind, without an opaque quotient-cast premise. -/
theorem gramActualTaggedLastRootConfiguration_ext {n : ℕ}
    (X Y : GramActualTaggedLastRootConfiguration n)
    (hraw : X.1.2.val.val=Y.1.2.val.val)
    (hside : (gramIntrinsicTaggedCorePort_original X.2.val).2=
      (gramIntrinsicTaggedCorePort_original Y.2.val).2)
    (hkind : gramIntrinsicTaggedCorePortKind X.2.val=gramIntrinsicTaggedCorePortKind Y.2.val) : X=Y := by
  rcases X with ⟨X,x⟩
  rcases Y with ⟨Y,y⟩
  have hXY : X=Y := gramMinimalConfigurationRaw_injective hraw
  subst Y
  have he : gramIntrinsicTaggedCorePort_original x.val=gramIntrinsicTaggedCorePort_original y.val :=
    Prod.ext (x.property.trans y.property.symm) hside
  have ht := gramIntrinsicTaggedCorePort_ext_original_kind x.val y.val he hkind
  exact congrArg (fun z=>Sigma.mk X z) (Subtype.ext ht)

@[simp] theorem gramSafePatternEq_taggedPort_kind {k : ℕ} {p q : GramWickPattern k}
    (h : p=q) (z : GramIntrinsicTaggedCorePort p) :
    gramIntrinsicTaggedCorePortKind (GramSafePatternEq.taggedPortEquiv h z)=
      gramIntrinsicTaggedCorePortKind z := by
  cases h
  rfl

@[simp] theorem gramIntrinsicTaggedCorePortCyclicEquiv_kind {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (e : Equiv.Perm (Fin k))
    (he : ∀i,e (nextIndex i)=nextIndex (e i))
    (z : GramIntrinsicTaggedCorePort (p.cyclicReindex e)) :
    gramIntrinsicTaggedCorePortKind (gramIntrinsicTaggedCorePortCyclicEquiv p W e he z)=
      gramIntrinsicTaggedCorePortKind z := by
  change gramIntrinsicDamagedVertexKind
    (gramIntrinsicDamagedVertexCyclicEquiv p e he (gramIntrinsicTaggedCorePort_attachment z).val)=
      gramIntrinsicDamagedVertexKind (gramIntrinsicTaggedCorePort_attachment z).val
  cases (gramIntrinsicTaggedCorePort_attachment z).val <;> rfl

@[simp] theorem gramIntrinsicTaggedCorePortCyclicEquiv_symm_kind {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (e : Equiv.Perm (Fin k))
    (he : ∀i,e (nextIndex i)=nextIndex (e i)) (z : GramIntrinsicTaggedCorePort p) :
    gramIntrinsicTaggedCorePortKind ((gramIntrinsicTaggedCorePortCyclicEquiv p W e he).symm z)=
      gramIntrinsicTaggedCorePortKind z := by
  have h:=gramIntrinsicTaggedCorePortCyclicEquiv_kind p W e he
    ((gramIntrinsicTaggedCorePortCyclicEquiv p W e he).symm z)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

@[simp] theorem gramIntrinsicTaggedCorePortCyclicEquiv_symm_side {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (e : Equiv.Perm (Fin k))
    (he : ∀i,e (nextIndex i)=nextIndex (e i)) (z : GramIntrinsicTaggedCorePort p) :
    (gramIntrinsicTaggedCorePort_original ((gramIntrinsicTaggedCorePortCyclicEquiv p W e he).symm z)).2=
      (gramIntrinsicTaggedCorePort_original z).2 := by
  have h:=congrArg Prod.snd (gramIntrinsicTaggedCorePortCyclicEquiv_original p W e he
    ((gramIntrinsicTaggedCorePortCyclicEquiv p W e he).symm z))
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

@[simp] theorem gramCorePathTaggedPortEquiv_kind {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p)
    (B : GramIntrinsicCleanBlocks (gramMinimalPattern W))
    (S : Quotient (gramMinimalPattern W).sample)
    (A : GramCorePathBoundary (gramMinimalPattern W) B S) (π : Equiv.Perm (Fin 2))
    (hBc : GramIntrinsicBridgeCore (gramMinimalPattern W) (Sum.inr (Sum.inl B)))
    (hSc : GramIntrinsicBridgeCore (gramMinimalPattern W) (Sum.inl S))
    (z : GramIntrinsicTaggedCorePort (gramMinimalPattern W)) :
    gramIntrinsicTaggedCorePortKind (gramCorePathTaggedPortEquiv p W B S A π hBc hSc z)=
      gramIntrinsicTaggedCorePortKind z := by
  change gramIntrinsicDamagedVertexKind
    (gramCorePathDamagedVertexMap p W B S A π (gramIntrinsicTaggedCorePort_attachment z).val)=
      gramIntrinsicDamagedVertexKind (gramIntrinsicTaggedCorePort_attachment z).val
  cases (gramIntrinsicTaggedCorePort_attachment z).val <;> rfl

end EllipsoidFitting.Graph.CompressedLiftGram
