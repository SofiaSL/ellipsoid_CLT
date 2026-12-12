import graph.centered.copy_identification_loss
import graph.wick.copy_partition

/-!
# Coordinate Wick witnesses as genuine full-slot colored pairings

The equivalence retains the actual global mate permutation. Consequently
copy isolation in the generic Gaussian centering formula is precisely copy
isolation in the graph-specific witness, with no surrogate matching notion.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.Wick

def slotPairingEquiv {A B I : Type*} (E : A ≃ B) (color : B → I) :
    Pairing (fun a => color (E a)) ≃ Pairing color where
  toFun P := ⟨E.symm.trans (P.val.trans E),
    fun b => by simp only [Equiv.trans_apply,Equiv.apply_symm_apply,
      Equiv.symm_apply_apply,P.property.1],
    fun b h => P.property.2 (E.symm b) (by simpa only [Equiv.trans_apply,
      Equiv.apply_symm_apply] using h)⟩
  invFun P := ⟨E.trans (P.val.trans E.symm),
    fun a => by simp only [Equiv.trans_apply,Equiv.apply_symm_apply,
      Equiv.symm_apply_apply,P.property.1],
    fun a h => P.property.2 (E a) (by simpa only [Equiv.trans_apply,
      Equiv.apply_symm_apply] using h)⟩
  left_inv P := by
    apply Subtype.ext
    apply Equiv.ext
    intro a
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
  right_inv P := by
    apply Subtype.ext
    apply Equiv.ext
    intro b
    simp only [Equiv.trans_apply,Equiv.apply_symm_apply]

@[simp] theorem slotPairingEquiv_apply {A B I : Type*} (E : A ≃ B) (color : B → I)
    (P : Pairing (fun a => color (E a))) (a : A) :
    ((slotPairingEquiv E color P).val (E a)) = E (P.val a) := by
  change E (P.val (E.symm (E a))) = _
  rw [Equiv.symm_apply_apply]

theorem preservesPartition_embedding_iff {α ι Q R : Type*} {color : α → ι}
    (part : α → Q) (E : Q ↪ R) (P : Pairing color) :
    PreservesPartition (fun a => E (part a)) P ↔ PreservesPartition part P :=
  ⟨fun h a => E.injective (h a),fun h a => congrArg E (h a)⟩

end EllipsoidFitting.Graph.Wick

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

/-- The actual slots at one coordinate class are exactly the corresponding
fiber of original global slots, preserving the original incidence color. -/
def coordinateSlotFiberEquiv {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (q : OverlapCoordinate p) :
    CoordinateSlots p q.1 q.2 ≃
      Wick.PartitionFiber (fun a : FourierSlotOccurrence τ => overlapCoordinateOf p a.1) q where
  toFun a := ⟨⟨a.1,⟨a.2.val,by
    have h := a.2.isLt
    unfold overlapCoordinateDegree at h
    split_ifs at h
    · exact h
    · omega⟩⟩,coordinateSlot_coordinate p q a⟩
  invFun a := ⟨a.val.1,⟨a.val.2.val,by
    simpa only [overlapCoordinateDegree,a.property,ite_true] using a.val.2.isLt⟩⟩
  left_inv a := by
    apply Sigma.ext rfl
    exact heq_of_eq (Fin.ext rfl)
  right_inv a := by
    apply Subtype.ext
    apply Sigma.ext rfl
    exact heq_of_eq (Fin.ext rfl)

@[simp] theorem coordinateSlotFiberEquiv_val {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (q : OverlapCoordinate p)
    (a : CoordinateSlots p q.1 q.2) :
    ((coordinateSlotFiberEquiv p q) a).val = actualCoordinateSlotEquiv p ⟨q,a⟩ := rfl

noncomputable def overlapWickGlobalPairingEquiv {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) : OverlapWickWitness p ≃
      {P : Wick.Pairing (fun a : FourierSlotOccurrence τ => a.1) //
        Wick.PreservesPartition (fun a => overlapCoordinateOf p a.1) P} :=
  (Equiv.piCongrRight (fun q => Wick.slotPairingEquiv (coordinateSlotFiberEquiv p q)
    (fun a => a.val.1))).trans
    (Wick.partitionPairingEquiv (fun a : FourierSlotOccurrence τ => a.1)
      (fun a => overlapCoordinateOf p a.1)).symm

/-- The global pairing in the equivalence has exactly the checked original
slot mate permutation of the coordinate-family witness. -/
theorem overlapWickGlobalPairingEquiv_mate {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (W : OverlapWickWitness p) (a : FourierSlotOccurrence τ) :
    ((overlapWickGlobalPairingEquiv p W).val).val a = W.mate a := by
  obtain ⟨⟨q,b⟩,rfl⟩ := (actualCoordinateSlotEquiv p).surjective a
  let E := Wick.partitionPairingEquiv (fun a : FourierSlotOccurrence τ => a.1)
    (fun a => overlapCoordinateOf p a.1)
  let V := fun q => Wick.slotPairingEquiv (coordinateSlotFiberEquiv p q)
    (fun a => a.val.1) (W q)
  have h : E (overlapWickGlobalPairingEquiv p W) = V := E.apply_symm_apply V
  have hh := congrArg (fun F : ∀ r : OverlapCoordinate p,
    Wick.Pairing (fun a : Wick.PartitionFiber
      (fun a : FourierSlotOccurrence τ => overlapCoordinateOf p a.1) r => a.val.1) =>
      ((F q).val ((coordinateSlotFiberEquiv p q) b)).val) h
  change ((overlapWickGlobalPairingEquiv p W).val).val
    (((coordinateSlotFiberEquiv p q) b).val) =
      ((Wick.slotPairingEquiv (coordinateSlotFiberEquiv p q)
        (fun a => a.val.1) (W q)).val ((coordinateSlotFiberEquiv p q) b)).val at hh
  have hv := congrArg (fun a : Wick.PartitionFiber
    (fun a : FourierSlotOccurrence τ => overlapCoordinateOf p a.1) q => a.val)
      (Wick.slotPairingEquiv_apply (coordinateSlotFiberEquiv p q)
        (fun a => a.val.1) (W q) b)
  exact (hh.trans hv).trans (W.mate_tagged q b).symm

theorem overlapWickGlobalPairingEquiv_isolated_iff {k : ℕ}
    {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) {C : Type*}
    (copy : Fin k → C) (W : OverlapWickWitness p) (c : C) :
    Wick.CopyIsolated (fun a : FourierSlotOccurrence τ => copy a.1.1)
      (overlapWickGlobalPairingEquiv p W).val c ↔ WickCopyIsolated copy W c := by
  unfold Wick.CopyIsolated WickCopyIsolated
  simp_rw [overlapWickGlobalPairingEquiv_mate]

theorem overlapWickGlobalPairingEquiv_isolatedCopies {k : ℕ}
    {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) {C : Type*} [Fintype C]
    (copy : Fin k → C) (W : OverlapWickWitness p) :
    Wick.isolatedCopies (fun a : FourierSlotOccurrence τ => copy a.1.1)
      (overlapWickGlobalPairingEquiv p W).val = wickIsolatedCopies copy W := by
  classical
  ext c
  simp only [Wick.isolatedCopies,wickIsolatedCopies,Finset.mem_filter,Finset.mem_univ,
    true_and,overlapWickGlobalPairingEquiv_isolated_iff]

end EllipsoidFitting.Graph.OriginalEstimatesProof
