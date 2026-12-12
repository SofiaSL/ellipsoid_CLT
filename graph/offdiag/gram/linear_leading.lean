import graph.offdiag.gram.ordered.leading
import graph.offdiag.gram.ordered.unit_rebuild
import graph.vertical.root.pair.free.interval_chronology
import graph.offdiag.gram.fresh.sample
import graph.offdiag.gram.pattern_eq_segment_metadata

/-!
# Linear leading

This module collects the following parts, each in its own section:

- `linear_leading_insert`: Actual pure leading insertion at a LINEAR sample gap, including zero. Gap zero precedes the old first edge; unlike the ordered cyclic source chart it does not move that gap to the end. Every branch is
- `linear_leading_slots`: Literal original-slot charts of a genuine leading insertion at a linear gap. The old prefix and suffix retain their original four ports; the new interval occupies exactly the stated gap, including gap
-/

/-! ## `linear_leading_insert` -/

section

/-! Actual pure leading insertion at a LINEAR sample gap, including zero.
Gap zero precedes the old first edge; unlike the ordered cyclic source
chart it does not move that gap to the end. Every branch is an actual
checked original raw gluing and has exactly the old generated deficit.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

 def gramLinearLeadingIndex {L t : ℕ} (hL : 0 < L) (p : Fin (L+1)) : Fin ((L+t)-t) :=
  ⟨p.val%L,by have h:=Nat.mod_lt p.val hL;omega⟩

 theorem gramLinearLeadingStart_eq {L t : ℕ} (hL : 0 < L) (ht : 0 < t)
    (p : Fin (L+1)) (hp : p.val≠0) :
    (gramOrderedLeadingStart (k:=L+t) (n:=t) (by omega) (by omega) ht (by omega)
      (gramLinearLeadingIndex (t:=t) hL p)).val=p.val := by
  have hpL:=p.isLt
  by_cases he : p.val=L
  · simp [gramOrderedLeadingStart,gramLinearLeadingIndex,he]
  · have hl : p.val < L := by omega
    simp [gramOrderedLeadingStart,gramLinearLeadingIndex,Nat.mod_eq_of_lt hl,hp]

noncomputable def gramLinearLeadingInsert {L t : ℕ} (hL : 0 < L) (ht : 0 < t)
    (p : Fin (L+1)) (C : GramZeroDefectSlice t) (Q : GramMinimalConfiguration L) :
    GramMinimalConfiguration (L+t) :=
  let R:=gramMinimalConfigurationLengthEquiv (Nat.add_sub_cancel L t).symm Q
  if p.val=0 then
    gramClosedIntervalGluedMinimalConfiguration (by omega : 0 < L+t) ⟨0,by omega⟩ (by omega : t ≤ L+t)
      C.val.1 R.1 C.val.2.val R.2.val
  else gramOrderedLeadingInsert (k:=L+t) (n:=t) (by omega) (by omega) ht (by omega)
    (gramLinearLeadingIndex (t:=t) hL p) C R

 theorem gramLinearLeadingInsert_deficit {L t : ℕ} (hL : 0 < L) (ht : 0 < t)
    (p : Fin (L+1)) (C : GramZeroDefectSlice t) (Q : GramMinimalConfiguration L) :
    gramDimensionDeficit (gramLinearLeadingInsert hL ht p C Q).1=gramDimensionDeficit Q.1 := by
  let R:=gramMinimalConfigurationLengthEquiv (Nat.add_sub_cancel L t).symm Q
  by_cases hp : p.val=0
  · rw [gramLinearLeadingInsert,ite_eq_left hp]
    change gramDimensionDeficit (gramClosedIntervalGluedPattern (by omega : 0 < L+t) ⟨0,by omega⟩
      (by omega : t ≤ L+t) C.val.1 R.1 C.val.2.val R.2.val)=_
    rw [gramClosedIntervalGluedPattern_deficit_of_minimal_exterior (by omega : 0 < L+t) ⟨0,by omega⟩
      (by omega : t ≤ L+t) ht (by omega : 0 < (L+t)-t)
      C.val.1 R.1 C.val.2.val R.2.val C.property R.2.property]
    exact gramMinimalConfigurationLengthEquiv_deficit (Nat.add_sub_cancel L t).symm Q
  · rw [gramLinearLeadingInsert,ite_eq_right hp]
    change gramDimensionDeficit (gramOrderedLeadingInsert (k:=L+t) (n:=t) (by omega) (by omega)
      ht (by omega) (gramLinearLeadingIndex (t:=t) hL p) C R).1=_
    exact (gramOrderedLeadingInsert_deficit (by omega) (by omega) ht (by omega)
      (gramLinearLeadingIndex (t:=t) hL p) C R).trans
        (gramMinimalConfigurationLengthEquiv_deficit (Nat.add_sub_cancel L t).symm Q)

 theorem gramLinearLeadingInsert_zero_raw {L t : ℕ} (hL : 0 < L) (ht : 0 < t)
    (p : Fin (L+1)) (hp : p.val=0) (C : GramZeroDefectSlice t) (Q : GramMinimalConfiguration L) :
    gramMinimalConfigurationRaw (gramLinearLeadingInsert hL ht p C Q)=
      gramClosedIntervalGlue (by omega : 0 < L+t) ⟨0,by omega⟩ (by omega : t ≤ L+t)
        (gramMinimalConfigurationRaw C.val)
        (gramMinimalConfigurationRaw (gramMinimalConfigurationLengthEquiv (Nat.add_sub_cancel L t).symm Q)) := by
  simp only [gramLinearLeadingInsert,ite_eq_left hp]
  rfl

 theorem gramLinearLeadingInsert_positive_raw {L t : ℕ} (hL : 0 < L) (ht : 0 < t)
    (p : Fin (L+1)) (hp : p.val≠0) (C : GramZeroDefectSlice t) (Q : GramMinimalConfiguration L) :
    gramMinimalConfigurationRaw (gramLinearLeadingInsert hL ht p C Q)=
      gramOrderedLeadingInsertRaw (k:=L+t) (n:=t) (by omega) (by omega) ht (by omega)
        (gramLinearLeadingIndex (t:=t) hL p) (gramMinimalConfigurationRaw C.val)
        (gramMinimalConfigurationRaw (gramMinimalConfigurationLengthEquiv (Nat.add_sub_cancel L t).symm Q)) := by
  simp only [gramLinearLeadingInsert,ite_eq_right hp]
  rfl

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `linear_leading_slots` -/

section

/-! Literal original-slot charts of a genuine leading insertion at a
linear gap. The old prefix and suffix retain their original four ports;
the new interval occupies exactly the stated gap, including gap zero. -/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof
open EllipsoidFitting.Graph.VerticalRootPairGramWick.FreeInterval

noncomputable def gramLinearLeadingSlotEquiv {L t : ℕ} (p : Fin (L+1)) :
    GramWickSlot L ⊕ GramWickSlot t ≃ GramWickSlot (L+t) :=
  (Equiv.sumCongr (gramFreshFactorSlotEquiv L).symm
    (gramFreshFactorSlotEquiv t).symm).trans
      ((gramFactorEquiv (t:=t) p).trans (gramFreshFactorSlotEquiv (L+t)))

@[simp] theorem gramLinearLeadingSlotEquiv_old_factor {L t : ℕ} (p : Fin (L+1))
    (x : GramWickSlot L) :
    (gramLinearLeadingSlotEquiv (t:=t) p (Sum.inl x)).1=(oldEdge (t:=t) p x.1.1,x.1.2) := rfl

@[simp] theorem gramLinearLeadingSlotEquiv_new_factor {L t : ℕ} (p : Fin (L+1))
    (x : GramWickSlot t) :
    (gramLinearLeadingSlotEquiv (t:=t) p (Sum.inr x)).1=(newEdge (t:=t) p x.1.1,x.1.2) := rfl

 theorem gramMinimalConfigurationLengthEquiv_raw {L q : ℕ} (h : L=q)
    (Q : GramMinimalConfiguration L) :
    gramMinimalConfigurationRaw (gramMinimalConfigurationLengthEquiv h Q)=
      gramRawLengthCast h (gramMinimalConfigurationRaw Q) := by cases h;rfl

private theorem slot_eq_of_factor {n : ℕ} (x y : GramWickSlot n) (h : x.1=y.1) : x=y :=
  Sigma.ext h (heq_of_eq (Subsingleton.elim _ _))

 theorem gramLinearLeadingRetainedSlot_positive {L t : ℕ} (hL : 0 < L) (ht : 0 < t)
    (p : Fin (L+1)) (hp : p.val ≠ 0) (x : GramWickSlot L) :
    gramOrderedLeadingRetainedSlot (k:=L+t) (n:=t) (by omega) (by omega) ht (by omega)
      (gramLinearLeadingIndex (t:=t) hL p)
      (gramWickSlotLengthCast (Nat.add_sub_cancel L t).symm x)=
        gramLinearLeadingSlotEquiv (t:=t) p (Sum.inl x) := by
  apply slot_eq_of_factor
  apply Prod.ext
  · apply Fin.ext
    change (gramOrderedLeadingRetainedEdge (k:=L+t) (n:=t) (by omega) (by omega) ht (by omega)
      (gramLinearLeadingIndex (t:=t) hL p)
      (gramWickSlotLengthCast (Nat.add_sub_cancel L t).symm x).1.1).val=
        (oldEdge (t:=t) p x.1.1).val
    rw [gramOrderedLeadingRetainedEdge_val,gramWickSlotLengthCast_edge_val]
    have hx:=x.1.1.isLt
    have hpp:=p.isLt
    by_cases he : p.val=L
    · simp [gramLinearLeadingIndex,he,oldEdge,Nat.mod_self,hx]
    · have hl : p.val < L := by omega
      simp [gramLinearLeadingIndex,Nat.mod_eq_of_lt hl,hp,oldEdge]
  · exact gramWickSlotLengthCast_port (Nat.add_sub_cancel L t).symm x

 theorem gramLinearLeadingLocalSlot_positive {L t : ℕ} (hL : 0 < L) (ht : 0 < t)
    (p : Fin (L+1)) (hp : p.val ≠ 0) (x : GramWickSlot t) :
    gramLocalCyclicSlot (k:=L+t) (by omega)
      (gramOrderedLeadingStart (k:=L+t) (n:=t) (by omega) (by omega) ht (by omega)
        (gramLinearLeadingIndex (t:=t) hL p)) (by omega) x=
      gramLinearLeadingSlotEquiv (t:=t) p (Sum.inr x) := by
  apply slot_eq_of_factor
  apply Prod.ext
  · apply Fin.ext
    change (((gramOrderedLeadingStart (k:=L+t) (n:=t) (by omega) (by omega) ht (by omega)
      (gramLinearLeadingIndex (t:=t) hL p)).val+x.1.1.val)%(L+t))=p.val+x.1.1.val
    rw [gramLinearLeadingStart_eq hL ht p hp]
    exact Nat.mod_eq_of_lt (by have hx:=x.1.1.isLt;have hpp:=p.isLt;omega)
  · rfl

 theorem gramLinearLeadingLocalSlot_zero {L t : ℕ} (_hL : 0 < L) (ht : 0 < t)
    (p : Fin (L+1)) (hp : p.val=0) (x : GramWickSlot t) :
    gramLocalCyclicSlot (k:=L+t) (by omega) ⟨0,by omega⟩ (by omega) x=
      gramLinearLeadingSlotEquiv (t:=t) p (Sum.inr x) := by
  apply slot_eq_of_factor
  apply Prod.ext
  · apply Fin.ext
    change (0+x.1.1.val)%(L+t)=p.val+x.1.1.val
    simp only [hp,Nat.zero_add]
    exact Nat.mod_eq_of_lt (by have hx:=x.1.1.isLt;omega)
  · rfl

 theorem gramLinearLeadingRetainedSlot_zero {L t : ℕ} (hL : 0 < L) (ht : 0 < t)
    (p : Fin (L+1)) (hp : p.val=0) (x : GramWickSlot L) :
    gramLocalCyclicSlot (k:=L+t) (by omega) (gramChronologicalEdgeAt (by omega) ⟨0,by omega⟩ t)
      (Nat.sub_le (L+t) t) (gramWickSlotLengthCast (Nat.add_sub_cancel L t).symm x)=
        gramLinearLeadingSlotEquiv (t:=t) p (Sum.inl x) := by
  apply slot_eq_of_factor
  apply Prod.ext
  · apply Fin.ext
    change (((0+t)%(L+t)+(gramWickSlotLengthCast (Nat.add_sub_cancel L t).symm x).1.1.val)%(L+t))=
      (if x.1.1.val < p.val then x.1.1.val else x.1.1.val+t)
    simp only [Nat.zero_add,gramWickSlotLengthCast_edge_val,hp,Nat.not_lt_zero,ite_false]
    rw [
      Nat.mod_eq_of_lt (show t < L+t by omega),
      Nat.mod_eq_of_lt (show t+x.1.1.val < L+t by have hx:=x.1.1.isLt;omega)]
    omega
  · exact gramWickSlotLengthCast_port (Nat.add_sub_cancel L t).symm x

 theorem gramLinearLeadingInsert_old_mate {L t : ℕ} (hL : 0 < L) (ht : 0 < t)
    (p : Fin (L+1)) (C : GramZeroDefectSlice t) (Q : GramMinimalConfiguration L)
    (x : GramWickSlot L) :
    (gramMinimalConfigurationRaw (gramLinearLeadingInsert hL ht p C Q)).val
      (gramLinearLeadingSlotEquiv (t:=t) p (Sum.inl x))=
        gramLinearLeadingSlotEquiv (t:=t) p (Sum.inl ((gramMinimalConfigurationRaw Q).val x)) := by
  let E:=gramWickSlotLengthCast (Nat.add_sub_cancel L t).symm
  let R:=gramMinimalConfigurationLengthEquiv (Nat.add_sub_cancel L t).symm Q
  have hr : gramMinimalConfigurationRaw R=gramRawLengthCast (Nat.add_sub_cancel L t).symm
      (gramMinimalConfigurationRaw Q) := gramMinimalConfigurationLengthEquiv_raw _ Q
  by_cases hp : p.val=0
  · rw [gramLinearLeadingInsert_zero_raw hL ht p hp,
      ←gramLinearLeadingRetainedSlot_zero hL ht p hp x]
    change gramClosedIntervalGluedPerm (k:=L+t) (by omega) ⟨0,by omega⟩ (by omega)
      (gramMinimalConfigurationRaw C.val) (gramMinimalConfigurationRaw R) _=_
    rw [gramClosedIntervalGluedPerm_exterior,hr,gramRawLengthCast_mate]
    exact gramLinearLeadingRetainedSlot_zero hL ht p hp _
  · rw [gramLinearLeadingInsert_positive_raw hL ht p hp,
      ←gramLinearLeadingRetainedSlot_positive hL ht p hp x]
    rw [gramOrderedLeadingInsertRaw_old_mate,hr,gramRawLengthCast_mate]
    exact gramLinearLeadingRetainedSlot_positive hL ht p hp _

 theorem gramLinearLeadingInsert_new_mate {L t : ℕ} (hL : 0 < L) (ht : 0 < t)
    (p : Fin (L+1)) (C : GramZeroDefectSlice t) (Q : GramMinimalConfiguration L)
    (x : GramWickSlot t) :
    (gramMinimalConfigurationRaw (gramLinearLeadingInsert hL ht p C Q)).val
      (gramLinearLeadingSlotEquiv (t:=t) p (Sum.inr x))=
        gramLinearLeadingSlotEquiv (t:=t) p (Sum.inr ((gramMinimalConfigurationRaw C.val).val x)) := by
  by_cases hp : p.val=0
  · rw [gramLinearLeadingInsert_zero_raw hL ht p hp,
      ←gramLinearLeadingLocalSlot_zero hL ht p hp x]
    change gramClosedIntervalGluedPerm (k:=L+t) (by omega) ⟨0,by omega⟩ (by omega)
      (gramMinimalConfigurationRaw C.val) _ _=_
    rw [gramClosedIntervalGluedPerm_local]
    exact gramLinearLeadingLocalSlot_zero hL ht p hp _
  · rw [gramLinearLeadingInsert_positive_raw hL ht p hp,
      ←gramLinearLeadingLocalSlot_positive hL ht p hp x]
    change gramClosedIntervalGluedPerm (k:=L+t) (by omega) _ (by omega)
      (gramMinimalConfigurationRaw C.val) _ _=_
    rw [gramClosedIntervalGluedPerm_local]
    exact gramLinearLeadingLocalSlot_positive hL ht p hp _

end EllipsoidFitting.Graph.CompressedLiftGram

end
