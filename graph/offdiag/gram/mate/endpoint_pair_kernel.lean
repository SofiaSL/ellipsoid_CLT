import graph.offdiag.gram.mate.endpoint_pair

/-! # Exact generated sample quotient of a raw endpoint-pair insertion

Only the sorted literal endpoint pair and its actual raw crossing law
are supplied. Both sample-kernel inclusions follow from raw mate
generators, even when an erased intrinsic clean support becomes dirty.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof
namespace GramMateEndpointPair

variable {k : ℕ} {P : GramRawPairing k} (E : GramMateEndpointPair P)
  (π : Equiv.Perm (Fin 2))

noncomputable def oldSampleQuotientMap :
    Quotient (gramSampleSetoid P)→
      Quotient (gramSampleSetoid (gramCorePathInsert E.layout E.side π P)) :=
  Quotient.map E.oldSection (fun _ _ h => E.sampleSetoid_oldSection_lift π h)

noncomputable def sampleLabelSection :
    Quotient (gramSampleSetoid P)⊕Unit→
      Quotient (gramSampleSetoid (gramCorePathInsert E.layout E.side π P)) :=
  Sum.elim (E.oldSampleQuotientMap π) (fun _ => Quotient.mk _ E.freshSection)

/-- Every literal position is represented by its old/fresh label. -/
theorem sampleLabelSection_apply (i : Fin (k+2)) :
    Quotient.mk (gramSampleSetoid (gramCorePathInsert E.layout E.side π P)) i=
      E.sampleLabelSection π (E.sampleLabel i) := by
  obtain ⟨i,rfl⟩ := (FiniteDoubleGap.edgeEquiv E.layout).surjective i
  cases i with
  | inl e =>
    change Quotient.mk (gramSampleSetoid (gramCorePathInsert E.layout E.side π P))
      (FiniteDoubleGap.old E.layout e)=_
    rw [FiniteDoubleGap.edgeEquiv_old,E.sampleLabel_old]
    by_cases he : E.Selected (e,0)
    · rw [ite_eq_left he]
      change Quotient.mk (gramSampleSetoid (gramCorePathInsert E.layout E.side π P))
        (FiniteDoubleGap.old E.layout e)=Quotient.mk _ E.freshSection
      have hr : (gramSampleSetoid (gramCorePathInsert E.layout E.side π P)).r
          (FiniteDoubleGap.old E.layout e) E.freshSection := by
        simpa only [gramSampleEndpointIndex,Fin.isValue,ite_true] using
          E.selected_related_fresh π (e,0) he
      exact @Quotient.sound (Fin (k+2))
        (gramSampleSetoid (gramCorePathInsert E.layout E.side π P)) _ _ hr
    · rw [ite_eq_right he]
      change Quotient.mk (gramSampleSetoid (gramCorePathInsert E.layout E.side π P))
        (FiniteDoubleGap.old E.layout e)=Quotient.mk _ (E.oldSection e)
      have hh : E.oldSection e=FiniteDoubleGap.old E.layout e := by
        simpa only [gramSampleEndpointIndex,Fin.isValue,ite_true] using
          E.oldSection_of_not_selected (e,0) he
      exact congrArg (Quotient.mk _) hh.symm
  | inr j =>
    rw [E.sampleLabel_new]
    by_cases hz : E.side j=0
    · rw [ite_eq_left hz]
      change Quotient.mk (gramSampleSetoid (gramCorePathInsert E.layout E.side π P))
        (FiniteDoubleGap.edgeEquiv E.layout (.inr j))=
          E.oldSampleQuotientMap π E.sampleClass
      have hh : E.oldSection (gramSampleEndpointIndex (E.endpoint j))=
          FiniteDoubleGap.edgeEquiv E.layout (.inr j) := by
        simpa only [hz,gramSampleEndpointIndex,Fin.isValue,ite_true] using E.oldSection_endpoint j
      calc
        Quotient.mk (gramSampleSetoid (gramCorePathInsert E.layout E.side π P))
            (FiniteDoubleGap.edgeEquiv E.layout (.inr j))=
            Quotient.mk _ (E.oldSection (gramSampleEndpointIndex (E.endpoint j))) :=
          congrArg (Quotient.mk _) hh.symm
        _=E.oldSampleQuotientMap π
            (Quotient.mk _ (gramSampleEndpointIndex (E.endpoint j))) := rfl
        _=E.oldSampleQuotientMap π E.sampleClass :=
          congrArg (E.oldSampleQuotientMap π) (E.gap_class j)
    · rw [ite_eq_right hz]
      change Quotient.mk (gramSampleSetoid (gramCorePathInsert E.layout E.side π P))
        (FiniteDoubleGap.edgeEquiv E.layout (.inr j))=Quotient.mk _ E.freshSection
      have ho : E.side j=1 := by
        have hlt := (E.side j).isLt
        apply Fin.ext
        have hn : (E.side j).val≠0 := fun h => hz (Fin.ext h)
        omega
      have hh : gramSampleEndpointIndex
          (FiniteDoubleGap.old E.layout (E.endpoint j).1,(E.endpoint j).2)=
            FiniteDoubleGap.edgeEquiv E.layout (.inr j) := by
        simpa only [gramCorePathSidePerm_one,ho,one_ne_zero,ite_false,
          gramSampleEndpointIndex,Fin.isValue,ite_true] using E.oldFreshIndex_endpoint j
      apply Quotient.sound
      have hr := E.selected_related_fresh π (E.endpoint j) ⟨j,rfl⟩
      rw [hh] at hr
      exact hr

theorem sampleLabel_kernel_le :
    Setoid.ker E.sampleLabel≤ gramSampleSetoid (gramCorePathInsert E.layout E.side π P) := by
  intro a b h
  change E.sampleLabel a=E.sampleLabel b at h
  apply Quotient.exact
  exact (E.sampleLabelSection_apply π a).trans
    ((congrArg (E.sampleLabelSection π) h).trans (E.sampleLabelSection_apply π b).symm)

theorem sampleSetoid_eq_label_kernel :
    gramSampleSetoid (gramCorePathInsert E.layout E.side π P)=Setoid.ker E.sampleLabel :=
  le_antisymm (E.sampleSetoid_le_label_kernel π) (E.sampleLabel_kernel_le π)

noncomputable def sampleQuotientMap :
    Quotient (gramSampleSetoid (gramCorePathInsert E.layout E.side π P))→
      Quotient (gramSampleSetoid P)⊕Unit :=
  Quotient.lift E.sampleLabel (fun _ _ h => E.sampleSetoid_le_label_kernel π h)

/-- No old clean-block, generated-minimum or sample-kernel premise is
needed: the literal raw pair gains exactly one fresh sample class. -/
noncomputable def sampleQuotientEquiv :
    Quotient (gramSampleSetoid (gramCorePathInsert E.layout E.side π P))≃
      Quotient (gramSampleSetoid P)⊕Unit := by
  apply Equiv.ofBijective (E.sampleQuotientMap π)
  constructor
  · intro a b
    induction a using Quotient.inductionOn with
    | h a =>
      induction b using Quotient.inductionOn with
      | h b => intro h;exact Quotient.sound (E.sampleLabel_kernel_le π h)
  · intro a
    cases a with
    | inl C =>
      induction C using Quotient.inductionOn with
      | h i => exact ⟨Quotient.mk _ (E.oldSection i),E.sampleLabel_oldSection i⟩
    | inr u =>
      cases u
      exact ⟨Quotient.mk _ E.freshSection,E.sampleLabel_freshSection⟩

theorem sampleClasses_card :
    Nat.card (Quotient (gramSampleSetoid (gramCorePathInsert E.layout E.side π P)))=
      Nat.card (Quotient (gramSampleSetoid P))+1 := by
  rw [Nat.card_congr (E.sampleQuotientEquiv π),Nat.card_sum]
  simp only [show Nat.card Unit=1 from Nat.card_unique]

@[simp] theorem sampleQuotientEquiv_old_endpoint (a : GramSampleEndpoint k) (u : Fin 2) :
    E.sampleQuotientEquiv π
      (Quotient.mk _ (gramFactorSample (gramCorePathOldSlot E.layout (gramEndpointSlot a u)).1))=
        if E.Selected a then .inr () else .inl (gramRawSampleEndpointClass P a) := by
  change E.sampleLabel (gramFactorSample (gramCorePathOldSlot E.layout (gramEndpointSlot a u)).1)=_
  simpa only [gramEndpointSlot_endpoint] using E.sampleLabel_old_slot (gramEndpointSlot a u)

@[simp] theorem sampleQuotientEquiv_new_state (j t u : Fin 2) :
    E.sampleQuotientEquiv π
      (Quotient.mk _ (gramFactorSample (gramCorePathNewStateSlot E.layout E.side ((j,t),u)).1))=
        if t=0 then .inl E.sampleClass else .inr () := by
  change E.sampleLabel (gramFactorSample (gramCorePathNewStateSlot E.layout E.side ((j,t),u)).1)=_
  exact E.sampleLabel_new_state_slot j t u

end GramMateEndpointPair
end EllipsoidFitting.Graph.CompressedLiftGram
