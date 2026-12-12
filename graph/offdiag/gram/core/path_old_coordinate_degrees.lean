import graph.offdiag.gram.core.path_sample_relations
import graph.offdiag.gram.core.path
import graph.offdiag.gram.intrinsic.far

/-!
# Path old coordinate degrees

This module collects the following parts, each in its own section:

- `path_sample_kernel`: The actual generated sample quotient after a clean path insertion
- `path_inserted_pattern`: The actual generated pattern of a two-edge clean incidence stretch
- `path_endpoint_degrees`: Literal endpoint degrees after the actual clean incidence stretch
- `path_old_coordinate_degrees`: Exact incidence transport of every original coordinate class
-/

/-! ## `path_sample_kernel` -/

section

/-! # The actual generated sample quotient after a clean path insertion

The old input is the generated minimum of the original Wick pairing.
The two selected old endpoints become one fresh class; the old-state new
mate restores their old sample connection. Both kernel directions are
proved from actual original and inserted mate generators.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

variable {k : ℕ} (p : GramWickPattern k) (W : GramPatternPairing p)
  (B : GramIntrinsicCleanBlocks (gramMinimalPattern W))
  (S : Quotient (gramMinimalPattern W).sample)
  (A : GramCorePathBoundary (gramMinimalPattern W) B S) (π : Equiv.Perm (Fin 2))

noncomputable def gramCorePathOldSampleQuotientMap :
    Quotient (gramMinimalPattern W).sample→
      Quotient (gramSampleSetoid (gramCorePathInsert A.layout A.side π W.val)) :=
  Quotient.map A.oldSection (fun _ _ h => A.sampleSetoid_oldSection_lift (gramMinimalPairing W) π h)

noncomputable def gramCorePathSampleLabelSection :
    Quotient (gramMinimalPattern W).sample⊕Unit→
      Quotient (gramSampleSetoid (gramCorePathInsert A.layout A.side π W.val)) :=
  Sum.elim (gramCorePathOldSampleQuotientMap p W B S A π)
    (fun _ => Quotient.mk _ A.freshSection)

/-- Every literal position is represented by its old/fresh label. -/
theorem gramCorePathSampleLabelSection_apply (i : Fin (k+2)) :
    Quotient.mk (gramSampleSetoid (gramCorePathInsert A.layout A.side π W.val)) i=
      gramCorePathSampleLabelSection p W B S A π (A.sampleLabel i) := by
  obtain ⟨i,rfl⟩ := (FiniteDoubleGap.edgeEquiv A.layout).surjective i
  cases i with
  | inl e =>
    change Quotient.mk (gramSampleSetoid (gramCorePathInsert A.layout A.side π W.val))
      (FiniteDoubleGap.old A.layout e)=_
    rw [FiniteDoubleGap.edgeEquiv_old,A.sampleLabel_old]
    by_cases he : A.Selected (e,0)
    · rw [ite_eq_left he]
      change Quotient.mk (gramSampleSetoid (gramCorePathInsert A.layout A.side π W.val))
        (FiniteDoubleGap.old A.layout e)=Quotient.mk _ A.freshSection
      have hr0 : (gramSampleSetoid (gramCorePathInsert A.layout A.side π (gramMinimalPairing W).val)).r
          (FiniteDoubleGap.old A.layout e) A.freshSection := by
        simpa only [gramSampleEndpointIndex,Fin.isValue,ite_true] using
          A.selected_related_fresh (gramMinimalPairing W) π (e,0) he
      have hp : (gramMinimalPairing W).val=W.val := rfl
      have hr : (gramSampleSetoid (gramCorePathInsert A.layout A.side π W.val)).r
          (FiniteDoubleGap.old A.layout e) A.freshSection :=
        (congrArg (fun P : GramRawPairing k =>
          (gramSampleSetoid (gramCorePathInsert A.layout A.side π P)).r
            (FiniteDoubleGap.old A.layout e) A.freshSection) hp).mp hr0
      exact @Quotient.sound (Fin (k+2))
        (gramSampleSetoid (gramCorePathInsert A.layout A.side π W.val)) _ _ hr
    · rw [ite_eq_right he]
      change Quotient.mk (gramSampleSetoid (gramCorePathInsert A.layout A.side π W.val))
        (FiniteDoubleGap.old A.layout e)=Quotient.mk _ (A.oldSection e)
      have hh : A.oldSection e=FiniteDoubleGap.old A.layout e := by
        simpa only [gramSampleEndpointIndex,Fin.isValue,ite_true] using
          A.oldSection_of_not_selected (e,0) he
      exact congrArg (Quotient.mk _) hh.symm
  | inr j =>
    rw [A.sampleLabel_new]
    by_cases hz : A.side j=0
    · rw [ite_eq_left hz]
      change Quotient.mk (gramSampleSetoid (gramCorePathInsert A.layout A.side π W.val))
        (FiniteDoubleGap.edgeEquiv A.layout (.inr j))=
          gramCorePathOldSampleQuotientMap p W B S A π S
      have hh : A.oldSection (gramSampleEndpointIndex (A.endpoint j))=
          FiniteDoubleGap.edgeEquiv A.layout (.inr j) := by
        simpa only [hz,gramSampleEndpointIndex,Fin.isValue,ite_true] using A.oldSection_endpoint j
      calc
        Quotient.mk (gramSampleSetoid (gramCorePathInsert A.layout A.side π W.val))
            (FiniteDoubleGap.edgeEquiv A.layout (.inr j))=
            Quotient.mk _ (A.oldSection (gramSampleEndpointIndex (A.endpoint j))) :=
          congrArg (Quotient.mk _) hh.symm
        _=gramCorePathOldSampleQuotientMap p W B S A π
            (Quotient.mk _ (gramSampleEndpointIndex (A.endpoint j))) := rfl
        _=gramCorePathOldSampleQuotientMap p W B S A π S :=
          congrArg (gramCorePathOldSampleQuotientMap p W B S A π) (A.gap_class j)
    · rw [ite_eq_right hz]
      change Quotient.mk (gramSampleSetoid (gramCorePathInsert A.layout A.side π W.val))
        (FiniteDoubleGap.edgeEquiv A.layout (.inr j))=Quotient.mk _ A.freshSection
      have ho : A.side j=1 := by
        have hlt := (A.side j).isLt
        apply Fin.ext
        have hn : (A.side j).val≠0 := fun h => hz (Fin.ext h)
        omega
      have hh : gramSampleEndpointIndex
          (FiniteDoubleGap.old A.layout (A.endpoint j).1,(A.endpoint j).2)=
            FiniteDoubleGap.edgeEquiv A.layout (.inr j) := by
        simpa only [gramCorePathSidePerm_one,ho,one_ne_zero,ite_false,
          gramSampleEndpointIndex,Fin.isValue,ite_true] using A.oldFreshIndex_endpoint j
      apply Quotient.sound
      have hr := A.selected_related_fresh (gramMinimalPairing W) π (A.endpoint j) ⟨j,rfl⟩
      rw [hh] at hr
      exact hr

theorem gramCorePathSampleLabel_kernel_le :
    Setoid.ker A.sampleLabel≤ gramSampleSetoid (gramCorePathInsert A.layout A.side π W.val) := by
  intro a b h
  change A.sampleLabel a=A.sampleLabel b at h
  apply Quotient.exact
  exact (gramCorePathSampleLabelSection_apply p W B S A π a).trans
    ((congrArg (gramCorePathSampleLabelSection p W B S A π) h).trans
      (gramCorePathSampleLabelSection_apply p W B S A π b).symm)

theorem gramCorePathSampleSetoid_eq_label_kernel :
    gramSampleSetoid (gramCorePathInsert A.layout A.side π W.val)=Setoid.ker A.sampleLabel :=
  le_antisymm (A.sampleSetoid_le_label_kernel (gramMinimalPairing W) π)
    (gramCorePathSampleLabel_kernel_le p W B S A π)

noncomputable def gramCorePathSampleQuotientMap :
    Quotient (gramSampleSetoid (gramCorePathInsert A.layout A.side π W.val))→
      Quotient (gramMinimalPattern W).sample⊕Unit :=
  Quotient.lift A.sampleLabel
    (fun _ _ h => A.sampleSetoid_le_label_kernel (gramMinimalPairing W) π h)

/-- The actual generated quotient gains precisely one fresh sample class.
No equality with a supplied sample relation is assumed. -/
noncomputable def gramCorePathSampleQuotientEquiv :
    Quotient (gramSampleSetoid (gramCorePathInsert A.layout A.side π W.val))≃
      Quotient (gramMinimalPattern W).sample⊕Unit := by
  apply Equiv.ofBijective (gramCorePathSampleQuotientMap p W B S A π)
  constructor
  · intro a b
    induction a using Quotient.inductionOn with
    | h a =>
      induction b using Quotient.inductionOn with
      | h b => intro h;exact Quotient.sound (gramCorePathSampleLabel_kernel_le p W B S A π h)
  · intro a
    cases a with
    | inl C =>
      induction C using Quotient.inductionOn with
      | h i => exact ⟨Quotient.mk _ (A.oldSection i),A.sampleLabel_oldSection i⟩
    | inr u =>
      cases u
      exact ⟨Quotient.mk _ A.freshSection,A.sampleLabel_freshSection⟩

theorem gramCorePathSampleClasses_card :
    Nat.card (Quotient (gramSampleSetoid (gramCorePathInsert A.layout A.side π W.val)))=
      Nat.card (Quotient (gramMinimalPattern W).sample)+1 := by
  rw [Nat.card_congr (gramCorePathSampleQuotientEquiv p W B S A π),Nat.card_sum]
  simp only [show Nat.card Unit=1 from Nat.card_unique]

/-- On OLD endpoints the two genuine selected boundary occurrences are
fresh, and every other endpoint retains its original generated class. -/
@[simp] theorem gramCorePathSampleQuotientEquiv_old_endpoint
    (a : GramSampleEndpoint k) (u : Fin 2) :
    gramCorePathSampleQuotientEquiv p W B S A π
      (Quotient.mk _ (gramFactorSample (gramCorePathOldSlot A.layout (gramEndpointSlot a u)).1))=
        if A.Selected a then .inr () else .inl (gramSampleEndpointClass (gramMinimalPattern W) a) := by
  change A.sampleLabel (gramFactorSample (gramCorePathOldSlot A.layout (gramEndpointSlot a u)).1)=_
  simpa only [gramEndpointSlot_endpoint] using A.sampleLabel_old_slot (gramEndpointSlot a u)

@[simp] theorem gramCorePathSampleQuotientEquiv_new_state (j t u : Fin 2) :
    gramCorePathSampleQuotientEquiv p W B S A π
      (Quotient.mk _ (gramFactorSample (gramCorePathNewStateSlot A.layout A.side ((j,t),u)).1))=
        if t=0 then .inl S else .inr () := by
  change A.sampleLabel (gramFactorSample (gramCorePathNewStateSlot A.layout A.side ((j,t),u)).1)=_
  exact A.sampleLabel_new_state_slot j t u

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `path_inserted_pattern` -/

section

/-! # The actual generated pattern of a two-edge clean incidence stretch

The pattern uses the two literal mate-generated kernels. Same-edge port
inequality follows from the proved old-plus-two coordinate quotient, and
the actual inserted raw mate supplies its pairing and its minimum.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

section
variable {k : ℕ} (p : GramWickPattern k) (W : GramPatternPairing p)
variable (B : GramIntrinsicCleanBlocks (gramMinimalPattern W))
variable (S : Quotient (gramMinimalPattern W).sample)
variable (A : GramCorePathBoundary (gramMinimalPattern W) B S) (π : Equiv.Perm (Fin 2))

noncomputable def gramCorePathInsertedPattern : GramWickPattern (k+2) where
  sample := gramSampleSetoid (gramCorePathInsert A.layout A.side π W.val)
  coordinate := gramCoordinateSetoid (gramCorePathInsert A.layout A.side π W.val)
  coordinate_distinct := by
    intro e h
    have he := congrArg (gramCorePathCoordinateQuotientEquiv A.layout A.side π W.val) (Quotient.sound h)
    obtain ⟨z,rfl⟩ := (FiniteDoubleGap.edgeEquiv A.layout).surjective e
    cases z with
    | inl e =>
      change gramCorePathCoordinateQuotientEquiv A.layout A.side π W.val
          (Quotient.mk _ (gramCorePathOldCoordinate A.layout (e,0)))=
        gramCorePathCoordinateQuotientEquiv A.layout A.side π W.val
          (Quotient.mk _ (gramCorePathOldCoordinate A.layout (e,1))) at he
      rw [gramCorePathCoordinateQuotientEquiv_old,gramCorePathCoordinateQuotientEquiv_old] at he
      exact (gramMinimalPattern W).coordinate_distinct e (Quotient.exact (Sum.inl.inj he))
    | inr j =>
      change gramCorePathCoordinateQuotientEquiv A.layout A.side π W.val
          (Quotient.mk _ (gramCorePathNewCoordinate A.layout (j,0)))=
        gramCorePathCoordinateQuotientEquiv A.layout A.side π W.val
          (Quotient.mk _ (gramCorePathNewCoordinate A.layout (j,1))) at he
      rw [gramCorePathCoordinateQuotientEquiv_new,gramCorePathCoordinateQuotientEquiv_new] at he
      have hf := Sum.inr.inj he
      fin_cases j
      · norm_num [gramCorePathNewCoordinateLabel] at hf
      · have hu : (0 : Fin 2)=1 := π.symm.injective (by simp [gramCorePathNewCoordinateLabel] at hf)
        exact zero_ne_one hu

noncomputable def gramCorePathInsertedPairing :
    GramPatternPairing (gramCorePathInsertedPattern p W B S A π) := by
  refine ⟨gramCorePathInsert A.layout A.side π W.val,?_⟩
  intro x
  apply Prod.ext
  · exact Quotient.sound (Relation.EqvGen.rel _ _ (GramSampleStep.mate x))
  · exact Quotient.sound (Relation.EqvGen.rel _ _ (GramCoordinateStep.mate x))

@[simp] theorem gramCorePathInsertedPairing_val :
    (gramCorePathInsertedPairing p W B S A π).val=gramCorePathInsert A.layout A.side π W.val := rfl

/-- Both kernels are exactly generated by the actual inserted mate. -/
theorem gramCorePathInsertedPairing_minimal :
    gramMinimalPattern (gramCorePathInsertedPairing p W B S A π)=
      gramCorePathInsertedPattern p W B S A π := rfl

/-- The two-edge, one-sample, two-coordinate insertion preserves actual deficit. -/
theorem gramCorePathInsert_deficit :
    gramDimensionDeficit (gramCorePathInsertedPattern p W B S A π)=
      gramDimensionDeficit (gramMinimalPattern W) := by
  unfold gramDimensionDeficit
  change 2*((k+2 : ℕ) : ℤ)+2-
    (2*(Nat.card (Quotient (gramSampleSetoid (gramCorePathInsert A.layout A.side π W.val))) : ℤ)+
      (Nat.card (Quotient (gramCoordinateSetoid (gramCorePathInsert A.layout A.side π W.val)))) )=_
  rw [gramCorePathSampleClasses_card p W B S A π,gramCorePathCoordinateClasses_card]
  simp only [gramMinimalPattern,Nat.cast_add,Nat.cast_ofNat]
  ring

noncomputable def gramCorePathSampleClass :
    Quotient (gramMinimalPattern W).sample ↪ Quotient (gramCorePathInsertedPattern p W B S A π).sample :=
  Function.Embedding.inl.trans (gramCorePathSampleQuotientEquiv p W B S A π).symm.toEmbedding

noncomputable def gramCorePathNewSampleClass :
    Quotient (gramCorePathInsertedPattern p W B S A π).sample :=
  (gramCorePathSampleQuotientEquiv p W B S A π).symm (.inr ())

noncomputable def gramCorePathCoordinateClass :
    Quotient (gramMinimalPattern W).coordinate ↪ Quotient (gramCorePathInsertedPattern p W B S A π).coordinate :=
  Function.Embedding.inl.trans
    (gramCorePathCoordinateQuotientEquiv A.layout A.side π W.val).symm.toEmbedding

noncomputable def gramCorePathNewCoordinateClass :
    Fin 2 ↪ Quotient (gramCorePathInsertedPattern p W B S A π).coordinate :=
  Function.Embedding.inr.trans
    (gramCorePathCoordinateQuotientEquiv A.layout A.side π W.val).symm.toEmbedding

theorem gramCorePathOldSampleClass_ne_new (C : Quotient (gramMinimalPattern W).sample) :
    gramCorePathSampleClass p W B S A π C≠gramCorePathNewSampleClass p W B S A π := by
  intro h
  have he := (gramCorePathSampleQuotientEquiv p W B S A π).symm.injective h
  cases he

theorem gramCorePathOldCoordinateClass_ne_new
    (C : Quotient (gramMinimalPattern W).coordinate) (u : Fin 2) :
    gramCorePathCoordinateClass p W B S A π C≠gramCorePathNewCoordinateClass p W B S A π u := by
  intro h
  change (gramCorePathCoordinateQuotientEquiv A.layout A.side π W.val).symm (.inl C)=
    (gramCorePathCoordinateQuotientEquiv A.layout A.side π W.val).symm (.inr u) at h
  have he := (gramCorePathCoordinateQuotientEquiv A.layout A.side π W.val).symm.injective h
  cases he

theorem gramCorePathSampleClass_cases (C : Quotient (gramCorePathInsertedPattern p W B S A π).sample) :
    (∃D,C=gramCorePathSampleClass p W B S A π D) ∨ C=gramCorePathNewSampleClass p W B S A π := by
  obtain ⟨z,rfl⟩ := (gramCorePathSampleQuotientEquiv p W B S A π).symm.surjective C
  cases z with
  | inl D => exact .inl ⟨D,rfl⟩
  | inr u => cases u; exact .inr rfl

theorem gramCorePathCoordinateClass_cases (C : Quotient (gramCorePathInsertedPattern p W B S A π).coordinate) :
    (∃D,C=gramCorePathCoordinateClass p W B S A π D) ∨
      ∃u,C=gramCorePathNewCoordinateClass p W B S A π u := by
  obtain ⟨z,rfl⟩ := (gramCorePathCoordinateQuotientEquiv A.layout A.side π W.val).symm.surjective C
  cases z with
  | inl D => exact .inl ⟨D,rfl⟩
  | inr u => exact .inr ⟨u,rfl⟩

@[simp] theorem gramCorePathCoordinateClass_mk (c : GramCoordinateOccurrence k) :
    Quotient.mk (gramCorePathInsertedPattern p W B S A π).coordinate (gramCorePathOldCoordinate A.layout c)=
      gramCorePathCoordinateClass p W B S A π (Quotient.mk (gramMinimalPattern W).coordinate c) := by
  apply (gramCorePathCoordinateQuotientEquiv A.layout A.side π W.val).injective
  change gramCorePathCoordinateQuotientEquiv A.layout A.side π W.val
    (Quotient.mk _ (gramCorePathOldCoordinate A.layout c))=
      gramCorePathCoordinateQuotientEquiv A.layout A.side π W.val
        ((gramCorePathCoordinateQuotientEquiv A.layout A.side π W.val).symm (.inl (Quotient.mk _ c)))
  rw [Equiv.apply_symm_apply,gramCorePathCoordinateQuotientEquiv_old]

@[simp] theorem gramCorePathNewCoordinateClass_mk (c : GramCoordinateOccurrence 2) :
    Quotient.mk (gramCorePathInsertedPattern p W B S A π).coordinate (gramCorePathNewCoordinate A.layout c)=
      gramCorePathNewCoordinateClass p W B S A π (gramCorePathNewCoordinateLabel π c) := by
  apply (gramCorePathCoordinateQuotientEquiv A.layout A.side π W.val).injective
  change gramCorePathCoordinateQuotientEquiv A.layout A.side π W.val
    (Quotient.mk _ (gramCorePathNewCoordinate A.layout c))=
      gramCorePathCoordinateQuotientEquiv A.layout A.side π W.val
        ((gramCorePathCoordinateQuotientEquiv A.layout A.side π W.val).symm (.inr (gramCorePathNewCoordinateLabel π c)))
  rw [Equiv.apply_symm_apply,gramCorePathCoordinateQuotientEquiv_new]

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `path_endpoint_degrees` -/

section

/-! # Literal endpoint degrees after the actual clean incidence stretch

The two selected old endpoint occurrences move to the fresh sample. All
other old occurrences retain their original generated sample class. The
finite fiber identities below keep both endpoints of old loops distinct.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

section
variable {k : ℕ} (p : GramWickPattern k) (W : GramPatternPairing p)
variable (B : GramIntrinsicCleanBlocks (gramMinimalPattern W))
variable (S : Quotient (gramMinimalPattern W).sample)
variable (A : GramCorePathBoundary (gramMinimalPattern W) B S) (π : Equiv.Perm (Fin 2))

/-- Literal old endpoint embedding, independent of either quotient. -/
def gramCorePathOldEndpoint (L : FiniteDoubleGap.Layout k) :
    GramSampleEndpoint k ↪ GramSampleEndpoint (k+2) where
  toFun a := (FiniteDoubleGap.old L a.1,a.2)
  inj' := by
    intro a b h
    have h1 : FiniteDoubleGap.old L a.1=FiniteDoubleGap.old L b.1 :=
      congrArg (fun z : GramSampleEndpoint (k+2) => z.1) h
    have h2 : a.2=b.2 := congrArg (fun z : GramSampleEndpoint (k+2) => z.2) h
    exact Prod.ext ((FiniteDoubleGap.old_strictMono L).injective h1) h2

/-- The actual old endpoint class is read directly from the proved kernel. -/
theorem gramCorePathOldEndpoint_sample (a : GramSampleEndpoint k) :
    gramSampleEndpointClass (gramCorePathInsertedPattern p W B S A π)
      (gramCorePathOldEndpoint A.layout a)=
      if A.Selected a then gramCorePathNewSampleClass p W B S A π else
        gramCorePathSampleClass p W B S A π (gramSampleEndpointClass (gramMinimalPattern W) a) := by
  apply (gramCorePathSampleQuotientEquiv p W B S A π).injective
  have h := gramCorePathSampleQuotientEquiv_old_endpoint p W B S A π a 0
  have he := gramSlotEndpoint_sample_class (gramCorePathInsertedPattern p W B S A π)
    (gramCorePathOldSlot A.layout (gramEndpointSlot a 0))
  rw [gramCorePathOldSlot_endpoint] at he
  change gramSampleEndpointClass (gramCorePathInsertedPattern p W B S A π)
    (gramCorePathOldEndpoint A.layout a)=
      Quotient.mk (gramSampleSetoid (gramCorePathInsert A.layout A.side π W.val))
        (gramFactorSample (gramCorePathOldSlot A.layout (gramEndpointSlot a 0)).1) at he
  rw [←he] at h
  change gramCorePathSampleQuotientEquiv p W B S A π
    (gramSampleEndpointClass (gramCorePathInsertedPattern p W B S A π)
      (gramCorePathOldEndpoint A.layout a))=_ at h
  rw [h]
  by_cases ha : A.Selected a
  · simp only [ite_eq_left ha]
    change Sum.inr ()=(gramCorePathSampleQuotientEquiv p W B S A π)
      ((gramCorePathSampleQuotientEquiv p W B S A π).symm (.inr ()))
    exact (Equiv.apply_symm_apply _ _).symm
  · simp only [ite_eq_right ha]
    change Sum.inl (gramSampleEndpointClass (gramMinimalPattern W) a)=
      (gramCorePathSampleQuotientEquiv p W B S A π)
        ((gramCorePathSampleQuotientEquiv p W B S A π).symm
          (.inl (gramSampleEndpointClass (gramMinimalPattern W) a)))
    exact (Equiv.apply_symm_apply _ _).symm

/-- An old-image support has exactly its unselected old endpoint fiber
at an old sample class. No new original edge occurs in this support. -/
theorem gramCorePathOldSupport_old_endpoint_fiber (F : Finset (Fin k))
    (T : Quotient (gramMinimalPattern W).sample) :
    (Finset.univ.filter (fun a : GramSampleEndpoint (k+2) =>
      a.1∈F.image (FiniteDoubleGap.old A.layout) ∧
        gramSampleEndpointClass (gramCorePathInsertedPattern p W B S A π) a=
          gramCorePathSampleClass p W B S A π T))=
      (Finset.univ.filter (fun a : GramSampleEndpoint k =>
        a.1∈F ∧ gramSampleEndpointClass (gramMinimalPattern W) a=T ∧ ¬A.Selected a)).image
          (gramCorePathOldEndpoint A.layout) := by
  ext a
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
  constructor
  · rintro ⟨⟨e,he,hea⟩,hs⟩
    let b : GramSampleEndpoint k := (e,a.2)
    have hab : gramCorePathOldEndpoint A.layout b=a := Prod.ext hea rfl
    rw [←hab,gramCorePathOldEndpoint_sample] at hs
    by_cases hb : A.Selected b
    · rw [ite_eq_left hb] at hs
      exact False.elim (gramCorePathOldSampleClass_ne_new p W B S A π T hs.symm)
    · rw [ite_eq_right hb] at hs
      exact ⟨b,⟨he,(gramCorePathSampleClass p W B S A π).injective hs,hb⟩,hab⟩
  · rintro ⟨b,⟨he,hs,hb⟩,rfl⟩
    refine ⟨⟨b.1,he,rfl⟩,?_⟩
    rw [gramCorePathOldEndpoint_sample,ite_eq_right hb,hs]

/-- At the fresh class the old-image support consists precisely of its
selected endpoint occurrences. -/
theorem gramCorePathOldSupport_new_endpoint_fiber (F : Finset (Fin k)) :
    (Finset.univ.filter (fun a : GramSampleEndpoint (k+2) =>
      a.1∈F.image (FiniteDoubleGap.old A.layout) ∧
        gramSampleEndpointClass (gramCorePathInsertedPattern p W B S A π) a=
          gramCorePathNewSampleClass p W B S A π))=
      (Finset.univ.filter (fun a : GramSampleEndpoint k => a.1∈F ∧ A.Selected a)).image
        (gramCorePathOldEndpoint A.layout) := by
  ext a
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
  constructor
  · rintro ⟨⟨e,he,hea⟩,hs⟩
    let b : GramSampleEndpoint k := (e,a.2)
    have hab : gramCorePathOldEndpoint A.layout b=a := Prod.ext hea rfl
    rw [←hab,gramCorePathOldEndpoint_sample] at hs
    by_cases hb : A.Selected b
    · exact ⟨b,⟨he,hb⟩,hab⟩
    · rw [ite_eq_right hb] at hs
      exact False.elim (gramCorePathOldSampleClass_ne_new p W B S A π _ hs)
  · rintro ⟨b,⟨he,hb⟩,rfl⟩
    refine ⟨⟨b.1,he,rfl⟩,?_⟩
    rw [gramCorePathOldEndpoint_sample,ite_eq_left hb]

/-- Exact old-class incidence count as an original endpoint fiber. -/
theorem gramCorePathOldSupport_degree_old (F : Finset (Fin k))
    (T : Quotient (gramMinimalPattern W).sample) :
    gramSampleDegree (gramCorePathInsertedPattern p W B S A π)
      (F.image (FiniteDoubleGap.old A.layout)) (gramCorePathSampleClass p W B S A π T)=
      (Finset.univ.filter (fun a : GramSampleEndpoint k =>
        a.1∈F ∧ gramSampleEndpointClass (gramMinimalPattern W) a=T ∧ ¬A.Selected a)).card := by
  rw [←gramSampleEndpointFiber_card,gramCorePathOldSupport_old_endpoint_fiber,
    Finset.card_image_of_injective _ (gramCorePathOldEndpoint A.layout).injective]

/-- Exact fresh-class incidence count as an original endpoint fiber. -/
theorem gramCorePathOldSupport_degree_new (F : Finset (Fin k)) :
    gramSampleDegree (gramCorePathInsertedPattern p W B S A π)
      (F.image (FiniteDoubleGap.old A.layout)) (gramCorePathNewSampleClass p W B S A π)=
      (Finset.univ.filter (fun a : GramSampleEndpoint k => a.1∈F ∧ A.Selected a)).card := by
  rw [←gramSampleEndpointFiber_card,gramCorePathOldSupport_new_endpoint_fiber,
    Finset.card_image_of_injective _ (gramCorePathOldEndpoint A.layout).injective]

/-- Additive exact degree transport: only the two selected incidences are
removed from the old root class and appear at the genuinely fresh class. -/
theorem gramCorePathOldSupport_degree_balance (F : Finset (Fin k))
    (T : Quotient (gramMinimalPattern W).sample) :
    gramSampleDegree (gramMinimalPattern W) F T=
      gramSampleDegree (gramCorePathInsertedPattern p W B S A π)
        (F.image (FiniteDoubleGap.old A.layout)) (gramCorePathSampleClass p W B S A π T)+
      if T=S then gramSampleDegree (gramCorePathInsertedPattern p W B S A π)
        (F.image (FiniteDoubleGap.old A.layout)) (gramCorePathNewSampleClass p W B S A π) else 0 := by
  rw [gramCorePathOldSupport_degree_old,gramCorePathOldSupport_degree_new,
    ←gramSampleEndpointFiber_card]
  let E := Finset.univ.filter (fun a : GramSampleEndpoint k =>
    a.1∈F ∧ gramSampleEndpointClass (gramMinimalPattern W) a=T)
  have hpart := Finset.card_filter_add_card_filter_not (s:=E) (fun a => A.Selected a)
  have hnot : E.filter (fun a => ¬A.Selected a)=Finset.univ.filter (fun a : GramSampleEndpoint k =>
      a.1∈F ∧ gramSampleEndpointClass (gramMinimalPattern W) a=T ∧ ¬A.Selected a) := by
    ext a
    simp only [E,Finset.mem_filter,Finset.mem_univ,true_and,and_assoc]
  rw [hnot] at hpart
  by_cases hT : T=S
  · subst T
    have hyes : E.filter A.Selected=Finset.univ.filter (fun a : GramSampleEndpoint k =>
        a.1∈F ∧ A.Selected a) := by
      ext a
      simp only [E,Finset.mem_filter,Finset.mem_univ,true_and]
      constructor
      · exact fun h => ⟨h.1.1,h.2⟩
      · rintro ⟨ha,⟨j,rfl⟩⟩
        exact ⟨⟨ha,(A.member j).2⟩,⟨j,rfl⟩⟩
    rw [hyes] at hpart
    simpa only [ite_true,add_comm] using hpart.symm
  · have hyes : E.filter A.Selected=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha
      rcases Finset.mem_filter.mp ha with ⟨he,j,hj⟩
      have hclass := (Finset.mem_filter.mp he).2.2
      have hs := (A.member j).2
      rw [hj] at hs
      exact hT (hclass.symm.trans hs)
    rw [hyes,Finset.card_empty,zero_add] at hpart
    simpa only [ite_eq_right hT,add_zero] using hpart.symm

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `path_old_coordinate_degrees` -/

section

/-! # Exact incidence transport of every original coordinate class

Only the actual selected clean block moves its two incidences at S to
the fresh sample. Every other original coordinate support keeps all of
its sample degrees. No source injectivity beyond actual generated kernels
or block-membership premise is supplied.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

section
variable {k : ℕ} (p : GramWickPattern k) (W : GramPatternPairing p)
variable (B : GramIntrinsicCleanBlocks (gramMinimalPattern W))
variable (S : Quotient (gramMinimalPattern W).sample)
variable (A : GramCorePathBoundary (gramMinimalPattern W) B S) (π : Equiv.Perm (Fin 2))

theorem gramCorePathOldCoordinate_support (C : Quotient (gramMinimalPattern W).coordinate) :
    coordinateEdgeSupport (gramCorePathInsertedPattern p W B S A π)
      (gramCorePathCoordinateClass p W B S A π C)=
      (coordinateEdgeSupport (gramMinimalPattern W) C).image (FiniteDoubleGap.old A.layout) := by
  ext e
  rw [mem_coordinateEdgeSupport_iff_exists]
  change (∃u : Fin 2,Quotient.mk (gramCoordinateSetoid (gramCorePathInsert A.layout A.side π W.val)) (e,u)=
    (gramCorePathCoordinateQuotientEquiv A.layout A.side π W.val).symm (.inl C)) ↔ _
  have hg := gramCorePathCoordinate_old_class_occurs_iff A.layout A.side π W.val C e
  constructor
  · intro he
    obtain ⟨a,ha,u,hu⟩ := hg.mp he
    exact Finset.mem_image.mpr ⟨a,
      (mem_coordinateEdgeSupport_iff_exists (gramMinimalPattern W) C a).mpr ⟨u,hu⟩,ha⟩
  · intro he
    obtain ⟨a,hu,ha⟩ := Finset.mem_image.mp he
    obtain ⟨u,hu⟩ := (mem_coordinateEdgeSupport_iff_exists (gramMinimalPattern W) C a).mp hu
    exact hg.mpr ⟨a,ha,u,hu⟩

theorem gramCorePathNewCoordinate_support (u : Fin 2) :
    coordinateEdgeSupport (gramCorePathInsertedPattern p W B S A π)
      (gramCorePathNewCoordinateClass p W B S A π u)=
        {FiniteDoubleGap.left A.layout,FiniteDoubleGap.right A.layout} := by
  ext e
  rw [mem_coordinateEdgeSupport_iff_exists]
  change (∃v : Fin 2,Quotient.mk (gramCoordinateSetoid (gramCorePathInsert A.layout A.side π W.val)) (e,v)=
    (gramCorePathCoordinateQuotientEquiv A.layout A.side π W.val).symm (.inr u)) ↔ _
  rw [gramCorePathCoordinate_new_class_occurs_iff]
  simp only [Finset.mem_insert,Finset.mem_singleton]

/-- The selected fiber of an original coordinate support is exactly the
two stored literal boundary endpoints, or is empty. -/
theorem gramCorePathCoordinate_selected_fiber
    (C : Quotient (gramMinimalPattern W).coordinate) :
    (Finset.univ.filter (fun a : GramSampleEndpoint k =>
      a.1∈coordinateEdgeSupport (gramMinimalPattern W) C ∧ A.Selected a))=
      if C∈B.val then Finset.univ.image A.endpoint else ∅ := by
  by_cases hC : C∈B.val
  · rw [ite_eq_left hC]
    ext a
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
    constructor
    · exact fun h => h.2
    · rintro ⟨j,rfl⟩
      refine ⟨?_,j,rfl⟩
      rw [←gramIntrinsicCleanBlockEdges_eq_support (gramMinimalPattern W) B C hC]
      exact (A.member j).1
  · rw [ite_eq_right hC]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    rcases (Finset.mem_filter.mp ha).2 with ⟨he,j,hj⟩
    obtain ⟨u,hu⟩ := (mem_coordinateEdgeSupport_iff_exists (gramMinimalPattern W) C a.1).mp he
    have hm := gramIntrinsicCleanBlock_edge_port_mem (gramMinimalPattern W) B a.1
      (by rw [←hj];exact (A.member j).1) u
    rw [hu] at hm
    exact hC hm

theorem gramCorePathCoordinate_selected_card
    (C : Quotient (gramMinimalPattern W).coordinate) :
    (Finset.univ.filter (fun a : GramSampleEndpoint k =>
      a.1∈coordinateEdgeSupport (gramMinimalPattern W) C ∧ A.Selected a)).card=
        if C∈B.val then 2 else 0 := by
  rw [gramCorePathCoordinate_selected_fiber]
  by_cases hC : C∈B.val
  · rw [ite_eq_left hC,ite_eq_left hC,Finset.card_image_of_injective _ A.endpoint.injective]
    simp only [Finset.card_univ,Fintype.card_fin]
  · rw [ite_eq_right hC,ite_eq_right hC,Finset.card_empty]

include A in
/-- The actual selected sample incidence has degree two in each twin class. -/
theorem gramCorePathCoordinate_root_degree
    (C : Quotient (gramMinimalPattern W).coordinate) (hC : C∈B.val) :
    gramSampleDegree (gramMinimalPattern W) (coordinateEdgeSupport (gramMinimalPattern W) C) S=2 := by
  rw [←gramSampleEndpointFiber_card]
  have hf : (Finset.univ.filter (fun a : GramSampleEndpoint k =>
      a.1∈coordinateEdgeSupport (gramMinimalPattern W) C ∧ gramSampleEndpointClass (gramMinimalPattern W) a=S))=
      Finset.univ.image A.endpoint := by
    ext a
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
    constructor
    · rintro ⟨he,hs⟩
      apply A.cover a _ hs
      rw [gramIntrinsicCleanBlockEdges_eq_support (gramMinimalPattern W) B C hC]
      exact he
    · rintro ⟨j,rfl⟩
      refine ⟨?_,(A.member j).2⟩
      rw [←gramIntrinsicCleanBlockEdges_eq_support (gramMinimalPattern W) B C hC]
      exact (A.member j).1
  rw [hf,Finset.card_image_of_injective _ A.endpoint.injective]
  simp only [Finset.card_univ,Fintype.card_fin]

theorem gramCorePathOldCoordinate_degree_new
    (C : Quotient (gramMinimalPattern W).coordinate) :
    gramSampleDegree (gramCorePathInsertedPattern p W B S A π)
      (coordinateEdgeSupport (gramCorePathInsertedPattern p W B S A π)
        (gramCorePathCoordinateClass p W B S A π C))
      (gramCorePathNewSampleClass p W B S A π)=if C∈B.val then 2 else 0 := by
  rw [gramCorePathOldCoordinate_support,gramCorePathOldSupport_degree_new,
    gramCorePathCoordinate_selected_card]

theorem gramCorePathOldCoordinate_degree_old
    (C : Quotient (gramMinimalPattern W).coordinate)
    (T : Quotient (gramMinimalPattern W).sample) :
    gramSampleDegree (gramCorePathInsertedPattern p W B S A π)
      (coordinateEdgeSupport (gramCorePathInsertedPattern p W B S A π)
        (gramCorePathCoordinateClass p W B S A π C))
      (gramCorePathSampleClass p W B S A π T)=
      if C∈B.val ∧ T=S then 0 else
        gramSampleDegree (gramMinimalPattern W) (coordinateEdgeSupport (gramMinimalPattern W) C) T := by
  have hb := gramCorePathOldSupport_degree_balance p W B S A π
    (coordinateEdgeSupport (gramMinimalPattern W) C) T
  rw [gramCorePathOldSupport_degree_new,gramCorePathCoordinate_selected_card] at hb
  rw [gramCorePathOldCoordinate_support]
  by_cases hC : C∈B.val <;> by_cases hT : T=S
  · subst T
    have hroot := gramCorePathCoordinate_root_degree p W B S A C hC
    rw [hroot,ite_eq_left rfl,ite_eq_left hC] at hb
    rw [ite_eq_left ⟨hC,rfl⟩]
    omega
  · rw [ite_eq_right hT] at hb
    simpa only [hC,hT,and_false,ite_false,add_zero] using hb.symm
  · rw [ite_eq_left hT,ite_eq_right hC] at hb
    simpa only [hC,false_and,ite_false,add_zero] using hb.symm
  · rw [ite_eq_right hT] at hb
    simpa only [hC,false_and,ite_false,add_zero] using hb.symm

/-- Zero-or-two sample regularity is preserved and reflected for every
original class; the fresh twin block is treated separately. -/
theorem gramCorePathOldCoordinate_regular_iff
    (C : Quotient (gramMinimalPattern W).coordinate) :
    (∀T,gramSampleDegree (gramCorePathInsertedPattern p W B S A π)
      (coordinateEdgeSupport (gramCorePathInsertedPattern p W B S A π)
        (gramCorePathCoordinateClass p W B S A π C)) T=0 ∨
      gramSampleDegree (gramCorePathInsertedPattern p W B S A π)
      (coordinateEdgeSupport (gramCorePathInsertedPattern p W B S A π)
        (gramCorePathCoordinateClass p W B S A π C)) T=2) ↔
    (∀T,gramSampleDegree (gramMinimalPattern W) (coordinateEdgeSupport (gramMinimalPattern W) C) T=0 ∨
      gramSampleDegree (gramMinimalPattern W) (coordinateEdgeSupport (gramMinimalPattern W) C) T=2) := by
  constructor
  · intro h T
    by_cases hC : C∈B.val
    · exact (B.property.2 C hC).2.2.1 T
    · have ht := h (gramCorePathSampleClass p W B S A π T)
      simpa only [gramCorePathOldCoordinate_degree_old,hC,false_and,ite_false] using ht
  · intro h T
    rcases gramCorePathSampleClass_cases p W B S A π T with ⟨U,rfl⟩|rfl
    · rw [gramCorePathOldCoordinate_degree_old]
      by_cases hc : C∈B.val ∧ U=S
      · exact Or.inl (ite_eq_left hc)
      · simpa only [ite_eq_right hc] using h U
    · rw [gramCorePathOldCoordinate_degree_new]
      by_cases hC : C∈B.val <;> simp [hC]

end
end EllipsoidFitting.Graph.CompressedLiftGram

end
