import graph.offdiag.gram.core.path
import graph.offdiag.gram.core.path_sample_relations

/-!
# Endpoint pair

This module collects the following parts, each in its own section:

- `endpoint_pair`: A genuine closed pair of original sample endpoints
- `endpoint_pair_label`: Literal old/fresh labels for a genuine raw mate-endpoint pair
- `endpoint_pair_section`: Literal sections for a general closed original endpoint pair
- `endpoint_pair_relations`: Actual generated sample relations of a general closed endpoint pair
-/

/-! ## `endpoint_pair` -/

section

/-! # A genuine closed pair of original sample endpoints

The data is a sorted pair of literal endpoints and their exact original
raw mate-endpoint law. No sample class, minimum, clean block, kernel or
deficit statement is a field. The shared generated sample class and
selected-fiber invariance are derived from the actual raw mates.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

@[simp] theorem gramEndpointSlot_sample_index {k : ℕ} (a : GramSampleEndpoint k) (u : Fin 2) :
    gramFactorSample (gramEndpointSlot a u).1=gramSampleEndpointIndex a := by
  rw [←gramSlotEndpoint_index,gramEndpointSlot_endpoint]

def gramRawSampleEndpointClass {k : ℕ} (P : GramRawPairing k) (a : GramSampleEndpoint k) :
    Quotient (gramSampleSetoid P) := Quotient.mk _ (gramSampleEndpointIndex a)

structure GramMateEndpointPair {k : ℕ} (P : GramRawPairing k) where
  endpoint : Fin 2↪GramSampleEndpoint k
  ordered : gramCorePathEndpointKey (endpoint 0)< gramCorePathEndpointKey (endpoint 1)
  mate_endpoint : ∀j u : Fin 2,
    gramSlotEndpoint (P.val (gramEndpointSlot (endpoint j) u))=
      endpoint (if j=0 then 1 else 0)

namespace GramMateEndpointPair
variable {k : ℕ} {P : GramRawPairing k}

def layout (E : GramMateEndpointPair P) : FiniteDoubleGap.Layout k where
  leftGap := gramSampleEndpointIndex (E.endpoint 0)
  rightGap := gramSampleEndpointIndex (E.endpoint 1)
  ordered := by
    have ho := E.ordered
    have h0 := gramCorePathSideCode_le_one (E.endpoint 0).2
    have h1 := gramCorePathSideCode_le_one (E.endpoint 1).2
    unfold gramCorePathEndpointKey at ho
    change (gramSampleEndpointIndex (E.endpoint 0)).val≤(gramSampleEndpointIndex (E.endpoint 1)).val
    omega

def side (E : GramMateEndpointPair P) (j : Fin 2) : Fin 2 := (E.endpoint j).2

def Selected (E : GramMateEndpointPair P) (a : GramSampleEndpoint k) : Prop :=
  ∃j,E.endpoint j=a

def sampleClass (E : GramMateEndpointPair P) : Quotient (gramSampleSetoid P) :=
  gramRawSampleEndpointClass P (E.endpoint 0)

private theorem matePair_fin_two_cases (j : Fin 2) : j=0 ∨ j=1 := by
  by_cases h : j=0
  · exact Or.inl h
  · right
    apply Fin.ext
    have hn : j.val≠0 := fun hh => h (Fin.ext hh)
    have hj := j.isLt
    omega

/-- The shared class is a consequence of one real raw mate generator. -/
theorem endpoint_class (E : GramMateEndpointPair P) (j : Fin 2) :
    gramRawSampleEndpointClass P (E.endpoint j)=E.sampleClass := by
  rcases matePair_fin_two_cases j with rfl|rfl
  · rfl
  · have hm : gramSlotEndpoint (P.val (gramEndpointSlot (E.endpoint 0) 0))=E.endpoint 1 := by
      simpa using E.mate_endpoint 0 0
    have hmate : gramFactorSample (P.val (gramEndpointSlot (E.endpoint 0) 0)).1=
        gramSampleEndpointIndex (E.endpoint 1) :=
      (gramSlotEndpoint_index _).symm.trans (congrArg gramSampleEndpointIndex hm)
    have hsource := gramEndpointSlot_sample_index (E.endpoint 0) 0
    have hg : (gramSampleSetoid P).r
        (gramFactorSample (P.val (gramEndpointSlot (E.endpoint 0) 0)).1)
        (gramFactorSample (gramEndpointSlot (E.endpoint 0) 0).1) :=
      Relation.EqvGen.rel _ _ (GramSampleStep.mate (gramEndpointSlot (E.endpoint 0) 0))
    have hr : (gramSampleSetoid P).r (gramSampleEndpointIndex (E.endpoint 1))
        (gramSampleEndpointIndex (E.endpoint 0)) :=
      (congrArg₂ (fun a b : Fin k => (gramSampleSetoid P).r a b) hmate hsource).mp hg
    exact @Quotient.sound (Fin k) (gramSampleSetoid P) _ _ hr

theorem selected_class (E : GramMateEndpointPair P) (a : GramSampleEndpoint k)
    (ha : E.Selected a) : gramRawSampleEndpointClass P a=E.sampleClass := by
  obtain ⟨j,rfl⟩ := ha
  exact E.endpoint_class j

theorem selected_iff (E : GramMateEndpointPair P) (a : GramSampleEndpoint k) :
    E.Selected a ↔
      (gramSampleEndpointIndex a=E.layout.leftGap ∧ a.2=E.side 0) ∨
      (gramSampleEndpointIndex a=E.layout.rightGap ∧ a.2=E.side 1) := by
  constructor
  · rintro ⟨j,rfl⟩
    rcases matePair_fin_two_cases j with rfl|rfl
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr ⟨rfl,rfl⟩
  · rintro (⟨hi,hs⟩|⟨hi,hs⟩)
    · exact ⟨0,gramSampleEndpoint_eq_of_index_and_side _ _ hi.symm hs.symm⟩
    · exact ⟨1,gramSampleEndpoint_eq_of_index_and_side _ _ hi.symm hs.symm⟩

theorem equal_gap_sides (E : GramMateEndpointPair P)
    (he : E.layout.leftGap=E.layout.rightGap) : E.side 0=1 ∧ E.side 1=0 := by
  have hi : (gramSampleEndpointIndex (E.endpoint 0)).val=(gramSampleEndpointIndex (E.endpoint 1)).val :=
    congrArg (fun j : Fin k => j.val) he
  have ho := E.ordered
  unfold gramCorePathEndpointKey at ho
  have hc : gramCorePathSideCode (E.side 0)< gramCorePathSideCode (E.side 1) := by
    change gramCorePathSideCode (E.endpoint 0).2< gramCorePathSideCode (E.endpoint 1).2
    omega
  exact (gramCorePathSideCode_lt_iff _ _).mp hc

theorem selected_mate_of_selected (E : GramMateEndpointPair P) (x : GramWickSlot k)
    (hx : E.Selected (gramSlotEndpoint x)) : E.Selected (gramSlotEndpoint (P.val x)) := by
  obtain ⟨j,hj⟩ := hx
  have he : gramEndpointSlot (E.endpoint j) (gramSlotPort x)=x := by
    rw [hj,gramEndpointSlot_eta]
  have hm := E.mate_endpoint j (gramSlotPort x)
  rw [he] at hm
  exact ⟨if j=0 then 1 else 0,hm.symm⟩

theorem selected_mate_iff (E : GramMateEndpointPair P) (x : GramWickSlot k) :
    E.Selected (gramSlotEndpoint (P.val x)) ↔ E.Selected (gramSlotEndpoint x) := by
  constructor
  · intro h
    have hh := E.selected_mate_of_selected (P.val x) h
    simpa only [P.property.1] using hh
  · exact E.selected_mate_of_selected x

end GramMateEndpointPair

/-- Every actual clean-incidence boundary supplies the generic raw data.
Later dirty-old inverse constructors need not assert this cleanliness. -/
def GramCorePathBoundary.toMateEndpointPair {k : ℕ} {p : GramWickPattern k}
    {B : GramIntrinsicCleanBlocks p} {S : Quotient p.sample}
    (A : GramCorePathBoundary p B S) (W : GramPatternPairing p) : GramMateEndpointPair W.val where
  endpoint := A.endpoint
  ordered := A.ordered
  mate_endpoint := A.mate_endpoint W

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `endpoint_pair_label` -/

section

/-! # Literal old/fresh labels for a genuine raw mate-endpoint pair

The shared old generated sample class was derived from the actual mate
law. The labels below use only that class, the sorted literal endpoints,
and actual double-gap successor laws; no clean support is required.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

@[simp] theorem gramRawSampleEndpointClass_index {k : ℕ} (P : GramRawPairing k)
    (a : GramSampleEndpoint k) :
    gramRawSampleEndpointClass P a=Quotient.mk (gramSampleSetoid P) (gramSampleEndpointIndex a) := rfl

namespace GramMateEndpointPair
variable {k : ℕ} {P : GramRawPairing k}

theorem gap_class (E : GramMateEndpointPair P) (j : Fin 2) :
    Quotient.mk (gramSampleSetoid P) (gramSampleEndpointIndex (E.endpoint j))=E.sampleClass :=
  E.endpoint_class j

theorem class_eq_of_left (E : GramMateEndpointPair P) (a : GramSampleEndpoint k)
    (hi : gramSampleEndpointIndex a=E.layout.leftGap) : gramRawSampleEndpointClass P a=E.sampleClass := by
  rw [gramRawSampleEndpointClass_index,hi]
  exact E.gap_class 0

theorem class_eq_of_right (E : GramMateEndpointPair P) (a : GramSampleEndpoint k)
    (hi : gramSampleEndpointIndex a=E.layout.rightGap) : gramRawSampleEndpointClass P a=E.sampleClass := by
  rw [gramRawSampleEndpointClass_index,hi]
  exact E.gap_class 1

theorem not_selected_of_no_gap (E : GramMateEndpointPair P) (a : GramSampleEndpoint k)
    (h0 : gramSampleEndpointIndex a≠E.layout.leftGap)
    (h1 : gramSampleEndpointIndex a≠E.layout.rightGap) : ¬E.Selected a := by
  rw [E.selected_iff]
  simp [h0,h1]

theorem selected_target_left (E : GramMateEndpointPair P) (a : GramSampleEndpoint k)
    (hi : gramSampleEndpointIndex a=E.layout.leftGap) (ht : a.2=1) :
    E.Selected a ↔ E.side 0=1 := by
  rw [E.selected_iff]
  constructor
  · rintro (⟨_,hs⟩|⟨h1,hs⟩)
    · exact hs.symm.trans ht
    · have he := E.equal_gap_sides (hi.symm.trans h1)
      have hh : (1 : Fin 2)=0 := ht.symm.trans (hs.trans he.2)
      norm_num at hh
  · intro hs
    exact Or.inl ⟨hi,ht.trans hs.symm⟩

theorem selected_target_right (E : GramMateEndpointPair P) (a : GramSampleEndpoint k)
    (hi : gramSampleEndpointIndex a=E.layout.rightGap) (ht : a.2=1)
    (hne : E.layout.leftGap≠E.layout.rightGap) : E.Selected a ↔ E.side 1=1 := by
  rw [E.selected_iff]
  constructor
  · rintro (⟨h0,_⟩|⟨_,hs⟩)
    · exact False.elim (hne (h0.symm.trans hi))
    · exact hs.symm.trans ht
  · intro hs
    exact Or.inr ⟨hi,ht.trans hs.symm⟩

theorem selected_source_left (E : GramMateEndpointPair P) (a : GramSampleEndpoint k)
    (hi : gramSampleEndpointIndex a=E.layout.leftGap) (ht : a.2=0)
    (hne : E.layout.leftGap≠E.layout.rightGap) : E.Selected a ↔ E.side 0=0 := by
  rw [E.selected_iff]
  constructor
  · rintro (⟨_,hs⟩|⟨h1,_⟩)
    · exact hs.symm.trans ht
    · exact False.elim (hne (hi.symm.trans h1))
  · intro hs
    exact Or.inl ⟨hi,ht.trans hs.symm⟩

theorem selected_source_right (E : GramMateEndpointPair P) (a : GramSampleEndpoint k)
    (hi : gramSampleEndpointIndex a=E.layout.rightGap) (ht : a.2=0) :
    E.Selected a ↔ E.side 1=0 := by
  rw [E.selected_iff]
  constructor
  · rintro (⟨h0,hs⟩|⟨_,hs⟩)
    · have he := E.equal_gap_sides (h0.symm.trans hi)
      have hh : (0 : Fin 2)=1 := ht.symm.trans (hs.trans he.1)
      norm_num at hh
    · exact hs.symm.trans ht
  · intro hs
    exact Or.inr ⟨hi,ht.trans hs.symm⟩

/-- E literal position label, defined without a generated-kernel premise. -/
noncomputable def sampleLabel (E : GramMateEndpointPair P) :
    Fin (k+2)→ Quotient (gramSampleSetoid P)⊕Unit := fun i =>
  match (FiniteDoubleGap.edgeEquiv E.layout).symm i with
  | .inl e => if E.Selected (e,0) then .inr () else .inl (Quotient.mk (gramSampleSetoid P) e)
  | .inr j => if E.side j=0 then .inl E.sampleClass else .inr ()

@[simp] theorem sampleLabel_old (E : GramMateEndpointPair P) (e : Fin k) :
    E.sampleLabel (FiniteDoubleGap.old E.layout e)=
      if E.Selected (e,0) then .inr () else .inl (Quotient.mk (gramSampleSetoid P) e) := by
  change E.sampleLabel (FiniteDoubleGap.edgeEquiv E.layout (.inl e))=_
  simp only [sampleLabel,Equiv.symm_apply_apply]

@[simp] theorem sampleLabel_new (E : GramMateEndpointPair P) (j : Fin 2) :
    E.sampleLabel (FiniteDoubleGap.edgeEquiv E.layout (.inr j))=
      if E.side j=0 then .inl E.sampleClass else .inr () := by
  simp only [sampleLabel,Equiv.symm_apply_apply]

@[simp] theorem sampleLabel_left (E : GramMateEndpointPair P) :
    E.sampleLabel (FiniteDoubleGap.left E.layout)=
      if E.side 0=0 then .inl E.sampleClass else .inr () := E.sampleLabel_new 0

@[simp] theorem sampleLabel_right (E : GramMateEndpointPair P) :
    E.sampleLabel (FiniteDoubleGap.right E.layout)=
      if E.side 1=0 then .inl E.sampleClass else .inr () := E.sampleLabel_new 1

private theorem side_one_of_ne_zero (s : Fin 2) (h : s≠0) : s=1 := by
  fin_cases s
  · exact False.elim (h rfl)
  · rfl

/-- Every old endpoint has its exact intended sample label, including the
cyclic last-to-first successor and the equal-gap boundary. -/
theorem sampleLabel_old_endpoint (E : GramMateEndpointPair P) (a : GramSampleEndpoint k) :
    E.sampleLabel (gramSampleEndpointIndex (FiniteDoubleGap.old E.layout a.1,a.2))=
      if E.Selected a then .inr () else .inl (gramRawSampleEndpointClass P a) := by
  rcases a with ⟨e,t⟩
  fin_cases t
  · change E.sampleLabel (FiniteDoubleGap.old E.layout e)=
      if E.Selected (e,0) then .inr () else .inl (Quotient.mk (gramSampleSetoid P) e)
    exact E.sampleLabel_old e
  · change E.sampleLabel (nextIndex (FiniteDoubleGap.old E.layout e))=
      if E.Selected (e,(1 : Fin 2)) then .inr () else .inl (gramRawSampleEndpointClass P (e,1))
    rw [FiniteDoubleGap.next_old]
    by_cases h0 : nextIndex e=E.layout.leftGap
    · rw [ite_eq_left h0]
      have hc := E.class_eq_of_left (e,1) h0
      have hs := E.selected_target_left (e,1) h0 rfl
      rw [E.sampleLabel_left,hc]
      by_cases hz : E.side 0=0
      · have hn : E.side 0≠1 := by rw [hz];decide
        have hnsel : ¬E.Selected (e,1) := fun h => hn (hs.mp h)
        simp [hz,hnsel]
      · have ho := side_one_of_ne_zero (E.side 0) hz
        have hsel := hs.mpr ho
        simp [hz,hsel]
    · rw [ite_eq_right h0]
      by_cases h1 : nextIndex e=E.layout.rightGap
      · rw [ite_eq_left h1]
        have hne : E.layout.leftGap≠E.layout.rightGap := fun h => h0 (h1.trans h.symm)
        have hc := E.class_eq_of_right (e,1) h1
        have hs := E.selected_target_right (e,1) h1 rfl hne
        rw [E.sampleLabel_right,hc]
        by_cases hz : E.side 1=0
        · have hn : E.side 1≠1 := by rw [hz];decide
          have hnsel : ¬E.Selected (e,1) := fun h => hn (hs.mp h)
          simp [hz,hnsel]
        · have ho := side_one_of_ne_zero (E.side 1) hz
          have hsel := hs.mpr ho
          simp [hz,hsel]
      · rw [ite_eq_right h1]
        have hn := E.not_selected_of_no_gap (e,1) h0 h1
        have hn' := E.not_selected_of_no_gap (nextIndex e,0) h0 h1
        rw [E.sampleLabel_old]
        simp only [ite_eq_right hn',ite_eq_right hn,gramRawSampleEndpointClass,gramSampleEndpointIndex,Fin.isValue,one_ne_zero,ite_false]

/-- New literal endpoint labels are old/fresh according to the boundary
side vector. The common-gap case is forced by incoming-first ordering. -/
theorem sampleLabel_new_endpoint (E : GramMateEndpointPair P) (j t : Fin 2) :
    E.sampleLabel (gramSampleEndpointIndex (FiniteDoubleGap.edgeEquiv E.layout (.inr j),t))=
      if t=E.side j then .inl E.sampleClass else .inr () := by
  fin_cases j <;> fin_cases t
  · change E.sampleLabel (FiniteDoubleGap.left E.layout)=if (0 : Fin 2)=E.side 0 then .inl E.sampleClass else .inr ()
    rw [E.sampleLabel_left]
    simp only [eq_comm]
  · change E.sampleLabel (nextIndex (FiniteDoubleGap.left E.layout))=_
    rw [FiniteDoubleGap.next_left]
    by_cases he : E.layout.leftGap=E.layout.rightGap
    · rw [ite_eq_left he,E.sampleLabel_right]
      have hs := E.equal_gap_sides he
      simp [hs.1,hs.2]
    · rw [ite_eq_right he,E.sampleLabel_old]
      have hs := E.selected_source_left (E.layout.leftGap,0) rfl rfl he
      have hc : Quotient.mk (gramSampleSetoid P) E.layout.leftGap=E.sampleClass := E.gap_class 0
      rw [hc]
      by_cases hz : E.side 0=0
      · have hsel := hs.mpr hz
        simp [hz,hsel]
      · have ho := side_one_of_ne_zero (E.side 0) hz
        have hnsel : ¬E.Selected (E.layout.leftGap,0) := fun h => hz (hs.mp h)
        simp [ho,hnsel]
  · change E.sampleLabel (FiniteDoubleGap.right E.layout)=if (0 : Fin 2)=E.side 1 then .inl E.sampleClass else .inr ()
    rw [E.sampleLabel_right]
    simp only [eq_comm]
  · change E.sampleLabel (nextIndex (FiniteDoubleGap.right E.layout))=_
    rw [FiniteDoubleGap.next_right,E.sampleLabel_old]
    have hs := E.selected_source_right (E.layout.rightGap,0) rfl rfl
    have hc : Quotient.mk (gramSampleSetoid P) E.layout.rightGap=E.sampleClass := E.gap_class 1
    rw [hc]
    by_cases hz : E.side 1=0
    · have hsel := hs.mpr hz
      simp [hz,hsel]
    · have ho := side_one_of_ne_zero (E.side 1) hz
      have hnsel : ¬E.Selected (E.layout.rightGap,0) := fun h => hz (hs.mp h)
      simp [ho,hnsel]

theorem sampleLabel_new_state (E : GramMateEndpointPair P) (j t : Fin 2) :
    E.sampleLabel (gramSampleEndpointIndex
      (FiniteDoubleGap.edgeEquiv E.layout (.inr j),gramCorePathSidePerm (E.side j) t))=
      if t=0 then .inl E.sampleClass else .inr () := by
  rw [E.sampleLabel_new_endpoint]
  have hh : gramCorePathSidePerm (E.side j) t=E.side j ↔ t=0 := by
    constructor
    · intro h
      apply (gramCorePathSidePerm (E.side j)).injective
      exact h.trans (gramCorePathSidePerm_zero (E.side j)).symm
    · intro h
      subst t
      exact gramCorePathSidePerm_zero (E.side j)
  by_cases ht : t=0
  · simp [ht,gramCorePathSidePerm_zero]
  · have hn : gramCorePathSidePerm (E.side j) t≠E.side j := fun h => ht (hh.mp h)
    simp only [ite_eq_right hn,ite_eq_right ht]


end GramMateEndpointPair
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `endpoint_pair_section` -/

section

/-! # Literal sections for a general closed original endpoint pair

These are the actual Fin-coordinate sections, including equal gaps.
Only sorted endpoint geometry is used; no clean old block is assumed.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof
namespace GramMateEndpointPair
variable {k : ℕ} {P : GramRawPairing k}

noncomputable def oldSection (E : GramMateEndpointPair P) (i : Fin k) : Fin (k+2) :=
  if i=E.layout.leftGap ∧ E.side 0=0 then FiniteDoubleGap.left E.layout else
    if i=E.layout.rightGap ∧ E.side 1=0 then FiniteDoubleGap.right E.layout else
      FiniteDoubleGap.old E.layout i

private theorem side_zero_or_one (s : Fin 2) : s=0 ∨ s=1 := by
  fin_cases s <;> simp

private theorem side_zero_of_ne_one (s : Fin 2) (hs : s≠1) : s=0 := by
  rcases side_zero_or_one s with h|h
  · exact h
  · exact False.elim (hs h)

/-- Every unselected original endpoint literally uses the old section. -/
theorem oldSection_of_not_selected (E : GramMateEndpointPair P) (a : GramSampleEndpoint k)
    (ha : ¬E.Selected a) :
    E.oldSection (gramSampleEndpointIndex a)=
      gramSampleEndpointIndex (FiniteDoubleGap.old E.layout a.1,a.2) := by
  rcases a with ⟨e,t⟩
  fin_cases t
  · have h0 : ¬(e=E.layout.leftGap ∧ E.side 0=0) := by
      rintro ⟨hi,hs⟩
      exact ha ((E.selected_iff (e,0)).mpr (Or.inl ⟨hi,hs.symm⟩))
    have h1 : ¬(e=E.layout.rightGap ∧ E.side 1=0) := by
      rintro ⟨hi,hs⟩
      exact ha ((E.selected_iff (e,0)).mpr (Or.inr ⟨hi,hs.symm⟩))
    change E.oldSection e=FiniteDoubleGap.old E.layout e
    simp only [oldSection,ite_eq_right h0,ite_eq_right h1]
  · change E.oldSection (nextIndex e)=nextIndex (FiniteDoubleGap.old E.layout e)
    rw [FiniteDoubleGap.next_old]
    split_ifs with h0 h1
    · have hn : E.side 0≠1 := fun hs => ha ((E.selected_target_left (e,1) h0 rfl).mpr hs)
      have hz := side_zero_of_ne_one (E.side 0) hn
      simp [oldSection,h0,hz]
    · have hne : E.layout.leftGap≠E.layout.rightGap := fun he => h0 (h1.trans he.symm)
      have hn : E.side 1≠1 := fun hs => ha ((E.selected_target_right (e,1) h1 rfl hne).mpr hs)
      have hz := side_zero_of_ne_one (E.side 1) hn
      simp [oldSection,h1,hz,Ne.symm hne]
    · simp [oldSection,h0,h1]

/-- The old state of either inserted endpoint is the same literal old section. -/
theorem oldSection_endpoint (E : GramMateEndpointPair P) (j : Fin 2) :
    E.oldSection (gramSampleEndpointIndex (E.endpoint j))=
      gramSampleEndpointIndex (FiniteDoubleGap.edgeEquiv E.layout (.inr j),E.side j) := by
  fin_cases j
  · change E.oldSection E.layout.leftGap=
      gramSampleEndpointIndex (FiniteDoubleGap.left E.layout,E.side 0)
    rcases side_zero_or_one (E.side 0) with hs|hs
    · simp [oldSection,gramSampleEndpointIndex,hs]
    · simp only [gramSampleEndpointIndex,hs,one_ne_zero,ite_false]
      rw [FiniteDoubleGap.next_left]
      by_cases he : E.layout.leftGap=E.layout.rightGap
      · have h := E.equal_gap_sides he
        simp [oldSection,hs,he,h.2]
      · simp [oldSection,hs,he]
  · change E.oldSection E.layout.rightGap=
      gramSampleEndpointIndex (FiniteDoubleGap.right E.layout,E.side 1)
    rcases side_zero_or_one (E.side 1) with hs|hs
    · have hn : ¬(E.layout.rightGap=E.layout.leftGap ∧ E.side 0=0) := by
        rintro ⟨he,hz⟩
        have h := E.equal_gap_sides he.symm
        have hh : (0 : Fin 2)=1 := hz.symm.trans h.1
        norm_num at hh
      simp [oldSection,hn,hs,gramSampleEndpointIndex]
    · have hn : E.layout.rightGap≠E.layout.leftGap := by
        intro he
        have h := E.equal_gap_sides he.symm
        have hh : (1 : Fin 2)=0 := hs.symm.trans h.2
        norm_num at hh
      simp [oldSection,hn,hs,gramSampleEndpointIndex,FiniteDoubleGap.next_right]

/-- The fresh state of each inserted endpoint is literally the old selected endpoint. -/
theorem oldFreshIndex_endpoint (E : GramMateEndpointPair P) (j : Fin 2) :
    gramSampleEndpointIndex (FiniteDoubleGap.old E.layout (E.endpoint j).1,(E.endpoint j).2)=
      gramSampleEndpointIndex (FiniteDoubleGap.edgeEquiv E.layout (.inr j),
        gramCorePathSidePerm (E.side j) 1) := by
  fin_cases j
  · change gramSampleEndpointIndex (FiniteDoubleGap.old E.layout (E.endpoint 0).1,(E.endpoint 0).2)=
      gramSampleEndpointIndex (FiniteDoubleGap.left E.layout,gramCorePathSidePerm (E.side 0) 1)
    rcases side_zero_or_one (E.side 0) with hs|hs
    · have hs' : (E.endpoint 0).2=0 := hs
      have hi : (E.endpoint 0).1=E.layout.leftGap := by
        change (E.endpoint 0).1=gramSampleEndpointIndex (E.endpoint 0)
        simp [gramSampleEndpointIndex,hs']
      have hn : E.layout.leftGap≠E.layout.rightGap := by
        intro he
        have h := E.equal_gap_sides he
        have hh : (0 : Fin 2)=1 := hs.symm.trans h.1
        norm_num at hh
      simp [gramSampleEndpointIndex,hs',hs,hi,FiniteDoubleGap.next_left,hn]
    · have hs' : (E.endpoint 0).2=1 := hs
      have hi : nextIndex (E.endpoint 0).1=E.layout.leftGap := by
        change nextIndex (E.endpoint 0).1=gramSampleEndpointIndex (E.endpoint 0)
        simp [gramSampleEndpointIndex,hs']
      simp [gramSampleEndpointIndex,hs',hs,FiniteDoubleGap.next_old,hi]
  · change gramSampleEndpointIndex (FiniteDoubleGap.old E.layout (E.endpoint 1).1,(E.endpoint 1).2)=
      gramSampleEndpointIndex (FiniteDoubleGap.right E.layout,gramCorePathSidePerm (E.side 1) 1)
    rcases side_zero_or_one (E.side 1) with hs|hs
    · have hs' : (E.endpoint 1).2=0 := hs
      have hi : (E.endpoint 1).1=E.layout.rightGap := by
        change (E.endpoint 1).1=gramSampleEndpointIndex (E.endpoint 1)
        simp [gramSampleEndpointIndex,hs']
      simp [gramSampleEndpointIndex,hs',hs,hi,FiniteDoubleGap.next_right]
    · have hs' : (E.endpoint 1).2=1 := hs
      have hi : nextIndex (E.endpoint 1).1=E.layout.rightGap := by
        change nextIndex (E.endpoint 1).1=gramSampleEndpointIndex (E.endpoint 1)
        simp [gramSampleEndpointIndex,hs']
      have hn : nextIndex (E.endpoint 1).1≠E.layout.leftGap := by
        intro he
        have h := E.equal_gap_sides (he.symm.trans hi)
        have hh : (1 : Fin 2)=0 := hs.symm.trans h.2
        norm_num at hh
      have hn' : E.layout.rightGap≠E.layout.leftGap := by
        intro he
        exact hn (hi.trans he)
      simp [gramSampleEndpointIndex,hs',hs,FiniteDoubleGap.next_old,hi,hn']

end GramMateEndpointPair
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `endpoint_pair_relations` -/

section

/-! # Actual generated sample relations of a general closed endpoint pair

Selected original mates stay in the pair. New state-zero mates restore
its old generated class, and the original selected mate joins the one
fresh class. No intrinsic-clean old support is used in either direction.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

@[simp] theorem gramRawSampleEndpointClass_slot {k : ℕ} (P : GramRawPairing k)
    (x : GramWickSlot k) :
    gramRawSampleEndpointClass P (gramSlotEndpoint x)=
      Quotient.mk (gramSampleSetoid P) (gramFactorSample x.1) := by
  rw [gramRawSampleEndpointClass_index,gramSlotEndpoint_index]

namespace GramMateEndpointPair
variable {k : ℕ} {P : GramRawPairing k}

theorem sampleLabel_old_slot (E : GramMateEndpointPair P) (x : GramWickSlot k) :
    E.sampleLabel (gramFactorSample (gramCorePathOldSlot E.layout x).1)=
      if E.Selected (gramSlotEndpoint x) then .inr () else
        .inl (gramRawSampleEndpointClass P (gramSlotEndpoint x)) := by
  obtain ⟨⟨a,u⟩,rfl⟩ := (gramEndpointSlotEquiv k).surjective x
  change E.sampleLabel (gramFactorSample (gramCorePathOldSlot E.layout (gramEndpointSlot a u)).1)=
    if E.Selected (gramSlotEndpoint (gramEndpointSlot a u)) then .inr () else
      .inl (gramRawSampleEndpointClass P (gramSlotEndpoint (gramEndpointSlot a u)))
  rw [gramEndpointSlot_endpoint,←gramSlotEndpoint_index,gramCorePathOldSlot_endpoint]
  exact E.sampleLabel_old_endpoint a

theorem sampleLabel_new_state_slot (E : GramMateEndpointPair P) (j t u : Fin 2) :
    E.sampleLabel (gramFactorSample (gramCorePathNewStateSlot E.layout E.side ((j,t),u)).1)=
      if t=0 then .inl E.sampleClass else .inr () := by
  rw [gramCorePathNewStateSlot_apply,gramCorePathNewSlotEquiv_apply,
    ←gramSlotEndpoint_index,gramCorePathNewSlot_endpoint]
  exact E.sampleLabel_new_state j t

theorem sampleLabel_old_mate (E : GramMateEndpointPair P) (x : GramWickSlot k) :
    E.sampleLabel (gramFactorSample (gramCorePathOldSlot E.layout (P.val x)).1)=
      E.sampleLabel (gramFactorSample (gramCorePathOldSlot E.layout x).1) := by
  rw [E.sampleLabel_old_slot,E.sampleLabel_old_slot]
  have hi := E.selected_mate_iff x
  by_cases hx : E.Selected (gramSlotEndpoint x)
  · rw [ite_eq_left (hi.mpr hx),ite_eq_left hx]
  · rw [ite_eq_right (fun h => hx (hi.mp h)),ite_eq_right hx]
    apply congrArg Sum.inl
    rw [gramRawSampleEndpointClass_slot,gramRawSampleEndpointClass_slot]
    exact @Quotient.sound (Fin k) (gramSampleSetoid P) _ _
      (Relation.EqvGen.rel _ _ (GramSampleStep.mate x))

/-- The upper sample-kernel bound is derived from the original raw mate
rules and the literal boundary writer. -/
theorem sampleSetoid_le_label_kernel (E : GramMateEndpointPair P)
    (π : Equiv.Perm (Fin 2)) :
    gramSampleSetoid (gramCorePathInsert E.layout E.side π P)≤ Setoid.ker E.sampleLabel := by
  apply Setoid.eqvGen_le
  intro a b h
  cases h with
  | mate x =>
    obtain ⟨y,rfl⟩ := (gramCorePathSlotEquiv E.layout).surjective x
    cases y with
    | inl y =>
      change E.sampleLabel (gramFactorSample
        ((gramCorePathInsert E.layout E.side π P).val (gramCorePathOldSlot E.layout y)).1)=
          E.sampleLabel (gramFactorSample (gramCorePathOldSlot E.layout y).1)
      rw [gramCorePathInsert_old]
      exact E.sampleLabel_old_mate y
    | inr y =>
      obtain ⟨⟨⟨j,t⟩,u⟩,rfl⟩ := (gramCorePathNewSlotEquiv E.side).surjective y
      change E.sampleLabel (gramFactorSample
        ((gramCorePathInsert E.layout E.side π P).val
          (gramCorePathNewStateSlot E.layout E.side ((j,t),u))).1)=
            E.sampleLabel (gramFactorSample (gramCorePathNewStateSlot E.layout E.side ((j,t),u)).1)
      rw [gramCorePathInsert_new_state]
      have ht : (gramCorePathNewMate π ((j,t),u)).1.2=t := by
        unfold gramCorePathNewMate
        split_ifs <;> rfl
      simp only [E.sampleLabel_new_state_slot,ht]

noncomputable def newIndex (E : GramMateEndpointPair P) (j t : Fin 2) : Fin (k+2) :=
  gramSampleEndpointIndex
    (FiniteDoubleGap.edgeEquiv E.layout (.inr j),gramCorePathSidePerm (E.side j) t)

def freshSection (E : GramMateEndpointPair P) : Fin (k+2) :=
  gramSampleEndpointIndex
    (FiniteDoubleGap.old E.layout (E.endpoint 0).1,(E.endpoint 0).2)

theorem newIndex_zero (E : GramMateEndpointPair P) (j : Fin 2) :
    E.newIndex j 0=gramSampleEndpointIndex
      (FiniteDoubleGap.edgeEquiv E.layout (.inr j),E.side j) := by
  simp only [newIndex,gramCorePathSidePerm_zero]

/-- This is an actual new mate generator at either old/fresh state. -/
theorem new_state_related (E : GramMateEndpointPair P) 
    (π : Equiv.Perm (Fin 2)) (j t : Fin 2) :
    (gramSampleSetoid (gramCorePathInsert E.layout E.side π P)).r
      (E.newIndex (if j=0 then 1 else 0) t) (E.newIndex j t) := by
  have h := Relation.EqvGen.rel _ _ (GramSampleStep.mate
    (P := gramCorePathInsert E.layout E.side π P)
    (gramCorePathNewStateSlot E.layout E.side ((j,t),0)))
  change (gramSampleSetoid (gramCorePathInsert E.layout E.side π P)).r
    (gramFactorSample ((gramCorePathInsert E.layout E.side π P).val
      (gramCorePathNewStateSlot E.layout E.side ((j,t),0))).1)
    (gramFactorSample (gramCorePathNewStateSlot E.layout E.side ((j,t),0)).1) at h
  rw [gramCorePathInsert_new_state] at h
  by_cases hj : j=0
  · simpa only [gramCorePathNewMate,ite_eq_left hj,gramCorePathNewStateSlot_sample,newIndex] using h
  · simpa only [gramCorePathNewMate,ite_eq_right hj,gramCorePathNewStateSlot_sample,newIndex] using h

/-- All original sample generators lift. In the selected fiber the new
old-state mate supplies the original sample connection. -/
theorem sampleSetoid_oldSection_lift (E : GramMateEndpointPair P)
    (π : Equiv.Perm (Fin 2)) :
    gramSampleSetoid P≤ Setoid.comap E.oldSection
      (gramSampleSetoid (gramCorePathInsert E.layout E.side π P)) := by
  apply Setoid.eqvGen_le
  intro a b h
  cases h with
  | mate x =>
    change (gramSampleSetoid (gramCorePathInsert E.layout E.side π P)).r
      (E.oldSection (gramFactorSample (P.val x).1))
      (E.oldSection (gramFactorSample x.1))
    by_cases hx : E.Selected (gramSlotEndpoint x)
    · obtain ⟨j,hj⟩ := hx
      have he : gramEndpointSlot (E.endpoint j) (gramSlotPort x)=x := by
        rw [hj,gramEndpointSlot_eta]
      have hm := E.mate_endpoint j (gramSlotPort x)
      rw [he] at hm
      rw [←gramSlotEndpoint_index (P.val x),←gramSlotEndpoint_index x,
        hm,←hj,E.oldSection_endpoint,E.oldSection_endpoint]
      simpa only [E.newIndex_zero] using E.new_state_related π j 0
    · have hm : ¬E.Selected (gramSlotEndpoint (P.val x)) :=
        fun h => hx ((E.selected_mate_iff x).mp h)
      rw [←gramSlotEndpoint_index (P.val x),←gramSlotEndpoint_index x,
        E.oldSection_of_not_selected _ hm,E.oldSection_of_not_selected _ hx]
      have hg := Relation.EqvGen.rel _ _ (GramSampleStep.mate
        (P := gramCorePathInsert E.layout E.side π P) (gramCorePathOldSlot E.layout x))
      change (gramSampleSetoid (gramCorePathInsert E.layout E.side π P)).r
        (gramFactorSample ((gramCorePathInsert E.layout E.side π P).val
          (gramCorePathOldSlot E.layout x)).1)
        (gramFactorSample (gramCorePathOldSlot E.layout x).1) at hg
      simpa only [gramCorePathInsert_old,gramCorePathOldSlot_sample] using hg

/-- Both selected original endpoint occurrences represent the one new
fresh class. This relation comes from the actual retained original mate. -/
theorem selected_related_fresh (E : GramMateEndpointPair P) 
    (π : Equiv.Perm (Fin 2)) (a : GramSampleEndpoint k) (ha : E.Selected a) :
    (gramSampleSetoid (gramCorePathInsert E.layout E.side π P)).r
      (gramSampleEndpointIndex (FiniteDoubleGap.old E.layout a.1,a.2)) E.freshSection := by
  obtain ⟨j,rfl⟩ := ha
  fin_cases j
  · exact (gramSampleSetoid _).refl _
  · change (gramSampleSetoid (gramCorePathInsert E.layout E.side π P)).r
      (gramSampleEndpointIndex (FiniteDoubleGap.old E.layout (E.endpoint 1).1,(E.endpoint 1).2)) E.freshSection
    have hm : gramSlotEndpoint (P.val (gramEndpointSlot (E.endpoint 0) 0))=E.endpoint 1 := by
      simpa using E.mate_endpoint 0 0
    have hg := Relation.EqvGen.rel _ _ (GramSampleStep.mate
      (P := gramCorePathInsert E.layout E.side π P)
      (gramCorePathOldSlot E.layout (gramEndpointSlot (E.endpoint 0) 0)))
    change (gramSampleSetoid (gramCorePathInsert E.layout E.side π P)).r
      (gramFactorSample ((gramCorePathInsert E.layout E.side π P).val
        (gramCorePathOldSlot E.layout (gramEndpointSlot (E.endpoint 0) 0))).1)
      (gramFactorSample (gramCorePathOldSlot E.layout (gramEndpointSlot (E.endpoint 0) 0)).1) at hg
    simpa only [gramCorePathInsert_old,gramCorePathOldSlot_sample,hm,
      gramEndpointSlot_endpoint,freshSection] using hg

@[simp] theorem sampleLabel_freshSection (E : GramMateEndpointPair P) :
    E.sampleLabel E.freshSection=.inr () := by
  unfold freshSection
  rw [E.sampleLabel_old_endpoint,ite_eq_left (show E.Selected (E.endpoint 0) from ⟨0,rfl⟩)]

/-- The old section really has the original numerical sample class. -/
@[simp] theorem sampleLabel_oldSection (E : GramMateEndpointPair P) (i : Fin k) :
    E.sampleLabel (E.oldSection i)=.inl (Quotient.mk (gramSampleSetoid P) i) := by
  by_cases hi : E.Selected (i,0)
  · obtain ⟨j,hj⟩ := hi
    have hh := E.oldSection_endpoint j
    have hc : Quotient.mk (gramSampleSetoid P) i=E.sampleClass := by
      have hc := E.endpoint_class j
      rw [hj] at hc
      simpa [gramRawSampleEndpointClass,gramSampleEndpointIndex] using hc
    have hh' : E.oldSection i=gramSampleEndpointIndex
        (FiniteDoubleGap.edgeEquiv E.layout (.inr j),E.side j) := by
      simpa only [hj,gramSampleEndpointIndex,Fin.isValue,ite_true] using hh
    rw [hh',E.sampleLabel_new_endpoint,ite_eq_left rfl,hc]
  · have hh := E.oldSection_of_not_selected (i,0) hi
    have hh' : E.oldSection i=FiniteDoubleGap.old E.layout i := by
      simpa only [gramSampleEndpointIndex,Fin.isValue,ite_true] using hh
    rw [hh',E.sampleLabel_old,ite_eq_right hi]

end GramMateEndpointPair
end EllipsoidFitting.Graph.CompressedLiftGram

end
