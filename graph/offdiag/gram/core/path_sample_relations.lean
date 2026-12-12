import graph.offdiag.gram.core.path
import graph.offdiag.gram.intrinsic.far

/-!
# Path sample relations

This module collects the following parts, each in its own section:

- `path_old_restriction`: Actual old-slot restriction after deleting a clean two-edge block
- `path_sample_label`: Actual sample labels for the two-gap clean path insertion
- `path_old_section`: Literal old-sample and fresh sections at a sorted clean incidence
- `path_sample_upper`: Genuine generated sample relations respect the clean-path labels
- `path_sample_relations`: Original mate generators lift through the actual clean-path split
-/

/-! ## `path_old_restriction` -/

section

/-! # Actual old-slot restriction after deleting a clean two-edge block

True clean-block mate closure and involution imply complement closure.
For a fixed literal double-gap chart this gives an actual old colored raw
pairing, retaining every original old mate. Closure is proved, not supplied.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

theorem gramIntrinsicCleanBlockEdges_mate_mem_iff {n : ℕ} (p : GramWickPattern n)
    (W : GramPatternPairing p) (B : GramIntrinsicCleanBlocks p) (x : GramWickSlot n) :
    (W.val.val x).1.1∈gramIntrinsicCleanBlockEdges p B ↔
      x.1.1∈gramIntrinsicCleanBlockEdges p B := by
  constructor
  · intro hx
    have hh := gramIntrinsicCleanBlockEdges_mate_mem p W B (W.val.val x) hx
    simpa only [W.val.property.1] using hh
  · exact gramIntrinsicCleanBlockEdges_mate_mem p W B x

theorem gramCorePath_old_slot_mate_exists {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (p : GramWickPattern (k+2)) (W : GramPatternPairing p) (B : GramIntrinsicCleanBlocks p)
    (hB : gramIntrinsicCleanBlockEdges p B={FiniteDoubleGap.left L,FiniteDoubleGap.right L})
    (x : GramWickSlot k) :
    ∃ y : GramWickSlot k,W.val.val (gramCorePathOldSlot L x)=gramCorePathOldSlot L y := by
  have hxnot : (gramCorePathOldSlot L x).1.1∉gramIntrinsicCleanBlockEdges p B := by
    rw [gramCorePathOldSlot_factor,hB]
    intro hx
    rcases Finset.mem_insert.mp hx with h|h
    · exact FiniteDoubleGap.old_ne_left L x.1.1 h
    · exact FiniteDoubleGap.old_ne_right L x.1.1 (Finset.mem_singleton.mp h)
  obtain ⟨z,hz⟩ := (gramCorePathSlotEquiv L).surjective (W.val.val (gramCorePathOldSlot L x))
  cases z with
  | inl y => exact ⟨y,hz.symm⟩
  | inr y =>
    change gramCorePathNewSlot L y=W.val.val (gramCorePathOldSlot L x) at hz
    have hnew : (gramCorePathNewSlot L y).1.1∈gramIntrinsicCleanBlockEdges p B := by
      rw [gramCorePathNewSlot_factor,hB]
      let j : Fin 2 := y.1.1
      change FiniteDoubleGap.edgeEquiv L (.inr j)∈{FiniteDoubleGap.left L,FiniteDoubleGap.right L}
      have hj : j=0 ∨ j=1 := by
        have hlt := j.isLt
        by_cases h0 : j.val=0
        · left;apply Fin.ext;exact h0
        · right;apply Fin.ext;change j.val=1;omega
      rcases hj with hj|hj
      · rw [hj,FiniteDoubleGap.edgeEquiv_left]
        exact Finset.mem_insert_self _ _
      · rw [hj,FiniteDoubleGap.edgeEquiv_right]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hm : (W.val.val (gramCorePathOldSlot L x)).1.1∈gramIntrinsicCleanBlockEdges p B := by
      rw [←hz]
      exact hnew
    exact False.elim (hxnot ((gramIntrinsicCleanBlockEdges_mate_mem_iff p W B _).mp hm))

noncomputable def gramCorePathRestrictedOldMate {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (p : GramWickPattern (k+2)) (W : GramPatternPairing p) (B : GramIntrinsicCleanBlocks p)
    (hB : gramIntrinsicCleanBlockEdges p B={FiniteDoubleGap.left L,FiniteDoubleGap.right L})
    (x : GramWickSlot k) : GramWickSlot k :=
  Classical.choose (gramCorePath_old_slot_mate_exists L p W B hB x)

theorem gramCorePathRestrictedOldMate_spec {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (p : GramWickPattern (k+2)) (W : GramPatternPairing p) (B : GramIntrinsicCleanBlocks p)
    (hB : gramIntrinsicCleanBlockEdges p B={FiniteDoubleGap.left L,FiniteDoubleGap.right L})
    (x : GramWickSlot k) :
    W.val.val (gramCorePathOldSlot L x)=
      gramCorePathOldSlot L (gramCorePathRestrictedOldMate L p W B hB x) :=
  Classical.choose_spec (gramCorePath_old_slot_mate_exists L p W B hB x)

theorem gramCorePathRestrictedOldMate_involutive {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (p : GramWickPattern (k+2)) (W : GramPatternPairing p) (B : GramIntrinsicCleanBlocks p)
    (hB : gramIntrinsicCleanBlockEdges p B={FiniteDoubleGap.left L,FiniteDoubleGap.right L}) :
    Function.Involutive (gramCorePathRestrictedOldMate L p W B hB) := by
  intro x
  apply (gramCorePathOldSlot L).injective
  have hh := gramCorePathRestrictedOldMate_spec L p W B hB
    (gramCorePathRestrictedOldMate L p W B hB x)
  rw [←gramCorePathRestrictedOldMate_spec L p W B hB x,W.val.property.1] at hh
  exact hh.symm

noncomputable def gramCorePathRestrictedOldRaw {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (p : GramWickPattern (k+2)) (W : GramPatternPairing p) (B : GramIntrinsicCleanBlocks p)
    (hB : gramIntrinsicCleanBlockEdges p B={FiniteDoubleGap.left L,FiniteDoubleGap.right L}) :
    GramRawPairing k := by
  let f := gramCorePathRestrictedOldMate L p W B hB
  refine ⟨(gramCorePathRestrictedOldMate_involutive L p W B hB).toPerm f,?_,?_⟩
  · exact gramCorePathRestrictedOldMate_involutive L p W B hB
  · intro x h
    change (f x).1=x.1 at h
    apply W.val.property.2 (gramCorePathOldSlot L x)
    rw [gramCorePathRestrictedOldMate_spec L p W B hB x]
    change (gramCorePathOldSlot L (f x)).1=(gramCorePathOldSlot L x).1
    rw [gramCorePathOldSlot_factor,gramCorePathOldSlot_factor]
    exact congrArg (fun a : GramTraceFactor k => (FiniteDoubleGap.old L a.1,a.2)) h

theorem gramCorePathRestrictedOldRaw_mates {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (p : GramWickPattern (k+2)) (W : GramPatternPairing p) (B : GramIntrinsicCleanBlocks p)
    (hB : gramIntrinsicCleanBlockEdges p B={FiniteDoubleGap.left L,FiniteDoubleGap.right L})
    (x : GramWickSlot k) :
    W.val.val (gramCorePathOldSlot L x)=
      gramCorePathOldSlot L ((gramCorePathRestrictedOldRaw L p W B hB).val x) :=
  gramCorePathRestrictedOldMate_spec L p W B hB x

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `path_sample_label` -/

section

/-! # Actual sample labels for the two-gap clean path insertion

The selected old endpoints are the actual degree-two clean incidence
fiber. Their new labels are fresh. The old endpoint states of the two new
edges retain the original sample class. Every assertion below concerns
literal endpoint/slot maps, including equal-gap incoming-first order.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

namespace GramCorePathBoundary
variable {k : ℕ} {p : GramWickPattern k} {B : GramIntrinsicCleanBlocks p}
  {S : Quotient p.sample}

def Selected (A : GramCorePathBoundary p B S) (a : GramSampleEndpoint k) : Prop :=
  ∃j,A.endpoint j=a

theorem selected_iff (A : GramCorePathBoundary p B S) (a : GramSampleEndpoint k) :
    A.Selected a ↔
      (gramSampleEndpointIndex a=A.layout.leftGap ∧ a.2=A.side 0) ∨
      (gramSampleEndpointIndex a=A.layout.rightGap ∧ a.2=A.side 1) := by
  constructor
  · rintro ⟨j,rfl⟩
    fin_cases j
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr ⟨rfl,rfl⟩
  · rintro (⟨hi,hs⟩|⟨hi,hs⟩)
    · exact ⟨0,gramSampleEndpoint_eq_of_index_and_side _ _ hi.symm hs.symm⟩
    · exact ⟨1,gramSampleEndpoint_eq_of_index_and_side _ _ hi.symm hs.symm⟩

theorem selected_class (A : GramCorePathBoundary p B S) (a : GramSampleEndpoint k)
    (ha : A.Selected a) : gramSampleEndpointClass p a=S := by
  obtain ⟨j,rfl⟩ := ha
  exact (A.member j).2

theorem gap_class (A : GramCorePathBoundary p B S) (j : Fin 2) :
    Quotient.mk p.sample (gramSampleEndpointIndex (A.endpoint j))=S := by
  rw [←gramSampleEndpointClass_index]
  exact (A.member j).2

theorem class_eq_of_left (A : GramCorePathBoundary p B S) (a : GramSampleEndpoint k)
    (hi : gramSampleEndpointIndex a=A.layout.leftGap) : gramSampleEndpointClass p a=S := by
  rw [gramSampleEndpointClass_index,hi]
  exact A.gap_class 0

theorem class_eq_of_right (A : GramCorePathBoundary p B S) (a : GramSampleEndpoint k)
    (hi : gramSampleEndpointIndex a=A.layout.rightGap) : gramSampleEndpointClass p a=S := by
  rw [gramSampleEndpointClass_index,hi]
  exact A.gap_class 1

theorem not_selected_of_no_gap (A : GramCorePathBoundary p B S) (a : GramSampleEndpoint k)
    (h0 : gramSampleEndpointIndex a≠A.layout.leftGap)
    (h1 : gramSampleEndpointIndex a≠A.layout.rightGap) : ¬A.Selected a := by
  rw [A.selected_iff]
  simp [h0,h1]

theorem selected_target_left (A : GramCorePathBoundary p B S) (a : GramSampleEndpoint k)
    (hi : gramSampleEndpointIndex a=A.layout.leftGap) (ht : a.2=1) :
    A.Selected a ↔ A.side 0=1 := by
  rw [A.selected_iff]
  constructor
  · rintro (⟨_,hs⟩|⟨h1,hs⟩)
    · exact hs.symm.trans ht
    · have he := A.equal_gap_sides (hi.symm.trans h1)
      have hh : (1 : Fin 2)=0 := ht.symm.trans (hs.trans he.2)
      norm_num at hh
  · intro hs
    exact Or.inl ⟨hi,ht.trans hs.symm⟩

theorem selected_target_right (A : GramCorePathBoundary p B S) (a : GramSampleEndpoint k)
    (hi : gramSampleEndpointIndex a=A.layout.rightGap) (ht : a.2=1)
    (hne : A.layout.leftGap≠A.layout.rightGap) : A.Selected a ↔ A.side 1=1 := by
  rw [A.selected_iff]
  constructor
  · rintro (⟨h0,_⟩|⟨_,hs⟩)
    · exact False.elim (hne (h0.symm.trans hi))
    · exact hs.symm.trans ht
  · intro hs
    exact Or.inr ⟨hi,ht.trans hs.symm⟩

theorem selected_source_left (A : GramCorePathBoundary p B S) (a : GramSampleEndpoint k)
    (hi : gramSampleEndpointIndex a=A.layout.leftGap) (ht : a.2=0)
    (hne : A.layout.leftGap≠A.layout.rightGap) : A.Selected a ↔ A.side 0=0 := by
  rw [A.selected_iff]
  constructor
  · rintro (⟨_,hs⟩|⟨h1,_⟩)
    · exact hs.symm.trans ht
    · exact False.elim (hne (hi.symm.trans h1))
  · intro hs
    exact Or.inl ⟨hi,ht.trans hs.symm⟩

theorem selected_source_right (A : GramCorePathBoundary p B S) (a : GramSampleEndpoint k)
    (hi : gramSampleEndpointIndex a=A.layout.rightGap) (ht : a.2=0) :
    A.Selected a ↔ A.side 1=0 := by
  rw [A.selected_iff]
  constructor
  · rintro (⟨h0,hs⟩|⟨_,hs⟩)
    · have he := A.equal_gap_sides (h0.symm.trans hi)
      have hh : (0 : Fin 2)=1 := ht.symm.trans (hs.trans he.1)
      norm_num at hh
    · exact hs.symm.trans ht
  · intro hs
    exact Or.inr ⟨hi,ht.trans hs.symm⟩

/-- A literal position label, defined without a generated-kernel premise. -/
noncomputable def sampleLabel (A : GramCorePathBoundary p B S) :
    Fin (k+2)→ Quotient p.sample⊕Unit := fun i =>
  match (FiniteDoubleGap.edgeEquiv A.layout).symm i with
  | .inl e => if A.Selected (e,0) then .inr () else .inl (Quotient.mk p.sample e)
  | .inr j => if A.side j=0 then .inl S else .inr ()

@[simp] theorem sampleLabel_old (A : GramCorePathBoundary p B S) (e : Fin k) :
    A.sampleLabel (FiniteDoubleGap.old A.layout e)=
      if A.Selected (e,0) then .inr () else .inl (Quotient.mk p.sample e) := by
  change A.sampleLabel (FiniteDoubleGap.edgeEquiv A.layout (.inl e))=_
  simp only [sampleLabel,Equiv.symm_apply_apply]

@[simp] theorem sampleLabel_new (A : GramCorePathBoundary p B S) (j : Fin 2) :
    A.sampleLabel (FiniteDoubleGap.edgeEquiv A.layout (.inr j))=
      if A.side j=0 then .inl S else .inr () := by
  simp only [sampleLabel,Equiv.symm_apply_apply]

@[simp] theorem sampleLabel_left (A : GramCorePathBoundary p B S) :
    A.sampleLabel (FiniteDoubleGap.left A.layout)=
      if A.side 0=0 then .inl S else .inr () := A.sampleLabel_new 0

@[simp] theorem sampleLabel_right (A : GramCorePathBoundary p B S) :
    A.sampleLabel (FiniteDoubleGap.right A.layout)=
      if A.side 1=0 then .inl S else .inr () := A.sampleLabel_new 1

private theorem side_one_of_ne_zero (s : Fin 2) (h : s≠0) : s=1 := by
  fin_cases s
  · exact False.elim (h rfl)
  · rfl

/-- Every old endpoint has its exact intended sample label, including the
cyclic last-to-first successor and the equal-gap boundary. -/
theorem sampleLabel_old_endpoint (A : GramCorePathBoundary p B S) (a : GramSampleEndpoint k) :
    A.sampleLabel (gramSampleEndpointIndex (FiniteDoubleGap.old A.layout a.1,a.2))=
      if A.Selected a then .inr () else .inl (gramSampleEndpointClass p a) := by
  rcases a with ⟨e,t⟩
  fin_cases t
  · change A.sampleLabel (FiniteDoubleGap.old A.layout e)=
      if A.Selected (e,0) then .inr () else .inl (Quotient.mk p.sample e)
    exact A.sampleLabel_old e
  · change A.sampleLabel (nextIndex (FiniteDoubleGap.old A.layout e))=
      if A.Selected (e,(1 : Fin 2)) then .inr () else .inl (gramSampleEndpointClass p (e,1))
    rw [FiniteDoubleGap.next_old]
    by_cases h0 : nextIndex e=A.layout.leftGap
    · rw [ite_eq_left h0]
      have hc := A.class_eq_of_left (e,1) h0
      have hs := A.selected_target_left (e,1) h0 rfl
      rw [A.sampleLabel_left,hc]
      by_cases hz : A.side 0=0
      · have hn : A.side 0≠1 := by rw [hz];decide
        have hnsel : ¬A.Selected (e,1) := fun h => hn (hs.mp h)
        simp [hz,hnsel]
      · have ho := side_one_of_ne_zero (A.side 0) hz
        have hsel := hs.mpr ho
        simp [hz,hsel]
    · rw [ite_eq_right h0]
      by_cases h1 : nextIndex e=A.layout.rightGap
      · rw [ite_eq_left h1]
        have hne : A.layout.leftGap≠A.layout.rightGap := fun h => h0 (h1.trans h.symm)
        have hc := A.class_eq_of_right (e,1) h1
        have hs := A.selected_target_right (e,1) h1 rfl hne
        rw [A.sampleLabel_right,hc]
        by_cases hz : A.side 1=0
        · have hn : A.side 1≠1 := by rw [hz];decide
          have hnsel : ¬A.Selected (e,1) := fun h => hn (hs.mp h)
          simp [hz,hnsel]
        · have ho := side_one_of_ne_zero (A.side 1) hz
          have hsel := hs.mpr ho
          simp [hz,hsel]
      · rw [ite_eq_right h1]
        have hn := A.not_selected_of_no_gap (e,1) h0 h1
        have hn' := A.not_selected_of_no_gap (nextIndex e,0) h0 h1
        rw [A.sampleLabel_old]
        simp only [ite_eq_right hn',ite_eq_right hn,gramSampleEndpointClass,Fin.isValue,one_ne_zero,ite_false]

/-- New literal endpoint labels are old/fresh according to the boundary
side vector. The common-gap case is forced by incoming-first ordering. -/
theorem sampleLabel_new_endpoint (A : GramCorePathBoundary p B S) (j t : Fin 2) :
    A.sampleLabel (gramSampleEndpointIndex (FiniteDoubleGap.edgeEquiv A.layout (.inr j),t))=
      if t=A.side j then .inl S else .inr () := by
  fin_cases j <;> fin_cases t
  · change A.sampleLabel (FiniteDoubleGap.left A.layout)=if (0 : Fin 2)=A.side 0 then .inl S else .inr ()
    rw [A.sampleLabel_left]
    simp only [eq_comm]
  · change A.sampleLabel (nextIndex (FiniteDoubleGap.left A.layout))=_
    rw [FiniteDoubleGap.next_left]
    by_cases he : A.layout.leftGap=A.layout.rightGap
    · rw [ite_eq_left he,A.sampleLabel_right]
      have hs := A.equal_gap_sides he
      simp [hs.1,hs.2]
    · rw [ite_eq_right he,A.sampleLabel_old]
      have hs := A.selected_source_left (A.layout.leftGap,0) rfl rfl he
      have hc : Quotient.mk p.sample A.layout.leftGap=S := A.gap_class 0
      rw [hc]
      by_cases hz : A.side 0=0
      · have hsel := hs.mpr hz
        simp [hz,hsel]
      · have ho := side_one_of_ne_zero (A.side 0) hz
        have hnsel : ¬A.Selected (A.layout.leftGap,0) := fun h => hz (hs.mp h)
        simp [ho,hnsel]
  · change A.sampleLabel (FiniteDoubleGap.right A.layout)=if (0 : Fin 2)=A.side 1 then .inl S else .inr ()
    rw [A.sampleLabel_right]
    simp only [eq_comm]
  · change A.sampleLabel (nextIndex (FiniteDoubleGap.right A.layout))=_
    rw [FiniteDoubleGap.next_right,A.sampleLabel_old]
    have hs := A.selected_source_right (A.layout.rightGap,0) rfl rfl
    have hc : Quotient.mk p.sample A.layout.rightGap=S := A.gap_class 1
    rw [hc]
    by_cases hz : A.side 1=0
    · have hsel := hs.mpr hz
      simp [hz,hsel]
    · have ho := side_one_of_ne_zero (A.side 1) hz
      have hnsel : ¬A.Selected (A.layout.rightGap,0) := fun h => hz (hs.mp h)
      simp [ho,hnsel]

theorem sampleLabel_new_state (A : GramCorePathBoundary p B S) (j t : Fin 2) :
    A.sampleLabel (gramSampleEndpointIndex
      (FiniteDoubleGap.edgeEquiv A.layout (.inr j),gramCorePathSidePerm (A.side j) t))=
      if t=0 then .inl S else .inr () := by
  rw [A.sampleLabel_new_endpoint]
  have hh : gramCorePathSidePerm (A.side j) t=A.side j ↔ t=0 := by
    constructor
    · intro h
      apply (gramCorePathSidePerm (A.side j)).injective
      exact h.trans (gramCorePathSidePerm_zero (A.side j)).symm
    · intro h
      subst t
      exact gramCorePathSidePerm_zero (A.side j)
  by_cases ht : t=0
  · simp [ht,gramCorePathSidePerm_zero]
  · have hn : gramCorePathSidePerm (A.side j) t≠A.side j := fun h => ht (hh.mp h)
    simp only [ite_eq_right hn,ite_eq_right ht]


end GramCorePathBoundary
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `path_old_section` -/

section

/-! # Literal old-sample and fresh sections at a sorted clean incidence

Only the actual boundary order and the three double-gap successor laws
are used. No sample-kernel relation is a premise.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

@[simp] theorem gramCorePathSidePerm_one (s : Fin 2) :
    gramCorePathSidePerm s 1=if s=0 then 1 else 0 := by
  fin_cases s <;> simp [gramCorePathSidePerm]

namespace GramCorePathBoundary
variable {k : ℕ} {p : GramWickPattern k} {B : GramIntrinsicCleanBlocks p} {S : Quotient p.sample}

noncomputable def oldSection (A : GramCorePathBoundary p B S) (i : Fin k) : Fin (k+2) :=
  if i=A.layout.leftGap ∧ A.side 0=0 then FiniteDoubleGap.left A.layout else
    if i=A.layout.rightGap ∧ A.side 1=0 then FiniteDoubleGap.right A.layout else
      FiniteDoubleGap.old A.layout i

private theorem side_zero_or_one (s : Fin 2) : s=0 ∨ s=1 := by
  fin_cases s <;> simp

private theorem side_zero_of_ne_one (s : Fin 2) (hs : s≠1) : s=0 := by
  rcases side_zero_or_one s with h|h
  · exact h
  · exact False.elim (hs h)

/-- Every unselected original endpoint literally uses the old section. -/
theorem oldSection_of_not_selected (A : GramCorePathBoundary p B S) (a : GramSampleEndpoint k)
    (ha : ¬A.Selected a) :
    A.oldSection (gramSampleEndpointIndex a)=
      gramSampleEndpointIndex (FiniteDoubleGap.old A.layout a.1,a.2) := by
  rcases a with ⟨e,t⟩
  fin_cases t
  · have h0 : ¬(e=A.layout.leftGap ∧ A.side 0=0) := by
      rintro ⟨hi,hs⟩
      exact ha ((A.selected_iff (e,0)).mpr (Or.inl ⟨hi,hs.symm⟩))
    have h1 : ¬(e=A.layout.rightGap ∧ A.side 1=0) := by
      rintro ⟨hi,hs⟩
      exact ha ((A.selected_iff (e,0)).mpr (Or.inr ⟨hi,hs.symm⟩))
    change A.oldSection e=FiniteDoubleGap.old A.layout e
    simp only [oldSection,ite_eq_right h0,ite_eq_right h1]
  · change A.oldSection (nextIndex e)=nextIndex (FiniteDoubleGap.old A.layout e)
    rw [FiniteDoubleGap.next_old]
    split_ifs with h0 h1
    · have hn : A.side 0≠1 := fun hs => ha ((A.selected_target_left (e,1) h0 rfl).mpr hs)
      have hz := side_zero_of_ne_one (A.side 0) hn
      simp [oldSection,h0,hz]
    · have hne : A.layout.leftGap≠A.layout.rightGap := fun he => h0 (h1.trans he.symm)
      have hn : A.side 1≠1 := fun hs => ha ((A.selected_target_right (e,1) h1 rfl hne).mpr hs)
      have hz := side_zero_of_ne_one (A.side 1) hn
      simp [oldSection,h1,hz,Ne.symm hne]
    · simp [oldSection,h0,h1]

/-- The old state of either inserted endpoint is the same literal old section. -/
theorem oldSection_endpoint (A : GramCorePathBoundary p B S) (j : Fin 2) :
    A.oldSection (gramSampleEndpointIndex (A.endpoint j))=
      gramSampleEndpointIndex (FiniteDoubleGap.edgeEquiv A.layout (.inr j),A.side j) := by
  fin_cases j
  · change A.oldSection A.layout.leftGap=
      gramSampleEndpointIndex (FiniteDoubleGap.left A.layout,A.side 0)
    rcases side_zero_or_one (A.side 0) with hs|hs
    · simp [oldSection,gramSampleEndpointIndex,hs]
    · simp only [gramSampleEndpointIndex,hs,one_ne_zero,ite_false]
      rw [FiniteDoubleGap.next_left]
      by_cases he : A.layout.leftGap=A.layout.rightGap
      · have h := A.equal_gap_sides he
        simp [oldSection,hs,he,h.2]
      · simp [oldSection,hs,he]
  · change A.oldSection A.layout.rightGap=
      gramSampleEndpointIndex (FiniteDoubleGap.right A.layout,A.side 1)
    rcases side_zero_or_one (A.side 1) with hs|hs
    · have hn : ¬(A.layout.rightGap=A.layout.leftGap ∧ A.side 0=0) := by
        rintro ⟨he,hz⟩
        have h := A.equal_gap_sides he.symm
        have hh : (0 : Fin 2)=1 := hz.symm.trans h.1
        norm_num at hh
      simp [oldSection,hn,hs,gramSampleEndpointIndex]
    · have hn : A.layout.rightGap≠A.layout.leftGap := by
        intro he
        have h := A.equal_gap_sides he.symm
        have hh : (1 : Fin 2)=0 := hs.symm.trans h.2
        norm_num at hh
      simp [oldSection,hn,hs,gramSampleEndpointIndex,FiniteDoubleGap.next_right]

/-- The fresh state of each inserted endpoint is literally the old selected endpoint. -/
theorem oldFreshIndex_endpoint (A : GramCorePathBoundary p B S) (j : Fin 2) :
    gramSampleEndpointIndex (FiniteDoubleGap.old A.layout (A.endpoint j).1,(A.endpoint j).2)=
      gramSampleEndpointIndex (FiniteDoubleGap.edgeEquiv A.layout (.inr j),
        gramCorePathSidePerm (A.side j) 1) := by
  fin_cases j
  · change gramSampleEndpointIndex (FiniteDoubleGap.old A.layout (A.endpoint 0).1,(A.endpoint 0).2)=
      gramSampleEndpointIndex (FiniteDoubleGap.left A.layout,gramCorePathSidePerm (A.side 0) 1)
    rcases side_zero_or_one (A.side 0) with hs|hs
    · have hs' : (A.endpoint 0).2=0 := hs
      have hi : (A.endpoint 0).1=A.layout.leftGap := by
        change (A.endpoint 0).1=gramSampleEndpointIndex (A.endpoint 0)
        simp [gramSampleEndpointIndex,hs']
      have hn : A.layout.leftGap≠A.layout.rightGap := by
        intro he
        have h := A.equal_gap_sides he
        have hh : (0 : Fin 2)=1 := hs.symm.trans h.1
        norm_num at hh
      simp [gramSampleEndpointIndex,hs',hs,hi,FiniteDoubleGap.next_left,hn]
    · have hs' : (A.endpoint 0).2=1 := hs
      have hi : nextIndex (A.endpoint 0).1=A.layout.leftGap := by
        change nextIndex (A.endpoint 0).1=gramSampleEndpointIndex (A.endpoint 0)
        simp [gramSampleEndpointIndex,hs']
      simp [gramSampleEndpointIndex,hs',hs,FiniteDoubleGap.next_old,hi]
  · change gramSampleEndpointIndex (FiniteDoubleGap.old A.layout (A.endpoint 1).1,(A.endpoint 1).2)=
      gramSampleEndpointIndex (FiniteDoubleGap.right A.layout,gramCorePathSidePerm (A.side 1) 1)
    rcases side_zero_or_one (A.side 1) with hs|hs
    · have hs' : (A.endpoint 1).2=0 := hs
      have hi : (A.endpoint 1).1=A.layout.rightGap := by
        change (A.endpoint 1).1=gramSampleEndpointIndex (A.endpoint 1)
        simp [gramSampleEndpointIndex,hs']
      simp [gramSampleEndpointIndex,hs',hs,hi,FiniteDoubleGap.next_right]
    · have hs' : (A.endpoint 1).2=1 := hs
      have hi : nextIndex (A.endpoint 1).1=A.layout.rightGap := by
        change nextIndex (A.endpoint 1).1=gramSampleEndpointIndex (A.endpoint 1)
        simp [gramSampleEndpointIndex,hs']
      have hn : nextIndex (A.endpoint 1).1≠A.layout.leftGap := by
        intro he
        have h := A.equal_gap_sides (he.symm.trans hi)
        have hh : (1 : Fin 2)=0 := hs.symm.trans h.2
        norm_num at hh
      have hn' : A.layout.rightGap≠A.layout.leftGap := by
        intro he
        exact hn (hi.trans he)
      simp [gramSampleEndpointIndex,hs',hs,FiniteDoubleGap.next_old,hi,hn']

end GramCorePathBoundary
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `path_sample_upper` -/

section

/-! # Genuine generated sample relations respect the clean-path labels

The actual old mates preserve the selected endpoint fiber. New mates fix
old/fresh endpoint state. Consequently the generated sample quotient maps
to the old quotient plus one fresh class, without an assumed kernel law.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

@[simp] theorem gramCorePathOldSlot_endpoint {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (a : GramSampleEndpoint k) (u : Fin 2) :
    gramSlotEndpoint (gramCorePathOldSlot L (gramEndpointSlot a u))=(FiniteDoubleGap.old L a.1,a.2) := by
  rcases a with ⟨e,t⟩
  fin_cases t <;> fin_cases u <;> rfl

@[simp] theorem gramCorePathNewSlot_endpoint {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (a : GramSampleEndpoint 2) (u : Fin 2) :
    gramSlotEndpoint (gramCorePathNewSlot L (gramEndpointSlot a u))=
      (FiniteDoubleGap.edgeEquiv L (.inr a.1),a.2) := by
  rcases a with ⟨e,t⟩
  fin_cases t <;> fin_cases u <;> rfl

namespace GramCorePathBoundary
variable {k : ℕ} {p : GramWickPattern k} {B : GramIntrinsicCleanBlocks p}
  {S : Quotient p.sample}

theorem selected_mate_of_selected (A : GramCorePathBoundary p B S) (W : GramPatternPairing p)
    (x : GramWickSlot k) (hx : A.Selected (gramSlotEndpoint x)) :
    A.Selected (gramSlotEndpoint (W.val.val x)) := by
  obtain ⟨j,hj⟩ := hx
  have he : gramEndpointSlot (A.endpoint j) (gramSlotPort x)=x := by
    rw [hj,gramEndpointSlot_eta]
  have hm := A.mate_endpoint W j (gramSlotPort x)
  rw [he] at hm
  exact ⟨if j=0 then 1 else 0,hm.symm⟩

theorem selected_mate_iff (A : GramCorePathBoundary p B S) (W : GramPatternPairing p)
    (x : GramWickSlot k) :
    A.Selected (gramSlotEndpoint (W.val.val x)) ↔ A.Selected (gramSlotEndpoint x) := by
  constructor
  · intro h
    have hh := A.selected_mate_of_selected W (W.val.val x) h
    simpa only [W.val.property.1] using hh
  · exact A.selected_mate_of_selected W x

theorem sampleLabel_old_slot (A : GramCorePathBoundary p B S) (x : GramWickSlot k) :
    A.sampleLabel (gramFactorSample (gramCorePathOldSlot A.layout x).1)=
      if A.Selected (gramSlotEndpoint x) then .inr () else
        .inl (gramSampleEndpointClass p (gramSlotEndpoint x)) := by
  obtain ⟨⟨a,u⟩,rfl⟩ := (gramEndpointSlotEquiv k).surjective x
  change A.sampleLabel (gramFactorSample (gramCorePathOldSlot A.layout (gramEndpointSlot a u)).1)=
    if A.Selected (gramSlotEndpoint (gramEndpointSlot a u)) then .inr () else
      .inl (gramSampleEndpointClass p (gramSlotEndpoint (gramEndpointSlot a u)))
  rw [gramEndpointSlot_endpoint,←gramSlotEndpoint_index,gramCorePathOldSlot_endpoint]
  exact A.sampleLabel_old_endpoint a

theorem sampleLabel_new_state_slot (A : GramCorePathBoundary p B S) (j t u : Fin 2) :
    A.sampleLabel (gramFactorSample (gramCorePathNewStateSlot A.layout A.side ((j,t),u)).1)=
      if t=0 then .inl S else .inr () := by
  rw [gramCorePathNewStateSlot_apply,gramCorePathNewSlotEquiv_apply,
    ←gramSlotEndpoint_index,gramCorePathNewSlot_endpoint]
  exact A.sampleLabel_new_state j t

theorem sampleLabel_old_mate (A : GramCorePathBoundary p B S) (W : GramPatternPairing p)
    (x : GramWickSlot k) :
    A.sampleLabel (gramFactorSample (gramCorePathOldSlot A.layout (W.val.val x)).1)=
      A.sampleLabel (gramFactorSample (gramCorePathOldSlot A.layout x).1) := by
  rw [A.sampleLabel_old_slot,A.sampleLabel_old_slot]
  have hi := A.selected_mate_iff W x
  by_cases hx : A.Selected (gramSlotEndpoint x)
  · rw [ite_eq_left (hi.mpr hx),ite_eq_left hx]
  · rw [ite_eq_right (fun h => hx (hi.mp h)),ite_eq_right hx]
    apply congrArg Sum.inl
    rw [gramSlotEndpoint_sample_class,gramSlotEndpoint_sample_class]
    exact congrArg Prod.fst (W.property x)

/-- The upper sample-kernel bound is derived from the original raw mate
rules and the literal boundary writer. -/
theorem sampleSetoid_le_label_kernel (A : GramCorePathBoundary p B S)
    (W : GramPatternPairing p) (π : Equiv.Perm (Fin 2)) :
    gramSampleSetoid (gramCorePathInsert A.layout A.side π W.val)≤ Setoid.ker A.sampleLabel := by
  apply Setoid.eqvGen_le
  intro a b h
  cases h with
  | mate x =>
    obtain ⟨y,rfl⟩ := (gramCorePathSlotEquiv A.layout).surjective x
    cases y with
    | inl y =>
      change A.sampleLabel (gramFactorSample
        ((gramCorePathInsert A.layout A.side π W.val).val (gramCorePathOldSlot A.layout y)).1)=
          A.sampleLabel (gramFactorSample (gramCorePathOldSlot A.layout y).1)
      rw [gramCorePathInsert_old]
      exact A.sampleLabel_old_mate W y
    | inr y =>
      obtain ⟨⟨⟨j,t⟩,u⟩,rfl⟩ := (gramCorePathNewSlotEquiv A.side).surjective y
      change A.sampleLabel (gramFactorSample
        ((gramCorePathInsert A.layout A.side π W.val).val
          (gramCorePathNewStateSlot A.layout A.side ((j,t),u))).1)=
            A.sampleLabel (gramFactorSample (gramCorePathNewStateSlot A.layout A.side ((j,t),u)).1)
      rw [gramCorePathInsert_new_state]
      have ht : (gramCorePathNewMate π ((j,t),u)).1.2=t := by
        unfold gramCorePathNewMate
        split_ifs <;> rfl
      simp only [A.sampleLabel_new_state_slot,ht]

end GramCorePathBoundary
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `path_sample_relations` -/

section

/-! # Original mate generators lift through the actual clean-path split

Old sample generators are lifted using the two genuine new old-state
mates at the selected boundary and the original old mates elsewhere.
The fresh class is connected by the original clean incidence mate.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

@[simp] theorem gramCorePathOldSlot_sample {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (x : GramWickSlot k) :
    gramFactorSample (gramCorePathOldSlot L x).1=
      gramSampleEndpointIndex (FiniteDoubleGap.old L (gramSlotEndpoint x).1,(gramSlotEndpoint x).2) := by
  obtain ⟨⟨a,u⟩,rfl⟩ := (gramEndpointSlotEquiv k).surjective x
  change gramFactorSample (gramCorePathOldSlot L (gramEndpointSlot a u)).1=
    gramSampleEndpointIndex (FiniteDoubleGap.old L (gramSlotEndpoint (gramEndpointSlot a u)).1,
      (gramSlotEndpoint (gramEndpointSlot a u)).2)
  rw [←gramSlotEndpoint_index,gramCorePathOldSlot_endpoint,gramEndpointSlot_endpoint]

@[simp] theorem gramCorePathNewStateSlot_sample {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (s : Fin 2→ Fin 2) (j t u : Fin 2) :
    gramFactorSample (gramCorePathNewStateSlot L s ((j,t),u)).1=
      gramSampleEndpointIndex
        (FiniteDoubleGap.edgeEquiv L (.inr j),gramCorePathSidePerm (s j) t) := by
  rw [gramCorePathNewStateSlot_apply,gramCorePathNewSlotEquiv_apply,
    ←gramSlotEndpoint_index,gramCorePathNewSlot_endpoint]

namespace GramCorePathBoundary
variable {k : ℕ} {p : GramWickPattern k} {B : GramIntrinsicCleanBlocks p}
  {S : Quotient p.sample}

noncomputable def newIndex (A : GramCorePathBoundary p B S) (j t : Fin 2) : Fin (k+2) :=
  gramSampleEndpointIndex
    (FiniteDoubleGap.edgeEquiv A.layout (.inr j),gramCorePathSidePerm (A.side j) t)

def freshSection (A : GramCorePathBoundary p B S) : Fin (k+2) :=
  gramSampleEndpointIndex
    (FiniteDoubleGap.old A.layout (A.endpoint 0).1,(A.endpoint 0).2)

theorem newIndex_zero (A : GramCorePathBoundary p B S) (j : Fin 2) :
    A.newIndex j 0=gramSampleEndpointIndex
      (FiniteDoubleGap.edgeEquiv A.layout (.inr j),A.side j) := by
  simp only [newIndex,gramCorePathSidePerm_zero]

/-- This is an actual new mate generator at either old/fresh state. -/
theorem new_state_related (A : GramCorePathBoundary p B S) (W : GramPatternPairing p)
    (π : Equiv.Perm (Fin 2)) (j t : Fin 2) :
    (gramSampleSetoid (gramCorePathInsert A.layout A.side π W.val)).r
      (A.newIndex (if j=0 then 1 else 0) t) (A.newIndex j t) := by
  have h := Relation.EqvGen.rel _ _ (GramSampleStep.mate
    (P := gramCorePathInsert A.layout A.side π W.val)
    (gramCorePathNewStateSlot A.layout A.side ((j,t),0)))
  change (gramSampleSetoid (gramCorePathInsert A.layout A.side π W.val)).r
    (gramFactorSample ((gramCorePathInsert A.layout A.side π W.val).val
      (gramCorePathNewStateSlot A.layout A.side ((j,t),0))).1)
    (gramFactorSample (gramCorePathNewStateSlot A.layout A.side ((j,t),0)).1) at h
  rw [gramCorePathInsert_new_state] at h
  by_cases hj : j=0
  · simpa only [gramCorePathNewMate,ite_eq_left hj,gramCorePathNewStateSlot_sample,newIndex] using h
  · simpa only [gramCorePathNewMate,ite_eq_right hj,gramCorePathNewStateSlot_sample,newIndex] using h

/-- All original sample generators lift. In the selected fiber the new
old-state mate supplies the original sample connection. -/
theorem sampleSetoid_oldSection_lift (A : GramCorePathBoundary p B S)
    (W : GramPatternPairing p) (π : Equiv.Perm (Fin 2)) :
    gramSampleSetoid W.val≤ Setoid.comap A.oldSection
      (gramSampleSetoid (gramCorePathInsert A.layout A.side π W.val)) := by
  apply Setoid.eqvGen_le
  intro a b h
  cases h with
  | mate x =>
    change (gramSampleSetoid (gramCorePathInsert A.layout A.side π W.val)).r
      (A.oldSection (gramFactorSample (W.val.val x).1))
      (A.oldSection (gramFactorSample x.1))
    by_cases hx : A.Selected (gramSlotEndpoint x)
    · obtain ⟨j,hj⟩ := hx
      have he : gramEndpointSlot (A.endpoint j) (gramSlotPort x)=x := by
        rw [hj,gramEndpointSlot_eta]
      have hm := A.mate_endpoint W j (gramSlotPort x)
      rw [he] at hm
      rw [←gramSlotEndpoint_index (W.val.val x),←gramSlotEndpoint_index x,
        hm,←hj,A.oldSection_endpoint,A.oldSection_endpoint]
      simpa only [A.newIndex_zero] using A.new_state_related W π j 0
    · have hm : ¬A.Selected (gramSlotEndpoint (W.val.val x)) :=
        fun h => hx ((A.selected_mate_iff W x).mp h)
      rw [←gramSlotEndpoint_index (W.val.val x),←gramSlotEndpoint_index x,
        A.oldSection_of_not_selected _ hm,A.oldSection_of_not_selected _ hx]
      have hg := Relation.EqvGen.rel _ _ (GramSampleStep.mate
        (P := gramCorePathInsert A.layout A.side π W.val) (gramCorePathOldSlot A.layout x))
      change (gramSampleSetoid (gramCorePathInsert A.layout A.side π W.val)).r
        (gramFactorSample ((gramCorePathInsert A.layout A.side π W.val).val
          (gramCorePathOldSlot A.layout x)).1)
        (gramFactorSample (gramCorePathOldSlot A.layout x).1) at hg
      simpa only [gramCorePathInsert_old,gramCorePathOldSlot_sample] using hg

/-- Both selected original endpoint occurrences represent the one new
fresh class. This relation comes from the actual retained original mate. -/
theorem selected_related_fresh (A : GramCorePathBoundary p B S) (W : GramPatternPairing p)
    (π : Equiv.Perm (Fin 2)) (a : GramSampleEndpoint k) (ha : A.Selected a) :
    (gramSampleSetoid (gramCorePathInsert A.layout A.side π W.val)).r
      (gramSampleEndpointIndex (FiniteDoubleGap.old A.layout a.1,a.2)) A.freshSection := by
  obtain ⟨j,rfl⟩ := ha
  fin_cases j
  · exact (gramSampleSetoid _).refl _
  · change (gramSampleSetoid (gramCorePathInsert A.layout A.side π W.val)).r
      (gramSampleEndpointIndex (FiniteDoubleGap.old A.layout (A.endpoint 1).1,(A.endpoint 1).2)) A.freshSection
    have hm : gramSlotEndpoint (W.val.val (gramEndpointSlot (A.endpoint 0) 0))=A.endpoint 1 := by
      simpa using A.mate_endpoint W 0 0
    have hg := Relation.EqvGen.rel _ _ (GramSampleStep.mate
      (P := gramCorePathInsert A.layout A.side π W.val)
      (gramCorePathOldSlot A.layout (gramEndpointSlot (A.endpoint 0) 0)))
    change (gramSampleSetoid (gramCorePathInsert A.layout A.side π W.val)).r
      (gramFactorSample ((gramCorePathInsert A.layout A.side π W.val).val
        (gramCorePathOldSlot A.layout (gramEndpointSlot (A.endpoint 0) 0))).1)
      (gramFactorSample (gramCorePathOldSlot A.layout (gramEndpointSlot (A.endpoint 0) 0)).1) at hg
    simpa only [gramCorePathInsert_old,gramCorePathOldSlot_sample,hm,
      gramEndpointSlot_endpoint,freshSection] using hg

@[simp] theorem sampleLabel_freshSection (A : GramCorePathBoundary p B S) :
    A.sampleLabel A.freshSection=.inr () := by
  unfold freshSection
  rw [A.sampleLabel_old_endpoint,ite_eq_left (show A.Selected (A.endpoint 0) from ⟨0,rfl⟩)]

/-- The old section really has the original numerical sample class. -/
@[simp] theorem sampleLabel_oldSection (A : GramCorePathBoundary p B S) (i : Fin k) :
    A.sampleLabel (A.oldSection i)=.inl (Quotient.mk p.sample i) := by
  by_cases hi : A.Selected (i,0)
  · obtain ⟨j,hj⟩ := hi
    have hh := A.oldSection_endpoint j
    have hc : Quotient.mk p.sample i=S := by
      have hc := (A.member j).2
      rw [hj] at hc
      exact hc
    have hh' : A.oldSection i=gramSampleEndpointIndex
        (FiniteDoubleGap.edgeEquiv A.layout (.inr j),A.side j) := by
      simpa only [hj,gramSampleEndpointIndex,Fin.isValue,ite_true] using hh
    rw [hh',A.sampleLabel_new_endpoint,ite_eq_left rfl,hc]
  · have hh := A.oldSection_of_not_selected (i,0) hi
    have hh' : A.oldSection i=FiniteDoubleGap.old A.layout i := by
      simpa only [gramSampleEndpointIndex,Fin.isValue,ite_true] using hh
    rw [hh',A.sampleLabel_old,ite_eq_right hi]

end GramCorePathBoundary
end EllipsoidFitting.Graph.CompressedLiftGram

end
