import graph.vertical.initial.pruning.partners
import graph.vertical.initial.sparse_circle_pruning

/-!
# Port

This module collects the following parts, each in its own section:

- `port_relabel`: Record-only relabeling lifts every successive pruning edge
- `port_labels`: Actual circle labels survive record-only pruning relabeling
-/

/-! ## `port_relabel` -/

section

/-! # Record-only relabeling lifts every successive pruning edge

The partner vector determines a permutation of the ORIGINAL slot set,
without the final contracted matching. In these coordinates, all removed
pairs have their fixed Boolean mate, and only the retained root matching
is unknown. Thus equal partner vectors give exactly the same known
original edges, not a vector of simultaneous raw cut-slot lookups.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.RootSkeleton

/-- All accumulated swaps, computed from partner data alone. -/
noncomputable def pruningPortRelabel (R : Type) :
    (n : ℕ) → PruningPartners R n → Equiv.Perm (IteratedSlots R n)
  | 0,_ => Equiv.refl R
  | n+1,t => by
    classical
    exact (Equiv.sumCongr (pruningPortRelabel R n t.2) (Equiv.refl Bool)).trans
      (contractionPortSwap t.1)

/-- The known matching on all fixed removed pairs, with the root part
left as the actual final contracted matching. -/
def expandedRootMate (R : Type) :
    (n : ℕ) → PlainMatching R → IteratedSlots R n → IteratedSlots R n
  | 0,Q,z => Q.val z
  | n+1,Q,Sum.inl z => Sum.inl (expandedRootMate R n Q z)
  | _n+1,_Q,Sum.inr b => Sum.inr (!b)

/-- Every original mate is conjugate to its normalized retained-or-fixed
mate through the permutation computed from the partner record alone. -/
theorem pruningPortRelabel_mate (R : Type) (n : ℕ) :
    ∀ (P : PlainMatching (IteratedSlots R n)) (z : IteratedSlots R n),
    P.val (pruningPortRelabel R n (pruningPartners R n P) z)=
      pruningPortRelabel R n (pruningPartners R n P)
        (expandedRootMate R n (prunedRootMatching R n P) z) := by
  induction n with
  | zero => intro P z;rfl
  | succ n ih =>
    intro P z
    cases z with
    | inl z =>
      change P.val (contractionPortLift (contractFinalPair P).1
          (pruningPortRelabel R n (pruningPartners R n (contractFinalPair P).2) z))=
        contractionPortLift (contractFinalPair P).1
          (pruningPortRelabel R n (pruningPartners R n (contractFinalPair P).2)
            (expandedRootMate R n (prunedRootMatching R n (contractFinalPair P).2) z))
      exact (contractFinalPair_portLift_mate P
        (pruningPortRelabel R n (pruningPartners R n (contractFinalPair P).2) z)).trans
          (congrArg (contractionPortLift (contractFinalPair P).1)
            (ih (contractFinalPair P).2 z))
    | inr b =>
      change P.val (contractionPortSwap (contractFinalPair P).1 (Sum.inr b))=
        contractionPortSwap (contractFinalPair P).1 (Sum.inr (!b))
      exact contractFinalPair_swap_normal_form P (Sum.inr b)

theorem expandedRootMate_root (R : Type) (n : ℕ) (Q : PlainMatching R) (r : R) :
    expandedRootMate R n Q (rootInclusion R n r)=rootInclusion R n (Q.val r) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Sum.inl ih

/-- A fixed physical pair slot, independent of the matching and record. -/
def fixedPrunedSlot (R : Type) (n : ℕ) (i : Fin n) (b : Bool) : IteratedSlots R n :=
  (iteratedSlotsEquiv R n).symm (Sum.inr (i,b))

theorem iteratedSlotsEquiv_expandedRootMate (R : Type) (n : ℕ) :
    ∀ (Q : PlainMatching R) (z : IteratedSlots R n),
    iteratedSlotsEquiv R n (expandedRootMate R n Q z)=
      Sum.map Q.val (fun a : Fin n×Bool => (a.1,!a.2)) (iteratedSlotsEquiv R n z) := by
  induction n with
  | zero => intro Q z;rfl
  | succ n ih =>
    intro Q z
    cases z with
    | inr b =>
      simp only [expandedRootMate,iteratedSlotsEquiv_succ_inr,Sum.map_inr]
    | inl z =>
      rw [expandedRootMate,iteratedSlotsEquiv_succ_inl,ih,iteratedSlotsEquiv_succ_inl]
      cases h : iteratedSlotsEquiv R n z <;> rfl

theorem expandedRootMate_fixedPrunedSlot (R : Type) (n : ℕ) (Q : PlainMatching R)
    (i : Fin n) (b : Bool) :
    expandedRootMate R n Q (fixedPrunedSlot R n i b)=fixedPrunedSlot R n i (!b) := by
  apply (iteratedSlotsEquiv R n).injective
  rw [iteratedSlotsEquiv_expandedRootMate]
  simp only [fixedPrunedSlot,Equiv.apply_symm_apply,Sum.map_inr]

/-- One removed edge's ORIGINAL endpoint, computed solely from the recorded
partners. All its mate data are independent of the final remainder. -/
noncomputable def liftedPrunedSlot (R : Type) (n : ℕ) (t : PruningPartners R n)
    (i : Fin n) (b : Bool) : IteratedSlots R n :=
  pruningPortRelabel R n t (fixedPrunedSlot R n i b)

theorem liftedPrunedSlot_mate (R : Type) (n : ℕ)
    (P : PlainMatching (IteratedSlots R n)) (i : Fin n) (b : Bool) :
    P.val (liftedPrunedSlot R n (pruningPartners R n P) i b)=
      liftedPrunedSlot R n (pruningPartners R n P) i (!b) := by
  unfold liftedPrunedSlot
  rw [pruningPortRelabel_mate,expandedRootMate_fixedPrunedSlot]

/-- Equal successive partner records supply the SAME family of original
mate equalities even when their contracted remainders differ. -/
theorem pruningPartners_eq_lifted_original_mates (R : Type) (n : ℕ)
    (P V : PlainMatching (IteratedSlots R n))
    (h : pruningPartners R n P=pruningPartners R n V) (i : Fin n) (b : Bool) :
    P.val (liftedPrunedSlot R n (pruningPartners R n P) i b)=
      V.val (liftedPrunedSlot R n (pruningPartners R n P) i b) := by
  rw [liftedPrunedSlot_mate,h,←liftedPrunedSlot_mate]

/-- The uncontracted part is an invariant subset in ORIGINAL slot
coordinates; its label need not equal the old physical row label. -/
theorem lifted_root_mate (R : Type) (n : ℕ)
    (P : PlainMatching (IteratedSlots R n)) (r : R) :
    P.val (pruningPortRelabel R n (pruningPartners R n P) (rootInclusion R n r))=
      pruningPortRelabel R n (pruningPartners R n P)
        (rootInclusion R n ((prunedRootMatching R n P).val r)) := by
  rw [pruningPortRelabel_mate,expandedRootMate_root]

theorem liftedPrunedSlot_injective (R : Type) (n : ℕ) (t : PruningPartners R n) :
    Function.Injective (fun z : Fin n×Bool => liftedPrunedSlot R n t z.1 z.2) := by
  intro z w h
  have hh := (pruningPortRelabel R n t).injective h
  exact Sum.inr.inj ((iteratedSlotsEquiv R n).symm.injective hh)

/-- The known removed endpoints and unknown retained ports cover ALL
original slots. The split is a record-only permutation, not an assumption. -/
theorem original_slot_eq_lifted_root_or_pruned (R : Type) (n : ℕ)
    (t : PruningPartners R n) (z : IteratedSlots R n) :
    (∃ r : R,z=pruningPortRelabel R n t (rootInclusion R n r)) ∨
      ∃ i : Fin n,∃ b : Bool,z=liftedPrunedSlot R n t i b := by
  obtain ⟨w,rfl⟩ := (pruningPortRelabel R n t).surjective z
  cases hw : iteratedSlotsEquiv R n w with
  | inl r =>
    apply Or.inl
    refine ⟨r,congrArg (pruningPortRelabel R n t) ?_⟩
    apply (iteratedSlotsEquiv R n).injective
    rw [hw,iteratedSlotsEquiv_rootInclusion]
  | inr a =>
    apply Or.inr
    refine ⟨a.1,a.2,congrArg (pruningPortRelabel R n t) ?_⟩
    exact (iteratedSlotsEquiv R n).symm_apply_apply w |>.symm.trans
      (congrArg (iteratedSlotsEquiv R n).symm hw)

end EllipsoidFitting.Graph.InitialRootedWick.RootSkeleton

end

/-! ## `port_labels` -/

section

/-! # Actual circle labels survive record-only pruning relabeling

The accumulated port permutation preserves a label when the original
matching preserves it and every physical fixed pair has constant label.
For actual circle cuts this applies to circle classes. It makes no global
sample-class assertion.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.RootSkeleton

/-- The complete record-only relabeling preserves every genuinely
P-invariant label constant on its fixed physical Q pairs. -/
theorem pruningPortRelabel_preserves_label (R : Type) {L : Type} (n : ℕ)
    (P : PlainMatching (IteratedSlots R n)) (label : IteratedSlots R n → L)
    (hP : ∀ w,label (P.val w)=label w) (hQ : FixedPairConstant R n label)
    (z : IteratedSlots R n) :
    label (pruningPortRelabel R n (pruningPartners R n P) z)=label z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    classical
    cases z with
    | inl z =>
      change label (contractionPortLift (contractFinalPair P).1
        (pruningPortRelabel R n (pruningPartners R n (contractFinalPair P).2) z))=
          label (Sum.inl z)
      calc
        _=label (Sum.inl
            (pruningPortRelabel R n (pruningPartners R n (contractFinalPair P).2) z)) :=
          contractFinalPair_portLift_label P label hP hQ.1 _
        _=label (Sum.inl z) :=
          ih (contractFinalPair P).2 (fun w => label (Sum.inl w))
            (contractFinalPair_preserves_label P label hP hQ.1) hQ.2 z
    | inr b =>
      change label (contractionPortSwap (contractFinalPair P).1 (Sum.inr b))=
        label (Sum.inr b)
      exact contractionPortSwap_preserves_label _ label
        (hQ.1.symm.trans (hP (Sum.inr false)).symm) (Sum.inr b)

end EllipsoidFitting.Graph.InitialRootedWick.RootSkeleton

namespace EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport OriginalEstimatesProof
open RootSkeleton

noncomputable def sparseCircleCoordinateLabel {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (D : Finset (TraceCircleIndex τ)) :
    IteratedSlots (RetainedCircleSlots τ D) D.card → Quotient p.circle :=
  fun z => Sum.elim
    (fun r : RetainedCircleSlots τ D => circleClass p r.1.val)
    (fun a : Fin D.card × Bool => circleClass p ((sparseCircleOrder D).symm a.1).val)
    (iteratedSlotsEquiv (RetainedCircleSlots τ D) D.card z)

theorem sparseCircleCoordinateLabel_full {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (D : Finset (TraceCircleIndex τ)) (z : FullSlots τ) :
    sparseCircleCoordinateLabel p D (sparseCircleCoordinates τ hshape D z)=
      Quotient.mk p.circle (factorCircle τ z.1) := by
  obtain ⟨⟨c,x⟩,rfl⟩ := (fullPhysicalSlotEquiv τ).surjective z
  change sparseCircleCoordinateLabel p D
    (sparseCircleCoordinates τ hshape D (physicalSlot τ c x))=
      Quotient.mk p.circle (factorCircle τ (physicalSlot τ c x).1)
  have hc : Quotient.mk p.circle (factorCircle τ (physicalSlot τ c x).1)=circleClass p c := by
    rw [←circleClass_slotCircle,slotCircle_physicalSlot]
  rw [hc]
  unfold sparseCircleCoordinateLabel
  by_cases hD : c∈D
  · rw [sparseCircleCoordinates_cut τ hshape D ⟨c,hD⟩ x]
    exact congrArg (fun q : D => circleClass p q.val)
      ((sparseCircleOrder D).symm_apply_apply ⟨c,hD⟩)
  · rw [sparseCircleCoordinates_retained τ hshape D ⟨c,hD⟩ x]
    rfl

theorem sparseCircleCoordinateLabel_of_normalized {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (D : Finset (TraceCircleIndex τ)) (z : IteratedSlots (RetainedCircleSlots τ D) D.card) :
    sparseCircleCoordinateLabel p D z=
      Quotient.mk p.circle (factorCircle τ ((sparseCircleCoordinates τ hshape D).symm z).1) := by
  have h := sparseCircleCoordinateLabel_full p hshape D ((sparseCircleCoordinates τ hshape D).symm z)
  simpa only [Equiv.apply_symm_apply] using h

/-- Conjugating the record-only relabeling back to original full slots
preserves their actual rooted circle classes. Sample classes may change. -/
theorem sparseCircle_pruningPortRelabel_preserves_circleClass {K : ℕ}
    {τ : Fin K → FramedShape} (p : Pattern τ)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (D : Finset (TraceCircleIndex τ))
    (W : Pairing p (fun _ => 0)) (z : FullSlots τ) :
    let E := sparseCircleCoordinates τ hshape D
    let P := plainMatchingEquiv E (forgetColors W.val)
    Quotient.mk p.circle (factorCircle τ
      (E.symm (pruningPortRelabel (RetainedCircleSlots τ D) D.card
        (pruningPartners (RetainedCircleSlots τ D) D.card P) (E z))).1)=
      Quotient.mk p.circle (factorCircle τ z.1) := by
  let E := sparseCircleCoordinates τ hshape D
  let P := plainMatchingEquiv E (forgetColors W.val)
  change Quotient.mk p.circle (factorCircle τ
    (E.symm (pruningPortRelabel (RetainedCircleSlots τ D) D.card
      (pruningPartners (RetainedCircleSlots τ D) D.card P) (E z))).1)=_
  have hP (w : IteratedSlots (RetainedCircleSlots τ D) D.card) :
      sparseCircleCoordinateLabel p D (P.val w)=sparseCircleCoordinateLabel p D w := by
    obtain ⟨a,rfl⟩ := E.surjective w
    rw [show P.val (E a)=E (W.val.val a) from plainMatchingEquiv_apply E _ a]
    rw [sparseCircleCoordinateLabel_full,sparseCircleCoordinateLabel_full]
    exact congrArg Prod.snd (W.property a)
  have hQ : FixedPairConstant (RetainedCircleSlots τ D) D.card (sparseCircleCoordinateLabel p D) :=
    fixedPairConstant_coordinateLabel (RetainedCircleSlots τ D)
      (fun r : RetainedCircleSlots τ D => circleClass p r.1.val) D.card
      (fun i : Fin D.card => circleClass p ((sparseCircleOrder D).symm i).val)
  have h := pruningPortRelabel_preserves_label (RetainedCircleSlots τ D) D.card P
    (sparseCircleCoordinateLabel p D) hP hQ (E z)
  rw [sparseCircleCoordinateLabel_of_normalized p hshape D,
    sparseCircleCoordinateLabel_full] at h
  exact h

end EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace

end
