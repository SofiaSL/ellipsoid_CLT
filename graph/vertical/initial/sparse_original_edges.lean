import graph.vertical.initial.pruning.port
import graph.vertical.initial.sparse_circle_pruning

/-!
# Sparse original edges

This module collects the following parts, each in its own section:

- `contraction_label_extension`: Genuine converse label extension through matching contraction
- `prefix_partner_recovery`: A known original anchor mate forces its current pruning partner
- `sparse_original_edges`: Sparse pruning records supply genuine original mate edges
-/

/-! ## `contraction_label_extension` -/

section

/-! # Genuine converse label extension through matching contraction

A retained invariant label extends over the actual removed physical pair.
Isolated removed cycles receive an explicit fallback label. This gives a
converse component witness without assuming a terminal path matching.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.RootSkeleton
variable {A L : Type}

noncomputable def finalPairExtendedLabel (P : PlainMatching (A⊕Bool))
    (label : A→ L) (fallback : L) : A⊕Bool→ L :=
  Sum.elim label (fun _ => Sum.elim label (fun _ => fallback) (contractFinalPair P).1)

 theorem finalPairExtendedLabel_inl (P : PlainMatching (A⊕Bool))
    (label : A→ L) (fallback : L) (a : A) :
    finalPairExtendedLabel P label fallback (Sum.inl a)=label a := rfl

 theorem finalPairExtendedLabel_pair (P : PlainMatching (A⊕Bool))
    (label : A→ L) (fallback : L) :
    finalPairExtendedLabel P label fallback (Sum.inr false)=
      finalPairExtendedLabel P label fallback (Sum.inr true) := rfl

 theorem finalPairExtendedLabel_swap (P : PlainMatching (A⊕Bool))
    (label : A→ L) (fallback : L) (z : A⊕Bool) :
    finalPairExtendedLabel P label fallback (contractionPortSwap (contractFinalPair P).1 z)=
      finalPairExtendedLabel P label fallback z := by
  apply contractionPortSwap_preserves_label
  unfold finalPairExtendedLabel
  cases (contractFinalPair P).1 <;> rfl

 theorem finalPairExtendedLabel_preserves (P : PlainMatching (A⊕Bool))
    (label : A→ L) (fallback : L)
    (hP : ∀a,label ((contractFinalPair P).2.val a)=label a) (z : A⊕Bool) :
    finalPairExtendedLabel P label fallback (P.val z)=finalPairExtendedLabel P label fallback z := by
  let S:=contractionPortSwap (contractFinalPair P).1
  let F:=finalPairExtendedLabel P label fallback
  have hS (w) : F (S w)=F w := finalPairExtendedLabel_swap P label fallback w
  have hN (w) : F (oneStepNormalMate (contractFinalPair P).2 w)=F w := by
    cases w with
    | inl a => exact hP a
    | inr b => rfl
  calc
    F (P.val z)=F (P.val (S (S z))) := by rw [contractionPortSwap_apply_self]
    _=F (S (oneStepNormalMate (contractFinalPair P).2 (S z))) :=
      congrArg F (contractFinalPair_swap_normal_form P (S z))
    _=F (oneStepNormalMate (contractFinalPair P).2 (S z)) := hS _
    _=F (S z) := hN _
    _=F z := hS _

noncomputable def prunedLabelExtension (R C : Type) : (n : ℕ)→
    PlainMatching (IteratedSlots R n)→(R→ C)→ IteratedSlots R n→ Option C
  | 0,_P,label => fun r => some (label r)
  | n+1,P,label => finalPairExtendedLabel P
      (prunedLabelExtension R C n (contractFinalPair P).2 label) none

 theorem prunedLabelExtension_root (R C : Type) (n : ℕ)
    (P : PlainMatching (IteratedSlots R n)) (label : R→ C) (r : R) :
    prunedLabelExtension R C n P label (rootInclusion R n r)=some (label r) := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih (contractFinalPair P).2

 theorem prunedLabelExtension_fixedPairConstant (R C : Type) (n : ℕ)
    (P : PlainMatching (IteratedSlots R n)) (label : R→ C) :
    FixedPairConstant R n (prunedLabelExtension R C n P label) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨rfl,ih (contractFinalPair P).2⟩

 theorem prunedLabelExtension_preserves (R C : Type) (n : ℕ)
    (P : PlainMatching (IteratedSlots R n)) (label : R→ C)
    (hroot : ∀r,label ((prunedRootMatching R n P).val r)=label r)
    (z : IteratedSlots R n) :
    prunedLabelExtension R C n P label (P.val z)=prunedLabelExtension R C n P label z := by
  induction n with
  | zero => exact congrArg some (hroot z)
  | succ n ih =>
    exact finalPairExtendedLabel_preserves P _ none
      (ih (contractFinalPair P).2 hroot) z

 theorem expandedRootMate_preserves_fixedPairLabel (R : Type) (n : ℕ)
    (Q : PlainMatching R) (label : IteratedSlots R n→ L)
    (hQ : FixedPairConstant R n label)
    (hroot : ∀r,label (rootInclusion R n (Q.val r))=label (rootInclusion R n r))
    (z : IteratedSlots R n) :
    label (expandedRootMate R n Q z)=label z := by
  induction n with
  | zero => exact hroot z
  | succ n ih =>
    cases z with
    | inl z => exact ih (fun w => label (Sum.inl w)) hQ.2 hroot z
    | inr b => cases b with
      | false => exact hQ.1.symm
      | true => exact hQ.1

 theorem prunedLabelExtension_internal_bool (R C : Type) (n : ℕ)
    (P : PlainMatching (IteratedSlots R n)) (label : R→ C)
    (hroot : ∀r,label ((prunedRootMatching R n P).val r)=label r)
    (i : Fin n) (b : Bool) :
    prunedLabelExtension R C n P label (fixedPrunedSlot R n i (!b))=
      prunedLabelExtension R C n P label (fixedPrunedSlot R n i b) := by
  have hr (r) :
      prunedLabelExtension R C n P label (rootInclusion R n ((prunedRootMatching R n P).val r))=
        prunedLabelExtension R C n P label (rootInclusion R n r) := by
    rw [prunedLabelExtension_root,prunedLabelExtension_root,hroot]
  have h:=expandedRootMate_preserves_fixedPairLabel R n (prunedRootMatching R n P)
    (prunedLabelExtension R C n P label)
    (prunedLabelExtension_fixedPairConstant R C n P label) hr (fixedPrunedSlot R n i b)
  rw [expandedRootMate_fixedPrunedSlot] at h
  exact h

end EllipsoidFitting.Graph.InitialRootedWick.RootSkeleton

end

/-! ## `prefix_partner_recovery` -/

section

/-! # A known original anchor mate forces its current pruning partner

A shared prefix lift is injective and intertwines each current matching
with its original mate map. Equality or knowledge of the original anchor
mate therefore recovers the current partner uniquely. One-step actual
contraction specializations discharge the intertwining premise using the
checked port-lift theorem. No final remainder matching, global component
allocation, or compression cardinality is asserted.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.RootSkeleton

/-- A supplied literal original target uniquely determines its current
preimage partner. No involution premise is needed for this elementary fact. -/
theorem currentPartner_eq_of_lifted_original_target
    {A O : Type*} (lift : A ↪ O) (current : A→ A) (original : O→ O)
    (hintertwine : ∀ x,original (lift x)=lift (current x))
    (x y : A) (hknown : original (lift x)=lift y) : current x=y := by
  apply lift.injective
  exact (hintertwine x).symm.trans hknown

/-- At a shared prefix, equality of one ORIGINAL anchor mate forces equality
of the corresponding SUCCESSIVELY MODIFIED current partners. -/
theorem currentPartner_eq_of_lifted_original_mate_eq
    {A O : Type*} (lift : A ↪ O) (currentLeft currentRight : A→ A)
    (originalLeft originalRight : O→ O)
    (hleft : ∀ x,originalLeft (lift x)=lift (currentLeft x))
    (hright : ∀ x,originalRight (lift x)=lift (currentRight x))
    (x : A) (hknown : originalLeft (lift x)=originalRight (lift x)) :
    currentLeft x=currentRight x := by
  apply lift.injective
  exact (hleft x).symm.trans (hknown.trans (hright x))

/-- The actual next recorded cell is the current matching's mate of its
fixed false endpoint. A shared prefix and known original anchor mate force
that cell even when the two final contracted remainders are different. -/
theorem contractFinalPair_partner_eq_of_lifted_original_mate_eq
    {A O : Type*} (lift : (A⊕Bool) ↪ O)
    (P V : PlainMatching (A⊕Bool)) (originalLeft originalRight : O→ O)
    (hleft : ∀ x,originalLeft (lift x)=lift (P.val x))
    (hright : ∀ x,originalRight (lift x)=lift (V.val x))
    (hknown : originalLeft (lift (Sum.inr false))=
      originalRight (lift (Sum.inr false))) :
    (contractFinalPair P).1=(contractFinalPair V).1 := by
  rw [←contractFinalPair_original_edge P,←contractFinalPair_original_edge V]
  exact currentPartner_eq_of_lifted_original_mate_eq lift P.val V.val
    originalLeft originalRight hleft hright (Sum.inr false) hknown

/-- Concrete one-step use: equal preceding partner cells give the SAME
actual original-slot lift, whose checked conjugacy recovers a current mate. -/
theorem contractedMate_eq_of_common_partner_and_original_mate_eq
    {A : Type*} (P V : PlainMatching (A⊕Bool))
    (hpartner : (contractFinalPair P).1=(contractFinalPair V).1) (x : A)
    (hknown : P.val (contractionPortLift (contractFinalPair P).1 x)=
      V.val (contractionPortLift (contractFinalPair P).1 x)) :
    (contractFinalPair P).2.val x=(contractFinalPair V).2.val x := by
  apply currentPartner_eq_of_lifted_original_mate_eq
    (contractionPortLift (contractFinalPair P).1)
    (contractFinalPair P).2.val (contractFinalPair V).2.val P.val V.val
    (contractFinalPair_portLift_mate P) ?_ x hknown
  intro y
  rw [hpartner]
  exact contractFinalPair_portLift_mate V y

/-- In particular, knowledge of the original mate at the NEXT false anchor
recovers the next pruning cell after one already shared partner cell. -/
theorem nextPruningPartner_eq_of_common_partner_and_original_mate_eq
    {A : Type*} (P V : PlainMatching ((A⊕Bool)⊕Bool))
    (hpartner : (contractFinalPair P).1=(contractFinalPair V).1)
    (hknown : P.val (contractionPortLift (contractFinalPair P).1 (Sum.inr false))=
      V.val (contractionPortLift (contractFinalPair P).1 (Sum.inr false))) :
    (contractFinalPair (contractFinalPair P).2).1=
      (contractFinalPair (contractFinalPair V).2).1 := by
  rw [←contractFinalPair_original_edge (contractFinalPair P).2,
    ←contractFinalPair_original_edge (contractFinalPair V).2]
  exact contractedMate_eq_of_common_partner_and_original_mate_eq P V hpartner
    (Sum.inr false) hknown

end EllipsoidFitting.Graph.InitialRootedWick.RootSkeleton

end

/-! ## `sparse_original_edges` -/

section

/-! # Sparse pruning records supply genuine original mate edges

The successive partner alphabet excludes the final remainder. It determines
original removed edges and the exact injection of retained ports into
original slots. The remainder preserves sample classes on these TRANSPORTED
row labels, rather than on unchanged physical row labels.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport RootSkeleton

abbrev SparsePruningPartners {K : ℕ} (τ : Fin K → FramedShape)
    (D : Finset (TraceCircleIndex τ)) := PruningPartners (RetainedCircleSlots τ D) D.card

noncomputable def sparsePruningPartners {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (D : Finset (TraceCircleIndex τ))
    (W : Wick.Pairing (fun z : FullSlots τ => z.1)) : SparsePruningPartners τ D :=
  pruningPartners _ _ (plainMatchingEquiv (sparseCircleCoordinates τ hshape D) (forgetColors W))

noncomputable def sparseKnownOriginalSlot {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (D : Finset (TraceCircleIndex τ))
    (t : SparsePruningPartners τ D) (i : Fin D.card) (b : Bool) : FullSlots τ :=
  (sparseCircleCoordinates τ hshape D).symm (liftedPrunedSlot _ _ t i b)

noncomputable def sparseLiftedRetainedSlot {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (D : Finset (TraceCircleIndex τ))
    (t : SparsePruningPartners τ D) (r : RetainedCircleSlots τ D) : FullSlots τ :=
  (sparseCircleCoordinates τ hshape D).symm
    (pruningPortRelabel _ _ t (rootInclusion _ _ r))

private theorem coordinate_original_mate {A B : Type} (E : A≃B)
    (P : PlainMatching A) (z : B) :
    P.val (E.symm z)=E.symm ((plainMatchingEquiv E P).val z) := by
  change P.val (E.symm z)=E.symm (E (P.val (E.symm z)))
  rw [Equiv.symm_apply_apply]

/-- The original colored pairing really contains each edge read from its
successive partner vector, independent of its contracted remainder. -/
theorem sparse_known_original_mate {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (D : Finset (TraceCircleIndex τ))
    (W : Wick.Pairing (fun z : FullSlots τ => z.1)) (i : Fin D.card) (b : Bool) :
    W.val (sparseKnownOriginalSlot τ hshape D (sparsePruningPartners τ hshape D W) i b)=
      sparseKnownOriginalSlot τ hshape D (sparsePruningPartners τ hshape D W) i (!b) := by
  unfold sparseKnownOriginalSlot sparsePruningPartners
  rw [show W.val=(forgetColors W).val from rfl,coordinate_original_mate,liftedPrunedSlot_mate]

/-- Equal partner data provide exactly equal ORIGINAL seed mates, even if
there are different final contracted matchings. -/
theorem sparsePruningPartners_eq_original_mates {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (D : Finset (TraceCircleIndex τ))
    (W V : Wick.Pairing (fun z : FullSlots τ => z.1))
    (h : sparsePruningPartners τ hshape D W=sparsePruningPartners τ hshape D V)
    (i : Fin D.card) (b : Bool) :
    W.val (sparseKnownOriginalSlot τ hshape D (sparsePruningPartners τ hshape D W) i b)=
      V.val (sparseKnownOriginalSlot τ hshape D (sparsePruningPartners τ hshape D W) i b) := by
  rw [sparse_known_original_mate,h,←sparse_known_original_mate]

/-- The retained current mate lifts to the actual original colored mate. -/
theorem sparse_lifted_retained_mate {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (D : Finset (TraceCircleIndex τ))
    (W : Wick.Pairing (fun z : FullSlots τ => z.1)) (r : RetainedCircleSlots τ D) :
    W.val (sparseLiftedRetainedSlot τ hshape D (sparsePruningPartners τ hshape D W) r)=
      sparseLiftedRetainedSlot τ hshape D (sparsePruningPartners τ hshape D W)
        ((sparseCircleRemainder τ hshape D W).val r) := by
  unfold sparseLiftedRetainedSlot sparsePruningPartners sparseCircleRemainder
  rw [show W.val=(forgetColors W).val from rfl,coordinate_original_mate,lifted_root_mate]

/-- Sample-label compatibility is recovered on record-transported original
row ports; it is not asserted on the old untransported physical rows. -/
theorem sparse_remainder_preserves_transported_row_class {K : ℕ}
    {τ : Fin K → FramedShape} (p : Pattern τ)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (D : Finset (TraceCircleIndex τ))
    (W : Pairing p (fun _ => 0)) (r : RetainedCircleSlots τ D) :
    Quotient.mk p.square (slotRow τ
      (sparseLiftedRetainedSlot τ hshape D (sparsePruningPartners τ hshape D W.val)
        ((sparseCircleRemainder τ hshape D W.val).val r)))=
      Quotient.mk p.square (slotRow τ
        (sparseLiftedRetainedSlot τ hshape D (sparsePruningPartners τ hshape D W.val) r)) := by
  have hs := congrArg Prod.fst (W.property
    (sparseLiftedRetainedSlot τ hshape D (sparsePruningPartners τ hshape D W.val) r))
  rw [sparse_lifted_retained_mate] at hs
  exact hs

theorem sparseKnownOriginalSlot_injective {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (D : Finset (TraceCircleIndex τ))
    (t : SparsePruningPartners τ D) :
    Function.Injective (fun z : Fin D.card×Bool => sparseKnownOriginalSlot τ hshape D t z.1 z.2) := by
  intro z w h
  exact liftedPrunedSlot_injective _ _ t ((sparseCircleCoordinates τ hshape D).symm.injective h)

/-- The original seed endpoints and transported retained ports cover the
entire literal original full-root slot alphabet. -/
theorem sparse_original_slot_covered {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (D : Finset (TraceCircleIndex τ))
    (t : SparsePruningPartners τ D) (z : FullSlots τ) :
    (∃ r : RetainedCircleSlots τ D,z=sparseLiftedRetainedSlot τ hshape D t r) ∨
      ∃ i : Fin D.card,∃ b : Bool,z=sparseKnownOriginalSlot τ hshape D t i b := by
  have h := original_slot_eq_lifted_root_or_pruned _ _ t (sparseCircleCoordinates τ hshape D z)
  rcases h with ⟨r,hr⟩ | ⟨i,b,hi⟩
  · exact Or.inl ⟨r,(sparseCircleCoordinates τ hshape D).injective
      (hr.trans ((sparseCircleCoordinates τ hshape D).apply_symm_apply _).symm)⟩
  · exact Or.inr ⟨i,b,(sparseCircleCoordinates τ hshape D).injective
      (hi.trans ((sparseCircleCoordinates τ hshape D).apply_symm_apply _).symm)⟩

/-- This alphabet bound counts the partner data ALONE, without putting a
final remainder inside the vector or assuming its number is small. -/
theorem sparsePruningPartners_card_le {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (D : Finset (TraceCircleIndex τ))
    (N : ℕ) (hN : Nat.card (FullSlots τ)≤ N) :
    Nat.card (SparsePruningPartners τ D)≤ N^D.card := by
  apply pruningPartners_card_le_cap
  exact (Nat.card_congr (sparseCircleCoordinates τ hshape D)).symm.le.trans hN

theorem exceptionalPruningPartners_card_le {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (N : ℕ) (hN : Nat.card (FullSlots τ)≤ N) (hpos : 1≤ N) :
    Nat.card (SparsePruningPartners τ (exceptionalPhysicalCircles p))≤
      N^((∑ b : Fin K,(middleCircleClasses p b).card)+(∑ b : Fin K,circleLoss p b)) :=
  (sparsePruningPartners_card_le τ hshape _ N hN).trans
    (pow_le_pow_right' hpos (exceptionalPhysicalCircles_card_le p))

end EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace

end
