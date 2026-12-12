import graph.vertical.initial.pruning.partners
import graph.vertical.initial.exceptional_circle_support

/-!
# Sparse circle pruning

This module collects the following parts, each in its own section:

- `contraction_port_lift`: One-step contraction ports lift to original slots
- `sparse_circle_pruning`: Exact sparse physical-circle surgery and one-address fibers
-/

/-! ## `contraction_port_lift` -/

section

/-! # One-step contraction ports lift to original slots

The lift depends only on the recorded current partner. It conjugates each
retained slot back through the actual surgery swap. The original removed
edge and the lifted remaining matching partition all original slots.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.RootSkeleton

variable {A L : Type*}

/-- The one fixed classical swap used by every port interface. -/
noncomputable def contractionPortSwap (a : A ⊕ Bool) : Equiv.Perm (A ⊕ Bool) :=
  @Equiv.swap (A ⊕ Bool) (Classical.typeDecidableEq (A ⊕ Bool)) (Sum.inr true) a

/-- Swaps with different decidability witnesses have the same permutation. -/
theorem swap_eq_contractionPortSwap (d : DecidableEq (A ⊕ Bool)) (a : A ⊕ Bool) :
    @Equiv.swap (A ⊕ Bool) d (Sum.inr true) a=contractionPortSwap a := by
  exact congrArg (fun D : DecidableEq (A ⊕ Bool) =>
    @Equiv.swap (A ⊕ Bool) D (Sum.inr true) a) (Subsingleton.elim _ _)

@[simp] theorem contractionPortSwap_apply_self (a z : A ⊕ Bool) :
    contractionPortSwap a (contractionPortSwap a z)=z := by
  classical
  simpa only [swap_eq_contractionPortSwap] using
    (Equiv.swap_apply_self (Sum.inr true) a z)

theorem contractionPortSwap_preserves_label (a : A ⊕ Bool) (label : A ⊕ Bool → L)
    (h : label (Sum.inr true)=label a) (z : A ⊕ Bool) :
    label (contractionPortSwap a z)=label z := by
  classical
  simpa only [swap_eq_contractionPortSwap] using (Equiv.apply_swap_eq_self h z)

/-- Record-only original-slot injection for one contraction step. -/
noncomputable def contractionPortLift (a : A ⊕ Bool) : A ↪ A ⊕ Bool := by
  classical
  exact ⟨fun z => contractionPortSwap a (Sum.inl z),
    (contractionPortSwap a).injective.comp Sum.inl_injective⟩

@[simp] theorem contractionPortLift_apply (a : A ⊕ Bool) (z : A) :
    contractionPortLift a z=contractionPortSwap a (Sum.inl z) := rfl

/-- A valid recorded partner differs from the removed first endpoint. The
lift then has exactly the complement of that original edge as its image. -/
theorem contractionPortLift_range_iff (a : A ⊕ Bool)
    (ha : a≠Sum.inr false) (w : A ⊕ Bool) :
    (∃ z : A,contractionPortLift a z=w) ↔ w≠Sum.inr false ∧ w≠a := by
  classical
  let x : A ⊕ Bool := Sum.inr false
  let y : A ⊕ Bool := Sum.inr true
  let S := contractionPortSwap a
  have hxy : x≠y := by simp [x,y]
  have hSx : S x=x := by
    simpa only [y,swap_eq_contractionPortSwap] using
      (Equiv.swap_apply_of_ne_of_ne hxy ha.symm)
  have hSy : S y=a := by
    simpa only [y,swap_eq_contractionPortSwap] using (Equiv.swap_apply_left y a)
  have hSa : S a=y := by
    simpa only [y,swap_eq_contractionPortSwap] using (Equiv.swap_apply_right y a)
  have hinv (z : A ⊕ Bool) : S (S z)=z := contractionPortSwap_apply_self a z
  constructor
  · rintro ⟨z,rfl⟩
    constructor
    · intro h
      have hh : Sum.inl z=x := S.injective (h.trans hSx.symm)
      change Sum.inl z=Sum.inr false at hh
      cases hh
    · intro h
      have hh : Sum.inl z=y := S.injective (h.trans hSy.symm)
      change Sum.inl z=Sum.inr true at hh
      cases hh
  · rintro ⟨hwx,hwa⟩
    cases hv : S w with
    | inl z =>
      refine ⟨z,?_⟩
      have hh := congrArg S hv
      rw [hinv] at hh
      exact hh.symm
    | inr b =>
      cases b with
      | false =>
        have hh := congrArg S hv
        change S (S w)=S x at hh
        rw [hinv,hSx] at hh
        exact False.elim (hwx hh)
      | true =>
        have hh := congrArg S hv
        change S (S w)=S y at hh
        rw [hinv,hSy] at hh
        exact False.elim (hwa hh)

/-- The recorded edge is an actual edge of the uncontracted matching. -/
theorem contractFinalPair_original_edge (P : PlainMatching (A ⊕ Bool)) :
    P.val (Sum.inr false)=(contractFinalPair P).1 := rfl

theorem contractFinalPair_original_partner_ne (P : PlainMatching (A ⊕ Bool)) :
    (contractFinalPair P).1≠Sum.inr false := P.property.2 _

/-- The current contracted mate relation lifts to the ORIGINAL mate
permutation through the record-only slot injection. -/
theorem contractFinalPair_portLift_mate (P : PlainMatching (A ⊕ Bool)) (z : A) :
    P.val (contractionPortLift (contractFinalPair P).1 z)=
      contractionPortLift (contractFinalPair P).1 ((contractFinalPair P).2.val z) := by
  classical
  let S := contractionPortSwap (P.val (Sum.inr false))
  have h := contractFinalPair_retained P z
  rw [isolatePair,swapConjugate_apply] at h
  have hh := congrArg S h
  simp only [S,swap_eq_contractionPortSwap,contractionPortSwap_apply_self] at hh
  simpa only [contractionPortLift_apply,←contractFinalPair_original_edge P] using hh.symm

theorem contractFinalPair_portLift_range (P : PlainMatching (A ⊕ Bool)) (w : A ⊕ Bool) :
    (∃ z : A,contractionPortLift (contractFinalPair P).1 z=w) ↔
      w≠Sum.inr false ∧ w≠(contractFinalPair P).1 :=
  contractionPortLift_range_iff _ (contractFinalPair_original_partner_ne P) w

theorem contractFinalPair_portLift_ne_removed (P : PlainMatching (A ⊕ Bool)) (z : A) :
    contractionPortLift (contractFinalPair P).1 z≠Sum.inr false ∧
      contractionPortLift (contractFinalPair P).1 z≠(contractFinalPair P).1 :=
  (contractFinalPair_portLift_range P _).mp ⟨z,rfl⟩

/-- A label preserved by P and constant on the physical Q pair is unchanged
by the port lift. No sample-label claim is made without this Q constancy. -/
theorem contractFinalPair_portLift_label (P : PlainMatching (A ⊕ Bool))
    (label : A ⊕ Bool → L) (hP : ∀ w,label (P.val w)=label w)
    (hQ : label (Sum.inr false)=label (Sum.inr true)) (z : A) :
    label (contractionPortLift (contractFinalPair P).1 z)=label (Sum.inl z) := by
  classical
  exact contractionPortSwap_preserves_label _ label
    (hQ.symm.trans (hP (Sum.inr false)).symm) (Sum.inl z)

@[simp] theorem contractFinalPair_swap_first (P : PlainMatching (A ⊕ Bool)) :
    contractionPortSwap (contractFinalPair P).1 (Sum.inr false)=Sum.inr false := by
  classical
  simpa only [swap_eq_contractionPortSwap] using
    (Equiv.swap_apply_of_ne_of_ne (show (Sum.inr false : A ⊕ Bool)≠Sum.inr true by simp)
      (contractFinalPair_original_partner_ne P).symm)

@[simp] theorem contractFinalPair_swap_second (P : PlainMatching (A ⊕ Bool)) :
    contractionPortSwap (contractFinalPair P).1 (Sum.inr true)=(contractFinalPair P).1 := by
  classical
  simpa only [swap_eq_contractionPortSwap] using
    (Equiv.swap_apply_left (Sum.inr true : A ⊕ Bool) (contractFinalPair P).1)

@[simp] theorem contractFinalPair_swap_partner (P : PlainMatching (A ⊕ Bool)) :
    contractionPortSwap (contractFinalPair P).1 (contractFinalPair P).1=Sum.inr true := by
  classical
  simpa only [swap_eq_contractionPortSwap] using
    (Equiv.swap_apply_right (Sum.inr true : A ⊕ Bool) (contractFinalPair P).1)

/-- The normalized step is Q on retained slots and Boolean exchange on
its displayed removed pair. -/
def oneStepNormalMate (Q : PlainMatching A) : A ⊕ Bool → A ⊕ Bool
  | Sum.inl z => Sum.inl (Q.val z)
  | Sum.inr b => Sum.inr (!b)

/-- Full conjugacy, including BOTH endpoints of the removed original edge. -/
theorem contractFinalPair_swap_normal_form (P : PlainMatching (A ⊕ Bool)) (z : A ⊕ Bool) :
    P.val (contractionPortSwap (contractFinalPair P).1 z)=
      contractionPortSwap (contractFinalPair P).1
        (oneStepNormalMate (contractFinalPair P).2 z) := by
  classical
  cases z with
  | inl z => exact contractFinalPair_portLift_mate P z
  | inr b =>
    cases b with
    | false =>
      change P.val (contractionPortSwap (contractFinalPair P).1 (Sum.inr false))=
        contractionPortSwap (contractFinalPair P).1 (Sum.inr true)
      rw [contractFinalPair_swap_first,contractFinalPair_swap_second]
      rfl
    | true =>
      change P.val (contractionPortSwap (contractFinalPair P).1 (Sum.inr true))=
        contractionPortSwap (contractFinalPair P).1 (Sum.inr false)
      rw [contractFinalPair_swap_second,contractFinalPair_swap_first]
      exact P.property.1 _

/-- The lifted remainder is itself a P-invariant subset of original slots. -/
theorem contractFinalPair_portLift_mate_mem_range (P : PlainMatching (A ⊕ Bool)) (z : A) :
    ∃ w : A,P.val (contractionPortLift (contractFinalPair P).1 z)=
      contractionPortLift (contractFinalPair P).1 w :=
  ⟨(contractFinalPair P).2.val z,contractFinalPair_portLift_mate P z⟩

end EllipsoidFitting.Graph.InitialRootedWick.RootSkeleton

end

/-! ## `sparse_circle_pruning` -/

section

/-! # Exact sparse physical-circle surgery and one-address fibers

Only the prescribed physical circle pairs are contracted. The record uses
successive modified-matching partners, never simultaneous raw mate lookups.
For a fixed contracted remainder this gives one full-slot address per cut.
Circle surgery need not preserve sample classes of the remaining matching;
no normal-row decoder or global critical count is inferred here.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport OriginalEstimatesProof
open RootSkeleton

abbrev RetainedCircleSlots {K : ℕ} (τ : Fin K → FramedShape)
    (D : Finset (TraceCircleIndex τ)) :=
  Σ c : {c : TraceCircleIndex τ // c∉D},PhysicalCircleSlots τ c.val

noncomputable def physicalCircleBool {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (c : TraceCircleIndex τ) :
    PhysicalCircleSlots τ c ≃ Bool :=
  Fintype.equivOfCardEq (by rw [physicalCircleSlots_card τ hshape c];decide)

noncomputable def splitPhysicalCircleSlots {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (D : Finset (TraceCircleIndex τ)) :
    (Σ c,PhysicalCircleSlots τ c) ≃ RetainedCircleSlots τ D ⊕ (D × Bool) where
  toFun z := if hc : z.1∈D then
    Sum.inr (⟨z.1,hc⟩,physicalCircleBool τ hshape z.1 z.2)
    else Sum.inl ⟨⟨z.1,hc⟩,z.2⟩
  invFun z := match z with
    | Sum.inl ⟨c,x⟩ => ⟨c.val,x⟩
    | Sum.inr (c,b) => ⟨c.val,(physicalCircleBool τ hshape c.val).symm b⟩
  left_inv z := by
    rcases z with ⟨c,x⟩
    by_cases hc : c∈D
    · simp only [dite_eq_left hc,Equiv.symm_apply_apply]
    · simp only [dite_eq_right hc]
  right_inv z := by
    cases z with
    | inl z =>
      rcases z with ⟨⟨c,hc⟩,x⟩
      simp only [dite_eq_right hc]
    | inr z =>
      rcases z with ⟨⟨c,hc⟩,b⟩
      simp only [dite_eq_left hc,Equiv.apply_symm_apply]

noncomputable def sparseCircleOrder {K : ℕ} {τ : Fin K → FramedShape}
    (D : Finset (TraceCircleIndex τ)) : D ≃ Fin D.card :=
  (Fintype.equivFin D).trans (finCongr (Fintype.card_coe D))

/-- Literal retained slots stay exposed; only the actual two-slot circle
fibers indexed by D become the ordered fixed pairs of pruning. -/
noncomputable def sparseCircleCoordinates {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (D : Finset (TraceCircleIndex τ)) :
    FullSlots τ ≃ IteratedSlots (RetainedCircleSlots τ D) D.card :=
  (fullPhysicalSlotEquiv τ).symm.trans
    ((splitPhysicalCircleSlots τ hshape D).trans
      ((Equiv.sumCongr (Equiv.refl (RetainedCircleSlots τ D))
        (Equiv.prodCongr (sparseCircleOrder D) (Equiv.refl Bool))).trans
        (iteratedSlotsEquiv (RetainedCircleSlots τ D) D.card).symm))

theorem sparseCircleCoordinates_retained {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (D : Finset (TraceCircleIndex τ))
    (c : {c : TraceCircleIndex τ // c∉D}) (x : PhysicalCircleSlots τ c.val) :
    iteratedSlotsEquiv (RetainedCircleSlots τ D) D.card
      (sparseCircleCoordinates τ hshape D (physicalSlot τ c.val x))=Sum.inl ⟨c,x⟩ := by
  simp only [sparseCircleCoordinates,Equiv.trans_apply,Equiv.apply_symm_apply]
  change (Equiv.sumCongr (Equiv.refl (RetainedCircleSlots τ D))
    (Equiv.prodCongr (sparseCircleOrder D) (Equiv.refl Bool)))
      (splitPhysicalCircleSlots τ hshape D
        ((fullPhysicalSlotEquiv τ).symm (fullPhysicalSlotEquiv τ ⟨c.val,x⟩)))=_
  rw [Equiv.symm_apply_apply]
  simp only [splitPhysicalCircleSlots,dite_eq_right c.property,Equiv.sumCongr_apply,
    Equiv.coe_fn_mk,Sum.map_inl,Equiv.refl_apply]

theorem sparseCircleCoordinates_cut {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (D : Finset (TraceCircleIndex τ))
    (c : D) (x : PhysicalCircleSlots τ c.val) :
    iteratedSlotsEquiv (RetainedCircleSlots τ D) D.card
      (sparseCircleCoordinates τ hshape D (physicalSlot τ c.val x))=
      Sum.inr (sparseCircleOrder D c,physicalCircleBool τ hshape c.val x) := by
  simp only [sparseCircleCoordinates,Equiv.trans_apply,Equiv.apply_symm_apply]
  change (Equiv.sumCongr (Equiv.refl (RetainedCircleSlots τ D))
    (Equiv.prodCongr (sparseCircleOrder D) (Equiv.refl Bool)))
      (splitPhysicalCircleSlots τ hshape D
        ((fullPhysicalSlotEquiv τ).symm (fullPhysicalSlotEquiv τ ⟨c.val,x⟩)))=_
  rw [Equiv.symm_apply_apply]
  simp only [splitPhysicalCircleSlots,dite_eq_left c.property,Equiv.sumCongr_apply,
    Equiv.coe_fn_mk,Sum.map_inr,Equiv.prodCongr_apply,Prod.map_apply,Equiv.refl_apply]

noncomputable def sparseCirclePruningRecord {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (D : Finset (TraceCircleIndex τ))
    (W : Wick.Pairing (fun z : FullSlots τ => z.1)) :
    PruningRecord (RetainedCircleSlots τ D) D.card :=
  pruneRecord _ _ (plainMatchingEquiv (sparseCircleCoordinates τ hshape D) (forgetColors W))

theorem restore_sparseCirclePruningRecord {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (D : Finset (TraceCircleIndex τ))
    (W : Wick.Pairing (fun z : FullSlots τ => z.1)) :
    restoreRecord _ _ (sparseCirclePruningRecord τ hshape D W)=
      plainMatchingEquiv (sparseCircleCoordinates τ hshape D) (forgetColors W) :=
  restore_pruneRecord _ _ _

theorem sparseCirclePruningRecord_injective {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (D : Finset (TraceCircleIndex τ)) :
    Function.Injective (sparseCirclePruningRecord τ hshape D) := by
  intro W V h
  apply forgetColors_injective
  apply (plainMatchingEquiv (sparseCircleCoordinates τ hshape D)).injective
  exact pruneRecord_injective _ _ h

noncomputable def sparseCircleRemainder {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (D : Finset (TraceCircleIndex τ))
    (W : Wick.Pairing (fun z : FullSlots τ => z.1)) : PlainMatching (RetainedCircleSlots τ D) :=
  prunedRootMatching _ _ (plainMatchingEquiv (sparseCircleCoordinates τ hshape D) (forgetColors W))

abbrev SparseCircleFiber {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (D : Finset (TraceCircleIndex τ))
    (Q : PlainMatching (RetainedCircleSlots τ D)) :=
  {W : Wick.Pairing (fun z : FullSlots τ => z.1) // sparseCircleRemainder τ hshape D W=Q}

/-- Actual original colored pairings over one exact contracted remainder
cost one full-slot address per physical circle cut. -/
theorem sparseCircleRemainder_fiber_card_le {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (D : Finset (TraceCircleIndex τ))
    (Q : PlainMatching (RetainedCircleSlots τ D)) :
    Nat.card (SparseCircleFiber τ hshape D Q)≤ Nat.card (FullSlots τ)^D.card := by
  let E := sparseCircleCoordinates τ hshape D
  let F : SparseCircleFiber τ hshape D Q → PruningFiber (RetainedCircleSlots τ D) D.card Q :=
    fun W => ⟨plainMatchingEquiv E (forgetColors W.val),W.property⟩
  have hF : Function.Injective F := by
    intro W V h
    apply Subtype.ext
    apply forgetColors_injective
    apply (plainMatchingEquiv E).injective
    exact congrArg Subtype.val h
  have hc : Nat.card (IteratedSlots (RetainedCircleSlots τ D) D.card)≤ Nat.card (FullSlots τ) :=
    (Nat.card_congr E).symm.le
  exact (Nat.card_le_card_of_injective F hF).trans
    (prunedRootMatching_fiber_card_le_cap _ _ Q _ hc)

/-- Specialize to the actual J+L physical support. The positive cap is
explicit; no normal-row property of the contracted remainder is asserted. -/
theorem exceptionalCircleRemainder_fiber_card_le {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (Q : PlainMatching (RetainedCircleSlots τ (exceptionalPhysicalCircles p)))
    (N : ℕ) (hN : Nat.card (FullSlots τ)≤ N) (hpos : 1≤ N) :
    Nat.card (SparseCircleFiber τ hshape (exceptionalPhysicalCircles p) Q)≤
      N^((∑ b : Fin K,(middleCircleClasses p b).card)+(∑ b : Fin K,circleLoss p b)) := by
  apply (sparseCircleRemainder_fiber_card_le τ hshape _ Q).trans
  exact (Nat.pow_le_pow_left hN _).trans
    (pow_le_pow_right' hpos (exceptionalPhysicalCircles_card_le p))

end EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace

end
