import graph.vertical.initial.alternating_cycle_geometry

/-!
# Row slot coordinates

This module collects the following parts, each in its own section:

- `slot_coordinates`: Literal full-root and fixed old-pair coordinates
- `row_slot_coordinates`: Fixed four-slot coordinates for every physical old or full root row
-/

/-! ## `slot_coordinates` -/

section

/-! # Literal full-root and fixed old-pair coordinates

The four positive root factors retain their original copy and factor
indices. Each old row is normalized with the SAME fixed four-slot map used
by source-row transport. The final Boolean is precisely its fixed Q pair.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.RootSkeleton
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport

abbrev RootSlots (K : ℕ) := Fin K × Fin 4
abbrev OldPairIndex {K : ℕ} (τ : Fin K → FramedShape) := OldRow τ × Bool

/-- The unique ordinal of an original first-Hermite root factor. -/
def fullRootSlot {K : ℕ} (τ : Fin K → FramedShape) (b : Fin K) (u : Fin 4) :
    FullSlots τ :=
  rootSlot τ (fun _ => 0) b u ⟨0,by simp [extraDegree]⟩

noncomputable def fullSlotFourCoordinates {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) :
    FullSlots τ ≃ RootSlots K ⊕ (OldRow τ × FourSlot.Slot) where
  toFun z := match z with
    | ⟨⟨b,Sum.inl (q,e)⟩,r⟩ =>
      Sum.inr (⟨b,q⟩,sourceRowCoordinates (τ b) (hshape b) q ⟨e,r⟩)
    | ⟨⟨b,Sum.inr u⟩,_r⟩ => Sum.inl (b,u)
  invFun z := match z with
    | Sum.inl (b,u) => fullRootSlot τ b u
    | Sum.inr (⟨b,q⟩,s) =>
      sourceRowSlot τ (fun _ => 0) b q ((sourceRowCoordinates (τ b) (hshape b) q).symm s)
  left_inv z := by
    rcases z with ⟨⟨b,f⟩,r⟩
    cases f with
    | inl x =>
      rcases x with ⟨q,e⟩
      change sourceRowSlot τ (fun _ => 0) b q
        ((sourceRowCoordinates (τ b) (hshape b) q).symm
          (sourceRowCoordinates (τ b) (hshape b) q ⟨e,r⟩))=_
      rw [Equiv.symm_apply_apply]
      rfl
    | inr u =>
      change fullRootSlot τ b u=⟨⟨b,Sum.inr u⟩,r⟩
      unfold fullRootSlot rootSlot
      apply Sigma.ext (show (⟨b,Sum.inr u⟩ : CopyFactor τ)=⟨b,Sum.inr u⟩ from rfl)
      apply heq_of_eq
      apply Fin.ext
      have hr := r.isLt
      change r.val < 1 at hr
      change 0=r.val
      omega
  right_inv z := by
    rcases z with ⟨b,u⟩ | ⟨⟨b,q⟩,s⟩
    · rfl
    · exact congrArg (fun t : FourSlot.Slot =>
        (Sum.inr ((⟨b,q⟩ : OldRow τ),t) : RootSlots K ⊕ (OldRow τ × FourSlot.Slot)))
        ((sourceRowCoordinates (τ b) (hshape b) q).apply_symm_apply s)

@[simp] theorem fullSlotFourCoordinates_root {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (b : Fin K) (u : Fin 4) :
    fullSlotFourCoordinates τ hshape (fullRootSlot τ b u)=Sum.inl (b,u) := rfl

@[simp] theorem fullSlotFourCoordinates_source {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (b : Fin K) (q : Fin (τ b).squares)
    (x : VerticalRootPairGramWick.SourceRowSlots (τ b) q) :
    fullSlotFourCoordinates τ hshape (sourceRowSlot τ (fun _ => 0) b q x)=
      Sum.inr (⟨b,q⟩,sourceRowCoordinates (τ b) (hshape b) q x) := by
  cases x
  rfl

/-- The last Boolean is exactly the fixed old-row Q pairing. -/
noncomputable def fullSlotPairCoordinates {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) :
    FullSlots τ ≃ RootSlots K ⊕ (OldPairIndex τ × Bool) :=
  (fullSlotFourCoordinates τ hshape).trans
    (Equiv.sumCongr (Equiv.refl _) (Equiv.prodAssoc (OldRow τ) Bool Bool).symm)

@[simp] theorem fullSlotPairCoordinates_root {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (b : Fin K) (u : Fin 4) :
    fullSlotPairCoordinates τ hshape (fullRootSlot τ b u)=Sum.inl (b,u) := rfl

@[simp] theorem fullSlotPairCoordinates_source {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (b : Fin K) (q : Fin (τ b).squares)
    (x : VerticalRootPairGramWick.SourceRowSlots (τ b) q) :
    fullSlotPairCoordinates τ hshape (sourceRowSlot τ (fun _ => 0) b q x)=
      Sum.inr ((⟨b,q⟩,(sourceRowCoordinates (τ b) (hshape b) q x).1),
        (sourceRowCoordinates (τ b) (hshape b) q x).2) := by
  cases x
  rfl

theorem fullSlotPairCoordinates_Q {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (b : Fin K) (q : Fin (τ b).squares)
    (x : VerticalRootPairGramWick.SourceRowSlots (τ b) q) :
    fullSlotPairCoordinates τ hshape (oldRowQSlot τ hshape b q x)=
      Sum.inr ((⟨b,q⟩,(sourceRowCoordinates (τ b) (hshape b) q x).1),
        !(sourceRowCoordinates (τ b) (hshape b) q x).2) := by
  rw [oldRowQSlot,fullSlotPairCoordinates_source]
  simp only [oldRowMatching,oldRowSwap,Equiv.coe_fn_mk,Equiv.apply_symm_apply,
    FourSlot.mate]

/-- There are exactly two fixed Q pairs per physical old source row. -/
theorem oldPairIndex_card {K : ℕ} (τ : Fin K → FramedShape) :
    Fintype.card (OldPairIndex τ)=2*∑ b : Fin K,(τ b).squares := by
  simp only [OldPairIndex,Fintype.card_prod,Fintype.card_bool,OldRow,Fintype.card_sigma,
    Fintype.card_fin]
  omega

end EllipsoidFitting.Graph.InitialRootedWick.RootSkeleton

end

/-! ## `row_slot_coordinates` -/

section

/-! # Fixed four-slot coordinates for every physical old or full root row -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport RootSkeleton

noncomputable def fourSlotFinCoordinates : FourSlot.Slot ≃ Fin 4 :=
  Fintype.equivOfCardEq (by decide)

private noncomputable def rowCoordinateRegroup {K : ℕ} (τ : Fin K → FramedShape) :
    RootSlots K ⊕ (OldRow τ×FourSlot.Slot) ≃ RowOccurrence τ×Fin 4 where
  toFun z := match z with
    | Sum.inl (b,u) => (Sum.inr b,u)
    | Sum.inr (a,s) => (Sum.inl a,fourSlotFinCoordinates s)
  invFun z := match z with
    | (Sum.inr b,u) => Sum.inl (b,u)
    | (Sum.inl a,n) => Sum.inr (a,fourSlotFinCoordinates.symm n)
  left_inv z := by
    rcases z with ⟨b,u⟩ | ⟨a,s⟩
    · rfl
    · exact congrArg (fun s => (Sum.inr (a,s) : RootSlots K⊕(OldRow τ×FourSlot.Slot)))
        (fourSlotFinCoordinates.symm_apply_apply s)
  right_inv z := by
    rcases z with ⟨z,n⟩
    cases z with
    | inr b => rfl
    | inl a =>
      exact congrArg (fun n => (Sum.inl a,n)) (fourSlotFinCoordinates.apply_symm_apply n)

noncomputable def fullRowSlotCoordinates {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) :
    FullSlots τ ≃ RowOccurrence τ×Fin 4 :=
  (fullSlotFourCoordinates τ hshape).trans (rowCoordinateRegroup τ)

noncomputable def fullRowSlot {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (a : RowOccurrence τ) (n : Fin 4) :
    FullSlots τ := (fullRowSlotCoordinates τ hshape).symm (a,n)

theorem fullRowSlotCoordinates_row {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (z : FullSlots τ) :
    (fullRowSlotCoordinates τ hshape z).1=factorRow τ z.1 := by
  rcases z with ⟨⟨b,f⟩,r⟩
  cases f <;> rfl

@[simp] theorem fullRowSlot_row {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (a : RowOccurrence τ) (n : Fin 4) :
    factorRow τ (fullRowSlot τ hshape a n).1=a := by
  have hh := congrArg Prod.fst ((fullRowSlotCoordinates τ hshape).apply_symm_apply (a,n))
  rw [fullRowSlotCoordinates_row] at hh
  exact hh

@[simp] theorem fullRowSlotCoordinates_slot {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (a : RowOccurrence τ) (n : Fin 4) :
    fullRowSlotCoordinates τ hshape (fullRowSlot τ hshape a n)=(a,n) :=
  (fullRowSlotCoordinates τ hshape).apply_symm_apply (a,n)

@[simp] theorem fullRowSlot_coordinates {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (z : FullSlots τ) :
    fullRowSlot τ hshape (fullRowSlotCoordinates τ hshape z).1
      (fullRowSlotCoordinates τ hshape z).2=z :=
  (fullRowSlotCoordinates τ hshape).symm_apply_apply z

theorem fullRowSlot_injective {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (a : RowOccurrence τ) :
    Function.Injective (fullRowSlot τ hshape a) := by
  intro n m h
  exact (Prod.mk.inj ((fullRowSlotCoordinates τ hshape).symm.injective h)).2

end EllipsoidFitting.Graph.InitialRootedWick

end
