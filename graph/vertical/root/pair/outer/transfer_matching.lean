import graph.vertical.root.pair.free.loop_identification
import graph.vertical.root.pair.source.circle_degree_two
import graph.vertical.root.pair.generated.label_equiv
import graph.vertical.initial.pruning.port

/-!
# Transfer matching

This module collects the following parts, each in its own section:

- `gram_slots`: Literal outer endpoints and two-slot Gram-circle charts
- `circle_coordinates`: Exact original mixed-slot coordinates for outer transfer
- `transfer_matching`: Actual outer transfer from original mixed Wick slots
-/

/-! ## `gram_slots` -/

section

/-! # Literal outer endpoints and two-slot Gram-circle charts

Outer ports retain their original H₁ factors, before trace folding. Each
has exactly one Gaussian slot; every Gram circle has exactly its original
left and right Gaussian slots. No matching or terminal structure enters
these physical coordinate charts.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite
variable {B : Type*}

abbrev CircleSlotFiber (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (c : PhysicalCircle τ l) :=
  {z : GlobalSlots (productDegree τ k l) // factorCircle τ l z.1=c}

def outerSlot (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (b : B) (s : Fin 2) : GlobalSlots (productDegree τ k l) :=
  Fin.cases ⟨⟨b,Sum.inl (Sum.inr 0)⟩,⟨0,by change 0<1;omega⟩⟩
    (fun _ => ⟨⟨b,Sum.inl (Sum.inr 1)⟩,⟨0,by change 0<1;omega⟩⟩) s

 theorem outerSlot_circle (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (b : B) (s : Fin 2) :
    factorCircle τ l (outerSlot τ k l b s).1=Sum.inr (Sum.inl (b,s)) := by
  fin_cases s <;> rfl

 theorem outerSlot_row (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (b : B) (s : Fin 2) :
    factorRow τ l (outerSlot τ k l b s).1=Sum.inr ⟨b,0⟩ := by
  fin_cases s <;> rfl

 theorem outerPhysicalCircle_slot_unique (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (b : B) (s : Fin 2) (z : GlobalSlots (productDegree τ k l))
    (hz : factorCircle τ l z.1=Sum.inr (Sum.inl (b,s))) : z=outerSlot τ k l b s := by
  have hb:=congrArg (physicalCircleCopy τ l) hz
  rw [physicalCircleCopy_factorCircle] at hb
  rcases z with ⟨⟨c,f⟩,a⟩
  change c=b at hb
  subst c
  cases f with
  | inl f =>
    cases f with
    | inl x => change (Sum.inl _ : PhysicalCircle τ l)=Sum.inr _ at hz;cases hz
    | inr v =>
      fin_cases v <;> fin_cases s <;> simp [factorCircle] at hz
      all_goals
        have ha : a=⟨0,by change 0<1;omega⟩ := by
          apply Fin.ext
          have h:=a.isLt
          change a.val<1 at h
          change a.val=0
          omega
        subst a
        rfl
  | inr x =>
    change (Sum.inr (Sum.inr _) : PhysicalCircle τ l)=Sum.inr (Sum.inl _) at hz
    cases hz

 theorem outerSlot_injective (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) :
    Function.Injective (fun x : B×Fin 2 => outerSlot τ k l x.1 x.2) := by
  intro x y h
  have hh:=congrArg (fun z : GlobalSlots (productDegree τ k l) => factorCircle τ l z.1) h
  rw [outerSlot_circle,outerSlot_circle] at hh
  exact Sum.inl.inj (Sum.inr.inj hh)

noncomputable def outerCircleSlotEquiv (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (b : B) (s : Fin 2) : CircleSlotFiber τ k l (Sum.inr (Sum.inl (b,s))) ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨outerSlot τ k l b s,outerSlot_circle τ k l b s⟩
  left_inv z := Subtype.ext (outerPhysicalCircle_slot_unique τ k l b s z.val z.property).symm
  right_inv u := by cases u;rfl

 theorem outerCircleSlotFiber_card (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (b : B) (s : Fin 2) : Nat.card (CircleSlotFiber τ k l (Sum.inr (Sum.inl (b,s))))=1 := by
  rw [Nat.card_congr (outerCircleSlotEquiv τ k l b s)]
  exact Nat.card_unique

noncomputable def gramCircleSlotEquiv (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (b : B) (e : Fin (l b)) (u : Fin 2) :
    CircleSlotFiber τ k l (Sum.inr (Sum.inr ⟨b,e,u⟩)) ≃ Bool where
  toFun z := if z.val=freeOutgoingSlot τ k l b e u then false else true
  invFun t := if t then ⟨gramEdgeRightSlot τ k l b e u,gramEdgeRightSlot_circle τ k l b e u⟩
    else ⟨freeOutgoingSlot τ k l b e u,freeOutgoingSlot_circle τ k l b e u⟩
  left_inv z := by
    rcases gramPhysicalCircle_slots τ k l b e u z.val z.property with h|h
    · have hz : z=⟨freeOutgoingSlot τ k l b e u,freeOutgoingSlot_circle τ k l b e u⟩ := Subtype.ext h
      subst z
      simp
    · have hz : z=⟨gramEdgeRightSlot τ k l b e u,gramEdgeRightSlot_circle τ k l b e u⟩ := Subtype.ext h
      subst z
      simp only [gramEdgeRightSlot_ne_left,ite_false,ite_true]
  right_inv t := by
    cases t
    · simp
    · simp only [ite_true,gramEdgeRightSlot_ne_left,ite_false]

 theorem gramCircleSlotFiber_card (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (b : B) (e : Fin (l b)) (u : Fin 2) :
    Nat.card (CircleSlotFiber τ k l (Sum.inr (Sum.inr ⟨b,e,u⟩)))=2 := by
  rw [Nat.card_congr (gramCircleSlotEquiv τ k l b e u),Nat.card_eq_fintype_card,Fintype.card_bool]

 theorem outerSlot_coordinate {d m : ℕ} (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (S : ∀b,Fin ((τ b).squares+1)↪Fin m) (C : ∀b,Fin ((τ b).interior+4)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d) (i j : B→ Fin d)
    (b : B) (s : Fin 2) :
    productCoordinate τ l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b))
      (outerSlot τ k l b s).1=(A b 0,if s=0 then i b else j b) := by
  fin_cases s <;> rfl

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `circle_coordinates` -/

section

/-! # Exact original mixed-slot coordinates for outer transfer

Ghost source circles have no slots. Each active original source or Gram
circle contributes its actual two Gaussian slots; each literal outer
factor contributes one. These coordinates are constructed from original
factor colors and slot fibers, independently of the Wick matching.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite HorizontalSpaceSupport
variable {B : Type*} [Fintype B]
namespace OuterTransfer

abbrev InternalCircle (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) :=
  (Σb : B,{c : Fin ((τ b).interior+4) // ¬sourceCircleGhost (τ b) (k b) c}) ⊕ GramCircles l

omit [Fintype B] in
def internalPhysicalCircle (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) :
    InternalCircle τ k l→ PhysicalCircle τ l
  | Sum.inl ⟨b,c⟩ => Sum.inl ⟨b,c.val⟩
  | Sum.inr c => Sum.inr (Sum.inr c)

 omit [Fintype B] in
 theorem internalPhysicalCircle_injective (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) :
    Function.Injective (internalPhysicalCircle τ k l) := by
  intro x y h
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      rcases x with ⟨b,c⟩
      rcases y with ⟨a,d⟩
      have hb:=congrArg Sigma.fst (Sum.inl.inj h)
      change b=a at hb
      subst a
      have hc:=eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).2
      exact congrArg Sum.inl (congrArg (Sigma.mk b) (Subtype.ext hc))
    | inr y => cases h
  | inr x =>
    cases y with
    | inl y => cases h
    | inr y => exact congrArg Sum.inr (Sum.inr.inj (Sum.inr.inj h))

 omit [Fintype B] in
 theorem internalPhysicalCircle_ne_outer (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (c : InternalCircle τ k l) (b : B) (s : Fin 2) :
    internalPhysicalCircle τ k l c≠Sum.inr (Sum.inl (b,s)) := by
  cases c <;> intro h <;> cases h

noncomputable def internalCircleBool (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hτ : ∀b,ProperHorizontalShape (τ b)) (c : InternalCircle τ k l) :
    CircleSlotFiber τ k l (internalPhysicalCircle τ k l c) ≃ Bool := by
  cases c with
  | inl c =>
    rcases c with ⟨b,c⟩
    apply Fintype.equivOfCardEq
    change Fintype.card (CircleSlotFiber τ k l (Sum.inl ⟨b,c.val⟩))=Fintype.card Bool
    rw [←Nat.card_eq_fintype_card,sourceCircleSlots_card_two τ k l b (hτ b) c.val c.property]
    decide
  | inr c => exact gramCircleSlotEquiv τ k l c.1 c.2.1 c.2.2

noncomputable def placePort (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hτ : ∀b,ProperHorizontalShape (τ b)) :
    (B×Fin 2) ⊕ (InternalCircle τ k l×Bool) → GlobalSlots (productDegree τ k l)
  | Sum.inl x => outerSlot τ k l x.1 x.2
  | Sum.inr x => ((internalCircleBool τ k l hτ x.1).symm x.2).val

 theorem placePort_outer (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hτ : ∀b,ProperHorizontalShape (τ b)) (x : B×Fin 2) :
    placePort τ k l hτ (Sum.inl x)=outerSlot τ k l x.1 x.2 := rfl

 theorem placePort_internal_circle (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hτ : ∀b,ProperHorizontalShape (τ b)) (c : InternalCircle τ k l) (t : Bool) :
    factorCircle τ l (placePort τ k l hτ (Sum.inr (c,t))).1=internalPhysicalCircle τ k l c :=
  ((internalCircleBool τ k l hτ c).symm t).property

 theorem placePort_injective (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hτ : ∀b,ProperHorizontalShape (τ b)) : Function.Injective (placePort τ k l hτ) := by
  intro x y h
  have hc:=congrArg (fun z : GlobalSlots (productDegree τ k l) => factorCircle τ l z.1) h
  cases x with
  | inl x =>
    cases y with
    | inl y => exact congrArg Sum.inl (outerSlot_injective τ k l h)
    | inr y =>
      rw [placePort_outer,outerSlot_circle,placePort_internal_circle] at hc
      exact False.elim (internalPhysicalCircle_ne_outer τ k l y.1 x.1 x.2 hc.symm)
  | inr x =>
    cases y with
    | inl y =>
      rw [placePort_internal_circle,placePort_outer,outerSlot_circle] at hc
      exact False.elim (internalPhysicalCircle_ne_outer τ k l x.1 y.1 y.2 hc)
    | inr y =>
      rcases x with ⟨c,t⟩
      rcases y with ⟨d,u⟩
      rw [placePort_internal_circle,placePort_internal_circle] at hc
      have hd:=internalPhysicalCircle_injective τ k l hc
      subst d
      have hh : (internalCircleBool τ k l hτ c).symm t=(internalCircleBool τ k l hτ c).symm u := Subtype.ext h
      have ht:=(internalCircleBool τ k l hτ c).symm.injective hh
      subst u
      rfl

 theorem placePort_surjective (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hτ : ∀b,ProperHorizontalShape (τ b)) : Function.Surjective (placePort τ k l hτ) := by
  intro z
  cases hc : factorCircle τ l z.1 with
  | inl c =>
    rcases c with ⟨b,c⟩
    have ha : ¬sourceCircleGhost (τ b) (k b) c := by
      intro hg
      exact sourceCircleGhost_has_no_original_slot τ k l b c hg z hc
    let C : InternalCircle τ k l:=Sum.inl ⟨b,⟨c,ha⟩⟩
    let Z : CircleSlotFiber τ k l (internalPhysicalCircle τ k l C):=⟨z,hc⟩
    refine ⟨Sum.inr (C,internalCircleBool τ k l hτ C Z),?_⟩
    change ((internalCircleBool τ k l hτ C).symm (internalCircleBool τ k l hτ C Z)).val=z
    rw [Equiv.symm_apply_apply]
  | inr c =>
    cases c with
    | inl c =>
      exact ⟨Sum.inl c,(outerPhysicalCircle_slot_unique τ k l c.1 c.2 z hc).symm⟩
    | inr c =>
      let C : InternalCircle τ k l:=Sum.inr c
      let Z : CircleSlotFiber τ k l (internalPhysicalCircle τ k l C):=⟨z,hc⟩
      refine ⟨Sum.inr (C,internalCircleBool τ k l hτ C Z),?_⟩
      change ((internalCircleBool τ k l hτ C).symm (internalCircleBool τ k l hτ C Z)).val=z
      rw [Equiv.symm_apply_apply]

noncomputable def fullCirclePairCoordinates (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hτ : ∀b,ProperHorizontalShape (τ b)) :
    GlobalSlots (productDegree τ k l) ≃ (B×Fin 2) ⊕ (InternalCircle τ k l×Bool) :=
  (Equiv.ofBijective (placePort τ k l hτ)
    ⟨placePort_injective τ k l hτ,placePort_surjective τ k l hτ⟩).symm

 theorem fullCirclePairCoordinates_symm_outer (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hτ : ∀b,ProperHorizontalShape (τ b)) (x : B×Fin 2) :
    (fullCirclePairCoordinates τ k l hτ).symm (Sum.inl x)=outerSlot τ k l x.1 x.2 := rfl

 theorem fullCirclePairCoordinates_outer (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hτ : ∀b,ProperHorizontalShape (τ b)) (x : B×Fin 2) :
    fullCirclePairCoordinates τ k l hτ (outerSlot τ k l x.1 x.2)=Sum.inl x :=
  (fullCirclePairCoordinates τ k l hτ).apply_symm_apply (Sum.inl x)

 theorem fullCirclePairCoordinates_symm_internal (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hτ : ∀b,ProperHorizontalShape (τ b)) (c : InternalCircle τ k l) (t : Bool) :
    factorCircle τ l ((fullCirclePairCoordinates τ k l hτ).symm (Sum.inr (c,t))).1=
      internalPhysicalCircle τ k l c := placePort_internal_circle τ k l hτ c t

end OuterTransfer
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `transfer_matching` -/

section

/-! # Actual outer transfer from original mixed Wick slots

Every internal physical circle is suppressed by the literal two-slot swap.
The resulting outer matching and successive partner record are computed
from the original Wick pairing. Circle labels survive, while no unchanged
physical-row assertion is made.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite HorizontalSpaceSupport InitialRootedWick.RootSkeleton
namespace OuterTransfer
variable {B : Type} [Fintype B]

noncomputable def internalCircleOrder (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) :
    InternalCircle τ k l ≃ Fin (Fintype.card (InternalCircle τ k l)) := Fintype.equivFin _

noncomputable def circleIteratedCoordinates (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hτ : ∀b,ProperHorizontalShape (τ b)) :
    GlobalSlots (productDegree τ k l) ≃
      IteratedSlots (B×Fin 2) (Fintype.card (InternalCircle τ k l)) :=
  (fullCirclePairCoordinates τ k l hτ).trans
    ((Equiv.sumCongr (Equiv.refl (B×Fin 2))
      (Equiv.prodCongr (internalCircleOrder τ k l) (Equiv.refl Bool))).trans
      (iteratedSlotsEquiv (B×Fin 2) (Fintype.card (InternalCircle τ k l))).symm)

noncomputable def iteratedPhysicalCircle (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (z : IteratedSlots (B×Fin 2) (Fintype.card (InternalCircle τ k l))) : PhysicalCircle τ l :=
  Sum.elim (fun x : B×Fin 2 => Sum.inr (Sum.inl x))
    (fun x : Fin (Fintype.card (InternalCircle τ k l))×Bool =>
      internalPhysicalCircle τ k l ((internalCircleOrder τ k l).symm x.1))
    (iteratedSlotsEquiv (B×Fin 2) (Fintype.card (InternalCircle τ k l)) z)

 theorem iteratedPhysicalCircle_fullCoordinates (τ : B→ FramedShape) (k : B→ Fin 3)
    (l : B→ℕ) (hτ : ∀b,ProperHorizontalShape (τ b))
    (z : GlobalSlots (productDegree τ k l)) :
    iteratedPhysicalCircle τ k l (circleIteratedCoordinates τ k l hτ z)=factorCircle τ l z.1 := by
  obtain ⟨w,rfl⟩ := (fullCirclePairCoordinates τ k l hτ).symm.surjective z
  cases w with
  | inl x =>
    simp only [iteratedPhysicalCircle,circleIteratedCoordinates,Equiv.trans_apply,
      Equiv.apply_symm_apply,Equiv.sumCongr_apply,Sum.map_inl,Equiv.refl_apply,Sum.elim_inl,
      fullCirclePairCoordinates_symm_outer,fullCirclePairCoordinates_outer,outerSlot_circle]
  | inr x =>
    rcases x with ⟨c,t⟩
    simp only [iteratedPhysicalCircle,circleIteratedCoordinates,Equiv.trans_apply,
      Equiv.apply_symm_apply,Equiv.sumCongr_apply,Sum.map_inr,Equiv.prodCongr_apply,
      Prod.map_apply,Equiv.refl_apply,Sum.elim_inr,Equiv.symm_apply_apply,
      fullCirclePairCoordinates_symm_internal]

 theorem circleIteratedCoordinates_outer (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hτ : ∀b,ProperHorizontalShape (τ b)) (r : B×Fin 2) :
    circleIteratedCoordinates τ k l hτ (outerSlot τ k l r.1 r.2)=
      rootInclusion (B×Fin 2) (Fintype.card (InternalCircle τ k l)) r := by
  apply (iteratedSlotsEquiv (B×Fin 2) _).injective
  simp only [circleIteratedCoordinates,Equiv.trans_apply,Equiv.apply_symm_apply,
    fullCirclePairCoordinates_outer,Equiv.sumCongr_apply,Sum.map_inl,Equiv.refl_apply,
    iteratedSlotsEquiv_rootInclusion]

noncomputable def normalizedMatching (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hτ : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ k l) :
    PlainMatching (IteratedSlots (B×Fin 2) (Fintype.card (InternalCircle τ k l))) :=
  plainMatchingEquiv (circleIteratedCoordinates τ k l hτ) (forgetColors P)

noncomputable def actualOuterMatching (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hτ : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ k l) : PlainMatching (B×Fin 2) :=
  prunedRootMatching (B×Fin 2) (Fintype.card (InternalCircle τ k l))
    (normalizedMatching τ k l hτ P)

noncomputable def actualOuterPartners (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hτ : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ k l) :
    PruningPartners (B×Fin 2) (Fintype.card (InternalCircle τ k l)) :=
  pruningPartners (B×Fin 2) (Fintype.card (InternalCircle τ k l))
    (normalizedMatching τ k l hτ P)

noncomputable def iteratedCircleClass (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ k l)
    (z : IteratedSlots (B×Fin 2) (Fintype.card (InternalCircle τ k l))) :
    Quotient (generatedCircleSetoid τ k l next P) :=
  Quotient.mk _ (iteratedPhysicalCircle τ k l z)

 theorem iteratedCircleClass_fullCoordinates (τ : B→ FramedShape) (k : B→ Fin 3)
    (l : B→ℕ) (hτ : ∀b,ProperHorizontalShape (τ b)) (next : B→ B) (P : RawPairing τ k l)
    (z : GlobalSlots (productDegree τ k l)) :
    iteratedCircleClass τ k l next P (circleIteratedCoordinates τ k l hτ z)=
      Quotient.mk _ (factorCircle τ l z.1) :=
  congrArg (Quotient.mk _) (iteratedPhysicalCircle_fullCoordinates τ k l hτ z)

 theorem iteratedCircleClass_fixedPairConstant (τ : B→ FramedShape) (k : B→ Fin 3)
    (l : B→ℕ) (next : B→ B) (P : RawPairing τ k l) :
    FixedPairConstant (B×Fin 2) (Fintype.card (InternalCircle τ k l))
      (iteratedCircleClass τ k l next P) := by
  have hf : iteratedCircleClass τ k l next P=
      (fun z => Sum.elim
        (fun r : B×Fin 2 => Quotient.mk (generatedCircleSetoid τ k l next P) (Sum.inr (Sum.inl r)))
        (fun a : Fin (Fintype.card (InternalCircle τ k l))×Bool =>
          Quotient.mk _ (internalPhysicalCircle τ k l ((internalCircleOrder τ k l).symm a.1)))
        (iteratedSlotsEquiv (B×Fin 2) (Fintype.card (InternalCircle τ k l)) z)) := by
    funext z
    unfold iteratedCircleClass iteratedPhysicalCircle
    cases iteratedSlotsEquiv (B×Fin 2) (Fintype.card (InternalCircle τ k l)) z <;> rfl
  rw [hf]
  exact fixedPairConstant_coordinateLabel (B×Fin 2)
    (fun r => Quotient.mk (generatedCircleSetoid τ k l next P) (Sum.inr (Sum.inl r))) _
    (fun i => Quotient.mk _ (internalPhysicalCircle τ k l ((internalCircleOrder τ k l).symm i)))

 theorem normalizedMatching_preserves_circleClass (τ : B→ FramedShape) (k : B→ Fin 3)
    (l : B→ℕ) (hτ : ∀b,ProperHorizontalShape (τ b)) (next : B→ B) (P : RawPairing τ k l)
    (z : IteratedSlots (B×Fin 2) (Fintype.card (InternalCircle τ k l))) :
    iteratedCircleClass τ k l next P ((normalizedMatching τ k l hτ P).val z)=
      iteratedCircleClass τ k l next P z := by
  obtain ⟨a,rfl⟩ := (circleIteratedCoordinates τ k l hτ).surjective z
  rw [show (normalizedMatching τ k l hτ P).val (circleIteratedCoordinates τ k l hτ a)=
      circleIteratedCoordinates τ k l hτ (P.val a) from plainMatchingEquiv_apply _ _ a]
  rw [iteratedCircleClass_fullCoordinates,iteratedCircleClass_fullCoordinates]
  exact Quotient.sound (generatedCircleSetoid_mate τ k l next P a)

 theorem actualOuterMatching_preserves_circleClass (τ : B→ FramedShape) (k : B→ Fin 3)
    (l : B→ℕ) (hτ : ∀b,ProperHorizontalShape (τ b)) (next : B→ B) (P : RawPairing τ k l)
    (r : B×Fin 2) :
    Quotient.mk (generatedCircleSetoid τ k l next P)
        (Sum.inr (Sum.inl ((actualOuterMatching τ k l hτ P).val r)))=
      Quotient.mk _ (Sum.inr (Sum.inl r)) := by
  have h:=prunedRootMatching_preserves_label (B×Fin 2) _
    (normalizedMatching τ k l hτ P) (iteratedCircleClass τ k l next P)
    (normalizedMatching_preserves_circleClass τ k l hτ next P)
    (iteratedCircleClass_fixedPairConstant τ k l next P) r
  simpa only [iteratedCircleClass,iteratedPhysicalCircle,iteratedSlotsEquiv_rootInclusion,
    Sum.elim_inl,actualOuterMatching] using h

noncomputable def liftedOuterSlot (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hτ : ∀b,ProperHorizontalShape (τ b))
    (t : PruningPartners (B×Fin 2) (Fintype.card (InternalCircle τ k l)))
    (r : B×Fin 2) : GlobalSlots (productDegree τ k l) :=
  (circleIteratedCoordinates τ k l hτ).symm
    (pruningPortRelabel (B×Fin 2) _ t (rootInclusion (B×Fin 2) _ r))

 theorem actualOuterMatching_lifted_mate (τ : B→ FramedShape) (k : B→ Fin 3)
    (l : B→ℕ) (hτ : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ k l)
    (r : B×Fin 2) :
    P.val (liftedOuterSlot τ k l hτ (actualOuterPartners τ k l hτ P) r)=
      liftedOuterSlot τ k l hτ (actualOuterPartners τ k l hτ P)
        ((actualOuterMatching τ k l hτ P).val r) := by
  let E:=circleIteratedCoordinates τ k l hτ
  have hm (z) : P.val (E.symm z)=E.symm ((normalizedMatching τ k l hτ P).val z) := by
    change P.val (E.symm z)=E.symm (E (P.val (E.symm z)))
    rw [Equiv.symm_apply_apply]
  unfold liftedOuterSlot actualOuterPartners actualOuterMatching
  rw [hm,lifted_root_mate]

 theorem actualOuterMatching_copy_ne (τ : B→ FramedShape) (k : B→ Fin 3)
    (l : B→ℕ) (hτ : ∀b,ProperHorizontalShape (τ b)) (next : B→ B) (P : RawPairing τ k l)
    {d m : ℕ} (X : GeneratedClassLabels τ k l next P d m) (r : B×Fin 2) :
    ((actualOuterMatching τ k l hτ P).val r).1≠r.1 := by
  intro hb
  have hc:=congrArg X.circle (actualOuterMatching_preserves_circleClass τ k l hτ next P r)
  have hn:=((actualOuterMatching τ k l hτ P).property.2 r)
  rcases r with ⟨b,s⟩
  rcases hy : (actualOuterMatching τ k l hτ P).val (b,s) with ⟨c,t⟩
  rw [hy] at hb
  change c=b at hb
  subst c
  rw [hy] at hc hn
  fin_cases s <;> fin_cases t
  · exact hn rfl
  · exact X.outer_distinct b hc.symm
  · exact X.outer_distinct b hc
  · exact hn rfl

end OuterTransfer
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
