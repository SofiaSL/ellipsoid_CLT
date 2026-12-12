import graph.vertical.root.pair.physical_circle_matching
import graph.matching.fiber_uncut_row_label
import graph.vertical.root.pair.pretrace.deficit_decomposition
import graph.vertical.root.pair.pretrace.outer_pair_fibers

/-!
# Closed

This module collects the following parts, each in its own section:

- `circle_quotient`: The exact occupied-circle quotient of the actual jacket
- `circle_coarsening`: Closing the original outer pair is an exact boundary coarsening
- `outer_ledger`: Exact circle ledger of the original two-matching jacket
- `outer_components`: The actual jacket's outer classes are exactly computed copy components
-/

/-! ## `circle_quotient` -/

section

/-! # The exact occupied-circle quotient of the actual jacket

The Gaussian pairing and physical-circle pairing retain all original
slots. Their joint components are exactly the occupied closed-circle
classes; every absent class is one original isolated source ghost.
-/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite HorizontalSpaceSupport MatchingFiber MatchingEdges
variable {B : Type} [Fintype B]

noncomputable def rawSlotMatching (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (P : RawPairing τ k l) : ThreeMatching.Matching (GlobalSlots (productDegree τ k l)) :=
  ⟨P.val,⟨P.property.1,fun z h=>P.property.2 z (congrArg Sigma.fst h)⟩⟩

 theorem closedSlotCircle_eq_iff_matching (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hτ : ∀b,ProperHorizontalShape (τ b)) (x y : GlobalSlots (productDegree τ k l)) :
    closedSlotCircle τ k l x=closedSlotCircle τ k l y ↔
      (matchingSetoid (physicalCircleMatching τ k l hτ)).r x y := by
  have h := physicalCircleMate_spec τ k l hτ y
  constructor
  · exact h.2.2 x
  · rintro (rfl|he)
    · rfl
    · rw [he]
      exact h.1

abbrev SourceGhost (τ : B→ FramedShape) (k : B→ Fin 3) :=
  {c : SourceCircles τ // sourceCircleGhost (τ c.1) (k c.1) c.2}

noncomputable def ghostToEmptyClosedCircle (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (c : SourceGhost τ k) :
    {y : ClosedPhysicalCircle τ l // y∉Set.range (closedSlotCircle τ k l)} := by
  refine ⟨Sum.inl c.val,?_⟩
  rintro ⟨z,hz⟩
  have hp := (closedPhysicalCircle_source_iff τ l (factorCircle τ l z.1) c.val).mp hz
  exact sourceCircleGhost_has_no_original_slot τ k l c.val.1 c.val.2 c.property z hp

 omit [Fintype B] in
 theorem ghostToEmptyClosedCircle_injective (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) :
    Function.Injective (ghostToEmptyClosedCircle τ k l) := by
  intro c d h
  apply Subtype.ext
  exact Sum.inl.inj (congrArg Subtype.val h)

 omit [Fintype B] in
 theorem ghostToEmptyClosedCircle_surjective (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hτ : ∀b,ProperHorizontalShape (τ b)) :
    Function.Surjective (ghostToEmptyClosedCircle τ k l) := by
  rintro ⟨c,hc⟩
  cases c with
  | inl c =>
    rcases c with ⟨b,c⟩
    have hg : sourceCircleGhost (τ b) (k b) c := by
      by_contra hn
      obtain ⟨z,hz⟩ := sourceCircle_has_original_slot τ k l b (hτ b) c hn
      apply hc
      refine ⟨z,?_⟩
      change closedPhysicalCircle τ l (factorCircle τ l z.1)=_
      rw [hz]
      rfl
    exact ⟨⟨⟨b,c⟩,hg⟩,Subtype.ext rfl⟩
  | inr c =>
    cases c with
    | inl b =>
      exfalso
      apply hc
      refine ⟨outerSlot τ k l b 0,?_⟩
      change closedPhysicalCircle τ l (factorCircle τ l (outerSlot τ k l b 0).1)=_
      rw [outerSlot_circle]
      rfl
    | inr g =>
      rcases g with ⟨b,e,u⟩
      exfalso
      apply hc
      refine ⟨freeOutgoingSlot τ k l b e u,?_⟩
      change closedPhysicalCircle τ l (factorCircle τ l (freeOutgoingSlot τ k l b e u).1)=_
      rw [freeOutgoingSlot_circle]
      rfl

noncomputable def emptyClosedCircleEquiv (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hτ : ∀b,ProperHorizontalShape (τ b)) :
    {y : ClosedPhysicalCircle τ l // y∉Set.range (closedSlotCircle τ k l)} ≃ SourceGhost τ k :=
  (Equiv.ofBijective (ghostToEmptyClosedCircle τ k l)
    ⟨ghostToEmptyClosedCircle_injective τ k l,ghostToEmptyClosedCircle_surjective τ k l hτ⟩).symm

noncomputable def closedCircleQuotientEquiv (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hτ : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ k l) :
    Quotient (imageSetoid (rawSlotMatching τ k l P) (closedSlotCircle τ k l)) ≃
      Quotient (pairSetoid (rawSlotMatching τ k l P) (physicalCircleMatching τ k l hτ)) ⊕
        SourceGhost τ k :=
  (imageQuotientEquiv (rawSlotMatching τ k l P) (physicalCircleMatching τ k l hτ)
    (closedSlotCircle τ k l) (closedSlotCircle_eq_iff_matching τ k l hτ)).trans
      (Equiv.sumCongr (Equiv.refl _) (emptyClosedCircleEquiv τ k l hτ))

 theorem closedCircleQuotient_card (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hτ : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ k l) :
    Nat.card (Quotient (imageSetoid (rawSlotMatching τ k l P) (closedSlotCircle τ k l)))=
      Nat.card (Quotient (pairSetoid (rawSlotMatching τ k l P) (physicalCircleMatching τ k l hτ)))+
        Nat.card (SourceGhost τ k) := by
  rw [Nat.card_congr (closedCircleQuotientEquiv τ k l hτ P),Nat.card_sum]

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `circle_coarsening` -/

section

/-! # Closing the original outer pair is an exact boundary coarsening

Only the two outer physical ports of each original copy are identified.
The original mate-only circle classes elsewhere remain untouched. The
quotient is identified with the occupied-slot construction of the jacket.
-/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite OuterTransfer MatchingFiber
variable {B : Type} [Fintype B]

omit [Fintype B] in
def closedPhysicalSection (τ : B→ FramedShape) (l : B→ℕ) :
    ClosedPhysicalCircle τ l→ PhysicalCircle τ l
  | .inl c=>.inl c
  | .inr (.inl b)=>.inr (.inl (b,0))
  | .inr (.inr g)=>.inr (.inr g)

 omit [Fintype B] in
 theorem closedPhysicalSection_right_inverse (τ : B→ FramedShape) (l : B→ℕ) :
    Function.RightInverse (closedPhysicalSection τ l) (closedPhysicalCircle τ l) := by
  intro y
  cases y with
  | inl y => rfl
  | inr y => cases y <;> rfl

omit [Fintype B] in
def closedCirclePhysicalSetoid (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (P : RawPairing τ k l) : Setoid (PhysicalCircle τ l) :=
  pretraceCircleSetoid τ k l P ⊔ Setoid.ker (closedPhysicalCircle τ l)

 omit [Fintype B] in
 theorem pretrace_le_closedPhysical (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (P : RawPairing τ k l) :
    pretraceCircleSetoid τ k l P ≤ closedCirclePhysicalSetoid τ k l P := le_sup_left

 omit [Fintype B] in
 theorem closedPhysicalSection_related (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (P : RawPairing τ k l) (x : PhysicalCircle τ l) :
    (closedCirclePhysicalSetoid τ k l P).r
      (closedPhysicalSection τ l (closedPhysicalCircle τ l x)) x := by
  have hle : Setoid.ker (closedPhysicalCircle τ l) ≤ closedCirclePhysicalSetoid τ k l P := le_sup_right
  exact hle (closedPhysicalSection_right_inverse τ l _)

 omit [Fintype B] in
 theorem closedPhysical_le_image (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (P : RawPairing τ k l) :
    closedCirclePhysicalSetoid τ k l P ≤
      Setoid.comap (closedPhysicalCircle τ l)
        (imageSetoid (rawSlotMatching τ k l P) (closedSlotCircle τ k l)) := by
  apply sup_le
  · apply Setoid.eqvGen_le
    intro a b h
    cases h with
    | mate z => exact Relation.EqvGen.rel _ _ (FiniteIncidence.EdgeStep.edge z)
  · intro a b h
    change (imageSetoid (rawSlotMatching τ k l P) (closedSlotCircle τ k l)).r
      (closedPhysicalCircle τ l a) (closedPhysicalCircle τ l b)
    rw [h]

 omit [Fintype B] in
 theorem closedImage_le_sectionLabel (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (P : RawPairing τ k l) :
    imageSetoid (rawSlotMatching τ k l P) (closedSlotCircle τ k l) ≤
      Setoid.ker (fun y=>Quotient.mk (closedCirclePhysicalSetoid τ k l P) (closedPhysicalSection τ l y)) := by
  apply Setoid.eqvGen_le
  intro a b h
  cases h with
  | edge z =>
    change Quotient.mk (closedCirclePhysicalSetoid τ k l P)
      (closedPhysicalSection τ l (closedSlotCircle τ k l (P.val z)))=
      Quotient.mk (closedCirclePhysicalSetoid τ k l P)
        (closedPhysicalSection τ l (closedSlotCircle τ k l z))
    calc
      _ = Quotient.mk (closedCirclePhysicalSetoid τ k l P) (factorCircle τ l (P.val z).1) :=
        Quotient.sound (closedPhysicalSection_related τ k l P _)
      _ = Quotient.mk (closedCirclePhysicalSetoid τ k l P) (factorCircle τ l z.1) :=
        Quotient.sound (pretrace_le_closedPhysical τ k l P (pretraceCircleSetoid_mate τ k l P z))
      _ = _ := (Quotient.sound (closedPhysicalSection_related τ k l P _)).symm

noncomputable def closedPhysicalToImage (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (P : RawPairing τ k l) : Quotient (closedCirclePhysicalSetoid τ k l P)→
      Quotient (imageSetoid (rawSlotMatching τ k l P) (closedSlotCircle τ k l)) :=
  Quotient.map (closedPhysicalCircle τ l) (closedPhysical_le_image τ k l P)

noncomputable def closedImageToPhysical (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (P : RawPairing τ k l) :
    Quotient (imageSetoid (rawSlotMatching τ k l P) (closedSlotCircle τ k l))→
      Quotient (closedCirclePhysicalSetoid τ k l P) :=
  Quotient.lift (fun y=>Quotient.mk _ (closedPhysicalSection τ l y))
    (fun _ _ h=>closedImage_le_sectionLabel τ k l P h)

noncomputable def closedPhysicalImageEquiv (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (P : RawPairing τ k l) : Quotient (closedCirclePhysicalSetoid τ k l P) ≃
      Quotient (imageSetoid (rawSlotMatching τ k l P) (closedSlotCircle τ k l)) where
  toFun := closedPhysicalToImage τ k l P
  invFun := closedImageToPhysical τ k l P
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h x => exact Quotient.sound (closedPhysicalSection_related τ k l P x)
  right_inv q := by
    induction q using Quotient.inductionOn with
    | h y => exact congrArg (Quotient.mk _) (closedPhysicalSection_right_inverse τ l y)

 theorem closedCirclePhysical_card (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hτ : ∀b,HorizontalSpaceSupport.ProperHorizontalShape (τ b)) (P : RawPairing τ k l) :
    Nat.card (Quotient (closedCirclePhysicalSetoid τ k l P))=
      Nat.card (Quotient (pairSetoid (rawSlotMatching τ k l P) (physicalCircleMatching τ k l hτ)))+
        Nat.card (SourceGhost τ k) := by
  rw [Nat.card_congr (closedPhysicalImageEquiv τ k l P)]
  exact closedCircleQuotient_card τ k l hτ P

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `outer_ledger` -/

section

/-! # Exact circle ledger of the original two-matching jacket

Closing the outer pair of each literal copy merges only the original
outer pretrace classes. Empty source-circle fibers are retained exactly;
no target deficit or source Euler inequality is assumed.
-/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite OuterTransfer MatchingFiber HorizontalSpaceSupport
variable {B : Type} [Fintype B]

noncomputable def closedOuterCircleClasses (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (P : RawPairing τ k l) : Finset (Quotient (closedCirclePhysicalSetoid τ k l P)) :=
  Finset.univ.image (fun x : B×Fin 2=>Quotient.mk (closedCirclePhysicalSetoid τ k l P)
    (Sum.inr (Sum.inl x)))

 theorem pretraceBoundaryTag_section (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (P : RawPairing τ k l) (x : PhysicalCircle τ l) :
    quotientBoundaryTag (pretraceOuterCircleClasses τ k l P)
      (Quotient.mk _ (closedPhysicalSection τ l (closedPhysicalCircle τ l x)))=
      quotientBoundaryTag (pretraceOuterCircleClasses τ k l P) (Quotient.mk _ x) := by
  cases x with
  | inl c => rfl
  | inr c =>
    cases c with
    | inr g => rfl
    | inl c =>
      rcases c with ⟨b,u⟩
      change quotientBoundaryTag (pretraceOuterCircleClasses τ k l P)
        (Quotient.mk _ (Sum.inr (Sum.inl (b,0))))=
        quotientBoundaryTag (pretraceOuterCircleClasses τ k l P)
          (Quotient.mk _ (Sum.inr (Sum.inl (b,u))))
      simp only [quotientBoundaryTag,ite_eq_left (pretrace_outer_mem τ k l P (b,0)),
        ite_eq_left (pretrace_outer_mem τ k l P (b,u))]

 theorem closedPhysical_preserves_boundary_tag (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (P : RawPairing τ k l) :
    closedCirclePhysicalSetoid τ k l P ≤ Setoid.ker (fun x=>
      quotientBoundaryTag (pretraceOuterCircleClasses τ k l P)
        (Quotient.mk (pretraceCircleSetoid τ k l P) x)) := by
  apply sup_le
  · intro a b h
    exact congrArg (quotientBoundaryTag (pretraceOuterCircleClasses τ k l P)) (Quotient.sound h)
  · intro a b h
    calc
      _ = quotientBoundaryTag (pretraceOuterCircleClasses τ k l P)
          (Quotient.mk _ (closedPhysicalSection τ l (closedPhysicalCircle τ l a))) :=
        (pretraceBoundaryTag_section τ k l P a).symm
      _ = quotientBoundaryTag (pretraceOuterCircleClasses τ k l P)
          (Quotient.mk _ (closedPhysicalSection τ l (closedPhysicalCircle τ l b))) :=
        congrArg (fun y=>quotientBoundaryTag (pretraceOuterCircleClasses τ k l P)
          (Quotient.mk _ (closedPhysicalSection τ l y))) h
      _ = _ := pretraceBoundaryTag_section τ k l P b

 theorem closedOuter_coarsening_image (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (P : RawPairing τ k l) :
    (pretraceOuterCircleClasses τ k l P).image
      (quotientCoarsening (pretraceCircleSetoid τ k l P) (closedCirclePhysicalSetoid τ k l P)
        (pretrace_le_closedPhysical τ k l P))=closedOuterCircleClasses τ k l P := by
  rw [pretraceOuterCircleClasses,Finset.image_image]
  rfl

 theorem closedPhysical_pretrace_card_identity (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (P : RawPairing τ k l) :
    Nat.card (Quotient (closedCirclePhysicalSetoid τ k l P))+
      (pretraceOuterCircleClasses τ k l P).card=
      Nat.card (Quotient (pretraceCircleSetoid τ k l P))+(closedOuterCircleClasses τ k l P).card := by
  have h := quotientBoundaryMerge_card_identity (pretraceCircleSetoid τ k l P)
    (closedCirclePhysicalSetoid τ k l P) (pretrace_le_closedPhysical τ k l P)
    (pretraceOuterCircleClasses τ k l P) (closedPhysical_preserves_boundary_tag τ k l P)
  rw [closedOuter_coarsening_image] at h
  exact h

 theorem actual_circle_jacket_card_identity (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hτ : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ k l) :
    Nat.card (Quotient (pairSetoid (rawSlotMatching τ k l P) (physicalCircleMatching τ k l hτ)))+
      Nat.card (SourceGhost τ k)+Fintype.card B=
      Nat.card (Quotient (pretraceCircleSetoid τ k l P))+(closedOuterCircleClasses τ k l P).card := by
  have h := closedPhysical_pretrace_card_identity τ k l P
  rw [closedCirclePhysical_card τ k l hτ P,pretraceOuterCircleClasses_card τ k l hτ P] at h
  exact h

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `outer_components` -/

section

/-! # The actual jacket's outer classes are exactly computed copy components

The reverse map uses the original mate-invariant copy label, extended
through actual circle suppression. Closing a copy's two outer ports keeps
that label unchanged. No abstract component identification is assumed.
-/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite OuterTransfer MatchingFiber HorizontalSpaceSupport
variable {B : Type} [Fintype B]

 theorem physicalCopyLabel_section (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hτ : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ k l) (x : PhysicalCircle τ l) :
    physicalCopyLabel τ k l hτ P (closedPhysicalSection τ l (closedPhysicalCircle τ l x))=
      physicalCopyLabel τ k l hτ P x := by
  cases x with
  | inl c => rfl
  | inr c =>
    cases c with
    | inr g => rfl
    | inl c =>
      rcases c with ⟨b,u⟩
      change physicalCopyLabel τ k l hτ P (Sum.inr (Sum.inl (b,0)))=
        physicalCopyLabel τ k l hτ P (Sum.inr (Sum.inl (b,u)))
      rw [physicalCopyLabel_outer,physicalCopyLabel_outer]

 theorem closedPhysical_le_copyLabel (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hτ : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ k l) :
    closedCirclePhysicalSetoid τ k l P ≤ Setoid.ker (physicalCopyLabel τ k l hτ P) := by
  apply sup_le
  · exact pretraceCircleSetoid_le_physicalCopyLabel τ k l hτ P
  · intro a b h
    calc
      _ = physicalCopyLabel τ k l hτ P (closedPhysicalSection τ l (closedPhysicalCircle τ l a)) :=
        (physicalCopyLabel_section τ k l hτ P a).symm
      _ = physicalCopyLabel τ k l hτ P (closedPhysicalSection τ l (closedPhysicalCircle τ l b)) :=
        congrArg (fun y=>physicalCopyLabel τ k l hτ P (closedPhysicalSection τ l y)) h
      _ = _ := physicalCopyLabel_section τ k l hτ P b

omit [Fintype B] in
noncomputable def closedCopyClass (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (P : RawPairing τ k l) (b : B) : Quotient (closedCirclePhysicalSetoid τ k l P) :=
  Quotient.mk _ (Sum.inr (Sum.inl (b,0)))

 omit [Fintype B] in
 theorem closedCopyClass_port (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (P : RawPairing τ k l) (b : B) (u : Fin 2) :
    Quotient.mk (closedCirclePhysicalSetoid τ k l P) (Sum.inr (Sum.inl (b,u)))=
      closedCopyClass τ k l P b := by
  have hle : Setoid.ker (closedPhysicalCircle τ l) ≤ closedCirclePhysicalSetoid τ k l P := le_sup_right
  exact Quotient.sound (hle rfl)

 theorem outerCopy_le_closedCopyClass (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hτ : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ k l) :
    outerCopySetoid (actualOuterMatching τ k l hτ P) ≤ Setoid.ker (closedCopyClass τ k l P) := by
  apply Setoid.eqvGen_le
  intro a b h
  cases h with
  | mate r =>
    change closedCopyClass τ k l P ((actualOuterMatching τ k l hτ P).val r).1=
      closedCopyClass τ k l P r.1
    calc
      _ = Quotient.mk (closedCirclePhysicalSetoid τ k l P)
          (Sum.inr (Sum.inl ((actualOuterMatching τ k l hτ P).val r))) :=
        (closedCopyClass_port τ k l P _ _).symm
      _ = Quotient.mk (closedCirclePhysicalSetoid τ k l P) (Sum.inr (Sum.inl r)) :=
        Quotient.sound (pretrace_le_closedPhysical τ k l P
          (actualOuterMatching_pretrace_related τ k l hτ P r))
      _ = _ := closedCopyClass_port τ k l P _ _

noncomputable def copyQuotientToClosed (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hτ : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ k l) :
    Quotient (outerCopySetoid (actualOuterMatching τ k l hτ P))→
      Quotient (closedCirclePhysicalSetoid τ k l P) :=
  Quotient.lift (closedCopyClass τ k l P) (fun _ _ h=>outerCopy_le_closedCopyClass τ k l hτ P h)

 theorem copyQuotientToClosed_mem (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hτ : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ k l)
    (q : Quotient (outerCopySetoid (actualOuterMatching τ k l hτ P))) :
    copyQuotientToClosed τ k l hτ P q∈closedOuterCircleClasses τ k l P := by
  induction q using Quotient.inductionOn with
  | h b => exact Finset.mem_image.mpr ⟨(b,0),Finset.mem_univ _,rfl⟩

noncomputable def copyQuotientToClosedOuter (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hτ : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ k l) :
    Quotient (outerCopySetoid (actualOuterMatching τ k l hτ P))→↥(closedOuterCircleClasses τ k l P) :=
  fun q=>⟨copyQuotientToClosed τ k l hτ P q,copyQuotientToClosed_mem τ k l hτ P q⟩

 theorem copyQuotientToClosedOuter_injective (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hτ : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ k l) :
    Function.Injective (copyQuotientToClosedOuter τ k l hτ P) := by
  intro q r h
  induction q using Quotient.inductionOn with
  | h b =>
    induction r using Quotient.inductionOn with
    | h c =>
      have he := congrArg Subtype.val h
      have hp := closedPhysical_le_copyLabel τ k l hτ P (Quotient.exact he)
      change physicalCopyLabel τ k l hτ P (Sum.inr (Sum.inl (b,0)))=
        physicalCopyLabel τ k l hτ P (Sum.inr (Sum.inl (c,0))) at hp
      rw [physicalCopyLabel_outer,physicalCopyLabel_outer] at hp
      exact Option.some.inj hp

 theorem copyQuotientToClosedOuter_surjective (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hτ : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ k l) :
    Function.Surjective (copyQuotientToClosedOuter τ k l hτ P) := by
  rintro ⟨q,hq⟩
  obtain ⟨⟨b,u⟩,_,he⟩ := Finset.mem_image.mp hq
  refine ⟨Quotient.mk _ b,Subtype.ext ?_⟩
  exact (closedCopyClass_port τ k l P b u).symm.trans he

noncomputable def closedOuterCopyEquiv (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hτ : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ k l) :
    Quotient (outerCopySetoid (actualOuterMatching τ k l hτ P)) ≃ ↥(closedOuterCircleClasses τ k l P) :=
  Equiv.ofBijective (copyQuotientToClosedOuter τ k l hτ P)
    ⟨copyQuotientToClosedOuter_injective τ k l hτ P,copyQuotientToClosedOuter_surjective τ k l hτ P⟩

 theorem closedOuterCircleClasses_card (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hτ : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ k l) :
    (closedOuterCircleClasses τ k l P).card=
      Nat.card (Quotient (outerCopySetoid (actualOuterMatching τ k l hτ P))) := by
  have h := Nat.card_congr (closedOuterCopyEquiv τ k l hτ P)
  rw [Nat.card_eq_fintype_card (α := ↥(closedOuterCircleClasses τ k l P)),Fintype.card_coe] at h
  exact h.symm

 theorem actual_circle_jacket_copy_identity (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hτ : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ k l) :
    Nat.card (Quotient (pairSetoid (rawSlotMatching τ k l P) (physicalCircleMatching τ k l hτ)))+
      Nat.card (SourceGhost τ k)+Fintype.card B=
      Nat.card (Quotient (pretraceCircleSetoid τ k l P))+
        Nat.card (Quotient (outerCopySetoid (actualOuterMatching τ k l hτ P))) := by
  have h := actual_circle_jacket_card_identity τ k l hτ P
  rw [closedOuterCircleClasses_card] at h
  exact h

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
