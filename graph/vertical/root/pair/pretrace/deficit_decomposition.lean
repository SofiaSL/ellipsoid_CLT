import graph.vertical.root.pair.outer.transfer_original_record
import graph.vertical.initial.sparse_original_edges
import graph.finite.quotient.boundary_merge
import graph.vertical.root.pair.generated.continuation_ledger

/-!
# Deficit decomposition

This module collects the following parts, each in its own section:

- `copy_labels`: Literal pretrace circles carry the computed outer-copy label
- `outer_components`: Computed and literal outer-copy components agree
- `deficit_decomposition`: Exact pretrace and trace-merging deficit decomposition
-/

/-! ## `copy_labels` -/

section

/-! # Literal pretrace circles carry the computed outer-copy label

The label is extended backwards through the actual successive contractions.
It is constant on each original two-slot physical circle and on each actual
original Wick edge. Ghost circles receive no outer-copy label.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite HorizontalSpaceSupport InitialRootedWick.RootSkeleton
namespace OuterTransfer
variable {B : Type} [Fintype B]

inductive PretraceCircleStep (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (P : RawPairing τ k l) : PhysicalCircle τ l→ PhysicalCircle τ l→ Prop
  | mate (z : GlobalSlots (productDegree τ k l)) : PretraceCircleStep τ k l P
      (factorCircle τ l (P.val z).1) (factorCircle τ l z.1)

omit [Fintype B] in
def pretraceCircleSetoid (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (P : RawPairing τ k l) : Setoid (PhysicalCircle τ l) :=
  Relation.EqvGen.setoid (PretraceCircleStep τ k l P)

 omit [Fintype B] in
 theorem pretraceCircleSetoid_mate (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (P : RawPairing τ k l) (z : GlobalSlots (productDegree τ k l)) :
    (pretraceCircleSetoid τ k l P).r (factorCircle τ l (P.val z).1) (factorCircle τ l z.1) :=
  Relation.EqvGen.rel _ _ (PretraceCircleStep.mate z)

noncomputable def terminalCopyLabel (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hτ : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ k l) (r : B×Fin 2) :
    Quotient (outerCopySetoid (actualOuterMatching τ k l hτ P)) := Quotient.mk _ r.1

 theorem terminalCopyLabel_mate (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hτ : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ k l) (r : B×Fin 2) :
    terminalCopyLabel τ k l hτ P ((actualOuterMatching τ k l hτ P).val r)=
      terminalCopyLabel τ k l hτ P r :=
  Quotient.sound (outerCopySetoid_mate (actualOuterMatching τ k l hτ P) r)

noncomputable def originalCopyLabel (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hτ : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ k l)
    (z : GlobalSlots (productDegree τ k l)) :
    Option (Quotient (outerCopySetoid (actualOuterMatching τ k l hτ P))) :=
  prunedLabelExtension (B×Fin 2) _ (Fintype.card (InternalCircle τ k l))
    (normalizedMatching τ k l hτ P) (terminalCopyLabel τ k l hτ P)
    (circleIteratedCoordinates τ k l hτ z)

 theorem originalCopyLabel_outer (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hτ : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ k l) (r : B×Fin 2) :
    originalCopyLabel τ k l hτ P (outerSlot τ k l r.1 r.2)=
      some (Quotient.mk (outerCopySetoid (actualOuterMatching τ k l hτ P)) r.1) := by
  unfold originalCopyLabel
  rw [circleIteratedCoordinates_outer,prunedLabelExtension_root]
  rfl

 theorem originalCopyLabel_mate (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hτ : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ k l)
    (z : GlobalSlots (productDegree τ k l)) :
    originalCopyLabel τ k l hτ P (P.val z)=originalCopyLabel τ k l hτ P z := by
  unfold originalCopyLabel
  rw [←show (normalizedMatching τ k l hτ P).val (circleIteratedCoordinates τ k l hτ z)=
    circleIteratedCoordinates τ k l hτ (P.val z) from plainMatchingEquiv_apply _ _ z]
  exact prunedLabelExtension_preserves (B×Fin 2) _ _ (normalizedMatching τ k l hτ P)
    (terminalCopyLabel τ k l hτ P) (terminalCopyLabel_mate τ k l hτ P) _

 theorem circleIteratedCoordinates_internal (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hτ : ∀b,ProperHorizontalShape (τ b)) (c : InternalCircle τ k l) (t : Bool) :
    circleIteratedCoordinates τ k l hτ ((fullCirclePairCoordinates τ k l hτ).symm (Sum.inr (c,t)))=
      fixedPrunedSlot (B×Fin 2) _ (internalCircleOrder τ k l c) t := by
  apply (iteratedSlotsEquiv (B×Fin 2) _).injective
  simp only [circleIteratedCoordinates,Equiv.trans_apply,Equiv.apply_symm_apply,
    Equiv.sumCongr_apply,Sum.map_inr,Equiv.prodCongr_apply,Prod.map_apply,Equiv.refl_apply,
    fixedPrunedSlot]

 theorem originalCopyLabel_internal_bool (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hτ : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ k l)
    (c : InternalCircle τ k l) (t u : Bool) :
    originalCopyLabel τ k l hτ P ((fullCirclePairCoordinates τ k l hτ).symm (Sum.inr (c,t)))=
      originalCopyLabel τ k l hτ P ((fullCirclePairCoordinates τ k l hτ).symm (Sum.inr (c,u))) := by
  unfold originalCopyLabel
  rw [circleIteratedCoordinates_internal,circleIteratedCoordinates_internal]
  have h:=prunedLabelExtension_internal_bool (B×Fin 2) _ _
    (normalizedMatching τ k l hτ P) (terminalCopyLabel τ k l hτ P)
    (terminalCopyLabel_mate τ k l hτ P) (internalCircleOrder τ k l c) false
  cases t <;> cases u
  · rfl
  · exact h.symm
  · exact h
  · rfl

 theorem originalCopyLabel_same_circle (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hτ : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ k l)
    (z w : GlobalSlots (productDegree τ k l)) (hc : factorCircle τ l z.1=factorCircle τ l w.1) :
    originalCopyLabel τ k l hτ P z=originalCopyLabel τ k l hτ P w := by
  obtain ⟨x,rfl⟩ := (fullCirclePairCoordinates τ k l hτ).symm.surjective z
  obtain ⟨y,rfl⟩ := (fullCirclePairCoordinates τ k l hτ).symm.surjective w
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      rw [fullCirclePairCoordinates_symm_outer,fullCirclePairCoordinates_symm_outer,
        outerSlot_circle,outerSlot_circle] at hc
      have hxy:=Sum.inl.inj (Sum.inr.inj hc)
      change x=y at hxy
      subst y
      rfl
    | inr y =>
      rw [fullCirclePairCoordinates_symm_outer,outerSlot_circle,
        fullCirclePairCoordinates_symm_internal] at hc
      exact False.elim (internalPhysicalCircle_ne_outer τ k l y.1 x.1 x.2 hc.symm)
  | inr x =>
    cases y with
    | inl y =>
      rw [fullCirclePairCoordinates_symm_internal,fullCirclePairCoordinates_symm_outer,
        outerSlot_circle] at hc
      exact False.elim (internalPhysicalCircle_ne_outer τ k l x.1 y.1 y.2 hc)
    | inr y =>
      rcases x with ⟨c,t⟩
      rcases y with ⟨d,u⟩
      rw [fullCirclePairCoordinates_symm_internal,fullCirclePairCoordinates_symm_internal] at hc
      have hd:=internalPhysicalCircle_injective τ k l hc
      subst d
      exact originalCopyLabel_internal_bool τ k l hτ P c t u

noncomputable def physicalCopyLabel (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hτ : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ k l) (c : PhysicalCircle τ l) :
    Option (Quotient (outerCopySetoid (actualOuterMatching τ k l hτ P))) :=
  if h : Nonempty (CircleSlotFiber τ k l c) then originalCopyLabel τ k l hτ P (Classical.choice h).val
    else none

 theorem physicalCopyLabel_factorCircle (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hτ : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ k l)
    (z : GlobalSlots (productDegree τ k l)) :
    physicalCopyLabel τ k l hτ P (factorCircle τ l z.1)=originalCopyLabel τ k l hτ P z := by
  unfold physicalCopyLabel
  split_ifs with h
  · exact originalCopyLabel_same_circle τ k l hτ P _ z (Classical.choice h).property
  · exact False.elim (h ⟨⟨z,rfl⟩⟩)

 theorem pretraceCircleSetoid_le_physicalCopyLabel (τ : B→ FramedShape) (k : B→ Fin 3)
    (l : B→ℕ) (hτ : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ k l) :
    pretraceCircleSetoid τ k l P≤ Setoid.ker (physicalCopyLabel τ k l hτ P) := by
  apply Setoid.eqvGen_le
  intro a b h
  cases h with
  | mate z =>
    change physicalCopyLabel τ k l hτ P (factorCircle τ l (P.val z).1)=
      physicalCopyLabel τ k l hτ P (factorCircle τ l z.1)
    rw [physicalCopyLabel_factorCircle,physicalCopyLabel_factorCircle]
    exact originalCopyLabel_mate τ k l hτ P z

 theorem physicalCopyLabel_outer (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hτ : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ k l) (r : B×Fin 2) :
    physicalCopyLabel τ k l hτ P (Sum.inr (Sum.inl r))=
      some (Quotient.mk (outerCopySetoid (actualOuterMatching τ k l hτ P)) r.1) := by
  rw [←outerSlot_circle τ k l r.1 r.2,physicalCopyLabel_factorCircle,originalCopyLabel_outer]

 theorem pretrace_outer_related_copy (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hτ : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ k l) (r s : B×Fin 2)
    (h : (pretraceCircleSetoid τ k l P).r (Sum.inr (Sum.inl r)) (Sum.inr (Sum.inl s))) :
    (outerCopySetoid (actualOuterMatching τ k l hτ P)).r r.1 s.1 := by
  have he:=pretraceCircleSetoid_le_physicalCopyLabel τ k l hτ P h
  change physicalCopyLabel τ k l hτ P (Sum.inr (Sum.inl r))=
    physicalCopyLabel τ k l hτ P (Sum.inr (Sum.inl s)) at he
  rw [physicalCopyLabel_outer,physicalCopyLabel_outer] at he
  exact Quotient.exact (Option.some.inj he)

end OuterTransfer
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `outer_components` -/

section

/-! # Computed and literal outer-copy components agree

Both inclusions use the original mate-only circle relation. The converse
uses the label extended backwards through actual suppression; there is no
supplied terminal matching or path-component premise.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite HorizontalSpaceSupport InitialRootedWick.RootSkeleton
namespace OuterTransfer
variable {B : Type} [Fintype B]

 omit [Fintype B] in
 theorem pretraceCircleSetoid_le_generated (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ k l) :
    pretraceCircleSetoid τ k l P≤ generatedCircleSetoid τ k l next P := by
  apply Setoid.eqvGen_le
  intro a b h
  cases h with
  | mate z => exact generatedCircleSetoid_mate τ k l next P z

 theorem actualOuterMatching_pretrace_related (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hτ : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ k l) (r : B×Fin 2) :
    (pretraceCircleSetoid τ k l P).r
      (Sum.inr (Sum.inl ((actualOuterMatching τ k l hτ P).val r))) (Sum.inr (Sum.inl r)) := by
  let F : IteratedSlots (B×Fin 2) (Fintype.card (InternalCircle τ k l))→
      Quotient (pretraceCircleSetoid τ k l P) :=
    fun z => Quotient.mk _ (iteratedPhysicalCircle τ k l z)
  have hfull (z : GlobalSlots (productDegree τ k l)) :
      F (circleIteratedCoordinates τ k l hτ z)=
        Quotient.mk (pretraceCircleSetoid τ k l P) (factorCircle τ l z.1) :=
    congrArg (Quotient.mk _) (iteratedPhysicalCircle_fullCoordinates τ k l hτ z)
  have hP (z) : F ((normalizedMatching τ k l hτ P).val z)=F z := by
    obtain ⟨a,rfl⟩ := (circleIteratedCoordinates τ k l hτ).surjective z
    rw [show (normalizedMatching τ k l hτ P).val (circleIteratedCoordinates τ k l hτ a)=
      circleIteratedCoordinates τ k l hτ (P.val a) from plainMatchingEquiv_apply _ _ a]
    rw [hfull,hfull]
    exact Quotient.sound (pretraceCircleSetoid_mate τ k l P a)
  have hQ : FixedPairConstant (B×Fin 2) (Fintype.card (InternalCircle τ k l)) F := by
    have hf : F=(fun z => Sum.elim
        (fun r : B×Fin 2 => Quotient.mk (pretraceCircleSetoid τ k l P) (Sum.inr (Sum.inl r)))
        (fun a : Fin (Fintype.card (InternalCircle τ k l))×Bool =>
          Quotient.mk _ (internalPhysicalCircle τ k l ((internalCircleOrder τ k l).symm a.1)))
        (iteratedSlotsEquiv (B×Fin 2) (Fintype.card (InternalCircle τ k l)) z)) := by
      funext z
      dsimp only [F,iteratedPhysicalCircle]
      cases iteratedSlotsEquiv (B×Fin 2) (Fintype.card (InternalCircle τ k l)) z <;> rfl
    rw [hf]
    exact fixedPairConstant_coordinateLabel (B×Fin 2)
      (fun r => Quotient.mk (pretraceCircleSetoid τ k l P) (Sum.inr (Sum.inl r))) _
      (fun i => Quotient.mk _ (internalPhysicalCircle τ k l ((internalCircleOrder τ k l).symm i)))
  have h:=prunedRootMatching_preserves_label (B×Fin 2) _ (normalizedMatching τ k l hτ P) F hP hQ r
  apply Quotient.exact
  simpa only [F,iteratedPhysicalCircle,iteratedSlotsEquiv_rootInclusion,Sum.elim_inl,
    actualOuterMatching] using h

def LiteralOuterCopyStep (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (P : RawPairing τ k l) (a b : B) : Prop :=
  ∃r s : B×Fin 2,r.1=a ∧ s.1=b ∧
    (pretraceCircleSetoid τ k l P).r (Sum.inr (Sum.inl r)) (Sum.inr (Sum.inl s))

def literalOuterCopySetoid (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (P : RawPairing τ k l) : Setoid B := Relation.EqvGen.setoid (LiteralOuterCopyStep τ k l P)

 theorem literalOuterCopySetoid_eq_computed (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hτ : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ k l) :
    literalOuterCopySetoid τ k l P=outerCopySetoid (actualOuterMatching τ k l hτ P) := by
  apply le_antisymm
  · apply Setoid.eqvGen_le
    intro a b h
    rcases h with ⟨r,s,hr,hs,hc⟩
    subst a
    subst b
    exact pretrace_outer_related_copy τ k l hτ P r s hc
  · apply Setoid.eqvGen_le
    intro a b h
    cases h with
    | mate r =>
      exact Relation.EqvGen.rel _ _
        ⟨(actualOuterMatching τ k l hτ P).val r,r,rfl,rfl,
          actualOuterMatching_pretrace_related τ k l hτ P r⟩

 theorem literalOuterCopyComponents_card_eq (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hτ : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ k l) :
    Nat.card (Quotient (literalOuterCopySetoid τ k l P))=
      Nat.card (Quotient (outerCopySetoid (actualOuterMatching τ k l hτ P))) := by
  rw [literalOuterCopySetoid_eq_computed τ k l hτ P]

end OuterTransfer
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `deficit_decomposition` -/

section

/-! # Exact pretrace and trace-merging deficit decomposition

The trace joins merge only pretrace classes touching literal outer ports.
The entire original pretrace class is a preserved tag everywhere else.
No outer matching fiber cardinality or source Euler bound is assumed.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite
namespace OuterTransfer
variable {B : Type} [Fintype B]

noncomputable def pretraceOuterCircleClasses (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (P : RawPairing τ k l) : Finset (Quotient (pretraceCircleSetoid τ k l P)):=by
  classical
  exact Finset.univ.image (fun x : B×Fin 2=>Quotient.mk (pretraceCircleSetoid τ k l P)
    (Sum.inr (Sum.inl x)))

noncomputable def posttraceOuterCircleClasses (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ k l) : Finset (Quotient (generatedCircleSetoid τ k l next P)):=by
  classical
  exact Finset.univ.image (fun x : B×Fin 2=>Quotient.mk (generatedCircleSetoid τ k l next P)
    (Sum.inr (Sum.inl x)))

 theorem pretrace_outer_mem (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (P : RawPairing τ k l) (x : B×Fin 2) :
    Quotient.mk (pretraceCircleSetoid τ k l P) (Sum.inr (Sum.inl x))∈pretraceOuterCircleClasses τ k l P:=
  Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩

 theorem generatedCircleSetoid_preserves_pretraceBoundaryTag (τ : B→ FramedShape)
    (k : B→ Fin 3) (l : B→ℕ) (next : B→ B) (P : RawPairing τ k l) :
    generatedCircleSetoid τ k l next P≤ Setoid.ker (fun a=>
      quotientBoundaryTag (pretraceOuterCircleClasses τ k l P)
        (Quotient.mk (pretraceCircleSetoid τ k l P) a)):=by
  classical
  apply Setoid.eqvGen_le
  intro a b h
  cases h with
  | mate z=>
    exact congrArg (quotientBoundaryTag (pretraceOuterCircleClasses τ k l P))
      (Quotient.sound (pretraceCircleSetoid_mate τ k l P z))
  | trace b=>
    change quotientBoundaryTag (pretraceOuterCircleClasses τ k l P)
        (Quotient.mk _ (Sum.inr (Sum.inl (b,1))))=
      quotientBoundaryTag (pretraceOuterCircleClasses τ k l P)
        (Quotient.mk _ (Sum.inr (Sum.inl (next b,0))))
    simp only [quotientBoundaryTag,ite_eq_left (pretrace_outer_mem τ k l P (b,1)),
      ite_eq_left (pretrace_outer_mem τ k l P (next b,0))]

 theorem pretraceOuterCircleClasses_coarsening_image (τ : B→ FramedShape) (k : B→ Fin 3)
    (l : B→ℕ) (next : B→ B) (P : RawPairing τ k l) :
    (pretraceOuterCircleClasses τ k l P).image
      (quotientCoarsening (pretraceCircleSetoid τ k l P) (generatedCircleSetoid τ k l next P)
        (pretraceCircleSetoid_le_generated τ k l next P))=posttraceOuterCircleClasses τ k l next P:=by
  classical
  rw [pretraceOuterCircleClasses,Finset.image_image]
  rfl

 theorem generatedCircleCount_add_pretraceBoundary (τ : B→ FramedShape) (k : B→ Fin 3)
    (l : B→ℕ) (next : B→ B) (P : RawPairing τ k l) :
    generatedCircleCount τ k l next P+(pretraceOuterCircleClasses τ k l P).card=
      Nat.card (Quotient (pretraceCircleSetoid τ k l P))+
        (posttraceOuterCircleClasses τ k l next P).card:=by
  have h:=quotientBoundaryMerge_card_identity (pretraceCircleSetoid τ k l P)
    (generatedCircleSetoid τ k l next P) (pretraceCircleSetoid_le_generated τ k l next P)
    (pretraceOuterCircleClasses τ k l P) (generatedCircleSetoid_preserves_pretraceBoundaryTag τ k l next P)
  rw [pretraceOuterCircleClasses_coarsening_image] at h
  exact h

 theorem posttraceOuterCircleClasses_card_le (τ : B→ FramedShape) (k : B→ Fin 3)
    (l : B→ℕ) (next : B→ B) (P : RawPairing τ k l) :
    (posttraceOuterCircleClasses τ k l next P).card≤(pretraceOuterCircleClasses τ k l P).card:=by
  rw [←pretraceOuterCircleClasses_coarsening_image τ k l next P]
  exact Finset.card_image_le

noncomputable def generatedPretraceDeficit (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (P : RawPairing τ k l) : ℤ:=
  2*(generatedClassEdgeCount τ l : ℤ)+1-
    (2*(generatedRowCount τ k l P : ℤ)+(Nat.card (Quotient (pretraceCircleSetoid τ k l P)) : ℤ))

noncomputable def actualTraceMergeLoss (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ k l) : ℕ:=
  (pretraceOuterCircleClasses τ k l P).card-(posttraceOuterCircleClasses τ k l next P).card

 theorem generatedClassDeficit_pretrace_merge (τ : B→ FramedShape) (k : B→ Fin 3)
    (l : B→ℕ) (next : B→ B) (P : RawPairing τ k l) :
    generatedClassDeficit τ k l next P=generatedPretraceDeficit τ k l P+
      (actualTraceMergeLoss τ k l next P : ℤ):=by
  have h:=congrArg (fun n : ℕ=>(n : ℤ)) (generatedCircleCount_add_pretraceBoundary τ k l next P)
  unfold generatedClassDeficit generatedPretraceDeficit actualTraceMergeLoss
  rw [Nat.cast_sub (posttraceOuterCircleClasses_card_le τ k l next P)]
  push_cast at h
  omega

end OuterTransfer
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
