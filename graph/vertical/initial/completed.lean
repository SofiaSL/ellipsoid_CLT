import graph.vertical.initial.structural_inflation
import graph.vertical.initial.minimal.rooted_quotient
import graph.vertical.initial.literal.endpoint_refund
import graph.vertical.initial.structural_literal_marks
import graph.vertical.initial.minimal.moment_reduction
import graph.vertical.initial.physical

/-!
# Completed

This module collects the following parts, each in its own section:

- `raw_pairing`: The exact raw completion and its row generators
- `circle_relation`: Full-root inflation preserves the actual generated circle relation
- `minimal_code`: Literal marks and completed raw mates determine the global minimal core
- `physical_circle_quotient`: Actual original minimal circles are completed physical mark clusters
-/

/-! ## `raw_pairing` -/

section

/-! # The exact raw completion and its row generators

This is the same colored involution used by allRootsPairing, exposed without
numerical label wrappers. Active row addresses are unchanged, and every
missing internal pair stays on its own root row. Thus completion preserves
the generated square relation for every stored packet.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.InitialRootedWick
open InitialWrapHermite InitialWrapSurvival InitialRootInflation

noncomputable def completeRawPairing {K : ℕ} (τ : Fin K → FramedShape)
    (k : Fin K → Fin 5) (flip : Fin K → Bool) (P : RawPairing τ k) :
    RawPairing τ (fun _ => 0) :=
  completeColoredPairing (completedCopiesSlotsEquiv τ k flip)
    (fun x => x.1) (fun x => x.1)
    (completedCopiesSlotsEquiv_active_color_reflect τ k flip)
    (missingCopiesPairing τ k flip) P

theorem completeRawPairing_active {K : ℕ} (τ : Fin K → FramedShape)
    (k : Fin K → Fin 5) (flip : Fin K → Bool) (P : RawPairing τ k)
    (x : GlobalSlots (copyDegree τ k)) :
    (completeRawPairing τ k flip P).val
      (completedCopiesSlotsEquiv τ k flip (Sum.inl x))=
      completedCopiesSlotsEquiv τ k flip (Sum.inl (P.val x)) :=
  completeColoredPairing_active _ _ _ _ _ _ x

theorem completeRawPairing_missing {K : ℕ} (τ : Fin K → FramedShape)
    (k : Fin K → Fin 5) (flip : Fin K → Bool) (P : RawPairing τ k)
    (x : Σ b : Fin K,MissingRoot (k b)) :
    (completeRawPairing τ k flip P).val
      (completedCopiesSlotsEquiv τ k flip (Sum.inr x))=
      completedCopiesSlotsEquiv τ k flip
        (Sum.inr ((missingCopiesPairing τ k flip).val x)) :=
  completeColoredPairing_missing _ _ _ _ _ _ x

theorem allRootsPairing_raw_eq_completeRawPairing {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (hm : AllSectorMarked p k) (W : Pairing p k) :
    (allRootsPairing p k hm W).val=
      completeRawPairing τ k (completionFlip p k hm) W.val := rfl

theorem completed_active_row {K : ℕ} (τ : Fin K → FramedShape)
    (k : Fin K → Fin 5) (flip : Fin K → Bool)
    (x : GlobalSlots (copyDegree τ k)) :
    factorRow τ (completedCopiesSlotsEquiv τ k flip (Sum.inl x)).1=factorRow τ x.1 := by
  rcases x with ⟨⟨b,x⟩,r⟩
  cases x <;> rfl

theorem completed_missing_row {K : ℕ} (τ : Fin K → FramedShape)
    (k : Fin K → Fin 5) (flip : Fin K → Bool)
    (x : Σ b : Fin K,MissingRoot (k b)) :
    factorRow τ (completedCopiesSlotsEquiv τ k flip (Sum.inr x)).1=Sum.inr x.1 := by
  rcases x with ⟨b,x⟩
  rfl

/-- Completion changes neither old generated row equivalences nor the
literal row marks. The added missing mates generate only reflexive edges. -/
theorem squareSetoid_completeRawPairing {K : ℕ} (τ : Fin K → FramedShape)
    (k : Fin K → Fin 5) (flip : Fin K → Bool) (P : RawPairing τ k)
    (M : CollisionMarks τ) :
    squareSetoid (completeRawPairing τ k flip P) M=squareSetoid P M := by
  apply le_antisymm
  · apply Setoid.eqvGen_le
    intro a b h
    cases h with
    | mate z =>
      obtain ⟨x,rfl⟩ := (completedCopiesSlotsEquiv τ k flip).surjective z
      cases x with
      | inl x =>
        rw [completeRawPairing_active,completed_active_row,completed_active_row]
        exact Relation.EqvGen.rel _ _ (SquareStep.mate x)
      | inr x =>
        rw [completeRawPairing_missing,completed_missing_row,completed_missing_row]
        exact (squareSetoid P M).refl _
    | mark hx => exact Relation.EqvGen.rel _ _ (SquareStep.mark hx)
  · apply Setoid.eqvGen_le
    intro a b h
    cases h with
    | mate x =>
      have hh := Relation.EqvGen.rel _ _
        (SquareStep.mate (P := completeRawPairing τ k flip P) (M := M)
          (completedCopiesSlotsEquiv τ k flip (Sum.inl x)))
      rw [completeRawPairing_active,completed_active_row,completed_active_row] at hh
      exact hh
    | mark hx => exact Relation.EqvGen.rel _ _ (SquareStep.mark hx)

end EllipsoidFitting.Graph.InitialRootedWick

end

/-! ## `circle_relation` -/

section

/-! # Full-root inflation preserves the actual generated circle relation

The stored compatible literal packet supplies the actual matched orientation
inside EACH generated relation. Active root-address changes and every
missing internal edge are therefore justified by literal mark generators,
not merely by realization in a larger ambient pattern. Both inclusions are
proved. No all-repeated-sector marking of the inflated pairing is asserted.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.InitialRootedWick
open InitialWrapHermite InitialWrapSurvival InitialRootInflation

theorem circleSetoid_allRootsPairing {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (hm : AllSectorMarked p k)
    (W : Pairing p k) (z : ∀ b,LiteralMark (τ b))
    (hk : ∀ b,CompatibleLiteralMark (τ b) (k b) (z b))
    (hM : (literalMarks τ z).Realized p) :
    circleSetoid (allRootsPairing p k hm W).val (literalMarks τ z)=
      circleSetoid W.val (literalMarks τ z) := by
  rw [allRootsPairing_raw_eq_completeRawPairing]
  let f := completionFlip p k hm
  let M := literalMarks τ z
  let Q := completeRawPairing τ k f W.val
  have hports (S : Setoid (CircleOccurrence τ))
      (hS : ∀ a∈M.circle,S.r a.1 a.2) :
      ∀ b,k b=0 ∨ k b=4 ∨ ∀ u : Fin 2,S.r (outerCircle τ b u)
        (sourceCircle τ b (matchedPort (τ b) (f b) u)) :=
    literal_marks_completion_ports p k hm z hk hM S hS
  have hactive (S : Setoid (CircleOccurrence τ))
      (hS : ∀ a∈M.circle,S.r a.1 a.2) (x : GlobalSlots (copyDegree τ k)) :=
    completed_active_circle_rel τ k f S (hports S hS) x
  have hmissing (S : Setoid (CircleOccurrence τ))
      (hS : ∀ a∈M.circle,S.r a.1 a.2) (x : Σ b : Fin K,MissingRoot (k b)) :=
    completed_missing_circle_rel τ k f S (hports S hS) x
  have hmarkP : ∀ a∈M.circle,(circleSetoid W.val M).r a.1 a.2 := by
    intro a ha
    exact Relation.EqvGen.rel _ _ (CircleStep.mark ha)
  have hmarkQ : ∀ a∈M.circle,(circleSetoid Q M).r a.1 a.2 := by
    intro a ha
    exact Relation.EqvGen.rel _ _ (CircleStep.mark ha)
  change circleSetoid Q M=circleSetoid W.val M
  apply le_antisymm
  · apply Setoid.eqvGen_le
    intro a b h
    cases h with
    | trace b => exact Relation.EqvGen.rel _ _ (CircleStep.trace b)
    | mark ha => exact hmarkP _ ha
    | mate v =>
      obtain ⟨x,rfl⟩ := (completedCopiesSlotsEquiv τ k f).surjective v
      cases x with
      | inl x =>
        rw [show Q=completeRawPairing τ k f W.val from rfl,completeRawPairing_active]
        exact (circleSetoid W.val M).trans
          (hactive _ hmarkP (W.val.val x))
          ((circleSetoid W.val M).trans
            (Relation.EqvGen.rel _ _ (CircleStep.mate x))
            ((circleSetoid W.val M).symm (hactive _ hmarkP x)))
      | inr x =>
        rw [show Q=completeRawPairing τ k f W.val from rfl,completeRawPairing_missing]
        exact hmissing _ hmarkP x
  · apply Setoid.eqvGen_le
    intro a b h
    cases h with
    | trace b => exact Relation.EqvGen.rel _ _ (CircleStep.trace b)
    | mark ha => exact hmarkQ _ ha
    | mate x =>
      have hq := Relation.EqvGen.rel _ _
        (CircleStep.mate (P := Q) (M := M)
          (completedCopiesSlotsEquiv τ k f (Sum.inl x)))
      rw [show Q=completeRawPairing τ k f W.val from rfl,completeRawPairing_active] at hq
      exact (circleSetoid Q M).trans
        ((circleSetoid Q M).symm (hactive _ hmarkQ (W.val.val x)))
        ((circleSetoid Q M).trans hq (hactive _ hmarkQ x))

/-- The FULL generated minimal pattern is unchanged by actual inflation,
including every stored row/circle mark. -/
theorem minimalPattern_allRootsPairing {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (hm : AllSectorMarked p k)
    (W : Pairing p k) (z : ∀ b,LiteralMark (τ b))
    (hk : ∀ b,CompatibleLiteralMark (τ b) (k b) (z b))
    (hM : (literalMarks τ z).Realized p) :
    minimalPattern (allRootsPairing p k hm W) (literalMarks τ z) hM=
      minimalPattern W (literalMarks τ z) hM := by
  apply Pattern.ext
  · change squareSetoid (allRootsPairing p k hm W).val (literalMarks τ z)=_
    rw [allRootsPairing_raw_eq_completeRawPairing,squareSetoid_completeRawPairing]
    rfl
  · exact circleSetoid_allRootsPairing p k hm W z hk hM

end EllipsoidFitting.Graph.InitialRootedWick

end

/-! ## `minimal_code` -/

section

/-! # Literal marks and completed raw mates determine the global minimal core

The literal marks are realized in the stored generated pattern itself.
Actual root completion preserves both generated relations, so the same
minimal pattern is reconstructed globally from the marks and completed raw
involution. Its original sector pairing is then recovered by the checked
fixed-pattern completion injection. No all0 sector marking, normal-component
coverage, configuration count, or marks-redundancy premise is supplied.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick

/-- The stored generator equalities themselves realize every literal mark
inside this minimal configuration, rather than only in an ambient pattern. -/
theorem literalMinimalConfiguration_marks_realized {K : ℕ}
    {τ : Fin K → FramedShape} {k : Fin K → Fin 5}
    (C : LiteralMinimalConfiguration τ k) : (literalMarks τ C.1).Realized C.2.1 := by
  constructor
  · intro a ha
    rw [C.2.2.property.2.2.1]
    exact Relation.EqvGen.rel _ _ (SquareStep.mark ha)
  · intro a ha
    rw [C.2.2.property.2.2.2]
    exact Relation.EqvGen.rel _ _ (CircleStep.mark ha)

theorem literalMinimalConfiguration_minimalPattern_eq_self {K : ℕ}
    {τ : Fin K → FramedShape} {k : Fin K → Fin 5}
    (C : LiteralMinimalConfiguration τ k) :
    minimalPattern C.2.2.val (literalMarks τ C.1)
      (literalMinimalConfiguration_marks_realized C)=C.2.1 := by
  apply Pattern.ext
  · exact C.2.2.property.2.2.1.symm
  · exact C.2.2.property.2.2.2.symm

/-- The generated FULL minimal rooted pattern is unchanged by actual
completion, without calling the completed sector word marked. -/
theorem literalMinimalConfiguration_completed_minimalPattern_eq_self {K : ℕ}
    {τ : Fin K → FramedShape} {k : Fin K → Fin 5}
    (C : LiteralMinimalConfiguration τ k) :
    minimalPattern (allRootsPairing C.2.1 k C.2.2.property.1 C.2.2.val)
      (literalMarks τ C.1) (literalMinimalConfiguration_marks_realized C)=C.2.1 :=
  (minimalPattern_allRootsPairing C.2.1 k C.2.2.property.1 C.2.2.val C.1
    C.2.2.property.2.1 (literalMinimalConfiguration_marks_realized C)).trans
      (literalMinimalConfiguration_minimalPattern_eq_self C)

/-- The global code keeps the actual literal marks; they are not assumed
redundant in the completed generated circle relation. -/
noncomputable def completedLiteralMinimalData {K : ℕ}
    {τ : Fin K → FramedShape} {k : Fin K → Fin 5}
    (C : LiteralMinimalConfiguration τ k) :
    (∀ b,LiteralMark (τ b)) × RawPairing τ (fun _ => 0) :=
  (C.1,(allRootsPairing C.2.1 k C.2.2.property.1 C.2.2.val).val)

theorem completedLiteralMinimalData_square {K : ℕ}
    {τ : Fin K → FramedShape} {k : Fin K → Fin 5}
    (C : LiteralMinimalConfiguration τ k) :
    C.2.1.square=squareSetoid (completedLiteralMinimalData C).2
      (literalMarks τ (completedLiteralMinimalData C).1) :=
  congrArg Pattern.square (literalMinimalConfiguration_completed_minimalPattern_eq_self C).symm

theorem completedLiteralMinimalData_circle {K : ℕ}
    {τ : Fin K → FramedShape} {k : Fin K → Fin 5}
    (C : LiteralMinimalConfiguration τ k) :
    C.2.1.circle=circleSetoid (completedLiteralMinimalData C).2
      (literalMarks τ (completedLiteralMinimalData C).1) :=
  congrArg Pattern.circle (literalMinimalConfiguration_completed_minimalPattern_eq_self C).symm

/-- The complete original minimal quotient, not just its numerical labels
or class cardinalities, is determined by the global completed code. -/
theorem completedLiteralMinimalData_pattern_determined {K : ℕ}
    {τ : Fin K → FramedShape} {k : Fin K → Fin 5}
    (A B : LiteralMinimalConfiguration τ k)
    (h : completedLiteralMinimalData A=completedLiteralMinimalData B) : A.2.1=B.2.1 := by
  apply Pattern.ext
  · rw [completedLiteralMinimalData_square A,completedLiteralMinimalData_square B,h]
  · rw [completedLiteralMinimalData_circle A,completedLiteralMinimalData_circle B,h]

/-- Across ALL minimal patterns at the original sector word, actual literal
marks plus the completed raw involution recover the pattern and original
colored pairing. This is faithfulness, not a configuration-count estimate. -/
theorem completedLiteralMinimalData_injective {K : ℕ}
    {τ : Fin K → FramedShape} {k : Fin K → Fin 5} :
    Function.Injective (completedLiteralMinimalData (τ:=τ) (k:=k)) := by
  intro A B hdata
  have hz := congrArg Prod.fst hdata
  have hp := completedLiteralMinimalData_pattern_determined A B hdata
  rcases A with ⟨z,p,W,hA⟩
  rcases B with ⟨z',q,V,hB⟩
  change z=z' at hz
  change p=q at hp
  cases hz
  cases hp
  have hraw : (allRootsPairing p k hA.1 W).val=(allRootsPairing p k hB.1 V).val :=
    congrArg Prod.snd hdata
  have hfull : allRootsPairing p k hA.1 W=allRootsPairing p k hA.1 V := Subtype.ext hraw
  have hW : W=V := allRootsPairing_injective p k hA.1 hfull
  subst V
  rfl

end EllipsoidFitting.Graph.InitialRootedWick

end

/-! ## `physical_circle_quotient` -/

section

/-! # Actual original minimal circles are completed physical mark clusters

Root completion preserves the generated relation using the SAME compatible
realized literal marks. Folding its physical trace nodes therefore gives
exactly the original minimal circle classes, with no mark-redundancy or
component-coverage assumption.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
open InitialWrapHermite InitialWrapSurvival RootSkeleton

/-- Original ACTIVE-sector minimal circle connectivity is exactly the
physical mate-plus-mark connectivity of its ACTUAL four-root completion. -/
theorem originalMinimalCircle_iff_completedPhysical {K : ℕ}
    {τ : Fin K → FramedShape} (p : Pattern τ) (k : Fin K → Fin 5)
    (hm : AllSectorMarked p k) (W : Pairing p k) (z : ∀ b,LiteralMark (τ b))
    (hk : ∀ b,CompatibleLiteralMark (τ b) (k b) (z b))
    (hM : (literalMarks τ z).Realized p) (a b : CircleOccurrence τ) :
    (minimalPattern W (literalMarks τ z) hM).circle.r a b ↔
      (physicalCircleSetoid (allRootsPairing p k hm W).val (literalMarks τ z)).r
        (physicalCircle τ a) (physicalCircle τ b) := by
  change (circleSetoid W.val (literalMarks τ z)).r a b ↔ _
  rw [←circleSetoid_allRootsPairing p k hm W z hk hM]
  exact circleSetoid_physicalCircle_iff (allRootsPairing p k hm W).val
    (literalMarks τ z) a b

/-- The same exact statement in the explicit raw completion coordinates. -/
theorem originalMinimalCircle_iff_completeRawPhysical {K : ℕ}
    {τ : Fin K → FramedShape} (p : Pattern τ) (k : Fin K → Fin 5)
    (hm : AllSectorMarked p k) (W : Pairing p k) (z : ∀ b,LiteralMark (τ b))
    (hk : ∀ b,CompatibleLiteralMark (τ b) (k b) (z b))
    (hM : (literalMarks τ z).Realized p) (a b : CircleOccurrence τ) :
    (minimalPattern W (literalMarks τ z) hM).circle.r a b ↔
      (physicalCircleSetoid
        (completeRawPairing τ k (completionFlip p k hm) W.val) (literalMarks τ z)).r
        (physicalCircle τ a) (physicalCircle τ b) := by
  rw [←allRootsPairing_raw_eq_completeRawPairing p k hm W]
  exact originalMinimalCircle_iff_completedPhysical p k hm W z hk hM a b

/-- This is a quotient EQUIVALENCE for the actual original minimal core;
all circle marks remain literal generators of the target relation. -/
noncomputable def originalMinimalCircleQuotientEquivCompletedPhysical {K : ℕ}
    {τ : Fin K → FramedShape} (p : Pattern τ) (k : Fin K → Fin 5)
    (hm : AllSectorMarked p k) (W : Pairing p k) (z : ∀ b,LiteralMark (τ b))
    (hk : ∀ b,CompatibleLiteralMark (τ b) (k b) (z b))
    (hM : (literalMarks τ z).Realized p) :
    Quotient (minimalPattern W (literalMarks τ z) hM).circle ≃
      Quotient (physicalCircleSetoid (allRootsPairing p k hm W).val (literalMarks τ z)) := by
  change Quotient (circleSetoid W.val (literalMarks τ z)) ≃ _
  exact (Quotient.congrRight
    (r := circleSetoid W.val (literalMarks τ z))
    (r' := circleSetoid (allRootsPairing p k hm W).val (literalMarks τ z))
    (fun _ _ => by rw [circleSetoid_allRootsPairing p k hm W z hk hM])).trans
      (circleQuotientEquivPhysical (allRootsPairing p k hm W).val (literalMarks τ z))

@[simp] theorem originalMinimalCircleQuotientEquivCompletedPhysical_mk {K : ℕ}
    {τ : Fin K → FramedShape} (p : Pattern τ) (k : Fin K → Fin 5)
    (hm : AllSectorMarked p k) (W : Pairing p k) (z : ∀ b,LiteralMark (τ b))
    (hk : ∀ b,CompatibleLiteralMark (τ b) (k b) (z b))
    (hM : (literalMarks τ z).Realized p) (a : CircleOccurrence τ) :
    originalMinimalCircleQuotientEquivCompletedPhysical p k hm W z hk hM
        (Quotient.mk (minimalPattern W (literalMarks τ z) hM).circle a)=
      Quotient.mk
        (physicalCircleSetoid (allRootsPairing p k hm W).val (literalMarks τ z))
        (physicalCircle τ a) := rfl

theorem originalMinimalCircle_natCard_eq_completedPhysical {K : ℕ}
    {τ : Fin K → FramedShape} (p : Pattern τ) (k : Fin K → Fin 5)
    (hm : AllSectorMarked p k) (W : Pairing p k) (z : ∀ b,LiteralMark (τ b))
    (hk : ∀ b,CompatibleLiteralMark (τ b) (k b) (z b))
    (hM : (literalMarks τ z).Realized p) :
    Nat.card (Quotient (minimalPattern W (literalMarks τ z) hM).circle)=
      Nat.card (Quotient
        (physicalCircleSetoid (allRootsPairing p k hm W).val (literalMarks τ z))) :=
  Nat.card_congr (originalMinimalCircleQuotientEquivCompletedPhysical p k hm W z hk hM)

/-- Actual root inflation changes neither the original generated classes
nor their effective Gaussian dimension deficit. -/
theorem completedMinimalPattern_dimensionDeficit_eq {K : ℕ}
    {τ : Fin K → FramedShape} (p : Pattern τ) (k : Fin K → Fin 5)
    (hm : AllSectorMarked p k) (W : Pairing p k) (z : ∀ b,LiteralMark (τ b))
    (hk : ∀ b,CompatibleLiteralMark (τ b) (k b) (z b))
    (hM : (literalMarks τ z).Realized p) :
    dimensionDeficit (minimalPattern (allRootsPairing p k hm W) (literalMarks τ z) hM)=
      dimensionDeficit (minimalPattern W (literalMarks τ z) hM) :=
  congrArg dimensionDeficit (minimalPattern_allRootsPairing p k hm W z hk hM)

end EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace

end
