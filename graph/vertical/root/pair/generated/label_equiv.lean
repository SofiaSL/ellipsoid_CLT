import graph.vertical.root.pair.gram.generated_kernels
import Mathlib.Data.Fintype.EquivFin

/-!
# Label equiv

This module collects the following parts, each in its own section:

- `finite_labels`: Finite labels for the genuine generated physical minimum
- `label_equiv`: Exact numeric label regrouping at the same generated Wick minimum
-/

/-! ## `finite_labels` -/

section

/-! # Finite labels for the genuine generated physical minimum

The labels enumerate the mate-generated quotient, rather than the full
numerical kernel. The source embeddings follow from the unchanged actual
Wick witness. Reinterpreting that witness at these labels retains every
original slot and every original mate.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite
variable {B : Type*} [Fintype B] {d m : ℕ}

noncomputable def generatedQuotientFin {α : Type*} [Finite α] (r : Setoid α) :
    Quotient r ≃ Fin (Nat.card (Quotient r)) := by
  letI : Fintype (Quotient r) := Fintype.ofFinite _
  exact (Fintype.equivFin _).trans (finCongr Nat.card_eq_fintype_card.symm)

noncomputable def generatedRowCount (τ : B → FramedShape) (k : B → Fin 3)
    (l : B → ℕ) (P : RawPairing τ k l) : ℕ :=
  Nat.card (Quotient (generatedRowSetoid τ k l P))

noncomputable def generatedCircleCount (τ : B → FramedShape) (k : B → Fin 3)
    (l : B → ℕ) (next : B → B) (P : RawPairing τ k l) : ℕ :=
  Nat.card (Quotient (generatedCircleSetoid τ k l next P))

noncomputable def generatedFiniteRowLabel (τ : B → FramedShape) (k : B → Fin 3)
    (l : B → ℕ) (P : RawPairing τ k l) (x : PhysicalRow τ l) :
    Fin (generatedRowCount τ k l P) :=
  generatedQuotientFin (generatedRowSetoid τ k l P) (Quotient.mk _ x)

noncomputable def generatedFiniteCircleLabel (τ : B → FramedShape) (k : B → Fin 3)
    (l : B → ℕ) (next : B → B) (P : RawPairing τ k l) (x : PhysicalCircle τ l) :
    Fin (generatedCircleCount τ k l next P) :=
  generatedQuotientFin (generatedCircleSetoid τ k l next P) (Quotient.mk _ x)

 theorem generatedFiniteRowLabel_eq_iff (τ : B → FramedShape) (k : B → Fin 3)
    (l : B → ℕ) (P : RawPairing τ k l) (x y : PhysicalRow τ l) :
    generatedFiniteRowLabel τ k l P x=generatedFiniteRowLabel τ k l P y ↔
      (generatedRowSetoid τ k l P).r x y := by
  constructor
  · intro h
    exact Quotient.exact ((generatedQuotientFin _).injective h)
  · intro h
    exact congrArg (generatedQuotientFin _) (Quotient.sound h)

 theorem generatedFiniteCircleLabel_eq_iff (τ : B → FramedShape) (k : B → Fin 3)
    (l : B → ℕ) (next : B → B) (P : RawPairing τ k l) (x y : PhysicalCircle τ l) :
    generatedFiniteCircleLabel τ k l next P x=generatedFiniteCircleLabel τ k l next P y ↔
      (generatedCircleSetoid τ k l next P).r x y := by
  constructor
  · intro h
    exact Quotient.exact ((generatedQuotientFin _).injective h)
  · intro h
    exact congrArg (generatedQuotientFin _) (Quotient.sound h)

noncomputable def generatedFiniteWalkRows (τ : B → FramedShape) (k : B → Fin 3)
    (l : B → ℕ) (P : RawPairing τ k l) (b : B) (a : Fin (l b+1)) :
    Fin (generatedRowCount τ k l P) :=
  generatedFiniteRowLabel τ k l P (Sum.inr ⟨b,a⟩)

noncomputable def generatedFiniteGramCircles (τ : B → FramedShape) (k : B → Fin 3)
    (l : B → ℕ) (next : B → B) (P : RawPairing τ k l) (b : B) (e : Fin (l b)) :
    Fin (generatedCircleCount τ k l next P) × Fin (generatedCircleCount τ k l next P) :=
  (generatedFiniteCircleLabel τ k l next P (Sum.inr (Sum.inr ⟨b,e,0⟩)),
    generatedFiniteCircleLabel τ k l next P (Sum.inr (Sum.inr ⟨b,e,1⟩)))

noncomputable def generatedFiniteOuterLeft (τ : B → FramedShape) (k : B → Fin 3)
    (l : B → ℕ) (next : B → B) (P : RawPairing τ k l) (b : B) :
    Fin (generatedCircleCount τ k l next P) :=
  generatedFiniteCircleLabel τ k l next P (Sum.inr (Sum.inl (b,0)))

noncomputable def generatedFiniteOuterRight (τ : B → FramedShape) (k : B → Fin 3)
    (l : B → ℕ) (next : B → B) (P : RawPairing τ k l) (b : B) :
    Fin (generatedCircleCount τ k l next P) :=
  generatedFiniteCircleLabel τ k l next P (Sum.inr (Sum.inl (b,1)))

 theorem generatedFinite_trace (τ : B → FramedShape) (k : B → Fin 3)
    (l : B → ℕ) (next : B → B) (P : RawPairing τ k l) (b : B) :
    generatedFiniteOuterRight τ k l next P b=
      generatedFiniteOuterLeft τ k l next P (next b) :=
  (generatedFiniteCircleLabel_eq_iff τ k l next P _ _).mpr
    (generatedCircleSetoid_trace τ k l next P b)

section Actual
variable (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
  (S : ∀ b, Fin ((τ b).squares+1) ↪ Fin m)
  (C : ∀ b, Fin ((τ b).interior+4) ↪ Fin d)
  (A : ∀ b, Fin (l b+1) → Fin m) (D : ∀ b, Fin (l b) → Fin d × Fin d)
  (i j : B → Fin d)
  (W : GlobalNumericPairing (productDegree τ k l)
    (productCoordinate τ l S C (walkOutput l A) i j (fun b => pathLabels (A b) (D b))))

noncomputable def generatedFiniteSourceRows
    (hanchor : ∀ b, A b (Fin.last (l b))=S b 0) (b : B) :
    Fin ((τ b).squares+1) ↪ Fin (generatedRowCount τ k l W.val) where
  toFun a := generatedFiniteRowLabel τ k l W.val (protectedSourcePhysicalRow τ l b a)
  inj' := (generatedQuotientFin _).injective.comp
    (generatedSourceRowClass_injective τ k l S C A D i j W hanchor b)

noncomputable def generatedFiniteSourceCircles (next : B → B)
    (htrace : ∀ b, j b=i (next b)) (b : B) :
    Fin ((τ b).interior+4) ↪ Fin (generatedCircleCount τ k l next W.val) where
  toFun a := generatedFiniteCircleLabel τ k l next W.val (Sum.inl ⟨b,a⟩)
  inj' := (generatedQuotientFin _).injective.comp
    (generatedSourceCircleClass_injective τ k l S C A D i j W next htrace b)

 theorem generatedFinite_anchor (hanchor : ∀ b, A b (Fin.last (l b))=S b 0) (b : B) :
    generatedFiniteWalkRows τ k l W.val b (Fin.last (l b))=
      generatedFiniteSourceRows τ k l S C A D i j W hanchor b 0 := rfl

 theorem generatedFinite_rowLabel (hanchor : ∀ b, A b (Fin.last (l b))=S b 0)
    (x : PhysicalRow τ l) :
    rowLabel τ l (generatedFiniteSourceRows τ k l S C A D i j W hanchor)
      (generatedFiniteWalkRows τ k l W.val) x=generatedFiniteRowLabel τ k l W.val x := by
  cases x <;> rfl

 theorem generatedFinite_circleLabel (next : B → B) (htrace : ∀ b, j b=i (next b))
    (x : PhysicalCircle τ l) :
    circleLabel τ l (generatedFiniteSourceCircles τ k l S C A D i j W next htrace)
      (generatedFiniteGramCircles τ k l next W.val)
      (generatedFiniteOuterLeft τ k l next W.val)
      (generatedFiniteOuterRight τ k l next W.val) x=
        generatedFiniteCircleLabel τ k l next W.val x := by
  cases x with
  | inl x => rfl
  | inr x =>
    cases x with
    | inl x =>
      rcases x with ⟨b,u⟩
      fin_cases u <;> rfl
    | inr x =>
      rcases x with ⟨b,e,u⟩
      fin_cases u <;> rfl

noncomputable def generatedFiniteCoordinate
    (hanchor : ∀ b, A b (Fin.last (l b))=S b 0) (next : B → B)
    (htrace : ∀ b, j b=i (next b)) :
    ProductFactor τ l → Fin (generatedRowCount τ k l W.val) ×
      Fin (generatedCircleCount τ k l next W.val) :=
  productCoordinate τ l (generatedFiniteSourceRows τ k l S C A D i j W hanchor)
    (generatedFiniteSourceCircles τ k l S C A D i j W next htrace)
    (walkOutput l (generatedFiniteWalkRows τ k l W.val))
    (generatedFiniteOuterLeft τ k l next W.val) (generatedFiniteOuterRight τ k l next W.val)
    (fun b => pathLabels (generatedFiniteWalkRows τ k l W.val b)
      (generatedFiniteGramCircles τ k l next W.val b))

 theorem generatedFiniteCoordinate_fst
    (hanchor : ∀ b, A b (Fin.last (l b))=S b 0) (next : B → B)
    (htrace : ∀ b, j b=i (next b)) (f : ProductFactor τ l) :
    (generatedFiniteCoordinate τ k l S C A D i j W hanchor next htrace f).1=
      generatedFiniteRowLabel τ k l W.val (factorRow τ l f) :=
  (rowLabel_factorRow τ l _ _ _ _ _ _ (generatedFinite_anchor τ k l S C A D i j W hanchor) f).symm.trans
    (generatedFinite_rowLabel τ k l S C A D i j W hanchor _)

 theorem generatedFiniteCoordinate_snd
    (hanchor : ∀ b, A b (Fin.last (l b))=S b 0) (next : B → B)
    (htrace : ∀ b, j b=i (next b)) (f : ProductFactor τ l) :
    (generatedFiniteCoordinate τ k l S C A D i j W hanchor next htrace f).2=
      generatedFiniteCircleLabel τ k l next W.val (factorCircle τ l f) :=
  (circleLabel_factorCircle τ l _ _ _ _ _ _ f).symm.trans
    (generatedFinite_circleLabel τ k l S C A D i j W next htrace _)

/-- The canonical generated-minimum labels change no original mate. -/
noncomputable def generatedFinitePairing
    (hanchor : ∀ b, A b (Fin.last (l b))=S b 0) (next : B → B)
    (htrace : ∀ b, j b=i (next b)) :
    GlobalNumericPairing (productDegree τ k l)
      (generatedFiniteCoordinate τ k l S C A D i j W hanchor next htrace) := by
  refine ⟨W.val,?_⟩
  intro z
  apply Prod.ext
  · rw [generatedFiniteCoordinate_fst,generatedFiniteCoordinate_fst]
    exact (generatedFiniteRowLabel_eq_iff τ k l W.val _ _).mpr
      (generatedRowSetoid_mate τ k l W.val z)
  · rw [generatedFiniteCoordinate_snd,generatedFiniteCoordinate_snd]
    exact (generatedFiniteCircleLabel_eq_iff τ k l next W.val _ _).mpr
      (generatedCircleSetoid_mate τ k l next W.val z)

 theorem generatedFinitePairing_raw
    (hanchor : ∀ b, A b (Fin.last (l b))=S b 0) (next : B → B)
    (htrace : ∀ b, j b=i (next b)) :
    (generatedFinitePairing τ k l S C A D i j W hanchor next htrace).val=W.val := rfl

 theorem generatedFiniteGramCircles_distinct (next : B → B)
    (htrace : ∀ b, j b=i (next b)) (b : B) (e : Fin (l b))
    (hne : (D b e).1≠(D b e).2) :
    (generatedFiniteGramCircles τ k l next W.val b e).1≠
      (generatedFiniteGramCircles τ k l next W.val b e).2 := by
  intro h
  apply generatedGramCircle_ports_ne τ k l S C A D i j W next htrace b e hne
  exact (generatedQuotientFin _).injective h

 theorem generatedFiniteOuter_distinct (next : B → B)
    (htrace : ∀ b, j b=i (next b)) (b : B) (hne : i b≠j b) :
    generatedFiniteOuterLeft τ k l next W.val b≠generatedFiniteOuterRight τ k l next W.val b := by
  intro h
  apply generatedOuterCircle_ports_ne τ k l S C A D i j W next htrace b hne
  exact (generatedQuotientFin _).injective h
end Actual

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `label_equiv` -/

section

/-! # Exact numeric label regrouping at the same generated Wick minimum

Generated class labels may coincide on unrelated classes. Only original
within-copy source injections and the actual unequal Gram/outer ports are
required. The finite equivalence keeps the raw matching fixed throughout.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite
variable {B : Type*} [Fintype B]

noncomputable local instance generatedLabelQuotientFintype {α : Type*} [Finite α]
    (r : Setoid α) : Fintype (Quotient r) := Fintype.ofFinite _

structure GeneratedClassLabels (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (next : B → B) (P : RawPairing τ k l) (d m : ℕ) where
  row : Quotient (generatedRowSetoid τ k l P) → Fin m
  circle : Quotient (generatedCircleSetoid τ k l next P) → Fin d
  sourceRow_injective : ∀ b, Function.Injective (fun a => row (generatedSourceRowClass τ k l P b a))
  sourceCircle_injective : ∀ b,
    Function.Injective (fun a => circle (generatedSourceCircleClass τ k l next P b a))
  outer_distinct : ∀ b,
    circle (Quotient.mk _ (Sum.inr (Sum.inl (b,0))))≠
      circle (Quotient.mk _ (Sum.inr (Sum.inl (b,1))))
  gram_distinct : ∀ b (e : Fin (l b)),
    circle (Quotient.mk _ (Sum.inr (Sum.inr ⟨b,e,0⟩)))≠
      circle (Quotient.mk _ (Sum.inr (Sum.inr ⟨b,e,1⟩)))

structure SameRawNumericLabels (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (next : B → B) (P : RawPairing τ k l) (d m : ℕ) where
  sourceRows : ∀ b, Fin ((τ b).squares+1) ↪ Fin m
  sourceCircles : ∀ b, Fin ((τ b).interior+4) ↪ Fin d
  walkRows : ∀ b, Fin (l b+1) → Fin m
  gramCircles : ∀ b, Fin (l b) → Fin d × Fin d
  outerLeft : B → Fin d
  outerRight : B → Fin d
  anchor : ∀ b, walkRows b (Fin.last (l b))=sourceRows b 0
  trace : ∀ b, outerRight b=outerLeft (next b)
  outer_distinct : ∀ b, outerLeft b≠outerRight b
  gram_distinct : ∀ b e, (gramCircles b e).1≠(gramCircles b e).2
  preserving : ∀ z : GlobalSlots (productDegree τ k l),
    productCoordinate τ l sourceRows sourceCircles (walkOutput l walkRows) outerLeft outerRight
      (fun b => pathLabels (walkRows b) (gramCircles b)) (P.val z).1=
    productCoordinate τ l sourceRows sourceCircles (walkOutput l walkRows) outerLeft outerRight
      (fun b => pathLabels (walkRows b) (gramCircles b)) z.1

section Fixed
variable {τ : B → FramedShape} {k : B → Fin 3} {l : B → ℕ}
  {next : B → B} {P : RawPairing τ k l} {d m : ℕ}

omit [Fintype B] in
@[ext] theorem GeneratedClassLabels.ext {X Y : GeneratedClassLabels τ k l next P d m}
    (hr : X.row=Y.row) (hc : X.circle=Y.circle) : X=Y := by
  cases X
  cases Y
  cases hr
  cases hc
  rfl

omit [Fintype B] in
@[ext] theorem SameRawNumericLabels.ext {X Y : SameRawNumericLabels τ k l next P d m}
    (hS : X.sourceRows=Y.sourceRows) (hC : X.sourceCircles=Y.sourceCircles)
    (hA : X.walkRows=Y.walkRows) (hD : X.gramCircles=Y.gramCircles)
    (hi : X.outerLeft=Y.outerLeft) (hj : X.outerRight=Y.outerRight) : X=Y := by
  cases X
  cases Y
  cases hS
  cases hC
  cases hA
  cases hD
  cases hi
  cases hj
  rfl

noncomputable instance generatedClassLabelsFintype : Fintype (GeneratedClassLabels τ k l next P d m) :=
  Fintype.ofInjective (fun X => (X.row,X.circle)) (fun _ _ h =>
    GeneratedClassLabels.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

noncomputable instance sameRawNumericLabelsFintype : Fintype (SameRawNumericLabels τ k l next P d m) :=
  Fintype.ofInjective (fun X =>
    (X.sourceRows,X.sourceCircles,X.walkRows,X.gramCircles,X.outerLeft,X.outerRight)) (by
      intro X Y h
      have hS := congrArg Prod.fst h
      have hC := congrArg (fun a => a.2.1) h
      have hA := congrArg (fun a => a.2.2.1) h
      have hD := congrArg (fun a => a.2.2.2.1) h
      have hi := congrArg (fun a => a.2.2.2.2.1) h
      have hj := congrArg (fun a => a.2.2.2.2.2) h
      exact SameRawNumericLabels.ext hS hC hA hD hi hj)

noncomputable def GeneratedClassLabels.sourceRows (X : GeneratedClassLabels τ k l next P d m)
    (b : B) : Fin ((τ b).squares+1) ↪ Fin m :=
  ⟨fun a => X.row (generatedSourceRowClass τ k l P b a),X.sourceRow_injective b⟩

noncomputable def GeneratedClassLabels.sourceCircles (X : GeneratedClassLabels τ k l next P d m)
    (b : B) : Fin ((τ b).interior+4) ↪ Fin d :=
  ⟨fun a => X.circle (generatedSourceCircleClass τ k l next P b a),X.sourceCircle_injective b⟩

noncomputable def GeneratedClassLabels.walkRows (X : GeneratedClassLabels τ k l next P d m)
    (b : B) (a : Fin (l b+1)) : Fin m := X.row (Quotient.mk _ (Sum.inr ⟨b,a⟩))

noncomputable def GeneratedClassLabels.gramCircles (X : GeneratedClassLabels τ k l next P d m)
    (b : B) (e : Fin (l b)) : Fin d × Fin d :=
  (X.circle (Quotient.mk _ (Sum.inr (Sum.inr ⟨b,e,0⟩))),
    X.circle (Quotient.mk _ (Sum.inr (Sum.inr ⟨b,e,1⟩))))

noncomputable def GeneratedClassLabels.outerLeft (X : GeneratedClassLabels τ k l next P d m)
    (b : B) : Fin d := X.circle (Quotient.mk _ (Sum.inr (Sum.inl (b,0))))

noncomputable def GeneratedClassLabels.outerRight (X : GeneratedClassLabels τ k l next P d m)
    (b : B) : Fin d := X.circle (Quotient.mk _ (Sum.inr (Sum.inl (b,1))))

omit [Fintype B] in
 theorem GeneratedClassLabels.anchor (X : GeneratedClassLabels τ k l next P d m) (b : B) :
    X.walkRows b (Fin.last (l b))=X.sourceRows b 0 := rfl

omit [Fintype B] in
 theorem GeneratedClassLabels.trace (X : GeneratedClassLabels τ k l next P d m) (b : B) :
    X.outerRight b=X.outerLeft (next b) :=
  congrArg X.circle (Quotient.sound (generatedCircleSetoid_trace τ k l next P b))

omit [Fintype B] in
 theorem GeneratedClassLabels.rowLabel (X : GeneratedClassLabels τ k l next P d m)
    (x : PhysicalRow τ l) : rowLabel τ l X.sourceRows X.walkRows x=X.row (Quotient.mk _ x) := by
  cases x <;> rfl

omit [Fintype B] in
 theorem GeneratedClassLabels.circleLabel (X : GeneratedClassLabels τ k l next P d m)
    (x : PhysicalCircle τ l) :
    circleLabel τ l X.sourceCircles X.gramCircles X.outerLeft X.outerRight x=
      X.circle (Quotient.mk _ x) := by
  cases x with
  | inl x => rfl
  | inr x =>
    cases x with
    | inl x => rcases x with ⟨b,u⟩; fin_cases u <;> rfl
    | inr x => rcases x with ⟨b,e,u⟩; fin_cases u <;> rfl

noncomputable def GeneratedClassLabels.toNumeric (X : GeneratedClassLabels τ k l next P d m) :
    SameRawNumericLabels τ k l next P d m where
  sourceRows := X.sourceRows
  sourceCircles := X.sourceCircles
  walkRows := X.walkRows
  gramCircles := X.gramCircles
  outerLeft := X.outerLeft
  outerRight := X.outerRight
  anchor := X.anchor
  trace := X.trace
  outer_distinct := X.outer_distinct
  gram_distinct := X.gram_distinct
  preserving := by
    intro z
    apply Prod.ext
    · rw [←rowLabel_factorRow τ l X.sourceRows X.sourceCircles X.walkRows X.gramCircles
        X.outerLeft X.outerRight X.anchor,←rowLabel_factorRow τ l X.sourceRows X.sourceCircles
        X.walkRows X.gramCircles X.outerLeft X.outerRight X.anchor,X.rowLabel,X.rowLabel]
      exact congrArg X.row (Quotient.sound (generatedRowSetoid_mate τ k l P z))
    · rw [←circleLabel_factorCircle τ l X.sourceRows X.sourceCircles X.walkRows X.gramCircles
        X.outerLeft X.outerRight,←circleLabel_factorCircle τ l X.sourceRows X.sourceCircles
        X.walkRows X.gramCircles X.outerLeft X.outerRight,X.circleLabel,X.circleLabel]
      exact congrArg X.circle (Quotient.sound (generatedCircleSetoid_mate τ k l next P z))

noncomputable def SameRawNumericLabels.pairing (X : SameRawNumericLabels τ k l next P d m) :
    GlobalNumericPairing (productDegree τ k l)
      (productCoordinate τ l X.sourceRows X.sourceCircles (walkOutput l X.walkRows)
        X.outerLeft X.outerRight (fun b => pathLabels (X.walkRows b) (X.gramCircles b))) :=
  ⟨P,X.preserving⟩

noncomputable def SameRawNumericLabels.rowClassLabels (X : SameRawNumericLabels τ k l next P d m) :
    Quotient (generatedRowSetoid τ k l P) → Fin m :=
  Quotient.lift (rowLabel τ l X.sourceRows X.walkRows)
    (fun _ _ h => generatedRowSetoid_le_numeric τ k l X.sourceRows X.sourceCircles
      X.walkRows X.gramCircles X.outerLeft X.outerRight X.pairing X.anchor h)

noncomputable def SameRawNumericLabels.circleClassLabels (X : SameRawNumericLabels τ k l next P d m) :
    Quotient (generatedCircleSetoid τ k l next P) → Fin d :=
  Quotient.lift (circleLabel τ l X.sourceCircles X.gramCircles X.outerLeft X.outerRight)
    (fun _ _ h => generatedCircleSetoid_le_numeric τ k l X.sourceRows X.sourceCircles
      X.walkRows X.gramCircles X.outerLeft X.outerRight X.pairing next X.trace h)

omit [Fintype B] in
 theorem SameRawNumericLabels.rowClassLabels_source (X : SameRawNumericLabels τ k l next P d m)
    (b : B) (a : Fin ((τ b).squares+1)) :
    X.rowClassLabels (generatedSourceRowClass τ k l P b a)=X.sourceRows b a :=
  protectedSourcePhysicalRow_label τ l X.sourceRows X.walkRows X.anchor b a

omit [Fintype B] in
omit [Fintype B] in
noncomputable def SameRawNumericLabels.toGenerated (X : SameRawNumericLabels τ k l next P d m) :
    GeneratedClassLabels τ k l next P d m where
  row := X.rowClassLabels
  circle := X.circleClassLabels
  sourceRow_injective := by
    intro b a c h
    change X.rowClassLabels (generatedSourceRowClass τ k l P b a)=
      X.rowClassLabels (generatedSourceRowClass τ k l P b c) at h
    rw [X.rowClassLabels_source,X.rowClassLabels_source] at h
    exact (X.sourceRows b).injective h
  sourceCircle_injective := by
    intro b a c h
    exact (X.sourceCircles b).injective h
  outer_distinct := X.outer_distinct
  gram_distinct := X.gram_distinct

 omit [Fintype B] in
 theorem SameRawNumericLabels.toGenerated_toNumeric (X : SameRawNumericLabels τ k l next P d m) :
    X.toGenerated.toNumeric=X := by
  apply SameRawNumericLabels.ext
  · funext b
    apply Function.Embedding.ext
    intro a
    exact X.rowClassLabels_source b a
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

 omit [Fintype B] in
 theorem GeneratedClassLabels.toNumeric_toGenerated (X : GeneratedClassLabels τ k l next P d m) :
    X.toNumeric.toGenerated=X := by
  apply GeneratedClassLabels.ext
  · funext R
    refine Quotient.inductionOn R ?_
    intro x
    exact X.rowLabel x
  · funext C
    refine Quotient.inductionOn C ?_
    intro x
    exact X.circleLabel x

noncomputable def sameRawGeneratedLabelEquiv :
    SameRawNumericLabels τ k l next P d m ≃ GeneratedClassLabels τ k l next P d m where
  toFun := SameRawNumericLabels.toGenerated
  invFun := GeneratedClassLabels.toNumeric
  left_inv := SameRawNumericLabels.toGenerated_toNumeric
  right_inv := GeneratedClassLabels.toNumeric_toGenerated

 omit [Fintype B] in
 theorem sameRawGeneratedLabels_card :
    Nat.card (SameRawNumericLabels τ k l next P d m)=Nat.card (GeneratedClassLabels τ k l next P d m) :=
  Nat.card_congr sameRawGeneratedLabelEquiv

omit [Fintype B] in
 theorem SameRawNumericLabels.pairing_raw (X : SameRawNumericLabels τ k l next P d m) :
    X.pairing.val=P := rfl
end Fixed

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
