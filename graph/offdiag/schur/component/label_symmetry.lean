import graph.offdiag.schur.source.label_equiv
import graph.offdiag.schur.free.row_slots
import Mathlib.Logic.Equiv.Fin.Rotate

/-! # Exact componentwise coordinate-label symmetry of the original model

The components are generated from the actual quotient classes by the true
within-copy source embedding constraints and the original Gram two-port
constraints. Recoloring one component by a permutation preserves every
constraint, every sample label, and the SAME original raw matching.
-/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
variable {I : Type*} [Fintype I]

noncomputable local instance schurComponentQuotientFintype {α : Type*} [Finite α]
    (r : Setoid α) : Fintype (Quotient r):=Fintype.ofFinite _

inductive CoordinateConstraintStep (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) : Quotient (circleSetoid τ l s P)→ Quotient (circleSetoid τ l s P)→ Prop
  | source (b : I) (c c' : Fin ((τ b).interior+2)) : CoordinateConstraintStep τ l s P
      (Quotient.mk _ (.inl ⟨b,c⟩)) (Quotient.mk _ (.inl ⟨b,c'⟩))
  | gram (b : I) (e : Fin (l b)) : CoordinateConstraintStep τ l s P
      (Quotient.mk _ (.inr (.inl ⟨b,(e,0)⟩))) (Quotient.mk _ (.inr (.inl ⟨b,(e,1)⟩)))

def coordinateConstraintSetoid (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) : Setoid (Quotient (circleSetoid τ l s P)):=
  Relation.EqvGen.setoid (CoordinateConstraintStep τ l s P)

def coordinateConstraintClass (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) : Quotient (circleSetoid τ l s P)→ Quotient (coordinateConstraintSetoid τ l s P):=
  Quotient.mk _

omit [Fintype I] in
theorem coordinateConstraintClass_source (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) (b : I) (c c' : Fin ((τ b).interior+2)) :
    coordinateConstraintClass τ l s P (Quotient.mk _ (.inl ⟨b,c⟩))=
      coordinateConstraintClass τ l s P (Quotient.mk _ (.inl ⟨b,c'⟩)):=
  Quotient.sound (Relation.EqvGen.rel _ _ (CoordinateConstraintStep.source b c c'))

omit [Fintype I] in
theorem coordinateConstraintClass_gram (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) (b : I) (e : Fin (l b)) :
    coordinateConstraintClass τ l s P (Quotient.mk _ (.inr (.inl ⟨b,(e,0)⟩)))=
      coordinateConstraintClass τ l s P (Quotient.mk _ (.inr (.inl ⟨b,(e,1)⟩))):=
  Quotient.sound (Relation.EqvGen.rel _ _ (CoordinateConstraintStep.gram b e))

noncomputable def componentRecolor {d : ℕ} (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) (K : Quotient (coordinateConstraintSetoid τ l s P))
    (π : Equiv.Perm (Fin d)) (χ : Quotient (circleSetoid τ l s P)→ Fin d)
    (q : Quotient (circleSetoid τ l s P)) : Fin d:=
  if coordinateConstraintClass τ l s P q=K then π (χ q) else χ q

omit [Fintype I] in
theorem componentRecolor_eq_iff {d : ℕ} (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) (K : Quotient (coordinateConstraintSetoid τ l s P))
    (π : Equiv.Perm (Fin d)) (χ : Quotient (circleSetoid τ l s P)→ Fin d)
    (q q' : Quotient (circleSetoid τ l s P))
    (h : coordinateConstraintClass τ l s P q=coordinateConstraintClass τ l s P q') :
    componentRecolor τ l s P K π χ q=componentRecolor τ l s P K π χ q' ↔χ q=χ q':=by
  unfold componentRecolor
  rw [h]
  by_cases hk : coordinateConstraintClass τ l s P q'=K
  · simp only [hk,ite_true]
    exact π.injective.eq_iff
  · simp only [hk,ite_false]

noncomputable def recolorGeneratedLabels {d m : ℕ} (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) (K : Quotient (coordinateConstraintSetoid τ l s P))
    (π : Equiv.Perm (Fin d)) (X : GeneratedLabels τ l s P d m) : GeneratedLabels τ l s P d m where
  row:=X.row
  circle:=componentRecolor τ l s P K π X.circle
  sourceRow_injective:=X.sourceRow_injective
  sourceCircle_injective:=by
    intro b c c' he
    apply X.sourceCircle_injective b
    exact (componentRecolor_eq_iff τ l s P K π X.circle _ _
      (coordinateConstraintClass_source τ l s P b c c')).mp he
  gram_distinct:=by
    intro b e he
    apply X.gram_distinct b e
    exact (componentRecolor_eq_iff τ l s P K π X.circle _ _
      (coordinateConstraintClass_gram τ l s P b e)).mp he

noncomputable def generatedLabelsRecolorEquiv {d m : ℕ} (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) (K : Quotient (coordinateConstraintSetoid τ l s P))
    (π : Equiv.Perm (Fin d)) : Equiv.Perm (GeneratedLabels τ l s P d m) where
  toFun:=recolorGeneratedLabels τ l s P K π
  invFun:=recolorGeneratedLabels τ l s P K π.symm
  left_inv X:=by
    refine GeneratedLabels.ext ?_ ?_
    · rfl
    · funext q
      change componentRecolor τ l s P K π.symm (componentRecolor τ l s P K π X.circle) q=X.circle q
      unfold componentRecolor
      by_cases h : coordinateConstraintClass τ l s P q=K <;> simp [h]
  right_inv X:=by
    refine GeneratedLabels.ext ?_ ?_
    · rfl
    · funext q
      change componentRecolor τ l s P K π (componentRecolor τ l s P K π.symm X.circle) q=X.circle q
      unfold componentRecolor
      by_cases h : coordinateConstraintClass τ l s P q=K <;> simp [h]

omit [Fintype I] in
@[simp] theorem generatedLabelsRecolorEquiv_row {d m : ℕ} (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) (K : Quotient (coordinateConstraintSetoid τ l s P))
    (π : Equiv.Perm (Fin d)) (X : GeneratedLabels τ l s P d m) :
    (generatedLabelsRecolorEquiv τ l s P K π X).row=X.row:=rfl

omit [Fintype I] in
@[simp] theorem generatedLabelsRecolorEquiv_circle {d m : ℕ} (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) (K : Quotient (coordinateConstraintSetoid τ l s P))
    (π : Equiv.Perm (Fin d)) (X : GeneratedLabels τ l s P d m)
    (q : Quotient (circleSetoid τ l s P)) :
    (generatedLabelsRecolorEquiv τ l s P K π X).circle q=
      if coordinateConstraintClass τ l s P q=K then π (X.circle q) else X.circle q:=rfl

/-- The class and raw matching remain fixed under every coordinate action. -/
theorem generatedLabelsRecolor_sum_comp {d m : ℕ} (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) (K : Quotient (coordinateConstraintSetoid τ l s P))
    (π : Equiv.Perm (Fin d)) (f : GeneratedLabels τ l s P d m→ℝ) :
    (∑X : GeneratedLabels τ l s P d m,f (generatedLabelsRecolorEquiv τ l s P K π X))=
      ∑X : GeneratedLabels τ l s P d m,f X:=
  Equiv.sum_comp (generatedLabelsRecolorEquiv τ l s P K π) f

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
