import graph.root.pair_coordinate_sum
import graph.finite.label.single_class_merge

/-!
# Numeric

This module collects the following parts, each in its own section:

- `rooted_label_fiber_equiv`: Genuine all-label lifting of an already proved rooted equivalence
- `rooted_label_card_equiv`: The actual numeric label carrier has a unique cardinality
- `rooted_label_card_metadata`: Every original numeric label through the unique-cardinality cast
-/

/-! ## `rooted_label_fiber_equiv` -/

section

/-! # Genuine all-label lifting of an already proved rooted equivalence

The external numeric label carrier stays Fin N. A concrete equivalence
of tag sets that sends the actual root to the actual root transports all
rooted labelings, including every coincident attachment copy. Sigma
congruence lifts an already proved scalar equivalence without adding any
record or counting hypothesis.
-/

namespace EllipsoidFitting.Graph.CompressedLiftGram

abbrev NumericRootedLabels {N : ℕ} (T : Type*) (i : Fin N) (z : T):=
  {e : Fin N≃T // e i=z}

noncomputable def numericRootedLabelFiberEquiv {N : ℕ} {T U : Type*}
    (i : Fin N) (z : T) (w : U) (E : T≃U) (hz : E z=w) :
    NumericRootedLabels T i z ≃ NumericRootedLabels U i w:=
  Equiv.subtypeEquiv (Equiv.equivCongr (Equiv.refl (Fin N)) E) (fun e=>by
    change e i=z ↔ E (e i)=w
    rw [←hz]
    exact E.injective.eq_iff.symm)

@[simp] theorem numericRootedLabelFiberEquiv_apply {N : ℕ} {T U : Type*}
    (i : Fin N) (z : T) (w : U) (E : T≃U) (hz : E z=w)
    (e : NumericRootedLabels T i z) (j : Fin N) :
    (numericRootedLabelFiberEquiv i z w E hz e).val j=E (e.val j):=rfl

@[simp] theorem numericRootedLabelFiberEquiv_symm_apply {N : ℕ} {T U : Type*}
    (i : Fin N) (z : T) (w : U) (E : T≃U) (hz : E z=w)
    (e : NumericRootedLabels U i w) (j : Fin N) :
    ((numericRootedLabelFiberEquiv i z w E hz).symm e).val j=E.symm (e.val j):=rfl

noncomputable def numericRootedLabelSigmaEquiv {N : ℕ} {A B : Type*}
    (i : Fin N) (f : A≃B) (T : A→ Type*) (U : B→ Type*)
    (z : ∀a,T a) (w : ∀b,U b) (E : ∀a,T a≃U (f a))
    (hz : ∀a,E a (z a)=w (f a)) :
    (Σa : A,NumericRootedLabels (T a) i (z a)) ≃
      (Σb : B,NumericRootedLabels (U b) i (w b)):=
  Equiv.sigmaCongr f (fun a=>numericRootedLabelFiberEquiv i (z a) (w (f a)) (E a) (hz a))

@[simp] theorem numericRootedLabelSigmaEquiv_fst {N : ℕ} {A B : Type*}
    (i : Fin N) (f : A≃B) (T : A→ Type*) (U : B→ Type*)
    (z : ∀a,T a) (w : ∀b,U b) (E : ∀a,T a≃U (f a))
    (hz : ∀a,E a (z a)=w (f a))
    (a : Σa : A,NumericRootedLabels (T a) i (z a)) :
    (numericRootedLabelSigmaEquiv i f T U z w E hz a).1=f a.1:=rfl

@[simp] theorem numericRootedLabelSigmaEquiv_label {N : ℕ} {A B : Type*}
    (i : Fin N) (f : A≃B) (T : A→ Type*) (U : B→ Type*)
    (z : ∀a,T a) (w : ∀b,U b) (E : ∀a,T a≃U (f a))
    (hz : ∀a,E a (z a)=w (f a))
    (a : Σa : A,NumericRootedLabels (T a) i (z a)) (j : Fin N) :
    (numericRootedLabelSigmaEquiv i f T U z w E hz a).2.val j=E a.1 (a.2.val j):=rfl

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `rooted_label_card_equiv` -/

section

/-! # The actual numeric label carrier has a unique cardinality

A bijection with the actual tag set fixes its external Fin(L+1) carrier.
Eliminating this unique numeric index retains every label and arbitrary
dependent list payload; no label ordering subset is imposed.
-/

universe u v w
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable def sigmaUniqueIndexEquiv {I : Type u} (F : I → Type v) (i₀ : I)
    (h : ∀i,F i → i=i₀) : (Σi,F i) ≃ F i₀ where
  toFun x:=h x.1 x.2 ▸ x.2
  invFun x:=⟨i₀,x⟩
  left_inv:=by
    rintro ⟨i,x⟩
    have hi:=h i x
    subst i
    rfl
  right_inv:=by
    intro x
    rfl

 theorem numericSuccRootedLabels_index {T : Type u} [Finite T] (z : T) (L : ℕ)
    (e : NumericRootedLabels T (0 : Fin (L+1)) z) : L=Nat.card T-1:=by
  have h: L+1=Nat.card T:=by simpa only [Nat.card_fin] using Nat.card_congr e.val
  omega

noncomputable def numericSuccRootedLabelsAtCardEquiv {T : Type u} [Finite T] (z : T) :
    (ΣL : ℕ,NumericRootedLabels T (0 : Fin (L+1)) z) ≃
      NumericRootedLabels T (0 : Fin (Nat.card T-1+1)) z:=
  sigmaUniqueIndexEquiv (fun L=>NumericRootedLabels T (0 : Fin (L+1)) z)
    (Nat.card T-1) (numericSuccRootedLabels_index z)

noncomputable def numericSuccRootedLabelsEquiv {T : Type u} [Finite T] (z : T) :
    (ΣL : ℕ,NumericRootedLabels T (0 : Fin (L+1)) z) ≃ RootFixedFiniteLabels T z:=
  (numericSuccRootedLabelsAtCardEquiv z).trans (rootFixedFiniteLabelsSuccEquiv z)

noncomputable def numericSuccRootedPayloadAtCardEquiv {T : Type u} [Finite T] (z : T)
    (P : (L : ℕ) → NumericRootedLabels T (0 : Fin (L+1)) z → Type w) :
    (ΣL : ℕ,Σe : NumericRootedLabels T (0 : Fin (L+1)) z,P L e) ≃
      (Σe : NumericRootedLabels T (0 : Fin (Nat.card T-1+1)) z,P (Nat.card T-1) e):=
  sigmaUniqueIndexEquiv (fun L=>Σe : NumericRootedLabels T (0 : Fin (L+1)) z,P L e)
    (Nat.card T-1) (fun L e=>numericSuccRootedLabels_index z L e.1)

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `rooted_label_card_metadata` -/

section

/-! # Every original numeric label through the unique-cardinality cast

The actual label bijection determines the sole Fin carrier cast. Native
labels agree at every cast index, and the computed least representative
of each true segment commutes with that order-preserving cardinal cast.
-/

namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable def numericSuccRootedLabelCarrier {T : Type*} [Finite T] (z : T)
    (x : ΣL : ℕ,NumericRootedLabels T (0 : Fin (L+1)) z) : Fin (x.1+1) ≃ Fin (Nat.card T):=
  finCongr (by simpa only [Nat.card_fin] using Nat.card_congr x.2.val)

 theorem numericSuccRootedLabelsEquiv_apply {T : Type*} [Finite T] (z : T)
    (x : ΣL : ℕ,NumericRootedLabels T (0 : Fin (L+1)) z) (i : Fin (x.1+1)) :
    (numericSuccRootedLabelsEquiv z x).val (numericSuccRootedLabelCarrier z x i)=x.2.val i:=by
  rcases x with ⟨L,e⟩
  have hL:=numericSuccRootedLabels_index z L e
  subst L
  change e.val ((finCongr (rootFixedFiniteLabelCard_pred_succ z)).symm
    ((finCongr (rootFixedFiniteLabelCard_pred_succ z)) i))=e.val i
  rw [Equiv.symm_apply_apply]

 theorem numericSuccRootedLabelsEquiv_equiv {T : Type*} [Finite T] (z : T)
    (x : ΣL : ℕ,NumericRootedLabels T (0 : Fin (L+1)) z) :
    (numericSuccRootedLabelsEquiv z x).val=(numericSuccRootedLabelCarrier z x).symm.trans x.2.val:=by
  apply Equiv.ext
  intro j
  have h:=numericSuccRootedLabelsEquiv_apply z x ((numericSuccRootedLabelCarrier z x).symm j)
  simpa only [Equiv.apply_symm_apply,Equiv.trans_apply] using h

 theorem finiteLabelSegmentRepresentative_finCongr {T C : Type*} {n m : ℕ}
    (e : Fin n≃T) (s : T → C) (hs : Function.Surjective s) (h:n=m) (i : Fin n) :
    finiteLabelSegmentRepresentative ((finCongr h).symm.trans e) s hs (finCongr h i)=
      finCongr h (finiteLabelSegmentRepresentative e s hs i):=by
  subst m
  rfl

end EllipsoidFitting.Graph.CompressedLiftGram

end
