import graph.finite.incidence
import graph.wick.matching_edge_chart

/-!
# Fiber uncut row label

This module collects the following parts, each in its own section:

- `endpoint_branch_capacity`: Original two-port matching excludes singleton endpoint colors
- `fiber_quotient_equiv`: Original matching components through a genuine two-slot fiber map
- `fiber_row_quotient`: Joining all genuine fibers of a surjective row map recovers precisely its original mate-generated row quotient. The transition matching only moves inside one physical row, so contributes no extra row 
- `fiber_uncut_row_label`: A genuine uncut matching-fiber class has one row label
-/

/-! ## `endpoint_branch_capacity` -/

section

/-! # Original two-port matching excludes singleton endpoint colors

A mate preserving endpoint color and moving to a different endpoint
cannot remain in a one-endpoint color fiber. Combined with exact literal
incidence degrees this gives the sharp row-fiber branch capacity.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.FiniteIncidence

 theorem endpointColor_fiber_ne_one {A C : Type*} [Fintype A]
    (P : Wick.Pairing (id : A×Fin 2 → A×Fin 2)) (color : A → C)
    (hcolor : ∀z,color (P.val z).1=color z.1)
    (hmove : ∀z,(P.val z).1≠z.1) (c : C) :
    Nat.card {a : A // color a=c}≠1 := by
  intro h
  obtain ⟨a,ha⟩:=Nat.card_eq_one_iff_exists.mp h
  let z : A×Fin 2:=(a.val,0)
  let b : {a : A // color a=c}:=⟨(P.val z).1,(hcolor z).trans a.property⟩
  exact hmove z (congrArg Subtype.val (ha b))

 theorem endpointColor_fiber_card_ge_two {A C : Type*} [Fintype A]
    (P : Wick.Pairing (id : A×Fin 2 → A×Fin 2)) (color : A → C)
    (hcolor : ∀z,color (P.val z).1=color z.1)
    (hmove : ∀z,(P.val z).1≠z.1) (a : A) :
    2 ≤ Nat.card {b : A // color b=color a} := by
  have hp : 0< Nat.card {b : A // color b=color a}:=by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_pos_iff.mpr ⟨⟨a,rfl⟩⟩
  have hn:=endpointColor_fiber_ne_one P color hcolor hmove (color a)
  omega

 theorem branch_capacity_of_min_degree_two {V E : Type*} [Fintype V] [Fintype E]
    (left right : E → V) (hmin : ∀v,2 ≤ incidenceDegree left right v)
    (hv : 2 ≤ Nat.card V) :
    incidenceBranchCost left right ≤ 2*(Nat.card E-2) := by
  have hL : leafVertices left right=∅:=by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v h
    have hd:=(Finset.mem_filter.mp h).2
    have hm:=hmin v
    omega
  have hI : isolatedVertices left right=∅:=by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v h
    have hd:=(Finset.mem_filter.mp h).2
    have hm:=hmin v
    omega
  have h:=incidenceDegree_ledger left right
  rw [hL,hI,Finset.card_empty,mul_zero,add_zero,add_zero] at h
  omega

end EllipsoidFitting.Graph.FiniteIncidence

end

/-! ## `fiber_quotient_equiv` -/

section

/-! # Original matching components through a genuine two-slot fiber map

The image quotient consists of the unchanged two-matching slot components
and the actual empty physical fibers, each kept as its own isolated class.
Both inverse maps use only original slots and the exact fiber matching.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.MatchingFiber
open MatchingEdges FiniteIncidence
variable {X Y : Type*}

abbrev pairSetoid (P Q : Wick.Pairing (id : X→ X)) : Setoid X :=
  matchingSetoid P ⊔ matchingSetoid Q

def imageSetoid (P : Wick.Pairing (id : X→ X)) (f : X→ Y) : Setoid Y :=
  componentSetoid (fun x=>f (P.val x)) f

noncomputable def fiberLabel (P Q : Wick.Pairing (id : X→ X)) (f : X→ Y) (y : Y) :
    Quotient (pairSetoid P Q) ⊕ {y : Y // y∉Set.range f} :=
  if h : y∈Set.range f then Sum.inl (Quotient.mk _ (Classical.choose h)) else Sum.inr ⟨y,h⟩

 theorem fiberLabel_image (P Q : Wick.Pairing (id : X→ X)) (f : X→ Y)
    (hf : ∀x y,f x=f y ↔ (matchingSetoid Q).r x y) (x : X) :
    fiberLabel P Q f (f x)=Sum.inl (Quotient.mk (pairSetoid P Q) x) := by
  have hx : f x∈Set.range f := ⟨x,rfl⟩
  rw [fiberLabel,dite_eq_left hx]
  apply congrArg Sum.inl
  have hle : matchingSetoid Q ≤ pairSetoid P Q := le_sup_right
  exact Quotient.sound (hle ((hf _ _).mp (Classical.choose_spec hx)))

 theorem pairSetoid_le_image (P Q : Wick.Pairing (id : X→ X)) (f : X→ Y)
    (hf : ∀x y,f x=f y ↔ (matchingSetoid Q).r x y) :
    pairSetoid P Q ≤ Setoid.ker (fun x=>Quotient.mk (imageSetoid P f) (f x)) := by
  apply sup_le
  · intro x y h
    rcases h with h|h
    · exact congrArg (fun x=>Quotient.mk (imageSetoid P f) (f x)) h
    · rw [h]
      exact Quotient.sound (Relation.EqvGen.rel _ _ (EdgeStep.edge y))
  · intro x y h
    exact congrArg (Quotient.mk (imageSetoid P f)) ((hf x y).mpr h)

 theorem imageSetoid_le_fiberLabel (P Q : Wick.Pairing (id : X→ X)) (f : X→ Y)
    (hf : ∀x y,f x=f y ↔ (matchingSetoid Q).r x y) :
    imageSetoid P f ≤ Setoid.ker (fiberLabel P Q f) := by
  apply Setoid.eqvGen_le
  intro a b h
  cases h with
  | edge x =>
    change fiberLabel P Q f (f (P.val x))=fiberLabel P Q f (f x)
    rw [fiberLabel_image P Q f hf,fiberLabel_image P Q f hf]
    apply congrArg Sum.inl
    have hle : matchingSetoid P ≤ pairSetoid P Q := le_sup_left
    exact Quotient.sound (hle (Or.inr rfl))

noncomputable def imageToParts (P Q : Wick.Pairing (id : X→ X)) (f : X→ Y)
    (hf : ∀x y,f x=f y ↔ (matchingSetoid Q).r x y) :
    Quotient (imageSetoid P f)→ Quotient (pairSetoid P Q) ⊕ {y : Y // y∉Set.range f} :=
  Quotient.lift (fiberLabel P Q f) (fun _ _ h=>imageSetoid_le_fiberLabel P Q f hf h)

noncomputable def slotsToImage (P Q : Wick.Pairing (id : X→ X)) (f : X→ Y)
    (hf : ∀x y,f x=f y ↔ (matchingSetoid Q).r x y) :
    Quotient (pairSetoid P Q)→ Quotient (imageSetoid P f) :=
  Quotient.map f (fun _ _ h=>Quotient.exact (pairSetoid_le_image P Q f hf h))

noncomputable def partsToImage (P Q : Wick.Pairing (id : X→ X)) (f : X→ Y)
    (hf : ∀x y,f x=f y ↔ (matchingSetoid Q).r x y) :
    Quotient (pairSetoid P Q) ⊕ {y : Y // y∉Set.range f}→ Quotient (imageSetoid P f) :=
  Sum.elim (slotsToImage P Q f hf) (fun y=>Quotient.mk _ y.val)

 theorem partsToImage_toParts (P Q : Wick.Pairing (id : X→ X)) (f : X→ Y)
    (hf : ∀x y,f x=f y ↔ (matchingSetoid Q).r x y) (q : Quotient (imageSetoid P f)) :
    partsToImage P Q f hf (imageToParts P Q f hf q)=q := by
  induction q using Quotient.inductionOn with
  | h y =>
    by_cases hy : y∈Set.range f
    · obtain ⟨x,rfl⟩ := hy
      change partsToImage P Q f hf (fiberLabel P Q f (f x))=Quotient.mk _ (f x)
      rw [fiberLabel_image P Q f hf]
      rfl
    · change partsToImage P Q f hf (fiberLabel P Q f y)=Quotient.mk _ y
      rw [fiberLabel,dite_eq_right hy]
      rfl

 theorem imageToParts_partsToImage (P Q : Wick.Pairing (id : X→ X)) (f : X→ Y)
    (hf : ∀x y,f x=f y ↔ (matchingSetoid Q).r x y)
    (q : Quotient (pairSetoid P Q) ⊕ {y : Y // y∉Set.range f}) :
    imageToParts P Q f hf (partsToImage P Q f hf q)=q := by
  cases q with
  | inl q =>
    induction q using Quotient.inductionOn with
    | h x => exact fiberLabel_image P Q f hf x
  | inr y => exact dite_eq_right y.property

noncomputable def imageQuotientEquiv (P Q : Wick.Pairing (id : X→ X)) (f : X→ Y)
    (hf : ∀x y,f x=f y ↔ (matchingSetoid Q).r x y) :
    Quotient (imageSetoid P f) ≃ Quotient (pairSetoid P Q) ⊕ {y : Y // y∉Set.range f} where
  toFun := imageToParts P Q f hf
  invFun := partsToImage P Q f hf
  left_inv := partsToImage_toParts P Q f hf
  right_inv := imageToParts_partsToImage P Q f hf

 theorem imageQuotient_card [Finite X] [Finite Y]
    (P Q : Wick.Pairing (id : X→ X)) (f : X→ Y)
    (hf : ∀x y,f x=f y ↔ (matchingSetoid Q).r x y) :
    Nat.card (Quotient (imageSetoid P f))=
      Nat.card (Quotient (pairSetoid P Q))+Nat.card {y : Y // y∉Set.range f} := by
  rw [Nat.card_congr (imageQuotientEquiv P Q f hf),Nat.card_sum]

end EllipsoidFitting.Graph.MatchingFiber

end

/-! ## `fiber_row_quotient` -/

section

/-! Joining all genuine fibers of a surjective row map recovers precisely
its original mate-generated row quotient. The transition matching only
moves inside one physical row, so contributes no extra row relation. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MatchingFiber
open MatchingEdges FiniteIncidence
variable {X Y : Type*}

def rowFiberJoin (P T : Wick.Pairing (id : X→ X)) (f : X→ Y) : Setoid X :=
  pairSetoid P T ⊔ Setoid.ker f

 theorem rowFiberJoin_le_image (P T : Wick.Pairing (id : X→ X)) (f : X→ Y)
    (hT : ∀x,f (T.val x)=f x) :
    rowFiberJoin P T f≤ Setoid.ker (fun x=>Quotient.mk (imageSetoid P f) (f x)):=by
  apply sup_le
  · apply sup_le
    · intro x y h
      rcases h with h|h
      · exact congrArg (fun x=>Quotient.mk (imageSetoid P f) (f x)) h
      · rw [h]
        exact Quotient.sound (Relation.EqvGen.rel _ _ (EdgeStep.edge y))
    · intro x y h
      rcases h with h|h
      · exact congrArg (fun x=>Quotient.mk (imageSetoid P f) (f x)) h
      · rw [h]
        exact congrArg (Quotient.mk (imageSetoid P f)) (hT y)
  · intro x y h
    exact congrArg (Quotient.mk (imageSetoid P f)) h

noncomputable def rowFiberSection (f : X→ Y) (hf : Function.Surjective f) (y : Y) : X:=
  Classical.choose (hf y)

 theorem rowFiberSection_spec (f : X→ Y) (hf : Function.Surjective f) (y : Y) :
    f (rowFiberSection f hf y)=y:=Classical.choose_spec (hf y)

noncomputable def rowFiberLabel (P T : Wick.Pairing (id : X→ X)) (f : X→ Y)
    (hf : Function.Surjective f) (y : Y) : Quotient (rowFiberJoin P T f):=
  Quotient.mk _ (rowFiberSection f hf y)

 theorem rowFiberLabel_image (P T : Wick.Pairing (id : X→ X)) (f : X→ Y)
    (hf : Function.Surjective f) (x : X) :
    rowFiberLabel P T f hf (f x)=Quotient.mk (rowFiberJoin P T f) x:=by
  apply Quotient.sound
  exact (le_sup_right : Setoid.ker f≤ rowFiberJoin P T f) (rowFiberSection_spec f hf (f x))

 theorem imageSetoid_le_rowFiberLabel (P T : Wick.Pairing (id : X→ X)) (f : X→ Y)
    (hf : Function.Surjective f) : imageSetoid P f≤ Setoid.ker (rowFiberLabel P T f hf):=by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | edge z=>
    change rowFiberLabel P T f hf (f (P.val z))=rowFiberLabel P T f hf (f z)
    rw [rowFiberLabel_image,rowFiberLabel_image]
    exact Quotient.sound ((le_trans le_sup_left le_sup_left : matchingSetoid P≤ rowFiberJoin P T f)
      (Or.inr rfl))

noncomputable def rowFiberQuotientEquiv (P T : Wick.Pairing (id : X→ X)) (f : X→ Y)
    (hf : Function.Surjective f) (hT : ∀x,f (T.val x)=f x) :
    Quotient (rowFiberJoin P T f)≃Quotient (imageSetoid P f) where
  toFun:=Quotient.map f (fun _ _ h=>Quotient.exact (rowFiberJoin_le_image P T f hT h))
  invFun:=Quotient.lift (rowFiberLabel P T f hf) (fun _ _ h=>imageSetoid_le_rowFiberLabel P T f hf h)
  left_inv q:=by
    induction q using Quotient.inductionOn with
    | h x=>exact rowFiberLabel_image P T f hf x
  right_inv q:=by
    induction q using Quotient.inductionOn with
    | h y=>exact congrArg (Quotient.mk (imageSetoid P f)) (rowFiberSection_spec f hf y)

 theorem rowFiberQuotient_card [Finite X] [Finite Y]
    (P T : Wick.Pairing (id : X→ X)) (f : X→ Y)
    (hf : Function.Surjective f) (hT : ∀x,f (T.val x)=f x) :
    Nat.card (Quotient (rowFiberJoin P T f))=Nat.card (Quotient (imageSetoid P f)):=
  Nat.card_congr (rowFiberQuotientEquiv P T f hf hT)

end EllipsoidFitting.Graph.MatchingFiber

end

/-! ## `fiber_uncut_row_label` -/

section

/-! # A genuine uncut matching-fiber class has one row label

The two-port fiber bound and the actual absence of singleton row sections
first force a common row label within each physical fiber. The original
mate relation then propagates that label through its entire class.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.MatchingFiber
open FiniteIncidence
variable {X C R : Type*} [Fintype X]

 theorem same_fiber_row_eq_of_no_singleton (f : X → C) (r : X → R)
    (hf : ∀c,Nat.card {z : X //f z=c}≤2) (x y : X)
    (hxy : f x=f y)
    (hn : Nat.card {z : X //f z=f x ∧r z=r x}≠1) : r x=r y := by
  classical
  by_contra hr
  let A:={z : X //f z=f x}
  let a : A:=⟨x,rfl⟩
  let b : A:=⟨y,hxy.symm⟩
  have hab : a≠b:=by
    intro h
    exact hr (congrArg r (congrArg Subtype.val h))
  have ht : 1< Nat.card A:=by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card_iff.mpr ⟨a,b,hab⟩
  have htwo : Nat.card A=2:=by have h : Nat.card A≤2:=hf (f x);omega
  obtain ⟨c,hca,hu⟩:=(Nat.card_eq_two_iff' a).mp htwo
  have hb : b=c:=hu b hab.symm
  have hcover (z : A) : z=a ∨z=b:=by
    by_cases h : z=a
    · exact Or.inl h
    · exact Or.inr ((hu z h).trans hb.symm)
  let S:={z : X //f z=f x ∧r z=r x}
  let s : S:=⟨x,rfl,rfl⟩
  have heq (z : S) : z=s:=by
    rcases hcover ⟨z.val,z.property.1⟩ with h|h
    · apply Subtype.ext
      exact congrArg (fun u : A=>u.val) h
    · have hz : z.val=y:=congrArg Subtype.val h
      exact False.elim (hr ((z.property.2.symm).trans (congrArg r hz)))
  let : Unique S:=⟨⟨s⟩,heq⟩
  exact hn (Nat.card_unique)

 theorem image_class_row_label_eq (P : Wick.Pairing (id : X → X)) (f : X → C) (r : X → R)
    (hf : ∀c,Nat.card {z : X //f z=c}≤2)
    (hr : ∀z,r (P.val z)=r z) (K : Quotient (imageSetoid P f))
    (hno : ∀c,Quotient.mk (imageSetoid P f) c=K → ∀a : R,
      Nat.card {z : X //f z=c ∧r z=a}≠1)
    (x y : X)
    (hx : Quotient.mk (imageSetoid P f) (f x)=K)
    (hy : Quotient.mk (imageSetoid P f) (f y)=K) : r x=r y := by
  let L : C → Prop:=fun c=>Quotient.mk (imageSetoid P f) c=K ∧
    ∀z : X,f z=c → r z=r x
  have hle : imageSetoid P f ≤ Setoid.ker L:=by
    apply Setoid.eqvGen_le
    intro c d h
    cases h with
    | edge z=>
      change L (f (P.val z))=L (f z)
      apply propext
      have hc : Quotient.mk (imageSetoid P f) (f (P.val z))=
          Quotient.mk (imageSetoid P f) (f z):=
        Quotient.sound (Relation.EqvGen.rel _ _ (EdgeStep.edge z))
      constructor
      · rintro ⟨hk,hl⟩
        have hzk : Quotient.mk (imageSetoid P f) (f z)=K:=hc.symm.trans hk
        refine ⟨hzk,?_⟩
        intro w hw
        have hwz:=same_fiber_row_eq_of_no_singleton f r hf z w hw.symm (hno _ hzk _)
        exact hwz.symm.trans ((hr z).symm.trans (hl (P.val z) rfl))
      · rintro ⟨hk,hl⟩
        have hzk : Quotient.mk (imageSetoid P f) (f (P.val z))=K:=hc.trans hk
        refine ⟨hzk,?_⟩
        intro w hw
        have hwz:=same_fiber_row_eq_of_no_singleton f r hf (P.val z) w hw.symm (hno _ hzk _)
        exact hwz.symm.trans ((hr z).trans (hl z rfl))
  have hxx : L (f x):=by
    refine ⟨hx,?_⟩
    intro z hz
    exact (same_fiber_row_eq_of_no_singleton f r hf x z hz.symm (hno _ hx _)).symm
  have he : L (f x)=L (f y):=hle (Quotient.exact (hx.trans hy.symm))
  exact ((he ▸ hxx).2 y rfl).symm

end EllipsoidFitting.Graph.MatchingFiber

end
