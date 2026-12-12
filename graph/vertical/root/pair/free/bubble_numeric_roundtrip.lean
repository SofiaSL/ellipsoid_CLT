import graph.vertical.root.pair.free.bubble_forward_regular
import graph.vertical.root.pair.generated.label_equiv
import graph.vertical.root.pair.free.bubble_row_transport

/-!
# Bubble numeric roundtrip

This module collects the following parts, each in its own section:

- `bubble_label_family`: The full finite generated-label family of a fixed actual free bubble
- `bubble_numeric_family`: A genuine numeric forward bubble family and its exact finite inverse
- `bubble_numeric_roundtrip`: The finite label-family inverse is the actual original-slot erasure
-/

/-! ## `bubble_label_family` -/

section

/-! # The full finite generated-label family of a fixed actual free bubble

A true raw two-edge insertion adds one arbitrary sample color and one
ordered unequal coordinate pair. All original lower constraints remain
exactly those of the lower SAME-raw word. Unrelated class labels may
coincide; no new exclusion or global pruning-fiber premise is imposed.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B] {d m : ℕ}
namespace FreeBubble
section Fixed
variable (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) (next : B → B)
  (b : B) (p : Fin (l b+1)) (π : Equiv.Perm (Fin 2)) (P : RawPairing τ k l)

omit [Fintype B] in
private theorem rowQuotient_symm_source (c : B) (a : Fin ((τ c).squares+1)) :
    (rowQuotientEquiv τ k l b p π P).symm (Sum.inl (generatedSourceRowClass τ k l P c a))=
      generatedSourceRowClass τ k (growLength l b) (rawInsert τ k l b p π P) c a := by
  have h:=(rowQuotientEquiv τ k l b p π P).symm_apply_apply
    (generatedSourceRowClass τ k (growLength l b) (rawInsert τ k l b p π P) c a)
  rw [rowQuotient_source] at h
  exact h

omit [Fintype B] in
private theorem circleQuotient_symm_source (c : B) (a : Fin ((τ c).interior+4)) :
    (circleQuotientEquiv τ k l next b p π P).symm
      (Sum.inl (generatedSourceCircleClass τ k l next P c a))=
        generatedSourceCircleClass τ k (growLength l b) next (rawInsert τ k l b p π P) c a := by
  have h:=(circleQuotientEquiv τ k l next b p π P).symm_apply_apply
    (generatedSourceCircleClass τ k (growLength l b) next (rawInsert τ k l b p π P) c a)
  rw [circleQuotient_source] at h
  exact h

omit [Fintype B] in
private theorem circleQuotient_symm_outer (c : B) (u : Fin 2) :
    (circleQuotientEquiv τ k l next b p π P).symm
      (Sum.inl (Quotient.mk _ (Sum.inr (Sum.inl (c,u)))))=
        Quotient.mk _ (Sum.inr (Sum.inl (c,u))) := by
  have h:=(circleQuotientEquiv τ k l next b p π P).symm_apply_apply
    (Quotient.mk _ (Sum.inr (Sum.inl (c,u))))
  rw [circleQuotient_outer] at h
  exact h

omit [Fintype B] in
private theorem circleQuotient_symm_retained (c : B) (e : Fin (l c)) (u : Fin 2) :
    (circleQuotientEquiv τ k l next b p π P).symm
      (Sum.inl (generatedGramClass τ k l next P c e u))=
        generatedGramClass τ k (growLength l b) next (rawInsert τ k l b p π P)
          c (retainedEdge l b p c e) u := by
  have h:=(circleQuotientEquiv τ k l next b p π P).symm_apply_apply
    (generatedGramClass τ k (growLength l b) next (rawInsert τ k l b p π P)
      c (retainedEdge l b p c e) u)
  rw [circleQuotient_retained] at h
  exact h

omit [Fintype B] in
private theorem circleQuotient_symm_new_first (u : Fin 2) :
    (circleQuotientEquiv τ k l next b p π P).symm
      (Sum.inr ((localCoordinateEquiv π).symm u))=
        generatedGramClass τ k (growLength l b) next (rawInsert τ k l b p π P)
          b (upperEdge l b p 0) u := by
  have h0 : (localCoordinateEquiv π).symm u=Quotient.mk _ ((0 : Fin 2),u) := by
    have h:=(localCoordinateEquiv π).symm_apply_apply (Quotient.mk _ ((0 : Fin 2),u))
    rw [localCoordinateEquiv_first] at h
    exact h
  rw [h0]
  have h:=(circleQuotientEquiv τ k l next b p π P).symm_apply_apply
    (generatedGramClass τ k (growLength l b) next (rawInsert τ k l b p π P)
      b (upperEdge l b p 0) u)
  rw [circleQuotient_new] at h
  exact h

noncomputable def lowerGeneratedLabels
    (X : GeneratedClassLabels τ k (growLength l b) next (rawInsert τ k l b p π P) d m) :
    GeneratedClassLabels τ k l next P d m where
  row R := X.row ((rowQuotientEquiv τ k l b p π P).symm (Sum.inl R))
  circle C := X.circle ((circleQuotientEquiv τ k l next b p π P).symm (Sum.inl C))
  sourceRow_injective := by
    intro c a v h
    apply X.sourceRow_injective c
    simpa only [rowQuotient_symm_source] using h
  sourceCircle_injective := by
    intro c a v h
    apply X.sourceCircle_injective c
    simpa only [circleQuotient_symm_source] using h
  outer_distinct := by
    intro c
    simpa only [circleQuotient_symm_outer] using X.outer_distinct c
  gram_distinct := by
    intro c e
    change X.circle ((circleQuotientEquiv τ k l next b p π P).symm
      (Sum.inl (generatedGramClass τ k l next P c e 0)))≠
      X.circle ((circleQuotientEquiv τ k l next b p π P).symm
        (Sum.inl (generatedGramClass τ k l next P c e 1)))
    rw [circleQuotient_symm_retained,circleQuotient_symm_retained]
    exact X.gram_distinct c (retainedEdge l b p c e)

noncomputable def freshSampleLabel
    (X : GeneratedClassLabels τ k (growLength l b) next (rawInsert τ k l b p π P) d m) : Fin m :=
  X.row ((rowQuotientEquiv τ k l b p π P).symm (Sum.inr ()))

noncomputable def freshCoordinateLabels
    (X : GeneratedClassLabels τ k (growLength l b) next (rawInsert τ k l b p π P) d m) : Fin 2 ↪ Fin d where
  toFun u := X.circle ((circleQuotientEquiv τ k l next b p π P).symm
    (Sum.inr ((localCoordinateEquiv π).symm u)))
  inj' := by
    have hn : X.circle ((circleQuotientEquiv τ k l next b p π P).symm
        (Sum.inr ((localCoordinateEquiv π).symm 0)))≠
      X.circle ((circleQuotientEquiv τ k l next b p π P).symm
        (Sum.inr ((localCoordinateEquiv π).symm 1))) := by
      rw [circleQuotient_symm_new_first,circleQuotient_symm_new_first]
      exact X.gram_distinct b (upperEdge l b p 0)
    intro u v h
    fin_cases u <;> fin_cases v
    · rfl
    · exact False.elim (hn h)
    · exact False.elim (hn h.symm)
    · rfl

omit [Fintype B] in
noncomputable def insertGeneratedLabels (Y : GeneratedClassLabels τ k l next P d m)
    (x : Fin m) (f : Fin 2 ↪ Fin d) :
    GeneratedClassLabels τ k (growLength l b) next (rawInsert τ k l b p π P) d m where
  row R := Sum.elim Y.row (fun _ => x) (rowQuotientEquiv τ k l b p π P R)
  circle C := Sum.elim Y.circle (fun C => f (localCoordinateEquiv π C))
    (circleQuotientEquiv τ k l next b p π P C)
  sourceRow_injective := by
    intro c a v h
    change Sum.elim Y.row (fun _ => x)
      (rowQuotientEquiv τ k l b p π P (generatedSourceRowClass τ k (growLength l b)
        (rawInsert τ k l b p π P) c a))=
      Sum.elim Y.row (fun _ => x)
      (rowQuotientEquiv τ k l b p π P (generatedSourceRowClass τ k (growLength l b)
        (rawInsert τ k l b p π P) c v)) at h
    rw [rowQuotient_source,rowQuotient_source] at h
    exact Y.sourceRow_injective c h
  sourceCircle_injective := by
    intro c a v h
    change Sum.elim Y.circle (fun C => f (localCoordinateEquiv π C))
      (circleQuotientEquiv τ k l next b p π P (generatedSourceCircleClass τ k (growLength l b)
        next (rawInsert τ k l b p π P) c a))=
      Sum.elim Y.circle (fun C => f (localCoordinateEquiv π C))
      (circleQuotientEquiv τ k l next b p π P (generatedSourceCircleClass τ k (growLength l b)
        next (rawInsert τ k l b p π P) c v)) at h
    rw [circleQuotient_source,circleQuotient_source] at h
    exact Y.sourceCircle_injective c h
  outer_distinct := by
    intro c
    change Sum.elim Y.circle (fun C => f (localCoordinateEquiv π C))
      (circleQuotientEquiv τ k l next b p π P (Quotient.mk _ (Sum.inr (Sum.inl (c,0)))))≠
      Sum.elim Y.circle (fun C => f (localCoordinateEquiv π C))
      (circleQuotientEquiv τ k l next b p π P (Quotient.mk _ (Sum.inr (Sum.inl (c,1)))))
    rw [circleQuotient_outer,circleQuotient_outer]
    exact Y.outer_distinct c
  gram_distinct := by
    intro c e
    change Sum.elim Y.circle (fun C => f (localCoordinateEquiv π C))
      (circleQuotientEquiv τ k l next b p π P (generatedGramClass τ k (growLength l b)
        next (rawInsert τ k l b p π P) c e 0))≠
      Sum.elim Y.circle (fun C => f (localCoordinateEquiv π C))
      (circleQuotientEquiv τ k l next b p π P (generatedGramClass τ k (growLength l b)
        next (rawInsert τ k l b p π P) c e 1))
    rcases gramEdge_old_or_new l b c p e with ⟨v,rfl⟩|⟨hc,v,hv⟩
    · rw [circleQuotient_retained,circleQuotient_retained]
      exact Y.gram_distinct c v
    · subst c
      have he : e=upperEdge l b p v := by
        change e=upperEdge l b p v at hv
        exact hv
      subst e
      rw [circleQuotient_new,circleQuotient_new]
      intro h
      have hh:=(localCoordinateEquiv_port_injective π v) (f.injective h)
      norm_num at hh

 omit [Fintype B] in
 theorem lowerGeneratedLabels_insert (Y : GeneratedClassLabels τ k l next P d m)
    (x : Fin m) (f : Fin 2 ↪ Fin d) :
    lowerGeneratedLabels τ k l next b p π P (insertGeneratedLabels τ k l next b p π P Y x f)=Y := by
  apply GeneratedClassLabels.ext
  · funext R
    change Sum.elim Y.row (fun _ => x)
      (rowQuotientEquiv τ k l b p π P ((rowQuotientEquiv τ k l b p π P).symm (Sum.inl R)))=Y.row R
    rw [Equiv.apply_symm_apply]
    rfl
  · funext C
    change Sum.elim Y.circle (fun C => f (localCoordinateEquiv π C))
      (circleQuotientEquiv τ k l next b p π P ((circleQuotientEquiv τ k l next b p π P).symm (Sum.inl C)))=Y.circle C
    rw [Equiv.apply_symm_apply]
    rfl

 omit [Fintype B] in
 theorem freshSampleLabel_insert (Y : GeneratedClassLabels τ k l next P d m)
    (x : Fin m) (f : Fin 2 ↪ Fin d) :
    freshSampleLabel τ k l next b p π P (insertGeneratedLabels τ k l next b p π P Y x f)=x := by
  change Sum.elim Y.row (fun _ => x)
    (rowQuotientEquiv τ k l b p π P ((rowQuotientEquiv τ k l b p π P).symm (Sum.inr ())))=x
  rw [Equiv.apply_symm_apply]
  rfl

 omit [Fintype B] in
 theorem freshCoordinateLabels_insert (Y : GeneratedClassLabels τ k l next P d m)
    (x : Fin m) (f : Fin 2 ↪ Fin d) :
    freshCoordinateLabels τ k l next b p π P (insertGeneratedLabels τ k l next b p π P Y x f)=f := by
  apply Function.Embedding.ext
  intro u
  change Sum.elim Y.circle (fun C => f (localCoordinateEquiv π C))
    (circleQuotientEquiv τ k l next b p π P ((circleQuotientEquiv τ k l next b p π P).symm
      (Sum.inr ((localCoordinateEquiv π).symm u))))=f u
  rw [Equiv.apply_symm_apply]
  exact congrArg f ((localCoordinateEquiv π).apply_symm_apply u)

 omit [Fintype B] in
 theorem insertGeneratedLabels_lower
    (X : GeneratedClassLabels τ k (growLength l b) next (rawInsert τ k l b p π P) d m) :
    insertGeneratedLabels τ k l next b p π P (lowerGeneratedLabels τ k l next b p π P X)
      (freshSampleLabel τ k l next b p π P X) (freshCoordinateLabels τ k l next b p π P X)=X := by
  apply GeneratedClassLabels.ext
  · funext R
    change Sum.elim (fun R => X.row ((rowQuotientEquiv τ k l b p π P).symm (Sum.inl R)))
      (fun _ => X.row ((rowQuotientEquiv τ k l b p π P).symm (Sum.inr ())))
        (rowQuotientEquiv τ k l b p π P R)=X.row R
    cases h : rowQuotientEquiv τ k l b p π P R with
    | inl r => exact congrArg X.row (by rw [←h,Equiv.symm_apply_apply])
    | inr u => cases u;exact congrArg X.row (by rw [←h,Equiv.symm_apply_apply])
  · funext C
    change Sum.elim (fun C => X.circle ((circleQuotientEquiv τ k l next b p π P).symm (Sum.inl C)))
      (fun R => X.circle ((circleQuotientEquiv τ k l next b p π P).symm
        (Sum.inr ((localCoordinateEquiv π).symm (localCoordinateEquiv π R)))))
        (circleQuotientEquiv τ k l next b p π P C)=X.circle C
    cases h : circleQuotientEquiv τ k l next b p π P C with
    | inl c => exact congrArg X.circle (by rw [←h,Equiv.symm_apply_apply])
    | inr r =>
      change X.circle ((circleQuotientEquiv τ k l next b p π P).symm
        (Sum.inr ((localCoordinateEquiv π).symm (localCoordinateEquiv π r))))=X.circle C
      rw [Equiv.symm_apply_apply]
      exact congrArg X.circle (by rw [←h,Equiv.symm_apply_apply])

noncomputable def generatedLabelFamilyEquiv :
    GeneratedClassLabels τ k (growLength l b) next (rawInsert τ k l b p π P) d m ≃
      GeneratedClassLabels τ k l next P d m × Fin m × (Fin 2 ↪ Fin d) where
  toFun X := (lowerGeneratedLabels τ k l next b p π P X,
    freshSampleLabel τ k l next b p π P X,freshCoordinateLabels τ k l next b p π P X)
  invFun Y := insertGeneratedLabels τ k l next b p π P Y.1 Y.2.1 Y.2.2
  left_inv := insertGeneratedLabels_lower τ k l next b p π P
  right_inv Y := by
    apply Prod.ext
    · exact lowerGeneratedLabels_insert τ k l next b p π P Y.1 Y.2.1 Y.2.2
    · exact Prod.ext (freshSampleLabel_insert τ k l next b p π P Y.1 Y.2.1 Y.2.2)
        (freshCoordinateLabels_insert τ k l next b p π P Y.1 Y.2.1 Y.2.2)

 omit [Fintype B] in
 theorem generatedLabelFamily_card :
    Nat.card (GeneratedClassLabels τ k (growLength l b) next (rawInsert τ k l b p π P) d m)=
      Nat.card (GeneratedClassLabels τ k l next P d m)*m*d.descFactorial 2 := by
  have hemb : Nat.card (Fin 2 ↪ Fin d)=d.descFactorial 2 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin]
  rw [Nat.card_congr (generatedLabelFamilyEquiv τ k l next b p π P),Nat.card_prod,Nat.card_prod,
    Nat.card_fin,hemb]
  exact (Nat.mul_assoc _ _ _).symm
end Fixed
end FreeBubble
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `bubble_numeric_family` -/

section

/-! # A genuine numeric forward bubble family and its exact finite inverse

Original source injections and trace endpoints are retained. The one new
sample label and unequal coordinate pair may coincide with unrelated old
labels. The equivalence keeps the exact inserted original raw matching.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B] {d m : ℕ}
namespace FreeBubble
section Fixed
variable (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) (next : B → B)
  (b : B) (p : Fin (l b+1)) (π : Equiv.Perm (Fin 2)) (P : RawPairing τ k l)

noncomputable def numericLabelFamilyEquiv :
    SameRawNumericLabels τ k (growLength l b) next (rawInsert τ k l b p π P) d m ≃
      SameRawNumericLabels τ k l next P d m × Fin m × (Fin 2 ↪ Fin d) :=
  sameRawGeneratedLabelEquiv.trans ((generatedLabelFamilyEquiv τ k l next b p π P).trans
    (Equiv.prodCongr sameRawGeneratedLabelEquiv.symm (Equiv.refl _)))

omit [Fintype B] in
noncomputable def insertNumericLabels (Y : SameRawNumericLabels τ k l next P d m)
    (x : Fin m) (f : Fin 2 ↪ Fin d) :
    SameRawNumericLabels τ k (growLength l b) next (rawInsert τ k l b p π P) d m :=
  (insertGeneratedLabels τ k l next b p π P Y.toGenerated x f).toNumeric

 omit [Fintype B] in
 theorem numericLabelFamilyEquiv_insert (Y : SameRawNumericLabels τ k l next P d m)
    (x : Fin m) (f : Fin 2 ↪ Fin d) :
    numericLabelFamilyEquiv τ k l next b p π P (insertNumericLabels τ k l next b p π P Y x f)=(Y,x,f) := by
  change (numericLabelFamilyEquiv τ k l next b p π P)
    ((numericLabelFamilyEquiv τ k l next b p π P).symm (Y,x,f))=(Y,x,f)
  exact Equiv.apply_symm_apply _ _

 omit [Fintype B] in
 theorem insertNumericLabels_familyEquiv
    (X : SameRawNumericLabels τ k (growLength l b) next (rawInsert τ k l b p π P) d m) :
    insertNumericLabels τ k l next b p π P
      (numericLabelFamilyEquiv τ k l next b p π P X).1
      (numericLabelFamilyEquiv τ k l next b p π P X).2.1
      (numericLabelFamilyEquiv τ k l next b p π P X).2.2=X := by
  change (numericLabelFamilyEquiv τ k l next b p π P).symm
    ((numericLabelFamilyEquiv τ k l next b p π P) X)=X
  exact Equiv.symm_apply_apply _ _

 omit [Fintype B] in
 theorem numericLabelFamily_card :
    Nat.card (SameRawNumericLabels τ k (growLength l b) next (rawInsert τ k l b p π P) d m)=
      Nat.card (SameRawNumericLabels τ k l next P d m)*m*d.descFactorial 2 := by
  rw [sameRawGeneratedLabels_card,generatedLabelFamily_card,←sameRawGeneratedLabels_card]

 omit [Fintype B] in
 theorem insertNumericLabels_sourceRows (Y : SameRawNumericLabels τ k l next P d m)
    (x : Fin m) (f : Fin 2 ↪ Fin d) :
    (insertNumericLabels τ k l next b p π P Y x f).sourceRows=Y.sourceRows := by
  funext c
  apply Function.Embedding.ext
  intro a
  change Sum.elim Y.toGenerated.row (fun _ => x)
    (rowQuotientEquiv τ k l b p π P
      (generatedSourceRowClass τ k (growLength l b) (rawInsert τ k l b p π P) c a))=Y.sourceRows c a
  rw [rowQuotient_source]
  exact Y.rowClassLabels_source c a

 omit [Fintype B] in
 theorem insertNumericLabels_sourceCircles (Y : SameRawNumericLabels τ k l next P d m)
    (x : Fin m) (f : Fin 2 ↪ Fin d) :
    (insertNumericLabels τ k l next b p π P Y x f).sourceCircles=Y.sourceCircles := by
  funext c
  apply Function.Embedding.ext
  intro a
  change Sum.elim Y.toGenerated.circle (fun C => f (localCoordinateEquiv π C))
    (circleQuotientEquiv τ k l next b p π P
      (generatedSourceCircleClass τ k (growLength l b) next (rawInsert τ k l b p π P) c a))=Y.sourceCircles c a
  rw [circleQuotient_source]
  rfl

 omit [Fintype B] in
 theorem insertNumericLabels_outerLeft (Y : SameRawNumericLabels τ k l next P d m)
    (x : Fin m) (f : Fin 2 ↪ Fin d) :
    (insertNumericLabels τ k l next b p π P Y x f).outerLeft=Y.outerLeft := by
  funext c
  change Sum.elim Y.toGenerated.circle (fun C => f (localCoordinateEquiv π C))
    (circleQuotientEquiv τ k l next b p π P (Quotient.mk _ (Sum.inr (Sum.inl (c,0)))))=Y.outerLeft c
  rw [circleQuotient_outer]
  rfl

 omit [Fintype B] in
 theorem insertNumericLabels_outerRight (Y : SameRawNumericLabels τ k l next P d m)
    (x : Fin m) (f : Fin 2 ↪ Fin d) :
    (insertNumericLabels τ k l next b p π P Y x f).outerRight=Y.outerRight := by
  funext c
  change Sum.elim Y.toGenerated.circle (fun C => f (localCoordinateEquiv π C))
    (circleQuotientEquiv τ k l next b p π P (Quotient.mk _ (Sum.inr (Sum.inl (c,1)))))=Y.outerRight c
  rw [circleQuotient_outer]
  rfl

 omit [Fintype B] in
 theorem insertNumericLabels_walk_retained (Y : SameRawNumericLabels τ k l next P d m)
    (x : Fin m) (f : Fin 2 ↪ Fin d) (c : B) (q : Fin (l c+1)) :
    (insertNumericLabels τ k l next b p π P Y x f).walkRows c (retainedPosition l b p c q)=Y.walkRows c q := by
  have h:=rowLabel_old τ k l b p P (Sum.inr ⟨c,q⟩)
  rw [rowEquiv_walk_literal] at h
  change Sum.elim Y.toGenerated.row (fun _ => x)
    (rowQuotientEquiv τ k l b p π P (Quotient.mk _ (Sum.inr ⟨c,retainedPosition l b p c q⟩)))=Y.walkRows c q
  rw [show rowQuotientEquiv τ k l b p π P
    (Quotient.mk _ (Sum.inr ⟨c,retainedPosition l b p c q⟩))=Sum.inl (Quotient.mk _ (Sum.inr ⟨c,q⟩)) from h]
  rfl

 omit [Fintype B] in
 theorem insertNumericLabels_walk_middle (Y : SameRawNumericLabels τ k l next P d m)
    (x : Fin m) (f : Fin 2 ↪ Fin d) :
    (insertNumericLabels τ k l next b p π P Y x f).walkRows b (bubblePosition l b p 1)=x := by
  have h:=rowLabel_middle τ k l b p P
  rw [rowEquiv_new_literal] at h
  change Sum.elim Y.toGenerated.row (fun _ => x)
    (rowQuotientEquiv τ k l b p π P (Quotient.mk _ (Sum.inr ⟨b,bubblePosition l b p 1⟩)))=x
  rw [show rowQuotientEquiv τ k l b p π P
    (Quotient.mk _ (Sum.inr ⟨b,bubblePosition l b p 1⟩))=Sum.inr () from h]
  rfl

 omit [Fintype B] in
 theorem insertNumericLabels_gram_retained (Y : SameRawNumericLabels τ k l next P d m)
    (x : Fin m) (f : Fin 2 ↪ Fin d) (c : B) (e : Fin (l c)) :
    (insertNumericLabels τ k l next b p π P Y x f).gramCircles c (retainedEdge l b p c e)=Y.gramCircles c e := by
  apply Prod.ext
  · change Sum.elim Y.toGenerated.circle (fun C => f (localCoordinateEquiv π C))
      (circleQuotientEquiv τ k l next b p π P
        (generatedGramClass τ k (growLength l b) next (rawInsert τ k l b p π P) c (retainedEdge l b p c e) 0))=(Y.gramCircles c e).1
    rw [circleQuotient_retained]
    rfl
  · change Sum.elim Y.toGenerated.circle (fun C => f (localCoordinateEquiv π C))
      (circleQuotientEquiv τ k l next b p π P
        (generatedGramClass τ k (growLength l b) next (rawInsert τ k l b p π P) c (retainedEdge l b p c e) 1))=(Y.gramCircles c e).2
    rw [circleQuotient_retained]
    rfl

 omit [Fintype B] in
 theorem insertNumericLabels_gram_new (Y : SameRawNumericLabels τ k l next P d m)
    (x : Fin m) (f : Fin 2 ↪ Fin d) (e : Fin 2) (u : Fin 2) :
    VerticalRootPairGramWick.circleLabel τ (growLength l b) (insertNumericLabels τ k l next b p π P Y x f).sourceCircles
      (insertNumericLabels τ k l next b p π P Y x f).gramCircles
      (insertNumericLabels τ k l next b p π P Y x f).outerLeft
      (insertNumericLabels τ k l next b p π P Y x f).outerRight
      (Sum.inr (Sum.inr ⟨b,upperEdge l b p e,u⟩))=
        f (localCoordinateEquiv π (Quotient.mk _ (e,u))) := by
  let G:=insertGeneratedLabels τ k l next b p π P Y.toGenerated x f
  change VerticalRootPairGramWick.circleLabel τ (growLength l b) G.sourceCircles G.gramCircles
    G.outerLeft G.outerRight (Sum.inr (Sum.inr ⟨b,upperEdge l b p e,u⟩))=_
  rw [GeneratedClassLabels.circleLabel]
  change Sum.elim Y.toGenerated.circle (fun C => f (localCoordinateEquiv π C))
    (circleQuotientEquiv τ k l next b p π P
      (generatedGramClass τ k (growLength l b) next (rawInsert τ k l b p π P) b (upperEdge l b p e) u))=_
  rw [circleQuotient_new]
  rfl
end Fixed
end FreeBubble
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `bubble_numeric_roundtrip` -/

section

/-! # The finite label-family inverse is the actual original-slot erasure

Every member of the inserted raw family has the genuine singleton row and
two-point circle supports. Applying the literal erasure returns the lower
raw matching and exactly the lower labels of the finite family inverse.
No structural or reconstruction premise is supplied.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B] {d m : ℕ}
namespace FreeBubble
section Fixed
variable (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) (next : B → B)
  (b : B) (p : Fin (l b+1)) (π : Equiv.Perm (Fin 2)) (P : RawPairing τ k l)

noncomputable def erasedInsertedRaw
    (X : SameRawNumericLabels τ k (growLength l b) next (rawInsert τ k l b p π P) d m) :
    RawPairing τ k l :=
  erasedRaw τ k l b p next X.sourceRows X.sourceCircles X.walkRows X.gramCircles
    X.outerLeft X.outerRight X.pairing (rawInsert_middle_singleton τ k l b p π P)
    (X.gram_distinct b (upperEdge l b p 1))
    (rawInsert_circle_support_card τ k l next b p π P)

 theorem erasedInsertedRaw_eq
    (X : SameRawNumericLabels τ k (growLength l b) next (rawInsert τ k l b p π P) d m) :
    erasedInsertedRaw τ k l next b p π P X=P := by
  apply Subtype.ext
  apply Equiv.ext
  intro z
  have h:=erasedRaw_mate τ k l b p next X.sourceRows X.sourceCircles X.walkRows X.gramCircles
    X.outerLeft X.outerRight X.pairing (rawInsert_middle_singleton τ k l b p π P)
    (X.gram_distinct b (upperEdge l b p 1))
    (rawInsert_circle_support_card τ k l next b p π P) z
  have hi:=rawInsert_old τ k l b p π P z
  exact Sum.inl.inj ((slotEquiv τ k l b p).injective (h.symm.trans hi))

noncomputable def eraseInsertedNumericLabels
    (X : SameRawNumericLabels τ k (growLength l b) next (rawInsert τ k l b p π P) d m) :
    SameRawNumericLabels τ k l next P d m where
  sourceRows := X.sourceRows
  sourceCircles := X.sourceCircles
  walkRows := retainedWalkRows l b p X.walkRows
  gramCircles := retainedGramCircles l b p X.gramCircles
  outerLeft := X.outerLeft
  outerRight := X.outerRight
  anchor := retainedWalkRows_anchor τ k l b p next X.sourceRows X.sourceCircles X.walkRows X.gramCircles
    X.outerLeft X.outerRight X.pairing X.anchor (rawInsert_middle_singleton τ k l b p π P)
    (X.gram_distinct b (upperEdge l b p 1))
    (rawInsert_circle_support_card τ k l next b p π P)
  trace := X.trace
  outer_distinct := X.outer_distinct
  gram_distinct := fun c e => X.gram_distinct c (retainedEdge l b p c e)
  preserving := by
    intro z
    have h:=(erasedNumericLabels τ k l b p next X.sourceRows X.sourceCircles X.walkRows X.gramCircles
      X.outerLeft X.outerRight X.pairing X.anchor (rawInsert_middle_singleton τ k l b p π P)
      (X.gram_distinct b (upperEdge l b p 1))
      (rawInsert_circle_support_card τ k l next b p π P) X.trace X.outer_distinct X.gram_distinct).preserving z
    change productCoordinate τ l X.sourceRows X.sourceCircles
      (walkOutput l (retainedWalkRows l b p X.walkRows)) X.outerLeft X.outerRight
      (fun c => pathLabels (retainedWalkRows l b p X.walkRows c)
        (retainedGramCircles l b p X.gramCircles c))
        ((erasedInsertedRaw τ k l next b p π P X).val z).1=_ at h
    rw [erasedInsertedRaw_eq] at h
    exact h

 theorem eraseInsertedNumericLabels_familyEquiv
    (X : SameRawNumericLabels τ k (growLength l b) next (rawInsert τ k l b p π P) d m) :
    eraseInsertedNumericLabels τ k l next b p π P X=
      (numericLabelFamilyEquiv τ k l next b p π P X).1 := by
  let Y:=(numericLabelFamilyEquiv τ k l next b p π P X).1
  let x:=(numericLabelFamilyEquiv τ k l next b p π P X).2.1
  let f:=(numericLabelFamilyEquiv τ k l next b p π P X).2.2
  have hi : insertNumericLabels τ k l next b p π P Y x f=X :=
    insertNumericLabels_familyEquiv τ k l next b p π P X
  apply SameRawNumericLabels.ext
  · exact (congrArg SameRawNumericLabels.sourceRows hi).symm.trans
      (insertNumericLabels_sourceRows τ k l next b p π P Y x f)
  · exact (congrArg SameRawNumericLabels.sourceCircles hi).symm.trans
      (insertNumericLabels_sourceCircles τ k l next b p π P Y x f)
  · funext c q
    exact (congrArg (fun Z => Z.walkRows c (retainedPosition l b p c q)) hi).symm.trans
      (insertNumericLabels_walk_retained τ k l next b p π P Y x f c q)
  · funext c e
    exact (congrArg (fun Z => Z.gramCircles c (retainedEdge l b p c e)) hi).symm.trans
      (insertNumericLabels_gram_retained τ k l next b p π P Y x f c e)
  · exact (congrArg SameRawNumericLabels.outerLeft hi).symm.trans
      (insertNumericLabels_outerLeft τ k l next b p π P Y x f)
  · exact (congrArg SameRawNumericLabels.outerRight hi).symm.trans
      (insertNumericLabels_outerRight τ k l next b p π P Y x f)

 theorem eraseInsertedNumericLabels_insert (Y : SameRawNumericLabels τ k l next P d m)
    (x : Fin m) (f : Fin 2 ↪ Fin d) :
    eraseInsertedNumericLabels τ k l next b p π P (insertNumericLabels τ k l next b p π P Y x f)=Y := by
  rw [eraseInsertedNumericLabels_familyEquiv,numericLabelFamilyEquiv_insert]
end Fixed
end FreeBubble
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
