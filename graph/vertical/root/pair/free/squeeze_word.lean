import graph.vertical.root.pair.free.squeeze_deficit
import graph.vertical.root.pair.generated.continuation_ledger
import graph.vertical.root.pair.generated.label_equiv

/-!
# Squeeze word

This module collects the following parts, each in its own section:

- `squeeze_forward_geometry`: Genuine forward singleton and retained-kernel reflection
- `squeeze_label_coordinates`: Exact original source and Gram coordinates of the singleton quotient
- `squeeze_label_family`: The exact fixed-orientation singleton sample-label family
- `squeeze_numeric_family`: The genuine fixed-orientation numerical singleton family
- `squeeze_word`: Actual shorter admissible word at every positive singleton walk row
-/

/-! ## `squeeze_forward_geometry` -/

section

/-! # Genuine forward singleton and retained-kernel reflection

Every independent original squeeze word has exactly the one intended
fresh physical sample class. The retained generated sample and circle
relations are reflected as well as preserved.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*}
namespace FreeSqueeze
section Geometry
variable (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) (b : B)
  (i : Fin (l b)) (π : Equiv.Perm (Fin 2)) (P : RawPairing τ k l)

theorem rawInsert_singleton :
    GeneratedFreeSingleton τ k (growLength l b) (rawInsert τ k l b i π P) b (newSplitEdge l b i) := by
  intro x hx
  rw [←rowEquiv_fresh τ l b i] at hx ⊢
  obtain ⟨a,rfl⟩:=(rowEquiv τ l b i).surjective x
  cases a with
  | inl a =>
    have he:=rowSetoid_le_label τ k l b i π P hx
    change rowLabel τ k l b i P (rowEquiv τ l b i (Sum.inl a))=
      rowLabel τ k l b i P (rowEquiv τ l b i (Sum.inr ())) at he
    rw [rowLabel_old,rowLabel_fresh] at he
    cases he
  | inr a => cases a;rfl

theorem rowSetoid_old_iff (x y : PhysicalRow τ l) :
    (generatedRowSetoid τ k (growLength l b) (rawInsert τ k l b i π P)).r
      (rowEquiv τ l b i (Sum.inl x)) (rowEquiv τ l b i (Sum.inl y)) ↔
      (generatedRowSetoid τ k l P).r x y := by
  constructor
  · intro h
    have he:=rowSetoid_le_label τ k l b i π P h
    change rowLabel τ k l b i P (rowEquiv τ l b i (Sum.inl x))=
      rowLabel τ k l b i P (rowEquiv τ l b i (Sum.inl y)) at he
    rw [rowLabel_old,rowLabel_old] at he
    exact Quotient.exact (Sum.inl.inj he)
  · intro h;exact rowSetoid_old_lift τ k l b i π P h

theorem circleSetoid_section_iff (next : B → B) (x y : PhysicalCircle τ l) :
    (generatedCircleSetoid τ k (growLength l b) next (rawInsert τ k l b i π P)).r
      (circleSection τ l b i x) (circleSection τ l b i y) ↔
      (generatedCircleSetoid τ k l next P).r x y := by
  constructor
  · intro h
    have he:=circleSetoid_le_label τ k l next b i π P h
    change circleLabel τ k l next b i π P (circleSection τ l b i x)=
      circleLabel τ k l next b i π P (circleSection τ l b i y) at he
    rw [circleLabel_old,circleLabel_old] at he
    exact Quotient.exact he
  · intro h;exact circleSetoid_old_lift τ k l next b i π P h
end Geometry
end FreeSqueeze
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `squeeze_label_coordinates` -/

section

/-! # Exact original source and Gram coordinates of the singleton quotient

All source and outer labels remain the original labels. A retained edge
keeps its two coordinates; the split new edge uses the same lower pair
through the actual two-port permutation.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*}
namespace FreeSqueeze
section Fixed
variable (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (next : B→ B)
  (b : B) (i : Fin (l b)) (π : Equiv.Perm (Fin 2)) (P : RawPairing τ k l)

 theorem rowQuotient_source (c : B) (a : Fin ((τ c).squares+1)) :
    rowQuotientEquiv τ k l b i π P
      (generatedSourceRowClass τ k (growLength l b) (rawInsert τ k l b i π P) c a)=
        Sum.inl (generatedSourceRowClass τ k l P c a) := by
  induction a using Fin.cases with
  | zero =>
    have h:=rowLabel_old τ k l b i P (Sum.inr ⟨c,Fin.last (l c)⟩)
    rw [rowEquiv_walk,retainedPosition_last] at h
    exact h
  | succ a =>
    have h:=rowLabel_old τ k l b i P (Sum.inl ⟨c,a⟩)
    rw [rowEquiv_source] at h
    exact h

 theorem circleQuotient_source (c : B) (a : Fin ((τ c).interior+4)) :
    circleQuotientEquiv τ k l next b i π P
      (generatedSourceCircleClass τ k (growLength l b) next (rawInsert τ k l b i π P) c a)=
        generatedSourceCircleClass τ k l next P c a := by
  change Quotient.mk _ (circleCollapse τ l b i π (Sum.inl ⟨c,a⟩))=_
  rw [circleCollapse_source]
  rfl

 theorem circleQuotient_outer (c : B) (u : Fin 2) :
    circleQuotientEquiv τ k l next b i π P
      (Quotient.mk _ (Sum.inr (Sum.inl (c,u))))=
        Quotient.mk _ (Sum.inr (Sum.inl (c,u))) := by
  change Quotient.mk _ (circleCollapse τ l b i π (Sum.inr (Sum.inl (c,u))))=_
  rw [circleCollapse_outer]

 theorem circleQuotient_retained (c : B) (e : Fin (l c)) (u : Fin 2) :
    circleQuotientEquiv τ k l next b i π P
      (generatedGramClass τ k (growLength l b) next (rawInsert τ k l b i π P)
        c (retainedEdge l b i c e) u)=generatedGramClass τ k l next P c e u := by
  change Quotient.mk _ (circleCollapse τ l b i π (Sum.inr (Sum.inr ⟨c,retainedEdge l b i c e,u⟩)))=_
  rw [circleCollapse_gram_old]
  rfl

 theorem circleQuotient_new (u : Fin 2) :
    circleQuotientEquiv τ k l next b i π P
      (generatedGramClass τ k (growLength l b) next (rawInsert τ k l b i π P)
        b (newSplitEdge l b i) u)=generatedGramClass τ k l next P b i (π.symm u) := by
  change Quotient.mk _ (circleCollapse τ l b i π (Sum.inr (Sum.inr ⟨b,newSplitEdge l b i,u⟩)))=_
  rw [circleCollapse_new]
  rfl
end Fixed

 theorem gramEdge_old_or_new (l : B→ℕ) (b : B) (i : Fin (l b)) (c : B)
    (e : Fin (growLength l b c)) :
    (∃f : Fin (l c),e=retainedEdge l b i c f) ∨
      ∃h : c=b,Fin.cast (congrArg (growLength l b) h) e=newSplitEdge l b i := by
  by_cases hc:c=b
  · subst c
    have he:e.val < l b+1:=by simpa only [FreeLoop.growLength_same] using e.isLt
    by_cases h0:e.val < i.val+1
    · left
      refine ⟨⟨e.val,by have hi:=i.isLt;omega⟩,?_⟩
      apply Fin.ext
      change e.val=(if b=b ∧ i.val+1≤ e.val then e.val+1 else e.val)
      simp only [true_and,show ¬i.val+1≤ e.val from by omega,ite_false]
    · by_cases h1:e.val=i.val+1
      · right
        refine ⟨rfl,?_⟩
        apply Fin.ext
        exact h1.trans (newSplitEdge_val l b i).symm
      · left
        refine ⟨⟨e.val-1,by omega⟩,?_⟩
        apply Fin.ext
        change e.val=(if b=b ∧ i.val+1≤ e.val-1 then e.val-1+1 else e.val-1)
        simp only [true_and,show i.val+1≤ e.val-1 from by omega,ite_true]
        omega
  · left
    refine ⟨⟨e.val,by simpa only [FreeLoop.growLength_other l b c hc] using e.isLt⟩,?_⟩
    apply Fin.ext
    change e.val=(if c=b ∧ i.val+1≤ e.val then e.val+1 else e.val)
    simp only [hc,false_and,ite_false]

end FreeSqueeze
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `squeeze_label_family` -/

section

/-! # The exact fixed-orientation singleton sample-label family

The shorter word retains all source constraints and all coordinate labels.
Only the fresh generated sample class receives an arbitrary additional
label. Numerical coincidences with any unrelated class remain allowed.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B] {d m : ℕ}
namespace FreeSqueeze
section Fixed
variable (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (next : B→ B)
  (b : B) (i : Fin (l b)) (π : Equiv.Perm (Fin 2)) (P : RawPairing τ k l)

omit [Fintype B] in
private theorem rowQuotient_symm_source (c : B) (a : Fin ((τ c).squares+1)) :
    (rowQuotientEquiv τ k l b i π P).symm (Sum.inl (generatedSourceRowClass τ k l P c a))=
      generatedSourceRowClass τ k (growLength l b) (rawInsert τ k l b i π P) c a := by
  have h:=(rowQuotientEquiv τ k l b i π P).symm_apply_apply
    (generatedSourceRowClass τ k (growLength l b) (rawInsert τ k l b i π P) c a)
  rw [rowQuotient_source] at h
  exact h

omit [Fintype B] in
private theorem circleQuotient_symm_source (c : B) (a : Fin ((τ c).interior+4)) :
    (circleQuotientEquiv τ k l next b i π P).symm (generatedSourceCircleClass τ k l next P c a)=
      generatedSourceCircleClass τ k (growLength l b) next (rawInsert τ k l b i π P) c a := by
  have h:=(circleQuotientEquiv τ k l next b i π P).symm_apply_apply
    (generatedSourceCircleClass τ k (growLength l b) next (rawInsert τ k l b i π P) c a)
  rw [circleQuotient_source] at h
  exact h

omit [Fintype B] in
private theorem circleQuotient_symm_outer (c : B) (u : Fin 2) :
    (circleQuotientEquiv τ k l next b i π P).symm (Quotient.mk _ (Sum.inr (Sum.inl (c,u))))=
      Quotient.mk _ (Sum.inr (Sum.inl (c,u))) := by
  have h:=(circleQuotientEquiv τ k l next b i π P).symm_apply_apply
    (Quotient.mk _ (Sum.inr (Sum.inl (c,u))))
  rw [circleQuotient_outer] at h
  exact h

omit [Fintype B] in
private theorem circleQuotient_symm_retained (c : B) (e : Fin (l c)) (u : Fin 2) :
    (circleQuotientEquiv τ k l next b i π P).symm (generatedGramClass τ k l next P c e u)=
      generatedGramClass τ k (growLength l b) next (rawInsert τ k l b i π P)
        c (retainedEdge l b i c e) u := by
  have h:=(circleQuotientEquiv τ k l next b i π P).symm_apply_apply
    (generatedGramClass τ k (growLength l b) next (rawInsert τ k l b i π P)
      c (retainedEdge l b i c e) u)
  rw [circleQuotient_retained] at h
  exact h

noncomputable def lowerGeneratedLabels
    (X : GeneratedClassLabels τ k (growLength l b) next (rawInsert τ k l b i π P) d m) :
    GeneratedClassLabels τ k l next P d m where
  row R:=X.row ((rowQuotientEquiv τ k l b i π P).symm (Sum.inl R))
  circle C:=X.circle ((circleQuotientEquiv τ k l next b i π P).symm C)
  sourceRow_injective:=by
    intro c a v h
    apply X.sourceRow_injective c
    simpa only [rowQuotient_symm_source] using h
  sourceCircle_injective:=by
    intro c a v h
    apply X.sourceCircle_injective c
    simpa only [circleQuotient_symm_source] using h
  outer_distinct:=by
    intro c
    simpa only [circleQuotient_symm_outer] using X.outer_distinct c
  gram_distinct:=by
    intro c e
    change X.circle ((circleQuotientEquiv τ k l next b i π P).symm (generatedGramClass τ k l next P c e 0))≠
      X.circle ((circleQuotientEquiv τ k l next b i π P).symm (generatedGramClass τ k l next P c e 1))
    rw [circleQuotient_symm_retained,circleQuotient_symm_retained]
    exact X.gram_distinct c (retainedEdge l b i c e)

noncomputable def freshSampleLabel
    (X : GeneratedClassLabels τ k (growLength l b) next (rawInsert τ k l b i π P) d m) : Fin m :=
  X.row ((rowQuotientEquiv τ k l b i π P).symm (Sum.inr ()))

omit [Fintype B] in
private theorem gramLabel_injective (Y : GeneratedClassLabels τ k l next P d m)
    (c : B) (e : Fin (l c)) :
    Function.Injective (fun u : Fin 2=>Y.circle (generatedGramClass τ k l next P c e u)) := by
  intro u v h
  fin_cases u <;> fin_cases v
  · rfl
  · exact False.elim (Y.gram_distinct c e h)
  · exact False.elim (Y.gram_distinct c e h.symm)
  · rfl

noncomputable def insertGeneratedLabels (Y : GeneratedClassLabels τ k l next P d m) (x : Fin m) :
    GeneratedClassLabels τ k (growLength l b) next (rawInsert τ k l b i π P) d m where
  row R:=Sum.elim Y.row (fun _=>x) (rowQuotientEquiv τ k l b i π P R)
  circle C:=Y.circle (circleQuotientEquiv τ k l next b i π P C)
  sourceRow_injective:=by
    intro c a v h
    change Sum.elim Y.row (fun _=>x)
      (rowQuotientEquiv τ k l b i π P (generatedSourceRowClass τ k (growLength l b)
        (rawInsert τ k l b i π P) c a))=
      Sum.elim Y.row (fun _=>x)
      (rowQuotientEquiv τ k l b i π P (generatedSourceRowClass τ k (growLength l b)
        (rawInsert τ k l b i π P) c v)) at h
    rw [rowQuotient_source,rowQuotient_source] at h
    exact Y.sourceRow_injective c h
  sourceCircle_injective:=by
    intro c a v h
    change Y.circle (circleQuotientEquiv τ k l next b i π P
      (generatedSourceCircleClass τ k (growLength l b) next (rawInsert τ k l b i π P) c a))=
      Y.circle (circleQuotientEquiv τ k l next b i π P
      (generatedSourceCircleClass τ k (growLength l b) next (rawInsert τ k l b i π P) c v)) at h
    rw [circleQuotient_source,circleQuotient_source] at h
    exact Y.sourceCircle_injective c h
  outer_distinct:=by
    intro c
    change Y.circle (circleQuotientEquiv τ k l next b i π P (Quotient.mk _ (Sum.inr (Sum.inl (c,0)))))≠
      Y.circle (circleQuotientEquiv τ k l next b i π P (Quotient.mk _ (Sum.inr (Sum.inl (c,1)))))
    rw [circleQuotient_outer,circleQuotient_outer]
    exact Y.outer_distinct c
  gram_distinct:=by
    intro c e
    change Y.circle (circleQuotientEquiv τ k l next b i π P
      (generatedGramClass τ k (growLength l b) next (rawInsert τ k l b i π P) c e 0))≠
      Y.circle (circleQuotientEquiv τ k l next b i π P
      (generatedGramClass τ k (growLength l b) next (rawInsert τ k l b i π P) c e 1))
    rcases gramEdge_old_or_new l b i c e with ⟨v,rfl⟩|⟨hc,he⟩
    · rw [circleQuotient_retained,circleQuotient_retained]
      exact Y.gram_distinct c v
    · subst c
      change e=newSplitEdge l b i at he
      subst e
      rw [circleQuotient_new,circleQuotient_new]
      intro h
      have hh:=π.symm.injective (gramLabel_injective τ k l next P Y b i h)
      have hn : (0 : Fin 2)≠1:=by decide
      exact hn hh

 omit [Fintype B] in
 theorem lowerGeneratedLabels_insert (Y : GeneratedClassLabels τ k l next P d m) (x : Fin m) :
    lowerGeneratedLabels τ k l next b i π P (insertGeneratedLabels τ k l next b i π P Y x)=Y := by
  apply GeneratedClassLabels.ext
  · funext R
    change Sum.elim Y.row (fun _=>x)
      (rowQuotientEquiv τ k l b i π P ((rowQuotientEquiv τ k l b i π P).symm (Sum.inl R)))=Y.row R
    rw [Equiv.apply_symm_apply]
    rfl
  · funext C
    change Y.circle (circleQuotientEquiv τ k l next b i π P
      ((circleQuotientEquiv τ k l next b i π P).symm C))=Y.circle C
    rw [Equiv.apply_symm_apply]

 omit [Fintype B] in
 theorem freshSampleLabel_insert (Y : GeneratedClassLabels τ k l next P d m) (x : Fin m) :
    freshSampleLabel τ k l next b i π P (insertGeneratedLabels τ k l next b i π P Y x)=x := by
  change Sum.elim Y.row (fun _=>x)
    (rowQuotientEquiv τ k l b i π P ((rowQuotientEquiv τ k l b i π P).symm (Sum.inr ())))=x
  rw [Equiv.apply_symm_apply]
  rfl

 omit [Fintype B] in
 theorem insertGeneratedLabels_lower
    (X : GeneratedClassLabels τ k (growLength l b) next (rawInsert τ k l b i π P) d m) :
    insertGeneratedLabels τ k l next b i π P (lowerGeneratedLabels τ k l next b i π P X)
      (freshSampleLabel τ k l next b i π P X)=X := by
  apply GeneratedClassLabels.ext
  · funext R
    change Sum.elim (fun R=>X.row ((rowQuotientEquiv τ k l b i π P).symm (Sum.inl R)))
      (fun _=>X.row ((rowQuotientEquiv τ k l b i π P).symm (Sum.inr ())))
        (rowQuotientEquiv τ k l b i π P R)=X.row R
    cases h : rowQuotientEquiv τ k l b i π P R with
    | inl r => exact congrArg X.row (by rw [←h,Equiv.symm_apply_apply])
    | inr u => cases u;exact congrArg X.row (by rw [←h,Equiv.symm_apply_apply])
  · funext C
    change X.circle ((circleQuotientEquiv τ k l next b i π P).symm
      (circleQuotientEquiv τ k l next b i π P C))=X.circle C
    rw [Equiv.symm_apply_apply]

noncomputable def generatedLabelFamilyEquiv :
    GeneratedClassLabels τ k (growLength l b) next (rawInsert τ k l b i π P) d m ≃
      GeneratedClassLabels τ k l next P d m × Fin m where
  toFun X:=(lowerGeneratedLabels τ k l next b i π P X,freshSampleLabel τ k l next b i π P X)
  invFun Y:=insertGeneratedLabels τ k l next b i π P Y.1 Y.2
  left_inv:=insertGeneratedLabels_lower τ k l next b i π P
  right_inv Y:=Prod.ext (lowerGeneratedLabels_insert τ k l next b i π P Y.1 Y.2)
    (freshSampleLabel_insert τ k l next b i π P Y.1 Y.2)

 omit [Fintype B] in
 theorem generatedLabelFamily_card :
    Nat.card (GeneratedClassLabels τ k (growLength l b) next (rawInsert τ k l b i π P) d m)=
      Nat.card (GeneratedClassLabels τ k l next P d m)*m := by
  rw [Nat.card_congr (generatedLabelFamilyEquiv τ k l next b i π P),Nat.card_prod,Nat.card_fin]
end Fixed
end FreeSqueeze
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `squeeze_numeric_family` -/

section

/-! # The genuine fixed-orientation numerical singleton family

The actual shorter numeric word and one arbitrary fresh sample label
parametrize the full upper numeric fiber, including unrelated numerical
coincidences. Every original source embedding and outer port is retained.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B] {d m : ℕ}
namespace FreeSqueeze
section Fixed
variable (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (next : B→ B)
  (b : B) (i : Fin (l b)) (π : Equiv.Perm (Fin 2)) (P : RawPairing τ k l)

noncomputable def numericLabelFamilyEquiv :
    SameRawNumericLabels τ k (growLength l b) next (rawInsert τ k l b i π P) d m ≃
      SameRawNumericLabels τ k l next P d m × Fin m :=
  sameRawGeneratedLabelEquiv.trans ((generatedLabelFamilyEquiv τ k l next b i π P).trans
    (Equiv.prodCongr sameRawGeneratedLabelEquiv.symm (Equiv.refl _)))

noncomputable def insertNumericLabels (Y : SameRawNumericLabels τ k l next P d m) (x : Fin m) :
    SameRawNumericLabels τ k (growLength l b) next (rawInsert τ k l b i π P) d m :=
  (insertGeneratedLabels τ k l next b i π P Y.toGenerated x).toNumeric

 omit [Fintype B] in
 theorem numericLabelFamilyEquiv_insert (Y : SameRawNumericLabels τ k l next P d m) (x : Fin m) :
    numericLabelFamilyEquiv τ k l next b i π P (insertNumericLabels τ k l next b i π P Y x)=(Y,x) := by
  change (numericLabelFamilyEquiv τ k l next b i π P)
    ((numericLabelFamilyEquiv τ k l next b i π P).symm (Y,x))=(Y,x)
  exact Equiv.apply_symm_apply _ _

 omit [Fintype B] in
 theorem insertNumericLabels_familyEquiv
    (X : SameRawNumericLabels τ k (growLength l b) next (rawInsert τ k l b i π P) d m) :
    insertNumericLabels τ k l next b i π P (numericLabelFamilyEquiv τ k l next b i π P X).1
      (numericLabelFamilyEquiv τ k l next b i π P X).2=X := by
  change (numericLabelFamilyEquiv τ k l next b i π P).symm
    ((numericLabelFamilyEquiv τ k l next b i π P) X)=X
  exact Equiv.symm_apply_apply _ _

 omit [Fintype B] in
 theorem numericLabelFamily_card :
    Nat.card (SameRawNumericLabels τ k (growLength l b) next (rawInsert τ k l b i π P) d m)=
      Nat.card (SameRawNumericLabels τ k l next P d m)*m := by
  rw [sameRawGeneratedLabels_card,generatedLabelFamily_card,←sameRawGeneratedLabels_card]

 omit [Fintype B] in
 theorem insertNumericLabels_sourceRows (Y : SameRawNumericLabels τ k l next P d m) (x : Fin m) :
    (insertNumericLabels τ k l next b i π P Y x).sourceRows=Y.sourceRows := by
  funext c
  apply Function.Embedding.ext
  intro a
  change Sum.elim Y.toGenerated.row (fun _=>x)
    (rowQuotientEquiv τ k l b i π P
      (generatedSourceRowClass τ k (growLength l b) (rawInsert τ k l b i π P) c a))=Y.sourceRows c a
  rw [rowQuotient_source]
  exact Y.rowClassLabels_source c a

 omit [Fintype B] in
 theorem insertNumericLabels_sourceCircles (Y : SameRawNumericLabels τ k l next P d m) (x : Fin m) :
    (insertNumericLabels τ k l next b i π P Y x).sourceCircles=Y.sourceCircles := by
  funext c
  apply Function.Embedding.ext
  intro a
  change Y.toGenerated.circle (circleQuotientEquiv τ k l next b i π P
    (generatedSourceCircleClass τ k (growLength l b) next (rawInsert τ k l b i π P) c a))=Y.sourceCircles c a
  rw [circleQuotient_source]
  rfl

 omit [Fintype B] in
 theorem insertNumericLabels_outerLeft (Y : SameRawNumericLabels τ k l next P d m) (x : Fin m) :
    (insertNumericLabels τ k l next b i π P Y x).outerLeft=Y.outerLeft := by
  funext c
  change Y.toGenerated.circle (circleQuotientEquiv τ k l next b i π P
    (Quotient.mk _ (Sum.inr (Sum.inl (c,0)))))=Y.outerLeft c
  rw [circleQuotient_outer]
  rfl

 omit [Fintype B] in
 theorem insertNumericLabels_outerRight (Y : SameRawNumericLabels τ k l next P d m) (x : Fin m) :
    (insertNumericLabels τ k l next b i π P Y x).outerRight=Y.outerRight := by
  funext c
  change Y.toGenerated.circle (circleQuotientEquiv τ k l next b i π P
    (Quotient.mk _ (Sum.inr (Sum.inl (c,1)))))=Y.outerRight c
  rw [circleQuotient_outer]
  rfl
end Fixed
end FreeSqueeze
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `squeeze_word` -/

section

/-! # Actual shorter admissible word at every positive singleton walk row

The lower insertion index is computed from the original chronological
position. Original source and outer labels are retained literally.
The full original raw matching is rebuilt using only the recovered port
permutation and this computed shorter word.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite
variable {B : Type*} [Fintype B]
namespace ProtectedFreeEar

omit [Fintype B] in
theorem wordCast_squeezeSingleton (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} {l r : B → ℕ} (h : l=r) (X : Word τ k next d m l) (b : B) (q : Fin (l b)) :
    GeneratedFreeSingleton τ k r (wordCast τ k next h X).1 b (Fin.cast (congrFun h b) q) ↔
      GeneratedFreeSingleton τ k l X.1 b q := by
  cases h
  rfl

noncomputable def squeezeIndex (l : B → ℕ) (b : B) (q : Fin (l b)) (hq : 0 < q.val) :
    Fin (loopLowerLength l b b) :=
  ⟨q.val-1,by simp only [loopLowerLength,ite_true];have h:=q.isLt;omega⟩

omit [Fintype B] in
theorem squeezeIndex_edge (l : B → ℕ) (b : B) (q : Fin (l b)) (hq : 0 < q.val) :
    Fin.cast (congrFun (loopGrow_eq l b q).symm b) q=
      FreeSqueeze.newSplitEdge (loopLowerLength l b) b (squeezeIndex l b q hq) := by
  apply Fin.ext
  rw [FreeSqueeze.newSplitEdge_val]
  change q.val=q.val-1+1
  omega

noncomputable def squeezeUpperWord (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} {l : B → ℕ} (X : Word τ k next d m l) (b : B) (q : Fin (l b)) :
    Word τ k next d m (FreeSqueeze.growLength (loopLowerLength l b) b) :=
  wordCast τ k next (loopGrow_eq l b q).symm X

omit [Fintype B] in
theorem squeezeUpperWord_at (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} {l : B → ℕ} (X : Word τ k next d m l) (b : B) (q : Fin (l b))
    (hq : 0 < q.val) (hs : GeneratedFreeSingleton τ k l X.1 b q) :
    GeneratedFreeSingleton τ k (FreeSqueeze.growLength (loopLowerLength l b) b)
      (squeezeUpperWord τ k next X b q).1 b
      (FreeSqueeze.newSplitEdge (loopLowerLength l b) b (squeezeIndex l b q hq)) := by
  have h:=(wordCast_squeezeSingleton τ k next (loopGrow_eq l b q).symm X b q).mpr hs
  rw [squeezeIndex_edge l b q hq] at h
  exact h

noncomputable def squeezeOrientation (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} {l : B → ℕ} (X : Word τ k next d m l) (b : B) (q : Fin (l b))
    (hq : 0 < q.val) (hs : GeneratedFreeSingleton τ k l X.1 b q) : Equiv.Perm (Fin 2) := by
  let L:=loopLowerLength l b
  let i:=squeezeIndex l b q hq
  let Y:=squeezeUpperWord τ k next X b q
  let v:=FreeSqueeze.newSplitEdge L b i
  have h:=squeezeUpperWord_at τ k next X b q hq hs
  exact FreeSqueeze.singletonOrientation τ k L b i Y.2.sourceRows Y.2.sourceCircles Y.2.walkRows
    Y.2.gramCircles Y.2.outerLeft Y.2.outerRight Y.2.pairing h (Y.2.gram_distinct b v)

noncomputable def eraseSqueezeWord (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} {l : B → ℕ} (X : Word τ k next d m l) (b : B) (q : Fin (l b))
    (hq : 0 < q.val) (hs : GeneratedFreeSingleton τ k l X.1 b q) :
    Word τ k next d m (loopLowerLength l b) := by
  let L:=loopLowerLength l b
  let i:=squeezeIndex l b q hq
  let Y:=squeezeUpperWord τ k next X b q
  let v:=FreeSqueeze.newSplitEdge L b i
  have h:=squeezeUpperWord_at τ k next X b q hq hs
  exact ⟨FreeSqueeze.erasedRaw τ k L b i Y.2.sourceRows Y.2.sourceCircles Y.2.walkRows
    Y.2.gramCircles Y.2.outerLeft Y.2.outerRight Y.2.pairing h (Y.2.gram_distinct b v),
    FreeSqueeze.erasedNumericLabels τ k L b i Y.2.sourceRows Y.2.sourceCircles Y.2.walkRows
      Y.2.gramCircles Y.2.outerLeft Y.2.outerRight Y.2.pairing h (Y.2.gram_distinct b v)
      next Y.2.anchor Y.2.trace Y.2.outer_distinct Y.2.gram_distinct⟩

section Facts
variable (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
  {d m : ℕ} {l : B → ℕ} (X : Word τ k next d m l) (b : B) (q : Fin (l b))
  (hq : 0 < q.val) (hs : GeneratedFreeSingleton τ k l X.1 b q)

omit [Fintype B] in
theorem eraseSqueezeWord_originalData :
    originalData τ k next (eraseSqueezeWord τ k next X b q hq hs)=originalData τ k next X :=
  wordCast_originalData τ k next (loopGrow_eq l b q).symm X

omit [Fintype B] in
theorem eraseSqueezeWord_raw_rebuild :
    FreeSqueeze.rawInsert τ k (loopLowerLength l b) b (squeezeIndex l b q hq)
      (squeezeOrientation τ k next X b q hq hs) (eraseSqueezeWord τ k next X b q hq hs).1=
        (squeezeUpperWord τ k next X b q).1 := by
  let L:=loopLowerLength l b
  let i:=squeezeIndex l b q hq
  let Y:=squeezeUpperWord τ k next X b q
  let v:=FreeSqueeze.newSplitEdge L b i
  have h:=squeezeUpperWord_at τ k next X b q hq hs
  exact FreeSqueeze.erasedRaw_rebuild τ k L b i Y.2.sourceRows Y.2.sourceCircles Y.2.walkRows
    Y.2.gramCircles Y.2.outerLeft Y.2.outerRight Y.2.pairing h (Y.2.gram_distinct b v)

theorem eraseSqueezeWord_deficit :
    generatedClassDeficit τ k (loopLowerLength l b) next (eraseSqueezeWord τ k next X b q hq hs).1=
      generatedClassDeficit τ k l next X.1 := by
  have h:=FreeSqueeze.rawInsert_deficit τ k (loopLowerLength l b) next b (squeezeIndex l b q hq)
    (squeezeOrientation τ k next X b q hq hs) (eraseSqueezeWord τ k next X b q hq hs).1
  rw [eraseSqueezeWord_raw_rebuild τ k next X b q hq hs] at h
  exact h.symm.trans (wordCast_deficit τ k next (loopGrow_eq l b q).symm X)
end Facts
end ProtectedFreeEar
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
