import graph.vertical.root.pair.free.interval_label_coordinates
import graph.offdiag.gram.rooted.local_word_family

/-!
# Interval local pattern

This module collects the following parts, each in its own section:

- `interval_label_family`: Exact independent numerical classes of a leading interval graft
- `interval_rooted_family`: Exact independent rooted forest factor of a mixed interval
- `interval_local_pattern`: The actual proper local generated pattern of any numeric Gram graft
-/

/-! ## `interval_label_family` -/

section

/-! # Exact independent numerical classes of a leading interval graft

All admissible labels on the literal grafted raw word are equivalent to
an admissible shorter mixed word and arbitrary local Gram class labels
sharing its one actual sample root. Unrelated numerical values may
coincide across either piece. This is a local family theorem; no global
extraction or canonical pruning fiber is assumed.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B] {t d m : ℕ}
namespace FreeInterval
section Family
variable (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) (next : B → B)
  (b : B) (p : Fin (l b+1)) (g : GramWickPattern t) (W : GramPatternPairing g)
  (ht : 0 < t) (hδ : gramDimensionDeficit g=0) (P : RawPairing τ k l)

structure LeadingIntervalLabelData where
  old : GeneratedClassLabels τ k l next P d m
  row : Quotient g.sample → Fin m
  circle : Quotient (gramCoordinateSetoid W.val) → Fin d
  root : row (localRowRoot g ht)=old.row (oldRowRoot τ k l b p P)
  distinct : ∀e : Fin t,circle (Quotient.mk _ (e,0))≠circle (Quotient.mk _ (e,1))

omit [Fintype B] in
@[ext] theorem LeadingIntervalLabelData.ext
    {D E : LeadingIntervalLabelData τ k l next b p g W ht P (d:=d) (m:=m)}
    (ho : D.old=E.old) (hr : D.row=E.row) (hc : D.circle=E.circle) : D=E := by
  cases D
  cases E
  cases ho
  cases hr
  cases hc
  rfl

theorem rowQuotient_symm_source (c : B) (a : Fin ((τ c).squares+1)) :
    (rowQuotientEquiv τ k l b p g W ht hδ P).symm (Sum.inl (generatedSourceRowClass τ k l P c a))=
      generatedSourceRowClass τ k (growLength l b t) (rawInsert τ k l b p W.val P) c a := by
  have h:=(rowQuotientEquiv τ k l b p g W ht hδ P).symm_apply_apply
    (generatedSourceRowClass τ k (growLength l b t) (rawInsert τ k l b p W.val P) c a)
  rw [rowQuotient_source] at h
  exact h

omit [Fintype B] in
theorem circleQuotient_symm_source (c : B) (a : Fin ((τ c).interior+4)) :
    (circleQuotientEquiv τ k l next b p W.val P).symm (Sum.inl (generatedSourceCircleClass τ k l next P c a))=
      generatedSourceCircleClass τ k (growLength l b t) next (rawInsert τ k l b p W.val P) c a := by
  have h:=(circleQuotientEquiv τ k l next b p W.val P).symm_apply_apply
    (generatedSourceCircleClass τ k (growLength l b t) next (rawInsert τ k l b p W.val P) c a)
  rw [circleQuotient_source] at h
  exact h

omit [Fintype B] in
theorem circleQuotient_symm_outer (c : B) (u : Fin 2) :
    (circleQuotientEquiv τ k l next b p W.val P).symm (Sum.inl (Quotient.mk _ (Sum.inr (Sum.inl (c,u)))))=
      Quotient.mk _ (Sum.inr (Sum.inl (c,u))) := by
  have h:=(circleQuotientEquiv τ k l next b p W.val P).symm_apply_apply (Quotient.mk _ (Sum.inr (Sum.inl (c,u))))
  rw [circleQuotient_outer] at h
  exact h

omit [Fintype B] in
private theorem circleQuotient_symm_retained (c : B) (e : Fin (l c)) (u : Fin 2) :
    (circleQuotientEquiv τ k l next b p W.val P).symm (Sum.inl (generatedGramClass τ k l next P c e u))=
      generatedGramClass τ k (growLength l b t) next (rawInsert τ k l b p W.val P)
        c (retainedEdge (t:=t) l b p c e) u := by
  have h:=(circleQuotientEquiv τ k l next b p W.val P).symm_apply_apply
    (generatedGramClass τ k (growLength l b t) next (rawInsert τ k l b p W.val P)
      c (retainedEdge (t:=t) l b p c e) u)
  rw [circleQuotient_retained] at h
  exact h

omit [Fintype B] in
private theorem circleQuotient_symm_interval (e : Fin t) (u : Fin 2) :
    (circleQuotientEquiv τ k l next b p W.val P).symm (Sum.inr (Quotient.mk _ (e,u)))=
      generatedGramClass τ k (growLength l b t) next (rawInsert τ k l b p W.val P)
        b (intervalEdge (t:=t) l b p e) u := by
  have h:=(circleQuotientEquiv τ k l next b p W.val P).symm_apply_apply
    (generatedGramClass τ k (growLength l b t) next (rawInsert τ k l b p W.val P)
      b (intervalEdge (t:=t) l b p e) u)
  rw [circleQuotient_interval] at h
  exact h

noncomputable def lowerGeneratedLabels
    (X : GeneratedClassLabels τ k (growLength l b t) next (rawInsert τ k l b p W.val P) d m) :
    GeneratedClassLabels τ k l next P d m where
  row R:=X.row ((rowQuotientEquiv τ k l b p g W ht hδ P).symm (Sum.inl R))
  circle C:=X.circle ((circleQuotientEquiv τ k l next b p W.val P).symm (Sum.inl C))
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
    change X.circle ((circleQuotientEquiv τ k l next b p W.val P).symm (Sum.inl (generatedGramClass τ k l next P c e 0)))≠
      X.circle ((circleQuotientEquiv τ k l next b p W.val P).symm (Sum.inl (generatedGramClass τ k l next P c e 1)))
    rw [circleQuotient_symm_retained,circleQuotient_symm_retained]
    exact X.gram_distinct c (retainedEdge (t:=t) l b p c e)

noncomputable def leadingIntervalLabelData
    (X : GeneratedClassLabels τ k (growLength l b t) next (rawInsert τ k l b p W.val P) d m) :
    LeadingIntervalLabelData τ k l next b p g W ht P (d:=d) (m:=m) where
  old:=lowerGeneratedLabels τ k l next b p g W ht hδ P X
  row R:=X.row ((rowQuotientEquiv τ k l b p g W ht hδ P).symm (rowRight τ k l b p g ht P R))
  circle C:=X.circle ((circleQuotientEquiv τ k l next b p W.val P).symm (Sum.inr C))
  root:=by
    change X.row ((rowQuotientEquiv τ k l b p g W ht hδ P).symm (sharedRootRight (oldRowRoot τ k l b p P) (localRowRoot g ht) (localRowRoot g ht)))=
      X.row ((rowQuotientEquiv τ k l b p g W ht hδ P).symm (Sum.inl (oldRowRoot τ k l b p P)))
    rw [sharedRootRight_root]
  distinct:=by
    intro e
    change X.circle ((circleQuotientEquiv τ k l next b p W.val P).symm (Sum.inr (Quotient.mk _ (e,0))))≠
      X.circle ((circleQuotientEquiv τ k l next b p W.val P).symm (Sum.inr (Quotient.mk _ (e,1))))
    rw [circleQuotient_symm_interval,circleQuotient_symm_interval]
    exact X.gram_distinct b (intervalEdge (t:=t) l b p e)

noncomputable def insertLeadingIntervalLabels
    (D : LeadingIntervalLabelData τ k l next b p g W ht P (d:=d) (m:=m)) :
    GeneratedClassLabels τ k (growLength l b t) next (rawInsert τ k l b p W.val P) d m where
  row R:=Sum.elim D.old.row (fun C=>D.row C.val) ((rowQuotientEquiv τ k l b p g W ht hδ P) R)
  circle C:=Sum.elim D.old.circle D.circle ((circleQuotientEquiv τ k l next b p W.val P) C)
  sourceRow_injective:=by
    intro c a v h
    change Sum.elim D.old.row (fun C=>D.row C.val)
      ((rowQuotientEquiv τ k l b p g W ht hδ P) (generatedSourceRowClass τ k (growLength l b t) (rawInsert τ k l b p W.val P) c a))=
      Sum.elim D.old.row (fun C=>D.row C.val)
      ((rowQuotientEquiv τ k l b p g W ht hδ P) (generatedSourceRowClass τ k (growLength l b t) (rawInsert τ k l b p W.val P) c v)) at h
    rw [rowQuotient_source,rowQuotient_source] at h
    exact D.old.sourceRow_injective c h
  sourceCircle_injective:=by
    intro c a v h
    change Sum.elim D.old.circle D.circle
      ((circleQuotientEquiv τ k l next b p W.val P) (generatedSourceCircleClass τ k (growLength l b t) next (rawInsert τ k l b p W.val P) c a))=
      Sum.elim D.old.circle D.circle
      ((circleQuotientEquiv τ k l next b p W.val P) (generatedSourceCircleClass τ k (growLength l b t) next (rawInsert τ k l b p W.val P) c v)) at h
    rw [circleQuotient_source,circleQuotient_source] at h
    exact D.old.sourceCircle_injective c h
  outer_distinct:=by
    intro c
    change Sum.elim D.old.circle D.circle ((circleQuotientEquiv τ k l next b p W.val P) (Quotient.mk _ (Sum.inr (Sum.inl (c,0)))))≠
      Sum.elim D.old.circle D.circle ((circleQuotientEquiv τ k l next b p W.val P) (Quotient.mk _ (Sum.inr (Sum.inl (c,1)))))
    rw [circleQuotient_outer,circleQuotient_outer]
    exact D.old.outer_distinct c
  gram_distinct:=by
    intro c e
    change Sum.elim D.old.circle D.circle
      ((circleQuotientEquiv τ k l next b p W.val P) (generatedGramClass τ k (growLength l b t) next (rawInsert τ k l b p W.val P) c e 0))≠
      Sum.elim D.old.circle D.circle
      ((circleQuotientEquiv τ k l next b p W.val P) (generatedGramClass τ k (growLength l b t) next (rawInsert τ k l b p W.val P) c e 1))
    rcases gramEdge_old_or_interval (t:=t) l b p c e with ⟨v,rfl⟩|⟨hc,v,he⟩
    · rw [circleQuotient_retained,circleQuotient_retained]
      exact D.old.gram_distinct c v
    · subst c
      change e=intervalEdge (t:=t) l b p v at he
      subst e
      rw [circleQuotient_interval,circleQuotient_interval]
      exact D.distinct v

theorem leadingIntervalLabelData_insert
    (D : LeadingIntervalLabelData τ k l next b p g W ht P (d:=d) (m:=m)) :
    leadingIntervalLabelData τ k l next b p g W ht hδ P
      (insertLeadingIntervalLabels τ k l next b p g W ht hδ P D)=D := by
  apply LeadingIntervalLabelData.ext
  · apply GeneratedClassLabels.ext
    · funext R
      change Sum.elim D.old.row (fun C=>D.row C.val) ((rowQuotientEquiv τ k l b p g W ht hδ P) ((rowQuotientEquiv τ k l b p g W ht hδ P).symm (Sum.inl R)))=D.old.row R
      rw [Equiv.apply_symm_apply]
      rfl
    · funext C
      change Sum.elim D.old.circle D.circle ((circleQuotientEquiv τ k l next b p W.val P) ((circleQuotientEquiv τ k l next b p W.val P).symm (Sum.inl C)))=D.old.circle C
      rw [Equiv.apply_symm_apply]
      rfl
  · funext R
    change Sum.elim D.old.row (fun C=>D.row C.val)
      ((rowQuotientEquiv τ k l b p g W ht hδ P) ((rowQuotientEquiv τ k l b p g W ht hδ P).symm (rowRight τ k l b p g ht P R)))=D.row R
    rw [Equiv.apply_symm_apply]
    by_cases hr:R=localRowRoot g ht
    · subst R
      change Sum.elim D.old.row (fun C=>D.row C.val)
        (sharedRootRight (oldRowRoot τ k l b p P) (localRowRoot g ht) (localRowRoot g ht))=_
      rw [sharedRootRight_root]
      exact D.root.symm
    · change Sum.elim D.old.row (fun C=>D.row C.val)
        (sharedRootRight (oldRowRoot τ k l b p P) (localRowRoot g ht) R)=_
      simp only [sharedRootRight,dite_eq_right hr,Sum.elim_inr]
  · funext C
    change Sum.elim D.old.circle D.circle ((circleQuotientEquiv τ k l next b p W.val P) ((circleQuotientEquiv τ k l next b p W.val P).symm (Sum.inr C)))=D.circle C
    rw [Equiv.apply_symm_apply]
    rfl

theorem insertLeadingIntervalLabels_data
    (X : GeneratedClassLabels τ k (growLength l b t) next (rawInsert τ k l b p W.val P) d m) :
    insertLeadingIntervalLabels τ k l next b p g W ht hδ P
      (leadingIntervalLabelData τ k l next b p g W ht hδ P X)=X := by
  apply GeneratedClassLabels.ext
  · funext R
    obtain ⟨v,rfl⟩:=(rowQuotientEquiv τ k l b p g W ht hδ P).symm.surjective R
    cases v with
    | inl R =>
      change Sum.elim (lowerGeneratedLabels τ k l next b p g W ht hδ P X).row
        (fun C=>(leadingIntervalLabelData τ k l next b p g W ht hδ P X).row C.val)
        ((rowQuotientEquiv τ k l b p g W ht hδ P) ((rowQuotientEquiv τ k l b p g W ht hδ P).symm (Sum.inl R)))=X.row ((rowQuotientEquiv τ k l b p g W ht hδ P).symm (Sum.inl R))
      rw [Equiv.apply_symm_apply]
      rfl
    | inr C =>
      change Sum.elim (lowerGeneratedLabels τ k l next b p g W ht hδ P X).row
        (fun C=>(leadingIntervalLabelData τ k l next b p g W ht hδ P X).row C.val)
        ((rowQuotientEquiv τ k l b p g W ht hδ P) ((rowQuotientEquiv τ k l b p g W ht hδ P).symm (Sum.inr C)))=X.row ((rowQuotientEquiv τ k l b p g W ht hδ P).symm (Sum.inr C))
      rw [Equiv.apply_symm_apply]
      change X.row ((rowQuotientEquiv τ k l b p g W ht hδ P).symm (sharedRootRight (oldRowRoot τ k l b p P) (localRowRoot g ht) C.val))=_
      simp only [sharedRootRight,dite_eq_right C.property]
  · funext C
    obtain ⟨v,rfl⟩:=(circleQuotientEquiv τ k l next b p W.val P).symm.surjective C
    cases v with
    | inl C =>
      change Sum.elim (lowerGeneratedLabels τ k l next b p g W ht hδ P X).circle
        (leadingIntervalLabelData τ k l next b p g W ht hδ P X).circle
        ((circleQuotientEquiv τ k l next b p W.val P) ((circleQuotientEquiv τ k l next b p W.val P).symm (Sum.inl C)))=X.circle ((circleQuotientEquiv τ k l next b p W.val P).symm (Sum.inl C))
      rw [Equiv.apply_symm_apply]
      rfl
    | inr C =>
      change Sum.elim (lowerGeneratedLabels τ k l next b p g W ht hδ P X).circle
        (leadingIntervalLabelData τ k l next b p g W ht hδ P X).circle
        ((circleQuotientEquiv τ k l next b p W.val P) ((circleQuotientEquiv τ k l next b p W.val P).symm (Sum.inr C)))=X.circle ((circleQuotientEquiv τ k l next b p W.val P).symm (Sum.inr C))
      rw [Equiv.apply_symm_apply]
      rfl

noncomputable def leadingIntervalLabelEquiv :
    GeneratedClassLabels τ k (growLength l b t) next (rawInsert τ k l b p W.val P) d m ≃
      LeadingIntervalLabelData τ k l next b p g W ht P (d:=d) (m:=m) where
  toFun:=leadingIntervalLabelData τ k l next b p g W ht hδ P
  invFun:=insertLeadingIntervalLabels τ k l next b p g W ht hδ P
  left_inv:=insertLeadingIntervalLabels_data τ k l next b p g W ht hδ P
  right_inv:=leadingIntervalLabelData_insert τ k l next b p g W ht hδ P

end Family
end FreeInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `interval_rooted_family` -/

section

/-! # Exact independent rooted forest factor of a mixed interval

The shared root has its value supplied by the actual shorter word. Every
other local generated sample class is arbitrary, and local proper circle
labels are independent of all retained labels. The resulting finite
factor is the genuine rooted leading Gram weight, with no depletion or
power-basis approximation.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B] {t d m : ℕ}
namespace FreeInterval

abbrev RootedIntervalLabels (g : GramWickPattern t) (W : GramPatternPairing g) (ht : 0 < t)
    (d m : ℕ) :=
  ({R : Quotient g.sample // R ≠ localRowRoot g ht} → Fin m) ×
    GramGeneratedCoordinateClassLabels W.val d

section Family
variable (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) (next : B → B)
  (b : B) (p : Fin (l b+1)) (g : GramWickPattern t) (W : GramPatternPairing g)
  (ht : 0 < t) (P : RawPairing τ k l)

noncomputable def leadingIntervalDataProductEquiv :
    LeadingIntervalLabelData τ k l next b p g W ht P (d:=d) (m:=m) ≃
      GeneratedClassLabels τ k l next P d m × RootedIntervalLabels g W ht d m where
  toFun D:=(D.old,(fun R=>D.row R.val,⟨D.circle,D.distinct⟩))
  invFun D:={
    old:=D.1
    row:=fun R=>if h:R=localRowRoot g ht then D.1.row (oldRowRoot τ k l b p P) else D.2.1 ⟨R,h⟩
    circle:=D.2.2.val
    root:=by simp
    distinct:=D.2.2.property }
  left_inv D:=by
    apply LeadingIntervalLabelData.ext
    · rfl
    · funext R
      change (if h:R=localRowRoot g ht then D.old.row (oldRowRoot τ k l b p P) else D.row R)=D.row R
      by_cases hr:R=localRowRoot g ht
      · subst R
        simp only [dite_eq_ite,ite_true]
        exact D.root.symm
      · simp only [dite_eq_right hr]
    · rfl
  right_inv D:=by
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · funext R
        change (if h:R.val=localRowRoot g ht then D.1.row (oldRowRoot τ k l b p P) else D.2.1 ⟨R.val,h⟩)=D.2.1 R
        simp only [dite_eq_right R.property]
      · rfl

noncomputable def leadingIntervalGeneratedProductEquiv (hδ : gramDimensionDeficit g=0) :
    GeneratedClassLabels τ k (growLength l b t) next (rawInsert τ k l b p W.val P) d m ≃
      GeneratedClassLabels τ k l next P d m × RootedIntervalLabels g W ht d m :=
  (leadingIntervalLabelEquiv τ k l next b p g W ht hδ P).trans
    (leadingIntervalDataProductEquiv τ k l next b p g W ht P)

noncomputable def leadingIntervalNumericProductEquiv (hδ : gramDimensionDeficit g=0) :
    SameRawNumericLabels τ k (growLength l b t) next (rawInsert τ k l b p W.val P) d m ≃
      SameRawNumericLabels τ k l next P d m × RootedIntervalLabels g W ht d m :=
  sameRawGeneratedLabelEquiv.trans ((leadingIntervalGeneratedProductEquiv τ k l next b p g W ht P hδ).trans
    (Equiv.prodCongr sameRawGeneratedLabelEquiv.symm (Equiv.refl _)))

theorem rootedIntervalLabels_card (hδ : gramDimensionDeficit g=0) :
    Nat.card (RootedIntervalLabels g W ht d m)=Nat.card (GramRootedGeneratedClassLabels W.val ht d m) := by
  have hs : gramSampleSetoid W.val=g.sample:=
    congrArg GramWickPattern.sample (gramMinimalPattern_eq_of_zero_deficit g W ht hδ)
  rw [gramRootedGeneratedClassLabels_card]
  rw [RootedIntervalLabels,Nat.card_prod,Nat.card_fun,Nat.card_fin,natCard_ne_point,hs]

theorem leadingIntervalNumericLabels_card (hδ : gramDimensionDeficit g=0) :
    Nat.card (SameRawNumericLabels τ k (growLength l b t) next (rawInsert τ k l b p W.val P) d m)=
      Nat.card (SameRawNumericLabels τ k l next P d m)*
        Nat.card (GramRootedGeneratedClassLabels W.val ht d m) := by
  rw [Nat.card_congr (leadingIntervalNumericProductEquiv τ k l next b p g W ht P hδ),Nat.card_prod,
    rootedIntervalLabels_card g W ht hδ]

theorem leadingIntervalNormalizedNumericWeight (hδ : gramDimensionDeficit g=0) :
    (Nat.card (SameRawNumericLabels τ k (growLength l b t) next (rawInsert τ k l b p W.val P) d m) : ℝ)*
        ((d : ℝ)⁻¹)^(2*generatedClassEdgeCount τ (growLength l b t))=
      ((Nat.card (SameRawNumericLabels τ k l next P d m) : ℝ)*
        ((d : ℝ)⁻¹)^(2*generatedClassEdgeCount τ l))*gramRootedGeneratedColorWeight W.val ht d m := by
  rw [leadingIntervalNumericLabels_card τ k l next b p g W ht P hδ,interval_edgeCount,Nat.cast_mul,
    Nat.mul_add,pow_add,gramRootedGeneratedColorWeight]
  ring
end Family

noncomputable def leadingIntervalFiniteMass (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (next : B → B) (b : B) (p : Fin (l b+1)) (P : RawPairing τ k l) (t d m : ℕ) : ℝ :=
  ∑ C : GramMinimalConfiguration t,
    if gramDimensionDeficit C.1=0 then
      (Nat.card (SameRawNumericLabels τ k (growLength l b t) next
        (rawInsert τ k l b p (gramMinimalConfigurationRaw C) P) d m) : ℝ)*
          ((d : ℝ)⁻¹)^(2*generatedClassEdgeCount τ (growLength l b t)) else 0

theorem leadingIntervalFiniteMass_eq_rooted (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (next : B → B) (b : B) (p : Fin (l b+1)) (P : RawPairing τ k l) (ht : 0 < t) :
    leadingIntervalFiniteMass τ k l next b p P t d m=
      ((Nat.card (SameRawNumericLabels τ k l next P d m) : ℝ)*
        ((d : ℝ)⁻¹)^(2*generatedClassEdgeCount τ l))*gramRootedLeadingTraceMoment ht d m := by
  rw [leadingIntervalFiniteMass,gramRootedLeadingTraceMoment,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro C _
  by_cases hδ:gramDimensionDeficit C.1=0
  · simp only [ite_eq_left hδ]
    exact leadingIntervalNormalizedNumericWeight τ k l next b p C.1 C.2.val ht P hδ
  · simp only [ite_eq_right hδ,mul_zero]

theorem leadingIntervalFiniteMass_eq_ncMPMoment (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (next : B → B) (b : B) (p : Fin (l b+1)) (P : RawPairing τ k l) (ht : 0 < t)
    (hd : 1 < d) (hm : 0 < m) :
    leadingIntervalFiniteMass τ k l next b p P t d m=
      ((Nat.card (SameRawNumericLabels τ k l next P d m) : ℝ)*
        ((d : ℝ)⁻¹)^(2*generatedClassEdgeCount τ l))*
        ((gramFiniteFeatureScale d)^t*FiniteNoncrossing.ncMPMoment (gramFiniteFeatureAspect d m) t) := by
  rw [leadingIntervalFiniteMass_eq_rooted τ k l next b p P ht,
    gramRootedLeadingTraceMoment_eq_ncMPMoment ht hd hm]

end FreeInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `interval_local_pattern` -/

section

/-! # The actual proper local generated pattern of any numeric Gram graft

Numerical port distinctness is inherited from the actual interval edges.
The local sample and coordinate kernels are the genuine original-mate
kernels. This builds the proper minimum needed to test local deficit,
without assuming a local pattern, labels, or leading count.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B] {t d m : ℕ}
namespace FreeInterval
section Local
variable (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) (next : B → B)
  (b : B) (p : Fin (l b+1)) (R : GramRawPairing t) (P : RawPairing τ k l)
  (X : SameRawNumericLabels τ k (growLength l b t) next (rawInsert τ k l b p R P) d m)

omit [Fintype B] in
theorem rawCircleQuotient_interval (e : Fin t) (u : Fin 2) :
    circleQuotientEquiv τ k l next b p R P
      (generatedGramClass τ k (growLength l b t) next (rawInsert τ k l b p R P)
        b (intervalEdge (t:=t) l b p e) u)=Sum.inr (Quotient.mk (gramCoordinateSetoid R) (e,u)) := by
  have h:=circleLabel_new τ k l next b p R P (e,u)
  rw [circleEquiv_gram_interval] at h
  exact h

omit [Fintype B] in
private theorem rawCircleQuotient_symm_interval (e : Fin t) (u : Fin 2) :
    (circleQuotientEquiv τ k l next b p R P).symm (Sum.inr (Quotient.mk (gramCoordinateSetoid R) (e,u)))=
      generatedGramClass τ k (growLength l b t) next (rawInsert τ k l b p R P)
        b (intervalEdge (t:=t) l b p e) u := by
  have h:=(circleQuotientEquiv τ k l next b p R P).symm_apply_apply
    (generatedGramClass τ k (growLength l b t) next (rawInsert τ k l b p R P)
      b (intervalEdge (t:=t) l b p e) u)
  rw [rawCircleQuotient_interval] at h
  exact h

noncomputable def localGeneratedCoordinateLabels : GramGeneratedCoordinateClassLabels R d := by
  refine ⟨fun C=>X.toGenerated.circle ((circleQuotientEquiv τ k l next b p R P).symm (Sum.inr C)),?_⟩
  intro e
  change X.toGenerated.circle ((circleQuotientEquiv τ k l next b p R P).symm
    (Sum.inr (Quotient.mk _ (e,0))))≠
    X.toGenerated.circle ((circleQuotientEquiv τ k l next b p R P).symm (Sum.inr (Quotient.mk _ (e,1))))
  rw [rawCircleQuotient_symm_interval,rawCircleQuotient_symm_interval]
  exact X.toGenerated.gram_distinct b (intervalEdge (t:=t) l b p e)

noncomputable def localGeneratedPattern : GramWickPattern t where
  sample:=gramSampleSetoid R
  coordinate:=gramCoordinateSetoid R
  coordinate_distinct e he:=
    (localGeneratedCoordinateLabels τ k l next b p R P X).property e
      (congrArg (localGeneratedCoordinateLabels τ k l next b p R P X).val (Quotient.sound he))

noncomputable def localGeneratedPairing : GramPatternPairing (localGeneratedPattern τ k l next b p R P X) := by
  refine ⟨R,?_⟩
  intro z
  apply Prod.ext
  · exact Quotient.sound (Relation.EqvGen.rel _ _ (GramSampleStep.mate z))
  · exact Quotient.sound (Relation.EqvGen.rel _ _ (GramCoordinateStep.mate z))

noncomputable def localGeneratedConfiguration : GramMinimalConfiguration t :=
  ⟨localGeneratedPattern τ k l next b p R P X,localGeneratedPairing τ k l next b p R P X,
    GramWickPattern.ext rfl rfl⟩

omit [Fintype B] in
theorem localGeneratedConfiguration_raw :
    gramMinimalConfigurationRaw (localGeneratedConfiguration τ k l next b p R P X)=R := rfl
end Local
end FreeInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
