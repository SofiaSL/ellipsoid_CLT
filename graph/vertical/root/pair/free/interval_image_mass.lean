import graph.vertical.root.pair.free.interval_local_pattern
import graph.vertical.root.pair.free.ear
import graph.vertical.root.pair.free.interval

/-!
# Interval image mass

This module collects the following parts, each in its own section:

- `interval_fixed_source_family`: Independent leading forests with literal original source data fixed
- `interval_primitive_equiv`: Full independent local leading-forest primitive
- `interval_closed_erasure`: Actual leading erasure from an original-slot closure test
- `interval_image_mass`: Exact MP mass of the actual single-graft raw image
-/

/-! ## `interval_fixed_source_family` -/

section

/-! # Independent leading forests with literal original source data fixed

The local forest family keeps every original source embedding and both
outer numerical ports. Conditioning on any actual source data therefore
leaves the complete rooted local label alphabet independent.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B] {t d m : ℕ}
namespace FreeInterval
open ProtectedFreeEar
section Fixed
variable (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) (next : B → B)
  (b : B) (p : Fin (l b+1)) (g : GramWickPattern t) (W : GramPatternPairing g)
  (ht : 0 < t) (P : RawPairing τ k l) (hδ : gramDimensionDeficit g=0)

theorem leadingIntervalNumericProduct_sourceRows
    (X : SameRawNumericLabels τ k (growLength l b t) next (rawInsert τ k l b p W.val P) d m) :
    (leadingIntervalNumericProductEquiv τ k l next b p g W ht P hδ X).1.sourceRows=X.sourceRows := by
  funext c
  apply Function.Embedding.ext
  intro a
  change X.toGenerated.row ((rowQuotientEquiv τ k l b p g W ht hδ P).symm
    (Sum.inl (generatedSourceRowClass τ k l P c a)))=X.sourceRows c a
  rw [rowQuotient_symm_source]
  exact X.rowClassLabels_source c a

theorem leadingIntervalNumericProduct_sourceCircles
    (X : SameRawNumericLabels τ k (growLength l b t) next (rawInsert τ k l b p W.val P) d m) :
    (leadingIntervalNumericProductEquiv τ k l next b p g W ht P hδ X).1.sourceCircles=X.sourceCircles := by
  funext c
  apply Function.Embedding.ext
  intro a
  change X.toGenerated.circle ((circleQuotientEquiv τ k l next b p W.val P).symm
    (Sum.inl (generatedSourceCircleClass τ k l next P c a)))=X.sourceCircles c a
  rw [circleQuotient_symm_source]
  rfl

theorem leadingIntervalNumericProduct_outerLeft
    (X : SameRawNumericLabels τ k (growLength l b t) next (rawInsert τ k l b p W.val P) d m) :
    (leadingIntervalNumericProductEquiv τ k l next b p g W ht P hδ X).1.outerLeft=X.outerLeft := by
  funext c
  change X.toGenerated.circle ((circleQuotientEquiv τ k l next b p W.val P).symm
    (Sum.inl (Quotient.mk _ (Sum.inr (Sum.inl (c,0))))))=X.outerLeft c
  rw [circleQuotient_symm_outer]
  rfl

theorem leadingIntervalNumericProduct_outerRight
    (X : SameRawNumericLabels τ k (growLength l b t) next (rawInsert τ k l b p W.val P) d m) :
    (leadingIntervalNumericProductEquiv τ k l next b p g W ht P hδ X).1.outerRight=X.outerRight := by
  funext c
  change X.toGenerated.circle ((circleQuotientEquiv τ k l next b p W.val P).symm
    (Sum.inl (Quotient.mk _ (Sum.inr (Sum.inl (c,1))))))=X.outerRight c
  rw [circleQuotient_symm_outer]
  rfl

theorem leadingIntervalNumericProduct_originalData
    (X : SameRawNumericLabels τ k (growLength l b t) next (rawInsert τ k l b p W.val P) d m) :
    originalData τ k next (⟨P,(leadingIntervalNumericProductEquiv τ k l next b p g W ht P hδ X).1⟩ :
      Word τ k next d m l)=
    originalData τ k next (⟨rawInsert τ k l b p W.val P,X⟩ : Word τ k next d m (growLength l b t)) := by
  change ((leadingIntervalNumericProductEquiv τ k l next b p g W ht P hδ X).1.sourceRows,
    (leadingIntervalNumericProductEquiv τ k l next b p g W ht P hδ X).1.sourceCircles,
    (leadingIntervalNumericProductEquiv τ k l next b p g W ht P hδ X).1.outerLeft,
    (leadingIntervalNumericProductEquiv τ k l next b p g W ht P hδ X).1.outerRight)=_
  rw [leadingIntervalNumericProduct_sourceRows,leadingIntervalNumericProduct_sourceCircles,
    leadingIntervalNumericProduct_outerLeft,leadingIntervalNumericProduct_outerRight]
  rfl

private def subtypeProductLeftEquiv {α β : Type*} (p : α → Prop) :
    {z : α × β // p z.1} ≃ {a : α // p a} × β where
  toFun z:=(⟨z.val.1,z.property⟩,z.val.2)
  invFun z:=⟨(z.1.val,z.2),z.1.property⟩
  left_inv z:=by cases z;rfl
  right_inv z:=by cases z;rfl

noncomputable def leadingIntervalFixedSourceNumericEquiv (O : OriginalData τ d m) :
    {X : SameRawNumericLabels τ k (growLength l b t) next (rawInsert τ k l b p W.val P) d m //
      originalData τ k next (⟨rawInsert τ k l b p W.val P,X⟩ : Word τ k next d m (growLength l b t))=O} ≃
      {Y : SameRawNumericLabels τ k l next P d m //
        originalData τ k next (⟨P,Y⟩ : Word τ k next d m l)=O} × RootedIntervalLabels g W ht d m :=
  ((leadingIntervalNumericProductEquiv τ k l next b p g W ht P hδ).subtypeEquiv
    (fun X=>by rw [leadingIntervalNumericProduct_originalData τ k l next b p g W ht P hδ X])).trans
      (subtypeProductLeftEquiv _)

include hδ in
theorem leadingIntervalFixedSourceNumeric_card (O : OriginalData τ d m) :
    Nat.card {X : SameRawNumericLabels τ k (growLength l b t) next (rawInsert τ k l b p W.val P) d m //
      originalData τ k next (⟨rawInsert τ k l b p W.val P,X⟩ : Word τ k next d m (growLength l b t))=O}=
      Nat.card {Y : SameRawNumericLabels τ k l next P d m //
        originalData τ k next (⟨P,Y⟩ : Word τ k next d m l)=O}*
          Nat.card (GramRootedGeneratedClassLabels W.val ht d m) := by
  rw [Nat.card_congr (leadingIntervalFixedSourceNumericEquiv τ k l next b p g W ht P hδ O),Nat.card_prod,
    rootedIntervalLabels_card g W ht hδ]
end Fixed
end FreeInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `interval_primitive_equiv` -/

section

/-! # Full independent local leading-forest primitive

A positive-length leading local minimum, an arbitrary proper shorter mixed
word, and independent root-removed local class labels reconstruct the
entire genuine grafted word. The output image predicate is literal raw
interval insertion; both injectivity and coverage of all admissible
labels in that raw image are proved. No global pruning fiber is asserted.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B] {t d m : ℕ}
namespace FreeInterval
open ProtectedFreeEar
section Primitive
variable (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) (next : B → B)
  (b : B) (p : Fin (l b+1)) (ht : 0 < t)

abbrev LeadingGraftInput := ΣC : GramZeroDefectSlice t,ΣP : RawPairing τ k l,
  SameRawNumericLabels τ k l next P d m × RootedIntervalLabels C.val.1 C.val.2.val ht d m

def IsLeadingGraft (Y : Word τ k next d m (growLength l b t)) : Prop :=
  ∃C : GramZeroDefectSlice t,∃P : RawPairing τ k l,
    rawInsert τ k l b p (gramMinimalConfigurationRaw C.val) P=Y.1

abbrev LeadingGraftOutput := {Y : Word τ k next d m (growLength l b t) // IsLeadingGraft τ k l next b p Y}

noncomputable def leadingGraftWord (x : LeadingGraftInput τ k l next ht (d:=d) (m:=m)) :
    Word τ k next d m (growLength l b t) :=
  ⟨rawInsert τ k l b p (gramMinimalConfigurationRaw x.1.val) x.2.1,
    (leadingIntervalNumericProductEquiv τ k l next b p x.1.val.1 x.1.val.2.val ht x.2.1 x.1.property).symm x.2.2⟩

noncomputable def leadingGraftOutput (x : LeadingGraftInput τ k l next ht (d:=d) (m:=m)) :
    LeadingGraftOutput (t:=t) τ k l next b p (d:=d) (m:=m) :=
  ⟨leadingGraftWord τ k l next b p ht x,⟨x.1,x.2.1,rfl⟩⟩

theorem leadingGraftOutput_injective : Function.Injective (leadingGraftOutput τ k l next b p ht (d:=d) (m:=m)) := by
  rintro ⟨C,P,X⟩ ⟨D,Q,Y⟩ h
  have hw:=congrArg Subtype.val h
  have hp:=congrArg (fun Z : Word τ k next d m (growLength l b t) => Z.1) hw
  change rawInsert τ k l b p (gramMinimalConfigurationRaw C.val) P=
    rawInsert τ k l b p (gramMinimalConfigurationRaw D.val) Q at hp
  have he : (gramMinimalConfigurationRaw C.val,P)=(gramMinimalConfigurationRaw D.val,Q):=
    rawInsert_joint_injective τ k l b p hp
  have hr:=congrArg Prod.fst he
  have hP:=congrArg Prod.snd he
  dsimp only at hr hP
  have hC : C=D:=Subtype.ext (gramMinimalConfigurationRaw_injective hr)
  subst D
  subst Q
  have hL:=eq_of_heq (Sigma.mk.inj_iff.mp hw).2
  change (leadingIntervalNumericProductEquiv τ k l next b p C.val.1 C.val.2.val ht P C.property).symm X=
    (leadingIntervalNumericProductEquiv τ k l next b p C.val.1 C.val.2.val ht P C.property).symm Y at hL
  have hX := (leadingIntervalNumericProductEquiv τ k l next b p C.val.1 C.val.2.val ht P C.property).symm.injective hL
  subst Y
  rfl

omit [Fintype B] in
private theorem leadingWord_cast_eq {P Q : RawPairing τ k (growLength l b t)} (h : P=Q)
    (Y : SameRawNumericLabels τ k (growLength l b t) next Q d m) :
    (⟨P,h.symm ▸ Y⟩ : Word τ k next d m (growLength l b t))=⟨Q,Y⟩ := by
  cases h
  rfl

theorem leadingGraftOutput_surjective : Function.Surjective (leadingGraftOutput τ k l next b p ht (d:=d) (m:=m)) := by
  rintro ⟨⟨Q,Y⟩,C,P,hr⟩
  let Y' : SameRawNumericLabels τ k (growLength l b t) next
      (rawInsert τ k l b p (gramMinimalConfigurationRaw C.val) P) d m:=hr.symm ▸ Y
  let E:=leadingIntervalNumericProductEquiv (d:=d) (m:=m) τ k l next b p C.val.1 C.val.2.val ht P C.property
  let X:=E Y'
  refine ⟨⟨C,P,X⟩,?_⟩
  apply Subtype.ext
  change (⟨rawInsert τ k l b p (gramMinimalConfigurationRaw C.val) P,E.symm X⟩ :
    Word τ k next d m (growLength l b t))=⟨Q,Y⟩
  have hx : E.symm X=Y':=E.symm_apply_apply Y'
  rw [hx]
  exact leadingWord_cast_eq τ k l next b hr Y

noncomputable def leadingGraftEquiv : LeadingGraftInput τ k l next ht (d:=d) (m:=m) ≃
    LeadingGraftOutput (t:=t) τ k l next b p (d:=d) (m:=m) :=
  Equiv.ofBijective (leadingGraftOutput τ k l next b p ht)
    ⟨leadingGraftOutput_injective τ k l next b p ht,leadingGraftOutput_surjective τ k l next b p ht⟩

end Primitive
end FreeInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `interval_closed_erasure` -/

section

/-! # Actual leading erasure from an original-slot closure test

Both raw restrictions and the local proper generated minimum are computed
from the original word. If that actual local minimum has deficit zero,
the proved primitive inverse supplies the proper shorter numeric word and
independent rooted local labels, with an exact full original raw rebuild.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B] {t d m : ℕ}
namespace FreeInterval
section Erasure
variable (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) (next : B → B)
  (b : B) (p : Fin (l b+1)) (Q : RawPairing τ k (growLength l b t))
  (X : SameRawNumericLabels τ k (growLength l b t) next Q d m)
  (hclosed : IntervalMateClosed τ k l b p Q)

noncomputable def closedIntervalGraftLabels :
    SameRawNumericLabels τ k (growLength l b t) next
      (rawInsert τ k l b p (intervalLocalRaw τ k l b p Q hclosed)
        (intervalRetainedRaw τ k l b p Q hclosed)) d m :=
  (intervalRaw_rebuild τ k l b p Q hclosed).symm ▸ X

noncomputable def closedIntervalLocalConfiguration : GramMinimalConfiguration t :=
  localGeneratedConfiguration τ k l next b p (intervalLocalRaw τ k l b p Q hclosed)
    (intervalRetainedRaw τ k l b p Q hclosed) (closedIntervalGraftLabels τ k l next b p Q X hclosed)

omit [Fintype B] in
theorem closedIntervalLocalConfiguration_raw :
    gramMinimalConfigurationRaw (closedIntervalLocalConfiguration τ k l next b p Q X hclosed)=
      intervalLocalRaw τ k l b p Q hclosed := rfl

omit [Fintype B] in
theorem closedInterval_leading_image
    (hδ : gramDimensionDeficit (closedIntervalLocalConfiguration τ k l next b p Q X hclosed).1=0) :
    IsLeadingGraft τ k l next b p (⟨Q,X⟩ : ProtectedFreeEar.Word τ k next d m (growLength l b t)) := by
  refine ⟨⟨closedIntervalLocalConfiguration τ k l next b p Q X hclosed,hδ⟩,
    intervalRetainedRaw τ k l b p Q hclosed,?_⟩
  rw [closedIntervalLocalConfiguration_raw]
  exact intervalRaw_rebuild τ k l b p Q hclosed

noncomputable def eraseClosedLeadingInterval (ht : 0 < t)
    (hδ : gramDimensionDeficit (closedIntervalLocalConfiguration τ k l next b p Q X hclosed).1=0) :
    LeadingGraftInput τ k l next ht (d:=d) (m:=m) :=
  (leadingGraftEquiv τ k l next b p ht).symm
    ⟨⟨Q,X⟩,closedInterval_leading_image τ k l next b p Q X hclosed hδ⟩

theorem eraseClosedLeadingInterval_rebuild (ht : 0 < t)
    (hδ : gramDimensionDeficit (closedIntervalLocalConfiguration τ k l next b p Q X hclosed).1=0) :
    leadingGraftWord τ k l next b p ht (eraseClosedLeadingInterval τ k l next b p Q X hclosed ht hδ)=
      (⟨Q,X⟩ : ProtectedFreeEar.Word τ k next d m (growLength l b t)) := by
  exact congrArg Subtype.val ((leadingGraftEquiv τ k l next b p ht).apply_symm_apply
    ⟨⟨Q,X⟩,closedInterval_leading_image τ k l next b p Q X hclosed hδ⟩)

theorem eraseClosedLeadingInterval_raw (ht : 0 < t)
    (hδ : gramDimensionDeficit (closedIntervalLocalConfiguration τ k l next b p Q X hclosed).1=0) :
    rawInsert τ k l b p
      (gramMinimalConfigurationRaw (eraseClosedLeadingInterval τ k l next b p Q X hclosed ht hδ).1.val)
      (eraseClosedLeadingInterval τ k l next b p Q X hclosed ht hδ).2.1=Q :=
  congrArg (fun Y : ProtectedFreeEar.Word τ k next d m (growLength l b t)=>Y.1)
    (eraseClosedLeadingInterval_rebuild τ k l next b p Q X hclosed ht hδ)

theorem eraseClosedLeadingInterval_deficit (ht : 0 < t)
    (hδ : gramDimensionDeficit (closedIntervalLocalConfiguration τ k l next b p Q X hclosed).1=0) :
    generatedClassDeficit τ k l next (eraseClosedLeadingInterval τ k l next b p Q X hclosed ht hδ).2.1=
      generatedClassDeficit τ k (growLength l b t) next Q := by
  let D:=eraseClosedLeadingInterval τ k l next b p Q X hclosed ht hδ
  have hh:=leading_rawInsert_deficit τ k l next b p D.1.val.1 D.1.val.2.val ht D.1.property D.2.1
  change generatedClassDeficit τ k (growLength l b t) next
    (rawInsert τ k l b p (gramMinimalConfigurationRaw D.1.val) D.2.1)=_ at hh
  rw [eraseClosedLeadingInterval_raw τ k l next b p Q X hclosed ht hδ] at hh
  exact hh.symm

end Erasure
end FreeInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `interval_image_mass` -/

section

/-! # Exact MP mass of the actual single-graft raw image

Different local minima and shorter raw words have different literal raw
outputs. The full primitive equivalence therefore converts the actual
finite output-image count to the genuine rooted leading MP coefficient.
This statement concerns one fixed chronological graft site, not global
maximal pruning fibers.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B] {t d m : ℕ}
namespace FreeInterval
open ProtectedFreeEar
noncomputable local instance imageMassRawFintype (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) :
    Fintype (RawPairing τ k l):=Fintype.ofFinite _
section Mass
variable (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) (next : B → B)
  (b : B) (p : Fin (l b+1)) (ht : 0 < t)

theorem leadingGraftOutput_card :
    Nat.card (LeadingGraftOutput (t:=t) τ k l next b p (d:=d) (m:=m))=
      ∑ C : GramZeroDefectSlice t,Nat.card (Word τ k next d m l)*
        Nat.card (GramRootedGeneratedClassLabels (gramMinimalConfigurationRaw C.val) ht d m) := by
  rw [Nat.card_congr (leadingGraftEquiv τ k l next b p ht).symm]
  change Nat.card (Σ C : GramZeroDefectSlice t,Σ P : RawPairing τ k l,
    SameRawNumericLabels τ k l next P d m × RootedIntervalLabels C.val.1 C.val.2.val ht d m)=_
  rw [Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro C _
  rw [Nat.card_sigma]
  calc
    (∑ P : RawPairing τ k l,Nat.card (SameRawNumericLabels τ k l next P d m ×
        RootedIntervalLabels C.val.1 C.val.2.val ht d m))=
      ∑ P : RawPairing τ k l,Nat.card (SameRawNumericLabels τ k l next P d m)*
        Nat.card (GramRootedGeneratedClassLabels (gramMinimalConfigurationRaw C.val) ht d m) := by
      apply Finset.sum_congr rfl
      intro P _
      rw [Nat.card_prod,rootedIntervalLabels_card C.val.1 C.val.2.val ht C.property]
      rfl
    _=Nat.card (Word τ k next d m l)*
        Nat.card (GramRootedGeneratedClassLabels (gramMinimalConfigurationRaw C.val) ht d m) := by
      rw [←Finset.sum_mul]
      have hw : Nat.card (Word τ k next d m l)=∑P : RawPairing τ k l,
          Nat.card (SameRawNumericLabels τ k l next P d m):=Nat.card_sigma
      rw [hw]

private theorem rootedLeading_zero_slice_sum :
    (∑ C : GramZeroDefectSlice t,gramRootedGeneratedColorWeight (gramMinimalConfigurationRaw C.val) ht d m)=
      gramRootedLeadingTraceMoment ht d m := by
  rw [gramRootedLeadingTraceMoment,←Finset.sum_filter]
  exact (Finset.sum_subtype (Finset.univ.filter (fun C : GramMinimalConfiguration t =>
    gramDimensionDeficit C.1=0)) (by simp)
      (fun C=>gramRootedGeneratedColorWeight (gramMinimalConfigurationRaw C) ht d m)).symm

theorem leadingGraftOutput_normalized_mass :
    (Nat.card (LeadingGraftOutput (t:=t) τ k l next b p (d:=d) (m:=m)) : ℝ)*
        ((d : ℝ)⁻¹)^(2*generatedClassEdgeCount τ (growLength l b t))=
      ((Nat.card (Word τ k next d m l) : ℝ)*((d : ℝ)⁻¹)^(2*generatedClassEdgeCount τ l))*
        gramRootedLeadingTraceMoment ht d m := by
  rw [leadingGraftOutput_card τ k l next b p ht,Nat.cast_sum,Finset.sum_mul,
    interval_edgeCount,←rootedLeading_zero_slice_sum ht,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro C _
  rw [Nat.cast_mul,Nat.mul_add,pow_add,gramRootedGeneratedColorWeight]
  ring

include ht in
theorem leadingGraftOutput_normalized_mass_eq_ncMPMoment (hd : 1 < d) (hm : 0 < m) :
    (Nat.card (LeadingGraftOutput (t:=t) τ k l next b p (d:=d) (m:=m)) : ℝ)*
        ((d : ℝ)⁻¹)^(2*generatedClassEdgeCount τ (growLength l b t))=
      ((Nat.card (Word τ k next d m l) : ℝ)*((d : ℝ)⁻¹)^(2*generatedClassEdgeCount τ l))*
        ((gramFiniteFeatureScale d)^t*FiniteNoncrossing.ncMPMoment (gramFiniteFeatureAspect d m) t) := by
  rw [leadingGraftOutput_normalized_mass τ k l next b p ht,
    gramRootedLeadingTraceMoment_eq_ncMPMoment ht hd hm]
end Mass
end FreeInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
