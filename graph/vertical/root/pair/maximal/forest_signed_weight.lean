import graph.vertical.root.pair.maximal.forest_row_recovery
import graph.vertical.root.pair.maximal.forest_circle_quotient
import graph.vertical.root.pair.generated.continuation_ledger

/-!
# Forest signed weight

This module collects the following parts, each in its own section:

- `forest_label_amalgamation`: Genuine upper generated labels from independent proper residual labels and every complete rooted leading decoration. Numerical coincidences between unrelated pieces remain arbitrary; all original sour
- `forest_label_product`: Full independent numerical product over a fixed actual maximal forest. The actual upper labels and proper residual labels times all independent root-removed local labels are genuinely equivalent. This
- `forest_row_quotient`: Exact generated sample quotient of the actual maximal forest. The literal shared root of every local leading piece is identified with its computed residual gap root. All nonroot sample classes are ind
- `forest_deficit`: The actual maximal leading forest preserves the original signed mixed dimension deficit. The row and coordinate counts follow from the whole genuine quotient equivalences, including all shared roots.
- `forest_signed_weight`: The whole signed residual weight factors over the genuine finite numeric forest product before any absolute value is taken. Its Gaussian normalization is the product of the actual rooted leading local
-/

/-! ## `forest_label_amalgamation` -/

section

/-! Genuine upper generated labels from independent proper residual labels
and every complete rooted leading decoration. Numerical coincidences
between unrelated pieces remain arbitrary; all original source injection
and original unequal-port conditions are proved in the actual word.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram FinitePartitionCycles
variable {B : Type*} [Fintype B]
namespace FreeLinearInterval
open FreeInterval ProtectedFreeEar
section Actual
variable (τ : B → FramedShape) (k : B → Fin 3) (next : B → B) {d m d' m' : ℕ} {l : B → ℕ}
  (P : RawPairing τ k l) (X : SameRawNumericLabels τ k l next P d m)
  (R : SameRawNumericLabels τ k (forestResidualLength τ k next P X) next
    (forestResidualRaw τ k next P X) d' m')
  (F : ∀ I : MaximalSite τ k next P X,RootedIntervalLabels
    (maximalLocalPattern τ k next P X I) (maximalLocalPairing τ k next P X I) I.val.length_pos d' m')

noncomputable def forestCirclePartLabels (Q : ForestCircleQuotientParts τ k next P X) : Fin d' :=
  match Q with
  | Sum.inl Q => R.toGenerated.circle Q
  | Sum.inr ⟨I,Q⟩ => (F I).2.val Q

noncomputable def forestUpperCircleClassLabels (Q : Quotient (generatedCircleSetoid τ k l next P)) : Fin d' :=
  forestCirclePartLabels τ k next P X R F (forestCircleQuotientEquiv τ k next P X Q)

 omit [Fintype B] in
 theorem forestUpperCircleClassLabels_source (b : B) (a : Fin ((τ b).interior+4)) :
    forestUpperCircleClassLabels τ k next P X R F (generatedSourceCircleClass τ k l next P b a)=
      R.sourceCircles b a := by
  exact congrArg (forestCirclePartLabels τ k next P X R F)
    (forestCircleQuotientEquiv_source τ k next P X b a)

 omit [Fintype B] in
 theorem forestUpperCircleClassLabels_outer (b : B) (u : Fin 2) :
    forestUpperCircleClassLabels τ k next P X R F (Quotient.mk _ (Sum.inr (Sum.inl (b,u))))=
      R.toGenerated.circle (Quotient.mk _ (Sum.inr (Sum.inl (b,u)))) := by
  exact congrArg (forestCirclePartLabels τ k next P X R F)
    (forestCircleQuotientEquiv_outer τ k next P X b u)

 omit [Fintype B] in
 theorem forestUpperCircleClassLabels_gram_retained (b : B)
    (e : Fin (forestResidualLength τ k next P X b)) (u : Fin 2) :
    forestUpperCircleClassLabels τ k next P X R F (Quotient.mk _
      (Sum.inr (Sum.inr ⟨b,forestRetainedEmbedding τ k next P X b e,u⟩)))=
        R.toGenerated.circle (Quotient.mk _ (Sum.inr (Sum.inr ⟨b,e,u⟩))) := by
  exact congrArg (forestCirclePartLabels τ k next P X R F)
    (forestCircleQuotientEquiv_gram_retained τ k next P X b e u)

 omit [Fintype B] in
 theorem forestUpperCircleClassLabels_local (I : MaximalSite τ k next P X)
    (Q : Quotient (gramCoordinateSetoid (maximalLocalPairing τ k next P X I).val)) :
    forestUpperCircleClassLabels τ k next P X R F (maximalLocalCircleClass τ k next P X I Q)=(F I).2.val Q := by
  induction Q using Quotient.inductionOn with
  | h c =>
    change forestUpperCircleClassLabels τ k next P X R F (Quotient.mk _ (circle τ I.val c))=_
    exact congrArg (forestCirclePartLabels τ k next P X R F)
      (forestCircleQuotientEquiv_local τ k next P X I c)

 omit [Fintype B] in
 theorem forestUpperCircleClassLabels_gram_distinct (b : B) (e : Fin (l b)) :
    forestUpperCircleClassLabels τ k next P X R F (Quotient.mk _ (Sum.inr (Sum.inr ⟨b,e,0⟩)))≠
      forestUpperCircleClassLabels τ k next P X R F (Quotient.mk _ (Sum.inr (Sum.inr ⟨b,e,1⟩))) := by
  by_cases he : e∈Set.range (forestRetainedEmbedding τ k next P X b)
  · obtain ⟨a,ha⟩ := he
    rw [←ha,forestUpperCircleClassLabels_gram_retained,forestUpperCircleClassLabels_gram_retained]
    exact R.gram_distinct b a
  · have hm : Removed τ k next P X (literalGramSlot τ k l b e 0) := by
      by_contra hn
      exact he ((forestRetainedEmbedding_range_iff τ k next P X b e).mpr hn)
    obtain ⟨I,hc,hs,ht⟩ := (removed_literal_iff τ k next P X b e 0).mp hm
    subst b
    let a : Fin I.val.length := ⟨e.val-I.val.start,by
      have hlen:=start_add_length I.val;change I.val.start ≤ e.val at hs
      change e.val < I.val.stop at ht;omega⟩
    have ha : edge I.val a=e := by
      apply Fin.ext
      change I.val.start+(e.val-I.val.start)=e.val
      change I.val.start ≤ e.val at hs
      omega
    rw [←ha]
    change forestUpperCircleClassLabels τ k next P X R F
      (maximalLocalCircleClass τ k next P X I (Quotient.mk _ (a,0)))≠
      forestUpperCircleClassLabels τ k next P X R F
        (maximalLocalCircleClass τ k next P X I (Quotient.mk _ (a,1)))
    rw [forestUpperCircleClassLabels_local,forestUpperCircleClassLabels_local]
    exact (F I).2.property a

noncomputable def forestFillGeneratedLabels : GeneratedClassLabels τ k l next P d' m' where
  row := forestUpperRowClassLabels τ k next P X R F
  circle := forestUpperCircleClassLabels τ k next P X R F
  sourceRow_injective := forestUpperRowClassLabels_source_injective τ k next P X R F
  sourceCircle_injective := by
    intro b a c h
    apply (R.sourceCircles b).injective
    exact (forestUpperCircleClassLabels_source τ k next P X R F b a).symm.trans
      (h.trans (forestUpperCircleClassLabels_source τ k next P X R F b c))
  outer_distinct := by
    intro b h
    apply R.outer_distinct b
    have h0:=forestUpperCircleClassLabels_outer τ k next P X R F b 0
    have h1:=forestUpperCircleClassLabels_outer τ k next P X R F b 1
    exact h0.symm.trans (h.trans h1)
  gram_distinct := forestUpperCircleClassLabels_gram_distinct τ k next P X R F

noncomputable def forestFillNumericLabels : SameRawNumericLabels τ k l next P d' m' :=
  (forestFillGeneratedLabels τ k next P X R F).toNumeric

 theorem forestFillNumericLabels_sourceRows : (forestFillNumericLabels τ k next P X R F).sourceRows=R.sourceRows := by
  funext b
  apply Function.Embedding.ext
  intro a
  exact forestUpperRowClassLabels_source τ k next P X R F b a

 theorem forestFillNumericLabels_sourceCircles :
    (forestFillNumericLabels τ k next P X R F).sourceCircles=R.sourceCircles := by
  funext b
  apply Function.Embedding.ext
  intro a
  exact forestUpperCircleClassLabels_source τ k next P X R F b a

 theorem forestFillNumericLabels_walkRows :
    (forestFillNumericLabels τ k next P X R F).walkRows=forestUpperWalkRows τ k next P X R F := rfl

 theorem forestFillNumericLabels_outerLeft :
    (forestFillNumericLabels τ k next P X R F).outerLeft=R.outerLeft := by
  funext b
  exact forestUpperCircleClassLabels_outer τ k next P X R F b 0

 theorem forestFillNumericLabels_outerRight :
    (forestFillNumericLabels τ k next P X R F).outerRight=R.outerRight := by
  funext b
  exact forestUpperCircleClassLabels_outer τ k next P X R F b 1

end Actual
end FreeLinearInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `forest_label_product` -/

section

/-! Full independent numerical product over a fixed actual maximal forest.
The actual upper labels and proper residual labels times all independent
root-removed local labels are genuinely equivalent. This does not assert
raw maximal-parser stability for arbitrary decoration raw words.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram FinitePartitionCycles
variable {B : Type*} [Fintype B]
namespace FreeLinearInterval
open FreeInterval ProtectedFreeEar
section Actual
variable (τ : B → FramedShape) (k : B → Fin 3) (next : B → B) {d m d' m' : ℕ} {l : B → ℕ}
  (P : RawPairing τ k l) (X : SameRawNumericLabels τ k l next P d m)
  (R : SameRawNumericLabels τ k (forestResidualLength τ k next P X) next
    (forestResidualRaw τ k next P X) d' m')
  (F : ∀ I : MaximalSite τ k next P X,RootedIntervalLabels
    (maximalLocalPattern τ k next P X I) (maximalLocalPairing τ k next P X I) I.val.length_pos d' m')

 theorem forestFillNumericLabels_toGenerated :
    (forestFillNumericLabels τ k next P X R F).toGenerated=forestFillGeneratedLabels τ k next P X R F :=
  (forestFillGeneratedLabels τ k next P X R F).toNumeric_toGenerated

 theorem forestResidualLabelMap_fill :
    forestResidualLabelMap τ k next P X (forestFillNumericLabels τ k next P X R F)=R := by
  apply SameRawNumericLabels.ext
  · exact forestFillNumericLabels_sourceRows τ k next P X R F
  · exact forestFillNumericLabels_sourceCircles τ k next P X R F
  · funext b a
    change forestUpperWalkRows τ k next P X R F b
      (retainedPositionMap (forestRetainedEmbedding τ k next P X b).toEmbedding a)=R.walkRows b a
    exact forestUpperWalkRows_retained_position τ k next P X R F b a
  · funext b e
    apply Prod.ext
    · exact forestUpperCircleClassLabels_gram_retained τ k next P X R F b e 0
    · exact forestUpperCircleClassLabels_gram_retained τ k next P X R F b e 1
  · exact forestFillNumericLabels_outerLeft τ k next P X R F
  · exact forestFillNumericLabels_outerRight τ k next P X R F

 theorem maximalRootedLabels_fill (I : MaximalSite τ k next P X) :
    maximalRootedLabels τ k next P X (forestFillNumericLabels τ k next P X R F) I=F I := by
  have hrow:=congrArg GeneratedClassLabels.row (forestFillNumericLabels_toGenerated τ k next P X R F)
  have hcircle:=congrArg GeneratedClassLabels.circle (forestFillNumericLabels_toGenerated τ k next P X R F)
  apply Prod.ext
  · funext Q
    change (forestFillNumericLabels τ k next P X R F).toGenerated.row
      (maximalLocalRowClass τ k next P X I Q.val)=(F I).1 Q
    exact (congrFun hrow _).trans (forestUpperRowClassLabels_rooted τ k next P X R F I Q)
  · apply Subtype.ext
    funext Q
    change (forestFillNumericLabels τ k next P X R F).toGenerated.circle
      (maximalLocalCircleClass τ k next P X I Q)=(F I).2.val Q
    exact (congrFun hcircle _).trans (forestUpperCircleClassLabels_local τ k next P X R F I Q)

 theorem forestNumericLabelExtraction_fill :
    forestNumericLabelExtraction τ k next P X (forestFillNumericLabels τ k next P X R F)=(R,F) := by
  apply Prod.ext
  · exact forestResidualLabelMap_fill τ k next P X R F
  · funext I
    exact maximalRootedLabels_fill τ k next P X R F I
end Actual

section Equivalence
variable (τ : B → FramedShape) (k : B → Fin 3) (next : B → B) {d m d' m' : ℕ} {l : B → ℕ}
  (P : RawPairing τ k l) (X : SameRawNumericLabels τ k l next P d m)

 theorem forestNumericLabelExtraction_surjective :
    Function.Surjective (forestNumericLabelExtraction (d':=d') (m':=m') τ k next P X) := by
  rintro ⟨R,F⟩
  exact ⟨forestFillNumericLabels τ k next P X R F,forestNumericLabelExtraction_fill τ k next P X R F⟩

noncomputable def forestNumericLabelProductEquiv : SameRawNumericLabels τ k l next P d' m' ≃
    SameRawNumericLabels τ k (forestResidualLength τ k next P X) next
      (forestResidualRaw τ k next P X) d' m' ×
    (∀ I : MaximalSite τ k next P X,RootedIntervalLabels
      (maximalLocalPattern τ k next P X I) (maximalLocalPairing τ k next P X I) I.val.length_pos d' m') :=
  Equiv.ofBijective (forestNumericLabelExtraction τ k next P X)
    ⟨forestNumericLabelExtraction_injective τ k next P X,forestNumericLabelExtraction_surjective τ k next P X⟩

 theorem forestNumericLabelProductEquiv_apply (Y : SameRawNumericLabels τ k l next P d' m') :
    forestNumericLabelProductEquiv τ k next P X Y=forestNumericLabelExtraction τ k next P X Y := rfl

 theorem forestNumericLabelProduct_card :
    Nat.card (SameRawNumericLabels τ k l next P d' m')=
      Nat.card (SameRawNumericLabels τ k (forestResidualLength τ k next P X) next
        (forestResidualRaw τ k next P X) d' m') *
      ∏ I : MaximalSite τ k next P X,Nat.card (RootedIntervalLabels
        (maximalLocalPattern τ k next P X I) (maximalLocalPairing τ k next P X I) I.val.length_pos d' m') := by
  rw [Nat.card_congr (forestNumericLabelProductEquiv (d':=d') (m':=m') τ k next P X),Nat.card_prod,Nat.card_pi]
end Equivalence

end FreeLinearInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `forest_row_quotient` -/

section

/-! Exact generated sample quotient of the actual maximal forest.
The literal shared root of every local leading piece is identified with
its computed residual gap root. All nonroot sample classes are independent. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram FinitePartitionCycles
variable {B : Type*} [Fintype B]
namespace FreeLinearInterval
open FreeInterval ProtectedFreeEar
section Actual
variable (τ : B → FramedShape) (k : B → Fin 3) (next : B → B) {d m : ℕ} {l : B → ℕ}
  (P : RawPairing τ k l) (X : SameRawNumericLabels τ k l next P d m)

abbrev ForestRowQuotientParts :=
  Quotient (generatedRowSetoid τ k (forestResidualLength τ k next P X) (forestResidualRaw τ k next P X)) ⊕
  (Σ I : MaximalSite τ k next P X,
    {Q : Quotient (maximalLocalPattern τ k next P X I).sample //
      Q≠localRowRoot (maximalLocalPattern τ k next P X I) I.val.length_pos})

noncomputable def forestRowPartsFin : ForestRowQuotientParts τ k next P X ≃
    Fin (Nat.card (ForestRowQuotientParts τ k next P X)) := by
  letI : Fintype (ForestRowQuotientParts τ k next P X) := Fintype.ofFinite _
  exact (Fintype.equivFin _).trans (finCongr Nat.card_eq_fintype_card.symm)

noncomputable def forestResidualSeparatingLabels : GeneratedClassLabels τ k
    (forestResidualLength τ k next P X) next (forestResidualRaw τ k next P X)
      d (Nat.card (ForestRowQuotientParts τ k next P X)) where
  row := fun Q => forestRowPartsFin τ k next P X (Sum.inl Q)
  circle := (forestResidualNumericLabels τ k next P X).toGenerated.circle
  sourceRow_injective := by
    intro b a c h
    apply (forestResidualNumericLabels τ k next P X).toGenerated.sourceRow_injective b
    exact congrArg (forestResidualNumericLabels τ k next P X).toGenerated.row
      (Sum.inl.inj ((forestRowPartsFin τ k next P X).injective h))
  sourceCircle_injective := (forestResidualNumericLabels τ k next P X).toGenerated.sourceCircle_injective
  outer_distinct := (forestResidualNumericLabels τ k next P X).toGenerated.outer_distinct
  gram_distinct := (forestResidualNumericLabels τ k next P X).toGenerated.gram_distinct

noncomputable def forestLocalSeparatingLabels (I : MaximalSite τ k next P X) :
    RootedIntervalLabels (maximalLocalPattern τ k next P X I) (maximalLocalPairing τ k next P X I)
      I.val.length_pos d (Nat.card (ForestRowQuotientParts τ k next P X)) :=
  (fun Q => forestRowPartsFin τ k next P X (Sum.inr ⟨I,Q⟩),maximalLocalCircleLabels τ k next P X X I)

noncomputable def forestRowQuotientLabel : Quotient (generatedRowSetoid τ k l P) →
    ForestRowQuotientParts τ k next P X := fun Q =>
  (forestRowPartsFin τ k next P X).symm
    (forestUpperRowClassLabels τ k next P X (forestResidualSeparatingLabels τ k next P X).toNumeric
      (forestLocalSeparatingLabels τ k next P X) Q)

noncomputable def forestRowPartsMap : ForestRowQuotientParts τ k next P X →
    Quotient (generatedRowSetoid τ k l P)
  | Sum.inl Q => forestResidualRowClass τ k next P X Q
  | Sum.inr ⟨I,Q⟩ => maximalLocalRowClass τ k next P X I Q.val

 theorem forestRowQuotientLabel_partsMap (a : ForestRowQuotientParts τ k next P X) :
    forestRowQuotientLabel τ k next P X (forestRowPartsMap τ k next P X a)=a := by
  apply (forestRowPartsFin τ k next P X).injective
  change forestRowPartsFin τ k next P X ((forestRowPartsFin τ k next P X).symm
    (forestUpperRowClassLabels τ k next P X (forestResidualSeparatingLabels τ k next P X).toNumeric
      (forestLocalSeparatingLabels τ k next P X) (forestRowPartsMap τ k next P X a)))=_
  rw [Equiv.apply_symm_apply]
  cases a with
  | inl a =>
    induction a using Quotient.inductionOn with
    | h a =>
      cases a with
      | inl a =>
        rcases a with ⟨b,q⟩
        change forestUpperRowClassLabels τ k next P X
          (forestResidualSeparatingLabels τ k next P X).toNumeric
          (forestLocalSeparatingLabels τ k next P X) (generatedSourceRowClass τ k l P b q.succ)=_
        rw [forestUpperRowClassLabels_source]
        rfl
      | inr a =>
        rcases a with ⟨b,q⟩
        change forestUpperRowClassLabels τ k next P X
          (forestResidualSeparatingLabels τ k next P X).toNumeric
          (forestLocalSeparatingLabels τ k next P X)
          (Quotient.mk _ (Sum.inr ⟨b,retainedPositionMap
            (forestRetainedEmbedding τ k next P X b).toEmbedding q⟩))=_
        rw [forestUpperRowClassLabels_retained_position]
        rfl
  | inr a =>
    rcases a with ⟨I,Q⟩
    change forestUpperRowClassLabels τ k next P X
      (forestResidualSeparatingLabels τ k next P X).toNumeric
      (forestLocalSeparatingLabels τ k next P X) (maximalLocalRowClass τ k next P X I Q.val)=_
    rw [forestUpperRowClassLabels_rooted]
    rfl

 theorem forestRowPartsMap_injective : Function.Injective (forestRowPartsMap τ k next P X) :=
  Function.LeftInverse.injective (forestRowQuotientLabel_partsMap τ k next P X)

 omit [Fintype B] in
 theorem maximalLocalRowClass_mem_partsMap (I : MaximalSite τ k next P X)
    (Q : Quotient (maximalLocalPattern τ k next P X I).sample) :
    maximalLocalRowClass τ k next P X I Q ∈ Set.range (forestRowPartsMap τ k next P X) := by
  by_cases hQ : Q=localRowRoot (maximalLocalPattern τ k next P X I) I.val.length_pos
  · subst Q
    rw [maximalLocalRowClass_root_eq_residual]
    exact ⟨Sum.inl (Quotient.mk _ (Sum.inr ⟨I.val.1,maximalGapAt τ k next P X I.val.1 I rfl⟩)),rfl⟩
  · exact ⟨Sum.inr ⟨I,⟨Q,hQ⟩⟩,rfl⟩

 omit [Fintype B] in
 theorem forestRowPartsMap_surjective : Function.Surjective (forestRowPartsMap τ k next P X) := by
  intro Q
  induction Q using Quotient.inductionOn with
  | h a =>
    cases a with
    | inl a => exact ⟨Sum.inl (Quotient.mk _ (Sum.inl a)),rfl⟩
    | inr a =>
      rcases a with ⟨b,q⟩
      induction q using Fin.cases with
      | zero =>
        refine ⟨Sum.inl (Quotient.mk _ (Sum.inr ⟨b,0⟩)),?_⟩
        change Quotient.mk (generatedRowSetoid τ k l P) (Sum.inr ⟨b,retainedPositionMap
          (forestRetainedEmbedding τ k next P X b).toEmbedding 0⟩)=_
        rw [retainedPositionMap_zero]
      | succ e =>
        by_cases he : e∈Set.range (forestRetainedEmbedding τ k next P X b)
        · obtain ⟨a,ha⟩ := he
          refine ⟨Sum.inl (Quotient.mk _ (Sum.inr ⟨b,a.succ⟩)),?_⟩
          change Quotient.mk (generatedRowSetoid τ k l P) (Sum.inr ⟨b,retainedPositionMap
            (forestRetainedEmbedding τ k next P X b).toEmbedding a.succ⟩)=_
          rw [retainedPositionMap_succ]
          change Quotient.mk (generatedRowSetoid τ k l P) (Sum.inr ⟨b,(forestRetainedEmbedding τ k next P X b a).succ⟩)=_
          rw [ha]
        · have hm : Removed τ k next P X (literalGramSlot τ k l b e 0) := by
            by_contra hn
            exact he ((forestRetainedEmbedding_range_iff τ k next P X b e).mpr hn)
          obtain ⟨I,hc,hs,ht⟩ := (removed_literal_iff τ k next P X b e 0).mp hm
          let a : Fin (I.val.length+1) := ⟨e.val+1-I.val.start,by
            have hh:=start_add_length I.val;change I.val.start ≤ e.val at hs
            change e.val < I.val.stop at ht;omega⟩
          have hlocal:=maximalLocalRowClass_mem_partsMap τ k next P X I
            (Quotient.mk _ (openedIndexFold I.val.length_pos a))
          rw [maximalLocalRowClass_opened] at hlocal
          have hr : row τ I.val a=Sum.inr ⟨b,e.succ⟩ := by
            subst b
            apply congrArg Sum.inr
            apply congrArg (Sigma.mk I.val.1)
            apply Fin.ext
            change I.val.start+(e.val+1-I.val.start)=e.val+1
            change I.val.start ≤ e.val at hs
            omega
          rw [hr] at hlocal
          exact hlocal

noncomputable def forestRowQuotientEquiv : Quotient (generatedRowSetoid τ k l P) ≃
    ForestRowQuotientParts τ k next P X :=
  (Equiv.ofBijective (forestRowPartsMap τ k next P X)
    ⟨forestRowPartsMap_injective τ k next P X,forestRowPartsMap_surjective τ k next P X⟩).symm

 theorem forestRowQuotientEquiv_retained
    (Q : Quotient (generatedRowSetoid τ k (forestResidualLength τ k next P X) (forestResidualRaw τ k next P X))) :
    forestRowQuotientEquiv τ k next P X (forestResidualRowClass τ k next P X Q)=Sum.inl Q :=
  (Equiv.ofBijective (forestRowPartsMap τ k next P X)
    ⟨forestRowPartsMap_injective τ k next P X,forestRowPartsMap_surjective τ k next P X⟩).symm_apply_apply (Sum.inl Q)

 theorem forestRowQuotientEquiv_local (I : MaximalSite τ k next P X)
    (Q : {Q : Quotient (maximalLocalPattern τ k next P X I).sample //
      Q≠localRowRoot (maximalLocalPattern τ k next P X I) I.val.length_pos}) :
    forestRowQuotientEquiv τ k next P X (maximalLocalRowClass τ k next P X I Q.val)=Sum.inr ⟨I,Q⟩ :=
  (Equiv.ofBijective (forestRowPartsMap τ k next P X)
    ⟨forestRowPartsMap_injective τ k next P X,forestRowPartsMap_surjective τ k next P X⟩).symm_apply_apply (Sum.inr ⟨I,Q⟩)
end Actual
end FreeLinearInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `forest_deficit` -/

section

/-! The actual maximal leading forest preserves the original signed
mixed dimension deficit. The row and coordinate counts follow from the
whole genuine quotient equivalences, including all shared roots. -/
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram FinitePartitionCycles
variable {B : Type*} [Fintype B]
namespace FreeLinearInterval
open FreeInterval ProtectedFreeEar
section Actual
variable (τ : B → FramedShape) (k : B → Fin 3) (next : B → B) {d m : ℕ} {l : B → ℕ}
  (P : RawPairing τ k l) (X : SameRawNumericLabels τ k l next P d m)

noncomputable local instance maximalSiteFintype : Fintype (MaximalSite τ k next P X) := Fintype.ofFinite _

 theorem forest_total_edge_count :
    ∑ b,l b=(∑ b,forestResidualLength τ k next P X b)+
      ∑ I : MaximalSite τ k next P X,I.val.length := by
  have hc:=Nat.card_congr (forestEdgeEquiv τ k next P X)
  simpa only [Nat.card_sum,Nat.card_sigma,Nat.card_fin] using hc.symm

 theorem forest_rowQuotient_card :
    generatedRowCount τ k l P=
      generatedRowCount τ k (forestResidualLength τ k next P X) (forestResidualRaw τ k next P X)+
        ∑ I : MaximalSite τ k next P X,
          (Nat.card (Quotient (maximalLocalPattern τ k next P X I).sample)-1) := by
  have hc:=Nat.card_congr (forestRowQuotientEquiv τ k next P X)
  simpa only [ForestRowQuotientParts,Nat.card_sum,Nat.card_sigma,natCard_ne_point,
    generatedRowCount] using hc

 theorem forest_circleQuotient_card :
    generatedCircleCount τ k l next P=
      generatedCircleCount τ k (forestResidualLength τ k next P X) next (forestResidualRaw τ k next P X)+
        ∑ I : MaximalSite τ k next P X,
          Nat.card (Quotient (maximalLocalPattern τ k next P X I).coordinate) := by
  have hc:=Nat.card_congr (forestCircleQuotientEquiv τ k next P X)
  simpa only [ForestCircleQuotientParts,Nat.card_sum,Nat.card_sigma,
    generatedCircleCount,maximalLocalPattern,pattern,maximalLocalPairing,pairing,maximalLocalRaw]
    using hc

 theorem forest_generated_edge_count :
    generatedClassEdgeCount τ l=
      generatedClassEdgeCount τ (forestResidualLength τ k next P X)+
        ∑ I : MaximalSite τ k next P X,I.val.length := by
  simp only [generatedClassEdgeCount,Finset.sum_add_distrib]
  rw [forest_total_edge_count τ k next P X]
  omega

 omit [Fintype B] in
 theorem maximalLocal_rooted_dimension (I : MaximalSite τ k next P X) :
    2*(Nat.card (Quotient (maximalLocalPattern τ k next P X I).sample)-1)+
      Nat.card (Quotient (maximalLocalPattern τ k next P X I).coordinate)=2*I.val.length := by
  have hz:=maximalLocal_deficit τ k next P X I
  change 2*(I.val.length : ℤ)+2-
    (2*(Nat.card (Quotient (maximalLocalPattern τ k next P X I).sample) : ℤ)+
      (Nat.card (Quotient (maximalLocalPattern τ k next P X I).coordinate) : ℤ))=0 at hz
  let : Nonempty (Quotient (maximalLocalPattern τ k next P X I).sample) :=
    ⟨localRowRoot (maximalLocalPattern τ k next P X I) I.val.length_pos⟩
  have hp : 0 < Nat.card (Quotient (maximalLocalPattern τ k next P X I).sample) := Nat.card_pos
  omega

 theorem forest_rooted_dimension_sum :
    2*(∑ I : MaximalSite τ k next P X,
      (Nat.card (Quotient (maximalLocalPattern τ k next P X I).sample)-1))+
      (∑ I : MaximalSite τ k next P X,Nat.card (Quotient (maximalLocalPattern τ k next P X I).coordinate))=
    2*(∑ I : MaximalSite τ k next P X,I.val.length) := by
  rw [Finset.mul_sum,←Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro I _
  exact maximalLocal_rooted_dimension τ k next P X I

 theorem forestResidualRaw_deficit :
    generatedClassDeficit τ k l next P=
      generatedClassDeficit τ k (forestResidualLength τ k next P X) next (forestResidualRaw τ k next P X) := by
  have hr:=forest_rowQuotient_card τ k next P X
  have hc:=forest_circleQuotient_card τ k next P X
  have he:=forest_generated_edge_count τ k next P X
  have hs:=forest_rooted_dimension_sum τ k next P X
  have hrZ := congrArg (fun n : ℕ => (n : ℤ)) hr
  have hcZ := congrArg (fun n : ℕ => (n : ℤ)) hc
  have heZ := congrArg (fun n : ℕ => (n : ℤ)) he
  have hsZ := congrArg (fun n : ℕ => (n : ℤ)) hs
  push_cast at hrZ hcZ heZ hsZ
  unfold generatedClassDeficit
  omega
end Actual
end FreeLinearInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `forest_signed_weight` -/

section

/-! The whole signed residual weight factors over the genuine finite
numeric forest product before any absolute value is taken. Its Gaussian
normalization is the product of the actual rooted leading local weights. -/
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram FinitePartitionCycles
variable {B : Type*} [Fintype B]
namespace FreeLinearInterval
open FreeInterval ProtectedFreeEar
section Actual
variable (τ : B → FramedShape) (k : B → Fin 3) (next : B → B) {d m d' m' : ℕ} {l : B → ℕ}
  (P : RawPairing τ k l) (X : SameRawNumericLabels τ k l next P d m)

noncomputable local instance maximalSiteWeightFintype : Fintype (MaximalSite τ k next P X) := Fintype.ofFinite _
noncomputable local instance forestWeightQuotientFintype {A : Type*} [Finite A] (r : Setoid A) :
    Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance rootedIntervalWeightFintype (I : MaximalSite τ k next P X) :
    Fintype (RootedIntervalLabels (maximalLocalPattern τ k next P X I)
      (maximalLocalPairing τ k next P X I) I.val.length_pos d' m') := Fintype.ofFinite _

 theorem forest_signed_numeric_sum
    (w : SameRawNumericLabels τ k (forestResidualLength τ k next P X) next
      (forestResidualRaw τ k next P X) d' m' → ℝ) :
    (∑Y : SameRawNumericLabels τ k l next P d' m',w (forestResidualLabelMap τ k next P X Y))=
      (∑R,w R)*∏ I : MaximalSite τ k next P X,
        (Nat.card (RootedIntervalLabels (maximalLocalPattern τ k next P X I)
          (maximalLocalPairing τ k next P X I) I.val.length_pos d' m') : ℝ) := by
  calc
    _=∑D : SameRawNumericLabels τ k (forestResidualLength τ k next P X) next
      (forestResidualRaw τ k next P X) d' m' ×
      (∀ I : MaximalSite τ k next P X,RootedIntervalLabels
        (maximalLocalPattern τ k next P X I) (maximalLocalPairing τ k next P X I) I.val.length_pos d' m'),w D.1 :=
      (forestNumericLabelProductEquiv τ k next P X).sum_comp (fun D=>w D.1)
    _=_ := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card,
        Nat.card_pi,Nat.cast_prod]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro R _
      ring

 omit [Fintype B] in
 theorem maximalLocal_normalized_rooted_weight (I : MaximalSite τ k next P X) :
    (Nat.card (RootedIntervalLabels (maximalLocalPattern τ k next P X I)
      (maximalLocalPairing τ k next P X I) I.val.length_pos d' m') : ℝ)*
      (d' : ℝ)⁻¹^(2*I.val.length)=
    gramRootedGeneratedColorWeight (maximalLocalRaw τ k next P X I) I.val.length_pos d' m' := by
  rw [rootedIntervalLabels_card (maximalLocalPattern τ k next P X I)
    (maximalLocalPairing τ k next P X I) I.val.length_pos (maximalLocal_deficit τ k next P X I)]
  rfl

 theorem forest_signed_normalized_numeric_sum
    (w : SameRawNumericLabels τ k (forestResidualLength τ k next P X) next
      (forestResidualRaw τ k next P X) d' m' → ℝ) :
    (∑Y : SameRawNumericLabels τ k l next P d' m',w (forestResidualLabelMap τ k next P X Y))*
      (d' : ℝ)⁻¹^(2*generatedClassEdgeCount τ l)=
    ((∑R,w R)*(d' : ℝ)⁻¹^(2*generatedClassEdgeCount τ (forestResidualLength τ k next P X)))*
      ∏ I : MaximalSite τ k next P X,
        gramRootedGeneratedColorWeight (maximalLocalRaw τ k next P X I) I.val.length_pos d' m' := by
  rw [forest_signed_numeric_sum,forest_generated_edge_count τ k next P X,Nat.mul_add,pow_add]
  have hp : (d' : ℝ)⁻¹^(2*∑ I : MaximalSite τ k next P X,I.val.length)=
      ∏ I : MaximalSite τ k next P X,(d' : ℝ)⁻¹^(2*I.val.length) := by
    rw [Finset.mul_sum]
    exact (Finset.prod_pow_eq_pow_sum _ _ _).symm
  rw [hp]
  calc
    _=((∑R,w R)*(d' : ℝ)⁻¹^(2*generatedClassEdgeCount τ (forestResidualLength τ k next P X)))*
      ((∏ I : MaximalSite τ k next P X,
        (Nat.card (RootedIntervalLabels (maximalLocalPattern τ k next P X I)
          (maximalLocalPairing τ k next P X I) I.val.length_pos d' m') : ℝ))*
        ∏ I : MaximalSite τ k next P X,(d' : ℝ)⁻¹^(2*I.val.length)) := by ring
    _=_ := by
      rw [←Finset.prod_mul_distrib]
      apply congrArg₂ (fun a b : ℝ=>a*b) rfl
      apply Finset.prod_congr rfl
      intro I _
      exact maximalLocal_normalized_rooted_weight τ k next P X I

 theorem forest_signed_originalData_normalized_sum (w : OriginalData τ d' m' → ℝ) :
    (∑Y : SameRawNumericLabels τ k l next P d' m',
      w (originalData τ k next (⟨P,Y⟩ : Word τ k next d' m' l)))*
      (d' : ℝ)⁻¹^(2*generatedClassEdgeCount τ l)=
    ((∑R : SameRawNumericLabels τ k (forestResidualLength τ k next P X) next
      (forestResidualRaw τ k next P X) d' m',
        w (originalData τ k next (⟨forestResidualRaw τ k next P X,R⟩ :
          Word τ k next d' m' (forestResidualLength τ k next P X))))*
      (d' : ℝ)⁻¹^(2*generatedClassEdgeCount τ (forestResidualLength τ k next P X)))*
      ∏ I : MaximalSite τ k next P X,
        gramRootedGeneratedColorWeight (maximalLocalRaw τ k next P X I) I.val.length_pos d' m' :=
  forest_signed_normalized_numeric_sum τ k next P X (fun R=>
    w (originalData τ k next (⟨forestResidualRaw τ k next P X,R⟩ :
      Word τ k next d' m' (forestResidualLength τ k next P X))))
end Actual
end FreeLinearInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
