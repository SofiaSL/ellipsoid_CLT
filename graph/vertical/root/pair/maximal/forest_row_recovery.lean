import graph.vertical.root.pair.maximal.forest_circle_quotient
import graph.vertical.root.pair.chronological
import graph.vertical.root.pair.maximal.forest

/-!
# Forest row recovery

This module collects the following parts, each in its own section:

- `forest_label_injection`: Faithful actual numerical extraction at the whole maximal forest. The retained proper word and root-removed labels of its actual maximal components recover all original numerical data. This proves inj
- `forest_row_fill`: The shared sample root of each independent leading decoration is filled from the actual residual gap position. All other local sample classes keep their independent labels. This retains the literal op
- `forest_row_lift`: The actual residual sample quotient embeds into the original one. Every removed chronological gap has its original generated endpoint join.
- `forest_walk_fill`: Explicit original walk labels from independent residual and rooted local labels. Only strict interiors use a local chart; actual boundary positions use their computed retained rank. The two rules agre
- `forest_row_amalgamation`: Actual sample-label amalgamation over the original generated kernel. Every original row mate is checked in its retained or complete local raw piece. Thus arbitrary independent rooted local labels, fil
- `forest_row_recovery`: Both row-label directions of the actual fixed-raw forest product. Independent rooted rows are recovered in every local quotient and at every retained position; extracting and refilling original labels
-/

/-! ## `forest_label_injection` -/

section

/-! Faithful actual numerical extraction at the whole maximal forest.
The retained proper word and root-removed labels of its actual maximal
components recover all original numerical data. This proves injection;
independent-array coverage and canonical parser stability are separate.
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

 omit [Fintype B] in
 theorem forestResidualLabelMap_maximal_root (Y : SameRawNumericLabels τ k l next P d' m')
    (I : MaximalSite τ k next P X) :
    (forestResidualLabelMap τ k next P X Y).walkRows I.val.1
      (maximalGapAt τ k next P X I.val.1 I rfl)=Y.walkRows I.val.1 I.val.2.val.1 := by
  change Y.walkRows I.val.1
    (retainedPositionMap (forestRetainedEmbedding τ k next P X I.val.1).toEmbedding
      (maximalGapAt τ k next P X I.val.1 I rfl))=_
  exact congrArg (Y.walkRows I.val.1) (Fin.ext (maximalGapAt_boundaries τ k next P X I.val.1 I rfl).1)

 omit [Fintype B] in
 theorem maximalLocalRowLabels_eq_of_extraction_eq
    (Y Z : SameRawNumericLabels τ k l next P d' m')
    (hr : forestResidualLabelMap τ k next P X Y=forestResidualLabelMap τ k next P X Z)
    (I : MaximalSite τ k next P X)
    (hI : maximalRootedLabels τ k next P X Y I=maximalRootedLabels τ k next P X Z I) :
    maximalLocalRowLabels τ k next P X Y I=maximalLocalRowLabels τ k next P X Z I := by
  have hroot := congrArg (fun T => T.walkRows I.val.1
    (maximalGapAt τ k next P X I.val.1 I rfl)) hr
  rw [forestResidualLabelMap_maximal_root,forestResidualLabelMap_maximal_root] at hroot
  funext R
  by_cases hR : R=localRowRoot (maximalLocalPattern τ k next P X I) I.val.length_pos
  · subst R
    rw [maximalLocalRowLabels_root,maximalLocalRowLabels_root]
    exact hroot
  · exact congrArg (fun L : RootedIntervalLabels (maximalLocalPattern τ k next P X I)
      (maximalLocalPairing τ k next P X I) I.val.length_pos d' m' => L.1 ⟨R,hR⟩) hI

 omit [Fintype B] in
 theorem forest_numeric_extraction_injective
    (Y Z : SameRawNumericLabels τ k l next P d' m')
    (hr : forestResidualLabelMap τ k next P X Y=forestResidualLabelMap τ k next P X Z)
    (hlocal : ∀ I : MaximalSite τ k next P X,
      maximalRootedLabels τ k next P X Y I=maximalRootedLabels τ k next P X Z I) : Y=Z := by
  apply SameRawNumericLabels.ext
  · exact congrArg (fun T : SameRawNumericLabels τ k (forestResidualLength τ k next P X) next (forestResidualRaw τ k next P X) d' m' => T.sourceRows) hr
  · exact congrArg (fun T : SameRawNumericLabels τ k (forestResidualLength τ k next P X) next (forestResidualRaw τ k next P X) d' m' => T.sourceCircles) hr
  · funext b q
    induction q using Fin.cases with
    | zero =>
      have h:=congrArg (fun T => T.walkRows b 0) hr
      change Y.walkRows b (retainedPositionMap (forestRetainedEmbedding τ k next P X b).toEmbedding 0)=
        Z.walkRows b (retainedPositionMap (forestRetainedEmbedding τ k next P X b).toEmbedding 0) at h
      simpa only [retainedPositionMap_zero] using h
    | succ e =>
      by_cases he : e∈Set.range (forestRetainedEmbedding τ k next P X b)
      · obtain ⟨a,ha⟩ := he
        have h:=congrArg (fun T => T.walkRows b a.succ) hr
        change Y.walkRows b (retainedPositionMap (forestRetainedEmbedding τ k next P X b).toEmbedding a.succ)=
          Z.walkRows b (retainedPositionMap (forestRetainedEmbedding τ k next P X b).toEmbedding a.succ) at h
        rw [retainedPositionMap_succ] at h
        change Y.walkRows b (forestRetainedEmbedding τ k next P X b a).succ=
          Z.walkRows b (forestRetainedEmbedding τ k next P X b a).succ at h
        rwa [ha] at h
      · have hm : Removed τ k next P X (literalGramSlot τ k l b e 0) := by
          by_contra hn
          exact he ((forestRetainedEmbedding_range_iff τ k next P X b e).mpr hn)
        obtain ⟨I,hc,hs,ht⟩ := (removed_literal_iff τ k next P X b e 0).mp hm
        subst b
        let a : Fin (I.val.length+1) := ⟨e.val+1-I.val.start,by
          have hlen:=start_add_length I.val;change I.val.start ≤ e.val at hs
          change e.val < I.val.stop at ht;omega⟩
        have hf : (⟨I.val.start+a.val,by
            have ha:=a.isLt;have hz:=I.val.2.val.2.isLt;have hlen:=start_add_length I.val
            change I.val.stop < l I.val.1+1 at hz;omega⟩ : Fin (l I.val.1+1))=e.succ := by
          apply Fin.ext
          change I.val.start+(e.val+1-I.val.start)=e.val+1
          change I.val.start ≤ e.val at hs
          omega
        have hrows:=maximalLocalRowLabels_eq_of_extraction_eq τ k next P X Y Z hr I (hlocal I)
        have h:=congrFun hrows (Quotient.mk _ (openedIndexFold I.val.length_pos a))
        rw [maximalLocalRowLabels_opened,maximalLocalRowLabels_opened,hf] at h
        exact h
  · funext b e
    by_cases he : e∈Set.range (forestRetainedEmbedding τ k next P X b)
    · obtain ⟨a,ha⟩ := he
      have h:=congrArg (fun T => T.gramCircles b a) hr
      change Y.gramCircles b (forestRetainedEmbedding τ k next P X b a)=
        Z.gramCircles b (forestRetainedEmbedding τ k next P X b a) at h
      rwa [ha] at h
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
      apply Prod.ext
      · have h:=congrArg (fun L : RootedIntervalLabels (maximalLocalPattern τ k next P X I)
          (maximalLocalPairing τ k next P X I) I.val.length_pos d' m' =>
          L.2.val (Quotient.mk _ (a,0))) (hlocal I)
        change (Y.gramCircles I.val.1 (edge I.val a)).1=(Z.gramCircles I.val.1 (edge I.val a)).1 at h
        rwa [ha] at h
      · have h:=congrArg (fun L : RootedIntervalLabels (maximalLocalPattern τ k next P X I)
          (maximalLocalPairing τ k next P X I) I.val.length_pos d' m' =>
          L.2.val (Quotient.mk _ (a,1))) (hlocal I)
        change (Y.gramCircles I.val.1 (edge I.val a)).2=(Z.gramCircles I.val.1 (edge I.val a)).2 at h
        rwa [ha] at h
  · exact congrArg (fun T : SameRawNumericLabels τ k (forestResidualLength τ k next P X) next (forestResidualRaw τ k next P X) d' m' => T.outerLeft) hr
  · exact congrArg (fun T : SameRawNumericLabels τ k (forestResidualLength τ k next P X) next (forestResidualRaw τ k next P X) d' m' => T.outerRight) hr

noncomputable def forestNumericLabelExtraction
    (Y : SameRawNumericLabels τ k l next P d' m') :=
  (forestResidualLabelMap τ k next P X Y,maximalRootedLabels τ k next P X Y)

 omit [Fintype B] in
 theorem forestNumericLabelExtraction_injective :
    Function.Injective (forestNumericLabelExtraction (d':=d') (m':=m') τ k next P X) := by
  intro Y Z h
  apply forest_numeric_extraction_injective τ k next P X Y Z (congrArg Prod.fst h)
  intro I
  exact congrFun (congrArg Prod.snd h) I

end Actual
end FreeLinearInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `forest_row_fill` -/

section

/-! The shared sample root of each independent leading decoration is filled
from the actual residual gap position. All other local sample classes keep
their independent labels. This retains the literal opened endpoint chart.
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

noncomputable def maximalFilledRows (I : MaximalSite τ k next P X)
    (Q : Quotient (maximalLocalPattern τ k next P X I).sample) : Fin m' :=
  if h : Q=localRowRoot (maximalLocalPattern τ k next P X I) I.val.length_pos then
    R.walkRows I.val.1 (maximalGapAt τ k next P X I.val.1 I rfl)
  else (F I).1 ⟨Q,h⟩

 omit [Fintype B] in
 theorem maximalFilledRows_root (I : MaximalSite τ k next P X) :
    maximalFilledRows τ k next P X R F I
      (localRowRoot (maximalLocalPattern τ k next P X I) I.val.length_pos)=
        R.walkRows I.val.1 (maximalGapAt τ k next P X I.val.1 I rfl) := by
  simp [maximalFilledRows]

noncomputable def maximalFilledPathRows (I : MaximalSite τ k next P X)
    (a : Fin (I.val.length+1)) : Fin m' :=
  maximalFilledRows τ k next P X R F I (Quotient.mk _ (openedIndexFold I.val.length_pos a))

 omit [Fintype B] in
 theorem maximalFilledPathRows_zero (I : MaximalSite τ k next P X) :
    maximalFilledPathRows τ k next P X R F I 0=
      R.walkRows I.val.1 (maximalGapAt τ k next P X I.val.1 I rfl) := by
  have hz : openedIndexFold I.val.length_pos (0 : Fin (I.val.length+1))=
      (⟨0,I.val.length_pos⟩ : Fin I.val.length) := by
    apply Fin.ext
    exact Nat.zero_mod _
  unfold maximalFilledPathRows
  rw [hz]
  exact maximalFilledRows_root τ k next P X R F I

 omit [Fintype B] in
 theorem maximalFilledPathRows_last (I : MaximalSite τ k next P X) :
    maximalFilledPathRows τ k next P X R F I (Fin.last I.val.length)=
      R.walkRows I.val.1 (maximalGapAt τ k next P X I.val.1 I rfl) := by
  unfold maximalFilledPathRows
  rw [openedIndexFold_last]
  exact maximalFilledRows_root τ k next P X R F I

 omit [Fintype B] in
 theorem maximalFilledPathRows_mate (I : MaximalSite τ k next P X) (z : GramWickSlot I.val.length) :
    maximalFilledPathRows τ k next P X R F I
      (gramFactorOpenedSample ((maximalLocalPairing τ k next P X I).val.val z).1)=
    maximalFilledPathRows τ k next P X R F I (gramFactorOpenedSample z.1) := by
  unfold maximalFilledPathRows
  rw [gramFactorOpenedSample_fold,gramFactorOpenedSample_fold]
  exact congrArg (maximalFilledRows τ k next P X R F I)
    (congrArg Prod.fst ((maximalLocalPairing τ k next P X I).property z))
end Actual

section Extraction
variable (τ : B → FramedShape) (k : B → Fin 3) (next : B → B) {d m d' m' : ℕ} {l : B → ℕ}
  (P : RawPairing τ k l) (X : SameRawNumericLabels τ k l next P d m)
  (Y : SameRawNumericLabels τ k l next P d' m')

 omit [Fintype B] in
 theorem maximalFilledRows_extraction (I : MaximalSite τ k next P X)
    (Q : Quotient (maximalLocalPattern τ k next P X I).sample) :
    maximalFilledRows τ k next P X (forestResidualLabelMap τ k next P X Y)
      (maximalRootedLabels τ k next P X Y) I Q=maximalLocalRowLabels τ k next P X Y I Q := by
  by_cases hQ : Q=localRowRoot (maximalLocalPattern τ k next P X I) I.val.length_pos
  · subst Q
    rw [maximalFilledRows_root,maximalLocalRowLabels_root,forestResidualLabelMap_maximal_root]
  · simp only [maximalFilledRows,dite_eq_right hQ]
    rfl

 omit [Fintype B] in
 theorem maximalFilledPathRows_extraction (I : MaximalSite τ k next P X) (a : Fin (I.val.length+1)) :
    maximalFilledPathRows τ k next P X (forestResidualLabelMap τ k next P X Y)
      (maximalRootedLabels τ k next P X Y) I a=
      Y.walkRows I.val.1 ⟨I.val.start+a.val,by
        have ha:=a.isLt;have ht:=I.val.2.val.2.isLt;have he:=start_add_length I.val
        change I.val.stop < l I.val.1+1 at ht;omega⟩ := by
  unfold maximalFilledPathRows
  rw [maximalFilledRows_extraction,maximalLocalRowLabels_opened]
end Extraction

end FreeLinearInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `forest_row_lift` -/

section

/-! The actual residual sample quotient embeds into the original one.
Every removed chronological gap has its original generated endpoint join. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram FinitePartitionCycles
variable {B : Type*} [Fintype B]
namespace FreeLinearInterval
open FreeInterval ProtectedFreeEar
section Actual
variable (τ : B → FramedShape) (k : B → Fin 3) (next : B → B) {d m : ℕ} {l : B → ℕ}
  (P : RawPairing τ k l) (X : SameRawNumericLabels τ k l next P d m)

noncomputable def forestResidualRowMap : PhysicalRow τ (forestResidualLength τ k next P X) → PhysicalRow τ l
  | Sum.inl a => Sum.inl a
  | Sum.inr ⟨b,a⟩ => Sum.inr ⟨b,retainedPositionMap (forestRetainedEmbedding τ k next P X b).toEmbedding a⟩

 omit [Fintype B] in
 theorem forestResidualRowMap_factor
    (f : ProductFactor τ (forestResidualLength τ k next P X)) :
    (generatedRowSetoid τ k l P).r
      (forestResidualRowMap τ k next P X (factorRow τ (forestResidualLength τ k next P X) f))
      (factorRow τ l (retainedFactorMap τ (forestEdgeEmbedding τ k next P X) f)) := by
  rcases f with ⟨b,f⟩
  cases f with
  | inl f =>
    cases f with
    | inl f => exact Relation.EqvGen.refl _
    | inr u =>
      by_cases hu : u.val < 2
      · change (generatedRowSetoid τ k l P).r
          (Sum.inr ⟨b,retainedPositionMap (forestRetainedEmbedding τ k next P X b).toEmbedding
            (if u.val < 2 then 0 else Fin.last (forestResidualLength τ k next P X b))⟩)
          (Sum.inr ⟨b,if u.val < 2 then 0 else Fin.last (l b)⟩)
        rw [ite_eq_left hu,ite_eq_left hu,retainedPositionMap_zero]
      · change (generatedRowSetoid τ k l P).r
          (Sum.inr ⟨b,retainedPositionMap (forestRetainedEmbedding τ k next P X b).toEmbedding
            (if u.val < 2 then 0 else Fin.last (forestResidualLength τ k next P X b))⟩)
          (Sum.inr ⟨b,if u.val < 2 then 0 else Fin.last (l b)⟩)
        rw [ite_eq_right hu,ite_eq_right hu]
        have hh:=forestGap_boundary_join τ k next P X b (Fin.last (forestResidualLength τ k next P X b))
        simpa [chronologicalGapRight] using hh
  | inr f =>
    rcases f with ⟨e,u⟩
    by_cases hu : u.val < 2
    · change (generatedRowSetoid τ k l P).r
        (Sum.inr ⟨b,retainedPositionMap (forestRetainedEmbedding τ k next P X b).toEmbedding
          (if u.val < 2 then e.castSucc else e.succ)⟩)
        (Sum.inr ⟨b,if u.val < 2 then (forestRetainedEmbedding τ k next P X b e).castSucc else
          (forestRetainedEmbedding τ k next P X b e).succ⟩)
      rw [ite_eq_left hu,ite_eq_left hu]
      have hh:=forestGap_boundary_join τ k next P X b e.castSucc
      simpa only [chronologicalGapRight,Fin.val_castSucc,dite_eq_left e.isLt] using hh
    · change (generatedRowSetoid τ k l P).r
        (Sum.inr ⟨b,retainedPositionMap (forestRetainedEmbedding τ k next P X b).toEmbedding
          (if u.val < 2 then e.castSucc else e.succ)⟩)
        (Sum.inr ⟨b,if u.val < 2 then (forestRetainedEmbedding τ k next P X b e).castSucc else
          (forestRetainedEmbedding τ k next P X b e).succ⟩)
      rw [ite_eq_right hu,ite_eq_right hu,retainedPositionMap_succ]
      exact Relation.EqvGen.refl _

 omit [Fintype B] in
 theorem forestResidualRowMap_respects :
    generatedRowSetoid τ k (forestResidualLength τ k next P X) (forestResidualRaw τ k next P X) ≤
    Setoid.comap (forestResidualRowMap τ k next P X) (generatedRowSetoid τ k l P) := by
  apply Setoid.eqvGen_le
  intro a b h
  cases h with
  | mate z =>
    have hm:=generatedRowSetoid_mate τ k l P (forestRetainedSlotMap τ k next P X z)
    rw [forestResidualRaw_original] at hm
    have ha:=forestResidualRowMap_factor τ k next P X ((forestResidualRaw τ k next P X).val z).1
    have hb:=forestResidualRowMap_factor τ k next P X z.1
    change Relation.EqvGen (GeneratedRowStep τ k l P) _ _ at ha hb hm ⊢
    exact Relation.EqvGen.trans _ _ _ ha
      (Relation.EqvGen.trans _ _ _ hm (Relation.EqvGen.symm _ _ hb))

noncomputable def forestResidualRowClass :
    Quotient (generatedRowSetoid τ k (forestResidualLength τ k next P X) (forestResidualRaw τ k next P X)) →
      Quotient (generatedRowSetoid τ k l P) :=
  Quotient.map (forestResidualRowMap τ k next P X)
    (fun _ _ h => forestResidualRowMap_respects τ k next P X h)

 omit [Fintype B] in
 theorem forestResidualRowClass_mk (a : PhysicalRow τ (forestResidualLength τ k next P X)) :
    forestResidualRowClass τ k next P X (Quotient.mk _ a)=
      Quotient.mk _ (forestResidualRowMap τ k next P X a) := rfl

 omit [Fintype B] in
 theorem maximalLocalRowClass_root_eq_residual (I : MaximalSite τ k next P X) :
    maximalLocalRowClass τ k next P X I
      (localRowRoot (maximalLocalPattern τ k next P X I) I.val.length_pos)=
    forestResidualRowClass τ k next P X
      (Quotient.mk _ (Sum.inr ⟨I.val.1,maximalGapAt τ k next P X I.val.1 I rfl⟩)) := by
  rw [maximalLocalRowClass_root,forestResidualRowClass_mk]
  apply congrArg (Quotient.mk (generatedRowSetoid τ k l P))
  apply congrArg Sum.inr
  apply congrArg (Sigma.mk I.val.1)
  apply Fin.ext
  exact (maximalGapAt_boundaries τ k next P X I.val.1 I rfl).1.symm

end Actual
end FreeLinearInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `forest_walk_fill` -/

section

/-! Explicit original walk labels from independent residual and rooted local
labels. Only strict interiors use a local chart; actual boundary positions
use their computed retained rank. The two rules agree at every shared root.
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

 def maximalInteriorAt (b : B) (q : Fin (l b+1)) (I : MaximalSite τ k next P X) : Prop :=
  I.val.1=b ∧ I.val.start < q.val ∧ q.val < I.val.stop

 omit [Fintype B] in
 theorem maximalInteriorAt_unique (I J : MaximalSite τ k next P X) (b : B) (q : Fin (l b+1))
    (hc : I.val.1=b) (hs : I.val.start ≤ q.val) (ht : q.val ≤ I.val.stop)
    (hJ : maximalInteriorAt τ k next P X b q J) : J=I := by
  apply Subtype.ext
  by_contra hne
  have hc' : I.val.1=J.val.1 := hc.trans hJ.1.symm
  have hj0:=hJ.2.1
  have hj1:=hJ.2.2
  rcases maximal_leading_separated τ k next P X I.val J.val I.property J.property hc'
    (fun h => hne h.symm) with hsep|hsep <;> omega

variable
  (R : SameRawNumericLabels τ k (forestResidualLength τ k next P X) next
    (forestResidualRaw τ k next P X) d' m')
  (F : ∀ I : MaximalSite τ k next P X,RootedIntervalLabels
    (maximalLocalPattern τ k next P X I) (maximalLocalPairing τ k next P X I) I.val.length_pos d' m')

noncomputable def forestUpperWalkRows (b : B) (q : Fin (l b+1)) : Fin m' :=
  if h : ∃ I : MaximalSite τ k next P X,maximalInteriorAt τ k next P X b q I then
    let I:=Classical.choose h
    maximalFilledPathRows τ k next P X R F I
      ⟨q.val-I.val.start,by
        have ht:=(Classical.choose_spec h).2.2
        have he:=start_add_length I.val
        change q.val < I.val.stop at ht
        omega⟩
  else R.walkRows b (chronologicalPositionRank (forestRetainedEmbedding τ k next P X b) q)

 theorem forestUpperWalkRows_on_interval (I : MaximalSite τ k next P X) (b : B)
    (hc : I.val.1=b) (q : Fin (l b+1)) (a : Fin (I.val.length+1))
    (ha : q.val=I.val.start+a.val) :
    forestUpperWalkRows τ k next P X R F b q=maximalFilledPathRows τ k next P X R F I a := by
  have hp:=a.isLt
  have he:=start_add_length I.val
  have hs : I.val.start ≤ q.val := by omega
  have ht : q.val ≤ I.val.stop := by omega
  unfold forestUpperWalkRows
  split_ifs with h
  · have hJI := maximalInteriorAt_unique τ k next P X I (Classical.choose h) b q hc hs ht
      (Classical.choose_spec h)
    cases hJI
    apply congrArg (maximalFilledPathRows τ k next P X R F (Classical.choose h))
    apply Fin.ext
    change q.val-(Classical.choose h).val.start=a.val
    omega
  · have hn : ¬(I.val.start < q.val ∧ q.val < I.val.stop) := by
      intro hi
      exact h ⟨I,hc,hi⟩
    subst b
    have hb:=maximalGapAt_boundaries τ k next P X I.val.1 I rfl
    have hg : chronologicalPositionRank (forestRetainedEmbedding τ k next P X I.val.1) q=
        maximalGapAt τ k next P X I.val.1 I rfl :=
      chronologicalPositionRank_of_gap_boundaries _ _ q (by omega) (by omega)
    rw [hg]
    by_cases ha0 : a.val=0
    · have h0 : a=0 := Fin.ext ha0
      rw [h0,maximalFilledPathRows_zero]
    · have hlast : a=Fin.last I.val.length := by
        apply Fin.ext
        change a.val=I.val.length
        omega
      rw [hlast,maximalFilledPathRows_last]

omit [Fintype B] in
private theorem retained_position_not_interior (b : B)
    (e : Fin (forestResidualLength τ k next P X b)) (q : Fin (l b+1))
    (hq : q.val=(forestRetainedEmbedding τ k next P X b e).val ∨
      q.val=(forestRetainedEmbedding τ k next P X b e).val+1) :
    ¬∃ I : MaximalSite τ k next P X,maximalInteriorAt τ k next P X b q I := by
  rintro ⟨I,hc,hs,ht⟩
  have hn := (forestRetainedEmbedding_range_iff τ k next P X b
    (forestRetainedEmbedding τ k next P X b e)).mp ⟨e,rfl⟩
  apply hn
  apply (removed_literal_iff τ k next P X b _ 0).mpr
  refine ⟨I,hc,?_,?_⟩ <;> rcases hq with hq|hq <;> omega

 theorem forestUpperWalkRows_retained_left (b : B)
    (e : Fin (forestResidualLength τ k next P X b)) :
    forestUpperWalkRows τ k next P X R F b (forestRetainedEmbedding τ k next P X b e).castSucc=
      R.walkRows b e.castSucc := by
  rw [forestUpperWalkRows,dite_eq_right (retained_position_not_interior τ k next P X b e _ (Or.inl rfl)),
    chronologicalPositionRank_retained_left]

 theorem forestUpperWalkRows_retained_right (b : B)
    (e : Fin (forestResidualLength τ k next P X b)) :
    forestUpperWalkRows τ k next P X R F b (forestRetainedEmbedding τ k next P X b e).succ=
      R.walkRows b e.succ := by
  rw [forestUpperWalkRows,dite_eq_right (retained_position_not_interior τ k next P X b e _ (Or.inr rfl)),
    chronologicalPositionRank_retained_right]

 theorem forestUpperWalkRows_zero (b : B) :
    forestUpperWalkRows τ k next P X R F b 0=R.walkRows b 0 := by
  have hn : ¬∃ I : MaximalSite τ k next P X,maximalInteriorAt τ k next P X b 0 I := by
    rintro ⟨I,_,hi,_⟩
    change I.val.start < 0 at hi
    omega
  rw [forestUpperWalkRows,dite_eq_right hn,chronologicalPositionRank_zero]

 theorem forestUpperWalkRows_last (b : B) :
    forestUpperWalkRows τ k next P X R F b (Fin.last (l b))=R.sourceRows b 0 := by
  have hn : ¬∃ I : MaximalSite τ k next P X,
      maximalInteriorAt τ k next P X b (Fin.last (l b)) I := by
    rintro ⟨I,hc,_,hi⟩
    have ht:=I.val.2.val.2.isLt
    change I.val.stop < l I.val.1+1 at ht
    rw [hc] at ht
    change l b < I.val.stop at hi
    omega
  rw [forestUpperWalkRows,dite_eq_right hn,chronologicalPositionRank_last]
  exact R.anchor b
end Actual

section Extraction
variable (τ : B → FramedShape) (k : B → Fin 3) (next : B → B) {d m d' m' : ℕ} {l : B → ℕ}
  (P : RawPairing τ k l) (X : SameRawNumericLabels τ k l next P d m)
  (Y : SameRawNumericLabels τ k l next P d' m')

 theorem forestUpperWalkRows_extraction :
    forestUpperWalkRows τ k next P X (forestResidualLabelMap τ k next P X Y)
      (maximalRootedLabels τ k next P X Y)=Y.walkRows := by
  funext b q
  induction q using Fin.cases with
  | zero =>
    rw [forestUpperWalkRows_zero]
    change Y.walkRows b (retainedPositionMap (forestRetainedEmbedding τ k next P X b).toEmbedding 0)=_
    rw [retainedPositionMap_zero]
  | succ e =>
    by_cases he : e∈Set.range (forestRetainedEmbedding τ k next P X b)
    · obtain ⟨a,ha⟩ := he
      rw [←ha,forestUpperWalkRows_retained_right]
      change Y.walkRows b (retainedPositionMap (forestRetainedEmbedding τ k next P X b).toEmbedding a.succ)=_
      rw [retainedPositionMap_succ]
      rfl
    · have hm : Removed τ k next P X (literalGramSlot τ k l b e 0) := by
        by_contra hn
        exact he ((forestRetainedEmbedding_range_iff τ k next P X b e).mpr hn)
      obtain ⟨I,hc,hs,ht⟩ := (removed_literal_iff τ k next P X b e 0).mp hm
      let a : Fin (I.val.length+1) := ⟨e.val+1-I.val.start,by
        have hlen:=start_add_length I.val;change I.val.start ≤ e.val at hs
        change e.val < I.val.stop at ht;omega⟩
      have ha : e.succ.val=I.val.start+a.val := by
        change e.val+1=I.val.start+(e.val+1-I.val.start)
        change I.val.start ≤ e.val at hs
        omega
      rw [forestUpperWalkRows_on_interval τ k next P X _ _ I b hc e.succ a ha,
        maximalFilledPathRows_extraction]
      subst b
      congr 1
      apply Fin.ext
      exact ha.symm
end Extraction

end FreeLinearInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `forest_row_amalgamation` -/

section

/-! Actual sample-label amalgamation over the original generated kernel.
Every original row mate is checked in its retained or complete local raw
piece. Thus arbitrary independent rooted local labels, filled at their
true residual roots, define genuine labels of the whole original kernel.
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

 theorem forestUpperRowLabel_retained (f : ProductFactor τ (forestResidualLength τ k next P X)) :
    rowLabel τ l R.sourceRows (forestUpperWalkRows τ k next P X R F)
      (factorRow τ l (retainedFactorMap τ (forestEdgeEmbedding τ k next P X) f))=
    rowLabel τ (forestResidualLength τ k next P X) R.sourceRows R.walkRows
      (factorRow τ (forestResidualLength τ k next P X) f) := by
  rcases f with ⟨b,f⟩
  cases f with
  | inl f =>
    cases f with
    | inl f => rfl
    | inr u =>
      change forestUpperWalkRows τ k next P X R F b
        (if u.val < 2 then 0 else Fin.last (l b))=
        R.walkRows b (if u.val < 2 then 0 else Fin.last (forestResidualLength τ k next P X b))
      by_cases hu : u.val < 2
      · rw [ite_eq_left hu,ite_eq_left hu,forestUpperWalkRows_zero]
      · rw [ite_eq_right hu,ite_eq_right hu,forestUpperWalkRows_last,R.anchor]
  | inr f =>
    rcases f with ⟨e,u⟩
    change forestUpperWalkRows τ k next P X R F b
      (if u.val < 2 then (forestRetainedEmbedding τ k next P X b e).castSucc else
        (forestRetainedEmbedding τ k next P X b e).succ)=
      R.walkRows b (if u.val < 2 then e.castSucc else e.succ)
    by_cases hu : u.val < 2
    · rw [ite_eq_left hu,ite_eq_left hu,forestUpperWalkRows_retained_left]
    · rw [ite_eq_right hu,ite_eq_right hu,forestUpperWalkRows_retained_right]

 theorem forestUpperRowLabel_local (I : MaximalSite τ k next P X) (f : GramTraceFactor I.val.length) :
    rowLabel τ l R.sourceRows (forestUpperWalkRows τ k next P X R F)
      (factorRow τ l (factor τ I.val f))=
        maximalFilledPathRows τ k next P X R F I (gramFactorOpenedSample f) := by
  rw [factor_row]
  exact forestUpperWalkRows_on_interval τ k next P X R F I I.val.1 rfl
    _ (gramFactorOpenedSample f) rfl

 theorem forestUpperRowLabel_mate (z : GlobalSlots (productDegree τ k l)) :
    rowLabel τ l R.sourceRows (forestUpperWalkRows τ k next P X R F) (factorRow τ l (P.val z).1)=
      rowLabel τ l R.sourceRows (forestUpperWalkRows τ k next P X R F) (factorRow τ l z.1) := by
  obtain ⟨v,rfl⟩ := (forestCompressedSlotEquiv τ k next P X).symm.surjective z
  cases v with
  | inl v =>
    rw [forestCompressedSlotEquiv_symm_retained,forestResidualRaw_original]
    exact (forestUpperRowLabel_retained τ k next P X R F
      ((forestResidualRaw τ k next P X).val v).1).trans
      ((generatedRowSetoid_le_numeric τ k (forestResidualLength τ k next P X)
        R.sourceRows R.sourceCircles R.walkRows R.gramCircles R.outerLeft R.outerRight R.pairing R.anchor
        (generatedRowSetoid_mate τ k (forestResidualLength τ k next P X)
          (forestResidualRaw τ k next P X) v)).trans
        (forestUpperRowLabel_retained τ k next P X R F v.1).symm)
  | inr v =>
    rcases v with ⟨I,v⟩
    rw [forestCompressedSlotEquiv_symm_local,
      ←raw_original τ k I.val P (maximalClosed τ k next P X I) v]
    exact (forestUpperRowLabel_local τ k next P X R F I
      ((maximalLocalPairing τ k next P X I).val.val v).1).trans
      ((maximalFilledPathRows_mate τ k next P X R F I v).trans
        (forestUpperRowLabel_local τ k next P X R F I v.1).symm)

 theorem forestUpperRowLabel_respects : generatedRowSetoid τ k l P ≤
    Setoid.ker (rowLabel τ l R.sourceRows (forestUpperWalkRows τ k next P X R F)) := by
  apply Setoid.eqvGen_le
  intro a b h
  cases h with
  | mate z => exact forestUpperRowLabel_mate τ k next P X R F z

noncomputable def forestUpperRowClassLabels : Quotient (generatedRowSetoid τ k l P) → Fin m' :=
  Quotient.lift (rowLabel τ l R.sourceRows (forestUpperWalkRows τ k next P X R F))
    (fun _ _ h => forestUpperRowLabel_respects τ k next P X R F h)

 theorem forestUpperRowClassLabels_source (b : B) (a : Fin ((τ b).squares+1)) :
    forestUpperRowClassLabels τ k next P X R F (generatedSourceRowClass τ k l P b a)=R.sourceRows b a :=
  protectedSourcePhysicalRow_label τ l R.sourceRows (forestUpperWalkRows τ k next P X R F)
    (forestUpperWalkRows_last τ k next P X R F) b a

 theorem forestUpperRowClassLabels_source_injective (b : B) : Function.Injective
    (fun a => forestUpperRowClassLabels τ k next P X R F (generatedSourceRowClass τ k l P b a)) := by
  intro a c h
  exact (R.sourceRows b).injective
    ((forestUpperRowClassLabels_source τ k next P X R F b a).symm.trans
      (h.trans (forestUpperRowClassLabels_source τ k next P X R F b c)))

end Actual
end FreeLinearInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `forest_row_recovery` -/

section

/-! Both row-label directions of the actual fixed-raw forest product.
Independent rooted rows are recovered in every local quotient and at every
retained position; extracting and refilling original labels is identity.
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

 theorem forestUpperWalkRows_retained_position (b : B)
    (a : Fin (forestResidualLength τ k next P X b+1)) :
    forestUpperWalkRows τ k next P X R F b
      (retainedPositionMap (forestRetainedEmbedding τ k next P X b).toEmbedding a)=R.walkRows b a := by
  induction a using Fin.cases with
  | zero => rw [retainedPositionMap_zero,forestUpperWalkRows_zero]
  | succ e =>
    rw [retainedPositionMap_succ]
    exact forestUpperWalkRows_retained_right τ k next P X R F b e

 theorem forestUpperRowClassLabels_local (I : MaximalSite τ k next P X)
    (Q : Quotient (maximalLocalPattern τ k next P X I).sample) :
    forestUpperRowClassLabels τ k next P X R F (maximalLocalRowClass τ k next P X I Q)=
      maximalFilledRows τ k next P X R F I Q := by
  induction Q using Quotient.inductionOn with
  | h i =>
    have hm:=maximalLocalRowClass_opened τ k next P X I i.castSucc
    rw [openedIndexFold_castSucc] at hm
    rw [hm]
    change forestUpperWalkRows τ k next P X R F I.val.1
      (⟨I.val.start+i.val,by
        have hi:=i.isLt;have ht:=I.val.2.val.2.isLt;have he:=start_add_length I.val
        change I.val.stop < l I.val.1+1 at ht;omega⟩ : Fin (l I.val.1+1))=_
    have h:=forestUpperWalkRows_on_interval τ k next P X R F I I.val.1 rfl
      (⟨I.val.start+i.val,by
        have hi:=i.isLt;have ht:=I.val.2.val.2.isLt;have he:=start_add_length I.val
        change I.val.stop < l I.val.1+1 at ht;omega⟩ : Fin (l I.val.1+1)) i.castSucc rfl
    simpa only [maximalFilledPathRows,openedIndexFold_castSucc] using h

 theorem forestUpperRowClassLabels_rooted (I : MaximalSite τ k next P X)
    (Q : {Q : Quotient (maximalLocalPattern τ k next P X I).sample //
      Q≠localRowRoot (maximalLocalPattern τ k next P X I) I.val.length_pos}) :
    forestUpperRowClassLabels τ k next P X R F (maximalLocalRowClass τ k next P X I Q.val)=(F I).1 Q := by
  rw [forestUpperRowClassLabels_local]
  simp only [maximalFilledRows,dite_eq_right Q.property]

 theorem forestUpperRowClassLabels_retained_position (b : B)
    (a : Fin (forestResidualLength τ k next P X b+1)) :
    forestUpperRowClassLabels τ k next P X R F
      (Quotient.mk _ (Sum.inr ⟨b,retainedPositionMap
        (forestRetainedEmbedding τ k next P X b).toEmbedding a⟩))=R.walkRows b a :=
  forestUpperWalkRows_retained_position τ k next P X R F b a

end Actual
section Extraction
variable (τ : B → FramedShape) (k : B → Fin 3) (next : B → B) {d m d' m' : ℕ} {l : B → ℕ}
  (P : RawPairing τ k l) (X : SameRawNumericLabels τ k l next P d m)
  (Y : SameRawNumericLabels τ k l next P d' m')

 theorem forestUpperRowClassLabels_extraction :
    forestUpperRowClassLabels τ k next P X (forestResidualLabelMap τ k next P X Y)
      (maximalRootedLabels τ k next P X Y)=Y.toGenerated.row := by
  funext Q
  induction Q using Quotient.inductionOn with
  | h r =>
    cases r with
    | inl r => rfl
    | inr r =>
      rcases r with ⟨b,a⟩
      change forestUpperWalkRows τ k next P X (forestResidualLabelMap τ k next P X Y)
        (maximalRootedLabels τ k next P X Y) b a=Y.walkRows b a
      exact congrFun (congrFun (forestUpperWalkRows_extraction τ k next P X Y) b) a
end Extraction

end FreeLinearInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
