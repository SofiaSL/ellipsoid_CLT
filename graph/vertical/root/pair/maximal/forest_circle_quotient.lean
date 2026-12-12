import graph.vertical.root.pair.maximal.forest

/-!
# Forest circle quotient

This module collects the following parts, each in its own section:

- `forest_numeric_residual`: Genuine compressed numeric source/Gram word of the whole maximal forest. The labels read the computed retained chronology, and every missing gap join is proved from the original actual leading minimum
- `forest_numeric_independence`: The canonical physical forest depends on the same original raw word. Admissible numerical labels only prove distinct generated coordinate ports; they do not select forest intervals or their compressed
- `forest_local_labels`: Actual numerical decoration labels of each maximal leading component. The complete opened quotient equivalence is used at the actual zero-defect minimum; the shared root is read from its literal origi
- `forest_circle_geometry`: Literal coordinate partition of the actual maximal leading forest.
- `forest_circle_quotient`: Exact coordinate quotient coproduct of the actual maximal forest. The residual has the literal original trace joins; each true local coordinate quotient is separate. No numerical distinctness between 
-/

/-! ## `forest_numeric_residual` -/

section

/-! Genuine compressed numeric source/Gram word of the whole maximal forest.
The labels read the computed retained chronology, and every missing gap
join is proved from the original actual leading minimum. Original source
injections and the complete outer trace are retained literally. -/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B]
namespace FreeLinearInterval
open FreeInterval ProtectedFreeEar
section Actual
variable (τ : B → FramedShape) (k : B → Fin 3) (next : B → B) {d m : ℕ} {l : B → ℕ}
  (P : RawPairing τ k l) (X : SameRawNumericLabels τ k l next P d m)

noncomputable def forestWalkRows (b : B)
    (a : Fin (forestResidualLength τ k next P X b+1)) : Fin m :=
  X.walkRows b (retainedPositionMap (forestRetainedEmbedding τ k next P X b).toEmbedding a)

noncomputable def forestGramCircles (b : B)
    (e : Fin (forestResidualLength τ k next P X b)) : Fin d × Fin d :=
  X.gramCircles b (forestRetainedEmbedding τ k next P X b e)

 omit [Fintype B] in
 theorem forestWalkRows_zero (b : B) : forestWalkRows τ k next P X b 0=X.walkRows b 0 := by
  unfold forestWalkRows
  rw [retainedPositionMap_zero]

 omit [Fintype B] in
 theorem forestWalkRows_succ (b : B) (e : Fin (forestResidualLength τ k next P X b)) :
    forestWalkRows τ k next P X b e.succ=
      X.walkRows b (forestRetainedEmbedding τ k next P X b e).succ := by
  unfold forestWalkRows
  rw [retainedPositionMap_succ]
  rfl

 omit [Fintype B] in
 theorem forestWalkRows_castSucc (b : B) (e : Fin (forestResidualLength τ k next P X b)) :
    forestWalkRows τ k next P X b e.castSucc=
      X.walkRows b (forestRetainedEmbedding τ k next P X b e).castSucc := by
  have h:=forestGap_numeric_boundary τ k next P X b e.castSucc
  have hr : chronologicalGapRight (forestRetainedEmbedding τ k next P X b) e.castSucc=
      (forestRetainedEmbedding τ k next P X b e).castSucc := by
    simp only [chronologicalGapRight,Fin.val_castSucc,dite_eq_left e.isLt]
  exact h.trans (congrArg (X.walkRows b) hr)

 omit [Fintype B] in
 theorem forestWalkRows_anchor (b : B) :
    forestWalkRows τ k next P X b (Fin.last (forestResidualLength τ k next P X b))=X.sourceRows b 0 := by
  have h:=forestGap_numeric_boundary τ k next P X b (Fin.last (forestResidualLength τ k next P X b))
  have hr : chronologicalGapRight (forestRetainedEmbedding τ k next P X b)
      (Fin.last (forestResidualLength τ k next P X b))=Fin.last (l b) := by
    simp [chronologicalGapRight]
  exact (h.trans (congrArg (X.walkRows b) hr)).trans (X.anchor b)

 omit [Fintype B] in
 theorem forestRetainedFactor_coordinate
    (f : ProductFactor τ (forestResidualLength τ k next P X)) :
    productCoordinate τ (forestResidualLength τ k next P X) X.sourceRows X.sourceCircles
      (walkOutput _ (forestWalkRows τ k next P X)) X.outerLeft X.outerRight
      (fun b => pathLabels (forestWalkRows τ k next P X b) (forestGramCircles τ k next P X b)) f=
    productCoordinate τ l X.sourceRows X.sourceCircles (walkOutput l X.walkRows)
      X.outerLeft X.outerRight (fun b => pathLabels (X.walkRows b) (X.gramCircles b))
      (retainedFactorMap τ (forestEdgeEmbedding τ k next P X) f) := by
  rcases f with ⟨b,f⟩
  cases f with
  | inl f =>
    change movingRootCoordinate (τ b) (X.sourceRows b) (X.sourceCircles b)
      (forestWalkRows τ k next P X b 0) (X.outerLeft b) (X.outerRight b) f=
      movingRootCoordinate (τ b) (X.sourceRows b) (X.sourceCircles b)
        (X.walkRows b 0) (X.outerLeft b) (X.outerRight b) f
    rw [forestWalkRows_zero]
  | inr f =>
    rcases f with ⟨e,u⟩
    fin_cases u
    · change (forestWalkRows τ k next P X b e.castSucc,(forestGramCircles τ k next P X b e).1)=
        (X.walkRows b (forestRetainedEmbedding τ k next P X b e).castSucc,
          (X.gramCircles b (forestRetainedEmbedding τ k next P X b e)).1)
      rw [forestWalkRows_castSucc]
      rfl
    · change (forestWalkRows τ k next P X b e.castSucc,(forestGramCircles τ k next P X b e).2)=
        (X.walkRows b (forestRetainedEmbedding τ k next P X b e).castSucc,
          (X.gramCircles b (forestRetainedEmbedding τ k next P X b e)).2)
      rw [forestWalkRows_castSucc]
      rfl
    · change (forestWalkRows τ k next P X b e.succ,(forestGramCircles τ k next P X b e).1)=
        (X.walkRows b (forestRetainedEmbedding τ k next P X b e).succ,
          (X.gramCircles b (forestRetainedEmbedding τ k next P X b e)).1)
      rw [forestWalkRows_succ]
      rfl
    · change (forestWalkRows τ k next P X b e.succ,(forestGramCircles τ k next P X b e).2)=
        (X.walkRows b (forestRetainedEmbedding τ k next P X b e).succ,
          (X.gramCircles b (forestRetainedEmbedding τ k next P X b e)).2)
      rw [forestWalkRows_succ]
      rfl

noncomputable def forestResidualNumericLabels :
    SameRawNumericLabels τ k (forestResidualLength τ k next P X) next
      (forestResidualRaw τ k next P X) d m where
  sourceRows := X.sourceRows
  sourceCircles := X.sourceCircles
  walkRows := forestWalkRows τ k next P X
  gramCircles := forestGramCircles τ k next P X
  outerLeft := X.outerLeft
  outerRight := X.outerRight
  anchor := forestWalkRows_anchor τ k next P X
  trace := X.trace
  outer_distinct := X.outer_distinct
  gram_distinct := fun b e => X.gram_distinct b (forestRetainedEmbedding τ k next P X b e)
  preserving := by
    intro z
    rw [forestRetainedFactor_coordinate,forestRetainedFactor_coordinate]
    have hm := forestResidualRaw_original τ k next P X z
    have h:=X.preserving (forestRetainedSlotMap τ k next P X z)
    rw [hm] at h
    exact h

noncomputable def forestResidualWord :
    Word τ k next d m (forestResidualLength τ k next P X) :=
  ⟨forestResidualRaw τ k next P X,forestResidualNumericLabels τ k next P X⟩

 omit [Fintype B] in
 theorem forestResidualWord_originalData :
    originalData τ k next (forestResidualWord τ k next P X)=originalData τ k next (⟨P,X⟩ : Word τ k next d m l) := rfl

end Actual
end FreeLinearInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `forest_numeric_independence` -/

section

/-! The canonical physical forest depends on the same original raw word.
Admissible numerical labels only prove distinct generated coordinate ports;
they do not select forest intervals or their compressed chronology. -/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite
variable {B : Type*} [Fintype B]
namespace FreeLinearInterval
open FreeInterval ProtectedFreeEar
section Actual
variable (τ : B → FramedShape) (k : B → Fin 3) (next : B → B) {d m d' m' : ℕ} {l : B → ℕ}
  (P : RawPairing τ k l) (X : SameRawNumericLabels τ k l next P d m)
  (Y : SameRawNumericLabels τ k l next P d' m')

 omit [Fintype B] in
 theorem leadingAt_numeric_independent (I : LinearSite l) :
    LeadingAt τ k next P X I ↔ LeadingAt τ k next P Y I := Iff.rfl

 omit [Fintype B] in
 theorem maximalLeading_numeric_independent (I : LinearSite l) :
    MaximalLeading τ k next P X I ↔ MaximalLeading τ k next P Y I := Iff.rfl

 omit [Fintype B] in
 theorem forestRemoved_numeric_independent (z : GlobalSlots (productDegree τ k l)) :
    Removed τ k next P X z ↔ Removed τ k next P Y z := Iff.rfl

 omit [Fintype B] in
 theorem forestResidualLength_numeric_independent :
    forestResidualLength τ k next P X=forestResidualLength τ k next P Y := rfl

 omit [Fintype B] in
 theorem forestRetainedEmbedding_numeric_independent (b : B) :
    HEq (forestRetainedEmbedding τ k next P X b) (forestRetainedEmbedding τ k next P Y b) := HEq.rfl

 omit [Fintype B] in
 theorem forestResidualRaw_numeric_independent :
    HEq (forestResidualRaw τ k next P X) (forestResidualRaw τ k next P Y) := HEq.rfl

noncomputable def forestResidualLabelMap :
    SameRawNumericLabels τ k (forestResidualLength τ k next P X) next
      (forestResidualRaw τ k next P X) d' m' :=
  forestResidualNumericLabels τ k next P Y

 omit [Fintype B] in
 theorem forestResidualLabelMap_sourceRows :
    (forestResidualLabelMap τ k next P X Y).sourceRows=Y.sourceRows := rfl

 omit [Fintype B] in
 theorem forestResidualLabelMap_sourceCircles :
    (forestResidualLabelMap τ k next P X Y).sourceCircles=Y.sourceCircles := rfl

 omit [Fintype B] in
 theorem forestResidualLabelMap_outerLeft :
    (forestResidualLabelMap τ k next P X Y).outerLeft=Y.outerLeft := rfl

 omit [Fintype B] in
 theorem forestResidualLabelMap_outerRight :
    (forestResidualLabelMap τ k next P X Y).outerRight=Y.outerRight := rfl

end Actual
end FreeLinearInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `forest_local_labels` -/

section

/-! Actual numerical decoration labels of each maximal leading component.
The complete opened quotient equivalence is used at the actual zero-defect
minimum; the shared root is read from its literal original boundary.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram FinitePartitionCycles
variable {B : Type*} [Fintype B]
namespace FreeLinearInterval
open FreeInterval ProtectedFreeEar
section Actual
variable (τ : B → FramedShape) (k : B → Fin 3) (next : B → B) {d m : ℕ} {l : B → ℕ}
  (P : RawPairing τ k l) (X : SameRawNumericLabels τ k l next P d m)

noncomputable def maximalLocalPattern (I : MaximalSite τ k next P X) : GramWickPattern I.val.length :=
  pattern τ k next I.val P X (maximalClosed τ k next P X I)

noncomputable def maximalLocalPairing (I : MaximalSite τ k next P X) :
    GramPatternPairing (maximalLocalPattern τ k next P X I) :=
  pairing τ k next I.val P X (maximalClosed τ k next P X I)

noncomputable def maximalLocalRowClass (I : MaximalSite τ k next P X)
    (R : Quotient (maximalLocalPattern τ k next P X I).sample) :
    Quotient (generatedRowSetoid τ k l P) :=
  Quotient.map (row τ I.val)
    (fun _ _ h => opened_le τ k I.val P (maximalClosed τ k next P X I) h)
    ((gramOpenedSampleQuotientEquiv (maximalLocalPattern τ k next P X I)
      (maximalLocalPairing τ k next P X I) I.val.length_pos
      (maximalLocal_deficit τ k next P X I)).symm R)

noncomputable def maximalLocalCircleClass (I : MaximalSite τ k next P X)
    (R : Quotient (gramCoordinateSetoid (maximalLocalPairing τ k next P X I).val)) :
    Quotient (generatedCircleSetoid τ k l next P) :=
  Quotient.map (circle τ I.val)
    (fun _ _ h => coordinate_le τ k next I.val P (maximalClosed τ k next P X I) h) R

 omit [Fintype B] in
 theorem maximalLocalRowClass_opened (I : MaximalSite τ k next P X) (a : Fin (I.val.length+1)) :
    maximalLocalRowClass τ k next P X I
      (Quotient.mk _ (openedIndexFold I.val.length_pos a))=
        Quotient.mk _ (row τ I.val a) := by
  let E:=gramOpenedSampleQuotientEquiv (maximalLocalPattern τ k next P X I)
    (maximalLocalPairing τ k next P X I) I.val.length_pos (maximalLocal_deficit τ k next P X I)
  have he := gramOpenedSampleQuotientEquiv_mk (maximalLocalPattern τ k next P X I)
    (maximalLocalPairing τ k next P X I) I.val.length_pos (maximalLocal_deficit τ k next P X I) a
  have h:=congrArg E.symm he
  change E.symm (E (Quotient.mk _ a))=E.symm (Quotient.mk _ (openedIndexFold I.val.length_pos a)) at h
  rw [E.symm_apply_apply] at h
  change Quotient.map (row τ I.val)
    (fun _ _ hr => opened_le τ k I.val P (maximalClosed τ k next P X I) hr)
    (E.symm (Quotient.mk _ (openedIndexFold I.val.length_pos a)))=_
  rw [←h]
  rfl

 omit [Fintype B] in
 theorem maximalLocalRowClass_root (I : MaximalSite τ k next P X) :
    maximalLocalRowClass τ k next P X I
      (localRowRoot (maximalLocalPattern τ k next P X I) I.val.length_pos)=
        Quotient.mk _ (Sum.inr ⟨I.val.1,I.val.2.val.1⟩) := by
  have h:=maximalLocalRowClass_opened τ k next P X I 0
  have hfold : openedIndexFold I.val.length_pos (0 : Fin (I.val.length+1))=
      (⟨0,I.val.length_pos⟩ : Fin I.val.length) := by
    apply Fin.ext
    exact Nat.zero_mod _
  rw [hfold] at h
  change maximalLocalRowClass τ k next P X I
    (localRowRoot (maximalLocalPattern τ k next P X I) I.val.length_pos)=_ at h
  exact h.trans (congrArg (Quotient.mk (generatedRowSetoid τ k l P)) (by
    apply congrArg Sum.inr
    apply congrArg (Sigma.mk I.val.1)
    apply Fin.ext
    change I.val.start+0=I.val.start
    omega))

 omit [Fintype B] in
 theorem maximalLocalCircleClass_mk (I : MaximalSite τ k next P X)
    (e : Fin I.val.length) (u : Fin 2) :
    maximalLocalCircleClass τ k next P X I (Quotient.mk _ (e,u))=
      Quotient.mk _ (Sum.inr (Sum.inr ⟨I.val.1,edge I.val e,u⟩)) := rfl

section Labels
variable {d' m' : ℕ} (Y : SameRawNumericLabels τ k l next P d' m')

noncomputable def maximalLocalRowLabels (I : MaximalSite τ k next P X) :
    Quotient (maximalLocalPattern τ k next P X I).sample → Fin m' :=
  fun R => Y.toGenerated.row (maximalLocalRowClass τ k next P X I R)

noncomputable def maximalLocalCircleLabels (I : MaximalSite τ k next P X) :
    GramGeneratedCoordinateClassLabels (maximalLocalPairing τ k next P X I).val d' := by
  refine ⟨fun R => Y.toGenerated.circle (maximalLocalCircleClass τ k next P X I R),?_⟩
  intro e
  exact Y.gram_distinct I.val.1 (edge I.val e)

noncomputable def maximalRootedLabels (I : MaximalSite τ k next P X) :
    RootedIntervalLabels (maximalLocalPattern τ k next P X I)
      (maximalLocalPairing τ k next P X I) I.val.length_pos d' m' :=
  (fun R => maximalLocalRowLabels τ k next P X Y I R.val,
    maximalLocalCircleLabels τ k next P X Y I)

 omit [Fintype B] in
 theorem maximalLocalRowLabels_opened (I : MaximalSite τ k next P X) (a : Fin (I.val.length+1)) :
    maximalLocalRowLabels τ k next P X Y I (Quotient.mk _ (openedIndexFold I.val.length_pos a))=
      Y.walkRows I.val.1 ⟨I.val.start+a.val,by
        have ha:=a.isLt;have ht:=I.val.2.val.2.isLt;have he:=start_add_length I.val
        change I.val.stop < l I.val.1+1 at ht;omega⟩ := by
  unfold maximalLocalRowLabels
  rw [maximalLocalRowClass_opened]
  rfl

 omit [Fintype B] in
 theorem maximalLocalRowLabels_root (I : MaximalSite τ k next P X) :
    maximalLocalRowLabels τ k next P X Y I
      (localRowRoot (maximalLocalPattern τ k next P X I) I.val.length_pos)=
        Y.walkRows I.val.1 I.val.2.val.1 := by
  unfold maximalLocalRowLabels
  rw [maximalLocalRowClass_root]
  rfl
end Labels

end Actual
end FreeLinearInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `forest_circle_geometry` -/

section

/-! Literal coordinate partition of the actual maximal leading forest. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B]
namespace FreeLinearInterval
open FreeInterval ProtectedFreeEar
section Actual
variable (τ : B → FramedShape) (k : B → Fin 3) (next : B → B) {d m : ℕ} {l : B → ℕ}
  (P : RawPairing τ k l) (X : SameRawNumericLabels τ k l next P d m)

abbrev ForestEdgeParts := (Σ b : B,Fin (forestResidualLength τ k next P X b)) ⊕
  (Σ I : MaximalSite τ k next P X,Fin I.val.length)

noncomputable def forestEdgeMap : ForestEdgeParts τ k next P X → (Σ b : B,Fin (l b))
  | Sum.inl ⟨b,e⟩ => ⟨b,forestRetainedEmbedding τ k next P X b e⟩
  | Sum.inr ⟨I,e⟩ => ⟨I.val.1,edge I.val e⟩

omit [Fintype B] in
private theorem edgeSlot_eq (a b : Σ b : B,Fin (l b)) (h : a=b) :
    literalGramSlot τ k l a.1 a.2 0=literalGramSlot τ k l b.1 b.2 0 := by
  cases h;rfl

 omit [Fintype B] in
 theorem forestEdgeMap_injective : Function.Injective (forestEdgeMap τ k next P X) := by
  rintro (⟨b,e⟩|⟨I,e⟩) (⟨c,f⟩|⟨J,f⟩) h
  · change (⟨b,forestRetainedEmbedding τ k next P X b e⟩ : Σ b,Fin (l b))=
      ⟨c,forestRetainedEmbedding τ k next P X c f⟩ at h
    have hc : b=c := congrArg Sigma.fst h
    subst c
    have he := (forestRetainedEmbedding τ k next P X b).injective
      (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
    subst f;rfl
  · have hs := edgeSlot_eq τ k _ _ h
    have hr : ¬Removed τ k next P X
        (literalGramSlot τ k l b (forestRetainedEmbedding τ k next P X b e) 0) :=
      (forestRetainedEmbedding_range_iff τ k next P X b _).mp ⟨e,rfl⟩
    apply False.elim
    apply hr
    dsimp [forestEdgeMap] at hs
    rw [hs]
    exact ⟨J,⟨⟨(f,0),⟨0,by change 0 < 1;omega⟩⟩,rfl⟩⟩
  · have hs := edgeSlot_eq τ k _ _ h
    have hr : ¬Removed τ k next P X
        (literalGramSlot τ k l c (forestRetainedEmbedding τ k next P X c f) 0) :=
      (forestRetainedEmbedding_range_iff τ k next P X c _).mp ⟨f,rfl⟩
    apply False.elim
    apply hr
    dsimp [forestEdgeMap] at hs
    rw [←hs]
    exact ⟨I,⟨⟨(e,0),⟨0,by change 0 < 1;omega⟩⟩,rfl⟩⟩
  · have hs := edgeSlot_eq τ k _ _ h
    have he : slot τ k I.val ⟨(e,0),⟨0,by change 0 < 1;omega⟩⟩=
        slot τ k J.val ⟨(f,0),⟨0,by change 0 < 1;omega⟩⟩ := hs
    have hI:=maximalSlot_owner_eq τ k next P X I J _ _ he
    subst J
    have hv : I.val.start+e.val=I.val.start+f.val :=
      congrArg (fun a : Σ b : B,Fin (l b) => a.2.val) h
    have hf : e=f := Fin.ext (by omega)
    subst f;rfl

 omit [Fintype B] in
 theorem forestEdgeMap_surjective : Function.Surjective (forestEdgeMap τ k next P X) := by
  rintro ⟨b,e⟩
  by_cases h : Removed τ k next P X (literalGramSlot τ k l b e 0)
  · obtain ⟨I,hb,hs,ht⟩ := (removed_literal_iff τ k next P X b e 0).mp h
    subst b
    let f : Fin I.val.length := ⟨e.val-I.val.start,by
      have hh:=start_add_length I.val;omega⟩
    refine ⟨Sum.inr ⟨I,f⟩,?_⟩
    change (⟨I.val.1,edge I.val f⟩ : Σ b,Fin (l b))=⟨I.val.1,e⟩
    apply congrArg (Sigma.mk I.val.1)
    apply Fin.ext
    change I.val.start+(e.val-I.val.start)=e.val
    omega
  · obtain ⟨f,hf⟩ := (forestRetainedEmbedding_range_iff τ k next P X b e).mpr h
    exact ⟨Sum.inl ⟨b,f⟩,congrArg (Sigma.mk b) hf⟩

noncomputable def forestEdgeEquiv : ForestEdgeParts τ k next P X ≃ (Σ b : B,Fin (l b)) :=
  Equiv.ofBijective (forestEdgeMap τ k next P X)
    ⟨forestEdgeMap_injective τ k next P X,forestEdgeMap_surjective τ k next P X⟩

abbrev ForestCircleParts := PhysicalCircle τ (forestResidualLength τ k next P X) ⊕
  (Σ I : MaximalSite τ k next P X,GramCoordinateOccurrence I.val.length)

noncomputable def forestCircleMap : ForestCircleParts τ k next P X → PhysicalCircle τ l
  | Sum.inl (Sum.inl c) => Sum.inl c
  | Sum.inl (Sum.inr (Sum.inl c)) => Sum.inr (Sum.inl c)
  | Sum.inl (Sum.inr (Sum.inr ⟨b,e,u⟩)) =>
    Sum.inr (Sum.inr ⟨b,forestRetainedEmbedding τ k next P X b e,u⟩)
  | Sum.inr ⟨I,c⟩ => circle τ I.val c

 omit [Fintype B] in
 theorem forestCircleMap_injective : Function.Injective (forestCircleMap τ k next P X) := by
  rintro (a|⟨I,e,u⟩) (b|⟨J,f,v⟩) h
  · cases a with
    | inl a =>
      cases b with
      | inl b => simp_all [forestCircleMap]
      | inr b => cases b <;> simp_all [forestCircleMap]
    | inr a =>
      cases a with
      | inl a => cases b with
        | inl b => cases h
        | inr b => cases b <;> simp_all [forestCircleMap]
      | inr a =>
        cases b with
        | inl b => cases h
        | inr b =>
          cases b with
          | inl b => cases h
          | inr b =>
            rcases a with ⟨c,e,u⟩;rcases b with ⟨g,f,v⟩
            have he : forestEdgeMap τ k next P X (Sum.inl ⟨c,e⟩)=
                forestEdgeMap τ k next P X (Sum.inl ⟨g,f⟩) :=
              congrArg (fun x : PhysicalCircle τ l => match x with
                | Sum.inr (Sum.inr ⟨b,e,_⟩) => (⟨b,e⟩ : Σ b,Fin (l b))
                | _ => ⟨c,forestRetainedEmbedding τ k next P X c e⟩) h
            have hcf := Sum.inl.inj (forestEdgeMap_injective τ k next P X he)
            have hc : c=g := congrArg Sigma.fst hcf
            subst g
            have hef : e=f := eq_of_heq (Sigma.mk.inj_iff.mp hcf).2
            subst f
            have huv : u=v := congrArg (fun x : PhysicalCircle τ l => match x with
              | Sum.inr (Sum.inr ⟨_,_,u⟩) => u | _ => 0) h
            subst v;rfl
  · cases a with
    | inl a => cases h
    | inr a =>
      cases a with
      | inl a => cases h
      | inr a =>
        rcases a with ⟨b,e,w⟩
        have he : forestEdgeMap τ k next P X (Sum.inl ⟨b,e⟩)=
            forestEdgeMap τ k next P X (Sum.inr ⟨J,f⟩) :=
          congrArg (fun x : PhysicalCircle τ l => match x with
            | Sum.inr (Sum.inr ⟨b,e,_⟩) => (⟨b,e⟩ : Σ b,Fin (l b))
            | _ => ⟨b,forestRetainedEmbedding τ k next P X b e⟩) h
        have hh := forestEdgeMap_injective τ k next P X he
        cases hh
  · cases b with
    | inl b => cases h
    | inr b =>
      cases b with
      | inl b => cases h
      | inr b =>
        rcases b with ⟨c,f,w⟩
        have he : forestEdgeMap τ k next P X (Sum.inr ⟨I,e⟩)=
            forestEdgeMap τ k next P X (Sum.inl ⟨c,f⟩) :=
          congrArg (fun x : PhysicalCircle τ l => match x with
            | Sum.inr (Sum.inr ⟨b,e,_⟩) => (⟨b,e⟩ : Σ b,Fin (l b))
            | _ => ⟨c,forestRetainedEmbedding τ k next P X c f⟩) h
        have hh := forestEdgeMap_injective τ k next P X he
        cases hh
  · have he : forestEdgeMap τ k next P X (Sum.inr ⟨I,e⟩)=
        forestEdgeMap τ k next P X (Sum.inr ⟨J,f⟩) :=
      congrArg (fun x : PhysicalCircle τ l => match x with
        | Sum.inr (Sum.inr ⟨b,e,_⟩) => (⟨b,e⟩ : Σ b,Fin (l b))
        | _ => ⟨I.val.1,edge I.val e⟩) h
    have hIf := Sum.inr.inj (forestEdgeMap_injective τ k next P X he)
    have hI : I=J := congrArg Sigma.fst hIf
    subst J
    have hef : e=f := eq_of_heq (Sigma.mk.inj_iff.mp hIf).2
    subst f
    have huv : u=v := congrArg (fun x : PhysicalCircle τ l => match x with
      | Sum.inr (Sum.inr ⟨_,_,u⟩) => u | _ => 0) h
    subst v;rfl

 omit [Fintype B] in
 theorem forestCircleMap_surjective : Function.Surjective (forestCircleMap τ k next P X) := by
  rintro (c|(c|⟨b,e,u⟩))
  · exact ⟨Sum.inl (Sum.inl c),rfl⟩
  · exact ⟨Sum.inl (Sum.inr (Sum.inl c)),rfl⟩
  · obtain ⟨a,ha⟩ := forestEdgeMap_surjective τ k next P X ⟨b,e⟩
    cases a with
    | inl a =>
      rcases a with ⟨c,f⟩
      refine ⟨Sum.inl (Sum.inr (Sum.inr ⟨c,f,u⟩)),?_⟩
      exact congrArg (fun a : Σ b,Fin (l b) => (Sum.inr (Sum.inr ⟨a.1,a.2,u⟩) : PhysicalCircle τ l)) ha
    | inr a =>
      rcases a with ⟨I,f⟩
      refine ⟨Sum.inr ⟨I,f,u⟩,?_⟩
      exact congrArg (fun a : Σ b,Fin (l b) => (Sum.inr (Sum.inr ⟨a.1,a.2,u⟩) : PhysicalCircle τ l)) ha

noncomputable def forestCircleEquiv : ForestCircleParts τ k next P X ≃ PhysicalCircle τ l :=
  Equiv.ofBijective (forestCircleMap τ k next P X)
    ⟨forestCircleMap_injective τ k next P X,forestCircleMap_surjective τ k next P X⟩

 omit [Fintype B] in
 theorem forestCircleEquiv_outer (b : B) (u : Fin 2) :
    forestCircleEquiv τ k next P X (Sum.inl (Sum.inr (Sum.inl (b,u))))=
      Sum.inr (Sum.inl (b,u)) := rfl

 omit [Fintype B] in
 theorem forestCircleEquiv_local (I : MaximalSite τ k next P X)
    (c : GramCoordinateOccurrence I.val.length) :
    forestCircleEquiv τ k next P X (Sum.inr ⟨I,c⟩)=circle τ I.val c := rfl

 omit [Fintype B] in
 theorem forestCircleEquiv_retained_slot
    (z : GlobalSlots (productDegree τ k (forestResidualLength τ k next P X))) :
    factorCircle τ l (forestRetainedSlotMap τ k next P X z).1=
      forestCircleEquiv τ k next P X
        (Sum.inl (factorCircle τ (forestResidualLength τ k next P X) z.1)) := by
  rcases z with ⟨⟨b,f⟩,a⟩
  cases f with
  | inl f => cases f with
    | inl f => rfl
    | inr f => fin_cases f <;> rfl
  | inr f => rfl

 omit [Fintype B] in
 theorem forestCircleEquiv_local_slot (I : MaximalSite τ k next P X)
    (z : GramWickSlot I.val.length) :
    factorCircle τ l (slot τ k I.val z).1=
      forestCircleEquiv τ k next P X (Sum.inr ⟨I,gramFactorCoordinate z.1⟩) :=
  factor_circle τ I.val z.1
end Actual
end FreeLinearInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `forest_circle_quotient` -/

section

/-! Exact coordinate quotient coproduct of the actual maximal forest.
The residual has the literal original trace joins; each true local
coordinate quotient is separate. No numerical distinctness between
independent generated classes is imposed. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B]
namespace FreeLinearInterval
open FreeInterval ProtectedFreeEar
section Actual
variable (τ : B → FramedShape) (k : B → Fin 3) (next : B → B) {d m : ℕ} {l : B → ℕ}
  (P : RawPairing τ k l) (X : SameRawNumericLabels τ k l next P d m)

abbrev ForestCircleQuotientParts :=
  Quotient (generatedCircleSetoid τ k (forestResidualLength τ k next P X) next
    (forestResidualRaw τ k next P X)) ⊕
  (Σ I : MaximalSite τ k next P X,Quotient (gramCoordinateSetoid (maximalLocalRaw τ k next P X I)))

noncomputable def forestCircleLabel (c : PhysicalCircle τ l) : ForestCircleQuotientParts τ k next P X :=
  match (forestCircleEquiv τ k next P X).symm c with
  | Sum.inl c => Sum.inl (Quotient.mk _ c)
  | Sum.inr ⟨I,c⟩ => Sum.inr ⟨I,Quotient.mk _ c⟩

 omit [Fintype B] in
 theorem forestCircleLabel_retained (c : PhysicalCircle τ (forestResidualLength τ k next P X)) :
    forestCircleLabel τ k next P X (forestCircleEquiv τ k next P X (Sum.inl c))=
      Sum.inl (Quotient.mk _ c) := by
  simp only [forestCircleLabel,Equiv.symm_apply_apply]

 omit [Fintype B] in
 theorem forestCircleLabel_local (I : MaximalSite τ k next P X)
    (c : GramCoordinateOccurrence I.val.length) :
    forestCircleLabel τ k next P X (forestCircleEquiv τ k next P X (Sum.inr ⟨I,c⟩))=
      Sum.inr ⟨I,Quotient.mk _ c⟩ := by
  simp only [forestCircleLabel,Equiv.symm_apply_apply]

 omit [Fintype B] in
 theorem generatedCircleSetoid_le_forestCircleLabel : generatedCircleSetoid τ k l next P ≤
    Setoid.ker (forestCircleLabel τ k next P X) := by
  apply Setoid.eqvGen_le
  intro c e h
  cases h with
  | mate z =>
    obtain ⟨v,rfl⟩ := (forestCompressedSlotEquiv τ k next P X).symm.surjective z
    cases v with
    | inl z =>
      rw [forestCompressedSlotEquiv_symm_retained]
      change forestCircleLabel τ k next P X
        (factorCircle τ l (P.val (forestRetainedSlotMap τ k next P X z)).1)=_
      rw [forestResidualRaw_original,forestCircleEquiv_retained_slot,forestCircleEquiv_retained_slot,
        forestCircleLabel_retained,forestCircleLabel_retained]
      exact congrArg Sum.inl (Quotient.sound (generatedCircleSetoid_mate τ k
        (forestResidualLength τ k next P X) next (forestResidualRaw τ k next P X) z))
    | inr z =>
      rcases z with ⟨I,z⟩
      rw [forestCompressedSlotEquiv_symm_local]
      change forestCircleLabel τ k next P X (factorCircle τ l (P.val (slot τ k I.val z)).1)=_
      rw [←raw_original τ k I.val P (maximalClosed τ k next P X I) z,
        forestCircleEquiv_local_slot,forestCircleEquiv_local_slot,
        forestCircleLabel_local,forestCircleLabel_local]
      exact congrArg (fun C => Sum.inr (⟨I,C⟩ : Σ I : MaximalSite τ k next P X,
        Quotient (gramCoordinateSetoid (maximalLocalRaw τ k next P X I))))
        (Quotient.sound (Relation.EqvGen.rel _ _ (GramCoordinateStep.mate z)))
  | trace b =>
    have h0:=forestCircleLabel_retained τ k next P X (Sum.inr (Sum.inl (b,1)))
    have h1:=forestCircleLabel_retained τ k next P X (Sum.inr (Sum.inl (next b,0)))
    rw [forestCircleEquiv_outer] at h0 h1
    change forestCircleLabel τ k next P X (Sum.inr (Sum.inl (b,1)))=
      forestCircleLabel τ k next P X (Sum.inr (Sum.inl (next b,0)))
    rw [h0,h1]
    exact congrArg Sum.inl (Quotient.sound (generatedCircleSetoid_trace τ k
      (forestResidualLength τ k next P X) next (forestResidualRaw τ k next P X) b))

 omit [Fintype B] in
 theorem forestCircleSetoid_retained_lift :
    generatedCircleSetoid τ k (forestResidualLength τ k next P X) next
      (forestResidualRaw τ k next P X) ≤
    Setoid.comap (fun c => forestCircleEquiv τ k next P X (Sum.inl c))
      (generatedCircleSetoid τ k l next P) := by
  apply Setoid.eqvGen_le
  intro c e h
  cases h with
  | mate z =>
    have hh:=generatedCircleSetoid_mate τ k l next P (forestRetainedSlotMap τ k next P X z)
    rw [forestResidualRaw_original,forestCircleEquiv_retained_slot,forestCircleEquiv_retained_slot] at hh
    exact hh
  | trace b =>
    change (generatedCircleSetoid τ k l next P).r
      (forestCircleEquiv τ k next P X (Sum.inl (Sum.inr (Sum.inl (b,1)))))
      (forestCircleEquiv τ k next P X (Sum.inl (Sum.inr (Sum.inl (next b,0)))))
    rw [forestCircleEquiv_outer,forestCircleEquiv_outer]
    exact generatedCircleSetoid_trace τ k l next P b

 omit [Fintype B] in
 theorem forestCircleSetoid_local_lift (I : MaximalSite τ k next P X) :
    gramCoordinateSetoid (maximalLocalRaw τ k next P X I) ≤
    Setoid.comap (fun c => forestCircleEquiv τ k next P X (Sum.inr ⟨I,c⟩))
      (generatedCircleSetoid τ k l next P) :=
  coordinate_le τ k next I.val P (maximalClosed τ k next P X I)

 omit [Fintype B] in
 theorem forestCircleLabel_kernel_le : Setoid.ker (forestCircleLabel τ k next P X) ≤
    generatedCircleSetoid τ k l next P := by
  intro c e h
  obtain ⟨a,rfl⟩ := (forestCircleEquiv τ k next P X).surjective c
  obtain ⟨b,rfl⟩ := (forestCircleEquiv τ k next P X).surjective e
  change forestCircleLabel τ k next P X (forestCircleEquiv τ k next P X a)=
    forestCircleLabel τ k next P X (forestCircleEquiv τ k next P X b) at h
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      rw [forestCircleLabel_retained,forestCircleLabel_retained] at h
      exact forestCircleSetoid_retained_lift τ k next P X (Quotient.exact (Sum.inl.inj h))
    | inr b =>
      rcases b with ⟨I,b⟩
      rw [forestCircleLabel_retained,forestCircleLabel_local] at h
      cases h
  | inr a =>
    rcases a with ⟨I,a⟩
    cases b with
    | inl b =>
      rw [forestCircleLabel_local,forestCircleLabel_retained] at h
      cases h
    | inr b =>
      rcases b with ⟨J,b⟩
      rw [forestCircleLabel_local,forestCircleLabel_local] at h
      have he := Sum.inr.inj h
      have hI : I=J := congrArg Sigma.fst he
      subst J
      have hc := eq_of_heq (Sigma.mk.inj_iff.mp he).2
      exact forestCircleSetoid_local_lift τ k next P X I (Quotient.exact hc)

noncomputable def forestCircleQuotientMap : Quotient (generatedCircleSetoid τ k l next P) →
    ForestCircleQuotientParts τ k next P X :=
  Quotient.lift (forestCircleLabel τ k next P X)
    (fun _ _ h => generatedCircleSetoid_le_forestCircleLabel τ k next P X h)

noncomputable def forestCircleQuotientEquiv : Quotient (generatedCircleSetoid τ k l next P) ≃
    ForestCircleQuotientParts τ k next P X := by
  apply Equiv.ofBijective (forestCircleQuotientMap τ k next P X)
  constructor
  · intro a b
    induction a using Quotient.inductionOn with
    | h a =>
      induction b using Quotient.inductionOn with
      | h b => intro h;exact Quotient.sound (forestCircleLabel_kernel_le τ k next P X h)
  · intro a
    cases a with
    | inl a =>
      induction a using Quotient.inductionOn with
      | h a => exact ⟨Quotient.mk _ (forestCircleEquiv τ k next P X (Sum.inl a)),
          forestCircleLabel_retained τ k next P X a⟩
    | inr a =>
      rcases a with ⟨I,a⟩
      induction a using Quotient.inductionOn with
      | h a => exact ⟨Quotient.mk _ (forestCircleEquiv τ k next P X (Sum.inr ⟨I,a⟩)),
          forestCircleLabel_local τ k next P X I a⟩

 omit [Fintype B] in
 theorem forestCircleQuotientEquiv_retained (c : PhysicalCircle τ (forestResidualLength τ k next P X)) :
    forestCircleQuotientEquiv τ k next P X
      (Quotient.mk _ (forestCircleEquiv τ k next P X (Sum.inl c)))=
        Sum.inl (Quotient.mk _ c) := forestCircleLabel_retained τ k next P X c

 omit [Fintype B] in
 theorem forestCircleQuotientEquiv_source (b : B) (c : Fin ((τ b).interior+4)) :
    forestCircleQuotientEquiv τ k next P X (Quotient.mk _ (Sum.inl ⟨b,c⟩))=
      Sum.inl (Quotient.mk _ (Sum.inl ⟨b,c⟩)) :=
  forestCircleQuotientEquiv_retained τ k next P X (Sum.inl ⟨b,c⟩)

 omit [Fintype B] in
 theorem forestCircleQuotientEquiv_outer (b : B) (u : Fin 2) :
    forestCircleQuotientEquiv τ k next P X (Quotient.mk _ (Sum.inr (Sum.inl (b,u))))=
      Sum.inl (Quotient.mk _ (Sum.inr (Sum.inl (b,u)))) :=
  forestCircleQuotientEquiv_retained τ k next P X (Sum.inr (Sum.inl (b,u)))

 omit [Fintype B] in
 theorem forestCircleQuotientEquiv_gram_retained (b : B)
    (e : Fin (forestResidualLength τ k next P X b)) (u : Fin 2) :
    forestCircleQuotientEquiv τ k next P X (Quotient.mk _
      (Sum.inr (Sum.inr ⟨b,forestRetainedEmbedding τ k next P X b e,u⟩)))=
      Sum.inl (Quotient.mk _ (Sum.inr (Sum.inr ⟨b,e,u⟩))) :=
  forestCircleQuotientEquiv_retained τ k next P X (Sum.inr (Sum.inr ⟨b,e,u⟩))

 omit [Fintype B] in
 theorem forestCircleQuotientEquiv_local (I : MaximalSite τ k next P X)
    (c : GramCoordinateOccurrence I.val.length) :
    forestCircleQuotientEquiv τ k next P X (Quotient.mk _ (circle τ I.val c))=
      Sum.inr ⟨I,Quotient.mk _ c⟩ := forestCircleLabel_local τ k next P X I c
end Actual
end FreeLinearInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
