import graph.vertical.root.pair.selected.clean
import graph.vertical.root.pair.compact.source

/-!
# Marker

This module collects the following parts, each in its own section:

- `marker_fibers`: Original protected source-marker carriers are exactly the literal physical source-copy fibers. The two inverse maps use the actual checked marker cover, without numerical or quotient-cardinality assum
- `marker_pair_fibers`: Original ordered source-pair multiplicities are carried by actual marker indices. Replacing markers by their literal physical source-copy fibers is an index bijection before endpoints are mapped to cl
-/

/-! ## `marker_fibers` -/

section

/-! Original protected source-marker carriers are exactly the literal
physical source-copy fibers. The two inverse maps use the actual checked
marker cover, without numerical or quotient-cardinality assumptions. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite
variable {B : Type}

noncomputable def sourceRowMarkerFiberEquiv (σ : B→ FramedShape) (L : B⊕B→ℕ) (b : B) :
    SourceRowMarker (σ b) (L (.inr b)) ≃
      {x : MultiWalkSource.Row (SourceRows σ) (B⊕B) L // sourceRowCopyAt σ L x=some b} :=
  Equiv.ofBijective (fun z => ⟨sourceRowMarkerAt σ L b z,sourceRowCopyAt_marker σ L b z⟩) (by
    constructor
    · intro z w he
      exact sourceRowMarkerAt_injective σ L b (congrArg Subtype.val he)
    · intro x
      obtain ⟨z,hz⟩ := sourceRowCopyAt_exists_marker σ L b x.val x.property
      exact ⟨z,Subtype.ext hz⟩)

@[simp] theorem sourceRowMarkerFiberEquiv_val (σ : B→ FramedShape) (L : B⊕B→ℕ) (b : B)
    (z : SourceRowMarker (σ b) (L (.inr b))) :
    (sourceRowMarkerFiberEquiv σ L b z).val=sourceRowMarkerAt σ L b z := rfl

@[simp] theorem sourceRowMarkerFiberEquiv_symm_val (σ : B→ FramedShape) (L : B⊕B→ℕ) (b : B)
    (x : {x : MultiWalkSource.Row (SourceRows σ) (B⊕B) L // sourceRowCopyAt σ L x=some b}) :
    sourceRowMarkerAt σ L b ((sourceRowMarkerFiberEquiv σ L b).symm x)=x.val :=
  congrArg Subtype.val ((sourceRowMarkerFiberEquiv σ L b).apply_symm_apply x)

noncomputable def sourceCircleMarkerFiberEquiv (σ : B→ FramedShape) (L : B⊕B→ℕ) (b : B) :
    SourceCircleMarker (σ b) (L (.inr b)) ≃
      {x : CircleAt σ L // sourceCircleCopyAt σ L x=some b} :=
  Equiv.ofBijective (fun z => ⟨sourceCircleMarkerAt σ L b z,sourceCircleCopyAt_marker σ L b z⟩) (by
    constructor
    · intro z w he
      exact sourceCircleMarkerAt_injective σ L b (congrArg Subtype.val he)
    · intro x
      obtain ⟨z,hz⟩ := sourceCircleCopyAt_exists_marker σ L b x.val x.property
      exact ⟨z,Subtype.ext hz⟩)

@[simp] theorem sourceCircleMarkerFiberEquiv_val (σ : B→ FramedShape) (L : B⊕B→ℕ) (b : B)
    (z : SourceCircleMarker (σ b) (L (.inr b))) :
    (sourceCircleMarkerFiberEquiv σ L b z).val=sourceCircleMarkerAt σ L b z := rfl

@[simp] theorem sourceCircleMarkerFiberEquiv_symm_val (σ : B→ FramedShape) (L : B⊕B→ℕ) (b : B)
    (x : {x : CircleAt σ L // sourceCircleCopyAt σ L x=some b}) :
    sourceCircleMarkerAt σ L b ((sourceCircleMarkerFiberEquiv σ L b).symm x)=x.val :=
  congrArg Subtype.val ((sourceCircleMarkerFiberEquiv σ L b).apply_symm_apply x)

end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end

/-! ## `marker_pair_fibers` -/

section

/-! Original ordered source-pair multiplicities are carried by actual
marker indices. Replacing markers by their literal physical source-copy
fibers is an index bijection before endpoints are mapped to classes. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite FiniteCollision
variable {B : Type} [Fintype B]

private noncomputable def sourceFiberDistinctPairEquiv {A C : Type*} (E : A≃C) :
    {p : A×A //p.1≠p.2} ≃ {p : C×C //p.1≠p.2} where
  toFun p := ⟨(E p.val.1,E p.val.2),fun h=>p.property (E.injective h)⟩
  invFun p := ⟨(E.symm p.val.1,E.symm p.val.2),fun h=>p.property (E.symm.injective h)⟩
  left_inv p := Subtype.ext (Prod.ext (E.symm_apply_apply p.val.1) (E.symm_apply_apply p.val.2))
  right_inv p := Subtype.ext (Prod.ext (E.apply_symm_apply p.val.1) (E.apply_symm_apply p.val.2))

abbrev SourceRowPairFiberIndex (σ : B→ FramedShape) (L : B⊕B→ℕ) :=
  Σb : B,{p :
    {x : MultiWalkSource.Row (SourceRows σ) (B⊕B) L //sourceRowCopyAt σ L x=some b}×
    {x : MultiWalkSource.Row (SourceRows σ) (B⊕B) L //sourceRowCopyAt σ L x=some b} //p.1≠p.2}

abbrev SourceCirclePairFiberIndex (σ : B→ FramedShape) (L : B⊕B→ℕ) :=
  Σb : B,{p :
    {x : CircleAt σ L //sourceCircleCopyAt σ L x=some b}×
    {x : CircleAt σ L //sourceCircleCopyAt σ L x=some b} //p.1≠p.2}

noncomputable def sourceRowPairFiberEquiv (σ : B→ FramedShape) (L : B⊕B→ℕ) :
    SourceRowPairIndexAt σ L ≃ SourceRowPairFiberIndex σ L :=
  Equiv.sigmaCongrRight (fun b=>sourceFiberDistinctPairEquiv (sourceRowMarkerFiberEquiv σ L b))

noncomputable def sourceCirclePairFiberEquiv (σ : B→ FramedShape) (L : B⊕B→ℕ) :
    SourceCirclePairIndexAt σ L ≃ SourceCirclePairFiberIndex σ L :=
  Equiv.sigmaCongrRight (fun b=>sourceFiberDistinctPairEquiv (sourceCircleMarkerFiberEquiv σ L b))

def sourceRowPairFiberEnds (σ : B→ FramedShape) (L : B⊕B→ℕ)
    (p : SourceRowPairFiberIndex σ L) :
    MultiWalkSource.Row (SourceRows σ) (B⊕B) L×MultiWalkSource.Row (SourceRows σ) (B⊕B) L :=
  (p.2.val.1.val,p.2.val.2.val)

def sourceCirclePairFiberEnds (σ : B→ FramedShape) (L : B⊕B→ℕ)
    (p : SourceCirclePairFiberIndex σ L) : CircleAt σ L×CircleAt σ L :=
  (p.2.val.1.val,p.2.val.2.val)

omit [Fintype B] in
@[simp] theorem sourceRowPairFiberEquiv_copy (σ : B→ FramedShape) (L : B⊕B→ℕ)
    (p : SourceRowPairIndexAt σ L) : (sourceRowPairFiberEquiv σ L p).1=p.1 := rfl

omit [Fintype B] in
@[simp] theorem sourceCirclePairFiberEquiv_copy (σ : B→ FramedShape) (L : B⊕B→ℕ)
    (p : SourceCirclePairIndexAt σ L) : (sourceCirclePairFiberEquiv σ L p).1=p.1 := rfl

omit [Fintype B] in
@[simp] theorem sourceRowPairFiberEquiv_ends (σ : B→ FramedShape) (L : B⊕B→ℕ)
    (p : SourceRowPairIndexAt σ L) :
    sourceRowPairFiberEnds σ L (sourceRowPairFiberEquiv σ L p)=sourceRowPairEndsAt σ L p := rfl

omit [Fintype B] in
@[simp] theorem sourceCirclePairFiberEquiv_ends (σ : B→ FramedShape) (L : B⊕B→ℕ)
    (p : SourceCirclePairIndexAt σ L) :
    sourceCirclePairFiberEnds σ L (sourceCirclePairFiberEquiv σ L p)=sourceCirclePairEndsAt σ L p := rfl

private theorem sourcePair_indexedEdges_perm {A C V : Type*} [Fintype A] [Fintype C]
    (E : A≃C) (f : A→ V×V) (g : C→ V×V) (h : ∀a,g (E a)=f a) :
    (indexedEdges f).Perm (indexedEdges g) := by
  let xs := List.ofFn (Fintype.equivFin A).symm
  let ys := List.ofFn (Fintype.equivFin C).symm
  have hx : xs.Nodup := List.nodup_ofFn.mpr (Fintype.equivFin A).symm.injective
  have hy : ys.Nodup := List.nodup_ofFn.mpr (Fintype.equivFin C).symm.injective
  have hxmem (a : A) : a∈xs :=
    List.mem_ofFn.mpr ⟨(Fintype.equivFin A) a,(Fintype.equivFin A).symm_apply_apply a⟩
  have hymem (c : C) : c∈ys :=
    List.mem_ofFn.mpr ⟨(Fintype.equivFin C) c,(Fintype.equivFin C).symm_apply_apply c⟩
  have hp : (xs.map E).Perm ys := by
    apply (List.perm_ext_iff_of_nodup (hx.map E.injective) hy).mpr
    intro c
    constructor
    · intro _
      exact hymem c
    · intro _
      exact List.mem_map.mpr ⟨E.symm c,hxmem _,E.apply_symm_apply c⟩
  have hm := hp.map g
  simpa only [xs,ys,List.map_ofFn,Function.comp_def,h,indexedEdges] using hm

/-- This is a permutation of the complete indexed lists, including all
cross-copy endpoint multiplicities. It asserts no Code permutation. -/
theorem sourceRowForbiddenAt_perm_physicalFibers (σ : B→ FramedShape) (L : B⊕B→ℕ) :
    (sourceRowForbiddenAt σ L).Perm (indexedEdges (sourceRowPairFiberEnds σ L)) :=
  sourcePair_indexedEdges_perm (sourceRowPairFiberEquiv σ L)
    (sourceRowPairEndsAt σ L) (sourceRowPairFiberEnds σ L) (sourceRowPairFiberEquiv_ends σ L)

theorem sourceCircleForbiddenAt_perm_physicalFibers (σ : B→ FramedShape) (L : B⊕B→ℕ) :
    (sourceCircleForbiddenAt σ L).Perm (indexedEdges (sourceCirclePairFiberEnds σ L)) :=
  sourcePair_indexedEdges_perm (sourceCirclePairFiberEquiv σ L)
    (sourceCirclePairEndsAt σ L) (sourceCirclePairFiberEnds σ L) (sourceCirclePairFiberEquiv_ends σ L)

end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end
