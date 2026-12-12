import graph.matching.fiber_uncut_row_label
import graph.vertical.root.pair.gram.generated_kernels
import graph.vertical.root.pair.normal.boundary_partners
import graph.vertical.root.pair.closed
import graph.vertical.root.pair.free.loop_identification
import graph.vertical.initial.source.row_pruning

/-!
# Circle connectivity

This module collects the following parts, each in its own section:

- `join_quotient`: The actual whole-row join on unchanged root-pair slots has exactly the original generated row quotient. No numerical-label or topology identification is used.
- `circle_connectivity`: Genuine source incidence paths and the literal free walk connect all original slots of each copy after physical rows and circles are joined.
-/

/-! ## `join_quotient` -/

section

/-! The actual whole-row join on unchanged root-pair slots has exactly
the original generated row quotient. No numerical-label or topology
identification is used. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite HorizontalSpaceSupport MatchingFiber MatchingEdges FiniteIncidence
variable {B : Type} [Fintype B]

 omit [Fintype B] in
 theorem physicalRow_has_original_slot (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (r : PhysicalRow τ l) :
    ∃z : GlobalSlots (productDegree τ k l),factorRow τ l z.1=r:=by
  cases r with
  | inl r=>
    rcases r with ⟨b,q⟩
    have hn : Nonempty (SourceRowSlots (τ b) q):=by
      apply Fintype.card_pos_iff.mp
      simp only [SourceRowSlots,Fintype.card_sigma,Fintype.card_fin]
      change 0<∑c : Fin ((τ b).interior+2),(τ b).edge q c
      have hh:=degreeFourRows_of_horizontalShape (hshape b) q q.isLt
      change (∑c : Fin ((τ b).interior+2),(τ b).edge q c)=4 at hh
      omega
    obtain ⟨u⟩:=hn
    exact ⟨sourceSlot τ k l b q u,rfl⟩
  | inr r=>
    rcases r with ⟨b,q⟩
    by_cases hq : q.val< l b
    · let e : Fin (l b):=⟨q.val,hq⟩
      refine ⟨freeOutgoingSlot τ k l b e 0,?_⟩
      rw [freeOutgoingSlot_row τ k l b e 0]
      exact congrArg (fun t : Fin (l b+1)=>(Sum.inr (⟨b,t⟩ : WalkRows l) : PhysicalRow τ l)) (Fin.ext rfl)
    · have he : q=Fin.last (l b):=Fin.ext (by change q.val=l b;have hh:=q.isLt;omega)
      exact ⟨NormalMarkedGram.boundaryRootSlot τ k l b 0,by rw [he];exact NormalMarkedGram.boundaryRootSlot_row τ k l b 0⟩

 omit [Fintype B] in
 theorem factorRow_surjective (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) :
    Function.Surjective (fun z : GlobalSlots (productDegree τ k l)=>factorRow τ l z.1):=
  physicalRow_has_original_slot τ k l hshape

 omit [Fintype B] in
 theorem rawSlotMatching_row_imageSetoid (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (P : RawPairing τ k l) :
    imageSetoid (rawSlotMatching τ k l P)
      (fun z : GlobalSlots (productDegree τ k l)=>factorRow τ l z.1)=generatedRowSetoid τ k l P:=by
  apply le_antisymm
  · apply Setoid.eqvGen_le
    intro a b h
    cases h with
    | edge z=>exact generatedRowSetoid_mate τ k l P z
  · apply Setoid.eqvGen_le
    intro a b h
    cases h with
    | mate z=>exact Relation.EqvGen.rel _ _ (EdgeStep.edge z)

 theorem actual_row_join_card (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ k l)
    (T : ThreeMatching.Matching (GlobalSlots (productDegree τ k l)))
    (hT : ∀z,factorRow τ l (T.val z).1=factorRow τ l z.1) :
    Nat.card (Quotient ((pairSetoid (rawSlotMatching τ k l P) T) ⊔
      Setoid.ker (fun z : GlobalSlots (productDegree τ k l)=>factorRow τ l z.1)))=
        generatedRowCount τ k l P:=by
  have h:=rowFiberQuotient_card (rawSlotMatching τ k l P) T
    (fun z : GlobalSlots (productDegree τ k l)=>factorRow τ l z.1)
    (factorRow_surjective τ k l hshape) hT
  rw [rawSlotMatching_row_imageSetoid] at h
  exact h

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `circle_connectivity` -/

section

/-! Genuine source incidence paths and the literal free walk connect all
original slots of each copy after physical rows and circles are joined. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite HorizontalSpaceSupport InitialRootedWick MatchingFiber
variable {B : Type} [Fintype B]
namespace RowCircleConnectivity
section Local
variable (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
  (hshape : ∀b,ProperHorizontalShape (τ b))
  (K : Setoid (GlobalSlots (productDegree τ k l)))
  (hR : Setoid.ker (fun z : GlobalSlots (productDegree τ k l)=>factorRow τ l z.1)≤ K)
  (hC : Setoid.ker (closedSlotCircle τ k l)≤ K)

noncomputable def rowClass (r : PhysicalRow τ l) : Quotient K:=
  Quotient.mk _ (rowFiberSection (fun z : GlobalSlots (productDegree τ k l)=>factorRow τ l z.1)
    (factorRow_surjective τ k l hshape) r)

include hR in
 omit [Fintype B] in
 theorem rowClass_slot (z : GlobalSlots (productDegree τ k l)) :
    rowClass τ k l hshape K (factorRow τ l z.1)=Quotient.mk K z:=by
  apply Quotient.sound
  exact hR (rowFiberSection_spec _ (factorRow_surjective τ k l hshape) _)

omit [Fintype B] in
noncomputable def sourceCircleRow (b : B) (c : Fin ((τ b).interior+2)) : Fin (τ b).squares:=
  Classical.choose (source_circle_has_positive_incidence (hshape b) c)

 omit [Fintype B] in
 theorem sourceCircleRow_positive (b : B) (c : Fin ((τ b).interior+2)) :
    0<(τ b).edge (sourceCircleRow τ hshape b c) c:=
  Classical.choose_spec (source_circle_has_positive_incidence (hshape b) c)

noncomputable def sourceCircleSlot (b : B) (c : Fin ((τ b).interior+2)) :
    GlobalSlots (productDegree τ k l):=
  sourceSlot τ k l b (sourceCircleRow τ hshape b c)
    ⟨c,⟨0,sourceCircleRow_positive τ hshape b c⟩⟩

noncomputable def sourceVertexClass (b : B) : (τ b).toShape.Vertex→ Quotient K
  | .inl q=>rowClass τ k l hshape K (.inl ⟨b,q⟩)
  | .inr c=>Quotient.mk K (sourceCircleSlot τ k l hshape b c)

include hR hC in
 omit [Fintype B] in
 theorem sourceVertexClass_incident (b : B) (q : Fin (τ b).squares)
    (c : Fin ((τ b).interior+2)) (hc : 0<(τ b).edge q c) :
    sourceVertexClass τ k l hshape K b (.inl q)=sourceVertexClass τ k l hshape K b (.inr c):=by
  let z:=sourceSlot τ k l b q ⟨c,⟨0,hc⟩⟩
  change rowClass τ k l hshape K (.inl ⟨b,q⟩)=Quotient.mk K (sourceCircleSlot τ k l hshape b c)
  exact (rowClass_slot τ k l hshape K hR z).trans (Quotient.sound (hC rfl))

include hR hC in
 omit [Fintype B] in
 theorem sourceVertexClass_adjacent (b : B) (x y : (τ b).toShape.Vertex)
    (hxy : (τ b).toShape.Adjacent x y) :
    sourceVertexClass τ k l hshape K b x=sourceVertexClass τ k l hshape K b y:=by
  cases x with
  | inl q=>cases y with
    | inl r=>exact hxy.elim
    | inr c=>exact sourceVertexClass_incident τ k l hshape K hR hC b q c (Nat.pos_of_ne_zero hxy)
  | inr c=>cases y with
    | inr d=>exact hxy.elim
    | inl q=>exact (sourceVertexClass_incident τ k l hshape K hR hC b q c (Nat.pos_of_ne_zero hxy)).symm

include hR hC in
 omit [Fintype B] in
 theorem sourceVertexClass_constant (b : B) (x y : (τ b).toShape.Vertex) :
    sourceVertexClass τ k l hshape K b x=sourceVertexClass τ k l hshape K b y:=by
  have hr (z : (τ b).toShape.Vertex)
      (hz : Relation.ReflTransGen (τ b).toShape.Adjacent (.inr (τ b).toShape.left) z) :
      sourceVertexClass τ k l hshape K b (.inr (τ b).toShape.left)=
        sourceVertexClass τ k l hshape K b z:=by
    induction hz with
    | refl=>rfl
    | tail _ h ih=>exact ih.trans (sourceVertexClass_adjacent τ k l hshape K hR hC b _ _ h)
  exact (hr x (horizontal_source_connected (hshape b) x)).symm.trans
    (hr y (horizontal_source_connected (hshape b) y))

include hR hC in
 omit [Fintype B] in
 theorem old_rowClass_eq_last (b : B) (q : Fin (τ b).squares) :
    rowClass τ k l hshape K (.inl ⟨b,q⟩)=
      rowClass τ k l hshape K (.inr ⟨b,Fin.last (l b)⟩):=by
  let c:=NormalMarkedGram.boundaryColumn (τ b) 0
  have hs:=sourceVertexClass_constant τ k l hshape K hR hC b (.inl q) (.inr c)
  change rowClass τ k l hshape K (.inl ⟨b,q⟩)=Quotient.mk K (sourceCircleSlot τ k l hshape b c) at hs
  have hc : closedSlotCircle τ k l (sourceCircleSlot τ k l hshape b c)=
      closedSlotCircle τ k l (NormalMarkedGram.boundaryRootSlot τ k l b 0):=rfl
  exact hs.trans ((Quotient.sound (hC hc)).trans (by
    simpa only [NormalMarkedGram.boundaryRootSlot_row] using
      (rowClass_slot τ k l hshape K hR (NormalMarkedGram.boundaryRootSlot τ k l b 0)).symm))

include hR hC in
 omit [Fintype B] in
 theorem walk_rowClass_step (b : B) (e : Fin (l b)) :
    rowClass τ k l hshape K (.inr ⟨b,e.castSucc⟩)=
      rowClass τ k l hshape K (.inr ⟨b,e.succ⟩):=by
  have hc : closedSlotCircle τ k l (freeOutgoingSlot τ k l b e 0)=
      closedSlotCircle τ k l (gramEdgeRightSlot τ k l b e 0):=by
    unfold closedSlotCircle
    rw [freeOutgoingSlot_circle,gramEdgeRightSlot_circle]
  have hleft : rowClass τ k l hshape K (.inr ⟨b,e.castSucc⟩)=
      Quotient.mk K (freeOutgoingSlot τ k l b e 0):=by
    simpa only [freeOutgoingSlot_row] using
      rowClass_slot τ k l hshape K hR (freeOutgoingSlot τ k l b e 0)
  have hright : Quotient.mk K (gramEdgeRightSlot τ k l b e 0)=
      rowClass τ k l hshape K (.inr ⟨b,e.succ⟩):=by
    simpa only [gramEdgeRightSlot_row] using
      (rowClass_slot τ k l hshape K hR (gramEdgeRightSlot τ k l b e 0)).symm
  exact hleft.trans ((Quotient.sound (hC hc)).trans hright)

include hR hC in
 omit [Fintype B] in
 theorem walk_rowClass_eq_zero (b : B) (q : Fin (l b+1)) :
    rowClass τ k l hshape K (.inr ⟨b,q⟩)=rowClass τ k l hshape K (.inr ⟨b,0⟩):=by
  induction q using Fin.induction with
  | zero=>rfl
  | succ q ih=>exact (walk_rowClass_step τ k l hshape K hR hC b q).symm.trans ih

include hR hC in
 omit [Fintype B] in
 theorem rowClass_eq_copy_zero (r : PhysicalRow τ l) :
    rowClass τ k l hshape K r=
      rowClass τ k l hshape K (.inr ⟨physicalRowCopy τ l r,0⟩):=by
  cases r with
  | inl r=>
    exact (old_rowClass_eq_last τ k l hshape K hR hC r.1 r.2).trans
      (walk_rowClass_eq_zero τ k l hshape K hR hC r.1 (Fin.last (l r.1)))
  | inr r=>exact walk_rowClass_eq_zero τ k l hshape K hR hC r.1 r.2

include hshape hR hC in
 omit [Fintype B] in
 theorem original_slot_class_eq_outer (z : GlobalSlots (productDegree τ k l)) :
    Quotient.mk K z=Quotient.mk K (outerSlot τ k l z.1.1 0):=by
  have hr:=rowClass_eq_copy_zero τ k l hshape K hR hC (factorRow τ l z.1)
  rw [physicalRowCopy_factorRow] at hr
  exact (rowClass_slot τ k l hshape K hR z).symm.trans (hr.trans (by
    simpa only [outerSlot_row] using rowClass_slot τ k l hshape K hR (outerSlot τ k l z.1.1 0)))
end Local
end RowCircleConnectivity
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
