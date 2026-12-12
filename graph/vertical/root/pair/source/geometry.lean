import graph.offdiag.schur.source.boundary_angular_pair
import graph.vertical.root.pair.stem.receivers
import graph.vertical.initial.source.row_pruning
import graph.vertical.root.pair.source.circle_degree_two
import graph.vertical.root.pair.exact_cut_mark_ledger

/-!
# Geometry

This module collects the following parts, each in its own section:

- `geometry`: Actual cactus source incidence data, including introduced stems
- `geometry_slots`: Literal source slots from the proved cactus incidence data
-/

/-! ## `geometry` -/

section

/-! # Actual cactus source incidence data, including introduced stems

The original horizontal source and its literal wrapped stems carry the
same proved row, column, parent-pair, and cycle-owner facts.  The stem
constructor uses the actual encoded derivation tree, and does not assert
that a wrapped source is itself a proper horizontal concatenation.
-/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite HorizontalSpaceSupport InitialRootedWick

/-- Low-level incidence and ownership data for an actual source cactus.
No generated-kernel identity, matching count, or deficit bound is a field. -/
structure SourceGeometry (τ : FramedShape) where
  degreeFourRows : τ.DegreeFourRows
  parentPairs : τ.toShape.ParentPairs
  regularColumns : τ.RegularColumns
  cycleOwnership : FramedShape.CycleOwnership τ
  connected : ∀x : τ.toShape.Vertex,
    Relation.ReflTransGen τ.toShape.Adjacent (Sum.inr τ.toShape.left) x

namespace SourceGeometry

/-- Every encoded derivation supplies these facts on its original labels. -/
noncomputable def ofEncoded (t : Quantitative.DerivationTree) : SourceGeometry (Cactus.encode t) where
  degreeFourRows:=Cactus.encode_degreeFourRows t
  parentPairs:=Cactus.encode_parentPairs t
  regularColumns:=Cactus.encode_regularColumns t
  cycleOwnership:=by
    simpa only [SquareTree.encode_expand] using SquareTree.cycleOwnership (SquareTree.expand t)
  connected:=CactusSeparatorProof.encode_connected t

/-- The genuine horizontal source is one instance of the incidence data. -/
noncomputable def ofHorizontal {τ : FramedShape} (hτ : ProperHorizontalShape τ) : SourceGeometry τ where
  degreeFourRows:=degreeFourRows_of_horizontalShape hτ
  parentPairs:=CompressedLiftGram.SchurSourcePhysical.properHorizontalShape_parentPairs hτ
  regularColumns:=horizontal_source_regularColumns hτ
  cycleOwnership:=CompressedLiftGram.SchurSourcePhysical.sourceAngularOwnership hτ
  connected:=horizontal_source_connected hτ

end SourceGeometry

/-- All introduced backbone rows remain literal cactus rows.  Expanding
and recompressing the actual derivation identifies the whole framed graph,
including every row and coordinate address, before constructing its data. -/
noncomputable def stemSourceGeometry {σ : FramedShape} (hσ : ProperHorizontalShape σ)
    (r : ℕ) : SourceGeometry (FramedShape.stem r σ.wrap):=by
  let t:=Classical.choose (horizontal_source_wrap_is_proper hσ)
  have ht : σ.wrap=Cactus.encode t:=(Classical.choose_spec (horizontal_source_wrap_is_proper hσ)).2
  let u:=SquareTree.stem r (SquareTree.expand t)
  have he : Cactus.encode (SquareTree.compress u)=FramedShape.stem r σ.wrap:=by
    exact (SquareTree.encode_compress u).trans
      ((SquareTree.encode_stem r (SquareTree.expand t)).trans
        (congrArg (FramedShape.stem r) ((SquareTree.encode_expand t).trans ht.symm)))
  exact he ▸ SourceGeometry.ofEncoded (SquareTree.compress u)

/-- The actual mixed root-pair stem family obtains its geometry solely
from the original horizontal sources and the requested backbone depths. -/
noncomputable def stemFamilySourceGeometry {B : Type*} [Fintype B]
    (σ : B→ FramedShape) (r : B→ℕ) (hσ : ∀b,ProperHorizontalShape (σ b)) (b : B) :
    SourceGeometry (stemFamily σ r b):=
  stemSourceGeometry (hσ b) (r b)

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `geometry_slots` -/

section

/-! # Literal source slots from the proved cactus incidence data

Parent and descendant pairs, every active circle's two slots, and the
whole Gaussian slot count are derived directly from SourceGeometry.
These facts therefore apply to introduced stems as well as the original
horizontal source, without a proper-horizontal premise on a stem.
-/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite HorizontalSpaceSupport BipartiteShape
namespace SourceGeometry

noncomputable def parentSlotsEquiv {τ : FramedShape} (G : SourceGeometry τ)
    (q : Fin τ.squares) : Fin 2≃τ.toShape.ParentRowSlot q:=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,card_parentRowSlot (G.parentPairs q)])

noncomputable def descendantSlotsEquiv {τ : FramedShape} (G : SourceGeometry τ)
    (q : Fin τ.squares) : Fin 2≃τ.toShape.DescendantRowSlot q:=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,card_descendantRowSlot (G.parentPairs q)]
    exact G.degreeFourRows q q.isLt)

 theorem owner_parent {τ : FramedShape} (G : SourceGeometry τ) (q : Fin τ.squares) :
    ∃p,p≠some q ∧ ∀u : τ.toShape.ParentRowSlot q,G.cycleOwnership.owner u.val.1=p:=by
  obtain ⟨p,hp,hr⟩:=G.cycleOwnership.row q
  refine ⟨p,hp,?_⟩
  intro u
  have hi : τ.toShape.index q u.val.1≠0:=by have h:=u.val.2.isLt;omega
  simpa only [ite_eq_left u.property] using hr u.val.1 hi

 theorem owner_descendant {τ : FramedShape} (G : SourceGeometry τ) (q : Fin τ.squares)
    (u : τ.toShape.DescendantRowSlot q) : G.cycleOwnership.owner u.val.1=some q:=by
  obtain ⟨p,hp,hr⟩:=G.cycleOwnership.row q
  have hi : τ.toShape.index q u.val.1≠0:=by have h:=u.val.2.isLt;omega
  have he:=hr u.val.1 hi
  change G.cycleOwnership.owner u.val.1=(if τ.toShape.ExteriorVertex q (Sum.inr u.val.1) then p else some q) at he
  rw [ite_eq_right u.property] at he
  exact he

 theorem source_circle_has_positive_incidence {τ : FramedShape} (G : SourceGeometry τ)
    (e : Fin (τ.interior+2)) : ∃q : Fin τ.squares,0<τ.edge q e:=by
  have hreg:=G.regularColumns e
  by_contra h
  have hz (q : Fin τ.squares) : τ.edge q e=0:=Nat.eq_zero_of_not_pos (fun hq=>h ⟨q,hq⟩)
  have hc : τ.column e=0:=by
    unfold FramedShape.column
    apply Finset.sum_eq_zero
    intro q _
    simpa [FramedShape.value,q.isLt,e.isLt] using hz q
  rw [hc] at hreg
  split_ifs at hreg
  omega

 theorem protectedCircleSlots_card_old (τ : FramedShape) (k : Fin 3)
    (G : SourceGeometry τ) (e : Fin (τ.interior+2)) :
    Nat.card (ProtectedCircleSlots τ k e.succ.succ)=2:=by
  classical
  rw [protectedCircleSlots_card,Fintype.sum_sum_type]
  have hold : (∑x : Fin τ.squares×Fin (τ.interior+2),
      if protectedSourceCircleIndex τ (Sum.inl x)=e.succ.succ
      then protectedSourceDegree τ k (Sum.inl x) else 0)=∑q : Fin τ.squares,τ.edge q e:=by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro q _
    rw [Finset.sum_eq_single e]
    · simp only [protectedSourceCircleIndex,protectedSourceDegree,ite_true]
    · intro f _ hfe
      have hf : protectedSourceCircleIndex τ (Sum.inl (q,f))≠e.succ.succ:=by
        intro h
        exact hfe (Fin.succ_injective _ (Fin.succ_injective _ h))
      rw [ite_eq_right hf]
    · simp
  rw [hold]
  change (∑q : Fin τ.squares,τ.edge q e)+
    (∑u : Fin 4,if protectedSourcePort τ u=e.succ.succ then
      VerticalRootPairWick.extraDegree k ⟨u.val+2,by have h:=u.isLt;omega⟩ else 0)=2
  rw [protectedSource_extra_circle_degree]
  have hreg:=G.regularColumns e
  have hcol : τ.column e=∑q : Fin τ.squares,τ.edge q e:=by
    unfold FramedShape.column
    apply Finset.sum_congr rfl
    intro q _
    simp only [FramedShape.value,q.isLt,e.isLt,and_self,ite_true]
  have hrows : (∑q : Fin τ.squares,τ.edge q e)=if e.val<2 then 1 else 2:=by
    rw [←hcol]
    simpa only [e.isLt,ite_true] using hreg
  rw [hrows]
  simp only [Fin.val_succ]
  have he0 : ¬e.val+1+1=0:=by omega
  have he1 : ¬e.val+1+1=1:=by omega
  have he2 : (e.val+1+1=2 ∨ e.val+1+1=3)↔e.val<2:=by omega
  simp only [ite_eq_right he0,ite_eq_right he1,he2]
  by_cases he:e.val<2 <;> simp [he]


variable {B : Type} [Fintype B]

 omit [Fintype B] in
 theorem sourceCircleSlots_card_eq_two_or_zero (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (b : B) (c : Fin ((τ b).interior+4)) :
    Nat.card {z : GlobalSlots (productDegree τ k l) //factorCircle τ l z.1=Sum.inl ⟨b,c⟩}=
      if sourceCircleGhost (τ b) (k b) c then 0 else 2:=by
  rw [←Nat.card_congr (protectedCircleSlotsEquiv τ k l b c)]
  by_cases hc:c.val<2
  · exact protectedCircleSlots_card_fresh (τ b) (k b) c hc
  · let e : Fin ((τ b).interior+2):=⟨c.val-2,by have h:=c.isLt;omega⟩
    have he : e.succ.succ=c:=Fin.ext (by dsimp only [e,Fin.val_succ];omega)
    have hg : ¬sourceCircleGhost (τ b) (k b) c:=by
      rintro (⟨_,h⟩|⟨_,h⟩) <;> omega
    rw [ite_eq_right hg,←he]
    exact protectedCircleSlots_card_old (τ b) (k b) (G b) e

 omit [Fintype B] in
 theorem sourceCircleSlots_card_two (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (b : B) (c : Fin ((τ b).interior+4))
    (hactive : ¬sourceCircleGhost (τ b) (k b) c) :
    Nat.card {z : GlobalSlots (productDegree τ k l) //factorCircle τ l z.1=Sum.inl ⟨b,c⟩}=2:=by
  rw [sourceCircleSlots_card_eq_two_or_zero τ k l G b c,ite_eq_right hactive]

 theorem sourceCircle_has_original_slot (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (b : B) (c : Fin ((τ b).interior+4))
    (hactive : ¬sourceCircleGhost (τ b) (k b) c) :
    ∃z : GlobalSlots (productDegree τ k l),factorCircle τ l z.1=Sum.inl ⟨b,c⟩:=by
  have hc:=sourceCircleSlots_card_two τ k l G b c hactive
  have hn : Nonempty {z : GlobalSlots (productDegree τ k l) //factorCircle τ l z.1=Sum.inl ⟨b,c⟩}:=by
    apply Fintype.card_pos_iff.mp
    rw [←Nat.card_eq_fintype_card,hc]
    decide
  let z:=Classical.choice hn
  exact ⟨z.val,z.property⟩

 theorem originalSlot_card_add_ghosts (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) :
    Nat.card (GlobalSlots (productDegree τ k l))+2*Nat.card (SourceGhost τ k)=
      4*generatedClassEdgeCount τ l:=by
  have hrows (b : B) (q : Fin (τ b).squares) :
      (∑c : Fin ((τ b).interior+2),(τ b).edge q c)=4:=
    (G b).degreeFourRows q q.isLt
  rw [originalSlot_card,sourceGhost_card_sum]
  calc
    _=∑b : B,((∑f : VerticalRootPairGramWick.Factor (τ b) (l b),
        VerticalRootPairGramWick.degree (τ b) (k b) (l b) f)+2*VerticalRootPairWick.coefficientPower (k b)):=by
      rw [Finset.sum_add_distrib,Finset.mul_sum]
    _=∑b : B,4*((τ b).squares+2+l b):=by
      apply Finset.sum_congr rfl
      intro b _
      exact VerticalRootPairGramWick.total_degree_with_coefficient (τ b) (hrows b) (k b) (l b)
    _=_:=by rw [←Finset.mul_sum];rfl

end SourceGeometry
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
