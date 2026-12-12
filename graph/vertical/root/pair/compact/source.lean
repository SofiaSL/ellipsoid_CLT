import graph.vertical.root.pair.clean.compact_port_transport
import graph.finite.collision.terminal_kernel_order

/-!
# Source

This module collects the following parts, each in its own section:

- `source_forbidden_pairs`: Convenient ordered lists for the SAME original source injections. Their equality with original complete collision sums is numerical, not a claim about a permutation of individual collision codes.
- `source_signed_values`: COMPLETE original signed collision sums equal the convenient compact source-list sums for arbitrary signed kernels. The original shared numerical maps are pulled through the actual quotient charts. No
-/

/-! ## `source_forbidden_pairs` -/

section

/-! Convenient ordered lists for the SAME original source injections.
Their equality with original complete collision sums is numerical, not
a claim about a permutation of individual collision codes. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite CompressedLiftGram FiniteCollision HorizontalSpaceSupport
variable {B Z : Type} [Fintype B]

abbrev SourceRowPairIndexAt (σ : B→ FramedShape) (L : B⊕B→ℕ):=
  Σa : B,{z : SourceRowMarker (σ a) (L (.inr a))×SourceRowMarker (σ a) (L (.inr a)) //z.1≠z.2}
abbrev SourceCirclePairIndexAt (σ : B→ FramedShape) (L : B⊕B→ℕ):=
  Σa : B,{z : SourceCircleMarker (σ a) (L (.inr a))×SourceCircleMarker (σ a) (L (.inr a)) //z.1≠z.2}

def sourceRowPairEndsAt (σ : B→ FramedShape) (L : B⊕B→ℕ) (z : SourceRowPairIndexAt σ L) :
    MultiWalkSource.Row (SourceRows σ) (B⊕B) L×MultiWalkSource.Row (SourceRows σ) (B⊕B) L:=
  (sourceRowMarkerAt σ L z.1 z.2.val.1,sourceRowMarkerAt σ L z.1 z.2.val.2)
def sourceCirclePairEndsAt (σ : B→ FramedShape) (L : B⊕B→ℕ) (z : SourceCirclePairIndexAt σ L) :
    CircleAt σ L×CircleAt σ L:=
  (sourceCircleMarkerAt σ L z.1 z.2.val.1,sourceCircleMarkerAt σ L z.1 z.2.val.2)

noncomputable abbrev sourceRowForbiddenAt (σ : B→ FramedShape) (L : B⊕B→ℕ):=
  indexedEdges (sourceRowPairEndsAt σ L)
noncomputable abbrev sourceCircleForbiddenAt (σ : B→ FramedShape) (L : B⊕B→ℕ):=
  indexedEdges (sourceCirclePairEndsAt σ L)

theorem sourceRowForbiddenAt_avoids_iff (σ : B→ FramedShape) (κ : B→ Fin 3)
    (L : B⊕B→ℕ) (P : MultiWalkSource.RawPairing (retainedDegree σ κ) L)
    (f : Quotient (MultiWalkSource.rowSetoid (retainedDegree σ κ) (retainedAttachment σ) L P)→ Z) :
    Avoids (MultiWalkSource.rowSetoid (retainedDegree σ κ) (retainedAttachment σ) L P)
      (sourceRowForbiddenAt σ L) f↔SourceRowLabelsInjectiveAt σ κ L P f:=by
  rw [avoids_indexedEdges_iff]
  constructor
  · intro h a z w he
    by_contra hn
    exact h ⟨a,⟨(z,w),hn⟩⟩ he
  · intro h z he
    exact z.2.property (h z.1 he)

theorem sourceCircleForbiddenAt_avoids_iff (σ : B→ FramedShape) (κ : B→ Fin 3)
    (L : B⊕B→ℕ) (next : B→ B) (P : MultiWalkSource.RawPairing (retainedDegree σ κ) L)
    (f : Quotient (circleSetoidAt σ κ L next P)→ Z) :
    Avoids (circleSetoidAt σ κ L next P) (sourceCircleForbiddenAt σ L) f↔
      SourceCircleLabelsInjectiveAt σ κ L next P f:=by
  rw [avoids_indexedEdges_iff]
  constructor
  · intro h a z w he
    by_contra hn
    exact h ⟨a,⟨(z,w),hn⟩⟩ he
  · intro h z he
    exact z.2.property (h z.1 he)

private theorem numerical_injective_precomp {A A' V : Type*} (E : A≃A') (f : A'→ V) :
    Function.Injective (fun a=>f (E a))↔Function.Injective f:=by
  constructor
  · intro h a b hab
    obtain ⟨x,rfl⟩:=E.surjective a
    obtain ⟨y,rfl⟩:=E.surjective b
    exact congrArg E (h hab)
  · intro h x y he
    exact E.injective (h he)

section Original
variable (σ : B→ FramedShape) (r : B→ℕ) (κ : B→ Fin 3) (l : B→ℕ)
  (hσ : ∀b,ProperHorizontalShape (σ b)) (next : B→ B)
  (P : MultiWalkSource.RawPairing (retainedDegree σ κ) (walkLength r l))
local notation "Q"=>rawPairingEquiv σ r κ l hσ P
local notation "ER"=>protectedRowQuotientEquiv σ r κ l hσ P
local notation "EC"=>circleAtActualQuotientEquiv σ r κ l hσ next P

theorem sourceRowForbiddenAt_original_iff (f : Quotient (generatedRowSetoid (stemFamily σ r) κ l Q)→ Z) :
    Avoids (MultiWalkSource.rowSetoid (retainedDegree σ κ) (retainedAttachment σ) (walkLength r l) P)
      (sourceRowForbiddenAt σ (walkLength r l)) (fun q=>f (ER q))↔
      Avoids (generatedRowSetoid (stemFamily σ r) κ l Q)
        (SourceCollision.rowForbiddenPairs (stemFamily σ r) l) f:=by
  rw [sourceRowForbiddenAt_avoids_iff,SourceCollision.rowForbiddenPairs_avoids_iff]
  change (∀a,Function.Injective (fun z=>f (ER (Quotient.mk _ (sourceRowMarkerAt σ (walkLength r l) a z)))))↔_
  apply forall_congr'
  intro a
  change Function.Injective (fun z : SourceRowMarker (σ a) (r a)=>
    f (ER (Quotient.mk _ (sourceRowMarkerAt σ (walkLength r l) a z))))↔_
  have he : (fun z : SourceRowMarker (σ a) (r a)=>f (ER (Quotient.mk _ (sourceRowMarkerAt σ (walkLength r l) a z))))=
      (fun z : SourceRowMarker (σ a) (r a)=>f (generatedSourceRowClass (stemFamily σ r) κ l Q a (sourceRowIndexEquiv (σ a) (r a) z))):=by
    funext z
    rw [sourceRowMarkerAt_walkLength,sourceRowMarker_class]
  rw [he]
  exact numerical_injective_precomp (sourceRowIndexEquiv (σ a) (r a))
    (fun x=>f (generatedSourceRowClass (stemFamily σ r) κ l Q a x))

theorem sourceCircleForbiddenAt_original_iff (f : Quotient (generatedCircleSetoid (stemFamily σ r) κ l next Q)→ Z) :
    Avoids (circleSetoidAt σ κ (walkLength r l) next P)
      (sourceCircleForbiddenAt σ (walkLength r l)) (fun q=>f (EC q))↔
      Avoids (generatedCircleSetoid (stemFamily σ r) κ l next Q)
        (SourceCollision.circleForbiddenPairs (stemFamily σ r) l) f:=by
  rw [sourceCircleForbiddenAt_avoids_iff,SourceCollision.circleForbiddenPairs_avoids_iff]
  change (∀a,Function.Injective (fun z=>f (EC (Quotient.mk _ (sourceCircleMarkerAt σ (walkLength r l) a z)))))↔_
  apply forall_congr'
  intro a
  change Function.Injective (fun z : SourceCircleMarker (σ a) (r a)=>
    f (EC (Quotient.mk _ (sourceCircleMarkerAt σ (walkLength r l) a z))))↔_
  have he : (fun z : SourceCircleMarker (σ a) (r a)=>f (EC (Quotient.mk _ (sourceCircleMarkerAt σ (walkLength r l) a z))))=
      (fun z : SourceCircleMarker (σ a) (r a)=>f (generatedSourceCircleClass (stemFamily σ r) κ l next Q a (sourceCircleSplitEquiv (σ a) (r a) z))):=by
    funext z
    rw [sourceCircleMarkerAt_class]
  rw [he]
  exact numerical_injective_precomp (sourceCircleSplitEquiv (σ a) (r a))
    (fun x=>f (generatedSourceCircleClass (stemFamily σ r) κ l next Q a x))

end Original
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end

/-! ## `source_signed_values` -/

section

/-! COMPLETE original signed collision sums equal the convenient
compact source-list sums for arbitrary signed kernels. The original
shared numerical maps are pulled through the actual quotient charts.
No individual-code permutation or rank statement is used. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite FiniteCollision HorizontalSpaceSupport
variable {B Z : Type} [Fintype B] [Fintype Z]
variable (σ : B→ FramedShape) (r : B→ℕ) (κ : B→ Fin 3) (l : B→ℕ)
  (hσ : ∀b,ProperHorizontalShape (σ b)) (next : B→ B)
  (P : MultiWalkSource.RawPairing (retainedDegree σ κ) (walkLength r l))
local notation "Q"=>rawPairingEquiv σ r κ l hσ P
local notation "ER"=>protectedRowQuotientEquiv σ r κ l hσ P
local notation "EC"=>circleAtActualQuotientEquiv σ r κ l hσ next P

theorem sourceRowForbiddenAt_complete_signed_eq_original
    (F : (Quotient (generatedRowSetoid (stemFamily σ r) κ l Q)→ Z)→ℝ) :
    (∑c : Code _ (MultiWalkSource.rowSetoid (retainedDegree σ κ) (retainedAttachment σ) (walkLength r l) P)
      (sourceRowForbiddenAt σ (walkLength r l)),signedTerm (fun f=>F (f∘(ER).symm)) c)=
      ∑c : SourceCollision.RowCodes (stemFamily σ r) κ l Q,signedTerm F c:=by
  exact sum_signedTerm_pullback_of_avoids_iff ER
    (sourceRowForbiddenAt σ (walkLength r l))
    (SourceCollision.rowForbiddenPairs (stemFamily σ r) l)
    (sourceRowForbiddenAt_original_iff σ r κ l hσ P) F

theorem sourceCircleForbiddenAt_complete_signed_eq_original
    (F : (Quotient (generatedCircleSetoid (stemFamily σ r) κ l next Q)→ Z)→ℝ) :
    (∑c : Code _ (circleSetoidAt σ κ (walkLength r l) next P)
      (sourceCircleForbiddenAt σ (walkLength r l)),signedTerm (fun f=>F (f∘(EC).symm)) c)=
      ∑c : SourceCollision.CircleCodes (stemFamily σ r) κ l next Q,signedTerm F c:=by
  exact sum_signedTerm_pullback_of_avoids_iff EC
    (sourceCircleForbiddenAt σ (walkLength r l))
    (SourceCollision.circleForbiddenPairs (stemFamily σ r) l)
    (sourceCircleForbiddenAt_original_iff σ r κ l hσ next P) F

end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end
