import graph.offdiag.schur.inactive
import graph.offdiag.schur.source.boundary_angular_pair
import graph.offdiag.schur.mixed.copy_connectivity

/-! An actual singleton free circle outside large PT forces the full
literal one-edge loop, on BOTH coordinates. Consequently every singleton
free circle on a nonloop edge supplies a distinct genuine large-PT slot.
No absence-of-singletons conclusion is inferred from pendant pruning. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport MatchingEdges MatchingFiber
variable {I : Type} [Fintype I]

 omit [Fintype I] in
 theorem sourceAngularMatching_gram_flip (τ : I → FramedShape) (l : I → ℕ)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (b : I) (e : Fin (l b)) (u r : Fin 2) :
    (sourceAngularMatching τ l hshape).val (gramCircleSlot τ l (fun _ => 0) b e u r)=
      gramCircleSlot τ l (fun _ => 0) b e u.rev r:=by
  fin_cases r
  · exact (congrArg (sourceAngularMatching τ l hshape).val
        (gramCircleSlot_left_endpoint_chart τ l hshape b e u)).trans
      ((sourceAngularMatching_walk_rev τ l hshape b e.castSucc 1 u).trans
        (gramCircleSlot_left_endpoint_chart τ l hshape b e u.rev).symm)
  · have hchart (v : Fin 2) : gramCircleSlot τ l (fun _ => 0) b e v 1=
        rowEndpointSlot τ l hshape (Sum.inr ⟨b,e.succ⟩) 0 v:=by
      change gramCircleSlot τ l (fun _ => 0) b e v 1=
        freeRowSlot τ l (fun _ => 0) b e (finProdFinEquiv ((0 : Fin 2),v))
      fin_cases v <;> rfl
    exact (congrArg (sourceAngularMatching τ l hshape).val (hchart u)).trans
      ((sourceAngularMatching_walk_rev τ l hshape b e.succ 0 u).trans (hchart u.rev).symm)

 omit [Fintype I] in
 theorem mixedAngularMatching_gram_flip (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (b : I) (e : Fin (l b)) (u r : Fin 2) :
    (mixedAngularMatching τ l s hshape).val (gramCircleSlot τ l s b e u r)=
      gramCircleSlot τ l s b e u.rev r:=by
  change mixedAngularMate τ l s hshape (gramCircleSlot τ l s b e u r)=_
  apply activeSlotInclusion_injective τ l s
  rw [activeSlotInclusion_mixedAngularMate]
  change (sourceAngularMatching τ l hshape).val (gramCircleSlot τ l (fun _ => 0) b e u r)=
    gramCircleSlot τ l (fun _ => 0) b e u.rev r
  exact sourceAngularMatching_gram_flip τ l hshape b e u r

def GramCircleSingleton (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (P : RawPairing τ l s) (b : I) (e : Fin (l b)) (u : Fin 2) : Prop:=
  ∀ c : Circle τ l,(circleSetoid τ l s P).r c (Sum.inr (Sum.inl ⟨b,(e,u)⟩)) →
    c=Sum.inr (Sum.inl ⟨b,(e,u)⟩)

omit [Fintype I] in
def GramInternalLoop (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (P : RawPairing τ l s) (b : I) (e : Fin (l b)) : Prop:=
  ∀ u r : Fin 2,P.val (gramCircleSlot τ l s b e u r)=gramCircleSlot τ l s b e u r.rev

 omit [Fintype I] in
 theorem singleton_gram_circle_left_mate (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (P : RawPairing τ l s) (b : I) (e : Fin (l b)) (u : Fin 2)
    (hc : GramCircleSingleton τ l s P b e u) :
    P.val (gramCircleSlot τ l s b e u 0)=gramCircleSlot τ l s b e u 1:=by
  let z:=gramCircleSlot τ l s b e u 0
  have hp : factorCircle τ l (P.val z).1=Sum.inr (Sum.inl ⟨b,(e,u)⟩):=by
    apply hc
    simpa only [z,gramCircleSlot_circle] using circleSetoid_mate τ l s P z
  obtain ⟨r,hr⟩:=gramCircleSlot_covers τ l s b e u (P.val z) hp
  fin_cases r
  · have hself : P.val z=z:=hr.symm
    exact False.elim (P.property.2 z (congrArg Sigma.fst hself))
  · exact hr.symm

 theorem normal_singleton_gram_circle_forces_internal_loop (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (hshape : ∀ b,ProperHorizontalShape (τ b)) (P : RawPairing τ l s)
    (hPT : ∀ z,(rawSlotMatching τ l s P).val z≠(mixedAngularMatching τ l s hshape).val z)
    (b : I) (e : Fin (l b)) (u : Fin 2) (hc : GramCircleSingleton τ l s P b e u)
    (hn : gramCircleSlot τ l s b e u 0∉largePairSlots (rawSlotMatching τ l s P)
      (mixedAngularMatching τ l s hshape)) : GramInternalLoop τ l s P b e:=by
  have hbase:=singleton_gram_circle_left_mate τ l s P b e u hc
  have hcomm:=pairMatchings_commute_of_not_mem_largePairSlots
    (rawSlotMatching τ l s P) (mixedAngularMatching τ l s hshape) hPT
    (gramCircleSlot τ l s b e u 0) hn
  change P.val ((mixedAngularMatching τ l s hshape).val (gramCircleSlot τ l s b e u 0))=
    (mixedAngularMatching τ l s hshape).val (P.val (gramCircleSlot τ l s b e u 0)) at hcomm
  rw [mixedAngularMatching_gram_flip,hbase,mixedAngularMatching_gram_flip] at hcomm
  have hleft (v : Fin 2) : P.val (gramCircleSlot τ l s b e v 0)=gramCircleSlot τ l s b e v 1:=by
    fin_cases u <;> fin_cases v <;> first | exact hbase | exact hcomm
  intro v r
  fin_cases r
  · exact hleft v
  · have hh:=congrArg P.val (hleft v)
    rw [P.property.1] at hh
    exact hh.symm

 theorem singleton_nonloop_gram_circle_has_largePairSlot (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (hshape : ∀ b,ProperHorizontalShape (τ b)) (P : RawPairing τ l s)
    (hPT : ∀ z,(rawSlotMatching τ l s P).val z≠(mixedAngularMatching τ l s hshape).val z)
    (b : I) (e : Fin (l b)) (u : Fin 2) (hc : GramCircleSingleton τ l s P b e u)
    (hloop : ¬GramInternalLoop τ l s P b e) :
    gramCircleSlot τ l s b e u 0∈largePairSlots (rawSlotMatching τ l s P)
      (mixedAngularMatching τ l s hshape):=by
  by_contra hn
  exact hloop (normal_singleton_gram_circle_forces_internal_loop τ l s hshape P hPT b e u hc hn)

 theorem singleton_nonloop_gram_circles_card_le_largePairSlots (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (hshape : ∀ b,ProperHorizontalShape (τ b)) (P : RawPairing τ l s)
    (hPT : ∀ z,(rawSlotMatching τ l s P).val z≠(mixedAngularMatching τ l s hshape).val z) :
    Nat.card {a : VerticalRootPairGramWick.GramCircles l //GramCircleSingleton τ l s P a.1 a.2.1 a.2.2 ∧
      ¬GramInternalLoop τ l s P a.1 a.2.1}≤
      (largePairSlots (rawSlotMatching τ l s P) (mixedAngularMatching τ l s hshape)).card:=by
  let enc : {a : VerticalRootPairGramWick.GramCircles l //GramCircleSingleton τ l s P a.1 a.2.1 a.2.2 ∧
      ¬GramInternalLoop τ l s P a.1 a.2.1} →
      {z : GlobalSlots (sectorDegree τ l s) //z∈largePairSlots (rawSlotMatching τ l s P)
        (mixedAngularMatching τ l s hshape)}:=fun a =>
    ⟨gramCircleSlot τ l s a.val.1 a.val.2.1 a.val.2.2 0,
      singleton_nonloop_gram_circle_has_largePairSlot τ l s hshape P hPT
        a.val.1 a.val.2.1 a.val.2.2 a.property.1 a.property.2⟩
  have hi : Function.Injective enc:=by
    intro a b he
    apply Subtype.ext
    have hh:=congrArg (fun z : {z : GlobalSlots (sectorDegree τ l s) //
        z∈largePairSlots (rawSlotMatching τ l s P) (mixedAngularMatching τ l s hshape)} =>
      factorCircle τ l z.val.1) he
    simp only [enc,gramCircleSlot_circle] at hh
    exact Sum.inl.inj (Sum.inr.inj hh)
  have hc:=Nat.card_le_card_of_injective enc hi
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using hc

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
