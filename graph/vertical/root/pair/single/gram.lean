import graph.vertical.root.pair.angular.gram_slot_transport
import graph.vertical.root.pair.single.edge_mate_exclusion
import graph.vertical.root.pair.free.pruning
import graph.vertical.root.pair.angular.dimension_gap
import graph.two.slot_row_mate_recovery

/-!
# Gram

This module collects the following parts, each in its own section:

- `gram_large_pair_charge`: A residual singleton Gram circle consumes genuine angular excess
- `gram_support_budget`: The actual residual singleton-Gram domain is bounded by angular slack
-/

/-! ## `gram_large_pair_charge` -/

section

/-! # A residual singleton Gram circle consumes genuine angular excess

Outside the computed large PT support the original mate commutes with
the angular flip. A singleton coordinate therefore forces the other
coordinate's literal endpoint mate too, giving an actual forbidden loop
ear. All statements retain the original matching and numerical labels.
-/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite HorizontalSpaceSupport OriginalEstimatesProof MatchingFiber MatchingEdges RootPairAngular
variable {B : Type} [Fintype B]

 theorem singleton_gram_not_loop_has_large_pair_slot
    (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (next : B→ B)
    (P : RawPairing τ k l) (hshape : ∀b,ProperHorizontalShape (τ b))
    (hPT : ∀z,P.val z≠(matching τ k l hshape).val z)
    (b : B) (e : Fin (l b)) (u : Fin 2)
    (hs : ∀x : PhysicalCircle τ l,(generatedCircleSetoid τ k l next P).r x
      (Sum.inr (Sum.inr ⟨b,e,u⟩))→ x=Sum.inr (Sum.inr ⟨b,e,u⟩))
    (hnloop : ¬∀v : Fin 2,∀x : PhysicalCircle τ l,(generatedCircleSetoid τ k l next P).r x
      (Sum.inr (Sum.inr ⟨b,e,v⟩))→ x=Sum.inr (Sum.inr ⟨b,e,v⟩)) :
    freeOutgoingSlot τ k l b e u∈largePairSlots (rawSlotMatching τ k l P) (matching τ k l hshape):=by
  classical
  by_contra hn
  have hc:=pairMatchings_commute_of_not_mem_largePairSlots (rawSlotMatching τ k l P)
    (matching τ k l hshape) hPT (freeOutgoingSlot τ k l b e u) hn
  have hm:=gram_singleton_circle_left_mate τ k l next P b e u hs
  change P.val ((matching τ k l hshape).val (freeOutgoingSlot τ k l b e u))=
    (matching τ k l hshape).val (P.val (freeOutgoingSlot τ k l b e u)) at hc
  rw [matching_freeOutgoingSlot τ k l hshape b e u,hm,
    matching_gramEdgeRightSlot τ k l hshape b e u] at hc
  apply hnloop
  intro v x hx
  have hv : v=u ∨ v=Equiv.swap (0 : Fin 2) 1 u:=by
    fin_cases u <;> fin_cases v <;> decide
  rcases hv with rfl|hv
  · exact hs x hx
  · subst v
    exact gram_circle_singleton_of_endpoint_mate τ k l next P b e (Equiv.swap 0 1 u) hc x hx

 theorem reduced_singleton_gram_left_mem_large_pair_slots
    {d m : ℕ} (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (next : B→ B)
    (X : ProtectedFreeEar.Word τ k next d m l) (hshape : ∀b,ProperHorizontalShape (τ b))
    (hred : ProtectedFreePruning.Reduced τ k next X) (b : B) (e : Fin (l b)) (u : Fin 2)
    (hs : ∀x : PhysicalCircle τ l,(generatedCircleSetoid τ k l next X.1).r x
      (Sum.inr (Sum.inr ⟨b,e,u⟩))→ x=Sum.inr (Sum.inr ⟨b,e,u⟩)) :
    freeOutgoingSlot τ k l b e u∈largePairSlots (rawSlotMatching τ k l X.1) (matching τ k l hshape):=by
  let Y:=X.2
  let W : GlobalNumericPairing (productDegree τ k l)
      (productCoordinate τ l Y.sourceRows Y.sourceCircles (walkOutput l Y.walkRows)
        Y.outerLeft Y.outerRight (fun b=>pathLabels (Y.walkRows b) (Y.gramCircles b))):=⟨X.1,Y.preserving⟩
  exact singleton_gram_not_loop_has_large_pair_slot τ k l next X.1 hshape
    (matching_no_common_original_mate τ k l Y.sourceRows Y.sourceCircles Y.walkRows
      Y.gramCircles Y.outerLeft Y.outerRight W hshape Y.outer_distinct Y.gram_distinct)
    b e u hs (hred.1 b e)

 theorem reduced_singleton_gram_slot_mem_large_pair_slots
    {d m : ℕ} (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (next : B→ B)
    (X : ProtectedFreeEar.Word τ k next d m l) (hshape : ∀b,ProperHorizontalShape (τ b))
    (hred : ProtectedFreePruning.Reduced τ k next X) (b : B) (e : Fin (l b)) (u : Fin 2)
    (hs : ∀x : PhysicalCircle τ l,(generatedCircleSetoid τ k l next X.1).r x
      (Sum.inr (Sum.inr ⟨b,e,u⟩))→ x=Sum.inr (Sum.inr ⟨b,e,u⟩))
    (z : GlobalSlots (productDegree τ k l)) (hz : factorCircle τ l z.1=Sum.inr (Sum.inr ⟨b,e,u⟩)) :
    z∈largePairSlots (rawSlotMatching τ k l X.1) (matching τ k l hshape):=by
  have hl:=reduced_singleton_gram_left_mem_large_pair_slots τ k l next X hshape hred b e u hs
  rcases gramPhysicalCircle_slots τ k l b e u z hz with rfl|hz
  · exact hl
  · have hP : Quotient.mk (pairSetoid (rawSlotMatching τ k l X.1) (matching τ k l hshape))
        (gramEdgeRightSlot τ k l b e u)=Quotient.mk _ (freeOutgoingSlot τ k l b e u):=by
      rw [←gram_singleton_circle_left_mate τ k l next X.1 b e u hs]
      exact Quotient.sound ((le_sup_left : matchingSetoid (rawSlotMatching τ k l X.1)≤
        pairSetoid (rawSlotMatching τ k l X.1) (matching τ k l hshape)) (Or.inr rfl))
    rw [hz]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
      rw [hP]
      exact (Finset.mem_filter.mp hl).2⟩

 theorem actual_large_pair_slots_card_le_twenty_excess
    {q d m : ℕ} (τ : Fin (2*q)→ FramedShape) (k : Fin (2*q)→ Fin 3) (l : Fin (2*q)→ℕ)
    (P : RawPairing τ k l) (Y : SameRawNumericLabels τ k l nextIndex P d m)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (hq : 0< q) :
    ((largePairSlots (rawSlotMatching τ k l P) (matching τ k l hshape)).card : ℤ)≤
      20*(generatedClassDeficit τ k l nextIndex P-(q : ℤ)):=by
  let W : GlobalNumericPairing (productDegree τ k l)
      (productCoordinate τ l Y.sourceRows Y.sourceCircles (walkOutput l Y.walkRows)
        Y.outerLeft Y.outerRight (fun b=>pathLabels (Y.walkRows b) (Y.gramCircles b))):=⟨P,Y.preserving⟩
  have hb:=largePairSlots_card_add_twenty_components_le_five_slots (rawSlotMatching τ k l P)
    (matching τ k l hshape)
    (matching_no_common_original_mate τ k l Y.sourceRows Y.sourceCircles Y.walkRows
      Y.gramCircles Y.outerLeft Y.outerRight W hshape Y.outer_distinct Y.gram_distinct)
  have hs:=originalSlot_card_add_ghosts τ k l hshape
  have he:=angular_pair_slack_charge τ k l P hshape (by omega : 0<2*q)
  omega

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `gram_support_budget` -/

section

/-! # The actual residual singleton-Gram domain is bounded by angular slack

Each selected physical Gram circle contributes its two literal original
slots. These fibers are disjoint and both slots belong to the computed
large PT support. No independent choice of singleton positions is counted.
-/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite HorizontalSpaceSupport OriginalEstimatesProof MatchingFiber MatchingEdges RootPairAngular
variable {B : Type} [Fintype B]

noncomputable def actualSingletonGramCircles (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ k l) : Finset (GramCircles l):=
  Finset.univ.filter (fun g=>∀x : PhysicalCircle τ l,(generatedCircleSetoid τ k l next P).r x
    (Sum.inr (Sum.inr g))→ x=Sum.inr (Sum.inr g))

 theorem twice_singleton_gram_card_le_large_pair_slots
    {d m : ℕ} (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (next : B→ B)
    (X : ProtectedFreeEar.Word τ k next d m l) (hshape : ∀b,ProperHorizontalShape (τ b))
    (hred : ProtectedFreePruning.Reduced τ k next X) :
    2*(actualSingletonGramCircles τ k l next X.1).card≤
      (largePairSlots (rawSlotMatching τ k l X.1) (matching τ k l hshape)).card:=by
  classical
  let S:=actualSingletonGramCircles τ k l next X.1
  let F:=Σg : S,CircleSlotFiber τ k l (Sum.inr (Sum.inr g.val))
  have hlarge (g : S) (z : CircleSlotFiber τ k l (Sum.inr (Sum.inr g.val))) :
      z.val∈largePairSlots (rawSlotMatching τ k l X.1) (matching τ k l hshape):=by
    exact reduced_singleton_gram_slot_mem_large_pair_slots τ k l next X hshape hred
      g.val.1 g.val.2.1 g.val.2.2 (Finset.mem_filter.mp g.property).2 z.val z.property
  let E : F↪{z : GlobalSlots (productDegree τ k l) //
      z∈largePairSlots (rawSlotMatching τ k l X.1) (matching τ k l hshape)}:=
    ⟨fun z=>⟨z.2.val,hlarge z.1 z.2⟩,by
      rintro ⟨g,z⟩ ⟨h,w⟩ he
      have hzw : z.val=w.val:=congrArg Subtype.val he
      have hgh : g=h:=by
        apply Subtype.ext
        apply Sum.inr.inj
        apply Sum.inr.inj
        exact z.property.symm.trans ((congrArg (fun z : GlobalSlots (productDegree τ k l)=>factorCircle τ l z.1) hzw).trans w.property)
      subst h
      exact congrArg (Sigma.mk g) (Subtype.ext hzw)⟩
  have hcard : Nat.card F=2*S.card:=by
    rw [Nat.card_sigma]
    calc
      _=∑_g : S,2:=by
        apply Finset.sum_congr rfl
        intro g _
        exact gramCircleSlotFiber_card τ k l g.val.1 g.val.2.1 g.val.2.2
      _=_:=by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,Nat.cast_id];omega
  have he:=Nat.card_le_card_of_injective E E.injective
  simpa only [hcard,Nat.card_eq_fintype_card,Fintype.card_coe] using he

 theorem reduced_singleton_gram_card_le_ten_excess
    {q d m : ℕ} (τ : Fin (2*q)→ FramedShape) (k : Fin (2*q)→ Fin 3) (l : Fin (2*q)→ℕ)
    (X : ProtectedFreeEar.Word τ k nextIndex d m l) (hshape : ∀b,ProperHorizontalShape (τ b))
    (hq : 0< q) (hred : ProtectedFreePruning.Reduced τ k nextIndex X) :
    ((actualSingletonGramCircles τ k l nextIndex X.1).card : ℤ)≤
      10*(generatedClassDeficit τ k l nextIndex X.1-(q : ℤ)):=by
  have hs:=twice_singleton_gram_card_le_large_pair_slots τ k l nextIndex X hshape hred
  have hl:=actual_large_pair_slots_card_le_twenty_excess τ k l X.1 X.2 hshape hq
  omega

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
