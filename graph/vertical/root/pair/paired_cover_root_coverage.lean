import graph.vertical.root.pair.h2.cut_charge_sum
import graph.vertical.root.pair.row.circle_connectivity
import graph.vertical.root.pair.closed
import graph.quartic.paired_cover_code_injective

/-!
# Paired cover root coverage

This module collects the following parts, each in its own section:

- `cut_uncut_continuation`: The exact cut and uncut continuation ledger
- `full_join_outer_count`: The computed outer-copy quotient surjects onto the actual full row/circle/mate join. Every original slot is reached through its genuine copy incidence paths; the computed outer mate relation is respec
- `paired_cover_root_coverage`: Every genuine physical Q component is rooted at an original anchor
-/

/-! ## `cut_uncut_continuation` -/

section

/-! # The exact cut and uncut continuation ledger

Only continuation in genuinely crossed classes pays the charged marks.
The remaining class continuation is retained separately for the normal
uncut source graph; no part of its budget is spent by a coarse union.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite HorizontalSpaceSupport OuterTransfer
variable {B : Type} [Fintype B]

noncomputable local instance rootPairUncutQuotientFintype {X : Type*} [Finite X]
    (r : Setoid X) : Fintype (Quotient r):=Fintype.ofFinite _

 def HasCircleRowCut (τ : B→ FramedShape) (l : B→ℕ) (k : B→ Fin 3)
    (P : RawPairing τ k l) (C : Quotient (pretraceCircleSetoid τ k l P)) : Prop :=
  ∃R : Quotient (generatedRowSetoid τ k l P),(circleRowCutBoundary τ l k P R C).Nonempty

noncomputable def cutCircleContinuationCost (τ : B→ FramedShape) (l : B→ℕ) (k : B→ Fin 3)
    (P : RawPairing τ k l) : ℕ :=
  ∑C : Quotient (pretraceCircleSetoid τ k l P),if HasCircleRowCut τ l k P C then
    (quotientPhysicalSupport (pretraceCircleSetoid τ k l P) C).card-2 else 0

noncomputable def uncutCircleContinuationCost (τ : B→ FramedShape) (l : B→ℕ) (k : B→ Fin 3)
    (P : RawPairing τ k l) : ℕ :=
  ∑C : Quotient (pretraceCircleSetoid τ k l P),if HasCircleRowCut τ l k P C then 0 else
    (quotientPhysicalSupport (pretraceCircleSetoid τ k l P) C).card-2

 theorem cut_add_uncutCircleContinuationCost (τ : B→ FramedShape) (l : B→ℕ) (k : B→ Fin 3)
    (P : RawPairing τ k l) : cutCircleContinuationCost τ l k P+uncutCircleContinuationCost τ l k P=
      pretraceCircleContinuationCost τ k l P := by
  unfold cutCircleContinuationCost uncutCircleContinuationCost pretraceCircleContinuationCost quotientContinuationCost
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro C _
  by_cases h:HasCircleRowCut τ l k P C <;> simp only [h,ite_true,ite_false,zero_add,add_zero]

 theorem chargedH2PhysicalCircles_card_le_cutContinuation
    (τ : B→ FramedShape) (l : B→ℕ) (k : B→ Fin 3)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ k l) :
    (chargedH2PhysicalCircles τ l k P).card≤ cutCircleContinuationCost τ l k P := by
  let A:=chargedH2PhysicalCircles τ l k P
  let r:=pretraceCircleSetoid τ k l P
  have hpoint (C : Quotient r) : (A.filter (fun c=>Quotient.mk r c=C)).card≤
      if HasCircleRowCut τ l k P C then (quotientPhysicalSupport r C).card-2 else 0 := by
    by_cases hx:HasCircleRowCut τ l k P C
    · rw [ite_eq_left hx]
      obtain ⟨R,hR⟩:=hx
      have hsub : A.filter (fun c=>Quotient.mk r c=C)⊆h2PhysicalCirclesInClass τ l k P C := by
        intro c hc
        obtain ⟨ha,hc⟩:=Finset.mem_filter.mp hc
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩,(Finset.mem_filter.mp ha).2.1⟩
      exact (Finset.card_le_card hsub).trans
        (h2PhysicalCirclesInClass_card_le_continuation_of_rowCut τ l k hshape P R C hR)
    · rw [ite_eq_right hx]
      have he : A.filter (fun c=>Quotient.mk r c=C)=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro c hc
        obtain ⟨ha,hc⟩:=Finset.mem_filter.mp hc
        obtain ⟨R,hR⟩:=(Finset.mem_filter.mp ha).2.2
        apply hx
        refine ⟨R,?_⟩
        change (circleRowCutBoundary τ l k P R (Quotient.mk r c)).Nonempty at hR
        rw [hc] at hR
        exact hR
      rw [he,Finset.card_empty]
  have hs:=Finset.sum_card_fiberwise_eq_card_filter A (Finset.univ : Finset (Quotient r)) (Quotient.mk r)
  simp only [Finset.mem_univ,Finset.filter_true] at hs
  change A.card≤∑C : Quotient r,if HasCircleRowCut τ l k P C then (quotientPhysicalSupport r C).card-2 else 0
  calc
    A.card=∑C : Quotient r,(A.filter (fun c=>Quotient.mk r c=C)).card:=hs.symm
    _≤_:=Finset.sum_le_sum (fun C _=>hpoint C)

 theorem chargedMarkedCopies_card_le_cutContinuation
    (τ : B→ FramedShape) (l : B→ℕ) (k : B→ Fin 3)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ k l) :
    (chargedMarkedCopies τ l k P).card≤ cutCircleContinuationCost τ l k P := by
  have hsub : (chargedMarkedCopies τ l k P).image (activeMarkedPhysicalCircle τ l k)⊆
      chargedH2PhysicalCircles τ l k P := by
    intro c hc
    obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp hc
    exact (Finset.mem_filter.mp hb).2
  calc
    (chargedMarkedCopies τ l k P).card=
        ((chargedMarkedCopies τ l k P).image (activeMarkedPhysicalCircle τ l k)).card:=
      (Finset.card_image_of_injective _ (activeMarkedPhysicalCircle_injective τ l k)).symm
    _≤(chargedH2PhysicalCircles τ l k P).card:=Finset.card_le_card hsub
    _≤_:=chargedH2PhysicalCircles_card_le_cutContinuation τ l k hshape P

 theorem ghostCopies_card_le_cutContinuation_add_uncut
    (τ : B→ FramedShape) (l : B→ℕ) (k : B→ Fin 3)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ k l) :
    (Finset.univ.filter (fun b : B=>k b≠0)).card≤
      cutCircleContinuationCost τ l k P+(uncutGhostCopies τ l k P).card := by
  have hsub : Finset.univ.filter (fun b : B=>k b≠0)⊆
      chargedMarkedCopies τ l k P∪uncutGhostCopies τ l k P := by
    intro b hb
    have hk:=(Finset.mem_filter.mp hb).2
    by_cases h:activeMarkedPhysicalCircle τ l k b∈chargedH2PhysicalCircles τ l k P
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk,h⟩)
  have h1:=Finset.card_le_card hsub
  have h2:=Finset.card_union_le (chargedMarkedCopies τ l k P) (uncutGhostCopies τ l k P)
  have h3:=chargedMarkedCopies_card_le_cutContinuation τ l k hshape P
  omega

 theorem not_hasCircleRowCut_count_ne_one
    (τ : B→ FramedShape) (l : B→ℕ) (k : B→ Fin 3) (P : RawPairing τ k l)
    (C : Quotient (pretraceCircleSetoid τ k l P)) (hC : ¬HasCircleRowCut τ l k P C)
    (c : PhysicalCircle τ l) (hc : Quotient.mk (pretraceCircleSetoid τ k l P) c=C)
    (R : Quotient (generatedRowSetoid τ k l P)) : circleRowSlotCount τ l k P R c≠1 := by
  intro hr
  exact hC ⟨R,c,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc,hr⟩⟩

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `full_join_outer_count` -/

section

/-! The computed outer-copy quotient surjects onto the actual full
row/circle/mate join. Every original slot is reached through its genuine
copy incidence paths; the computed outer mate relation is respected by
its proved original pretrace paths. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite HorizontalSpaceSupport MatchingFiber MatchingEdges OuterTransfer
variable {B : Type} [Fintype B]
namespace RowCircleConnectivity
section Local
variable (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
  (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ k l)
  (K : Setoid (GlobalSlots (productDegree τ k l)))
  (hR : Setoid.ker (fun z : GlobalSlots (productDegree τ k l)=>factorRow τ l z.1)≤ K)
  (hC : Setoid.ker (closedSlotCircle τ k l)≤ K)
  (hP : matchingSetoid (rawSlotMatching τ k l P)≤ K)

omit [Fintype B] in
noncomputable def physicalClass (c : PhysicalCircle τ l) : Option (Quotient K):=
  if h : Nonempty (CircleSlotFiber τ k l c) then some (Quotient.mk K (Classical.choice h).val) else none

include hC in
 omit [Fintype B] in
 theorem physicalClass_slot (z : GlobalSlots (productDegree τ k l)) :
    physicalClass τ k l K (factorCircle τ l z.1)=some (Quotient.mk K z):=by
  have hn : Nonempty (CircleSlotFiber τ k l (factorCircle τ l z.1)):=⟨⟨z,rfl⟩⟩
  rw [physicalClass,dite_eq_left hn]
  apply congrArg some
  apply Quotient.sound
  exact hC (congrArg (closedPhysicalCircle τ l) (Classical.choice hn).property)

include hC hP in
 omit [Fintype B] in
 theorem pretrace_le_physicalClass : pretraceCircleSetoid τ k l P≤ Setoid.ker (physicalClass τ k l K):=by
  apply Setoid.eqvGen_le
  intro a b h
  cases h with
  | mate z=>
    change physicalClass τ k l K (factorCircle τ l (P.val z).1)=physicalClass τ k l K (factorCircle τ l z.1)
    rw [physicalClass_slot τ k l K hC,physicalClass_slot τ k l K hC]
    exact congrArg some (Quotient.sound (hP (Or.inr rfl)))

noncomputable def copyClass (b : B) : Quotient K:=Quotient.mk K (outerSlot τ k l b 0)

include hR hC hP in
 theorem outerCopy_le_copyClass : outerCopySetoid (actualOuterMatching τ k l hshape P)≤
    Setoid.ker (copyClass τ k l K):=by
  apply Setoid.eqvGen_le
  intro a b h
  cases h with
  | mate r=>
    have he:=pretrace_le_physicalClass τ k l P K hC hP
      (actualOuterMatching_pretrace_related τ k l hshape P r)
    change physicalClass τ k l K (Sum.inr (Sum.inl ((actualOuterMatching τ k l hshape P).val r)))=
      physicalClass τ k l K (Sum.inr (Sum.inl r)) at he
    rw [←outerSlot_circle τ k l ((actualOuterMatching τ k l hshape P).val r).1
      ((actualOuterMatching τ k l hshape P).val r).2,
      ←outerSlot_circle τ k l r.1 r.2,physicalClass_slot τ k l K hC,
      physicalClass_slot τ k l K hC] at he
    have hh:=Option.some.inj he
    change copyClass τ k l K ((actualOuterMatching τ k l hshape P).val r).1=copyClass τ k l K r.1
    have hcopy (b : B) (u : Fin 2) : (outerSlot τ k l b u).1.1=b:=by
      fin_cases u <;> rfl
    simpa only [copyClass,hcopy] using
      (original_slot_class_eq_outer τ k l hshape K hR hC
        (outerSlot τ k l ((actualOuterMatching τ k l hshape P).val r).1
          ((actualOuterMatching τ k l hshape P).val r).2)).symm.trans
            (hh.trans (original_slot_class_eq_outer τ k l hshape K hR hC (outerSlot τ k l r.1 r.2)))

noncomputable def outerCopyToFullJoin : Quotient (outerCopySetoid (actualOuterMatching τ k l hshape P))→ Quotient K:=
  Quotient.lift (copyClass τ k l K) (fun _ _ h=>outerCopy_le_copyClass τ k l hshape P K hR hC hP h)

 theorem outerCopyToFullJoin_surjective : Function.Surjective (outerCopyToFullJoin τ k l hshape P K hR hC hP):=by
  intro q
  induction q using Quotient.inductionOn with
  | h z=>
    refine ⟨Quotient.mk _ z.1.1,?_⟩
    exact (original_slot_class_eq_outer τ k l hshape K hR hC z).symm

include hR hC hP in
 theorem fullJoin_classes_le_outerCopies : Nat.card (Quotient K)≤
    Nat.card (Quotient (outerCopySetoid (actualOuterMatching τ k l hshape P))):=
  Nat.card_le_card_of_surjective (outerCopyToFullJoin τ k l hshape P K hR hC hP)
    (outerCopyToFullJoin_surjective τ k l hshape P K hR hC hP)
end Local
end RowCircleConnectivity

 theorem actual_full_join_classes_le_outerCopies (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ k l)
    (T : ThreeMatching.Matching (GlobalSlots (productDegree τ k l))) :
    Nat.card (Quotient (((pairSetoid (rawSlotMatching τ k l P) T) ⊔
      matchingSetoid (physicalCircleMatching τ k l hshape)) ⊔
        Setoid.ker (fun z : GlobalSlots (productDegree τ k l)=>factorRow τ l z.1)))≤
      Nat.card (Quotient (outerCopySetoid (actualOuterMatching τ k l hshape P))):=by
  apply RowCircleConnectivity.fullJoin_classes_le_outerCopies τ k l hshape P _ le_sup_right
  · intro a b h
    exact (le_trans le_sup_right le_sup_left : matchingSetoid (physicalCircleMatching τ k l hshape)≤
      ((pairSetoid (rawSlotMatching τ k l P) T) ⊔ matchingSetoid (physicalCircleMatching τ k l hshape)) ⊔
        Setoid.ker (fun z : GlobalSlots (productDegree τ k l)=>factorRow τ l z.1))
      ((closedSlotCircle_eq_iff_matching τ k l hshape a b).mp h)
  · exact le_trans (le_trans le_sup_left le_sup_left) le_sup_left

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `paired_cover_root_coverage` -/

section

/-! # Every genuine physical Q component is rooted at an original anchor

The source cactus and unchanged Gram chronology connect every physical
row of a copy to that copy's anchored root. Thus an initial known domain
containing the actual roots already visits every physical Q component;
paired exploration requires no free receiver seed addresses.
-/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite HorizontalSpaceSupport MatchingFiber MatchingEdges FiniteIncidence
variable {B : Type} [Fintype B]
noncomputable local instance coverRootQuotientFintype {α : Type*} [Finite α] (r : Setoid α) :
    Fintype (Quotient r):=Fintype.ofFinite _

noncomputable abbrev actualPhysicalRowCircleSetoid (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) :=
  imageSetoid (physicalCircleMatching τ k l hshape)
    (fun z : GlobalSlots (productDegree τ k l)=>factorRow τ l z.1)

 theorem actual_physical_rowCircle_class_eq_root
    (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (r : PhysicalRow τ l) :
    Quotient.mk (actualPhysicalRowCircleSetoid τ k l hshape) r=
      Quotient.mk (actualPhysicalRowCircleSetoid τ k l hshape)
        (Sum.inr ⟨physicalRowCopy τ l r,Fin.last (l (physicalRowCopy τ l r))⟩):=by
  let f:=fun z : GlobalSlots (productDegree τ k l)=>factorRow τ l z.1
  let q:=Quotient.mk (actualPhysicalRowCircleSetoid τ k l hshape)
  let K:=Setoid.ker (fun z : GlobalSlots (productDegree τ k l)=>q (f z))
  have hR : Setoid.ker f≤ K:=by
    intro x y h
    exact congrArg q h
  have hC : Setoid.ker (closedSlotCircle τ k l)≤ K:=by
    intro x y h
    have hm:=(closedSlotCircle_eq_iff_matching τ k l hshape x y).mp h
    rcases hm with h|h
    · exact congrArg (fun z=>q (f z)) h
    · change q (f x)=q (f y)
      rw [h]
      exact Quotient.sound (Relation.EqvGen.rel _ _ (EdgeStep.edge y))
  let s : PhysicalRow τ l:=Sum.inr ⟨physicalRowCopy τ l r,Fin.last (l (physicalRowCopy τ l r))⟩
  have hr:=RowCircleConnectivity.rowClass_eq_copy_zero τ k l hshape K hR hC r
  have hs:=RowCircleConnectivity.rowClass_eq_copy_zero τ k l hshape K hR hC s
  have he : RowCircleConnectivity.rowClass τ k l hshape K r=
      RowCircleConnectivity.rowClass τ k l hshape K s:=hr.trans hs.symm
  have he':=Quotient.exact he
  change q (f (rowFiberSection f (factorRow_surjective τ k l hshape) r))=
    q (f (rowFiberSection f (factorRow_surjective τ k l hshape) s)) at he'
  rw [rowFiberSection_spec f (factorRow_surjective τ k l hshape) r,
    rowFiberSection_spec f (factorRow_surjective τ k l hshape) s] at he'
  exact he'

 theorem actual_rowCircle_components_visited_all
    (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (U : Finset (PhysicalRow τ l))
    (hroot : ∀b,(Sum.inr ⟨b,Fin.last (l b)⟩ : PhysicalRow τ l)∈U) :
    visitedRowCircleComponents (physicalCircleMatching τ k l hshape)
      (fun z : GlobalSlots (productDegree τ k l)=>factorRow τ l z.1) U=Finset.univ:=by
  apply Finset.eq_univ_of_forall
  intro C
  induction C using Quotient.inductionOn with
  | h r=>
    exact Finset.mem_image.mpr ⟨Sum.inr ⟨physicalRowCopy τ l r,Fin.last (l (physicalRowCopy τ l r))⟩,
      hroot _,(actual_physical_rowCircle_class_eq_root τ k l hshape r).symm⟩

 theorem actual_rowCircle_components_visited_card
    (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (U : Finset (PhysicalRow τ l))
    (hroot : ∀b,(Sum.inr ⟨b,Fin.last (l b)⟩ : PhysicalRow τ l)∈U) :
    (visitedRowCircleComponents (physicalCircleMatching τ k l hshape)
      (fun z : GlobalSlots (productDegree τ k l)=>factorRow τ l z.1) U).card=
        Nat.card (Quotient (actualPhysicalRowCircleSetoid τ k l hshape)):=by
  rw [actual_rowCircle_components_visited_all τ k l hshape U hroot]
  simp only [Finset.card_univ,←Nat.card_eq_fintype_card]

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
