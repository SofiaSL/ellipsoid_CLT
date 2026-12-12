import graph.offdiag.schur.copy_slot_fibers
import graph.offdiag.schur.mixed.row_join_euler
import graph.seeded_quartic_row_map_count
import graph.offdiag.schur.singleton.admissible
import graph.two.slot_row_mate_recovery
import graph.finite.quotient.singleton_sector_counts

/-!
# Scalar excess charges

This module collects the following parts, each in its own section:

- `output_row_slots`: The genuine mixed output row contains its actual root-degree ports and precisely two original incoming first-Hermite ports. Inactive rows have two ports; every physical row outside inactive output pos
- `quartic_row_chart`: Literal quartic charts on the actual mixed rows outside inactive output positions. The chart restricts the original angular enumeration; it is not an enumeration chosen from a cardinality identity.
- `scalar_dimension_gap`: The actual scalar-sector dimension profile. Singleton original-copy components pay four or six genuine PT excess slots according to their original output sector. Their global additive ledger and the r
- `scalar_excess_charges`: Joint actual scalar fault resources. Every active original root costs one dimension unit at the sixth-power scale, while every large PT slot is paid by the very same genuine angular excess. This keeps
-/

/-! ## `output_row_slots` -/

section

/-! The genuine mixed output row contains its actual root-degree ports
and precisely two original incoming first-Hermite ports. Inactive rows
have two ports; every physical row outside inactive output positions has
four. No supplied row-size or receiver chart is used. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport
variable {I : Type} [Fintype I]

def mixedOutputNeighborSlot (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (b : I) (j : Fin 2) :
    GlobalSlots (sectorDegree τ l s):=
  ⟨outputNeighborFactor τ l b j,⟨0,by rw [outputNeighborFactor_degree];omega⟩⟩

omit [Fintype I] in
noncomputable def mixedOutputRowSlotsEquiv (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (b : I) :
    (Fin (VerticalDiagonalMixedRootWick.rootDegree (s b)) ⊕ Fin 2)≃RowSlots τ l s (Sum.inr ⟨b,0⟩):=
  Equiv.ofBijective
    (Sum.elim (fun u=>⟨rootCircleSlot τ l s b u,rfl⟩)
      (fun j=>⟨mixedOutputNeighborSlot τ l s b j,outputNeighborFactor_row τ l b j⟩)) (by
    constructor
    · intro u v h
      cases u with
      | inl u=>cases v with
        | inl v=>exact congrArg Sum.inl (rootCircleSlot_injective τ l s b (congrArg Subtype.val h))
        | inr v=>
          have hf:=congrArg (fun z : RowSlots τ l s (Sum.inr ⟨b,0⟩)=>z.val.1) h
          exact False.elim (outputNeighborFactor_ne_root τ l b v hf.symm)
      | inr u=>cases v with
        | inl v=>
          have hf:=congrArg (fun z : RowSlots τ l s (Sum.inr ⟨b,0⟩)=>z.val.1) h
          exact False.elim (outputNeighborFactor_ne_root τ l b u hf)
        | inr v=>
          exact congrArg Sum.inr (outputNeighborFactor_injective τ l b
            (congrArg (fun z : RowSlots τ l s (Sum.inr ⟨b,0⟩)=>z.val.1) h))
    · rintro ⟨⟨f,u⟩,hfrow⟩
      by_cases hf : f=Sum.inr b
      · subst f
        exact ⟨Sum.inl u,rfl⟩
      · obtain ⟨j,hj⟩:=outputNeighborFactor_covers τ l b f hfrow hf
        have hu : u.val=0:=by
          have hdeg : sectorDegree τ l s f=1:=(congrArg (sectorDegree τ l s) hj).symm.trans
            (outputNeighborFactor_degree τ l s b j)
          have ht:=u.isLt.trans_eq hdeg
          omega
        exact ⟨Sum.inr j,Subtype.ext (rowEndpointSlot_ext (mixedOutputNeighborSlot τ l s b j) (⟨f,u⟩ : GlobalSlots (sectorDegree τ l s)) hj hu.symm)⟩)

 omit [Fintype I] in
 theorem mixedOutputRowSlots_card (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (b : I) :
    Nat.card (RowSlots τ l s (Sum.inr ⟨b,0⟩))=
      VerticalDiagonalMixedRootWick.rootDegree (s b)+2:=by
  rw [←Nat.card_congr (mixedOutputRowSlotsEquiv τ l s b),Nat.card_sum,Nat.card_fin,Nat.card_fin]

 omit [Fintype I] in
 theorem inactiveOutputNeighborSlot_covers (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (b : I)
    (hb : s b≠0) (z : GlobalSlots (sectorDegree τ l s)) (hz : factorRow τ l z.1=Sum.inr ⟨b,0⟩) :
    ∃j : Fin 2,mixedOutputNeighborSlot τ l s b j=z:=by
  obtain ⟨u,hu⟩:=(mixedOutputRowSlotsEquiv τ l s b).surjective ⟨z,hz⟩
  cases u with
  | inl u=>
    have h:=u.isLt
    simp only [VerticalDiagonalMixedRootWick.rootDegree,ite_eq_right hb] at h
    omega
  | inr j=>exact ⟨j,congrArg Subtype.val hu⟩

 omit [Fintype I] in
 theorem inactiveOutputRowSlots_card (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (b : I)
    (hb : s b≠0) : Nat.card (RowSlots τ l s (Sum.inr ⟨b,0⟩))=2:=by
  rw [mixedOutputRowSlots_card]
  simp only [VerticalDiagonalMixedRootWick.rootDegree,ite_eq_right hb,zero_add]

 omit [Fintype I] in
 theorem mixedRowSlots_card_of_not_inactive_output (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (r : Row τ l)
    (hr : ∀ b, s b ≠ 0 → r ≠ Sum.inr ⟨b,0⟩) : Nat.card (RowSlots τ l s r)=4:=by
  cases r with
  | inl r=>
    rcases r with ⟨b,q⟩
    exact (sourceRowSlots_card τ l s b q).trans (degreeFourRows_of_horizontalShape (hshape b) q q.isLt)
  | inr r=>
    rcases r with ⟨b,q⟩
    induction q using Fin.cases with
    | zero=>
      have hb : s b=0:=by by_contra hb;exact hr b hb rfl
      rw [mixedOutputRowSlots_card]
      simp only [VerticalDiagonalMixedRootWick.rootDegree,hb,ite_true]
    | succ q=>exact freeRowSlots_card τ l s b q

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `quartic_row_chart` -/

section

/-! Literal quartic charts on the actual mixed rows outside inactive
output positions. The chart restricts the original angular enumeration;
it is not an enumeration chosen from a cardinality identity. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport MatchingEdges
variable {I : Type} [Fintype I]

omit [Fintype I] in
private theorem mixedQuarticRowSlot_keep (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (r : Row τ l)
    (hr : ∀b,s b  ≠  0 → r  ≠  Sum.inr ⟨b,0⟩)
    (z : RowSlots τ l (fun _ => 0) r) : activeSlotKeep τ l s z.val := by
  intro b hb
  have hz := z.property
  change factorRow τ l z.val.1=r at hz
  rw [hb] at hz
  have he : r=(Sum.inr ⟨b,0⟩ : Row τ l) := hz.symm
  by_contra hs
  exact hr b hs he

private noncomputable def mixedQuarticRowInclusionEquiv
    (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2) (r : Row τ l)
    (hr : ∀b,s b  ≠  0 → r  ≠  Sum.inr ⟨b,0⟩) :
    RowSlots τ l s r ≃ RowSlots τ l (fun _ => 0) r :=
  Equiv.ofBijective
    (fun z => ⟨activeSlotInclusion τ l s z.val,z.property⟩) (by
    constructor
    · intro z w h
      apply Subtype.ext
      exact activeSlotInclusion_injective τ l s (congrArg Subtype.val h)
    · intro z
      let w := (activeSlotEquiv τ l s).symm
        ⟨z.val,mixedQuarticRowSlot_keep τ l s r hr z⟩
      have hw : activeSlotInclusion τ l s w=z.val :=
        congrArg (fun a : {a : GlobalSlots (sectorDegree τ l (fun _ => 0)) //
          activeSlotKeep τ l s a} => a.val)
          ((activeSlotEquiv τ l s).apply_symm_apply
            ⟨z.val,mixedQuarticRowSlot_keep τ l s r hr z⟩)
      have hrow : factorRow τ l w.1=r :=
        (congrArg (fun a : GlobalSlots (sectorDegree τ l (fun _ => 0)) =>
          factorRow τ l a.1) hw).trans z.property
      exact ⟨⟨w,hrow⟩,Subtype.ext hw⟩)

/-- The SAME original angular chart restricted to genuine mixed slots. -/
noncomputable def mixedQuarticRowSlotsEquiv (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (hshape : ∀b,ProperHorizontalShape (τ b)) (r : Row τ l)
    (hr : ∀b,s b  ≠  0 → r  ≠  Sum.inr ⟨b,0⟩) :
    QuarticRowPort ≃ RowSlots τ l s r :=
  (angularRowSlotsEquiv τ l hshape r).trans
    (mixedQuarticRowInclusionEquiv τ l s r hr).symm

omit [Fintype I] in
theorem mixedQuarticRowSlotsEquiv_inclusion (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (hshape : ∀b,ProperHorizontalShape (τ b)) (r : Row τ l)
    (hr : ∀b,s b  ≠  0 → r  ≠  Sum.inr ⟨b,0⟩) (u : QuarticRowPort) :
    activeSlotInclusion τ l s (mixedQuarticRowSlotsEquiv τ l s hshape r hr u).val=
      (angularRowSlotsEquiv τ l hshape r u).val := by
  have h := congrArg (fun a : RowSlots τ l (fun _ => 0) r => a.val)
    ((mixedQuarticRowInclusionEquiv τ l s r hr).apply_symm_apply
      (angularRowSlotsEquiv τ l hshape r u))
  exact h

omit [Fintype I] in
theorem mixedQuarticRowSlotsEquiv_row (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (hshape : ∀b,ProperHorizontalShape (τ b)) (r : Row τ l)
    (hr : ∀b,s b  ≠  0 → r  ≠  Sum.inr ⟨b,0⟩) (u : QuarticRowPort) :
    factorRow τ l (mixedQuarticRowSlotsEquiv τ l s hshape r hr u).val.1=r :=
  (mixedQuarticRowSlotsEquiv τ l s hshape r hr u).property

omit [Fintype I] in
/-- The restricted chart conjugates the ACTUAL mixed angular matching. -/
theorem mixedQuarticRowSlotsEquiv_flip (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (hshape : ∀b,ProperHorizontalShape (τ b)) (r : Row τ l)
    (hr : ∀b,s b  ≠  0 → r  ≠  Sum.inr ⟨b,0⟩) (u : QuarticRowPort) :
    (mixedQuarticRowSlotsEquiv τ l s hshape r hr (quarticRowPortFlip u)).val=
      (mixedAngularMatching τ l s hshape).val
        (mixedQuarticRowSlotsEquiv τ l s hshape r hr u).val := by
  apply activeSlotInclusion_injective τ l s
  change activeSlotInclusion τ l s
      (mixedQuarticRowSlotsEquiv τ l s hshape r hr (quarticRowPortFlip u)).val=
    activeSlotInclusion τ l s (mixedAngularMate τ l s hshape
      (mixedQuarticRowSlotsEquiv τ l s hshape r hr u).val)
  rw [mixedQuarticRowSlotsEquiv_inclusion,activeSlotInclusion_mixedAngularMate,
    mixedQuarticRowSlotsEquiv_inclusion]
  have h := sourceAngularMatching_chart τ l hshape r u.1 u.2
  change (sourceAngularMatching τ l hshape).val (angularRowSlotsEquiv τ l hshape r u).val=
    (angularRowSlotsEquiv τ l hshape r (u.1,Equiv.swap (0 : Fin 2) 1 u.2)).val at h
  have hs : Equiv.swap (0 : Fin 2) 1 u.2=u.2.rev := by
    rcases u with ⟨e,v⟩
    fin_cases v <;> rfl
  simpa only [quarticRowPortFlip,hs] using h.symm

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `scalar_dimension_gap` -/

section

/-! The actual scalar-sector dimension profile. Singleton original-copy
components pay four or six genuine PT excess slots according to their
original output sector. Their global additive ledger and the row-joined
Euler bound give six times the raw deficit plus three copy units at least
the twice-angular slack. No trace-free cancellation or counting premise
is used. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport MatchingEdges MatchingFiber
variable {I : Type} [Fintype I]

 theorem mixedPairExcess_eq_twice_slack (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l s) :
    matchingPairExcess (rawSlotMatching τ l s P) (mixedAngularMatching τ l s hshape)=
      2*mixedPairSlackTwice τ l s hshape P:=by
  have hs:=mixedOriginalSlots_card_add_inactive τ l s hshape
  unfold matchingPairExcess mixedPairSlackTwice mixedPairComponentCount pairSetoid
  omega

section Actual
variable {d m : ℕ} (τ : I→ FramedShape) (l : I→ℕ)
  (S : ∀b,Fin (τ b).squares ↪ Fin m) (C : ∀b,Fin ((τ b).interior+2)↪Fin d)
  (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d)
  (x : VerticalDiagonalMixedRootWick.Assignment I d) (W : SchurSourceProductPairing τ l S C A D x)
  (hshape : ∀b,ProperHorizontalShape (τ b)) (hD : ∀b e,(D b e).1≠(D b e).2)
include S C A D x W hshape hD

 theorem mixedSingletonCopies_pair_slack_resource :
    2*((activeSingletonClasses (originalCopySetoid τ l (fun b=>(x b).1) W.val)
        (fun b=>(x b).1)).card : ℤ)+
      3*((inactiveSingletonClasses (originalCopySetoid τ l (fun b=>(x b).1) W.val)
        (fun b=>(x b).1)).card : ℤ)≤
      mixedPairSlackTwice τ l (fun b=>(x b).1) hshape W.val:=by
  let s:=fun b=>(x b).1
  let r:=originalCopySetoid τ l s W.val
  let E : Quotient r→ℤ:=fun q=>matchingPairExcess
    (originalComponentP τ l s W.val q) (originalComponentT τ l s hshape W.val q)
  have hsum : (∑q : Quotient r,E q)=matchingPairExcess (rawSlotMatching τ l s W.val)
      (mixedAngularMatching τ l s hshape):=
    closedFiberPair_excess_sum (rawSlotMatching τ l s W.val) (mixedAngularMatching τ l s hshape)
      (originalSlotCopyClass τ l s W.val) (originalSlotCopyClass_mate τ l s W.val)
      (originalSlotCopyClass_angular τ l s hshape W.val)
  have hexact : (∑q : Quotient r,E q)=2*mixedPairSlackTwice τ l s hshape W.val:=by
    rw [hsum]
    exact mixedPairExcess_eq_twice_slack τ l s hshape W.val
  have hpoint (q : Quotient r) :
      (if q∈quotientSingletonClasses r then (if s q.out=0 then (4 : ℤ) else 6) else 0)≤ E q:=by
    by_cases hq : q∈quotientSingletonClasses r
    · rw [ite_eq_left hq]
      have hc : Nat.card (OriginalCopyFiber τ l s W.val q.out)=1:=
        singletonRepresentativeFiber_card_one r q hq
      have he:=singletonOriginalCopy_pair_excess τ l S C A D x W hshape hD q.out hc
      change (if s q.out=0 then (4 : ℤ) else 6)≤ E (Quotient.mk r q.out) at he
      rw [Quotient.out_eq] at he
      exact he
    · rw [ite_eq_right hq]
      exact matchingPairExcess_nonneg _ _ (originalComponent_no_common τ l S C A D x W hshape hD q)
  have hi:=Finset.sum_le_sum (fun q (_ : q∈(Finset.univ : Finset (Quotient r)))=>hpoint q)
  rw [singleton_sector_weight_sum,hexact] at hi
  change 2*((activeSingletonClasses r s).card : ℤ)+3*((inactiveSingletonClasses r s).card : ℤ)≤
    mixedPairSlackTwice τ l s hshape W.val
  omega

 theorem mixedRawDimensionDeficit_scalar_angular_charge :
    mixedPairSlackTwice τ l (fun b=>(x b).1) hshape W.val≤
      6*mixedRawDimensionDeficit τ l (fun b=>(x b).1) W.val+
      2*(Fintype.card I : ℤ)+(Nat.card {b : I //(x b).1≠0} : ℤ):=by
  let s:=fun b=>(x b).1
  let r:=originalCopySetoid τ l s W.val
  have he:=mixedRawDimensionDeficit_angular_charge τ l s hshape W.val
  have hg:=mixedRowCircle_components_le_originalCopyClasses τ l s hshape W.val
  change mixedWholeComponentCount τ l s hshape W.val≤ Nat.card (Quotient r) at hg
  have hc:=quotient_classes_le_half_copies_and_singletons r s
  have ha:=activeSingletonClasses_add_inactive_le r s
  have hr:=mixedSingletonCopies_pair_slack_resource τ l S C A D x W hshape hD
  change 2*((activeSingletonClasses r s).card : ℤ)+3*((inactiveSingletonClasses r s).card : ℤ)≤
    mixedPairSlackTwice τ l s hshape W.val at hr
  change mixedPairSlackTwice τ l s hshape W.val≤
    6*mixedRawDimensionDeficit τ l s W.val+2*(Fintype.card I : ℤ)+
      (Nat.card {b : I //s b≠0} : ℤ)
  omega

 theorem mixedRawDimensionDeficit_scalar_gap :
    mixedPairSlackTwice τ l (fun b=>(x b).1) hshape W.val≤
      6*mixedRawDimensionDeficit τ l (fun b=>(x b).1) W.val+3*(Fintype.card I : ℤ):=by
  have he:=mixedRawDimensionDeficit_scalar_angular_charge τ l S C A D x W hshape hD
  have hn : Nat.card {b : I //(x b).1≠0}≤ Fintype.card I:=by
    calc
      _≤ Nat.card I:=Nat.card_le_card_of_injective
        (Subtype.val : {b : I //(x b).1≠0}→ I) Subtype.val_injective
      _=Fintype.card I:=Nat.card_eq_fintype_card
  omega

 theorem mixedRawDimensionDeficit_twice_q_gap (q : ℕ) (hq : Fintype.card I=2*q) :
    mixedPairSlackTwice τ l (fun b=>(x b).1) hshape W.val≤
      6*(mixedRawDimensionDeficit τ l (fun b=>(x b).1) W.val+(q : ℤ)):=by
  have he:=mixedRawDimensionDeficit_scalar_gap τ l S C A D x W hshape hD
  rw [hq,Nat.cast_mul,Nat.cast_ofNat] at he
  linarith

end Actual
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `scalar_excess_charges` -/

section

/-! Joint actual scalar fault resources. Every active original root costs
one dimension unit at the sixth-power scale, while every large PT slot is
paid by the very same genuine angular excess. This keeps the active-root
margin available for the original-budget count. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MatchingEdges
open MatchingFiber

 theorem largePairSlots_card_le_five_pair_excess {V : Type*} [Fintype V]
    (P T : Wick.Pairing (id : V→ V)) (hPT : ∀v,P.val v≠T.val v) :
    ((largePairSlots P T).card : ℤ)≤5*matchingPairExcess P T:=by
  have h:=largePairSlots_card_add_twenty_components_le_five_slots P T hPT
  unfold matchingPairExcess
  omega

end EllipsoidFitting.Graph.MatchingEdges
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport MatchingEdges MatchingFiber
variable {I : Type} [Fintype I]

 theorem activeCopy_card_add_inactive (s : I→ Fin 2) :
    Nat.card {b : I //s b=0}+Nat.card {b : I //s b≠0}=Fintype.card I:=by
  have h:=Nat.card_congr (Equiv.sumCompl (fun b : I=>s b=0))
  simpa only [Nat.card_sum,←Nat.card_eq_fintype_card,ne_eq] using h

section Actual
variable {d m : ℕ} (τ : I→ FramedShape) (l : I→ℕ)
  (S : ∀b,Fin (τ b).squares ↪ Fin m) (C : ∀b,Fin ((τ b).interior+2)↪Fin d)
  (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d)
  (x : VerticalDiagonalMixedRootWick.Assignment I d) (W : SchurSourceProductPairing τ l S C A D x)
  (hshape : ∀b,ProperHorizontalShape (τ b)) (hD : ∀b e,(D b e).1≠(D b e).2)
include S C A D x W hshape hD

 theorem mixedLargePairSlots_card_le_ten_slack :
    ((largePairSlots (rawSlotMatching τ l (fun b=>(x b).1) W.val)
      (mixedAngularMatching τ l (fun b=>(x b).1) hshape)).card : ℤ)≤
        10*mixedPairSlackTwice τ l (fun b=>(x b).1) hshape W.val:=by
  have hb:=largePairSlots_card_le_five_pair_excess
    (rawSlotMatching τ l (fun b=>(x b).1) W.val)
    (mixedAngularMatching τ l (fun b=>(x b).1) hshape)
    (mixedAngular_no_common_mate τ l S C A D x W hshape hD)
  have he:=mixedPairExcess_eq_twice_slack τ l (fun b=>(x b).1) hshape W.val
  rw [he] at hb
  linarith

 theorem mixedActiveCopies_and_slack_le_six_excess (q : ℕ) (hq : Fintype.card I=2*q) :
    mixedPairSlackTwice τ l (fun b=>(x b).1) hshape W.val+
      (Nat.card {b : I //(x b).1=0} : ℤ)≤
        6*(mixedRawDimensionDeficit τ l (fun b=>(x b).1) W.val+(q : ℤ)):=by
  have he:=mixedRawDimensionDeficit_scalar_angular_charge τ l S C A D x W hshape hD
  have hc:=activeCopy_card_add_inactive (fun b=>(x b).1)
  change Nat.card {b : I //(x b).1=0}+Nat.card {b : I //(x b).1≠0}=Fintype.card I at hc
  rw [hq] at he hc
  push_cast at he
  omega

 theorem mixedLargePairSlots_and_activeCopies_charge (q : ℕ) (hq : Fintype.card I=2*q) :
    ((largePairSlots (rawSlotMatching τ l (fun b=>(x b).1) W.val)
      (mixedAngularMatching τ l (fun b=>(x b).1) hshape)).card : ℤ)+
      10*(Nat.card {b : I //(x b).1=0} : ℤ)≤
        60*(mixedRawDimensionDeficit τ l (fun b=>(x b).1) W.val+(q : ℤ)):=by
  have hl:=mixedLargePairSlots_card_le_ten_slack τ l S C A D x W hshape hD
  have he:=mixedActiveCopies_and_slack_le_six_excess τ l S C A D x W hshape hD q hq
  linarith

end Actual
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end
