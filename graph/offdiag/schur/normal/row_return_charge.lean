import graph.offdiag.schur.normal.h2_factor_alignment
import graph.finite.quotient.boundary_merge
import graph.offdiag.schur.h2
import graph.offdiag.schur.angular_pair_slack_charge
import graph.two.matching

/-!
# Row return charge

This module collects the following parts, each in its own section:

- `gram_partner_mates`: Actual two-physical-circle normality transports the other endpoint mate with the SAME coordinate partner. This applies to every sector: only the two literal Gram-circle fibers are used, not an all-H₂ 
- `h2_anomaly_count`: Actual normal-row H₂-to-H₁ anomalies fit the circle budget
- `row_return_charge`: Actual normal Schur row returns consume the retained PT loss
-/

/-! ## `gram_partner_mates` -/

section

/-! Actual two-physical-circle normality transports the other endpoint
mate with the SAME coordinate partner. This applies to every sector:
only the two literal Gram-circle fibers are used, not an all-H₂ source
matching or a forward clean-kernel theorem. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite
variable {I : Type} [Fintype I]

 theorem normalGramCircle_mate_ne (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) (b : I) (e : Fin (l b)) (u : Fin 2)
    (hnormal : (quotientPhysicalSupport (circleSetoid τ l s P)
      (Quotient.mk _ (.inr (.inl ⟨b,(e,u)⟩)))).card=2)
    (z : GlobalSlots (sectorDegree τ l s))
    (hz : factorCircle τ l z.1=.inr (.inl ⟨b,(e,u)⟩)) :
    factorCircle τ l (P.val z).1≠.inr (.inl ⟨b,(e,u)⟩) := by
  let c : Circle τ l:=.inr (.inl ⟨b,(e,u)⟩)
  have hc : c∈quotientPhysicalSupport (circleSetoid τ l s P) (Quotient.mk _ c):=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  have hp : 1<(quotientPhysicalSupport (circleSetoid τ l s P) (Quotient.mk _ c)).card:=by
    change (quotientPhysicalSupport (circleSetoid τ l s P) (Quotient.mk _ c)).card=2 at hnormal
    omega
  obtain ⟨c',hc',hne⟩:=Finset.exists_mem_ne hp c
  intro he
  have hclosed:=two_slot_circle_internal_mate_forces_closed τ l s P c
    (gramCircleSlots_card τ l s b e u) z hz he
  have hrel:=(Quotient.exact (Finset.mem_filter.mp hc').2)
  have hh:=circleSetoid_preserves_closed_circle τ l s P c hclosed hrel
  exact hne ((Iff.of_eq hh).mpr rfl)

 theorem normal_gram_mate_complement (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) (b c : I) (e : Fin (l b)) (f : Fin (l c))
    (u v t r : Fin 2)
    (hne : (Sum.inr (Sum.inl ⟨b,(e,u)⟩) : Circle τ l)≠.inr (.inl ⟨c,(f,v)⟩))
    (hnormal : (quotientPhysicalSupport (circleSetoid τ l s P)
      (Quotient.mk _ (.inr (.inl ⟨b,(e,u)⟩)))).card=2)
    (hm : P.val (gramCircleSlot τ l s b e u t)=gramCircleSlot τ l s c f v r) :
    P.val (gramCircleSlot τ l s b e u t.rev)=gramCircleSlot τ l s c f v r.rev := by
  let R:=circleSetoid τ l s P
  let a : Circle τ l:=.inr (.inl ⟨b,(e,u)⟩)
  let d : Circle τ l:=.inr (.inl ⟨c,(f,v)⟩)
  have hd : Quotient.mk R d=Quotient.mk R a := by
    have h:=Quotient.sound (circleSetoid_mate τ l s P (gramCircleSlot τ l s b e u t))
    rw [hm,gramCircleSlot_circle,gramCircleSlot_circle] at h
    exact h
  have hsub : ({a,d} : Finset (Circle τ l))⊆quotientPhysicalSupport R (Quotient.mk R a) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
    · have he : x=d:=Finset.mem_singleton.mp hx
      subst x
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd⟩
  have heq : ({a,d} : Finset (Circle τ l))=quotientPhysicalSupport R (Quotient.mk R a) :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne,hnormal])
  have hmem : factorCircle τ l (P.val (gramCircleSlot τ l s b e u t.rev)).1∈
      quotientPhysicalSupport R (Quotient.mk R a) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Quotient.sound (circleSetoid_mate τ l s P (gramCircleSlot τ l s b e u t.rev))).trans
        (congrArg (Quotient.mk R) (gramCircleSlot_circle τ l s b e u t.rev))⟩
  rw [←heq] at hmem
  have hcases : factorCircle τ l (P.val (gramCircleSlot τ l s b e u t.rev)).1=a ∨
      factorCircle τ l (P.val (gramCircleSlot τ l s b e u t.rev)).1=d := by
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hmem
  have hnot:=normalGramCircle_mate_ne τ l s P b e u hnormal
    (gramCircleSlot τ l s b e u t.rev) (gramCircleSlot_circle τ l s b e u t.rev)
  obtain ⟨j,hj⟩:=gramCircleSlot_covers τ l s c f v _ (hcases.resolve_left hnot)
  have hjn : j≠r := by
    intro he
    subst j
    have he:=P.val.injective (hj.symm.trans hm.symm)
    have ht:=gramCircleSlot_injective τ l s b e u he
    fin_cases t <;> norm_num at ht
  have hjr : j=r.rev := by fin_cases j <;> fin_cases r <;> simp_all
  rw [←hj,hjr]

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `h2_anomaly_count` -/

section

/-! # Actual normal-row H₂-to-H₁ anomalies fit the circle budget

The bad physical circles are computed from the SAME actual raw pairing:
a genuine generated-normal source row and an original H₁ receiver.
Fiberwise parity leaves two non-H₂ circles, paying all bad source circles
by the true quotient continuation sum. No independently chosen witnesses
or receiver addresses enter the count.
-/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport
variable {I : Type*} [Fintype I]

noncomputable local instance schurBadH2QuotientFintype {α : Type*} [Finite α]
    (r : Setoid α) : Fintype (Quotient r):=Fintype.ofFinite _

def IsNormalRowH2H1Anomaly (τ : I→ FramedShape) (l : I→ℕ)
    (P : RawPairing τ l (fun _=>0)) (a : Circle τ l) : Prop:=
  ∃(b : I)(q : Fin (τ b).squares)(c : Fin ((τ b).interior+2))
    (h2 : (τ b).edge q c=2),a=.inl ⟨b,c⟩ ∧
      Nat.card {r : Row τ l //Quotient.mk (rowSetoid τ l (fun _=>0) P) r=
        Quotient.mk (rowSetoid τ l (fun _=>0) P) (.inl ⟨b,q⟩)}=2 ∧
      sectorDegree τ l (fun _=>0)
        (P.val (sourceRawSlot τ l (fun _=>0) b q ⟨c,⟨0,by omega⟩⟩)).1=1

omit [Fintype I] in
noncomputable def normalRowH2H1Anomalies (τ : I→ FramedShape) (l : I→ℕ)
    (P : RawPairing τ l (fun _=>0)) : Finset (Circle τ l):=
  Finset.univ.filter (IsNormalRowH2H1Anomaly τ l P)

 omit [Fintype I] in
 theorem normalRowH2H1Anomaly_is_sourceH2 (τ : I→ FramedShape) (l : I→ℕ)
    (P : RawPairing τ l (fun _=>0)) (a : Circle τ l)
    (ha : IsNormalRowH2H1Anomaly τ l P a) : IsSourceH2Circle τ l a:=by
  obtain ⟨b,q,c,h2,rfl,_,_⟩:=ha
  exact ⟨q,h2⟩

 theorem normalRowH2H1Anomalies_card_le_circleContinuation {d m : ℕ}
    (τ : I→ FramedShape) (l : I→ℕ)
    (S : ∀b,Fin (τ b).squares ↪ Fin m) (C : ∀b,Fin ((τ b).interior+2)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d)
    (X : I→ Fin d) (W : SchurSourceProductPairing τ l S C A D (fun b=>(0,X b)))
    (hshape : ∀b,ProperHorizontalShape (τ b)) :
    (normalRowH2H1Anomalies τ l W.val).card≤
      quotientContinuationCost (circleSetoid τ l (fun _=>0) W.val):=by
  classical
  let B:=normalRowH2H1Anomalies τ l W.val
  have hpoint (K : Quotient (circleSetoid τ l (fun _=>0) W.val)) :
      (B.filter (fun c=>Quotient.mk (circleSetoid τ l (fun _=>0) W.val) c=K)).card≤
        (quotientPhysicalSupport (circleSetoid τ l (fun _=>0) W.val) K).card-2:=by
    by_cases hempty : B.filter (fun c=>Quotient.mk (circleSetoid τ l (fun _=>0) W.val) c=K)=∅
    · rw [hempty,Finset.card_empty]
      exact Nat.zero_le _
    obtain ⟨a,ha⟩:=Finset.nonempty_iff_ne_empty.mpr hempty
    obtain ⟨haB,haK⟩:=Finset.mem_filter.mp ha
    obtain ⟨b,q,c,h2,hac,hnormal,h1⟩:=(Finset.mem_filter.mp haB).2
    have h1' : sectorDegree τ l (fun _=>0)
        (W.val.val (sourceSlot τ l (fun b=>(0,X b)) b q ⟨c,⟨0,by omega⟩⟩)).1=1:=by
      change sectorDegree τ l (fun _=>0)
        (W.val.val (sourceSlot τ l (fun b=>(0,X b)) b q ⟨c,⟨0,by omega⟩⟩)).1=1 at h1
      exact h1
    have hb:=normal_source_h2_h1_receiver_atPort_pays_circle_continuation
      τ l S C A D X W hshape b q c h2 ⟨0,by omega⟩ hnormal h1'
    have hcK : Quotient.mk (circleSetoid τ l (fun _=>0) W.val) (.inl ⟨b,c⟩)=K:=by
      rw [←hac]
      exact haK
    rw [hcK] at hb
    have hsub : B.filter (fun c=>Quotient.mk (circleSetoid τ l (fun _=>0) W.val) c=K)⊆
        sourceH2CirclesInClass τ l W.val K:=by
      intro e he
      obtain ⟨heB,heK⟩:=Finset.mem_filter.mp he
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,heK⟩,?_⟩
      exact normalRowH2H1Anomaly_is_sourceH2 τ l W.val e (Finset.mem_filter.mp heB).2
    exact (Finset.card_le_card hsub).trans hb
  have hs:=Finset.sum_card_fiberwise_eq_card_filter B
    (Finset.univ : Finset (Quotient (circleSetoid τ l (fun _=>0) W.val)))
    (Quotient.mk (circleSetoid τ l (fun _=>0) W.val))
  simp only [Finset.mem_univ,Finset.filter_true] at hs
  unfold quotientContinuationCost
  change B.card≤∑K : Quotient (circleSetoid τ l (fun _=>0) W.val),
    ((quotientPhysicalSupport (circleSetoid τ l (fun _=>0) W.val) K).card-2)
  rw [←hs]
  exact Finset.sum_le_sum (fun K _=>hpoint K)

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `row_return_charge` -/

section

/-! # Actual normal Schur row returns consume the retained PT loss

The class relation below is exactly the original Wick-generated row
relation. A return is an actual Gaussian mate in one physical row, with a
two-row generated class. No cross-ladder property is assumed for free rows.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport MatchingEdges MatchingFiber FiniteIncidence
variable {I : Type} [Fintype I]

 omit [Fintype I] in
 theorem rawSlotMatching_row_imageSetoid (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) :
    imageSetoid (rawSlotMatching τ l s P)
      (fun z : GlobalSlots (sectorDegree τ l s)=>factorRow τ l z.1)=rowSetoid τ l s P:=by
  apply le_antisymm
  · apply Setoid.eqvGen_le
    intro a b h
    cases h with
    | edge z=>exact rowSetoid_mate τ l s P z
  · apply Setoid.eqvGen_le
    intro a b h
    cases h with
    | mate z=>exact Relation.EqvGen.rel _ _ (EdgeStep.edge z)

omit [Fintype I] in
noncomputable def schurNormalRowReturnClasses (τ : I→ FramedShape) (l : I→ℕ)
    (P : RawPairing τ l (fun _=>0)) :
    Finset (Quotient (imageSetoid (rawSlotMatching τ l (fun _=>0) P)
      (fun z : GlobalSlots (sectorDegree τ l (fun _=>0))=>factorRow τ l z.1))):=
  normalRowReturnClasses (rawSlotMatching τ l (fun _=>0) P)
    (fun z : GlobalSlots (sectorDegree τ l (fun _=>0))=>factorRow τ l z.1)

 omit [Fintype I] in
 theorem schurOriginalRow_slot_card_four (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (r : Row τ l) :
    Nat.card {z : GlobalSlots (sectorDegree τ l (fun _=>0)) //factorRow τ l z.1=r}=4:=by
  have h:=Nat.card_congr (rowEndpointSlotsEquiv τ l hshape r)
  simpa only [Nat.card_prod,Nat.card_fin] using h.symm

 theorem mem_schurNormalRowReturnClasses_iff (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l (fun _=>0))
    (R : Quotient (imageSetoid (rawSlotMatching τ l (fun _=>0) P)
      (fun z : GlobalSlots (sectorDegree τ l (fun _=>0))=>factorRow τ l z.1))) :
    R∈schurNormalRowReturnClasses τ l P ↔
      Nat.card {r : Row τ l //Quotient.mk _ r=R}=2 ∧
      ∃z : GlobalSlots (sectorDegree τ l (fun _=>0)),Quotient.mk _ (factorRow τ l z.1)=R ∧
        factorRow τ l (P.val z).1=factorRow τ l z.1:=by
  classical
  change R∈normalRowReturnClasses (rawSlotMatching τ l (fun _=>0) P)
    (fun z : GlobalSlots (sectorDegree τ l (fun _=>0))=>factorRow τ l z.1) ↔ _
  simp only [normalRowReturnClasses,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨hR,hdegree,hw⟩
    exact ⟨hR,hw⟩
  · rintro ⟨hR,hw⟩
    exact ⟨hR,fun r _=>schurOriginalRow_slot_card_four τ l hshape r,hw⟩

section Actual
variable {d m : ℕ} (τ : I→ FramedShape) (l : I→ℕ)
  (S : ∀b,Fin (τ b).squares ↪ Fin m) (C : ∀b,Fin ((τ b).interior+2)↪Fin d)
  (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d)
  (X : I→ Fin d) (W : SchurSourceProductPairing τ l S C A D (fun b=>(0,X b)))
  (hshape : ∀b,ProperHorizontalShape (τ b)) (hD : ∀b e,(D b e).1≠(D b e).2)

include S C A D X W hshape hD
 theorem schurNormalRowReturnClasses_card_le_pair_slack :
    (schurNormalRowReturnClasses τ l W.val).card ≤ sourceAngularPairSlack τ l hshape W.val:=by
  let P:=rawSlotMatching τ l (fun _=>0) W.val
  let T:=sourceAngularMatching τ l hshape
  let f : GlobalSlots (sectorDegree τ l (fun _=>0))→ Row τ l:=fun z=>factorRow τ l z.1
  have hTr : ∀z,f (T.val z)=f z:=sourceAngularMatching_row τ l hshape
  have hPT : ∀z,P.val z≠T.val z:=schurEndpoint_no_common_mate τ l S C A D X W hshape hD T hTr
    (sourceAngularMatching_walk_rev τ l hshape)
  have h:=four_mul_normalRowReturns_add_components_le_slots P T hPT f hTr
  rw [schurOriginalSlots_card τ l hshape] at h
  change 4*(schurNormalRowReturnClasses τ l W.val).card+
    4*Nat.card (Quotient (matchingSetoid P ⊔ matchingSetoid T))≤4*Nat.card (Row τ l) at h
  change (schurNormalRowReturnClasses τ l W.val).card≤ Nat.card (Row τ l)-
    Nat.card (Quotient (matchingSetoid P ⊔ matchingSetoid T))
  omega

 theorem schurSource_surviving_component_gap_add_normal_returns (q : ℕ)
    (hcopies : Fintype.card I=2*q)
    (hP : ¬HasSingleRootConstraintComponent τ l (fun _=>0) W.val) :
    (q : ℤ)+1+((schurNormalRowReturnClasses τ l W.val).card : ℤ)≤
      generatedComponentDeficit τ l (fun _=>0) W.val:=by
  have hgap:=schurSource_surviving_component_gap_add_pair_slack τ l S C A D X W hshape hD q hcopies hP
  have hreturns:=schurNormalRowReturnClasses_card_le_pair_slack τ l S C A D X W hshape hD
  omega
end Actual
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end
