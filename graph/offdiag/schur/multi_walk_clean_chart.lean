import graph.finite.exceptional_count
import graph.offdiag.schur.normal.h2_factor_alignment
import graph.offdiag.schur.gram.neighbor_transport
import graph.stationary.one_walk_clean_raw
import graph.offdiag.schur.stationary.source
import graph.offdiag.schur.mixed.singleton_circle
import graph.offdiag.schur.mixed.scalar_excess_charges
import graph.offdiag.schur.angular_pair_slack_charge
import graph.offdiag.schur.tracefree_sector_sum
import graph.multi.walk.clean.ends
import graph.offdiag.schur.clean.partner_transport

/-!
# Multi walk clean chart

This module collects the following parts, each in its own section:

- `circle_cut_capacity`: Genuine circle cut mixing consumes generated continuation
- `same_walk_clean_raw`: The literal same-walk two-gap clean raw primitive in the genuine coupled Schur factor model. Every retained source/output factor is present, and fixed-chart recovery includes the whole original lower 
- `reduced_continuation_charge`: Actual joint continuation charges once literal singleton rows and one-edge loops have been removed. These are concrete structural predicates; every counted continuation is computed from the true origi
- `multi_walk_clean_chart`: The shared source model computes exactly the original Schur clean cells and their actual involution. No relabeling of a source color is assumed: both statements follow from the full original slot equi
-/

/-! ## `circle_cut_capacity` -/

section

/-! # Genuine circle cut mixing consumes generated continuation

An actual physical circle has two original ports. If one mate is
internal both ports close internally, so that circle cannot see both
sides of a literal-copy cut. The mixed circles therefore embed in the
Boolean mixed vertices of their actual generated circle fiber.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport FiniteMateContinuation
variable {I : Type*} [Fintype I]

noncomputable local instance schurCutCircleQuotientFintype {α : Type*} [Finite α]
    (r : Setoid α) : Fintype (Quotient r):=Fintype.ofFinite _

def circleMateCutMixed (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) (cut : I→ Bool) (c : Circle τ l) : Prop:=
  ∃z w : GlobalSlots (sectorDegree τ l s),
    factorCircle τ l z.1=c ∧factorCircle τ l w.1=c ∧
      cut (factorCopy τ l (P.val z).1)≠cut (factorCopy τ l (P.val w).1)

omit [Fintype I] in
/-- A mixed circle has no internal mate; this is derived from its actual
original two-port involution, including every source boundary circle. -/
theorem circleMateCutMixed_mate_ne (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b))
    (P : RawPairing τ l (fun _=>0)) (cut : I→ Bool) (c : Circle τ l)
    (hmixed : circleMateCutMixed τ l (fun _=>0) P cut c)
    (z : GlobalSlots (sectorDegree τ l (fun _=>0)))
    (hz : factorCircle τ l z.1=c) : factorCircle τ l (P.val z).1≠c:=by
  intro hp
  have hclosed:=two_slot_circle_internal_mate_forces_closed τ l (fun _=>0) P c
    (physicalCircleFiber_card_two τ l hshape c) z hz hp
  obtain ⟨u,v,hu,hv,huv⟩:=hmixed
  have he : factorCopy τ l (P.val u).1=factorCopy τ l (P.val v).1:=by
    rw [←circleCopy_factorCircle,←circleCopy_factorCircle,hclosed u hu,hclosed v hv]
  exact huv (congrArg cut he)

/-- The whole actual circle-fiber continuation budget, with no supplied
normality or crossing relation. -/
theorem circleMateCutMixed_fiber_capacity (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b))
    (P : RawPairing τ l (fun _=>0)) (cut : I→ Bool)
    (Q : Quotient (circleSetoid τ l (fun _=>0) P)) :
    Nat.card {c : Circle τ l //
      Quotient.mk (circleSetoid τ l (fun _=>0) P) c=Q ∧
        circleMateCutMixed τ l (fun _=>0) P cut c}≤
      2*(Nat.card {c : Circle τ l //
        Quotient.mk (circleSetoid τ l (fun _=>0) P) c=Q}-2):=by
  classical
  let V:={c : Circle τ l //Quotient.mk (circleSetoid τ l (fun _=>0) P) c=Q}
  let color : V→ Bool:=fun c=>cut (circleCopy τ l c.val)
  let M:={c : Circle τ l //Quotient.mk (circleSetoid τ l (fun _=>0) P) c=Q ∧
    circleMateCutMixed τ l (fun _=>0) P cut c}
  have hm (c : M) : SeesTwoOtherColors color (⟨c.val,c.property.1⟩ : V):=by
    obtain ⟨z,w,hz,hw,hzw⟩:=c.property.2
    have hzQ : Quotient.mk (circleSetoid τ l (fun _=>0) P)
        (factorCircle τ l (P.val z).1)=Q:=by
      exact (Quotient.sound (circleSetoid_mate τ l (fun _=>0) P z)).trans
        ((congrArg (Quotient.mk (circleSetoid τ l (fun _=>0) P)) hz).trans c.property.1)
    have hwQ : Quotient.mk (circleSetoid τ l (fun _=>0) P)
        (factorCircle τ l (P.val w).1)=Q:=by
      exact (Quotient.sound (circleSetoid_mate τ l (fun _=>0) P w)).trans
        ((congrArg (Quotient.mk (circleSetoid τ l (fun _=>0) P)) hw).trans c.property.1)
    refine ⟨⟨factorCircle τ l (P.val z).1,hzQ⟩,
      ⟨factorCircle τ l (P.val w).1,hwQ⟩,?_,?_,?_⟩
    · intro he
      exact circleMateCutMixed_mate_ne τ l hshape P cut c.val c.property.2 z hz
        (congrArg Subtype.val he)
    · intro he
      exact circleMateCutMixed_mate_ne τ l hshape P cut c.val c.property.2 w hw
        (congrArg Subtype.val he)
    · simpa only [color,circleCopy_factorCircle] using hzw
  let f : M→{c : V // SeesTwoOtherColors color c}:=fun c=>⟨⟨c.val,c.property.1⟩,hm c⟩
  have hi : Function.Injective f:=by
    intro c e he
    exact Subtype.ext (congrArg (fun a=>a.val.val) he)
  exact (Nat.card_le_card_of_injective f hi).trans (seesTwoOtherColors_card_le color)

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `same_walk_clean_raw` -/

section

/-! The literal same-walk two-gap clean raw primitive in the genuine
coupled Schur factor model. Every retained source/output factor is
present, and fixed-chart recovery includes the whole original lower raw
word and the common orientation. No sample-kernel or deficit is assumed. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
open InitialWrapHermite
variable {I : Type} [Fintype I] {n : ℕ}

noncomputable def sameWalkCleanSlotEquiv (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (b : I) (L : FiniteDoubleGap.Layout n) :
    GlobalSlots (StationaryGramSource.degree (retainedDegree τ l s b) n) ⊕ GramWickSlot 2 ≃
      GlobalSlots (sectorDegree τ (setLength l b (n+2)) s) :=
  (StationaryGramSource.cleanSlotEquiv (retainedDegree τ l s b) L).trans (slotEquiv τ l s b (n+2))

omit [Fintype I] in
noncomputable def sameWalkCleanRaw (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (b : I) (L : FiniteDoubleGap.Layout n) (side : Fin 2 → Fin 2) (π : Equiv.Perm (Fin 2))
    (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n) :
    RawPairing τ (setLength l b (n+2)) s :=
  rawPairingEquiv τ l s b (n+2) (StationaryGramSource.cleanRawInsert (retainedDegree τ l s b) L side π P)

 theorem sameWalkCleanRaw_old (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (b : I) (L : FiniteDoubleGap.Layout n) (side : Fin 2 → Fin 2) (π : Equiv.Perm (Fin 2))
    (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n)
    (z : GlobalSlots (StationaryGramSource.degree (retainedDegree τ l s b) n)) :
    (sameWalkCleanRaw τ l s b L side π P).val (sameWalkCleanSlotEquiv τ l s b L (.inl z))=
      sameWalkCleanSlotEquiv τ l s b L (.inl (P.val z)) := by
  exact (rawPairingEquiv_mate τ l s b (n+2)
    (StationaryGramSource.cleanRawInsert (retainedDegree τ l s b) L side π P)
    (StationaryGramSource.cleanSlotEquiv (retainedDegree τ l s b) L (.inl z))).trans
      (congrArg (slotEquiv τ l s b (n+2))
        (StationaryGramSource.cleanRawInsert_old (retainedDegree τ l s b) L side π P z))

 theorem sameWalkCleanRaw_new (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (b : I) (L : FiniteDoubleGap.Layout n) (side : Fin 2 → Fin 2) (π : Equiv.Perm (Fin 2))
    (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n) (z : GramWickSlot 2) :
    (sameWalkCleanRaw τ l s b L side π P).val (sameWalkCleanSlotEquiv τ l s b L (.inr z))=
      sameWalkCleanSlotEquiv τ l s b L (.inr ((gramCorePathNewRawPairing side π).val z)) := by
  exact (rawPairingEquiv_mate τ l s b (n+2)
    (StationaryGramSource.cleanRawInsert (retainedDegree τ l s b) L side π P)
    (StationaryGramSource.cleanSlotEquiv (retainedDegree τ l s b) L (.inr z))).trans
      (congrArg (slotEquiv τ l s b (n+2))
        (StationaryGramSource.cleanRawInsert_new (retainedDegree τ l s b) L side π P z))

 theorem sameWalkCleanRaw_data_injective (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (b : I) (L : FiniteDoubleGap.Layout n) (side : Fin 2 → Fin 2) :
    Function.Injective (fun X : Equiv.Perm (Fin 2) × StationaryGramSource.RawPairing (retainedDegree τ l s b) n=>
      sameWalkCleanRaw τ l s b L side X.1 X.2) := by
  intro X Y h
  apply StationaryGramSource.cleanRawInsert_data_injective (retainedDegree τ l s b) L side
  exact (rawPairingEquiv τ l s b (n+2)).injective h

 theorem sameWalkCleanSlotEquiv_source (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (b : I) (L : FiniteDoubleGap.Layout n) (f : RetainedFactor τ l b) (u : Fin (retainedDegree τ l s b f)) :
    sameWalkCleanSlotEquiv τ l s b L (.inl ⟨.inl f,u⟩)=slotEquiv τ l s b (n+2) ⟨.inl f,u⟩ := by
  change slotEquiv τ l s b (n+2) (StationaryGramSource.cleanSlotEquiv _ L (.inl ⟨.inl f,u⟩))=_
  rw [StationaryGramSource.cleanSlotEquiv_source]

noncomputable def sameWalkCleanActualRaw (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (b : I) (L : FiniteDoubleGap.Layout n) (side : Fin 2 → Fin 2) (π : Equiv.Perm (Fin 2))
    (P : RawPairing τ (setLength l b n) s) : RawPairing τ (setLength l b (n+2)) s :=
  sameWalkCleanRaw τ l s b L side π ((rawPairingEquiv τ l s b n).symm P)

 theorem sameWalkCleanActualRaw_data_injective (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (b : I) (L : FiniteDoubleGap.Layout n) (side : Fin 2 → Fin 2) :
    Function.Injective (fun X : Equiv.Perm (Fin 2) × RawPairing τ (setLength l b n) s=>
      sameWalkCleanActualRaw τ l s b L side X.1 X.2) := by
  intro X Y h
  dsimp only [sameWalkCleanActualRaw] at h
  have hm : (X.1,(rawPairingEquiv τ l s b n).symm X.2)=
      (Y.1,(rawPairingEquiv τ l s b n).symm Y.2) :=
    @sameWalkCleanRaw_data_injective I _ n τ l s b L side
      (X.1,(rawPairingEquiv τ l s b n).symm X.2)
      (Y.1,(rawPairingEquiv τ l s b n).symm Y.2) h
  apply Prod.ext
  · exact congrArg (fun Z : Equiv.Perm (Fin 2) ×
      StationaryGramSource.RawPairing (retainedDegree τ l s b) n=>Z.1) hm
  · exact (rawPairingEquiv τ l s b n).symm.injective (congrArg (fun Z : Equiv.Perm (Fin 2) ×
      StationaryGramSource.RawPairing (retainedDegree τ l s b) n=>Z.2) hm)

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end

/-! ## `reduced_continuation_charge` -/

section

/-! Actual joint continuation charges once literal singleton rows and
one-edge loops have been removed. These are concrete structural
predicates; every counted continuation is computed from the true original
mate-generated quotients. Scalar and trace-free source gains are retained
separately. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph

 theorem quotientSingletonClasses_eq_empty_of_no_singletons {V : Type*} [Fintype V]
    (r : Setoid V) (h : ∀ a : V,∃ b : V,b≠a ∧r.r b a) :
    quotientSingletonClasses r=∅:=by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro q hq
  have hs : (quotientPhysicalSupport r q).card=1:=(Finset.mem_filter.mp hq).2
  have hc : ∀ b : V,r.r b q.out → b=q.out:=
    (quotientPhysicalSupport_card_one_iff r q.out).mp (by rw [Quotient.out_eq];exact hs)
  obtain ⟨b,hb,he⟩:=h q.out
  exact hb (hc b he)

namespace CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport MatchingEdges MatchingFiber
variable {I : Type} [Fintype I]

noncomputable def NoSingletonPhysicalRows (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (P : RawPairing τ l s) : Prop:=
  ∀ a : Row τ l,∃ b : Row τ l,b≠a ∧(rowSetoid τ l s P).r b a

 theorem mixedRawDimensionDeficit_continuation_identity (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (P : RawPairing τ l s) (hshape : ∀ b,ProperHorizontalShape (τ b)) :
    2*mixedRawDimensionDeficit τ l s P=
      2*(quotientContinuationCost (rowSetoid τ l s P) : ℤ)+
        (quotientContinuationCost (circleSetoid τ l s P) : ℤ)-
          2*((quotientSingletonClasses (rowSetoid τ l s P)).card : ℤ)-
            ((quotientSingletonClasses (circleSetoid τ l s P)).card : ℤ):=by
  have hc:=generatedComponentDeficit_continuation_identity τ l s P hshape
  have hd : generatedComponentDeficit τ l s P=mixedRawDimensionDeficit τ l s P+
      ((rootConstraintComponents τ l s P).card : ℤ)+1:=by
    unfold generatedComponentDeficit mixedRawDimensionDeficit
    rw [schurPhysicalRow_card]
    ring
  rw [hd] at hc
  omega

 theorem mixed_reduced_continuation_le_sixty_two_excess {d m : ℕ}
    (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (S : ∀ b,Fin (τ b).squares ↪ Fin m) (C : ∀ b,Fin ((τ b).interior+2) ↪ Fin d)
    (A : ∀ b,Fin (l b+1) → Fin m) (D : ∀ b,Fin (l b) → Fin d×Fin d)
    (X : I → Fin d) (W : SchurSourceProductPairing τ l S C A D (fun b => (s b,X b)))
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hD : ∀ b e,(D b e).1≠(D b e).2)
    (hrows : NoSingletonPhysicalRows τ l s W.val)
    (hloop : ∀ b (e : Fin (l b)),¬GramInternalLoop τ l s W.val b e)
    (q : ℕ) (hcopies : Fintype.card I=2*q) :
    2*(quotientContinuationCost (rowSetoid τ l s W.val) : ℤ)+
      (quotientContinuationCost (circleSetoid τ l s W.val) : ℤ)≤
        62*(mixedRawDimensionDeficit τ l s W.val+(q : ℤ)):=by
  have hc:=mixed_singletonCircles_card_le_largePairSlots_add_inactive τ l s S C A D X W hshape hD hloop
  have hi:=mixedRawDimensionDeficit_continuation_identity τ l s W.val hshape
  have hr:=quotientSingletonClasses_eq_empty_of_no_singletons (rowSetoid τ l s W.val) hrows
  rw [hr,Finset.card_empty] at hi
  have hL:=mixedLargePairSlots_card_le_ten_slack τ l S C A D (fun b => (s b,X b)) W hshape hD
  have ht:=mixedRawDimensionDeficit_twice_q_gap τ l S C A D (fun b => (s b,X b)) W hshape hD q hcopies
  have hI : Nat.card {b : I //s b≠0}≤2*q:=by
    have hh:=Nat.card_le_card_of_injective (Subtype.val : {b : I //s b≠0} → I) Subtype.val_injective
    simpa only [Nat.card_eq_fintype_card,hcopies] using hh
  change ((largePairSlots (rawSlotMatching τ l s W.val)
    (mixedAngularMatching τ l s hshape)).card : ℤ)≤
      10*mixedPairSlackTwice τ l s hshape W.val at hL
  change mixedPairSlackTwice τ l s hshape W.val≤
    6*(mixedRawDimensionDeficit τ l s W.val+(q : ℤ)) at ht
  omega

 omit [Fintype I] in
 theorem mixedAngularMatching_all_active (τ : I → FramedShape) (l : I → ℕ)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) :
    mixedAngularMatching τ l (fun _ => 0) hshape=sourceAngularMatching τ l hshape:=by
  apply Subtype.ext
  apply Equiv.ext
  intro z
  have hi (w : GlobalSlots (sectorDegree τ l (fun _ => 0))) : activeSlotInclusion τ l (fun _ => 0) w=w:=by
    rcases w with ⟨f,u⟩
    rfl
  have he:=activeSlotInclusion_mixedAngularMate τ l (fun _ => 0) hshape z
  change mixedAngularMate τ l (fun _ => 0) hshape z=(sourceAngularMatching τ l hshape).val z
  simpa only [hi] using he

 theorem sourceAngularPairSlack_eq_half_mixedTwice {d m : ℕ}
    (τ : I → FramedShape) (l : I → ℕ)
    (S : ∀ b,Fin (τ b).squares ↪ Fin m) (C : ∀ b,Fin ((τ b).interior+2) ↪ Fin d)
    (A : ∀ b,Fin (l b+1) → Fin m) (D : ∀ b,Fin (l b) → Fin d×Fin d)
    (X : I → Fin d) (W : SchurSourceProductPairing τ l S C A D (fun b => (0,X b)))
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hD : ∀ b e,(D b e).1≠(D b e).2) :
    mixedPairSlackTwice τ l (fun _ => 0) hshape W.val=
      2*(sourceAngularPairSlack τ l hshape W.val : ℤ):=by
  have hn:=schurPT_classes_le_physicalRows τ l S C A D X W hshape hD
    (sourceAngularMatching τ l hshape) (sourceAngularMatching_row τ l hshape)
    (sourceAngularMatching_walk_rev τ l hshape)
  have hz : Nat.card {b : I //(fun _ : I => (0 : Fin 2)) b≠0}=0:=by
    apply Nat.card_eq_zero.mpr
    exact Or.inl ⟨fun b => b.property rfl⟩
  unfold mixedPairSlackTwice mixedPairComponentCount sourceAngularPairSlack
  rw [mixedAngularMatching_all_active,hz,Nat.cast_sub hn]
  ring

 theorem tracefree_reduced_continuation_le_twenty_two_excess {d m : ℕ}
    (τ : I → FramedShape) (l : I → ℕ)
    (S : ∀ b,Fin (τ b).squares ↪ Fin m) (C : ∀ b,Fin ((τ b).interior+2) ↪ Fin d)
    (A : ∀ b,Fin (l b+1) → Fin m) (D : ∀ b,Fin (l b) → Fin d×Fin d)
    (X : I → Fin d) (W : SchurSourceProductPairing τ l S C A D (fun b => (0,X b)))
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hD : ∀ b e,(D b e).1≠(D b e).2)
    (hrows : NoSingletonPhysicalRows τ l (fun _ => 0) W.val)
    (hloop : ∀ b (e : Fin (l b)),¬GramInternalLoop τ l (fun _ => 0) W.val b e)
    (q : ℕ) (hcopies : Fintype.card I=2*q)
    (hP : ¬HasSingleRootConstraintComponent τ l (fun _ => 0) W.val) :
    2*(quotientContinuationCost (rowSetoid τ l (fun _ => 0) W.val) : ℤ)+
      (quotientContinuationCost (circleSetoid τ l (fun _ => 0) W.val) : ℤ)≤
        22*(generatedComponentDeficit τ l (fun _ => 0) W.val-(q : ℤ)-1):=by
  have hc:=mixed_singletonCircles_card_le_largePairSlots_add_inactive
    τ l (fun _ => 0) S C A D X W hshape hD hloop
  have hi:=generatedComponentDeficit_continuation_identity τ l (fun _ => 0) W.val hshape
  have hr:=quotientSingletonClasses_eq_empty_of_no_singletons
    (rowSetoid τ l (fun _ => 0) W.val) hrows
  rw [hr,Finset.card_empty] at hi
  have hz : Nat.card {b : I //(fun _ : I => (0 : Fin 2)) b≠0}=0:=by
    apply Nat.card_eq_zero.mpr
    exact Or.inl ⟨fun b => b.property rfl⟩
  rw [hz] at hc
  have hL:=mixedLargePairSlots_card_le_ten_slack τ l S C A D (fun b => (0,X b)) W hshape hD
  have he:=sourceAngularPairSlack_eq_half_mixedTwice τ l S C A D X W hshape hD
  rw [he] at hL
  dsimp only at hL
  have hs:=schurSource_component_deficit_ge_copies_pair_slack_sub_roots τ l S C A D X W hshape hD
  have hg:=rootConstraintComponents_card_le_half τ l (fun _ => 0) W.val hP
  rw [hcopies] at hs hg
  omega

end CompressedLiftGram.SchurSourcePhysical
end EllipsoidFitting.Graph

end

/-! ## `multi_walk_clean_chart` -/

section

/-! The shared source model computes exactly the original Schur clean
cells and their actual involution. No relabeling of a source color is
assumed: both statements follow from the full original slot equivalence. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.MultiWalkChart
open InitialWrapHermite
variable {I : Type} [Fintype I]

omit [Fintype I] in
theorem slotEquiv_gramSlot (τ : I → FramedShape) (s : I → Fin 2) (l : I → ℕ)
    (e : MultiWalkSource.Edge l) (u t : Fin 2) :
    slotEquiv τ s l (MultiWalkSource.gramSlot (sourceDegree τ s) l e u t)=
      gramEdgeSlot τ l s e u t := rfl

omit [Fintype I] in
theorem cleanPartner_iff (τ : I → FramedShape) (s : I → Fin 2) (l : I → ℕ)
    (P : MultiWalkSource.RawPairing (sourceDegree τ s) l) (a b : MultiWalkSource.Edge l) :
    MultiWalkSource.CleanPartner (sourceDegree τ s) l P a b ↔
      CleanGramPartner τ l s (rawPairingEquiv τ s l P) a b := by
  constructor
  · rintro ⟨hne,π,η,h⟩
    refine ⟨hne,π,η,?_⟩
    intro u t
    have hh:=rawPairingEquiv_mate τ s l P (MultiWalkSource.gramSlot (sourceDegree τ s) l a u t)
    rw [slotEquiv_gramSlot,h u t,slotEquiv_gramSlot] at hh
    exact hh
  · rintro ⟨hne,π,η,h⟩
    refine ⟨hne,π,η,?_⟩
    intro u t
    have hh:=rawPairingEquiv_mate τ s l P (MultiWalkSource.gramSlot (sourceDegree τ s) l a u t)
    rw [slotEquiv_gramSlot] at hh
    exact (slotEquiv τ s l).injective
      (hh.symm.trans ((h u t).trans (slotEquiv_gramSlot τ s l b (π u) (η t)).symm))

noncomputable def cleanEdgeEquiv (τ : I → FramedShape) (s : I → Fin 2) (l : I → ℕ)
    (P : MultiWalkSource.RawPairing (sourceDegree τ s) l) :
    MultiWalkSource.CleanEdge (sourceDegree τ s) l P ≃
      CleanGramEdge τ l s (rawPairingEquiv τ s l P) :=
  Equiv.subtypeEquivRight (fun a => exists_congr (fun b => cleanPartner_iff τ s l P a b))

omit [Fintype I] in
theorem cleanEdgeEquiv_val (τ : I → FramedShape) (s : I → Fin 2) (l : I → ℕ)
    (P : MultiWalkSource.RawPairing (sourceDegree τ s) l)
    (a : MultiWalkSource.CleanEdge (sourceDegree τ s) l P) :
    (cleanEdgeEquiv τ s l P a).val=a.val := rfl

omit [Fintype I] in
theorem cleanEdgeEquiv_mate (τ : I → FramedShape) (s : I → Fin 2) (l : I → ℕ)
    (P : MultiWalkSource.RawPairing (sourceDegree τ s) l)
    (a : MultiWalkSource.CleanEdge (sourceDegree τ s) l P) :
    cleanEdgeEquiv τ s l P (MultiWalkSource.cleanMate (sourceDegree τ s) l P a)=
      cleanGramEdgeMate τ l s (rawPairingEquiv τ s l P) (cleanEdgeEquiv τ s l P a) := by
  apply Subtype.ext
  exact CleanGramPartner.unique τ l s (rawPairingEquiv τ s l P)
    ((cleanPartner_iff τ s l P _ _).mp (MultiWalkSource.cleanMate_relation (sourceDegree τ s) l P a))
    (cleanGramEdgeMate_relation τ l s (rawPairingEquiv τ s l P) (cleanEdgeEquiv τ s l P a))

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.MultiWalkChart

end
