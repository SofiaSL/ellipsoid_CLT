import graph.offdiag.schur.normal.h2_factor_alignment
import graph.offdiag.schur.mixed.copy_connectivity
import graph.offdiag.schur.singleton.copy_h2_demand
import graph.offdiag.schur.mixed.row_join_euler

/-!
# Singleton h2 receiver

This module collects the following parts, each in its own section:

- `normal_circle_commutation`: Two-circle generated classes transport both actual mixed ports. Only occupied physical fibers are enumerated. Inactive ghost circles remain in the actual generated quotient and supply no fictitious sl
- `singleton_h2_receiver`: Actual doubled source factors retain their angular pair in every scalar sector. In a genuine singleton copy, a nonlarge mate can only be the active output H₂ factor. An inactive singleton therefore pu
-/

/-! ## `normal_circle_commutation` -/

section

/-! Two-circle generated classes transport both actual mixed ports.
Only occupied physical fibers are enumerated. Inactive ghost circles
remain in the actual generated quotient and supply no fictitious slot. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport MatchingEdges
variable {I : Type} [Fintype I]

omit [Fintype I] in
/-- An internal mate closes the complete two-slot occupied circle, so a
genuine two-circle generated class forces every actual mate to cross. -/
theorem mixedGeneratedTwoCircleClass_mate_crosses (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l s)
    (c : Circle τ l)
    (hnormal : Nat.card {a : Circle τ l //
      Quotient.mk (circleSetoid τ l s P) a=Quotient.mk _ c}=2)
    (z : GlobalSlots (sectorDegree τ l s)) (hz : factorCircle τ l z.1=c) :
    factorCircle τ l (P.val z).1  ≠  c := by
  let K := circleSetoid τ l s P
  let V := {a : Circle τ l //Quotient.mk K a=Quotient.mk K c}
  let v0 : V := ⟨c,rfl⟩
  obtain ⟨v,hv,_⟩ := (Nat.card_eq_two_iff' v0).mp hnormal
  have hv' : v.val  ≠  c := fun h => hv (Subtype.ext h)
  have hrel : K.r v.val c := Quotient.exact v.property
  intro hp
  have hcard : Nat.card {w : GlobalSlots (sectorDegree τ l s) //factorCircle τ l w.1=c}=2 := by
    rw [←hz]
    exact physicalCircleFiber_card_two_mixed_at_slot τ l s hshape z
  have hclosed := two_slot_circle_internal_mate_forces_closed τ l s P c hcard z hz hp
  have hh := circleSetoid_preserves_closed_circle τ l s P c hclosed hrel
  exact hv' ((Iff.of_eq hh).mpr rfl)

omit [Fintype I] in
theorem mixedGeneratedNormalCircle_mate_circle_eq (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l s)
    (c : Circle τ l)
    (hnormal : Nat.card {a : Circle τ l //
      Quotient.mk (circleSetoid τ l s P) a=Quotient.mk _ c}=2)
    (z w : GlobalSlots (sectorDegree τ l s))
    (hz : factorCircle τ l z.1=c) (hw : factorCircle τ l w.1=c) :
    factorCircle τ l (P.val z).1=factorCircle τ l (P.val w).1 := by
  let K := circleSetoid τ l s P
  let V := {a : Circle τ l //Quotient.mk K a=Quotient.mk K c}
  let v0 : V := ⟨c,rfl⟩
  let v1 : V := ⟨factorCircle τ l (P.val z).1,
    (Quotient.sound (circleSetoid_mate τ l s P z)).trans (congrArg (Quotient.mk K) hz)⟩
  let v2 : V := ⟨factorCircle τ l (P.val w).1,
    (Quotient.sound (circleSetoid_mate τ l s P w)).trans (congrArg (Quotient.mk K) hw)⟩
  have h1 : v1  ≠  v0 := by
    intro h
    exact mixedGeneratedTwoCircleClass_mate_crosses τ l s hshape P c hnormal z hz
      (congrArg Subtype.val h)
  have h2 : v2  ≠  v0 := by
    intro h
    exact mixedGeneratedTwoCircleClass_mate_crosses τ l s hshape P c hnormal w hw
      (congrArg Subtype.val h)
  obtain ⟨v,hv,hu⟩ := (Nat.card_eq_two_iff' v0).mp hnormal
  exact congrArg Subtype.val ((hu v1 h1).trans (hu v2 h2).symm)

/-- Actual mixed P commutes with the literal circle other-port matching
on every occupied generated two-circle class. -/
theorem mixedGeneratedNormalCircle_matching_commute (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l s)
    (z : GlobalSlots (sectorDegree τ l s))
    (hnormal : Nat.card {a : Circle τ l //Quotient.mk (circleSetoid τ l s P) a=
      Quotient.mk _ (factorCircle τ l z.1)}=2) :
    P.val ((mixedPhysicalCircleMatching τ l s hshape).val z)=
      (mixedPhysicalCircleMatching τ l s hshape).val (P.val z) := by
  let Q := mixedPhysicalCircleMatching τ l s hshape
  have hc : factorCircle τ l (P.val (Q.val z)).1=factorCircle τ l (P.val z).1 :=
    (mixedGeneratedNormalCircle_mate_circle_eq τ l s hshape P (factorCircle τ l z.1)
      hnormal z (Q.val z) rfl (mixedPhysicalCircleMate_spec τ l s hshape z).1).symm
  have he := (mixedPhysicalCircleMate_spec τ l s hshape (P.val z)).2.2 (P.val (Q.val z)) hc
  rcases he with he|he
  · exact False.elim (Q.property.2 z (P.val.injective he))
  · exact he

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `singleton_h2_receiver` -/

section

/-! Actual doubled source factors retain their angular pair in every
scalar sector. In a genuine singleton copy, a nonlarge mate can only be
the active output H₂ factor. An inactive singleton therefore puts every
original H₂ port in a true large PT component. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport MatchingEdges
variable {I : Type} [Fintype I]

 omit [Fintype I] in
 theorem mixedAngularMatching_sourceH2_factor (τ : I→ FramedShape) (l : I→ℕ)
    (s : I→ Fin 2) (hshape : ∀b,ProperHorizontalShape (τ b)) (b : I)
    (q : Fin (τ b).squares) (c : Fin ((τ b).interior+2))
    (h2 : (τ b).edge q c=2) (j : Fin 2) :
    ((mixedAngularMatching τ l s hshape).val
      (sourceRawSlot τ l s b q ⟨c,Fin.cast h2.symm j⟩)).1=
        (Sum.inl ⟨b,Sum.inl (Sum.inl (q,c))⟩ : Factor τ l):=by
  let z:=sourceRawSlot τ l s b q ⟨c,Fin.cast h2.symm j⟩
  have hz : activeSlotInclusion τ l s z=
      sourceRawSlot τ l (fun _=>0) b q ⟨c,Fin.cast h2.symm j⟩:=rfl
  have h:=congrArg Sigma.fst (activeSlotInclusion_mixedAngularMate τ l s hshape z)
  rw [hz] at h
  exact h.trans (sourceAngularMatching_sourceH2_factor τ l hshape b q c h2 j)

section Actual
variable {d m : ℕ} (τ : I→ FramedShape) (l : I→ℕ)
  (S : ∀b,Fin (τ b).squares ↪ Fin m) (C : ∀b,Fin ((τ b).interior+2)↪Fin d)
  (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d)
  (x : VerticalDiagonalMixedRootWick.Assignment I d)
  (W : SchurSourceProductPairing τ l S C A D x)
  (hshape : ∀b,ProperHorizontalShape (τ b)) (hD : ∀b e,(D b e).1≠(D b e).2)
include S C A D x W hshape hD

 theorem mixedSourceH2_mate_active_degree_two_of_not_large (b : I)
    (q : Fin (τ b).squares) (c : Fin ((τ b).interior+2))
    (h2 : (τ b).edge q c=2) (j : Fin 2)
    (hn : sourceRawSlot τ l (fun b=>(x b).1) b q ⟨c,Fin.cast h2.symm j⟩∉largePairSlots
      (rawSlotMatching τ l (fun b=>(x b).1) W.val)
        (mixedAngularMatching τ l (fun b=>(x b).1) hshape)) :
    sectorDegree τ l (fun _=>0)
      (W.val.val (sourceRawSlot τ l (fun b=>(x b).1) b q ⟨c,Fin.cast h2.symm j⟩)).1=2:=by
  let s:=fun b=>(x b).1
  let X:=fun b=>(x b).2
  let z:=sourceRawSlot τ l s b q ⟨c,Fin.cast h2.symm j⟩
  let T:=mixedAngularMatching τ l s hshape
  have hcomm:=pairMatchings_commute_of_not_mem_largePairSlots
    (rawSlotMatching τ l s W.val) T
      (mixedAngular_no_common_mate τ l S C A D x W hshape hD) z hn
  change W.val.val (T.val z)=T.val (W.val.val z) at hcomm
  have hTz : (T.val z).1=z.1:=
    mixedAngularMatching_sourceH2_factor τ l s hshape b q c h2 j
  have hcoord :
      (VerticalDiagonalMixedRootWick.coordinate (schurSourceProductCoordinate τ l S C A D)
        (fun b=>A b 0) x (T.val (W.val.val z)).1).2=
      (VerticalDiagonalMixedRootWick.coordinate (schurSourceProductCoordinate τ l S C A D)
        (fun b=>A b 0) x (W.val.val z).1).2:=by
    rw [←hcomm]
    exact (congrArg Prod.snd (W.property (T.val z))).trans
      ((congrArg (fun f : Factor τ l=>
        (VerticalDiagonalMixedRootWick.coordinate (schurSourceProductCoordinate τ l S C A D)
          (fun b=>A b 0) x f).2) hTz).trans
        (congrArg Prod.snd (W.property z)).symm)
  let y:=activeSlotInclusion τ l s (W.val.val z)
  have hTy : ((sourceAngularMatching τ l hshape).val y).1=(T.val (W.val.val z)).1:=
    (congrArg Sigma.fst (activeSlotInclusion_mixedAngularMate τ l s hshape (W.val.val z))).symm
  have hc : circleLabel τ l C D x (factorCircle τ l (T.val (W.val.val z)).1)=
      circleLabel τ l C D x (factorCircle τ l (W.val.val z).1):=
    (congrArg Prod.snd (labels_factor τ l S C A D x _)).trans
      (hcoord.trans (congrArg Prod.snd (labels_factor τ l S C A D x _)).symm)
  have hc0 : circleLabel τ l C D (fun b=>(0,X b))
      (factorCircle τ l ((sourceAngularMatching τ l hshape).val y).1)=
        circleLabel τ l C D (fun b=>(0,X b)) (factorCircle τ l y.1):=by
    rw [hTy]
    exact hc
  exact equal_angular_columns_forces_degree_two τ l S C A D X hshape hD y hc0

 theorem mixedSingletonCopy_sourceH2_mate_root (b : I)
    (hcard : Nat.card (OriginalCopyFiber τ l (fun b=>(x b).1) W.val b)=1)
    (q : Fin (τ b).squares) (c : Fin ((τ b).interior+2))
    (h2 : (τ b).edge q c=2) (j : Fin 2)
    (hn : sourceRawSlot τ l (fun b=>(x b).1) b q ⟨c,Fin.cast h2.symm j⟩∉largePairSlots
      (rawSlotMatching τ l (fun b=>(x b).1) W.val)
        (mixedAngularMatching τ l (fun b=>(x b).1) hshape)) :
    (W.val.val (sourceRawSlot τ l (fun b=>(x b).1) b q ⟨c,Fin.cast h2.symm j⟩)).1=Sum.inr b:=by
  let z:=sourceRawSlot τ l (fun b=>(x b).1) b q ⟨c,Fin.cast h2.symm j⟩
  have hdeg:=mixedSourceH2_mate_active_degree_two_of_not_large τ l S C A D x W hshape hD b q c h2 j hn
  have hcopy:=originalSingletonCopy_mate_closed τ l (fun b=>(x b).1) W.val b hcard z rfl
  rcases sectorDegree_two_cases τ l (W.val.val z).1 hdeg with
    ⟨a,q',c',hf,ha⟩ | ⟨a,hf⟩
  · have hne:=source_slot_source_mate_copy_ne τ l S C A D x W
      b q ⟨c,Fin.cast h2.symm j⟩ a q' c' hf
    have hc : a=b:=(congrArg (factorCopy τ l) hf).symm.trans hcopy
    exact False.elim (hne hc)
  · have hc : a=b:=(congrArg (factorCopy τ l) hf).symm.trans hcopy
    exact hf.trans (congrArg Sum.inr hc)

 theorem inactiveSingletonCopy_sourceH2_large (b : I)
    (hcard : Nat.card (OriginalCopyFiber τ l (fun b=>(x b).1) W.val b)=1)
    (hinactive : (x b).1≠0)
    (q : Fin (τ b).squares) (c : Fin ((τ b).interior+2))
    (h2 : (τ b).edge q c=2) (j : Fin 2) :
    sourceRawSlot τ l (fun b=>(x b).1) b q ⟨c,Fin.cast h2.symm j⟩∈largePairSlots
      (rawSlotMatching τ l (fun b=>(x b).1) W.val)
        (mixedAngularMatching τ l (fun b=>(x b).1) hshape):=by
  by_contra hn
  let z:=sourceRawSlot τ l (fun b=>(x b).1) b q ⟨c,Fin.cast h2.symm j⟩
  have hf:=mixedSingletonCopy_sourceH2_mate_root τ l S C A D x W hshape hD b hcard q c h2 j hn
  have hkeep:=activeSlotInclusion_keep τ l (fun b=>(x b).1) (W.val.val z) b hf
  exact hinactive hkeep

end Actual
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end
