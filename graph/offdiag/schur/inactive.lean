import graph.offdiag.schur.mixed.scalar_excess_charges
import graph.two.slot_row_mate_recovery
import graph.two.matching

/-!
# Inactive

This module collects the following parts, each in its own section:

- `root_receiver`: A generated-normal inactive output root outside large PT can only receive another inactive original root. A quartic receiver would give a six-slot row class containing a four-slot PT component, leavin
- `seed_record`: The actual normal inactive root record uses only original-copy addresses. One true entering mate recovers both ports of every such row. The entire varying record has at most (2K+1)^K choices, independ
- `raw_seed_record`: A canonical inactive seed code defined solely from the original raw matching. Numerical witnesses prove that normal inactive roots are in its actual domain; they are not part of the code or its recove
-/

/-! ## `root_receiver` -/

section

/-! A generated-normal inactive output root outside large PT can only
receive another inactive original root. A quartic receiver would give a
six-slot row class containing a four-slot PT component, leaving an
impossible two-slot component. Thus its literal receiver alphabet is 2K,
independently of every free walk length. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MatchingEdges
open MatchingFiber FiniteIncidence
variable {V Y : Type*} [Fintype V] [Fintype Y]

omit [Fintype V] [Fintype Y] in
private theorem twoSlotRow_mate_ne (P T : Wick.Pairing (id : V→ V))
    (hPT : ∀z,P.val z≠T.val z) (f : V→ Y) (hT : ∀z,f (T.val z)=f z)
    (z : V) (hcard : Nat.card {v : V //f v=f z}=2) : f (P.val z)≠f z:=by
  intro hself
  let A:={v : V //f v=f z}
  let a0 : A:=⟨z,rfl⟩
  let aP : A:=⟨P.val z,hself⟩
  let aT : A:=⟨T.val z,hT z⟩
  have hp : aP≠a0:=fun h=>P.property.2 z (congrArg Subtype.val h)
  have ht : aT≠a0:=fun h=>T.property.2 z (congrArg Subtype.val h)
  obtain ⟨a,ha,hu⟩:=(Nat.card_eq_two_iff' a0).mp hcard
  exact hPT z (congrArg Subtype.val ((hu aP hp).trans (hu aT ht).symm))

 theorem normalTwoRow_twoSlot_receiver_not_quartic
    (P T : Wick.Pairing (id : V→ V)) (hPT : ∀z,P.val z≠T.val z)
    (f : V→ Y) (hT : ∀z,f (T.val z)=f z) (z : V)
    (hR : Nat.card {a : Y //Quotient.mk (imageSetoid P f) a=
      Quotient.mk (imageSetoid P f) (f z)}=2)
    (hz : Nat.card {v : V //f v=f z}=2)
    (hfour : matchingPairComponentCard P T (Quotient.mk (pairSetoid P T) z)=4) :
    Nat.card {v : V //f v=f (P.val z)}≠4:=by
  intro hquartic
  let R:=Quotient.mk (imageSetoid P f) (f z)
  let L : V→ Quotient (imageSetoid P f):=fun v=>Quotient.mk _ (f v)
  have hLP (v : V) : L (P.val v)=L v:=Quotient.sound (Relation.EqvGen.rel _ _ (EdgeStep.edge v))
  have hLT (v : V) : L (T.val v)=L v:=congrArg (Quotient.mk (imageSetoid P f)) (hT v)
  let A:={a : Y //Quotient.mk (imageSetoid P f) a=R}
  let a0 : A:=⟨f z,rfl⟩
  let a1 : A:=⟨f (P.val z),hLP z⟩
  have hne : a1≠a0:=fun h=>twoSlotRow_mate_ne P T hPT f hT z hz (congrArg Subtype.val h)
  have hA : (Finset.univ : Finset A)={a0,a1}:=by
    obtain ⟨a,ha,hu⟩:=(Nat.card_eq_two_iff' a0).mp hR
    ext v
    simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]
    by_cases hv : v=a0
    · exact Or.inl hv
    · exact Or.inr ((hu v hv).trans (hu a1 hne).symm)
  let U:={v : V //L v=R}
  let PP:=closedFiberMatching P L hLP R
  let TT:=closedFiberMatching T L hLT R
  let zz : U:=⟨z,rfl⟩
  have hM : Nat.card U=6:=by
    rw [Nat.card_congr (rowClassSlotEquiv P f R),Nat.card_sigma]
    change (∑a : A,Nat.card {v : V //f v=a.val})=6
    rw [hA,Finset.sum_pair hne.symm]
    change Nat.card {v : V //f v=f z}+Nat.card {v : V //f v=f (P.val z)}=6
    rw [hz,hquartic]
  have hlocal : ∀v : U,PP.val v≠TT.val v:=by
    intro v h
    exact hPT v.val (congrArg Subtype.val h)
  have hcount:=four_mul_matching_join_classes_le_slots PP TT hlocal
  let : Nonempty (Quotient (pairSetoid PP TT)):=⟨Quotient.mk _ zz⟩
  have hpos : 0 < Nat.card (Quotient (pairSetoid PP TT)):=Nat.card_pos
  change 4*Nat.card (Quotient (pairSetoid PP TT)) ≤ Nat.card U at hcount
  rw [hM] at hcount
  have hone : Nat.card (Quotient (pairSetoid PP TT))=1:=by omega
  have hsub : Subsingleton (Quotient (pairSetoid PP TT)):=(Nat.card_eq_one_iff_unique.mp hone).1
  have hall (v : U) : Quotient.mk (pairSetoid PP TT) v=Quotient.mk (pairSetoid PP TT) zz:=hsub.allEq _ _
  have hc : matchingPairComponentCard PP TT (Quotient.mk _ zz)=Nat.card U:=
    Nat.card_congr (Equiv.subtypeUnivEquiv hall)
  have htransport:=matchingPairComponentCard_closedFiber_at P T L hLP hLT R zz
  rw [htransport,hfour,hM] at hc
  omega

end EllipsoidFitting.Graph.MatchingEdges

namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport MatchingEdges MatchingFiber
variable {I : Type} [Fintype I] {d m : ℕ}
section Actual
variable (τ : I→ FramedShape) (l : I→ℕ)
  (S : ∀b,Fin (τ b).squares ↪ Fin m) (C : ∀b,Fin ((τ b).interior+2)↪Fin d)
  (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d)
  (x : VerticalDiagonalMixedRootWick.Assignment I d) (W : SchurSourceProductPairing τ l S C A D x)
  (hshape : ∀b,ProperHorizontalShape (τ b)) (hD : ∀b e,(D b e).1≠(D b e).2)
include S C A D x W hshape hD

 theorem inactiveRoot_mate_row_is_inactive_root (b : I) (hb : (x b).1≠0)
    (z : GlobalSlots (sectorDegree τ l (fun b=>(x b).1))) (hz : factorRow τ l z.1=Sum.inr ⟨b,0⟩)
    (hR : Nat.card {r : Row τ l //Quotient.mk (rowSetoid τ l (fun b=>(x b).1) W.val) r=
      Quotient.mk (rowSetoid τ l (fun b=>(x b).1) W.val) (Sum.inr ⟨b,0⟩)}=2)
    (hn : z∉largePairSlots (rawSlotMatching τ l (fun b=>(x b).1) W.val)
      (mixedAngularMatching τ l (fun b=>(x b).1) hshape)) :
    ∃b' : I,(x b').1≠0 ∧factorRow τ l (W.val.val z).1=Sum.inr ⟨b',0⟩:=by
  classical
  let s:=fun b=>(x b).1
  let P:=rawSlotMatching τ l s W.val
  let T:=mixedAngularMatching τ l s hshape
  let f : GlobalSlots (sectorDegree τ l s)→ Row τ l:=fun v=>factorRow τ l v.1
  have hPT : ∀v,P.val v≠T.val v:=mixedAngular_no_common_mate τ l S C A D x W hshape hD
  have hfour : matchingPairComponentCard P T (Quotient.mk (pairSetoid P T) z)=4:=by
    have hg:=matching_join_fiber_card_ge_four P T hPT (Quotient.mk (pairSetoid P T) z)
    change 4 ≤ matchingPairComponentCard P T (Quotient.mk (pairSetoid P T) z) at hg
    have hle : ¬4 < matchingPairComponentCard P T (Quotient.mk (pairSetoid P T) z):=by
      intro h
      apply hn
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
    omega
  have hzcard : Nat.card {v : GlobalSlots (sectorDegree τ l s) //f v=f z}=2:=by
    change Nat.card (RowSlots τ l s (factorRow τ l z.1))=2
    rw [hz]
    exact inactiveOutputRowSlots_card τ l s b hb
  have hR' : Nat.card {r : Row τ l //Quotient.mk (imageSetoid P f) r=
      Quotient.mk (imageSetoid P f) (f z)}=2:=by
    have hset : imageSetoid P f=rowSetoid τ l (fun b=>(x b).1) W.val:=
      rawSlotMatching_row_imageSetoid τ l (fun b=>(x b).1) W.val
    have hs0 : Nat.card {r : Row τ l //
        Quotient.mk (rowSetoid τ l (fun b=>(x b).1) W.val) r=
        Quotient.mk (rowSetoid τ l (fun b=>(x b).1) W.val) (f z)}=2:=by
      change Nat.card {r : Row τ l //
        Quotient.mk (rowSetoid τ l (fun b=>(x b).1) W.val) r=
        Quotient.mk (rowSetoid τ l (fun b=>(x b).1) W.val) (factorRow τ l z.1)}=2
      rw [hz]
      exact hR
    exact Eq.mp (congrArg (fun K : Setoid (Row τ l)=>
      Nat.card {r : Row τ l //Quotient.mk K r=Quotient.mk K (f z)}=2) hset).symm hs0
  have hnot4:=normalTwoRow_twoSlot_receiver_not_quartic P T hPT f
    (mixedAngularMatching_row τ l s hshape) z hR' hzcard hfour
  by_contra hnone
  have hfourReceiver:=mixedRowSlots_card_of_not_inactive_output τ l s hshape (factorRow τ l (W.val.val z).1)
    (fun b' hb' he=>hnone ⟨b',hb',he⟩)
  exact hnot4 hfourReceiver

 theorem inactiveRoot_mate_has_original_root_address (b : I) (hb : (x b).1≠0)
    (z : GlobalSlots (sectorDegree τ l (fun b=>(x b).1))) (hz : factorRow τ l z.1=Sum.inr ⟨b,0⟩)
    (hR : Nat.card {r : Row τ l //Quotient.mk (rowSetoid τ l (fun b=>(x b).1) W.val) r=
      Quotient.mk (rowSetoid τ l (fun b=>(x b).1) W.val) (Sum.inr ⟨b,0⟩)}=2)
    (hn : z∉largePairSlots (rawSlotMatching τ l (fun b=>(x b).1) W.val)
      (mixedAngularMatching τ l (fun b=>(x b).1) hshape)) :
    ∃a : I×Fin 2,(x a.1).1≠0 ∧mixedOutputNeighborSlot τ l (fun b=>(x b).1) a.1 a.2=W.val.val z:=by
  obtain ⟨b',hb',hr⟩:=inactiveRoot_mate_row_is_inactive_root τ l S C A D x W hshape hD b hb z hz hR hn
  obtain ⟨j,hj⟩:=inactiveOutputNeighborSlot_covers τ l (fun b=>(x b).1) b' hb' (W.val.val z) hr
  exact ⟨(b',j),hb',hj⟩

end Actual
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `seed_record` -/

section

/-! The actual normal inactive root record uses only original-copy
addresses. One true entering mate recovers both ports of every such row.
The entire varying record has at most (2K+1)^K choices, independently of
all free Gram lengths. Abnormal rows are explicitly left unrecovered. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport MatchingEdges MatchingFiber
variable {I : Type} [Fintype I]

noncomputable def NormalInactiveSeed (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (P : RawPairing τ l s) (b : I) : Prop:=
  s b≠0 ∧
    Nat.card {r : Row τ l //Quotient.mk (rowSetoid τ l s P) r=
      Quotient.mk (rowSetoid τ l s P) (Sum.inr ⟨b,0⟩)}=2 ∧
    mixedOutputNeighborSlot τ l s b 0∉largePairSlots (rawSlotMatching τ l s P)
      (mixedAngularMatching τ l s hshape)

section Actual
variable {d m : ℕ} (τ : I → FramedShape) (l : I → ℕ)
  (S : ∀ b,Fin (τ b).squares ↪ Fin m) (C : ∀ b,Fin ((τ b).interior+2) ↪ Fin d)
  (A : ∀ b,Fin (l b+1) → Fin m) (D : ∀ b,Fin (l b) → Fin d×Fin d)
  (x : VerticalDiagonalMixedRootWick.Assignment I d)
  (hshape : ∀ b,ProperHorizontalShape (τ b)) (hD : ∀ b e,(D b e).1≠(D b e).2)

noncomputable def inactiveSeedAddress
    (W : SchurSourceProductPairing τ l S C A D x) (b : I)
    (h : NormalInactiveSeed τ l (fun b => (x b).1) hshape W.val b) : I×Fin 2:=
  Classical.choose (inactiveRoot_mate_has_original_root_address τ l S C A D x W hshape hD b h.1
    (mixedOutputNeighborSlot τ l (fun b => (x b).1) b 0)
    (outputNeighborFactor_row τ l b 0) h.2.1 h.2.2)

 theorem inactiveSeedAddress_mate
    (W : SchurSourceProductPairing τ l S C A D x) (b : I)
    (h : NormalInactiveSeed τ l (fun b => (x b).1) hshape W.val b) :
    mixedOutputNeighborSlot τ l (fun b => (x b).1)
      (inactiveSeedAddress τ l S C A D x hshape hD W b h).1
      (inactiveSeedAddress τ l S C A D x hshape hD W b h).2=
      W.val.val (mixedOutputNeighborSlot τ l (fun b => (x b).1) b 0):=
  (Classical.choose_spec (inactiveRoot_mate_has_original_root_address τ l S C A D x W hshape hD b h.1
    (mixedOutputNeighborSlot τ l (fun b => (x b).1) b 0)
    (outputNeighborFactor_row τ l b 0) h.2.1 h.2.2)).2

noncomputable def inactiveSeedRecord (W : SchurSourceProductPairing τ l S C A D x) :
    I → Option (I×Fin 2):=fun b =>
  if h : NormalInactiveSeed τ l (fun b => (x b).1) hshape W.val b then
    some (inactiveSeedAddress τ l S C A D x hshape hD W b h) else none

 theorem inactiveSeedRecord_agreement_recovers_row
    (W U : SchurSourceProductPairing τ l S C A D x)
    (he : inactiveSeedRecord τ l S C A D x hshape hD W=
      inactiveSeedRecord τ l S C A D x hshape hD U) (b : I)
    (h : NormalInactiveSeed τ l (fun b => (x b).1) hshape W.val b)
    (w : GlobalSlots (sectorDegree τ l (fun b => (x b).1)))
    (hw : factorRow τ l w.1=Sum.inr ⟨b,0⟩) : W.val.val w=U.val.val w:=by
  have hU : NormalInactiveSeed τ l (fun b => (x b).1) hshape U.val b:=by
    by_contra hn
    have hh:=congrFun he b
    simp only [inactiveSeedRecord,dite_eq_left h,dite_eq_right hn] at hh
    cases hh
  have ha : inactiveSeedAddress τ l S C A D x hshape hD W b h=
      inactiveSeedAddress τ l S C A D x hshape hD U b hU:=by
    have hh:=congrFun he b
    simpa only [inactiveSeedRecord,dite_eq_left h,dite_eq_left hU,Option.some.injEq] using hh
  let z:=mixedOutputNeighborSlot τ l (fun b => (x b).1) b 0
  have hz : factorRow τ l z.1=Sum.inr ⟨b,0⟩:=outputNeighborFactor_row τ l b 0
  have hentry : W.val.val z=U.val.val z:=
    (inactiveSeedAddress_mate τ l S C A D x hshape hD W b h).symm.trans
      ((congrArg (fun a : I×Fin 2 => mixedOutputNeighborSlot τ l (fun b => (x b).1) a.1 a.2) ha).trans
        (inactiveSeedAddress_mate τ l S C A D x hshape hD U b hU))
  have hcard : Nat.card {v : GlobalSlots (sectorDegree τ l (fun b => (x b).1)) //
      factorRow τ l v.1=factorRow τ l z.1}=2:=by
    change Nat.card (RowSlots τ l (fun b => (x b).1) (factorRow τ l z.1))=2
    rw [hz]
    exact inactiveOutputRowSlots_card τ l (fun b => (x b).1) b h.1
  exact twoSlotRow_normal_mate_recovery
    (rawSlotMatching τ l (fun b => (x b).1) W.val)
    (rawSlotMatching τ l (fun b => (x b).1) U.val)
    (mixedAngularMatching τ l (fun b => (x b).1) hshape)
    (mixedAngular_no_common_mate τ l S C A D x W hshape hD)
    (mixedAngular_no_common_mate τ l S C A D x U hshape hD)
    (fun v => factorRow τ l v.1) (mixedAngularMatching_row τ l (fun b => (x b).1) hshape)
    z hcard h.2.2 hU.2.2 hentry w (hw.trans hz.symm)

 theorem inactiveSeedRecord_range_card_le :
    Nat.card (Set.range (inactiveSeedRecord τ l S C A D x hshape hD))≤
      (2*Nat.card I+1)^(Nat.card I):=by
  have hc:=Nat.card_le_card_of_injective
    (fun Z : Set.range (inactiveSeedRecord τ l S C A D x hshape hD) => Z.val) Subtype.val_injective
  have ho : Nat.card (Option (I×Fin 2))=2*Nat.card I+1:=by
    rw [Nat.card_eq_fintype_card,Fintype.card_option,Fintype.card_prod,Fintype.card_fin]
    rw [←Nat.card_eq_fintype_card]
    ring
  simpa only [Nat.card_fun,ho] using hc

end Actual
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `raw_seed_record` -/

section

/-! A canonical inactive seed code defined solely from the original raw
matching. Numerical witnesses prove that normal inactive roots are in its
actual domain; they are not part of the code or its recovery statement. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport MatchingEdges MatchingFiber
variable {I : Type} [Fintype I]

noncomputable def InactiveRawSeedEligible (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (P : RawPairing τ l s) (b : I) : Prop:=
  NormalInactiveSeed τ l s hshape P b ∧
    ∃ a : I×Fin 2,s a.1≠0 ∧mixedOutputNeighborSlot τ l s a.1 a.2=
      P.val (mixedOutputNeighborSlot τ l s b 0)

noncomputable def inactiveRawSeedAddress (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (P : RawPairing τ l s) (b : I) (h : InactiveRawSeedEligible τ l s hshape P b) : I×Fin 2:=
  Classical.choose h.2

 theorem inactiveRawSeedAddress_mate (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (P : RawPairing τ l s) (b : I) (h : InactiveRawSeedEligible τ l s hshape P b) :
    mixedOutputNeighborSlot τ l s (inactiveRawSeedAddress τ l s hshape P b h).1
      (inactiveRawSeedAddress τ l s hshape P b h).2=
      P.val (mixedOutputNeighborSlot τ l s b 0):=(Classical.choose_spec h.2).2

noncomputable def inactiveRawSeedRecord (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (P : RawPairing τ l s) : I → Option (I×Fin 2):=fun b =>
  if h : InactiveRawSeedEligible τ l s hshape P b then
    some (inactiveRawSeedAddress τ l s hshape P b h) else none

 theorem inactiveRawSeedRecord_agreement_recovers_row
    (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (P U : RawPairing τ l s)
    (hPT : ∀ z,(rawSlotMatching τ l s P).val z≠(mixedAngularMatching τ l s hshape).val z)
    (hUT : ∀ z,(rawSlotMatching τ l s U).val z≠(mixedAngularMatching τ l s hshape).val z)
    (he : inactiveRawSeedRecord τ l s hshape P=inactiveRawSeedRecord τ l s hshape U)
    (b : I) (h : InactiveRawSeedEligible τ l s hshape P b)
    (w : GlobalSlots (sectorDegree τ l s)) (hw : factorRow τ l w.1=Sum.inr ⟨b,0⟩) :
    P.val w=U.val w:=by
  have hU : InactiveRawSeedEligible τ l s hshape U b:=by
    by_contra hn
    have hh:=congrFun he b
    simp only [inactiveRawSeedRecord,dite_eq_left h,dite_eq_right hn] at hh
    cases hh
  have ha : inactiveRawSeedAddress τ l s hshape P b h=
      inactiveRawSeedAddress τ l s hshape U b hU:=by
    have hh:=congrFun he b
    simpa only [inactiveRawSeedRecord,dite_eq_left h,dite_eq_left hU,Option.some.injEq] using hh
  let z:=mixedOutputNeighborSlot τ l s b 0
  have hz : factorRow τ l z.1=Sum.inr ⟨b,0⟩:=outputNeighborFactor_row τ l b 0
  have hentry : P.val z=U.val z:=
    (inactiveRawSeedAddress_mate τ l s hshape P b h).symm.trans
      ((congrArg (fun a : I×Fin 2 => mixedOutputNeighborSlot τ l s a.1 a.2) ha).trans
        (inactiveRawSeedAddress_mate τ l s hshape U b hU))
  have hcard : Nat.card {v : GlobalSlots (sectorDegree τ l s) //
      factorRow τ l v.1=factorRow τ l z.1}=2:=by
    change Nat.card (RowSlots τ l s (factorRow τ l z.1))=2
    rw [hz]
    exact inactiveOutputRowSlots_card τ l s b h.1.1
  exact twoSlotRow_normal_mate_recovery
    (rawSlotMatching τ l s P) (rawSlotMatching τ l s U) (mixedAngularMatching τ l s hshape)
    hPT hUT (fun v => factorRow τ l v.1) (mixedAngularMatching_row τ l s hshape)
    z hcard h.1.2.2 hU.1.2.2 hentry w (hw.trans hz.symm)

 theorem inactiveRawSeedRecord_range_card_le (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (hshape : ∀ b,ProperHorizontalShape (τ b)) :
    Nat.card (Set.range (inactiveRawSeedRecord τ l s hshape))≤(2*Nat.card I+1)^(Nat.card I):=by
  have hc:=Nat.card_le_card_of_injective
    (fun Z : Set.range (inactiveRawSeedRecord τ l s hshape) => Z.val) Subtype.val_injective
  have ho : Nat.card (Option (I×Fin 2))=2*Nat.card I+1:=by
    rw [Nat.card_eq_fintype_card,Fintype.card_option,Fintype.card_prod,Fintype.card_fin]
    rw [←Nat.card_eq_fintype_card]
    ring
  simpa only [Nat.card_fun,ho] using hc

 theorem actual_normalInactiveSeed_eligible {d m : ℕ} (τ : I → FramedShape) (l : I → ℕ)
    (S : ∀ b,Fin (τ b).squares ↪ Fin m) (C : ∀ b,Fin ((τ b).interior+2) ↪ Fin d)
    (A : ∀ b,Fin (l b+1) → Fin m) (D : ∀ b,Fin (l b) → Fin d×Fin d)
    (x : VerticalDiagonalMixedRootWick.Assignment I d) (W : SchurSourceProductPairing τ l S C A D x)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hD : ∀ b e,(D b e).1≠(D b e).2)
    (b : I) (h : NormalInactiveSeed τ l (fun b => (x b).1) hshape W.val b) :
    InactiveRawSeedEligible τ l (fun b => (x b).1) hshape W.val b:=
  ⟨h,inactiveRoot_mate_has_original_root_address τ l S C A D x W hshape hD b h.1
    (mixedOutputNeighborSlot τ l (fun b => (x b).1) b 0) (outputNeighborFactor_row τ l b 0) h.2.1 h.2.2⟩

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end
