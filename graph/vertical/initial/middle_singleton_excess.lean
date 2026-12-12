import graph.vertical.initial.rooted.role_packet
import graph.vertical.initial.source.component_count

/-!
# Middle singleton excess

This module collects the following parts, each in its own section:

- `role_packet_boundary_seed`: True row-role packet data supply an old-source boundary seed
- `middle_singleton_excess`: Singleton debts with a known old-row anchor cost extra deficit
-/

/-! ## `role_packet_boundary_seed` -/

section

/-! # True row-role packet data supply an old-source boundary seed

The current slot belongs to a role-token class. Its mate is reconstructed
from the actual role packet; it is not stored again as a component seed.
When that mate is an old source slot, a normal source circle forces the
adjacent normal row's entering mate. Root-valued target slots still require
the unfinished completed-physical-trace decoder.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.RootedRolePacket
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport RootSkeleton

theorem actualRolePacket_supplies_source_boundary_seed
    {K M N : ℕ} {τ : Fin K → FramedShape}
    (p q : Pattern τ) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (hp : ∀ C : Quotient p.square,rowFirst p C< rowLast p C)
    (hq : ∀ C : Quotient q.square,rowFirst q C< rowLast q C)
    {X : Finset (RowOccurrence τ)} (e : Fin M ≃ X)
    (hX : rootedRowRoleSupport p=X) (hY : rootedRowRoleSupport q=X)
    (address : RowOccurrence τ → Fin N) (readRow : Fin N → RowOccurrence τ)
    (hread : ∀ x,readRow (address x)=x)
    (W : Pairing p (fun _ => 0)) (V : Pairing q (fun _ => 0))
    (hpacket : actualRolePacket p hshape hp e hX address W=
      actualRolePacket q hshape hq e hY address V)
    (i j : Fin K) (a a' : Fin (τ i).squares) (haa : a≠a')
    (r : Fin (τ j).squares) (s : VerticalRootPairGramWick.SourceRowSlots (τ i) a)
    (enter : VerticalRootPairGramWick.SourceRowSlots (τ i) a') (t : VerticalRootPairGramWick.SourceRowSlots (τ j) r)
    (hs : s.1=enter.1)
    (htouch : ClassTouchesRoles p e (sourceRowSlot τ (fun _ => 0) i a s))
    (hnp : SourceCircleNormal p ⟨i,enter.1⟩)
    (hnq : SourceCircleNormal q ⟨i,enter.1⟩)
    (bW bV : OldRow τ) (hpRow : TwoOldRowClass p ⟨i,a'⟩ bW)
    (hqRow : TwoOldRowClass q ⟨i,a'⟩ bV)
    (hactualOldMate : W.val.val (sourceRowSlot τ (fun _ => 0) i a s)=
      sourceRowSlot τ (fun _ => 0) j r t) :
    W.val.val (sourceRowSlot τ (fun _ => 0) i a' enter)=
      V.val.val (sourceRowSlot τ (fun _ => 0) i a' enter) := by
  have hlookup := actualRolePacket_eq_mates p q hshape hp hq e hX hY address readRow hread
    W V hpacket (sourceRowSlot τ (fun _ => 0) i a s) htouch
  have hknownV : V.val.val (sourceRowSlot τ (fun _ => 0) i a s)=
      sourceRowSlot τ (fun _ => 0) j r t := hlookup.symm.trans hactualOldMate
  exact source_circle_forces_next_entering_mate_of_normal p q (fun _ => 0) W V hshape
    i j a a' haa r s enter t hs hnp hnq bW bV hpRow hqRow hactualOldMate hknownV

end EllipsoidFitting.Graph.InitialRootedWick.RootedRolePacket

end

/-! ## `middle_singleton_excess` -/

section

/-! # Singleton debts with a known old-row anchor cost extra deficit

Only endpoint-anchor refunds are needed at the critical deficit. If the old
row at a singleton debt is a strict-middle row instead, its copy contributes
at least three units of charge. There are at most twice the extra deficit
many such copies, so their address cost can be charged to excess.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport

noncomputable def middleSingletonCopies {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) : Finset (Fin K) :=
  Finset.univ.filter (fun b => (singletonCirclesAt p b).Nonempty ∧
    Quotient.mk p.square (Sum.inr b)∈middleRowClasses p b)

private theorem indicator_sum_int {K : ℕ} (s : Finset (Fin K)) :
    (∑ b : Fin K,if b∈s then (1 : ℤ) else 0)=(s.card : ℤ) := by
  have heq : Finset.univ.filter (fun b : Fin K => b∈s)=s := by ext b;simp
  rw [←Finset.sum_filter,heq]
  simp

private theorem indicator_sum_nat {K : ℕ} (s : Finset (Fin K)) :
    (∑ b : Fin K,if b∈s then (1 : ℕ) else 0)=s.card := by
  have heq : Finset.univ.filter (fun b : Fin K => b∈s)=s := by ext b;simp
  rw [←Finset.sum_filter,heq]
  simp

theorem middleSingleton_localCharge_ge_three {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (hK : 1 < K)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hm : AllSectorMarked p k)
    (b : Fin K) (hb : b∈middleSingletonCopies p) : 3 ≤ localCharge p k b := by
  obtain ⟨hsingle,hmid⟩ := (Finset.mem_filter.mp hb).2
  obtain ⟨C,hC⟩ := hsingle
  have hk := singletonCirclesAt_sector_zero p k W hK hshape hm b C hC
  have hr : repeatIndicator k b=1 := by simp [repeatIndicator,hk]
  have ht := singletonCirclesAt_card_le_repeatIndicator p k W hK hshape hm b
  rw [hr] at ht
  have htZ : ((singletonCirclesAt p b).card : ℤ) ≤ 1 := by exact_mod_cast ht
  have hmrow := Finset.card_pos.mpr (show (middleRowClasses p b).Nonempty from ⟨_,hmid⟩)
  have hM : 2 ≤ weightedMiddle p b := by unfold weightedMiddle;omega
  have hMZ : (2 : ℤ) ≤ (weightedMiddle p b : ℤ) := by exact_mod_cast hM
  have hLZ : (0 : ℤ) ≤ (circleLoss p b : ℤ) := Int.natCast_nonneg _
  unfold localCharge
  rw [hr]
  omega

theorem middleSingletonCopies_card_le_charge_excess {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (hK : 1 < K)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hm : AllSectorMarked p k) :
    ((middleSingletonCopies p).card : ℤ) ≤ 2*dimensionDeficit p-(K : ℤ) := by
  let f : Fin K → ℤ := fun b => localCharge p k b-
    (if b∈middleSingletonCopies p then 1 else 0)
  have hbase (b : Fin K) : 1 ≤ f b := by
    dsimp only [f]
    by_cases hb : b∈middleSingletonCopies p
    · rw [ite_eq_left hb]
      have h := middleSingleton_localCharge_ge_three p k W hK hshape hm b hb
      omega
    · rw [ite_eq_right hb]
      have h := localCharge_ge_one p k W hK hshape hm b
      omega
  have hinside (b : Fin K) (hb0 : 0 < b.val) (hb1 : b.val+1 < K) : 2 ≤ f b := by
    dsimp only [f]
    by_cases hb : b∈middleSingletonCopies p
    · rw [ite_eq_left hb]
      have h := middleSingleton_localCharge_ge_three p k W hK hshape hm b hb
      omega
    · rw [ite_eq_right hb]
      have h := localCharge_ge_two_of_internal p k W hK hshape hm b hb0 hb1
      omega
  have hsum := sum_charge_ge_twice_sub_two hK f hbase hinside
  have hid := dimensionDeficit_eq_sum_localCharge_of_pairing p k W hshape hm
  have hs : (∑ b,f b)=(∑ b,localCharge p k b)-((middleSingletonCopies p).card : ℤ) := by
    simp only [f,Finset.sum_sub_distrib,indicator_sum_int]
  rw [hs] at hsum
  omega

theorem middleSingletonCopies_card_le_twice_trace_excess
    {q : ℕ} {τ : Fin (2*q) → FramedShape} (p : Pattern τ) (k : Fin (2*q) → Fin 5)
    (W : Pairing p k) (hq : 0 < q) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (hm : AllSectorMarked p k) :
    (middleSingletonCopies p).card ≤ 2*(dimensionDeficit p-(q : ℤ)).toNat := by
  have hK : 1 < 2*q := by omega
  have h := middleSingletonCopies_card_le_charge_excess p k W hK hshape hm
  have hgap := dimensionDeficit_ge_traceOrder p k W hq hshape hm
  have he := Int.toNat_of_nonneg (sub_nonneg.mpr hgap)
  push_cast at h
  omega

theorem middleSingletonCopies_card_le_singletons {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) : (middleSingletonCopies p).card ≤ (singletonCircles p).card := by
  rw [←singletonCirclesAt_sum_card p,←indicator_sum_nat (middleSingletonCopies p)]
  apply Finset.sum_le_sum
  intro b _
  by_cases hb : b∈middleSingletonCopies p
  · rw [ite_eq_left hb]
    exact Finset.card_pos.mpr (Finset.mem_filter.mp hb).2.1
  · simp only [ite_eq_right hb,Nat.zero_le]

noncomputable def endpointSingletonAddressDegree {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) : ℕ := rootedRoleAddressSlots p-
      ((singletonCircles p).card-(middleSingletonCopies p).card)

theorem endpointSingletonAddressDegree_eq {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (hK : 1 < K)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hm : AllSectorMarked p k) :
    endpointSingletonAddressDegree p=rootedRefundedAddressDegree p+(middleSingletonCopies p).card := by
  have ht := singletonCircles_card_le_roleAddressSlots p k W hK hshape hm
  have hmT := middleSingletonCopies_card_le_singletons p
  unfold endpointSingletonAddressDegree rootedRefundedAddressDegree
  omega

/-- Forgoing every known-old-row singleton refund changes only the polynomial
excess cost, while retaining the required critical degree 4q-2. -/
theorem endpointSingletonAddressDegree_le_trace_excess
    {q : ℕ} {τ : Fin (2*q) → FramedShape} (p : Pattern τ) (k : Fin (2*q) → Fin 5)
    (W : Pairing p k) (hq : 0 < q) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (hm : AllSectorMarked p k) :
    endpointSingletonAddressDegree p+2 ≤ 4*q+4*(dimensionDeficit p-(q : ℤ)).toNat := by
  have hK : 1 < 2*q := by omega
  rw [endpointSingletonAddressDegree_eq p k W hK hshape hm]
  have hdegree := rootedRefundedAddressDegree_eq_trace_excess p k W hq hshape hm
  have hbad := middleSingletonCopies_card_le_twice_trace_excess p k W hq hshape hm
  omega

/-- An old source anchor is retained and is known precisely when its class
is strict-middle at that copy. This identifies the actual two refund cases. -/
theorem repeated_old_anchor_known_iff {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (b : Fin K) (u : Fin (τ b).squares)
    (hu : p.square.r (Sum.inl ⟨b,u⟩) (Sum.inr b)) :
    Sum.inl ⟨b,u⟩∈rootedRowRoleSupport p ↔
      Quotient.mk p.square (Sum.inr b)∈middleRowClasses p b := by
  have he := Quotient.sound hu
  have hm : Quotient.mk p.square (Sum.inr b)∈squareAt p b := Finset.mem_insert_self _ _
  constructor
  · intro hx
    have hh := (Finset.mem_filter.mp hx).2
    have hh' : rowFirst p (Quotient.mk p.square (Sum.inl ⟨b,u⟩))< b ∧
        b< rowLast p (Quotient.mk p.square (Sum.inl ⟨b,u⟩)) := by
      rcases hh with hbad | hmid
      · exact False.elim (hbad trivial)
      · exact hmid
    exact Finset.mem_filter.mpr ⟨hm,by simpa only [he] using hh'⟩
  · intro hx
    have hh := (Finset.mem_filter.mp hx).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,Or.inr ?_⟩
    change rowFirst p (Quotient.mk p.square (Sum.inl ⟨b,u⟩))< b ∧
      b< rowLast p (Quotient.mk p.square (Sum.inl ⟨b,u⟩))
    simpa only [he] using hh

end EllipsoidFitting.Graph.InitialRootedWick

end
