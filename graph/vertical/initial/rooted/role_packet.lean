import graph.vertical.initial.fresh.internal_middle
import graph.vertical.initial.forced_trace_seed
import graph.vertical.initial.local.separator_geometry
import graph.vertical.initial.global.middle_bookkeeping
import graph.vertical.initial.outer_root_skeleton
import graph.vertical.initial.rooted.positive_deficit
import graph.vertical.initial.full.row_slot_coordinates
import graph.middle.row_class_roles

/-!
# Role packet

This module collects the following parts, each in its own section:

- `deficit_gap`: The full marked rooted dimension deficit
- `excess_mass`: Exact extraction of the proved trace-order deficit
- `role_budget`: Exact joint rooted row-role and local-circle address capacity
- `role_packet_rows`: Literal row roles and full-root class-slot coordinates
- `role_packet`: Actual rooted role packets and original-slot mate lookup
-/

/-! ## `deficit_gap` -/

section

/-! # The full marked rooted dimension deficit

Each internal chronological copy contributes two units of local charge.
The two trace endpoints contribute one each. Exact middle-appearance
bookkeeping therefore gives the full q deficit for 2q actual marked copies.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick
open HorizontalSpaceSupport

theorem localCharge_ge_two_of_internal {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (hK : 1 < K)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hm : AllSectorMarked p k)
    (b : Fin K) (hb0 : 0 < b.val) (hb1 : b.val+1 < K) : 2 ≤ localCharge p k b := by
  by_contra h
  have hsmall : localCharge p k b < 2 := by omega
  obtain ⟨hM,hcases⟩ := localCharge_lt_two_forces_exception p k W hK hshape hm b hsmall
  rcases hcases with ⟨hk0,hL,_⟩ | ⟨hk4,hL,_⟩
  · have hpos := weightedMiddle_pos_of_repeated_zero_loss_internal p k W b hk0 hL hb0 hb1
    omega
  · have hpos := weightedMiddle_pos_of_fresh_loss_one_internal p k W hshape hm b hk4 hL hb0 hb1
    omega

/-- The marked geometric gap holds for every original colored pairing,
including additional rooted identifications beyond its minimal quotient. -/
theorem copies_le_twice_dimensionDeficit {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (hK : 1 < K)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hm : AllSectorMarked p k) :
    (K : ℤ) ≤ 2*dimensionDeficit p := by
  have hsum := sum_charge_ge_twice_sub_two hK (localCharge p k)
    (localCharge_ge_one p k W hK hshape hm)
    (localCharge_ge_two_of_internal p k W hK hshape hm)
  have hidentity := dimensionDeficit_eq_sum_localCharge_of_pairing p k W hshape hm
  omega

/-- The full deficit for 2q actual marked source copies. No gap or rate
estimate is assumed in the hypotheses. -/
theorem dimensionDeficit_ge_traceOrder {q : ℕ} {τ : Fin (2*q) → FramedShape}
    (p : Pattern τ) (k : Fin (2*q) → Fin 5) (W : Pairing p k) (hq : 0 < q)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hm : AllSectorMarked p k) :
    (q : ℤ) ≤ dimensionDeficit p := by
  have hK : 1 < 2*q := by omega
  have h := copies_le_twice_dimensionDeficit p k W hK hshape hm
  push_cast at h
  omega

end EllipsoidFitting.Graph.InitialRootedWick

end

/-! ## `excess_mass` -/

section

/-! # Exact extraction of the proved trace-order deficit

Every actual marked diagram pays d^(1-q). The remaining finite mass retains
its full extra deficit as a nonnegative integer power of d inverse. This is
an identity, with no entropy or configuration-count estimate assumed.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick
open HorizontalSpaceSupport InitialWrapHermite

noncomputable def rootedExcessMass {q : ℕ} (τ : Fin (2*q) → FramedShape) (d : ℕ) : ℝ :=
  ∑ k : Fin (2*q) → Fin 5,∑ p : Pattern τ,
    if AllSectorMarked p k then (Nat.card (Pairing p k) : ℝ)*
      (d : ℝ)⁻¹^((dimensionDeficit p-(q : ℤ)).toNat) else 0

noncomputable def rootedGammaExcessMass {q : ℕ} (τ : Fin (2*q) → FramedShape)
    (γ : ℝ) (d : ℕ) : ℝ :=
  ∑ k : Fin (2*q) → Fin 5,∑ p : Pattern τ,
    if AllSectorMarked p k then (Nat.card (Pairing p k) : ℝ)*
      (γ/2)^Nat.card (Quotient p.square)*
      (d : ℝ)⁻¹^((dimensionDeficit p-(q : ℤ)).toNat) else 0

theorem dimension_power_eq_traceOrder_excess {q d : ℕ} {τ : Fin (2*q) → FramedShape}
    (p : Pattern τ) (hd : 0 < d) (hg : (q : ℤ) ≤ dimensionDeficit p) :
    (d : ℝ)^(1-dimensionDeficit p)=(d : ℝ)^(1-(q : ℤ))*
      (d : ℝ)⁻¹^((dimensionDeficit p-(q : ℤ)).toNat) := by
  have hdne : (d : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hd
  have he : (((dimensionDeficit p-(q : ℤ)).toNat : ℕ) : ℤ)=dimensionDeficit p-(q : ℤ) :=
    Int.toNat_of_nonneg (sub_nonneg.mpr hg)
  have hexp : (1-dimensionDeficit p : ℤ)=
      (1-(q : ℤ))-(((dimensionDeficit p-(q : ℤ)).toNat : ℕ) : ℤ) := by omega
  rw [hexp,zpow_sub₀ hdne,zpow_natCast,div_eq_mul_inv,inv_pow]

theorem rootedDeficitDiagramMass_eq_traceOrder_excess {q d : ℕ}
    (τ : Fin (2*q) → FramedShape) (hq : 0 < q) (hd : 0 < d)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) :
    rootedDeficitDiagramMass τ d=(d : ℝ)^(1-(q : ℤ))*rootedExcessMass τ d := by
  unfold rootedDeficitDiagramMass rootedExcessMass
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hm : AllSectorMarked p k
  · simp only [ite_eq_left hm]
    by_cases hc : Nat.card (Pairing p k)=0
    · simp only [hc,Nat.cast_zero,zero_mul,mul_zero]
    · obtain ⟨W⟩ := (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero hc)).1
      have hg := dimensionDeficit_ge_traceOrder p k W hq hshape hm
      rw [dimension_power_eq_traceOrder_excess p hd hg]
      ring
  · simp only [ite_eq_right hm,mul_zero]

theorem rootedGammaDiagramMass_eq_traceOrder_excess {q d : ℕ}
    (τ : Fin (2*q) → FramedShape) (γ : ℝ) (hq : 0 < q) (hd : 0 < d)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) :
    rootedGammaDiagramMass τ γ d=(d : ℝ)^(1-(q : ℤ))*rootedGammaExcessMass τ γ d := by
  unfold rootedGammaDiagramMass rootedGammaExcessMass
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hm : AllSectorMarked p k
  · simp only [ite_eq_left hm]
    by_cases hc : Nat.card (Pairing p k)=0
    · simp only [hc,Nat.cast_zero,zero_mul,mul_zero]
    · obtain ⟨W⟩ := (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero hc)).1
      have hg := dimensionDeficit_ge_traceOrder p k W hq hshape hm
      rw [dimension_power_eq_traceOrder_excess p hd hg]
      ring
  · simp only [ite_eq_right hm,mul_zero]

/-- The actual normalized trace count now pays the proved baseline
trace-order power, with every additional deficit retained in the finite mass. -/
theorem initialTraceMass_le_traceOrder_excess {q d m : ℕ}
    (τ : Fin (2*q) → FramedShape) (hq : 0 < q) (hd : 0 < d) (γ : ℝ)
    (hcal : (m : ℝ)/(d : ℝ)^2=γ/2)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) :
    initialTraceMass τ (fun _ => false) d m ≤
      (d : ℝ)^(1-(q : ℤ))*rootedGammaExcessMass τ γ d :=
  (initialTraceMass_le_rootedGammaDiagramMass τ hd γ hcal).trans_eq
    (rootedGammaDiagramMass_eq_traceOrder_excess τ γ hq hd hshape)

end EllipsoidFitting.Graph.InitialRootedWick

end

/-! ## `role_budget` -/

section

/-! # Exact joint rooted row-role and local-circle address capacity

The known physical row roles have two address slots each. Middle circles
and literal outer/source losses contribute one each. Singleton circles
supply the exact refund: their original mate is forced by the separately
proved singleton mate theorem. This file proves the actual support capacity,
not a decoder or a bound on the number of configurations.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick
open InitialWrapHermite InitialWrapSurvival OriginalEstimatesProof HorizontalSpaceSupport

def rootedRowRoleClass {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) : RootedRowRoleCode p → Quotient p.square :=
  Sum.elim (fun x => Quotient.mk p.square x.val) Prod.fst

@[simp] theorem rootedRowRoleRow_class {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (z : RootedRowRoleCode p) :
    Quotient.mk p.square (rootedRowRoleRow p z)=rootedRowRoleClass p z := by
  cases z with
  | inl x => rfl
  | inr z => exact endpointRowRole_class p z.1 z.2

/-- Restricting the genuine global row-role equivalence gives all original
physical rows in any one class, without losing an old root's second role. -/
noncomputable def rootedClassRowRoleEquiv {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (hrepeat : ∀ C : Quotient p.square,rowFirst p C< rowLast p C)
    (C : Quotient p.square) :
    {z : RootedRowRoleCode p // rootedRowRoleClass p z=C} ≃
      {x : RowOccurrence τ // Quotient.mk p.square x=C} :=
  Equiv.subtypeEquiv (rootedRowRoleEquiv p hrepeat) (by
    intro z
    change rootedRowRoleClass p z=C ↔ Quotient.mk p.square (rootedRowRoleRow p z)=C
    rw [rootedRowRoleRow_class])

theorem rootedRowRoleSupport_card_of_pairing {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hm : AllSectorMarked p k) :
    (rootedRowRoleSupport p).card=
      (∑ b,(middleRowClasses p b).card)+(∑ b,repeatIndicator k b) :=
  rootedRowRoleSupport_card p k hm (rowFirst_lt_rowLast p k W hshape hm)

noncomputable def rootedRoleAddressSlots {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) : ℕ :=
  2*(rootedRowRoleSupport p).card+(∑ b,(middleCircleClasses p b).card)+(∑ b,circleLoss p b)

/-- The singleton term is retained with its correct negative sign. In
particular this does not bound the unrefunded row-role cost by the budget. -/
theorem rootedRoleAddressSlots_sub_singletons {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hm : AllSectorMarked p k) :
    (rootedRoleAddressSlots p : ℤ)-((singletonCircles p).card : ℤ)=
      2*dimensionDeficit p+(K : ℤ)-2 := by
  have hr := rootedRowRoleSupport_card_of_pairing p k W hshape hm
  have hg := dimensionDeficit_global_middle_identity_of_pairing p k W hshape hm
  have hw : (∑ b,weightedMiddle p b)=
      2*(∑ b,(middleRowClasses p b).card)+(∑ b,(middleCircleClasses p b).card) := by
    simp only [weightedMiddle,Finset.sum_add_distrib,Finset.mul_sum]
  have hrZ := congrArg (fun n : ℕ => (n : ℤ)) hr
  have hwZ := congrArg (fun n : ℕ => (n : ℤ)) hw
  unfold rootedRoleAddressSlots
  push_cast at hrZ hwZ ⊢
  linarith

/-- Actual singleton debt is small enough to take the refund in naturals. -/
theorem singletonCircles_card_le_roleAddressSlots {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (hK : 1 < K)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hm : AllSectorMarked p k) :
    (singletonCircles p).card ≤ rootedRoleAddressSlots p := by
  have hT : (singletonCircles p).card ≤ ∑ b,repeatIndicator k b := by
    rw [←singletonCirclesAt_sum_card p]
    exact Finset.sum_le_sum (fun b _ =>
      singletonCirclesAt_card_le_repeatIndicator p k W hK hshape hm b)
  have hr := rootedRowRoleSupport_card_of_pairing p k W hshape hm
  unfold rootedRoleAddressSlots
  omega

noncomputable def rootedRefundedAddressDegree {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) : ℕ := rootedRoleAddressSlots p-(singletonCircles p).card

theorem rootedRefundedAddressDegree_cast {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (hK : 1 < K)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hm : AllSectorMarked p k) :
    (rootedRefundedAddressDegree p : ℤ)=2*dimensionDeficit p+(K : ℤ)-2 := by
  unfold rootedRefundedAddressDegree
  rw [Nat.cast_sub (singletonCircles_card_le_roleAddressSlots p k W hK hshape hm)]
  exact rootedRoleAddressSlots_sub_singletons p k W hshape hm

/-- At minimal deficit q+r, the literal refunded address degree is at most
4q plus only two further places per excess unit; the exact equation saves two. -/
theorem rootedRefundedAddressDegree_eq_traceOrder_add_excess
    {q r : ℕ} {τ : Fin (2*q) → FramedShape}
    (p : Pattern τ) (k : Fin (2*q) → Fin 5) (W : Pairing p k) (hq : 0 < q)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hm : AllSectorMarked p k)
    (hδ : dimensionDeficit p=(q : ℤ)+(r : ℤ)) :
    rootedRefundedAddressDegree p+2=4*q+2*r := by
  have hK : 1 < 2*q := by omega
  have hh := rootedRefundedAddressDegree_cast p k W hK hshape hm
  push_cast at hh
  omega

/-- The excess index is the actual deficit above the proved mandatory q,
not a freely supplied estimate on the number of address choices. -/
theorem rootedRefundedAddressDegree_eq_trace_excess
    {q : ℕ} {τ : Fin (2*q) → FramedShape}
    (p : Pattern τ) (k : Fin (2*q) → Fin 5) (W : Pairing p k) (hq : 0 < q)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hm : AllSectorMarked p k) :
    rootedRefundedAddressDegree p+2=
      4*q+2*(dimensionDeficit p-(q : ℤ)).toNat := by
  have hgap := dimensionDeficit_ge_traceOrder p k W hq hshape hm
  have hnonneg : 0 ≤ dimensionDeficit p-(q : ℤ) := by omega
  have he := Int.toNat_of_nonneg hnonneg
  apply rootedRefundedAddressDegree_eq_traceOrder_add_excess p k W hq hshape hm
  omega

end EllipsoidFitting.Graph.InitialRootedWick

end

/-! ## `role_packet_rows` -/

section

/-! # Literal row roles and full-root class-slot coordinates

Duplicate roots remain separate physical rows in the role support. The
two unrecorded rows of a class are its actual reduced first/last rows.
Thus each original full-root Fourier slot is retained exactly once.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.RootedRolePacket
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport
open OriginalEstimatesProof.JointRowPartition RootSkeleton

noncomputable def packetRoleRow {K M : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) {X : Finset (RowOccurrence τ)} (e : Fin M ≃ X)
    (q : Quotient (middleRelation p.square e)) :
    MiddleFiber (middleRelation p.square e) q⊕Fin 2 → RowOccurrence τ :=
  Sum.elim (fun i => (e i.val).val)
    (endpointRowRole p (middleClassMap p.square e q))

theorem packetRoleRow_class {K M : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) {X : Finset (RowOccurrence τ)} (e : Fin M ≃ X)
    (q : Quotient (middleRelation p.square e))
    (u : MiddleFiber (middleRelation p.square e) q⊕Fin 2) :
    Quotient.mk p.square (packetRoleRow p e q u)=middleClassMap p.square e q := by
  cases u with
  | inl i => exact congrArg (middleClassMap p.square e) i.property
  | inr i => exact endpointRowRole_class p _ i

theorem packetRoleRow_injective {K M : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (hrepeat : ∀ C : Quotient p.square,rowFirst p C< rowLast p C)
    {X : Finset (RowOccurrence τ)} (e : Fin M ≃ X) (hX : rootedRowRoleSupport p=X)
    (q : Quotient (middleRelation p.square e)) : Function.Injective (packetRoleRow p e q) := by
  have hknown (i : MiddleFiber (middleRelation p.square e) q) :
      (e i.val).val∈rootedRowRoleSupport p := hX ▸ (e i.val).property
  intro u v huv
  cases u with
  | inl u =>
    cases v with
    | inl v =>
      exact congrArg Sum.inl (Subtype.ext (e.injective (Subtype.ext huv)))
    | inr v =>
      change (e u.val).val=endpointRowRole p (middleClassMap p.square e q) v at huv
      exact False.elim (endpointRowRole_not_mem_support p _ v
        (huv ▸ hknown u))
  | inr u =>
    cases v with
    | inl v =>
      change endpointRowRole p (middleClassMap p.square e q) u=(e v.val).val at huv
      exact False.elim (endpointRowRole_not_mem_support p _ u
        (huv.symm ▸ hknown v))
    | inr v =>
      exact congrArg Sum.inr (endpointRowRole_injective p hrepeat _ huv)

theorem packetRoleRow_covers {K M : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) {X : Finset (RowOccurrence τ)} (e : Fin M ≃ X)
    (hX : rootedRowRoleSupport p=X) (q : Quotient (middleRelation p.square e))
    (x : RowOccurrence τ) (hx : Quotient.mk p.square x=middleClassMap p.square e q) :
    ∃ u,packetRoleRow p e q u=x := by
  by_cases hs : x∈rootedRowRoleSupport p
  · have hsX : x∈X := hX ▸ hs
    let i := e.symm ⟨x,hsX⟩
    have hi : (e i).val=x := congrArg Subtype.val (e.apply_symm_apply ⟨x,hsX⟩)
    have hq : Quotient.mk (middleRelation p.square e) i=q := by
      apply (middleClassMap p.square e).injective
      rw [middleClassMap_mk]
      exact (congrArg (Quotient.mk p.square) hi).trans hx
    exact ⟨Sum.inl ⟨i,hq⟩,hi⟩
  · obtain ⟨u,hu⟩ := row_not_mem_support_is_endpoint p x hs
    rw [hx] at hu
    exact ⟨Sum.inr u,hu.symm⟩

noncomputable def packetClassRowEquiv {K M : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (hrepeat : ∀ C : Quotient p.square,rowFirst p C< rowLast p C)
    {X : Finset (RowOccurrence τ)} (e : Fin M ≃ X) (hX : rootedRowRoleSupport p=X)
    (q : Quotient (middleRelation p.square e)) :
    (MiddleFiber (middleRelation p.square e) q⊕Fin 2)≃
      {x : RowOccurrence τ // Quotient.mk p.square x=middleClassMap p.square e q} :=
  Equiv.ofBijective (fun u => ⟨packetRoleRow p e q u,packetRoleRow_class p e q u⟩) (by
    constructor
    · intro u v h
      exact packetRoleRow_injective p hrepeat e hX q (congrArg Subtype.val h)
    · intro x
      obtain ⟨u,hu⟩ := packetRoleRow_covers p e hX q x.val x.property
      exact ⟨u,Subtype.ext hu⟩)

abbrev ClassFullSlots {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (C : Quotient p.square) :=
  {z : FullSlots τ // Quotient.mk p.square (factorRow τ z.1)=C}

noncomputable def packetClassSlotEquiv {K M : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (hrepeat : ∀ C : Quotient p.square,rowFirst p C< rowLast p C)
    {X : Finset (RowOccurrence τ)} (e : Fin M ≃ X) (hX : rootedRowRoleSupport p=X)
    (q : Quotient (middleRelation p.square e)) :
    ClassSlots (middleRelation p.square e) q≃
      ClassFullSlots p (middleClassMap p.square e q) := by
  let f (u : ClassSlots (middleRelation p.square e) q) :
      ClassFullSlots p (middleClassMap p.square e q) :=
    ⟨fullRowSlot τ hshape (packetRoleRow p e q u.1) u.2,by
      rw [fullRowSlot_row,packetRoleRow_class]⟩
  apply Equiv.ofBijective f
  constructor
  · intro u v huv
    have h := congrArg (fullRowSlotCoordinates τ hshape) (congrArg Subtype.val huv)
    simp only [f,fullRowSlotCoordinates_slot] at h
    have hrows : u.1=v.1 := packetRoleRow_injective p hrepeat e hX q
      (congrArg (fun z : RowOccurrence τ×Fin 4 => z.1) h)
    have hslots : u.2=v.2 := congrArg (fun z : RowOccurrence τ×Fin 4 => z.2) h
    exact Prod.ext hrows hslots
  · intro z
    obtain ⟨u,hu⟩ := packetRoleRow_covers p e hX q (factorRow τ z.val.1) z.property
    refine ⟨(u,(fullRowSlotCoordinates τ hshape z.val).2),Subtype.ext ?_⟩
    change fullRowSlot τ hshape (packetRoleRow p e q u)
      (fullRowSlotCoordinates τ hshape z.val).2=z.val
    rw [hu,←fullRowSlotCoordinates_row τ hshape z.val,fullRowSlot_coordinates]

@[simp] theorem packetClassSlotEquiv_slot {K M : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (hrepeat : ∀ C : Quotient p.square,rowFirst p C< rowLast p C)
    {X : Finset (RowOccurrence τ)} (e : Fin M ≃ X) (hX : rootedRowRoleSupport p=X)
    (q : Quotient (middleRelation p.square e)) (u : ClassSlots (middleRelation p.square e) q) :
    (packetClassSlotEquiv p hshape hrepeat e hX q u).val=
      fullRowSlot τ hshape (packetRoleRow p e q u.1) u.2 := rfl

noncomputable def classFullMateMatching {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (W : Pairing p (fun _ => 0)) (C : Quotient p.square) :
    Wick.Pairing (fun z : ClassFullSlots p C => z) := by
  have hmem (z : ClassFullSlots p C) :
      Quotient.mk p.square (factorRow τ (W.val.val z.val).1)=C :=
    (congrArg Prod.fst (W.property z.val)).trans z.property
  let f : Equiv.Perm (ClassFullSlots p C) := {
    toFun := fun z => ⟨W.val.val z.val,hmem z⟩
    invFun := fun z => ⟨W.val.val z.val,hmem z⟩
    left_inv := fun z => Subtype.ext (W.val.property.1 z.val)
    right_inv := fun z => Subtype.ext (W.val.property.1 z.val) }
  exact ⟨f,fun z => Subtype.ext (W.val.property.1 z.val),fun z hz =>
    W.val.property.2 z.val (congrArg Sigma.fst (congrArg Subtype.val hz))⟩

end EllipsoidFitting.Graph.InitialRootedWick.RootedRolePacket

end

/-! ## `role_packet` -/

section

/-! # Actual rooted role packets and original-slot mate lookup

The finite packet contains the literal role-support partition, actual
reduced first/last row addresses, and the original full-root class Wick
involutions. A fixed row/slot reader reconstructs every actual mate in a
class meeting the role support. This is exact data, not a counting premise.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.RootedRolePacket
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport
open OriginalEstimatesProof.JointRowPartition RootSkeleton

noncomputable def actualRolePacket {K M N : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (hrepeat : ∀ C : Quotient p.square,rowFirst p C< rowLast p C)
    {X : Finset (RowOccurrence τ)} (e : Fin M ≃ X) (hX : rootedRowRoleSupport p=X)
    (address : RowOccurrence τ → Fin N) (W : Pairing p (fun _ => 0)) : ActualPacket M N :=
  ⟨middleRelation p.square e,fun q =>
    (address (endpointRowRole p (middleClassMap p.square e q) 0),
     address (endpointRowRole p (middleClassMap p.square e q) 1),
     (unrestrictedRolePairingEquiv (packetClassSlotEquiv p hshape hrepeat e hX q)).symm
       (classFullMateMatching p W (middleClassMap p.square e q)))⟩

theorem actualRolePacket_mate {K M N : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (hrepeat : ∀ C : Quotient p.square,rowFirst p C< rowLast p C)
    {X : Finset (RowOccurrence τ)} (e : Fin M ≃ X) (hX : rootedRowRoleSupport p=X)
    (address : RowOccurrence τ → Fin N) (W : Pairing p (fun _ => 0))
    (q : Quotient (middleRelation p.square e)) (u : ClassSlots (middleRelation p.square e) q) :
    (packetClassSlotEquiv p hshape hrepeat e hX q
      (((actualRolePacket p hshape hrepeat e hX address W).2 q).2.2.val u)).val=
      W.val.val (packetClassSlotEquiv p hshape hrepeat e hX q u).val := by
  change ((packetClassSlotEquiv p hshape hrepeat e hX q)
    ((packetClassSlotEquiv p hshape hrepeat e hX q).symm
      ((classFullMateMatching p W (middleClassMap p.square e q)).val
        (packetClassSlotEquiv p hshape hrepeat e hX q u)))).val=_
  rw [Equiv.apply_symm_apply]
  rfl

def packetRowReader {K M N : ℕ} {τ : Fin K → FramedShape}
    (token : Fin M → RowOccurrence τ) (readRow : Fin N → RowOccurrence τ)
    (P : ActualPacket M N) (q : Quotient P.1) :
    MiddleFiber P.1 q⊕Fin 2 → RowOccurrence τ :=
  Sum.elim (fun i => token i.val)
    (Fin.cases (readRow (P.2 q).1) (fun _ => readRow (P.2 q).2.1))

noncomputable def packetSlotReader {K M N : ℕ} {τ : Fin K → FramedShape}
    (hshape : ∀ b,ProperHorizontalShape (τ b))
    (token : Fin M → RowOccurrence τ) (readRow : Fin N → RowOccurrence τ)
    (P : ActualPacket M N) (q : Quotient P.1) (u : ClassSlots P.1 q) : FullSlots τ :=
  fullRowSlot τ hshape (packetRowReader token readRow P q u.1) u.2

def packetMateGraph {K M N : ℕ} {τ : Fin K → FramedShape}
    (hshape : ∀ b,ProperHorizontalShape (τ b))
    (token : Fin M → RowOccurrence τ) (readRow : Fin N → RowOccurrence τ)
    (P : ActualPacket M N) (x y : FullSlots τ) : Prop :=
  ∃ q,∃ u : ClassSlots P.1 q,
    packetSlotReader hshape token readRow P q u=x ∧
      packetSlotReader hshape token readRow P q ((P.2 q).2.2.val u)=y

theorem packetRowReader_actual {K M N : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (hrepeat : ∀ C : Quotient p.square,rowFirst p C< rowLast p C)
    {X : Finset (RowOccurrence τ)} (e : Fin M ≃ X) (hX : rootedRowRoleSupport p=X)
    (address : RowOccurrence τ → Fin N) (W : Pairing p (fun _ => 0))
    (readRow : Fin N → RowOccurrence τ) (hread : ∀ x,readRow (address x)=x)
    (q : Quotient (middleRelation p.square e))
    (u : MiddleFiber (middleRelation p.square e) q⊕Fin 2) :
    packetRowReader (fun i => (e i).val) readRow
      (actualRolePacket p hshape hrepeat e hX address W) q u=packetRoleRow p e q u := by
  cases u with
  | inl i => rfl
  | inr i =>
    fin_cases i
    · exact hread _
    · exact hread _

theorem packetSlotReader_actual {K M N : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (hrepeat : ∀ C : Quotient p.square,rowFirst p C< rowLast p C)
    {X : Finset (RowOccurrence τ)} (e : Fin M ≃ X) (hX : rootedRowRoleSupport p=X)
    (address : RowOccurrence τ → Fin N) (W : Pairing p (fun _ => 0))
    (readRow : Fin N → RowOccurrence τ) (hread : ∀ x,readRow (address x)=x)
    (q : Quotient (middleRelation p.square e)) (u : ClassSlots (middleRelation p.square e) q) :
    packetSlotReader hshape (fun i => (e i).val) readRow
      (actualRolePacket p hshape hrepeat e hX address W) q u=
        (packetClassSlotEquiv p hshape hrepeat e hX q u).val := by
  rw [packetClassSlotEquiv_slot]
  unfold packetSlotReader
  rw [packetRowReader_actual p hshape hrepeat e hX address W readRow hread q u.1]

def ClassTouchesRoles {K M : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) {X : Finset (RowOccurrence τ)} (e : Fin M ≃ X) (x : FullSlots τ) : Prop :=
  ∃ i : Fin M,Quotient.mk p.square (factorRow τ x.1)=Quotient.mk p.square (e i).val

/-- The packet reader recovers actual original mates, including rows that
are not themselves role tokens but are endpoints of a role-token class. -/
theorem packetMateGraph_actual {K M N : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (hrepeat : ∀ C : Quotient p.square,rowFirst p C< rowLast p C)
    {X : Finset (RowOccurrence τ)} (e : Fin M ≃ X) (hX : rootedRowRoleSupport p=X)
    (address : RowOccurrence τ → Fin N) (W : Pairing p (fun _ => 0))
    (readRow : Fin N → RowOccurrence τ) (hread : ∀ x,readRow (address x)=x)
    (x y : FullSlots τ) :
    packetMateGraph hshape (fun i => (e i).val) readRow
      (actualRolePacket p hshape hrepeat e hX address W) x y ↔
        ClassTouchesRoles p e x ∧ W.val.val x=y := by
  constructor
  · rintro ⟨q,u,hx,hy⟩
    have hs : (packetClassSlotEquiv p hshape hrepeat e hX q u).val=x :=
      (packetSlotReader_actual p hshape hrepeat e hX address W readRow hread q u).symm.trans hx
    have hcl : Quotient.mk p.square (factorRow τ x.1)=middleClassMap p.square e q := by
      rw [←hs]
      exact (packetClassSlotEquiv p hshape hrepeat e hX q u).property
    obtain ⟨i,hi⟩ := Quotient.exists_rep q
    refine ⟨⟨i,?_⟩,?_⟩
    · exact hcl.trans (congrArg (middleClassMap p.square e) hi.symm)
    · have hm := actualRolePacket_mate p hshape hrepeat e hX address W q u
      have hh := packetSlotReader_actual p hshape hrepeat e hX address W readRow hread q
        (((actualRolePacket p hshape hrepeat e hX address W).2 q).2.2.val u)
      rw [hm,hs] at hh
      exact hh.symm.trans hy
  · rintro ⟨⟨i,hi⟩,hy⟩
    let q : Quotient (middleRelation p.square e) := Quotient.mk _ i
    have hcl : Quotient.mk p.square (factorRow τ x.1)=middleClassMap p.square e q := hi
    obtain ⟨u,hu⟩ := (packetClassSlotEquiv p hshape hrepeat e hX q).surjective ⟨x,hcl⟩
    have hsrc : (packetClassSlotEquiv p hshape hrepeat e hX q u).val=x := congrArg Subtype.val hu
    refine ⟨q,u,?_,?_⟩
    · exact (packetSlotReader_actual p hshape hrepeat e hX address W readRow hread q u).trans hsrc
    · exact (packetSlotReader_actual p hshape hrepeat e hX address W readRow hread q _).trans
        ((actualRolePacket_mate p hshape hrepeat e hX address W q u).trans
          ((congrArg W.val.val hsrc).trans hy))

/-- Equal true role packets supply a common original-slot mate lookup.
No equality of the whole rooted quotient is assumed. -/
theorem actualRolePacket_eq_mates {K M N : ℕ} {τ : Fin K → FramedShape}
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
    (x : FullSlots τ) (hx : ClassTouchesRoles p e x) :
    W.val.val x=V.val.val x := by
  have hgraph := (packetMateGraph_actual p hshape hp e hX address W readRow hread x (W.val.val x)).mpr
    ⟨hx,rfl⟩
  rw [hpacket] at hgraph
  exact ((packetMateGraph_actual q hshape hq e hY address V readRow hread x (W.val.val x)).mp hgraph).2.symm

end EllipsoidFitting.Graph.InitialRootedWick.RootedRolePacket

end
