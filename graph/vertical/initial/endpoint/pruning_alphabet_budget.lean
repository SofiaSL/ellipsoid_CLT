import graph.vertical.initial.middle_singleton_excess
import graph.vertical.initial.rooted.role_packet
import graph.vertical.initial.structural_inflation
import graph.vertical.initial.endpoint.refund_count
import graph.vertical.initial.joint.row_alphabet_budget
import graph.vertical.initial.sparse_original_edges

/-!
# Pruning alphabet budget

This module collects the following parts, each in its own section:

- `singleton_packet`: Genuine endpoint-singleton constraints on the actual rooted packet
- `singleton_refund`: Actual singleton refunds and the original joint row alphabet
- `pruning_alphabet_budget`: Fixed-metadata alphabet for actual row and sparse-circle data
-/

/-! ## `singleton_packet` -/

section

/-! # Genuine endpoint-singleton constraints on the actual rooted packet

The singleton copies whose old root anchor is not a middle row provide
literal distinct root tokens and literal distinct old endpoint addresses.
The original marked sector pairing supplies both root-old truth and row
repetition. Completion is only the checked allRootsPairing construction.
These actual packet constraints realize the proved ambient-address refund;
no endpoint-position injection or desired counting bound is assumed.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport RootedRolePacket
open OriginalEstimatesProof.JointRowPartition

noncomputable def endpointSingletonCopies {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) : Finset (Fin K) :=
  Finset.univ.filter (fun b => (singletonCirclesAt p b).Nonempty ∧
    Quotient.mk p.square (Sum.inr b)∉middleRowClasses p b)

@[simp] theorem mem_endpointSingletonCopies {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (b : Fin K) :
    b∈endpointSingletonCopies p ↔ (singletonCirclesAt p b).Nonempty ∧
      Quotient.mk p.square (Sum.inr b)∉middleRowClasses p b := by
  simp only [endpointSingletonCopies,Finset.mem_filter,Finset.mem_univ,true_and]

theorem endpointSingleton_rootIsOld {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (hK : 1< K)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hm : AllSectorMarked p k)
    (b : endpointSingletonCopies p) : RootIsOld p b.val := by
  obtain ⟨C,hC⟩ := ((mem_endpointSingletonCopies p b.val).mp b.property).1
  have hk := singletonCirclesAt_sector_zero p k W hK hshape hm b.val C hC
  simpa only [SectorMarked,hk,ite_true] using hm b.val

noncomputable def endpointSingletonOldIndex {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (hK : 1< K)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hm : AllSectorMarked p k)
    (b : endpointSingletonCopies p) : Fin (τ b.val).squares :=
  Classical.choose (endpointSingleton_rootIsOld p k W hK hshape hm b)

theorem endpointSingletonOldIndex_spec {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (hK : 1< K)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hm : AllSectorMarked p k)
    (b : endpointSingletonCopies p) :
    p.square.r (Sum.inl ⟨b.val,endpointSingletonOldIndex p k W hK hshape hm b⟩) (Sum.inr b.val) :=
  Classical.choose_spec (endpointSingleton_rootIsOld p k W hK hshape hm b)

theorem endpointSingletonOldIndex_unique {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (hK : 1< K)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hm : AllSectorMarked p k)
    (b : endpointSingletonCopies p) (u : Fin (τ b.val).squares)
    (hu : p.square.r (Sum.inl ⟨b.val,u⟩) (Sum.inr b.val)) :
    u=endpointSingletonOldIndex p k W hK hshape hm b := by
  exact p.source_square_injective b.val _ _
    (p.square.trans hu (p.square.symm (endpointSingletonOldIndex_spec p k W hK hshape hm b)))

noncomputable def endpointSingletonAnchor {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (hK : 1< K)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hm : AllSectorMarked p k) :
    endpointSingletonCopies p ↪ RowOccurrence τ where
  toFun b := Sum.inl ⟨b.val,endpointSingletonOldIndex p k W hK hshape hm b⟩
  inj' := by
    intro b c he
    apply Subtype.ext
    exact congrArg (rowCopy τ) he

theorem endpointSingletonAnchor_class {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (hK : 1< K)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hm : AllSectorMarked p k)
    (b : endpointSingletonCopies p) :
    Quotient.mk p.square (endpointSingletonAnchor p k W hK hshape hm b)=
      Quotient.mk p.square (Sum.inr b.val) :=
  Quotient.sound (endpointSingletonOldIndex_spec p k W hK hshape hm b)

theorem endpointSingletonAnchor_not_mem_support {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (hK : 1< K)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hm : AllSectorMarked p k)
    (b : endpointSingletonCopies p) :
    endpointSingletonAnchor p k W hK hshape hm b∉rootedRowRoleSupport p := by
  intro hs
  have hmid := (repeated_old_anchor_known_iff p b.val
    (endpointSingletonOldIndex p k W hK hshape hm b)
    (endpointSingletonOldIndex_spec p k W hK hshape hm b)).mp hs
  exact ((mem_endpointSingletonCopies p b.val).mp b.property).2 hmid

theorem endpointSingletonRoot_mem_support {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (hK : 1< K)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hm : AllSectorMarked p k)
    (b : endpointSingletonCopies p) : Sum.inr b.val∈rootedRowRoleSupport p := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,Or.inl ?_⟩
  change ¬¬RootIsOld p b.val
  exact not_not_intro (endpointSingleton_rootIsOld p k W hK hshape hm b)

noncomputable def endpointSingletonRootToken {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (hK : 1< K)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hm : AllSectorMarked p k) :
    endpointSingletonCopies p ↪ rootedRowRoleSupport p where
  toFun b := ⟨Sum.inr b.val,endpointSingletonRoot_mem_support p k W hK hshape hm b⟩
  inj' := by
    intro b c he
    exact Subtype.ext (Sum.inr.inj (congrArg Subtype.val he))

private theorem exists_endpointSingletonSide {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (hK : 1< K)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hm : AllSectorMarked p k)
    (b : endpointSingletonCopies p) :
    ∃ s : Fin 2,endpointSingletonAnchor p k W hK hshape hm b=
      endpointRowRole p (Quotient.mk p.square (Sum.inr b.val)) s := by
  have h := row_not_mem_support_is_endpoint p (endpointSingletonAnchor p k W hK hshape hm b)
    (endpointSingletonAnchor_not_mem_support p k W hK hshape hm b)
  rw [endpointSingletonAnchor_class p k W hK hshape hm b] at h
  exact h

noncomputable def endpointSingletonSide {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (hK : 1< K)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hm : AllSectorMarked p k)
    (b : endpointSingletonCopies p) : Fin 2 :=
  Classical.choose (exists_endpointSingletonSide p k W hK hshape hm b)

theorem endpointSingletonSide_spec {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (hK : 1< K)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hm : AllSectorMarked p k)
    (b : endpointSingletonCopies p) :
    endpointSingletonAnchor p k W hK hshape hm b=
      endpointRowRole p (Quotient.mk p.square (Sum.inr b.val))
        (endpointSingletonSide p k W hK hshape hm b) :=
  Classical.choose_spec (exists_endpointSingletonSide p k W hK hshape hm b)

noncomputable def endpointSingletonTokenIndex {K M t : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (hK : 1< K)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hm : AllSectorMarked p k)
    (e : Fin M ≃ rootedRowRoleSupport p) (d : Fin t ≃ endpointSingletonCopies p) : Fin t ↪ Fin M :=
  d.toEmbedding.trans ((endpointSingletonRootToken p k W hK hshape hm).trans e.symm.toEmbedding)

noncomputable def endpointSingletonAnchorAddress {K t N : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (hK : 1< K)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hm : AllSectorMarked p k)
    (d : Fin t ≃ endpointSingletonCopies p) (address : RowOccurrence τ ↪ Fin N) : Fin t ↪ Fin N :=
  d.toEmbedding.trans ((endpointSingletonAnchor p k W hK hshape hm).trans address)

theorem endpointSingletonTokenIndex_row {K M t : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (hK : 1< K)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hm : AllSectorMarked p k)
    (e : Fin M ≃ rootedRowRoleSupport p) (d : Fin t ≃ endpointSingletonCopies p) (i : Fin t) :
    (e (endpointSingletonTokenIndex p k W hK hshape hm e d i)).val=Sum.inr (d i).val := by
  change (e (e.symm (endpointSingletonRootToken p k W hK hshape hm (d i)))).val=_
  rw [Equiv.apply_symm_apply]
  rfl

/-- Read either actual endpoint from its joint packet without selecting any
new literal target address. -/
theorem actualRolePacket_endpoint {K M N : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (hrepeat : ∀ C : Quotient p.square,rowFirst p C< rowLast p C)
    (e : Fin M ≃ rootedRowRoleSupport p) (address : RowOccurrence τ → Fin N)
    (W : Pairing p (fun _ => 0)) (q : Quotient (middleRelation p.square e)) (s : Fin 2) :
    classPacketEndpoints (actualRolePacket p hshape hrepeat e rfl address W).2 (q,s)=
      address (endpointRowRole p (middleClassMap p.square e q) s) := by
  fin_cases s <;> rfl

/-- The actual completed packet satisfies the literal distinct-anchor
constraints of the checked global endpoint refund, with original k kept. -/
theorem actualRolePacket_endpointSingleton_constraints {K M t N : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (hK : 1< K)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hm : AllSectorMarked p k)
    (e : Fin M ≃ rootedRowRoleSupport p) (d : Fin t ≃ endpointSingletonCopies p)
    (address : RowOccurrence τ ↪ Fin N) :
    let P := actualRolePacket p hshape (rowFirst_lt_rowLast p k W hshape hm) e rfl address
      (allRootsPairing p k hm W)
    ∀ i : Fin t,classPacketEndpoints P.2
      (markedEndpointPosition (endpointSingletonTokenIndex p k W hK hshape hm e d)
        (fun j => endpointSingletonSide p k W hK hshape hm (d j)) P.1 i)=
      endpointSingletonAnchorAddress p k W hK hshape hm d address i := by
  intro P i
  change classPacketEndpoints P.2
    (Quotient.mk (middleRelation p.square e) (endpointSingletonTokenIndex p k W hK hshape hm e d i),
      endpointSingletonSide p k W hK hshape hm (d i))=_
  rw [actualRolePacket_endpoint p hshape (rowFirst_lt_rowLast p k W hshape hm) e address
    (allRootsPairing p k hm W)]
  rw [middleClassMap_mk,endpointSingletonTokenIndex_row p k W hK hshape hm e d i]
  exact congrArg address (endpointSingletonSide_spec p k W hK hshape hm (d i)).symm

end EllipsoidFitting.Graph.InitialRootedWick

end

/-! ## `singleton_refund` -/

section

/-! # Actual singleton refunds and the original joint row alphabet

Every singleton class belongs to one repeated copy, and that copy has at
most one singleton. Removing precisely the known-old-anchor copies leaves
the actual endpoint debt count. The true completed role packet inhabits its
restricted alphabet, whose joint packet/local-code constants fit the original
source vertex allowance. No final configuration injection is assumed.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport RootedRolePacket
open OriginalEstimatesProof.JointRowPartition CompletedTrace

noncomputable def singletonDebtCopies {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) : Finset (Fin K) :=
  Finset.univ.filter (fun b => (singletonCirclesAt p b).Nonempty)

@[simp] theorem mem_singletonDebtCopies {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (b : Fin K) :
    b∈singletonDebtCopies p ↔ (singletonCirclesAt p b).Nonempty := by
  simp only [singletonDebtCopies,Finset.mem_filter,Finset.mem_univ,true_and]

theorem singletonDebtCopies_card_eq {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (hK : 1< K)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hm : AllSectorMarked p k) :
    (singletonDebtCopies p).card=(singletonCircles p).card := by
  have hsum : (∑ b : Fin K,if b∈singletonDebtCopies p then (1 : ℕ) else 0)=
      (singletonDebtCopies p).card := by
    have heq : Finset.univ.filter (fun b : Fin K => b∈singletonDebtCopies p)=
        singletonDebtCopies p := by ext b;simp
    rw [←Finset.sum_filter,heq]
    simp
  rw [←hsum,←singletonCirclesAt_sum_card p]
  apply Finset.sum_congr rfl
  intro b _
  have hcap : (singletonCirclesAt p b).card≤1 :=
    Finset.card_le_one.mpr (fun C hC D hD =>
      singletonCirclesAt_subsingleton p k W hK hshape hm b hC hD)
  by_cases hb : b∈singletonDebtCopies p
  · rw [ite_eq_left hb]
    have hp := Finset.card_pos.mpr ((mem_singletonDebtCopies p b).mp hb)
    omega
  · rw [ite_eq_right hb]
    have hn : ¬(singletonCirclesAt p b).Nonempty :=
      fun h => hb ((mem_singletonDebtCopies p b).mpr h)
    have he := Finset.not_nonempty_iff_eq_empty.mp hn
    rw [he,Finset.card_empty]

theorem endpointSingletonCopies_card_add_middle {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (hK : 1< K)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hm : AllSectorMarked p k) :
    (endpointSingletonCopies p).card+(middleSingletonCopies p).card=
      (singletonCircles p).card := by
  let mid := fun b : Fin K => Quotient.mk p.square (Sum.inr b)∈middleRowClasses p b
  have hb : (singletonDebtCopies p).filter mid=middleSingletonCopies p := by
    ext b
    simp [singletonDebtCopies,middleSingletonCopies,mid]
  have he : (singletonDebtCopies p).filter (fun b => ¬mid b)=endpointSingletonCopies p := by
    ext b
    simp [singletonDebtCopies,endpointSingletonCopies,mid]
  have hsplit := Finset.card_filter_add_card_filter_not (s:=singletonDebtCopies p) mid
  rw [hb,he,singletonDebtCopies_card_eq p k W hK hshape hm] at hsplit
  omega

theorem endpointSingletonCopies_card_eq_sub_middle {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (hK : 1< K)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hm : AllSectorMarked p k) :
    (endpointSingletonCopies p).card=(singletonCircles p).card-(middleSingletonCopies p).card := by
  have h := endpointSingletonCopies_card_add_middle p k W hK hshape hm
  omega

/-- Literal distinct roots already bound the number of actual refunds by
the number of known role tokens. -/
theorem endpointSingletonCopies_card_le_roles {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (hK : 1< K)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hm : AllSectorMarked p k) :
    (endpointSingletonCopies p).card≤(rootedRowRoleSupport p).card := by
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using
    Nat.card_le_card_of_injective (endpointSingletonRootToken p k W hK hshape hm)
      (endpointSingletonRootToken p k W hK hshape hm).injective

/-- A genuine restricted packet, not merely the existence of an abstract
endpoint constraint compatible with an arbitrary partition. -/
noncomputable def actualEndpointSingletonRestrictedPacket
    {K M t N : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (hK : 1< K)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hm : AllSectorMarked p k)
    (e : Fin M ≃ rootedRowRoleSupport p) (d : Fin t ≃ endpointSingletonCopies p)
    (address : RowOccurrence τ ↪ Fin N) :
    EndpointRestrictedActualPacket (endpointSingletonTokenIndex p k W hK hshape hm e d)
      (fun j => endpointSingletonSide p k W hK hshape hm (d j))
      (endpointSingletonAnchorAddress p k W hK hshape hm d address) :=
  ⟨actualRolePacket p hshape (rowFirst_lt_rowLast p k W hshape hm) e rfl address
      (allRootsPairing p k hm W),
    actualRolePacket_endpointSingleton_constraints p k W hK hshape hm e d address⟩

/-- The cardinal bound applies to the alphabet containing the TRUE packet
and all true normal-row local codes. No extra root-matching alphabet is
multiplied in. The same single original vertex allowance pays both constants. -/
theorem actualEndpointSingletonRowAlphabet_card_le
    {K Dv N : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (hK : 1< K)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hm : AllSectorMarked p k)
    (hbudget : ∀ b,(τ b).squares+((τ b).interior+2)≤ Dv)
    (R : Finset (RowOccurrence τ)) (hR : R⊆normalRows p)
    (e : Fin (rootedRowRoleSupport p).card ≃ rootedRowRoleSupport p)
    (d : Fin (endpointSingletonCopies p).card ≃ endpointSingletonCopies p)
    (address : RowOccurrence τ ↪ Fin N) :
    Nat.card (EndpointRestrictedActualPacket (endpointSingletonTokenIndex p k W hK hshape hm e d)
      (fun j => endpointSingletonSide p k W hK hshape hm (d j))
      (endpointSingletonAnchorAddress p k W hK hshape hm d address) × (R→ FullRowMateCode))≤
      27^(K*(Dv+2))*N^(2*(rootedRowRoleSupport p).card-(endpointSingletonCopies p).card) := by
  have hN : Nat.card (RowOccurrence τ)≤ N := by
    simpa only [Nat.card_fin] using Nat.card_le_card_of_injective address address.injective
  exact refunded_joint_row_packet_local_code_card_le p hshape hbudget R hR hN
    (endpointSingletonTokenIndex p k W hK hshape hm e d)
    (fun j => endpointSingletonSide p k W hK hshape hm (d j))
    (endpointSingletonAnchorAddress p k W hK hshape hm d address)

/-- The actual refunded row exponent and the remaining middle/loss circle
addresses are exactly the already proved excess-sensitive address degree. -/
theorem endpointSingleton_row_circle_degree_eq {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (hK : 1< K)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hm : AllSectorMarked p k) :
    (2*(rootedRowRoleSupport p).card-(endpointSingletonCopies p).card)+
      (∑ b,(middleCircleClasses p b).card)+(∑ b,circleLoss p b)=
      endpointSingletonAddressDegree p := by
  have he := endpointSingletonCopies_card_eq_sub_middle p k W hK hshape hm
  have ht := endpointSingletonCopies_card_le_roles p k W hK hshape hm
  unfold endpointSingletonAddressDegree rootedRoleAddressSlots
  omega

end EllipsoidFitting.Graph.InitialRootedWick

end

/-! ## `pruning_alphabet_budget` -/

section

/-! # Fixed-metadata alphabet for actual row and sparse-circle data

The true restricted row packet and every normal-row local symbol share one
original vertex allowance. The successive sparse pruning partners contribute
one ambient address per exceptional physical circle and contain no final
root matching. Their joint exponent is the actual endpoint-refunded address
degree. This counts a fixed-metadata ALPHABET only, without asserting global
configuration injectivity or enumeration of varying metadata.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport RootedRolePacket RootSkeleton
open OriginalEstimatesProof.JointRowPartition

abbrev EndpointPruningAlphabet {K U : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (hK : 1< K)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hm : AllSectorMarked p k)
    (R : Finset (RowOccurrence τ))
    (e : Fin (rootedRowRoleSupport p).card ≃ rootedRowRoleSupport p)
    (d : Fin (endpointSingletonCopies p).card ≃ endpointSingletonCopies p)
    (address : RowOccurrence τ ↪ Fin U) :=
  (EndpointRestrictedActualPacket (endpointSingletonTokenIndex p k W hK hshape hm e d)
    (fun j => endpointSingletonSide p k W hK hshape hm (d j))
    (endpointSingletonAnchorAddress p k W hK hshape hm d address) × (R→ FullRowMateCode)) ×
      SparsePruningPartners τ (exceptionalPhysicalCircles p)

/-- The true record belongs to this alphabet. Its two parts use the SAME
actual completion of the original marked sector pairing. In particular the
pruning vector does not silently contain a contracted remainder matching. -/
noncomputable def actualEndpointPruningCode {K U : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (hK : 1< K)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hm : AllSectorMarked p k)
    (R : Finset (RowOccurrence τ)) (hR : R⊆normalRows p)
    (e : Fin (rootedRowRoleSupport p).card ≃ rootedRowRoleSupport p)
    (d : Fin (endpointSingletonCopies p).card ≃ endpointSingletonCopies p)
    (address : RowOccurrence τ ↪ Fin U) : EndpointPruningAlphabet p k W hK hshape hm R e d address :=
  ((actualEndpointSingletonRestrictedPacket p k W hK hshape hm e d address,
    normalComponentCode p (allRootsPairing p k hm W) hshape
      (rowFirst_lt_rowLast p k W hshape hm) R hR),
    sparsePruningPartners τ hshape (exceptionalPhysicalCircles p) (allRootsPairing p k hm W).val)

/-- No independent root-matching alphabet is appended. The upper bound on
exceptional physical circles may be strict, which only improves this count. -/
theorem endpointPruningAlphabet_card_le_degree {K Dv U : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (hK : 1< K)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hm : AllSectorMarked p k)
    (hbudget : ∀ b,(τ b).squares+((τ b).interior+2)≤ Dv)
    (R : Finset (RowOccurrence τ)) (hR : R⊆normalRows p)
    (e : Fin (rootedRowRoleSupport p).card ≃ rootedRowRoleSupport p)
    (d : Fin (endpointSingletonCopies p).card ≃ endpointSingletonCopies p)
    (address : RowOccurrence τ ↪ Fin U)
    (hU : Nat.card (FullSlots τ)≤ U) (hUpos : 1≤ U) :
    Nat.card (EndpointPruningAlphabet p k W hK hshape hm R e d address)≤
      27^(K*(Dv+2))*U^endpointSingletonAddressDegree p := by
  have hrow := actualEndpointSingletonRowAlphabet_card_le p k W hK hshape hm hbudget R hR e d address
  have hcircle := exceptionalPruningPartners_card_le p hshape U hU hUpos
  rw [EndpointPruningAlphabet,Nat.card_prod]
  apply (Nat.mul_le_mul hrow hcircle).trans_eq
  rw [Nat.mul_assoc,←pow_add,←Nat.add_assoc,
    endpointSingleton_row_circle_degree_eq p k W hK hshape hm]

/-- At K=2q the mandatory deficit gap and the actual known-anchor debt
bound give the critical 4q-2 address degree, with four further powers per
unit of genuine deficit excess. This is still a fixed-metadata alphabet. -/
theorem endpointPruningAlphabet_card_le_trace_excess
    {q Dv U : ℕ} {τ : Fin (2*q) → FramedShape}
    (p : Pattern τ) (k : Fin (2*q) → Fin 5) (W : Pairing p k) (hq : 0< q)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hm : AllSectorMarked p k)
    (hbudget : ∀ b,(τ b).squares+((τ b).interior+2)≤ Dv)
    (R : Finset (RowOccurrence τ)) (hR : R⊆normalRows p)
    (e : Fin (rootedRowRoleSupport p).card ≃ rootedRowRoleSupport p)
    (d : Fin (endpointSingletonCopies p).card ≃ endpointSingletonCopies p)
    (address : RowOccurrence τ ↪ Fin U)
    (hU : Nat.card (FullSlots τ)≤ U) (hUpos : 1≤ U) :
    Nat.card (EndpointPruningAlphabet p k W (by omega) hshape hm R e d address)≤
      27^((2*q)*(Dv+2))*U^(4*q+4*(dimensionDeficit p-(q : ℤ)).toNat-2) := by
  have hK : 1<2*q := by omega
  have hdegree := endpointSingletonAddressDegree_le_trace_excess p k W hq hshape hm
  have hdeg : endpointSingletonAddressDegree p≤4*q+4*(dimensionDeficit p-(q : ℤ)).toNat-2 := by
    omega
  exact (endpointPruningAlphabet_card_le_degree p k W hK hshape hm hbudget
    R hR e d address hU hUpos).trans
    (Nat.mul_le_mul_left _ (pow_le_pow_right' hUpos hdeg))

end EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace

end
