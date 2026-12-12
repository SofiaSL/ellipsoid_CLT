import graph.vertical.initial.processed
import Mathlib.Data.Finset.Max
import graph.vertical.initial.joint.row_alphabet_budget

/-!
# Original slot pool budget

This module collects the following parts, each in its own section:

- `canonical_frontier`: Canonical original-slot frontier from common finite state
- `flagged_row_alphabet_budget`: Exploration tags share the original row alphabet budget
- `original_slot_pool_budget`: The literal original slot pool has the original polynomial budget
-/

/-! ## `canonical_frontier` -/

section

/-! # Canonical original-slot frontier from common finite state

The enumeration depends only on the original source family. The selected
slot is the least-ranked known-row slot above an unprocessed physical node.
Neither a pairing nor any unknown quotient occurs in the selection rule.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport RootSkeleton

noncomputable def originalSlotRank {K : ℕ} (τ : Fin K → FramedShape) :
    FullSlots τ ≃ Fin (Fintype.card (FullSlots τ)) := Fintype.equivFin _

noncomputable def leastFrontierSlot {K : ℕ} (τ : Fin K → FramedShape)
    (A : Finset (RowOccurrence τ)) (Z : Finset (TraceCircleIndex τ))
    (h : (frontierSlots τ A Z).Nonempty) : FullSlots τ :=
  (originalSlotRank τ).symm
    (((frontierSlots τ A Z).image (originalSlotRank τ)).min' (h.image _))

theorem leastFrontierSlot_mem {K : ℕ} (τ : Fin K → FramedShape)
    (A : Finset (RowOccurrence τ)) (Z : Finset (TraceCircleIndex τ))
    (h : (frontierSlots τ A Z).Nonempty) :
    leastFrontierSlot τ A Z h∈frontierSlots τ A Z := by
  have hm := Finset.min'_mem ((frontierSlots τ A Z).image (originalSlotRank τ)) (h.image _)
  obtain ⟨z,hz,he⟩ := Finset.mem_image.mp hm
  unfold leastFrontierSlot
  rw [←he,Equiv.symm_apply_apply]
  exact hz

theorem leastFrontierSlot_rank_le {K : ℕ} (τ : Fin K → FramedShape)
    (A : Finset (RowOccurrence τ)) (Z : Finset (TraceCircleIndex τ))
    (h : (frontierSlots τ A Z).Nonempty) (z : FullSlots τ)
    (hz : z∈frontierSlots τ A Z) :
    originalSlotRank τ (leastFrontierSlot τ A Z h)≤ originalSlotRank τ z := by
  unfold leastFrontierSlot
  rw [Equiv.apply_symm_apply]
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨z,hz,rfl⟩)

noncomputable def canonicalFrontier {K : ℕ} (τ : Fin K → FramedShape)
    (A : Finset (RowOccurrence τ)) (Z : Finset (TraceCircleIndex τ)) :
    Option (FullSlots τ) :=
  if h : (frontierSlots τ A Z).Nonempty then some (leastFrontierSlot τ A Z h) else none

theorem canonicalFrontier_some_mem {K : ℕ} (τ : Fin K → FramedShape)
    (A : Finset (RowOccurrence τ)) (Z : Finset (TraceCircleIndex τ)) (z : FullSlots τ)
    (hz : canonicalFrontier τ A Z=some z) : z∈frontierSlots τ A Z := by
  unfold canonicalFrontier at hz
  split_ifs at hz with h
  · have he := Option.some.inj hz
    rw [←he]
    exact leastFrontierSlot_mem τ A Z h

theorem canonicalFrontier_exists {K : ℕ} (τ : Fin K → FramedShape)
    (A : Finset (RowOccurrence τ)) (Z : Finset (TraceCircleIndex τ))
    (h : (frontierSlots τ A Z).Nonempty) :
    ∃ z : FullSlots τ,canonicalFrontier τ A Z=some z ∧ z∈frontierSlots τ A Z := by
  exact ⟨leastFrontierSlot τ A Z h,by simp only [canonicalFrontier,dite_eq_left h],
    leastFrontierSlot_mem τ A Z h⟩

/-- For the actual semantic row state, unfinished processing always has a
canonically chosen genuine original-slot frontier. -/
theorem canonicalFrontier_fromProcessed_exists {K : ℕ} (τ : Fin K → FramedShape)
    (hK : 0< K) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (Z : Finset (TraceCircleIndex τ)) (hZ : Z≠Finset.univ) :
    ∃ z : FullSlots τ,canonicalFrontier τ (knownRowsFromProcessed τ Z) Z=some z ∧
      slotRow τ z∈knownRowsFromProcessed τ Z ∧ slotCircle τ z∉Z := by
  obtain ⟨z,hz,hm⟩ := canonicalFrontier_exists τ (knownRowsFromProcessed τ Z) Z
    (knownRowsFromProcessed_frontier_nonempty τ hK hshape Z hZ)
  exact ⟨z,hz,(mem_frontierSlots τ _ Z z).mp hm⟩

/-- A none result is a genuine terminal state, not an unseeded component. -/
theorem canonicalFrontier_fromProcessed_none_terminal {K : ℕ}
    (τ : Fin K → FramedShape) (hK : 0< K) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (Z : Finset (TraceCircleIndex τ))
    (hn : canonicalFrontier τ (knownRowsFromProcessed τ Z) Z=none) : Z=Finset.univ := by
  by_contra hZ
  obtain ⟨z,hz,_,_⟩ := canonicalFrontier_fromProcessed_exists τ hK hshape Z hZ
  rw [hn] at hz
  cases hz

end EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace

end

/-! ## `flagged_row_alphabet_budget` -/

section

/-! # Exploration tags share the original row alphabet budget

A normal cell contains the actual 105-symbol row alphabet, a proposed
known/close/new tag for each of its four original ports, and a root-seed
flag. This file counts the finite alphabet only. It does not assert that
an adaptive graph exploration has been implemented or proved injective.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport
open OriginalEstimatesProof.JointRowPartition

/-- Enough local states for four known/close/new port tags and one root
seed flag, together with the original full-row matching cell. -/
abbrev ExplorationRowCell := FullRowMateCode × ((Fin 4 → Fin 3) × Bool)

theorem explorationRowCell_card : Nat.card ExplorationRowCell=17010 := by
  simp only [ExplorationRowCell,Nat.card_prod,Nat.card_fun,fullRowMateCode_card,
    Nat.card_fin]
  norm_num [Nat.card_eq_fintype_card]

theorem explorationRowCell_card_le_vertex_unit : Nat.card ExplorationRowCell≤27^3 := by
  rw [explorationRowCell_card]
  decide

/-- The known packet and richer normal cells fit ONE original source
vertex allowance because their physical row supports are disjoint. -/
theorem joint_flagged_row_constants_le_source_budget {K Dv : ℕ}
    {τ : Fin K → FramedShape} (p : Pattern τ)
    (hshape : ∀ b,ProperHorizontalShape (τ b))
    (hbudget : ∀ b,(τ b).squares+((τ b).interior+2)≤ Dv)
    (R : Finset (RowOccurrence τ)) (hR : R⊆normalRows p) :
    10590^(rootedRowRoleSupport p).card*17010^R.card≤27^(K*(Dv+2)) := by
  have hrows := known_and_normal_rows_card_le p R hR
  have hbudget' := physical_rows_triple_le_source_budget τ hshape hbudget
  calc
    _≤(27^3)^(rootedRowRoleSupport p).card*(27^3)^R.card :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 10590≤27^3) _)
        (Nat.pow_le_pow_left (by decide : 17010≤27^3) _)
    _=27^(3*((rootedRowRoleSupport p).card+R.card)) := by
      rw [←pow_add,←pow_mul]
    _≤_ := pow_le_pow_right' (by decide : 1≤(27 : ℕ)) (by omega)

/-- A fixed-metadata actual row packet times richer local cells. This
alphabet statement supplies no graph decoder or component-cover premise. -/
theorem joint_row_packet_flagged_code_card_le {K Dv U : ℕ}
    {τ : Fin K → FramedShape} (p : Pattern τ)
    (hshape : ∀ b,ProperHorizontalShape (τ b))
    (hbudget : ∀ b,(τ b).squares+((τ b).interior+2)≤ Dv)
    (R : Finset (RowOccurrence τ)) (hR : R⊆normalRows p)
    (hU : Nat.card (RowOccurrence τ)≤ U) :
    Nat.card (ActualPacket (rootedRowRoleSupport p).card U × (R→ ExplorationRowCell))≤
      27^(K*(Dv+2))*U^(2*(rootedRowRoleSupport p).card) := by
  have hM : (rootedRowRoleSupport p).card≤ U := by
    rw [Nat.card_eq_fintype_card] at hU
    exact (Finset.card_le_univ _).trans hU
  have hcode : Nat.card (R→ ExplorationRowCell)=17010^R.card := by
    rw [Nat.card_fun,explorationRowCell_card,Nat.card_eq_fintype_card,Fintype.card_coe]
  rw [Nat.card_prod,hcode]
  calc
    _≤(10590*U^2)^(rootedRowRoleSupport p).card*17010^R.card :=
      Nat.mul_le_mul_right _ (card_ActualPacket_le _ U hM)
    _=(10590^(rootedRowRoleSupport p).card*17010^R.card)*
        U^(2*(rootedRowRoleSupport p).card) := by
          rw [mul_pow,←pow_mul]
          ring
    _≤_ := Nat.mul_le_mul_right _
      (joint_flagged_row_constants_le_source_budget p hshape hbudget R hR)

/-- The same richer cells fit after the genuine endpoint refunds, with
the unchanged address exponent 2M-t. No target count is assumed. -/
theorem refunded_joint_row_packet_flagged_code_card_le {K Dv U t : ℕ}
    {τ : Fin K → FramedShape} (p : Pattern τ)
    (hshape : ∀ b,ProperHorizontalShape (τ b))
    (hbudget : ∀ b,(τ b).squares+((τ b).interior+2)≤ Dv)
    (R : Finset (RowOccurrence τ)) (hR : R⊆normalRows p)
    (hU : Nat.card (RowOccurrence τ)≤ U)
    (token : Fin t ↪ Fin (rootedRowRoleSupport p).card)
    (side : Fin t → Fin 2) (anchor : Fin t ↪ Fin U) :
    Nat.card (EndpointRestrictedActualPacket token side anchor × (R→ ExplorationRowCell))≤
      27^(K*(Dv+2))*U^(2*(rootedRowRoleSupport p).card-t) := by
  have hM : (rootedRowRoleSupport p).card≤ U := by
    rw [Nat.card_eq_fintype_card] at hU
    exact (Finset.card_le_univ _).trans hU
  have hcode : Nat.card (R→ ExplorationRowCell)=17010^R.card := by
    rw [Nat.card_fun,explorationRowCell_card,Nat.card_eq_fintype_card,Fintype.card_coe]
  rw [Nat.card_prod,hcode]
  calc
    _≤(10590^(rootedRowRoleSupport p).card*
        U^(2*(rootedRowRoleSupport p).card-t))*17010^R.card :=
      Nat.mul_le_mul_right _ (endpointRestrictedActualPacket_card_le token side anchor hM)
    _=(10590^(rootedRowRoleSupport p).card*17010^R.card)*
        U^(2*(rootedRowRoleSupport p).card-t) := by ac_rfl
    _≤_ := Nat.mul_le_mul_right _
      (joint_flagged_row_constants_le_source_budget p hshape hbudget R hR)

end EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace

end

/-! ## `original_slot_pool_budget` -/

section

/-! # The literal original slot pool has the original polynomial budget

All addresses refer to the original source/root slots. The ambient pool
is bounded before choosing any long cap, quotient, pruning record or row
partner. This fixes the polynomial base needed by the sharp code alphabet.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport RootSkeleton

theorem fullSlots_card_eq_four_rows {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) :
    Nat.card (FullSlots τ)=4*Nat.card (RowOccurrence τ) := by
  rw [Nat.card_congr (fullRowSlotCoordinates τ hshape),Nat.card_prod,Nat.card_fin]
  omega

theorem original_row_pool_le_source_budget {K Dv : ℕ} (τ : Fin K → FramedShape)
    (hbudget : ∀ b,(τ b).squares+((τ b).interior+2)≤ Dv) :
    Nat.card (RowOccurrence τ)≤ K*(Dv+1) := by
  rw [physical_row_count_eq_sum]
  calc
    _ ≤ ∑ _b : Fin K,(Dv+1) := Finset.sum_le_sum (fun b _ => by
      have h := hbudget b
      omega)
    _ = _ := by simp

theorem original_full_slot_pool_le_source_budget {K Dv : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b))
    (hbudget : ∀ b,(τ b).squares+((τ b).interior+2)≤ Dv) :
    Nat.card (FullSlots τ)≤4*K*(Dv+1) := by
  rw [fullSlots_card_eq_four_rows τ hshape]
  exact (Nat.mul_le_mul_left 4 (original_row_pool_le_source_budget τ hbudget)).trans_eq
    (by ring)

/-- For the actual even trace order, the address pool is at most8q(Dv+1).
No auxiliary cap degree is substituted for the original source budget. -/
theorem original_full_slot_pool_le_trace_budget {q Dv : ℕ}
    (τ : Fin (2*q) → FramedShape) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (hbudget : ∀ b,(τ b).squares+((τ b).interior+2)≤ Dv) :
    Nat.card (FullSlots τ)≤8*q*(Dv+1) := by
  simpa only [show (4 : ℕ)*(2*q)=8*q by ring] using
    original_full_slot_pool_le_source_budget τ hshape hbudget

end EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace

end
