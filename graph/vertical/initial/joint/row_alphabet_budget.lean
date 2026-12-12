import graph.vertical.initial.normal.component_trace_seed
import graph.vertical.initial.endpoint.refund_count

/-! # Joint row constants fit the original source vertex allowance

Known role tokens and normal rows are disjoint. Their joint packet and
105-symbol local constants therefore fit one 27-power vertex budget, even
when all original physical roots are counted. No final graph rate or
configuration injection is assumed by these alphabet inequalities.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport
open OriginalEstimatesProof.JointRowPartition

theorem role_support_disjoint_normalRows {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) : Disjoint (rootedRowRoleSupport p) (normalRows p) := by
  apply Finset.disjoint_left.mpr
  intro a ha hn
  exact ((mem_normalRows p a).mp hn) a ha rfl

theorem known_and_normal_rows_card_le {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (R : Finset (RowOccurrence τ)) (hR : R⊆normalRows p) :
    (rootedRowRoleSupport p).card+R.card≤ Nat.card (RowOccurrence τ) := by
  have hdisj : Disjoint (rootedRowRoleSupport p) R :=
    Finset.disjoint_of_subset_right hR (role_support_disjoint_normalRows p)
  rw [←Finset.card_union_of_disjoint hdisj,Nat.card_eq_fintype_card]
  exact Finset.card_le_univ _

theorem physical_row_count_eq_sum {K : ℕ} (τ : Fin K → FramedShape) :
    Nat.card (RowOccurrence τ)=∑ b : Fin K,((τ b).squares+1) := by
  simp only [RowOccurrence,Nat.card_sum,Nat.card_sigma,Nat.card_fin,
    Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,Nat.cast_id]

theorem physical_rows_triple_le_source_budget {K Dv : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b))
    (hbudget : ∀ b,(τ b).squares+((τ b).interior+2)≤ Dv) :
    3*Nat.card (RowOccurrence τ)≤ K*(Dv+2) := by
  rw [physical_row_count_eq_sum,Finset.mul_sum]
  calc
    _ ≤ ∑ _b : Fin K,(Dv+2) := Finset.sum_le_sum (fun b _ => by
      have hc := properHorizontalShape_circle_count (hshape b)
      have hb := hbudget b
      omega)
    _ = _ := by simp

/-- The packet constant and the full-root local-code constant are paid
jointly, rather than each being charged to the entire source vertex pool. -/
theorem joint_row_constants_le_source_budget {K Dv : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (hbudget : ∀ b,(τ b).squares+((τ b).interior+2)≤ Dv)
    (R : Finset (RowOccurrence τ)) (hR : R⊆normalRows p) :
    10590^(rootedRowRoleSupport p).card*105^R.card≤27^(K*(Dv+2)) := by
  have hrows := known_and_normal_rows_card_le p R hR
  have hbudget' := physical_rows_triple_le_source_budget τ hshape hbudget
  calc
    _ ≤ (27^3)^(rootedRowRoleSupport p).card*(27^3)^R.card :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 10590≤27^3) _)
        (Nat.pow_le_pow_left (by decide : 105≤27^3) _)
    _ = 27^(3*((rootedRowRoleSupport p).card+R.card)) := by
      rw [←pow_add,←pow_mul]
    _ ≤ _ := pow_le_pow_right' (by decide : 1≤(27 : ℕ)) (by omega)

/-- The actual joint partition/Wick alphabet and every normal-row local
symbol fit the same fixed original vertex budget. Only their genuine
ambient address powers remain outside it. -/
theorem joint_row_packet_local_code_card_le {K Dv N : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (hbudget : ∀ b,(τ b).squares+((τ b).interior+2)≤ Dv)
    (R : Finset (RowOccurrence τ)) (hR : R⊆normalRows p)
    (hN : Nat.card (RowOccurrence τ)≤ N) :
    Nat.card (ActualPacket (rootedRowRoleSupport p).card N × (R→ FullRowMateCode))≤
      27^(K*(Dv+2))*N^(2*(rootedRowRoleSupport p).card) := by
  have hM : (rootedRowRoleSupport p).card≤ N :=
    (by rw [Nat.card_eq_fintype_card] at hN;exact (Finset.card_le_univ _).trans hN)
  have hcode : Nat.card (R→ FullRowMateCode)=105^R.card := by
    rw [Nat.card_fun,fullRowMateCode_card,Nat.card_eq_fintype_card,Fintype.card_coe]
  rw [Nat.card_prod,hcode]
  calc
    _ ≤ (10590*N^2)^(rootedRowRoleSupport p).card*105^R.card :=
      Nat.mul_le_mul_right _ (card_ActualPacket_le _ N hM)
    _ = (10590^(rootedRowRoleSupport p).card*105^R.card)*
        N^(2*(rootedRowRoleSupport p).card) := by rw [mul_pow,←pow_mul];ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (joint_row_constants_le_source_budget p hshape hbudget R hR)

/-- The same original vertex allowance also absorbs all row constants
after the proved endpoint refunds; no root alphabet is appended. -/
theorem refunded_joint_row_packet_local_code_card_le {K Dv N t : ℕ}
    {τ : Fin K → FramedShape} (p : Pattern τ)
    (hshape : ∀ b,ProperHorizontalShape (τ b))
    (hbudget : ∀ b,(τ b).squares+((τ b).interior+2)≤ Dv)
    (R : Finset (RowOccurrence τ)) (hR : R⊆normalRows p)
    (hN : Nat.card (RowOccurrence τ)≤ N)
    (token : Fin t ↪ Fin (rootedRowRoleSupport p).card)
    (side : Fin t → Fin 2) (anchor : Fin t ↪ Fin N) :
    Nat.card (EndpointRestrictedActualPacket token side anchor × (R→ FullRowMateCode))≤
      27^(K*(Dv+2))*N^(2*(rootedRowRoleSupport p).card-t) := by
  have hM : (rootedRowRoleSupport p).card≤ N :=
    (by rw [Nat.card_eq_fintype_card] at hN;exact (Finset.card_le_univ _).trans hN)
  have hcode : Nat.card (R→ FullRowMateCode)=105^R.card := by
    rw [Nat.card_fun,fullRowMateCode_card,Nat.card_eq_fintype_card,Fintype.card_coe]
  rw [Nat.card_prod,hcode]
  calc
    _ ≤ (10590^(rootedRowRoleSupport p).card*
        N^(2*(rootedRowRoleSupport p).card-t))*105^R.card :=
      Nat.mul_le_mul_right _ (endpointRestrictedActualPacket_card_le token side anchor hM)
    _ = (10590^(rootedRowRoleSupport p).card*105^R.card)*
        N^(2*(rootedRowRoleSupport p).card-t) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (joint_row_constants_le_source_budget p hshape hbudget R hR)

end EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
