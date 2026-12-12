import graph.vertical.initial.original_slot_pool_budget
import Mathlib.Data.Nat.Choose.Sum
import graph.vertical.initial.rooted.role_packet
import graph.vertical.initial.cycle.tape_step_sync

/-!
# Flag transport

This module collects the following parts, each in its own section:

- `alphabet_margin`: A strict row-alphabet margin absorbs polynomial metadata
- `role_metadata_cap`: Actual row-role metadata has size linear in trace order and excess
- `flag_transport`: Actual original-port flags occupy the existing four row cells
-/

/-! ## `alphabet_margin` -/

section

/-! # A strict row-alphabet margin absorbs polynomial metadata

Both actual row constants fit 26 cubed, leaving a genuine 26-to-27 gap
inside the ORIGINAL source vertex allowance. A cubic local polynomial can
be paid by an absolute constant per copy, without increasing q-degree or
the 27-power source budget. No configuration count is assumed here.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport

/-- The actual constants leave a strict integer-base margin. -/
theorem joint_flagged_row_constants_le_strict_source_budget {K Dv : ℕ}
    {τ : Fin K → FramedShape} (p : Pattern τ)
    (hshape : ∀ b,ProperHorizontalShape (τ b))
    (hbudget : ∀ b,(τ b).squares+((τ b).interior+2)≤ Dv)
    (R : Finset (RowOccurrence τ)) (hR : R⊆normalRows p) :
    10590^(rootedRowRoleSupport p).card*17010^R.card≤26^(K*(Dv+2)) := by
  have hrows := known_and_normal_rows_card_le p R hR
  have hbudget' := physical_rows_triple_le_source_budget τ hshape hbudget
  calc
    _≤(26^3)^(rootedRowRoleSupport p).card*(26^3)^R.card :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 10590≤26^3) _)
        (Nat.pow_le_pow_left (by decide : 17010≤26^3) _)
    _=26^(3*((rootedRowRoleSupport p).card+R.card)) := by
      rw [←pow_add,←pow_mul]
    _≤_ := pow_le_pow_right' (by decide : 1≤(26 : ℕ)) (by omega)

private theorem cube_le_choose_three (n : ℕ) (hn : 3≤ n) : n^3≤27*n.choose 3 := by
  let m := n-3
  have he : n=m+3 := by omega
  rw [he]
  have hd := Nat.descFactorial_eq_factorial_mul_choose (m+3) 3
  have h1 : m+3-1=m+2 := by omega
  have h2 : m+3-2=m+1 := by omega
  norm_num [Nat.descFactorial_succ,h1,h2] at hd
  nlinarith [Nat.zero_le (m^2),Nat.zero_le (m^3)]

/-- A fixed cubic polynomial is absorbed by the literal base gap. The
constant 474552=27*26^3 is absolute, independent of source budgets. -/
theorem cubic_metadata_mul_twenty_six_pow_le (B : ℕ) :
    B^3*26^B≤474552*27^B := by
  by_cases hB : 3≤ B
  · have hc := cube_le_choose_three B hB
    have ht : 26^(B-3)*B.choose 3≤27^B := by
      calc
        _=1^3*26^(B-3)*B.choose 3 := by simp
        _≤∑ i∈Finset.range (B+1),1^i*26^(B-i)*B.choose i :=
          Finset.single_le_sum (f:=fun i : ℕ => 1^i*26^(B-i)*B.choose i) (fun i _ => Nat.zero_le _)
            (Finset.mem_range.mpr (by omega : 3< B+1))
        _=(1+26)^B := (add_pow (1 : ℕ) 26 B).symm
        _=27^B := rfl
    have hpow : (26 : ℕ)^B=26^3*26^(B-3) := by
      rw [←pow_add]
      congr 1
      omega
    calc
      _≤(27*B.choose 3)*26^B := Nat.mul_le_mul_right _ hc
      _=474552*(26^(B-3)*B.choose 3) := by rw [hpow];ring
      _≤_ := Nat.mul_le_mul_left _ ht
  · have hsmall : B≤2 := by omega
    interval_cases B <;> norm_num

/-- The true row alphabet and a cubic metadata factor per source copy fit
one unchanged 27-power budget, at an absolute constant per copy. -/
theorem joint_flagged_row_constants_with_cubic_metadata {K Dv B : ℕ}
    {τ : Fin K → FramedShape} (p : Pattern τ)
    (hshape : ∀ b,ProperHorizontalShape (τ b))
    (hbudget : ∀ b,(τ b).squares+((τ b).interior+2)≤ Dv)
    (R : Finset (RowOccurrence τ)) (hR : R⊆normalRows p) (hB : Dv+2≤ B) :
    B^(3*K)*(10590^(rootedRowRoleSupport p).card*17010^R.card)≤
      474552^K*27^(K*B) := by
  have hc := joint_flagged_row_constants_le_strict_source_budget p hshape hbudget R hR
  have he : (26 : ℕ)^(K*(Dv+2))≤26^(K*B) :=
    pow_le_pow_right' (by decide : 1≤(26 : ℕ)) (Nat.mul_le_mul_left K hB)
  calc
    _≤ B^(3*K)*26^(K*B) := Nat.mul_le_mul_left _ (hc.trans he)
    _=(B^3*26^B)^K := by simp only [mul_pow,←pow_mul];rw [Nat.mul_comm B K]
    _≤(474552*27^B)^K := Nat.pow_le_pow_left (cubic_metadata_mul_twenty_six_pow_le B) K
    _=474552^K*27^(K*B) := by simp only [mul_pow,←pow_mul];rw [Nat.mul_comm B K]

end EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace

end

/-! ## `role_metadata_cap` -/

section

/-! # Actual row-role metadata has size linear in trace order and excess

The exact refunded address identity and the proved singleton-circle debt
bound control the number of actual physical row-role tokens. No support
count, decoder, or desired moment estimate is assumed here.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick
open InitialWrapHermite InitialWrapSurvival OriginalEstimatesProof HorizontalSpaceSupport

theorem singletonCircles_card_le_copies {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (hK : 1< K)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hm : AllSectorMarked p k) :
    (singletonCircles p).card≤ K := by
  have hrep : Nat.card (RepeatedCopy k)≤ K := by
    have h := Nat.card_le_card_of_injective
      (Subtype.val : RepeatedCopy k → Fin K)
      (fun x y hxy => Subtype.ext hxy)
    simpa only [Nat.card_eq_fintype_card,Fintype.card_fin] using h
  exact (singletonCircles_card_le_repeatedCopies p k W hK hshape hm).trans hrep

/-- A sharper integer bound than is required for the finite support alphabet. -/
theorem rootedRowRoleSupport_card_add_one_le_deficit_add_copies
    {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (hK : 1< K)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hm : AllSectorMarked p k) :
    ((rootedRowRoleSupport p).card : ℤ)+1≤ dimensionDeficit p+(K : ℤ) := by
  have hid := rootedRoleAddressSlots_sub_singletons p k W hshape hm
  have hT := singletonCircles_card_le_copies p k W hK hshape hm
  have hTZ : ((singletonCircles p).card : ℤ)≤(K : ℤ) := by exact_mod_cast hT
  have hJ : (0 : ℤ)≤((∑ b : Fin K,(middleCircleClasses p b).card : ℕ) : ℤ) :=
    Int.natCast_nonneg _
  have hL : (0 : ℤ)≤((∑ b : Fin K,circleLoss p b : ℕ) : ℤ) :=
    Int.natCast_nonneg _
  unfold rootedRoleAddressSlots at hid
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hid
  omega

/-- For 2q actual copies of deficit q+r, the row-role support uses at most
3q+r-1 tokens; the statement avoids truncated subtraction. -/
theorem rootedRowRoleSupport_card_add_one_le_three_traceOrder_add_excess
    {q r : ℕ} {τ : Fin (2*q) → FramedShape}
    (p : Pattern τ) (k : Fin (2*q) → Fin 5) (W : Pairing p k) (hq : 0< q)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hm : AllSectorMarked p k)
    (hδ : dimensionDeficit p=(q : ℤ)+(r : ℤ)) :
    (rootedRowRoleSupport p).card+1≤3*q+r := by
  have hK : 1<2*q := by omega
  have h := rootedRowRoleSupport_card_add_one_le_deficit_add_copies p k W hK hshape hm
  rw [hδ] at h
  push_cast at h
  omega

/-- A convenient conservative cap for the copy-major sorted role metadata. -/
theorem rootedRowRoleSupport_card_le_three_traceOrder_add_twice_excess
    {q r : ℕ} {τ : Fin (2*q) → FramedShape}
    (p : Pattern τ) (k : Fin (2*q) → Fin 5) (W : Pairing p k) (hq : 0< q)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hm : AllSectorMarked p k)
    (hδ : dimensionDeficit p=(q : ℤ)+(r : ℤ)) :
    (rootedRowRoleSupport p).card≤3*q+2*r := by
  have h := rootedRowRoleSupport_card_add_one_le_three_traceOrder_add_excess
    p k W hq hshape hm hδ
  omega

end EllipsoidFitting.Graph.InitialRootedWick

end

/-! ## `flag_transport` -/

section

/-! # Actual original-port flags occupy the existing four row cells

The fixed original row coordinates transport the concrete ternary flag
writer into four tags per physical row. Restricting to a row set loses no
information when every flag outside it is unseen. Matching cells, these
tags, and root bits inject together into the already budgeted enriched row
alphabet; no separate all-rows flag factor is introduced.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport RootSkeleton
open CycleWalk

abbrev RowPortFlagTags := Fin 4 → Fin 3

theorem rowPortFlagTags_card : Nat.card RowPortFlagTags=81 := by
  simp only [RowPortFlagTags,Nat.card_fun,Nat.card_fin]
  norm_num

noncomputable def rowFlagTags {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (flags : FlagTable (FullSlots τ)) :
    RowOccurrence τ → RowPortFlagTags :=
  fun a s => flagCellEquiv (flags (fullRowSlot τ hshape a s))

/-- Four fixed ternary cells per row are an exact reindexing of all actual
original-slot flags, rather than an additional independent flag array. -/
noncomputable def rowFlagTagsEquiv {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) :
    FlagTable (FullSlots τ) ≃ (RowOccurrence τ → RowPortFlagTags) where
  toFun := rowFlagTags τ hshape
  invFun tags z := flagCellEquiv.symm
    (tags (fullRowSlotCoordinates τ hshape z).1 (fullRowSlotCoordinates τ hshape z).2)
  left_inv flags := by
    funext z
    change flagCellEquiv.symm (flagCellEquiv (flags (fullRowSlot τ hshape
      (fullRowSlotCoordinates τ hshape z).1 (fullRowSlotCoordinates τ hshape z).2)))=flags z
    rw [fullRowSlot_coordinates,Equiv.symm_apply_apply]
  right_inv tags := by
    funext a s
    change flagCellEquiv (flagCellEquiv.symm
      (tags (fullRowSlotCoordinates τ hshape (fullRowSlot τ hshape a s)).1
        (fullRowSlotCoordinates τ hshape (fullRowSlot τ hshape a s)).2))=tags a s
    rw [fullRowSlotCoordinates_slot]
    exact flagCellEquiv.apply_symm_apply _

theorem rowFlagTags_injective {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) :
    Function.Injective (rowFlagTags τ hshape) :=
  (rowFlagTagsEquiv τ hshape).injective

/-- The exact flag entry at each of the four fixed original row ports. -/
theorem rowFlagTags_apply {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (flags : FlagTable (FullSlots τ))
    (a : RowOccurrence τ) (s : Fin 4) :
    rowFlagTags τ hshape flags a s=flagCellEquiv (flags (fullRowSlot τ hshape a s)) := rfl

abbrev SupportedRowFlagTable {K : ℕ} (τ : Fin K → FramedShape)
    (R : Finset (RowOccurrence τ)) :=
  {flags : FlagTable (FullSlots τ) // ∀ z : FullSlots τ,slotRow τ z∉R → flags z=none}

noncomputable def restrictedRowFlagTags {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (R : Finset (RowOccurrence τ))
    (flags : FlagTable (FullSlots τ)) : R → RowPortFlagTags :=
  fun a => rowFlagTags τ hshape flags a.val

/-- Only rows on which a flag can be written need cells. Unseen values
outside R are recovered without any extra alphabet factor. -/
theorem restrictedRowFlagTags_injective {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (R : Finset (RowOccurrence τ)) :
    Function.Injective (fun flags : SupportedRowFlagTable τ R =>
      restrictedRowFlagTags τ hshape R flags.val) := by
  intro flags tags he
  apply Subtype.ext
  funext z
  by_cases hz : slotRow τ z∈R
  · let a : R := ⟨slotRow τ z,hz⟩
    let s := (fullRowSlotCoordinates τ hshape z).2
    have hh := congrFun (congrFun he a) s
    apply flagCellEquiv.injective
    change flagCellEquiv (flags.val (fullRowSlot τ hshape (slotRow τ z) s))=
      flagCellEquiv (tags.val (fullRowSlot τ hshape (slotRow τ z) s)) at hh
    have hs := fullRowSlot_of_row τ hshape z (slotRow τ z) rfl
    rw [←hs] at hh
    exact hh
  · rw [flags.property z hz,tags.property z hz]

abbrev SupportedFlaggedRowData {K : ℕ} (τ : Fin K → FramedShape)
    (R : Finset (RowOccurrence τ)) :=
  (R → FullRowMateCode) × (SupportedRowFlagTable τ R × (R → Bool))

/-- The actual normal row symbols, supported port flags and root bits
occupy precisely the already defined ExplorationRowCell type. -/
noncomputable def supportedFlaggedRowCode {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (R : Finset (RowOccurrence τ))
    (data : SupportedFlaggedRowData τ R) : R → ExplorationRowCell :=
  fun a => (data.1 a,(restrictedRowFlagTags τ hshape R data.2.1.val a,data.2.2 a))

theorem supportedFlaggedRowCode_injective {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (R : Finset (RowOccurrence τ)) :
    Function.Injective (supportedFlaggedRowCode τ hshape R) := by
  intro data other he
  have hrow : data.1=other.1 := by
    funext a
    exact congrArg (fun c : ExplorationRowCell => c.1) (congrFun he a)
  have hflags : data.2.1=other.2.1 := by
    apply restrictedRowFlagTags_injective τ hshape R
    funext a
    exact congrArg (fun c : ExplorationRowCell => c.2.1) (congrFun he a)
  have hroot : data.2.2=other.2.2 := by
    funext a
    exact congrArg (fun c : ExplorationRowCell => c.2.2) (congrFun he a)
  exact Prod.ext hrow (Prod.ext hflags hroot)

/-- A cardinal transfer into the existing enriched alphabet. The joint
source-budget bounds for that alphabet apply directly, without re-counting
flags on all physical rows. This is not a global exploration encoding. -/
theorem supportedFlaggedRowData_card_le {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (R : Finset (RowOccurrence τ)) :
    Nat.card (SupportedFlaggedRowData τ R)≤ Nat.card (R → ExplorationRowCell) :=
  Nat.card_le_card_of_injective (supportedFlaggedRowCode τ hshape R)
    (supportedFlaggedRowCode_injective τ hshape R)

end EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace

end
