import tighter.small_ball_hybrid_pop

/-!
# Hybrid small ball: the deterministic reduction (worker A10)

`devZ p i R c Z` is the leave-one-out `L¹` deviation of a row array `Z` (rows `j ≠ i`). If
`devZ ≤ 1/128` on the normalized set `{R ⪰ 0, Tr R ≤ d/√A, frobRidge R + c² ≤ 1}`, then
`SmallBallGoodAbsLOO A (1/16384) Z i` (`smallBallGoodAbsLOO_of_devZ`).
-/

open MeasureTheory Matrix Finset

namespace EllipsoidFitting.TighterWindow.Hybrid.Det

open EllipsoidFitting EllipsoidFitting.TighterWindow EllipsoidFitting.TighterWindow.Hybrid

variable {d n : ℕ}

/-- The leave-one-out deviation of a row array. -/
noncomputable def devZ (p : Fin n → Bool) (i : Fin n) (R : SqMat d) (c : ℝ)
    (Z : Fin n → SqMat d) : ℝ :=
  (1 / (n : ℝ)) * ∑ j ∈ Finset.univ.erase i, (popRow d (p j) R c - |c - frobPair (Z j) R|)

theorem devH_eq (p : Fin n → Bool) (i : Fin n) (R : SqMat d) (c : ℝ) (x : Fin n → Seed d) :
    devH p i R c x = devZ p i R c (fun j => rowMap d (p j) (x j)) := rfl

theorem popRow_smul (b : Bool) {s : ℝ} (hs : 0 ≤ s) (R : SqMat d) (c : ℝ) :
    popRow d b (s • R) (s * c) = s * popRow d b R c := by
  unfold popRow rowFun
  rw [← integral_const_mul]
  congr 1; funext X
  rw [map_smul, smul_eq_mul, ← mul_sub, abs_mul, abs_of_nonneg hs]

theorem devZ_smul (p : Fin n → Bool) (i : Fin n) {s : ℝ} (hs : 0 ≤ s) (R : SqMat d) (c : ℝ)
    (Z : Fin n → SqMat d) : devZ p i (s • R) (s * c) Z = s * devZ p i R c Z := by
  unfold devZ
  simp only [popRow_smul _ hs, map_smul, smul_eq_mul, ← mul_sub, abs_mul, abs_of_nonneg hs]
  rw [← Finset.mul_sum]; ring

theorem frobRidge_smul (s : ℝ) (R : SqMat d) : frobRidge (s • R) = s ^ 2 * frobRidge R := by
  unfold frobRidge
  simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  ring

/-- The two Frobenius pairings agree for a symmetric `R`. -/
theorem upper_frobPair_eq {R : SqMat d} (hR : R.IsHermitian) (Z : SqMat d) :
    Upper.frobPair d Z R = frobPair Z R := by
  rw [Upper.frobPair_apply, frobPair_apply, Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  have := hR.apply k l
  simp only [star_trivial] at this
  rw [this]

theorem ridgeFrob_eq (R : SqMat d) : Upper.ridgeFrob d R = frobRidge R := rfl

theorem sq_mean_abs_le_erase {n : ℕ} (hn : 0 < n) (i : Fin n) (y : Fin n → ℝ) :
    ((1 / (n : ℝ)) * ∑ j ∈ Finset.univ.erase i, |y j|) ^ 2 ≤
      (1 / (n : ℝ)) * ∑ j ∈ Finset.univ.erase i, y j ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ.erase i) (f := fun j => |y j|)
  simp only [sq_abs] at h
  have hc : ((Finset.univ.erase i).card : ℝ) ≤ n := by
    exact_mod_cast (Finset.card_erase_le).trans (by simp)
  have h0 : 0 ≤ ∑ j ∈ Finset.univ.erase i, y j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : (∑ j ∈ Finset.univ.erase i, |y j|) ^ 2 ≤ n * ∑ j ∈ Finset.univ.erase i, y j ^ 2 :=
    h.trans (mul_le_mul_of_nonneg_right hc h0)
  calc ((1 / (n : ℝ)) * ∑ j ∈ Finset.univ.erase i, |y j|) ^ 2
      = (1 / (n : ℝ)) ^ 2 * (∑ j ∈ Finset.univ.erase i, |y j|) ^ 2 := by ring
    _ ≤ (1 / (n : ℝ)) ^ 2 * (n * ∑ j ∈ Finset.univ.erase i, y j ^ 2) := by gcongr
    _ = _ := by field_simp

theorem two_sqrt_240_le : 2 * Real.sqrt (2 * 120) ≤ 32 := by
  have : Real.sqrt (2 * 120) ≤ 16 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  linarith

/-- **Deterministic reduction.** -/
theorem smallBallGoodAbsLOO_of_devZ (hd : 0 < d) (hn : 2 ≤ n) (p : Fin n → Bool) (i : Fin n)
    {A : ℝ} (hA : 0 < A) (Z : Fin n → SqMat d)
    (h : ∀ (R : SqMat d) (c : ℝ), R.PosSemidef → R.trace ≤ d / Real.sqrt A →
      frobRidge R + c ^ 2 ≤ 1 → devZ p i R c Z ≤ 1 / 128) :
    Stretch.SmallBallGoodAbsLOO A (1 / 16384) Z i := by
  intro R hR htr b hS
  rw [ridgeFrob_eq] at hS ⊢
  set S := frobRidge R + b ^ 2 with hSdef
  have hS0 : 0 < S := lt_of_lt_of_le hA hS
  set s := Real.sqrt S
  have hs0 : 0 < s := Real.sqrt_pos.mpr hS0
  have hss : s ^ 2 = S := Real.sq_sqrt hS0.le
  have hsA : Real.sqrt A ≤ s := Real.sqrt_le_sqrt hS
  have hsAp : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
  have hsinv : 0 ≤ s⁻¹ := inv_nonneg.mpr hs0.le
  -- normalized point
  have hnorm := h (s⁻¹ • R) (s⁻¹ * b) (hR.smul hsinv) (by
      rw [Matrix.trace_smul, htr, smul_eq_mul, ← div_eq_inv_mul]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg d) hsAp hsA) (by
      rw [frobRidge_smul, mul_pow, inv_pow, hss]
      rw [show S⁻¹ * frobRidge R + S⁻¹ * b ^ 2 = S⁻¹ * S by rw [hSdef]; ring,
        inv_mul_cancel₀ hS0.ne'])
  rw [devZ_smul p i hsinv] at hnorm
  have hdev : devZ p i R b Z ≤ s / 128 := by
    rw [inv_mul_le_iff₀ hs0] at hnorm; linarith
  -- population lower bound
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hpop : ∀ j, s / 32 ≤ popRow d (p j) R b := fun j => by
    have := Pop.popRow_lower hd hR.isHermitian (p j) b
    have h32 := two_sqrt_240_le
    have hpos : 0 < 2 * Real.sqrt (2 * 120) := by positivity
    refine le_trans ?_ this
    exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hpos h32
  have hcard : ((Finset.univ.erase i).card : ℝ) = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    push_cast [Nat.cast_sub (by omega : 1 ≤ n)]; ring
  have hpopsum : s / 64 ≤ (1 / (n : ℝ)) * ∑ j ∈ Finset.univ.erase i, popRow d (p j) R b := by
    have h1 : ∑ j ∈ Finset.univ.erase i, s / 32 ≤ ∑ j ∈ Finset.univ.erase i, popRow d (p j) R b :=
      Finset.sum_le_sum fun j _ => hpop j
    rw [Finset.sum_const, nsmul_eq_mul, hcard] at h1
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hn']
    nlinarith
  -- empirical L¹ lower bound
  have hemp : s / 128 ≤ (1 / (n : ℝ)) * ∑ j ∈ Finset.univ.erase i, |b - frobPair (Z j) R| := by
    have e : devZ p i R b Z = (1 / (n : ℝ)) * ∑ j ∈ Finset.univ.erase i, popRow d (p j) R b -
        (1 / (n : ℝ)) * ∑ j ∈ Finset.univ.erase i, |b - frobPair (Z j) R| := by
      unfold devZ; rw [Finset.sum_sub_distrib, mul_sub]
    linarith
  have hsq := sq_mean_abs_le_erase hn0 i (fun j => b - frobPair (Z j) R)
  have hfin : (1 / 16384 : ℝ) * S ≤
      (1 / (n : ℝ)) * ∑ j ∈ Finset.univ.erase i, (b - frobPair (Z j) R) ^ 2 := by
    have h0 : 0 ≤ s / 128 := by positivity
    have := pow_le_pow_left₀ h0 hemp 2
    rw [← hss]; nlinarith
  refine le_trans hfin (le_of_eq ?_)
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [upper_frobPair_eq hR.isHermitian]

end EllipsoidFitting.TighterWindow.Hybrid.Det
