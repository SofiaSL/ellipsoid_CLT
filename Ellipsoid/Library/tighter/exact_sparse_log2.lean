import Mathlib
import Ellipsoid.Library.tighter.exact_upper44b_conditional

/-! # KS (44) ⇒ (48) with the correct `X_I` bound `C² d (log d)²` -/

open MeasureTheory Filter Topology Matrix Finset
open scoped ENNReal

namespace EllipsoidFitting.TighterWindow

open EllipsoidFitting

variable {d m : ℕ}

/-- Deterministic step for large `d`: `KS44GoodLog2 C C₀ ⇒ SparseGood c C₀` with
`c = 1/(C² + 2C³√C₀ + 2C₀)`. -/
theorem sparseGood_of_ks44GoodLog2 {C C0 : ℝ} (hC : 0 < C) (hC0 : 0 < C0) (hd : 0 < d)
    (hε : (C * Real.log d * Real.sqrt (Real.log d / d)) ^ 2 ≤ (1 / 2) ^ 2) (hL : 1 ≤ Real.log d)
    {v : Fin m → Fin d → ℝ} (hg : KS44GoodLog2 C C0 v) :
    SparseGood (1 / (C ^ 2 + 2 * C ^ 3 * Real.sqrt C0 + 2 * C0)) C0 v := by
  intro x hx
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  set L := Real.log d
  have hL0 : 0 ≤ L := by linarith
  set I := univ.filter fun i => x i ≠ 0
  have hI : (I.card : ℝ) ≤ C0 * d * L := hx
  have hsupp : ∀ i, i ∉ I → x i = 0 := fun i hi => by
    by_contra h; exact hi (by simp [I, h])
  obtain ⟨hQ, hX⟩ := hg I hI
  set ε := C * L * Real.sqrt (L / d)
  have hε0 : 0 ≤ ε := by positivity
  have hε2 : ε ≤ 1 / 2 := abs_le_of_sq_le_sq' hε (by norm_num) |>.2
  have hB : 0 < C ^ 2 * d * L ^ 2 := by positivity
  have hN := sparse_nucGe hd hε0 hε2 hB hQ hX hsupp
  refine nucGe_mono hN ?_
  -- compare the two scales
  set K := C ^ 2 + 2 * C ^ 3 * Real.sqrt C0 + 2 * C0
  have hK : 0 < K := by positivity
  have hes : ε * Real.sqrt I.card ≤ C * Real.sqrt C0 * L ^ 2 := by
    have h1 : Real.sqrt I.card ≤ Real.sqrt (C0 * d * L) := Real.sqrt_le_sqrt hI
    have h2 : Real.sqrt (L / d) * Real.sqrt (C0 * d * L) = Real.sqrt C0 * L := by
      rw [← Real.sqrt_mul (div_nonneg hL0 hd'.le)]
      rw [show L / d * (C0 * d * L) = C0 * L ^ 2 by field_simp]
      rw [Real.sqrt_mul hC0.le, Real.sqrt_sq hL0]
    calc ε * Real.sqrt I.card ≤ ε * Real.sqrt (C0 * d * L) := mul_le_mul_of_nonneg_left h1 hε0
      _ = C * L * (Real.sqrt (L / d) * Real.sqrt (C0 * d * L)) := by ring
      _ = C * Real.sqrt C0 * L ^ 2 := by rw [h2]; ring
  set r := (1 / (d : ℝ)) * (Real.sqrt d)⁻¹ *
    ((1 + 2 * ε * Real.sqrt I.card) * (C ^ 2 * d * L ^ 2) + 2 * I.card)
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.2 hd'
  have hr : r ≤ K * L ^ 4 / Real.sqrt d := by
    have hL1 : L ≤ L ^ 4 := by nlinarith [pow_le_pow_right₀ hL (by norm_num : 1 ≤ 4)]
    have hL3 : L ^ 3 ≤ L ^ 4 := pow_le_pow_right₀ hL (by norm_num)
    have hnum : (1 + 2 * ε * Real.sqrt I.card) * (C ^ 2 * d * L ^ 2) + 2 * I.card ≤
        d * (K * L ^ 4) := by
      have a1 : (1 + 2 * ε * Real.sqrt I.card) * (C ^ 2 * d * L ^ 2) ≤
          (1 + 2 * (C * Real.sqrt C0 * L ^ 2)) * (C ^ 2 * d * L ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ hB.le; linarith
      have a2 : (2 : ℝ) * I.card ≤ 2 * (C0 * d * L) := by linarith
      have e : (1 + 2 * (C * Real.sqrt C0 * L ^ 2)) * (C ^ 2 * d * L ^ 2) + 2 * (C0 * d * L) =
          d * (C ^ 2 * L ^ 2 + 2 * C ^ 3 * Real.sqrt C0 * L ^ 4 + 2 * C0 * L) := by ring
      have hL2 : L ^ 2 ≤ L ^ 4 := pow_le_pow_right₀ hL (by norm_num)
      have b : C ^ 2 * L ^ 2 + 2 * C ^ 3 * Real.sqrt C0 * L ^ 4 + 2 * C0 * L ≤ K * L ^ 4 := by
        have s0 : 0 ≤ Real.sqrt C0 := Real.sqrt_nonneg _
        nlinarith [mul_le_mul_of_nonneg_left hL2 (sq_nonneg C),
          mul_le_mul_of_nonneg_left hL1 hC0.le]
      nlinarith [mul_le_mul_of_nonneg_left b hd'.le]
    calc r ≤ (1 / (d : ℝ)) * (Real.sqrt d)⁻¹ * (d * (K * L ^ 4)) :=
          mul_le_mul_of_nonneg_left hnum (by positivity)
      _ = K * L ^ 4 / Real.sqrt d := by field_simp
  have hr0 : 0 < r := by
    have : 0 < 1 + 2 * ε * Real.sqrt I.card := by positivity
    positivity
  have hl1 : 0 ≤ l1 x := sum_nonneg fun _ _ => abs_nonneg _
  have hL4 : 0 < L ^ 4 := by positivity
  rw [div_eq_mul_inv (l1 x) r]
  calc 1 / K * (Real.sqrt d / L ^ 4) * l1 x = l1 x * (K * L ^ 4 / Real.sqrt d)⁻¹ := by
        field_simp
    _ ≤ l1 x * r⁻¹ := by
        apply mul_le_mul_of_nonneg_left _ hl1
        exact inv_anti₀ hr0 hr

end EllipsoidFitting.TighterWindow
