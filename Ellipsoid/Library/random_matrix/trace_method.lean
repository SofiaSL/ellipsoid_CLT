import Mathlib
import Ellipsoid.Library.linalg.psd

/-! # Trace method -/

section

open MeasureTheory Polynomial Real

namespace EllipsoidFitting

/-- The semicircle density `(2π)⁻¹ √(4 − x²)` (zero outside `[-2, 2]`).

Paper: def:F-function; semicircle moments. -/
noncomputable def semicircleDensity (x : ℝ) : ℝ := Real.sqrt (4 - x ^ 2) / (2 * π)

/-- The outer function `F(x) = 2 max(x, 0)` (overview.tex).

Paper: def:F-function; semicircle moments. -/
noncomputable def outerF (x : ℝ) : ℝ := max (2 * x) 0

/-- The `j`-th Chebyshev coefficient `b_j = E_{μ_sc}[f(x) U_j(x/2)]`.

Paper: def:F-function; semicircle moments. -/
noncomputable def chebCoeff (f : ℝ → ℝ) (j : ℕ) : ℝ :=
  ∫ x, f x * (Chebyshev.U ℝ j).eval (x / 2) * semicircleDensity x

theorem semicircleDensity_nonneg (x : ℝ) : 0 ≤ semicircleDensity x := by
  unfold semicircleDensity; positivity

theorem semicircleDensity_eq_zero {x : ℝ} (hx : 2 < |x|) : semicircleDensity x = 0 := by
  have h2 : (2 : ℝ) ^ 2 < |x| ^ 2 := by gcongr
  rw [sq_abs] at h2
  simp [semicircleDensity, Real.sqrt_eq_zero'.mpr (by linarith : 4 - x ^ 2 ≤ 0)]

theorem continuous_semicircleDensity : Continuous semicircleDensity := by
  unfold semicircleDensity; fun_prop

theorem semicircleDensity_neg (x : ℝ) : semicircleDensity (-x) = semicircleDensity x := by
  simp [semicircleDensity]

theorem continuous_outerF : Continuous outerF := by
  unfold outerF; fun_prop

/-- Points outside `[-2, 2]` satisfy `2 < |x|`, so the semicircle density vanishes there. -/
lemma two_lt_abs_of_notMem_Icc {x : ℝ} (hx : x ∉ Set.Icc (-2 : ℝ) 2) : 2 < |x| := by
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
  rw [lt_abs]
  rcases hx with h | h
  · right; linarith
  · left; exact h

/-- `g · ρ_sc` is integrable for every continuous `g` (it is continuous with support in
`[-2, 2]`). -/
theorem integrable_mul_semicircleDensity {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable (fun x => g x * semicircleDensity x) := by
  refine (hg.mul continuous_semicircleDensity).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro (K := Set.Icc (-2) 2) isCompact_Icc fun x hx => ?_
  simp [semicircleDensity_eq_zero (two_lt_abs_of_notMem_Icc hx)]

/-- `E_{μ_sc}[g] = ∫_{-2}^{2} g ρ_sc` (the density vanishes outside `[-2, 2]`). -/
theorem integral_mul_semicircleDensity_eq_intervalIntegral (g : ℝ → ℝ) :
    ∫ x, g x * semicircleDensity x = ∫ x in (-2 : ℝ)..2, g x * semicircleDensity x := by
  rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro x hx
  simp [semicircleDensity_eq_zero (two_lt_abs_of_notMem_Icc hx)]

/-- On `[0, π]`, `ρ_sc(2 cos θ) = sin θ / π`. -/
theorem semicircleDensity_two_mul_cos {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π) :
    semicircleDensity (2 * cos θ) = sin θ / π := by
  have hs : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi h0 hπ
  have : 4 - (2 * cos θ) ^ 2 = (2 * sin θ) ^ 2 := by nlinarith [sin_sq_add_cos_sq θ]
  unfold semicircleDensity
  rw [this, Real.sqrt_sq (by positivity)]
  field_simp

/-- The substitution `x = 2 cos θ`: `E_{μ_sc}[g] = (2/π) ∫₀^π g(2 cos θ) sin² θ dθ`. -/
theorem integral_mul_semicircleDensity_eq_integral_cos {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ x, g x * semicircleDensity x = (2 / π) * ∫ θ in (0 : ℝ)..π, g (2 * cos θ) * sin θ ^ 2 := by
  rw [integral_mul_semicircleDensity_eq_intervalIntegral]
  have hsub := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := π)
    (f := fun θ => 2 * cos θ) (f' := fun θ => 2 * -sin θ)
    (g := fun x => g x * semicircleDensity x)
    (fun θ _ => (hasDerivAt_cos θ).const_mul 2) (by fun_prop)
    (hg.mul continuous_semicircleDensity)
  simp only [Function.comp_def, cos_zero, cos_pi, mul_one, mul_neg] at hsub
  rw [intervalIntegral.integral_symm 2 (-2), ← hsub, ← intervalIntegral.integral_neg,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ hθ => ?_
  rw [Set.uIcc_of_le pi_pos.le] at hθ
  simp only [semicircleDensity_two_mul_cos hθ.1 hθ.2]
  field_simp

private lemma integral_cos_int_mul (k : ℤ) :
    ∫ θ in (0 : ℝ)..π, cos (k * θ) = if k = 0 then π else 0 := by
  split_ifs with hk
  · simp [hk]
  · have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    rw [intervalIntegral.integral_comp_mul_left (fun θ => cos θ) hk', integral_cos]
    simp [sin_int_mul_pi]

/-- `∫₀^π sin((m+1)θ) sin((n+1)θ) dθ = (π/2) δ_{mn}`. -/
private lemma integral_sin_mul_sin (m n : ℕ) :
    ∫ θ in (0 : ℝ)..π, sin ((m + 1) * θ) * sin ((n + 1) * θ) = if m = n then π / 2 else 0 := by
  have h : ∀ θ : ℝ, sin ((m + 1) * θ) * sin ((n + 1) * θ) =
      (cos (((m - n : ℤ) : ℝ) * θ) - cos (((m + n + 2 : ℤ) : ℝ) * θ)) / 2 := by
    intro θ
    push_cast
    have e1 : ((m : ℝ) - n) * θ = (m + 1) * θ - (n + 1) * θ := by ring
    have e2 : ((m : ℝ) + n + 2) * θ = (m + 1) * θ + (n + 1) * θ := by ring
    rw [e1, e2, cos_sub, cos_add]; ring
  simp_rw [h]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), integral_cos_int_mul, integral_cos_int_mul]
  have h2 : (m + n + 2 : ℤ) ≠ 0 := by omega
  by_cases hmn : m = n
  · subst hmn; simp [h2]
  · have h1 : (m - n : ℤ) ≠ 0 := by omega
    simp [h1, h2, hmn]

/-- `μ_sc` is a probability measure. -/
theorem integral_semicircleDensity : ∫ x, semicircleDensity x = 1 := by
  have h := integral_mul_semicircleDensity_eq_integral_cos (g := fun _ => (1 : ℝ))
    continuous_const
  simp only [one_mul] at h
  rw [h, integral_sin_sq]
  simp only [sin_zero, cos_zero, sin_pi, cos_pi, mul_one, mul_neg, sub_zero]
  field_simp
  ring

/-- `μ_sc` has variance `1`. -/
theorem integral_sq_mul_semicircleDensity : ∫ x, x ^ 2 * semicircleDensity x = 1 := by
  rw [integral_mul_semicircleDensity_eq_integral_cos (g := fun x => x ^ 2) (by fun_prop)]
  have h : ∀ θ : ℝ, (2 * cos θ) ^ 2 * sin θ ^ 2
      = sin ((((1 : ℕ) : ℝ) + 1) * θ) * sin ((((1 : ℕ) : ℝ) + 1) * θ) := by
    intro θ
    push_cast
    rw [show ((1 : ℝ) + 1) * θ = 2 * θ by ring, sin_two_mul]; ring
  simp_rw [h, integral_sin_mul_sin]
  simp only [↓reduceIte]
  field_simp

/-- Orthonormality of `U_j(x/2)` for `μ_sc`.

Paper: def:F-function; semicircle moments. -/
theorem integral_chebyshevU_mul_chebyshevU (i j : ℕ) :
    ∫ x, (Chebyshev.U ℝ i).eval (x / 2) * (Chebyshev.U ℝ j).eval (x / 2) * semicircleDensity x
      = if i = j then 1 else 0 := by
  rw [integral_mul_semicircleDensity_eq_integral_cos
    (g := fun x => (Chebyshev.U ℝ i).eval (x / 2) * (Chebyshev.U ℝ j).eval (x / 2)) (by fun_prop)]
  have h : ∀ θ : ℝ, (Chebyshev.U ℝ i).eval (2 * cos θ / 2) * (Chebyshev.U ℝ j).eval (2 * cos θ / 2)
      * sin θ ^ 2 = sin ((i + 1) * θ) * sin ((j + 1) * θ) := by
    intro θ
    rw [mul_div_cancel_left₀ _ two_ne_zero]
    have hi := Chebyshev.U_real_cos θ i
    have hj := Chebyshev.U_real_cos θ j
    push_cast at hi hj
    rw [← hi, ← hj]; ring
  simp_rw [h, integral_sin_mul_sin]
  split_ifs
  · field_simp
  · simp

/-- `x ↦ x |x| ρ_sc(x)` is odd, so it integrates to `0`. -/
private lemma integral_mul_abs_mul_semicircleDensity :
    ∫ x, x * |x| * semicircleDensity x = 0 := by
  have h := integral_neg_eq_self (fun x => x * |x| * semicircleDensity x) volume
  simp only [abs_neg, semicircleDensity_neg, neg_mul, integral_neg] at h
  linarith

/-- `C_F = E[F] = 8/(3π)`.

Paper: def:F-function; semicircle moments. -/
theorem integral_outerF : ∫ x, outerF x * semicircleDensity x = 8 / (3 * π) := by
  rw [integral_mul_semicircleDensity_eq_integral_cos continuous_outerF]
  have hc : Continuous fun θ => outerF (2 * cos θ) * sin θ ^ 2 := by
    have := continuous_outerF; fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := π / 2)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  -- On `[0, π/2]`, `F(2 cos θ) = 4 cos θ`, with antiderivative `(4/3) sin³ θ`.
  have h1 : ∫ θ in (0 : ℝ)..π / 2, outerF (2 * cos θ) * sin θ ^ 2 = 4 / 3 := by
    have hcongr : ∫ θ in (0 : ℝ)..π / 2, outerF (2 * cos θ) * sin θ ^ 2
        = ∫ θ in (0 : ℝ)..π / 2, 4 * cos θ * sin θ ^ 2 := by
      refine intervalIntegral.integral_congr fun θ hθ => ?_
      rw [Set.uIcc_of_le (by positivity)] at hθ
      have : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
      simp only [outerF]
      rw [max_eq_left (by positivity)]; ring
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun θ => 4 / 3 * sin θ ^ 3) (fun θ _ => ?_)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    · simp
    · have := ((hasDerivAt_sin θ).pow 3).const_mul (4 / 3 : ℝ)
      convert this using 1; push_cast; ring
  -- On `[π/2, π]`, `F(2 cos θ) = 0`.
  have h2 : ∫ θ in π / 2..π, outerF (2 * cos θ) * sin θ ^ 2 = 0 := by
    rw [← intervalIntegral.integral_zero (a := π / 2) (b := π) (μ := volume) (E := ℝ)]
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le (by linarith [pi_pos])] at hθ
    have : cos θ ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le hθ.1 (by linarith [hθ.2, pi_pos])
    simp only [outerF]
    rw [max_eq_right (by linarith)]; simp
  rw [h1, h2]; field_simp; ring

/-- `E[F²] = 2`.

Paper: def:F-function; semicircle moments. -/
theorem integral_outerF_sq : ∫ x, outerF x ^ 2 * semicircleDensity x = 2 := by
  have h : ∀ x : ℝ, outerF x ^ 2 * semicircleDensity x
      = 2 * (x ^ 2 * semicircleDensity x) + 2 * (x * |x| * semicircleDensity x) := by
    intro x; unfold outerF
    rcases le_total 0 x with hx | hx
    · rw [max_eq_left (by linarith), abs_of_nonneg hx]; ring
    · rw [max_eq_right (by linarith), abs_of_nonpos hx]; ring
  simp_rw [h]
  rw [integral_add
    ((integrable_mul_semicircleDensity (g := fun x => x ^ 2) (by fun_prop)).const_mul 2)
    ((integrable_mul_semicircleDensity (g := fun x => x * |x|) (by fun_prop)).const_mul 2),
    integral_const_mul, integral_const_mul,
    integral_sq_mul_semicircleDensity, integral_mul_abs_mul_semicircleDensity]
  norm_num

/-- `b₀ = C_F`.

Paper: def:F-function; semicircle moments. -/
theorem chebCoeff_outerF_zero : chebCoeff outerF 0 = 8 / (3 * π) := by
  unfold chebCoeff
  simp only [Nat.cast_zero, Chebyshev.U_zero, eval_one, mul_one]
  exact integral_outerF

end EllipsoidFitting

end

section

open MeasureTheory ProbabilityTheory Matrix Filter Topology Polynomial
open scoped NNReal ENNReal

namespace EllipsoidFitting

variable {n : ℕ}

/-- For a real symmetric (Hermitian) `Y`, `Tr Y^k = ∑ᵢ λᵢ^k` (spectral theorem: `Y = U D U*`,
so `Y^k = U D^k U*`). -/
theorem trace_pow_eq_sum_eigenvalues {Y : Mat n} (hY : Y.IsHermitian) (k : ℕ) :
    (Y ^ k).trace = ∑ i, hY.eigenvalues i ^ k := by
  conv_lhs => rw [hY.spectral_theorem]
  rw [← map_pow, Unitary.conjStarAlgAut_apply, trace_mul_cycle, Unitary.coe_star_mul_self,
    one_mul, diagonal_pow, trace_diagonal]
  simp

end EllipsoidFitting

end
