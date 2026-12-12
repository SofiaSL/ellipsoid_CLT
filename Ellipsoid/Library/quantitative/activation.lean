import Mathlib
import Ellipsoid.Library.random_matrix.trace_method

/-! # Activation -/

section

open MeasureTheory Polynomial Real

namespace EllipsoidFitting.Quantitative

theorem chebCoeff_one_eq (p : ℝ → ℝ) :
    chebCoeff p 1 = ∫ x, p x * x * semicircleDensity x := by
  unfold chebCoeff
  congr 1
  funext x
  simp only [Nat.cast_one, Chebyshev.U_one, eval_mul, eval_X, eval_ofNat]
  ring

/-- A pointwise upper bound on `[-2, 2]` bounds the semicircle mean. -/
theorem integral_mul_semicircleDensity_le_of_le {f : ℝ → ℝ} (hf : Continuous f) {B : ℝ}
    (hbound : ∀ x ∈ Set.Icc (-2 : ℝ) 2, f x ≤ B) :
    (∫ x, f x * semicircleDensity x) ≤ B := by
  have h := integral_mono (integrable_mul_semicircleDensity hf)
    (integrable_mul_semicircleDensity (g := fun _ => B) continuous_const)
    (fun x => show f x * semicircleDensity x ≤ B * semicircleDensity x from by
      by_cases hx : x ∈ Set.Icc (-2 : ℝ) 2
      · exact mul_le_mul_of_nonneg_right (hbound x hx) (semicircleDensity_nonneg x)
      · simp [semicircleDensity_eq_zero (two_lt_abs_of_notMem_Icc hx)])
  simpa only [integral_const_mul, integral_semicircleDensity, mul_one] using h

/-- An interval sup bound controls the semicircle second moment. -/
theorem integral_sq_mul_semicircleDensity_le_of_abs_le {f : ℝ → ℝ} (hf : Continuous f)
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ x ∈ Set.Icc (-2 : ℝ) 2, |f x| ≤ B) :
    (∫ x, f x ^ 2 * semicircleDensity x) ≤ B ^ 2 :=
  integral_mul_semicircleDensity_le_of_le (f := fun x => f x ^ 2) (by fun_prop) fun x hx => by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (f x)) hB).mpr (hbound x hx)

/-- The positive half of the trigonometric coefficient integral. -/
theorem chebCoeff_outerF_half_integral (j : ℕ) :
    chebCoeff outerF j = (8 / π) *
      ∫ θ in (0 : ℝ)..π / 2, cos θ * sin θ * sin (((j : ℝ) + 1) * θ) := by
  unfold chebCoeff
  rw [integral_mul_semicircleDensity_eq_integral_cos
    (g := fun x => outerF x * (Chebyshev.U ℝ j).eval (x / 2))
    (by have := continuous_outerF; fun_prop)]
  have hpoint (θ : ℝ) :
      outerF (2 * cos θ) * (Chebyshev.U ℝ j).eval (2 * cos θ / 2) * sin θ ^ 2 =
        outerF (2 * cos θ) * sin θ * sin (((j : ℝ) + 1) * θ) := by
    rw [mul_div_cancel_left₀ _ two_ne_zero]
    have h := Chebyshev.U_real_cos θ j
    push_cast at h
    rw [← h]
    ring
  simp_rw [hpoint]
  have hc : Continuous fun θ => outerF (2 * cos θ) * sin θ * sin (((j : ℝ) + 1) * θ) := by
    have := continuous_outerF
    fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := π / 2)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have hleft : ∫ θ in (0 : ℝ)..π / 2,
      outerF (2 * cos θ) * sin θ * sin (((j : ℝ) + 1) * θ) =
      4 * ∫ θ in (0 : ℝ)..π / 2, cos θ * sin θ * sin (((j : ℝ) + 1) * θ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le (by positivity)] at hθ
    have hcos := cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
    simp only [outerF]
    rw [max_eq_left (by nlinarith : 0 ≤ 2 * (2 * cos θ))]
    ring
  have hright : ∫ θ in π / 2..π,
      outerF (2 * cos θ) * sin θ * sin (((j : ℝ) + 1) * θ) = 0 := by
    rw [← intervalIntegral.integral_zero (a := π / 2) (b := π) (μ := volume) (E := ℝ)]
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le (by linarith [pi_pos])] at hθ
    have hcos := cos_nonpos_of_pi_div_two_le_of_le hθ.1 (by linarith [hθ.2, pi_pos])
    simp only [outerF]
    rw [max_eq_right (by nlinarith : 2 * (2 * cos θ) ≤ 0)]
    ring
  rw [hleft, hright]
  ring

/-- Exact even coefficients, indexed without subtraction on natural numbers.
This is Proposition 3.1: the coefficient of `U_{2k+2}(x/2)` is
`(-1)^k 8 / (π (2k+1)(2k+5))`.

Paper: Quantitative-sharpening note §3, Proposition 3.1. -/
theorem chebCoeff_outerF_even (k : ℕ) :
    chebCoeff outerF (2 * k + 2) =
      (-1 : ℝ) ^ k * 8 / (π * (2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 5)) := by
  rw [chebCoeff_outerF_half_integral]
  have hpoint (θ : ℝ) :
      cos θ * sin θ * sin ((((2 * k + 2 : ℕ) : ℝ) + 1) * θ) =
      (cos ((2 * (k : ℝ) + 1) * θ) - cos ((2 * (k : ℝ) + 5) * θ)) / 4 := by
    push_cast
    have e₁ : (2 * (k : ℝ) + 1) * θ = ((2 * k + 2) + 1) * θ - 2 * θ := by ring
    have e₂ : (2 * (k : ℝ) + 5) * θ = ((2 * k + 2) + 1) * θ + 2 * θ := by ring
    rw [e₁, e₂, cos_sub, cos_add, sin_two_mul]
    ring
  simp_rw [hpoint]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hc₁ : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
  have hc₂ : 2 * (k : ℝ) + 5 ≠ 0 := by positivity
  rw [intervalIntegral.integral_comp_mul_left (fun θ => cos θ) hc₁,
    intervalIntegral.integral_comp_mul_left (fun θ => cos θ) hc₂,
    integral_cos, integral_cos]
  have hs₁ : sin ((2 * (k : ℝ) + 1) * (π / 2)) = (-1 : ℝ) ^ k := by
    rw [show (2 * (k : ℝ) + 1) * (π / 2) = k * π + π / 2 by ring,
      sin_add_pi_div_two, cos_nat_mul_pi]
  have hs₂ : sin ((2 * (k : ℝ) + 5) * (π / 2)) = (-1 : ℝ) ^ k := by
    rw [show (2 * (k : ℝ) + 5) * (π / 2) = (k + 2 : ℕ) * π + π / 2 by push_cast; ring,
      sin_add_pi_div_two, cos_nat_mul_pi]
    simp [pow_add]
  simp only [mul_zero, sin_zero, sub_zero, hs₁, hs₂, smul_eq_mul]
  field_simp [hc₁, hc₂]
  ring

/-- Finite semicircle projection onto the selected Chebyshev modes. -/
noncomputable def chebProjection (s : Finset ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ j ∈ s, chebCoeff f j * (Chebyshev.U ℝ j).eval (x / 2)

theorem continuous_chebProjection (s : Finset ℕ) (f : ℝ → ℝ) :
    Continuous (chebProjection s f) := by
  unfold chebProjection
  fun_prop

theorem chebCoeff_chebProjection (s : Finset ℕ) (f : ℝ → ℝ) (j : ℕ) :
    chebCoeff (chebProjection s f) j = if j ∈ s then chebCoeff f j else 0 := by
  unfold chebCoeff chebProjection
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum s (fun i _ => integrable_mul_semicircleDensity
    (g := fun x => chebCoeff f i * (Chebyshev.U ℝ i).eval (x / 2) *
      (Chebyshev.U ℝ j).eval (x / 2)) (by fun_prop))]
  have hpoint (i : ℕ) : (∫ x, chebCoeff f i * (Chebyshev.U ℝ i).eval (x / 2) *
      (Chebyshev.U ℝ j).eval (x / 2) * semicircleDensity x) =
      chebCoeff f i * (if i = j then 1 else 0) := by
    rw [← integral_chebyshevU_mul_chebyshevU, ← integral_const_mul]
    congr 1
    funext x
    ring
  simp_rw [hpoint]
  simp [chebCoeff]

/-- The projection pairing is the sum of squared coefficients. -/
theorem integral_mul_chebProjection {f : ℝ → ℝ} (hf : Continuous f) (s : Finset ℕ) :
    (∫ x, f x * chebProjection s f x * semicircleDensity x) =
      ∑ j ∈ s, chebCoeff f j ^ 2 := by
  unfold chebProjection
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [integral_finsetSum s (fun i _ => integrable_mul_semicircleDensity
    (g := fun x => f x * (chebCoeff f i * (Chebyshev.U ℝ i).eval (x / 2))) (by fun_prop))]
  apply Finset.sum_congr rfl
  intro i _
  rw [show (fun x => f x * (chebCoeff f i * (Chebyshev.U ℝ i).eval (x / 2)) *
      semicircleDensity x) = (fun x => chebCoeff f i *
      (f x * (Chebyshev.U ℝ i).eval (x / 2) * semicircleDensity x)) by funext x; ring,
    integral_const_mul]
  change chebCoeff f i * chebCoeff f i = chebCoeff f i ^ 2
  ring

/-- Finite Bessel inequality, proved directly from the nonnegative squared residual. -/
theorem sum_chebCoeff_sq_le_integral_sq {f : ℝ → ℝ} (hf : Continuous f) (s : Finset ℕ) :
    (∑ j ∈ s, chebCoeff f j ^ 2) ≤ ∫ x, f x ^ 2 * semicircleDensity x := by
  let q := chebProjection s f
  have hq : Continuous q := continuous_chebProjection s f
  have hproj : chebProjection s q = q := by
    funext x
    change (∑ j ∈ s, chebCoeff (chebProjection s f) j * (Chebyshev.U ℝ j).eval (x / 2)) =
      ∑ j ∈ s, chebCoeff f j * (Chebyshev.U ℝ j).eval (x / 2)
    apply Finset.sum_congr rfl
    intro j hj
    rw [chebCoeff_chebProjection, ite_eq_left hj]
  have hqnorm := integral_mul_chebProjection hq s
  rw [hproj] at hqnorm
  have hsum : (∑ j ∈ s, chebCoeff q j ^ 2) = ∑ j ∈ s, chebCoeff f j ^ 2 := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [show q = chebProjection s f from rfl, chebCoeff_chebProjection, ite_eq_left hj]
  rw [hsum] at hqnorm
  have hpair := integral_mul_chebProjection hf s
  have hres : 0 ≤ ∫ x, (f x - q x) ^ 2 * semicircleDensity x :=
    integral_nonneg fun x => mul_nonneg (sq_nonneg _) (semicircleDensity_nonneg x)
  have hf2 := integrable_mul_semicircleDensity (g := fun x => f x ^ 2) (by fun_prop)
  have hfq := integrable_mul_semicircleDensity (g := fun x => f x * q x) (by fun_prop)
  have hq2 := integrable_mul_semicircleDensity (g := fun x => q x * q x) (by fun_prop)
  have hpoint (x : ℝ) : (f x - q x) ^ 2 * semicircleDensity x =
      f x ^ 2 * semicircleDensity x - 2 * (f x * q x * semicircleDensity x) +
        q x * q x * semicircleDensity x := by ring
  simp_rw [hpoint] at hres
  have hcombo : Integrable (fun x => f x ^ 2 * semicircleDensity x -
      2 * (f x * q x * semicircleDensity x)) := hf2.sub (hfq.const_mul 2)
  rw [integral_add hcombo hq2,
    integral_sub hf2 (hfq.const_mul 2), integral_const_mul, hqnorm] at hres
  change (∫ x, f x * q x * semicircleDensity x) = _ at hpair
  rw [hpair] at hres
  linarith

/-- The polynomial basis `U_n(x/2)`, orthonormal for the semicircle law. -/
noncomputable def scaledChebyshevSequence : Polynomial.Sequence ℝ where
  elems' n := (Chebyshev.U ℝ n).comp (C (1 / 2) * X)
  degree_eq' n := by
    rw [degree_comp (by rw [degree_C_mul_X (by norm_num : (1 / 2 : ℝ) ≠ 0)]; norm_num),
      Chebyshev.degree_U_natCast, degree_C_mul_X (by norm_num : (1 / 2 : ℝ) ≠ 0), mul_one]

theorem scaledChebyshevSequence_eval (n : ℕ) (x : ℝ) :
    (scaledChebyshevSequence n).eval x = (Chebyshev.U ℝ n).eval (x / 2) := by
  simp only [scaledChebyshevSequence, eval_comp, eval_mul, eval_C,
    eval_X]
  congr 1
  ring

theorem chebCoeff_polynomial_add (p q : ℝ[X]) (j : ℕ) :
    chebCoeff (fun x => (p + q).eval x) j =
      chebCoeff (fun x => p.eval x) j + chebCoeff (fun x => q.eval x) j := by
  unfold chebCoeff
  simp only [eval_add, add_mul]
  exact integral_add
    (integrable_mul_semicircleDensity (g := fun x => p.eval x *
      (Chebyshev.U ℝ j).eval (x / 2)) (by fun_prop))
    (integrable_mul_semicircleDensity (g := fun x => q.eval x *
      (Chebyshev.U ℝ j).eval (x / 2)) (by fun_prop))

theorem chebCoeff_polynomial_smul (c : ℝ) (p : ℝ[X]) (j : ℕ) :
    chebCoeff (fun x => (c • p).eval x) j = c * chebCoeff (fun x => p.eval x) j := by
  unfold chebCoeff
  simp only [eval_smul, smul_eq_mul, mul_assoc]
  exact integral_const_mul _ _

/-- A polynomial equals its finite semicircle expansion everywhere, including
outside the interval used to compute its coefficients. -/
theorem polynomial_eq_chebProjection (p : ℝ[X]) (N : ℕ) (hdegree : p.natDegree ≤ N) :
    (fun x => p.eval x) = chebProjection (Finset.range (N + 1)) (fun x => p.eval x) := by
  have hspan : p ∈ Submodule.span ℝ (scaledChebyshevSequence '' Set.Iio (N + 1)) := by
    rw [scaledChebyshevSequence.span_degreeLT
      (fun i _ => isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr
        (scaledChebyshevSequence.ne_zero i)))]
    exact Polynomial.mem_degreeLT.mpr
      (lt_of_le_of_lt (Polynomial.degree_le_natDegree) (by exact_mod_cast Nat.lt_succ_of_le hdegree))
  refine Submodule.span_induction (p := fun p _ =>
    (fun x => p.eval x) = chebProjection (Finset.range (N + 1)) (fun x => p.eval x))
      ?_ ?_ ?_ ?_ hspan
  · rintro q ⟨i, hi, rfl⟩
    funext x
    simp only [chebProjection, scaledChebyshevSequence_eval, chebCoeff,
      integral_chebyshevU_mul_chebyshevU]
    simp [Finset.mem_range.mpr hi]
  · funext x
    simp [chebProjection, chebCoeff]
  · intro q r _ _ hq hr
    funext x
    simp only [chebProjection, chebCoeff_polynomial_add]
    simp only [eval_add, add_mul, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) (congrFun hq x) (congrFun hr x)
  · intro c q _ hq
    funext x
    simp only [chebProjection, chebCoeff_polynomial_smul]
    simp only [eval_smul, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    exact congrArg (c * ·) (congrFun hq x)

/-- A polynomial has no semicircle coefficients above its algebraic degree. -/
theorem chebCoeff_polynomial_eq_zero_of_degree_lt (p : ℝ[X]) (j : ℕ)
    (hdegree : p.degree < (j : WithBot ℕ)) : chebCoeff (fun x => p.eval x) j = 0 := by
  by_cases hp : p = 0
  · subst hp
    simp [chebCoeff]
  have hj : p.natDegree < j := (natDegree_lt_iff_degree_lt hp).mpr hdegree
  rw [polynomial_eq_chebProjection p p.natDegree le_rfl, chebCoeff_chebProjection,
    ite_eq_right (Finset.mem_range.not.mpr (by omega))]

/-- Squaring removes the alternating sign in the exact even coefficient. -/
theorem chebCoeff_outerF_even_sq (k : ℕ) :
    chebCoeff outerF (2 * k + 2) ^ 2 =
      64 / (π ^ 2 * (2 * (k : ℝ) + 1) ^ 2 * (2 * (k : ℝ) + 5) ^ 2) := by
  rw [chebCoeff_outerF_even, div_pow, mul_pow, mul_pow, mul_pow]
  have hsign : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
    rw [← sq_abs, abs_pow]
    norm_num
  rw [hsign]
  norm_num

end EllipsoidFitting.Quantitative

end

section

open MeasureTheory Polynomial Real

namespace EllipsoidFitting.Quantitative

end EllipsoidFitting.Quantitative

end
