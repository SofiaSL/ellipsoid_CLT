import quantitative.contraction

/-!
# Quadratic coefficient bounds from the derivative

A first-kind Chebyshev basis proves a sparse relation between the semicircle
coefficients of a polynomial and its derivative. Bessel's inequality then gives
`∑_{j≥2} j² b_j² ≤ 4 ∫ (p')² dμ_sc`. This is a sufficient substitute for the
exact Dirichlet identity (14): a derivative bounded by two gives the uniform
quadratic coefficient bound sixteen required by the contraction argument.
-/

open scoped BigOperators
open MeasureTheory Polynomial Real

namespace EllipsoidFitting.Quantitative

private noncomputable def derivativeChebyshevSequence : Polynomial.Sequence ℝ where
  elems' n := (Chebyshev.T ℝ n).comp (C (1 / 2) * X)
  degree_eq' n := by
    rw [degree_comp (by rw [degree_C_mul_X (by norm_num : (1 / 2 : ℝ) ≠ 0)]; norm_num),
      Chebyshev.degree_T, Int.natAbs_natCast, degree_C_mul_X (by norm_num : (1 / 2 : ℝ) ≠ 0), mul_one]

private theorem derivativeChebyshevSequence_eval (n : ℕ) (x : ℝ) :
    (derivativeChebyshevSequence n).eval x = (Chebyshev.T ℝ n).eval (x / 2) := by
  simp only [derivativeChebyshevSequence, eval_comp, eval_mul, eval_C, eval_X]
  congr 1
  ring

private theorem derivativeChebyshevSequence_derivative_eval (n : ℕ) (x : ℝ) :
    (derivativeChebyshevSequence (n + 1)).derivative.eval x =
      ((n : ℝ) + 1) / 2 * (Chebyshev.U ℝ n).eval (x / 2) := by
  simp only [derivativeChebyshevSequence, Polynomial.derivative_comp,
    Chebyshev.T_derivative_eq_U, derivative_mul, derivative_C, derivative_X,
    zero_mul, mul_one, zero_add, eval_mul, eval_comp, eval_C, eval_X]
  rw [show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by omega]
  simp only [Int.cast_add, Int.cast_one, Int.cast_natCast, Nat.cast_add, Nat.cast_one, eval_add, eval_one, eval_natCast]
  rw [show (1 / 2 : ℝ) * x = x / 2 by ring]
  ring

private theorem coeff_derivativeChebyshevSequence_add_two (n j : ℕ) :
    chebCoeff (fun x => (derivativeChebyshevSequence (n + 2)).eval x) j =
      ((if n + 2 = j then 1 else 0) - (if n = j then 1 else 0)) / 2 := by
  have hpoly := Chebyshev.two_mul_T_eq_U_sub_U (R := ℝ) (n : ℤ)
  have hpoint (x : ℝ) : (derivativeChebyshevSequence (n + 2)).eval x =
      ((Chebyshev.U ℝ (n + 2)).eval (x / 2) - (Chebyshev.U ℝ n).eval (x / 2)) / 2 := by
    rw [derivativeChebyshevSequence_eval]
    have h := congrArg (fun q : ℝ[X] => q.eval (x / 2)) hpoly
    simp only [eval_mul, eval_ofNat, eval_sub] at h
    push_cast at h ⊢
    linarith
  unfold chebCoeff
  simp_rw [hpoint]
  have heq (x : ℝ) :
      (((Chebyshev.U ℝ (n + 2)).eval (x / 2) - (Chebyshev.U ℝ n).eval (x / 2)) / 2) *
          (Chebyshev.U ℝ j).eval (x / 2) * semicircleDensity x =
      ((Chebyshev.U ℝ (n + 2)).eval (x / 2) * (Chebyshev.U ℝ j).eval (x / 2) * semicircleDensity x -
        (Chebyshev.U ℝ n).eval (x / 2) * (Chebyshev.U ℝ j).eval (x / 2) * semicircleDensity x) / 2 := by ring
  simp_rw [heq]
  rw [integral_div, integral_sub
    (integrable_mul_semicircleDensity (g := fun x => (Chebyshev.U ℝ (n + 2)).eval (x / 2) *
      (Chebyshev.U ℝ j).eval (x / 2)) (by fun_prop))
    (integrable_mul_semicircleDensity (g := fun x => (Chebyshev.U ℝ n).eval (x / 2) *
      (Chebyshev.U ℝ j).eval (x / 2)) (by fun_prop)),
    integral_chebyshevU_mul_chebyshevU]
  have h := integral_chebyshevU_mul_chebyshevU (n + 2) j
  push_cast at h
  rw [h]

private theorem coeff_derivativeChebyshevSequence_derivative (n j : ℕ) :
    chebCoeff (fun x => (derivativeChebyshevSequence (n + 1)).derivative.eval x) j =
      (((n : ℝ) + 1) / 2) * (if n = j then 1 else 0) := by
  unfold chebCoeff
  simp_rw [derivativeChebyshevSequence_derivative_eval]
  simp_rw [mul_assoc]
  rw [integral_const_mul]
  have h := integral_chebyshevU_mul_chebyshevU n j
  simpa only [mul_assoc] using congrArg ((((n : ℝ) + 1) / 2) * ·) h

/-- The sparse derivative coefficient identity behind the quadratic moment bound. -/
theorem chebCoeff_derivative_relation (p : ℝ[X]) (j : ℕ) :
    chebCoeff (fun x => p.eval x) (j + 2) =
      chebCoeff (fun x => p.derivative.eval x) (j + 1) / ((j : ℝ) + 2) -
        chebCoeff (fun x => p.derivative.eval x) (j + 3) / ((j : ℝ) + 4) := by
  have hspan : p ∈ Submodule.span ℝ (derivativeChebyshevSequence '' Set.Iio (p.natDegree + 1)) := by
    rw [derivativeChebyshevSequence.span_degreeLT
      (fun i _ => isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr
        (derivativeChebyshevSequence.ne_zero i)))]
    exact Polynomial.mem_degreeLT.mpr (lt_of_le_of_lt degree_le_natDegree
      (by exact_mod_cast Nat.lt_succ_self p.natDegree))
  generalize p.natDegree + 1 = N at hspan
  induction hspan using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨n, _, rfl⟩ := hq
    rcases n with _ | n
    · have hdegree : (derivativeChebyshevSequence 0).degree < ((j + 2 : ℕ) : WithBot ℕ) := by
        rw [derivativeChebyshevSequence.degree_eq]
        exact_mod_cast (by omega : 0 < j + 2)
      rw [chebCoeff_polynomial_eq_zero_of_degree_lt _ _ hdegree]
      simp [derivativeChebyshevSequence, Chebyshev.T_zero, chebCoeff]
    rcases n with _ | n
    · have hdegree : (derivativeChebyshevSequence 1).degree < ((j + 2 : ℕ) : WithBot ℕ) := by
        rw [derivativeChebyshevSequence.degree_eq]
        exact_mod_cast (by omega : 1 < j + 2)
      rw [chebCoeff_polynomial_eq_zero_of_degree_lt _ _ hdegree,
        coeff_derivativeChebyshevSequence_derivative,
        coeff_derivativeChebyshevSequence_derivative]
      simp
    rw [show n + 1 + 1 = n + 2 by omega, coeff_derivativeChebyshevSequence_add_two]
    rw [show n + 2 = (n + 1) + 1 by omega,
      coeff_derivativeChebyshevSequence_derivative, coeff_derivativeChebyshevSequence_derivative]
    by_cases h₀ : n = j
    · subst n
      simp
      field_simp
      ring
    by_cases h₂ : n = j + 2
    · subst n
      simp
      field_simp
      ring
    · simp [h₀, h₂]
  | zero => simp [chebCoeff]
  | add q r _ _ hq hr =>
    simp only [derivative_add, chebCoeff_polynomial_add]
    rw [hq, hr]
    ring
  | smul c q _ hq =>
    simp only [derivative_smul, chebCoeff_polynomial_smul]
    rw [hq]
    ring

/-- Pointwise coefficient estimate obtained from the sparse derivative relation. -/
theorem weighted_chebCoeff_sq_le_derivative (p : ℝ[X]) (j : ℕ) :
    ((j : ℝ) + 2) ^ 2 * chebCoeff (fun x => p.eval x) (j + 2) ^ 2 ≤
      2 * chebCoeff (fun x => p.derivative.eval x) (j + 1) ^ 2 +
        2 * chebCoeff (fun x => p.derivative.eval x) (j + 3) ^ 2 := by
  have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
  have hj2 : 0 < (j : ℝ) + 2 := by positivity
  have hj4 : 0 < (j : ℝ) + 4 := by positivity
  let r : ℝ := ((j : ℝ) + 2) / ((j : ℝ) + 4)
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r ≤ 1 := by dsimp [r]; apply (div_le_one hj4).2; linarith
  have hcoef : ((j : ℝ) + 2) * chebCoeff (fun x => p.eval x) (j + 2) =
      chebCoeff (fun x => p.derivative.eval x) (j + 1) -
        r * chebCoeff (fun x => p.derivative.eval x) (j + 3) := by
    rw [chebCoeff_derivative_relation]
    dsimp [r]
    field_simp
  have hr2 : r ^ 2 ≤ 1 := by nlinarith
  have hb := mul_le_mul_of_nonneg_right hr2
    (sq_nonneg (chebCoeff (fun x => p.derivative.eval x) (j + 3)))
  have hsq := sq_nonneg (chebCoeff (fun x => p.derivative.eval x) (j + 1) +
    r * chebCoeff (fun x => p.derivative.eval x) (j + 3))
  have hid := congrArg (fun x : ℝ => x ^ 2) hcoef
  nlinarith

/-- A derivative's Bessel bound controls the quadratic mass of all nonlinear modes. -/
theorem quadratic_coefficients_le_derivative_energy (p : ℝ[X]) (N : ℕ) :
    (∑ j ∈ Finset.range N, ((j : ℝ) + 2) ^ 2 * chebCoeff (fun x => p.eval x) (j + 2) ^ 2) ≤
      4 * ∫ x, p.derivative.eval x ^ 2 * semicircleDensity x := by
  have hb₁ := sum_chebCoeff_sq_le_integral_sq (f := fun x => p.derivative.eval x)
    (by fun_prop) ((Finset.range N).image (fun j => j + 1))
  have hb₃ := sum_chebCoeff_sq_le_integral_sq (f := fun x => p.derivative.eval x)
    (by fun_prop) ((Finset.range N).image (fun j => j + 3))
  rw [Finset.sum_image] at hb₁
  swap
  · intro a _ b _ hab
    simp only [Nat.add_right_cancel_iff] at hab
    exact hab
  rw [Finset.sum_image] at hb₃
  swap
  · intro a _ b _ hab
    simp only [Nat.add_right_cancel_iff] at hab
    exact hab
  have hsum := Finset.sum_le_sum (s := Finset.range N)
    (fun j _ => weighted_chebCoeff_sq_le_derivative p j)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  linarith

/-- A uniform derivative bound gives exactly the kind of quadratic coefficient
bound required by `weightedFirstMass_tendsto`; no regularity or moment hypothesis
is left implicit. In particular `D = 2` gives the absolute bound sixteen.

Paper: Quantitative-sharpening note §5.1–5.2: scalar branching, size tail, decorations. -/
theorem quadraticCoefficientBound_of_derivative_bound (p : ℝ[X]) {D : ℝ}
    (hD : 0 ≤ D) (hderiv : ∀ x ∈ Set.Icc (-2 : ℝ) 2, |p.derivative.eval x| ≤ D) :
    QuadraticCoefficientBound (fun j => chebCoeff (fun x => p.eval x) (j + 2)) (4 * D ^ 2) := by
  have henergy := integral_sq_mul_semicircleDensity_le_of_abs_le
    (f := fun x => p.derivative.eval x) (by fun_prop) hD hderiv
  intro N
  exact (quadratic_coefficients_le_derivative_energy p N).trans (by linarith)

end EllipsoidFitting.Quantitative
