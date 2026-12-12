import random_matrix.trace_method

/-!
# Activation

This module collects the following parts, each in its own section:

- `activation`: Quantitative activation geometry
- `activation_obstruction`: Lower bounds for finite-degree semicircle activations
-/

/-! ## `activation` -/

section

/-!
# Quantitative activation geometry

The exact activation-gap identity and even semicircle coefficients from §3 of
`ellipsoid_fitting_quantitative_sharpening.pdf`, and the constant-floor perturbation
from §4.2. Also provides finite semicircle (Chebyshev) projections, the finite
Bessel inequality, the finite expansion of a polynomial in the basis `U_n(x/2)`, and
vanishing of semicircle coefficients above a polynomial's degree. All quantities
below are actual semicircle integrals. In particular, the nonnegative leakage term
is retained: an `L²` approximation estimate alone does not control the activation
gap from above. The explicit polynomial activation of §4.1 is constructed in
`LocalizedActivation.lean`.
-/

open MeasureTheory Polynomial Real

namespace EllipsoidFitting.Quantitative

/-- Nonlinear coefficient mass for an activation whose linear coefficient is one. -/
noncomputable def activationMass (p : ℝ → ℝ) : ℝ :=
  (∫ x, p x ^ 2 * semicircleDensity x) - 1

/-- Squared approximation error with respect to the variance-one semicircle law. -/
noncomputable def activationSquaredError (p : ℝ → ℝ) : ℝ :=
  ∫ x, (p x - outerF x) ^ 2 * semicircleDensity x

/-- The negative-half-line leakage. Writing `max (-x) 0` keeps the integrand continuous. -/
noncomputable def activationLeakage (p : ℝ → ℝ) : ℝ :=
  ∫ x, max (-x) 0 * p x * semicircleDensity x

theorem chebCoeff_one_eq (p : ℝ → ℝ) :
    chebCoeff p 1 = ∫ x, p x * x * semicircleDensity x := by
  unfold chebCoeff
  congr 1
  funext x
  simp only [Nat.cast_one, Chebyshev.U_one, eval_mul, eval_X, eval_ofNat]
  ring

private theorem weighted_nonneg {f : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Icc (-2 : ℝ) 2, 0 ≤ f x) (x : ℝ) :
    0 ≤ f x * semicircleDensity x := by
  by_cases hx : x ∈ Set.Icc (-2 : ℝ) 2
  · exact mul_nonneg (hf x hx) (semicircleDensity_nonneg x)
  · simp [semicircleDensity_eq_zero (two_lt_abs_of_notMem_Icc hx)]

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

/-- The exact gap identity, valid even before nonnegativity of the activation is imposed.

Paper: Quantitative-sharpening note §3, Lemma 3.2. -/
theorem activation_gap_identity {p : ℝ → ℝ} (hp : Continuous p)
    (hlinear : chebCoeff p 1 = 1) :
    activationMass p - 1 = activationSquaredError p + 4 * activationLeakage p := by
  have hF := continuous_outerF
  have herr := integrable_mul_semicircleDensity
    (g := fun x => (p x - outerF x) ^ 2) (by fun_prop)
  have hlin := integrable_mul_semicircleDensity (g := fun x => p x * x) (by fun_prop)
  have hneg := integrable_mul_semicircleDensity
    (g := fun x => max (-x) 0 * p x) (by fun_prop)
  have hFsq := integrable_mul_semicircleDensity (g := fun x => outerF x ^ 2) (by fun_prop)
  have hpoint (x : ℝ) : p x ^ 2 * semicircleDensity x =
      (p x - outerF x) ^ 2 * semicircleDensity x +
        4 * (p x * x * semicircleDensity x) +
        4 * (max (-x) 0 * p x * semicircleDensity x) -
        outerF x ^ 2 * semicircleDensity x := by
    unfold outerF
    rcases le_total 0 x with hx | hx
    · rw [max_eq_left (by linarith : 0 ≤ 2 * x), max_eq_right (by linarith : -x ≤ 0)]
      ring
    · rw [max_eq_right (by linarith : 2 * x ≤ 0), max_eq_left (by linarith : 0 ≤ -x)]
      ring
  have heq := integral_congr_ae (ae_of_all volume hpoint)
  have hcombo : Integrable (fun x => (p x - outerF x) ^ 2 * semicircleDensity x +
      4 * (p x * x * semicircleDensity x)) := herr.add (hlin.const_mul 4)
  have hcombo2 : Integrable (fun x => (p x - outerF x) ^ 2 * semicircleDensity x +
      4 * (p x * x * semicircleDensity x) +
      4 * (max (-x) 0 * p x * semicircleDensity x)) := hcombo.add (hneg.const_mul 4)
  rw [integral_sub hcombo2 hFsq,
    integral_add hcombo (hneg.const_mul 4),
    integral_add herr (hlin.const_mul 4), integral_const_mul, integral_const_mul,
    integral_outerF_sq, ← chebCoeff_one_eq, hlinear] at heq
  unfold activationMass activationSquaredError activationLeakage
  linarith

theorem activationSquaredError_nonneg (p : ℝ → ℝ) : 0 ≤ activationSquaredError p := by
  exact integral_nonneg fun x => mul_nonneg (sq_nonneg _) (semicircleDensity_nonneg x)

theorem activationLeakage_nonneg {p : ℝ → ℝ}
    (hp : ∀ x ∈ Set.Icc (-2 : ℝ) 2, 0 ≤ p x) : 0 ≤ activationLeakage p := by
  apply integral_nonneg
  exact weighted_nonneg (fun x hx => mul_nonneg (le_max_right _ _) (hp x hx))

/-- Quantitative optimality: the mass gap dominates squared approximation error. -/
theorem activationSquaredError_le_gap {p : ℝ → ℝ} (hp : Continuous p)
    (hnonneg : ∀ x ∈ Set.Icc (-2 : ℝ) 2, 0 ≤ p x) (hlinear : chebCoeff p 1 = 1) :
    activationSquaredError p ≤ activationMass p - 1 := by
  rw [activation_gap_identity hp hlinear]
  linarith [activationLeakage_nonneg hnonneg]

theorem one_le_activationMass {p : ℝ → ℝ} (hp : Continuous p)
    (hnonneg : ∀ x ∈ Set.Icc (-2 : ℝ) 2, 0 ≤ p x) (hlinear : chebCoeff p 1 = 1) :
    1 ≤ activationMass p := by
  linarith [activationSquaredError_le_gap hp hnonneg hlinear,
    activationSquaredError_nonneg p]

/-- Adding a constant does not change the linear semicircle coefficient. -/
theorem chebCoeff_add_const_one {p : ℝ → ℝ} (hp : Continuous p) (κ : ℝ) :
    chebCoeff (fun x => p x + κ) 1 = chebCoeff p 1 := by
  have hzero : ∫ x, x * semicircleDensity x = 0 := by
    have h := integral_chebyshevU_mul_chebyshevU 0 1
    simp only [Nat.cast_zero, Nat.cast_one, Chebyshev.U_zero, Chebyshev.U_one,
      eval_one, eval_mul, eval_ofNat, eval_X, one_mul, zero_ne_one, ↓reduceIte] at h
    convert h using 1
    congr 1
    funext x
    ring
  rw [chebCoeff_one_eq, chebCoeff_one_eq]
  have hpoint (x : ℝ) : (p x + κ) * x * semicircleDensity x =
      p x * x * semicircleDensity x + κ * (x * semicircleDensity x) := by ring
  simp_rw [hpoint]
  rw [integral_add (integrable_mul_semicircleDensity (g := fun x => p x * x) (by fun_prop))
    ((integrable_mul_semicircleDensity (g := fun x => x) continuous_id).const_mul κ),
    integral_const_mul, hzero, mul_zero, add_zero]

/-- Exact floor perturbation, including its linear cross term.

Paper: Quantitative-sharpening note §4.1–4.2: explicit positive activation. -/
theorem activationMass_add_const {p : ℝ → ℝ} (hp : Continuous p) (κ : ℝ) :
    activationMass (fun x => p x + κ) = activationMass p +
      2 * κ * (∫ x, p x * semicircleDensity x) + κ ^ 2 := by
  have hp2 := integrable_mul_semicircleDensity (g := fun x => p x ^ 2) (by fun_prop)
  have hp1 := integrable_mul_semicircleDensity hp
  have hρ : Integrable semicircleDensity := by
    simpa using integrable_mul_semicircleDensity (g := fun _ => (1 : ℝ)) continuous_const
  have hpoint (x : ℝ) : (p x + κ) ^ 2 * semicircleDensity x =
      p x ^ 2 * semicircleDensity x + (2 * κ) * (p x * semicircleDensity x) +
        κ ^ 2 * semicircleDensity x := by ring
  unfold activationMass
  simp_rw [hpoint]
  have hcombo : Integrable (fun x => p x ^ 2 * semicircleDensity x +
      2 * κ * (p x * semicircleDensity x)) := hp2.add (hp1.const_mul (2 * κ))
  rw [integral_add hcombo (hρ.const_mul (κ ^ 2)),
    integral_add hp2 (hp1.const_mul (2 * κ)), integral_const_mul, integral_const_mul,
    integral_semicircleDensity]
  ring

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

/-! ## `activation_obstruction` -/

section

/-! # Lower bounds for finite-degree semicircle activations

The even Chebyshev coefficients of the kink have an inverse-square tail.
A block of omitted coefficients gives an inverse-cube lower bound for every
polynomial of bounded degree. Nonnegative, linearly normalized activations
inherit the same lower bound on their nonlinear mass gap.
-/

open MeasureTheory Polynomial Real

namespace EllipsoidFitting.Quantitative

/-- Every polynomial of degree at most `D` misses `D+1` even semicircle
coefficients of the kink, each of squared size at least a constant times
`(D+1)⁻⁴`. -/
theorem inverse_cube_le_activationSquaredError (p : ℝ[X]) {D : ℕ}
    (hD : p.natDegree ≤ D) :
    1 / (256 * ((D : ℝ) + 1)^3) ≤ activationSquaredError p.eval := by
  let mode (i : ℕ) := 2 * (D+i) + 2
  let r : ℝ := (D : ℝ) + 1
  have hr : 0 < r := by dsimp [r]; positivity
  let S := (Finset.range (D+1)).image mode
  have hF := continuous_outerF
  have hb := sum_chebCoeff_sq_le_integral_sq (f := fun x => p.eval x - outerF x)
    (by fun_prop) S
  have lower (i : ℕ) (hi : i ∈ Finset.range (D+1)) :
      1 / (256 * r^4) ≤ chebCoeff (fun x => p.eval x - outerF x) (mode i) ^ 2 := by
    have hle : i ≤ D := by simpa using Finset.mem_range.mp hi
    have hlt : p.natDegree < mode i := by dsimp [mode]; omega
    have hzero := chebCoeff_polynomial_eq_zero_of_degree_lt p (mode i)
      ((degree_le_natDegree (p := p)).trans_lt (by exact_mod_cast hlt))
    have hsub : chebCoeff (fun x => p.eval x - outerF x) (mode i) =
        chebCoeff p.eval (mode i) - chebCoeff outerF (mode i) := by
      unfold chebCoeff
      simp only [sub_mul]
      exact integral_sub
        (integrable_mul_semicircleDensity (g := fun x => p.eval x * (Chebyshev.U ℝ (mode i)).eval (x/2))
          (by fun_prop))
        (integrable_mul_semicircleDensity (g := fun x => outerF x * (Chebyshev.U ℝ (mode i)).eval (x/2))
          (by fun_prop))
    rw [hsub, hzero, zero_sub, neg_sq, show mode i = 2 * (D+i) + 2 from rfl,
      chebCoeff_outerF_even_sq]
    push_cast
    have hi' : (i : ℝ) ≤ D := by exact_mod_cast hle
    have h₁ : 2 * ((D : ℝ) + i) + 1 ≤ 5*r := by dsimp [r]; linarith
    have h₂ : 2 * ((D : ℝ) + i) + 5 ≤ 5*r := by dsimp [r]; linarith
    have hden : π^2 * (2 * ((D : ℝ) + i) + 1)^2 * (2 * ((D : ℝ) + i) + 5)^2 ≤
        (4 : ℝ)^2 * (5*r)^2 * (5*r)^2 := by
      gcongr
      exact Real.pi_lt_four.le
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [hden, pow_nonneg hr.le 4]
  have hinj : Function.Injective mode := by
    intro i j h
    dsimp only [mode] at h
    omega
  change _ ≤ ∫ x, (p.eval x - outerF x)^2 * semicircleDensity x
  apply le_trans _ hb
  dsimp only [S]
  rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
  calc
    _ = ∑ _i ∈ Finset.range (D+1), 1 / (256 * r^4) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      change 1/(256*r^3) = r*(1/(256*r^4))
      field_simp
    _ ≤ _ := Finset.sum_le_sum lower

/-- The inverse-cube mass gap is necessary for every admissible degree-`D`
polynomial. -/
theorem inverse_cube_le_activationMass_gap (p : ℝ[X]) {D : ℕ}
    (hD : p.natDegree ≤ D) (hnonneg : ∀ x ∈ Set.Icc (-2 : ℝ) 2, 0 ≤ p.eval x)
    (hlinear : chebCoeff p.eval 1 = 1) :
    1 / (256 * ((D : ℝ) + 1)^3) ≤ activationMass p.eval - 1 :=
  (inverse_cube_le_activationSquaredError p hD).trans
    (activationSquaredError_le_gap (by fun_prop) hnonneg hlinear)

/-- For the ideal variance calibration, the two critical sample sizes are
`d²/(2(1+A))` and `Ad²/(2(1+A))`. Each lies at least the displayed distance
from the center, even before rounding or adding any operator errors. -/
theorem activation_calibration_separation (p : ℝ[X]) {D : ℕ}
    (hD : p.natDegree ≤ D) (hnonneg : ∀ x ∈ Set.Icc (-2 : ℝ) 2, 0 ≤ p.eval x)
    (hlinear : chebCoeff p.eval 1 = 1) (d : ℕ) :
    let A := activationMass p.eval
    let gap := (d : ℝ)^2 / (2052 * ((D : ℝ) + 1)^3)
    gap ≤ (d : ℝ)^2 / 4 - (d : ℝ)^2 / (2 * (1 + A)) ∧
      gap ≤ A * (d : ℝ)^2 / (2 * (1 + A)) - (d : ℝ)^2 / 4 := by
  let A := activationMass p.eval
  let R := ((D : ℝ)+1)^3
  have hR : 1 ≤ R := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) D])
  have hgap : 1 / (256 * R) ≤ A - 1 := inverse_cube_le_activationMass_gap p hD hnonneg hlinear
  have hA : 0 ≤ A - 1 := (by positivity : (0:ℝ) ≤ 1 / (256*R)).trans hgap
  have hA1 : 0 < 1+A := by linarith
  have hmul := (div_le_iff₀ (by positivity : (0:ℝ) < 256*R)).mp hgap
  have hfrac : 1 / (2052 * R) ≤ (A-1)/(4*(1+A)) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [hmul, mul_le_mul_of_nonneg_left hR hA]
  have hd := mul_le_mul_of_nonneg_left hfrac (sq_nonneg (d:ℝ))
  rw [mul_div_assoc', mul_one] at hd
  change _ ≤ _ - (d:ℝ)^2/(2*(1+A)) ∧ _ ≤ A*(d:ℝ)^2/(2*(1+A)) - _
  constructor <;> apply hd.trans_eq <;> field_simp <;> ring

private theorem cube_le_log_three_halves {D d : ℕ} (hcost : ((D : ℝ)+1)^2 ≤ Real.log d) :
    ((D : ℝ)+1)^3 ≤ Real.log (d : ℝ) ^ (3/2 : ℝ) := by
  have hpos : 0 < (D : ℝ)+1 := by positivity
  have h := Real.rpow_le_rpow (sq_nonneg ((D : ℝ)+1)) hcost (by norm_num : 0 ≤ (3/2 : ℝ))
  rw [← Real.rpow_natCast_mul hpos.le] at h
  norm_num at h
  exact h

/-- Under the current quadratic arity budget, every normalized nonnegative
polynomial leaves a two-sided interval of this order between the ideal witness
calibrations. -/
theorem activation_calibration_separation_of_quadratic_cost (p : ℝ[X]) {D d : ℕ}
    (hD : p.natDegree ≤ D) (hnonneg : ∀ x ∈ Set.Icc (-2 : ℝ) 2, 0 ≤ p.eval x)
    (hlinear : chebCoeff p.eval 1 = 1) (hcost : ((D : ℝ)+1)^2 ≤ Real.log d) :
    let A := activationMass p.eval
    let gap := (d : ℝ)^2 / (2052 * Real.log (d : ℝ) ^ (3/2 : ℝ))
    gap ≤ (d : ℝ)^2 / 4 - (d : ℝ)^2 / (2 * (1 + A)) ∧
      gap ≤ A * (d : ℝ)^2 / (2 * (1 + A)) - (d : ℝ)^2 / 4 := by
  have hd := activation_calibration_separation p hD hnonneg hlinear d
  have h := div_le_div_of_nonneg_left (sq_nonneg (d : ℝ))
    (by positivity : (0:ℝ) < 2052 * ((D : ℝ)+1)^3)
    (mul_le_mul_of_nonneg_left (cube_le_log_three_halves hcost) (by norm_num : (0:ℝ) ≤ 2052))
  exact ⟨h.trans hd.1, h.trans hd.2⟩

end EllipsoidFitting.Quantitative

end
