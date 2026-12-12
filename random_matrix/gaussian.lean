import graph.cactus
import random_matrix.poly_null
import model.invariance

/-!
# Gaussian

This module collects the following parts, each in its own section:

- `gaussian_moments`: Gaussian orthogonality for the Fourier indices of proper cactus shapes
- `gaussian_poly`: Integrability of polynomial statistics of the Gaussian sample
- `gaussian_expectation`: Exact expectations of Gaussian polynomial statistics
-/

/-! ## `gaussian_moments` -/

section

/-!
# Gaussian orthogonality for the Fourier indices of proper cactus shapes

The proper graph grammar uses only Hermite indices zero, one, and two. Their
orthogonality follows from the first four Gaussian moments, including the exact
factor two contributed by a terminal second-Hermite edge.
-/

open MeasureTheory ProbabilityTheory Polynomial
open scoped NNReal ENNReal

namespace EllipsoidFitting.Graph

@[simp] theorem sampleHermite_two (d : ℕ) : sampleHermite d 2 = X ^ 2 - C (1 / (d : ℝ)) := by
  simp [sampleHermite, pow_two]

theorem gaussian_pow_integrable (v : ℝ≥0) (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k) (gaussianReal 0 v) := by
  have hk : MemLp id (k : ℝ≥0∞) (gaussianReal 0 v) := by
    simpa using memLp_id_gaussianReal (μ := 0) (v := v) (k : ℝ≥0)
  refine hk.integrable_norm_pow'.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  simp [norm_pow]

private theorem gaussian_mgf_deriv (v : ℝ) :
    deriv (fun t => Real.exp (v * t ^ 2 / 2)) =
      fun t => v * t * Real.exp (v * t ^ 2 / 2) := by
  ext t
  rw [_root_.deriv_exp (by fun_prop)]
  simp only [deriv_div_const, differentiableAt_const, differentiableAt_fun_id, Nat.cast_ofNat,
    DifferentiableAt.fun_pow, deriv_fun_mul, deriv_const', zero_mul, deriv_fun_pow,
    Nat.add_one_sub_one, pow_one, deriv_id'', mul_one, zero_add]
  ring

private theorem gaussian_mgf_deriv_two (v : ℝ) :
    deriv (fun t => v * t * Real.exp (v * t ^ 2 / 2)) =
      fun t => (v + v ^ 2 * t ^ 2) * Real.exp (v * t ^ 2 / 2) := by
  ext t
  rw [deriv_fun_mul (by fun_prop) (by fun_prop), gaussian_mgf_deriv]
  rw [deriv_fun_mul (by fun_prop) (by fun_prop)]
  simp only [deriv_const', zero_mul, deriv_id'', mul_one, zero_add]
  ring

private theorem gaussian_mgf_deriv_three (v : ℝ) :
    deriv (fun t => (v + v ^ 2 * t ^ 2) * Real.exp (v * t ^ 2 / 2)) =
      fun t => (3 * v ^ 2 * t + v ^ 3 * t ^ 3) * Real.exp (v * t ^ 2 / 2) := by
  ext t
  rw [deriv_fun_mul (by fun_prop) (by fun_prop), gaussian_mgf_deriv]
  simp only [deriv_const_add, deriv_const_mul_field, deriv_pow_field, Nat.cast_ofNat,
    Nat.add_one_sub_one, pow_one]
  ring

theorem gaussian_moment_two (v : ℝ≥0) :
    ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 v = (v : ℝ) := by
  simpa only [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal,
    sub_zero] using (variance_fun_id_gaussianReal (μ := 0) (v := v))

theorem gaussian_moment_three (v : ℝ≥0) :
    ∫ x : ℝ, x ^ 3 ∂gaussianReal 0 v = 0 := by
  have hm := iteratedDeriv_mgf_zero (X := fun x : ℝ => x) (μ := gaussianReal 0 v) (by simp) 3
  simp only [Pi.pow_apply] at hm
  rw [← hm, mgf_fun_id_gaussianReal]
  simp only [zero_mul, zero_add, show 3 = 2 + 1 from rfl, iteratedDeriv_succ',
    show 2 = 1 + 1 from rfl, iteratedDeriv_zero, gaussian_mgf_deriv,
    gaussian_mgf_deriv_two, gaussian_mgf_deriv_three]
  simp

theorem gaussian_moment_four (v : ℝ≥0) :
    ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 v = 3 * (v : ℝ) ^ 2 := by
  have hm := iteratedDeriv_mgf_zero (X := fun x : ℝ => x) (μ := gaussianReal 0 v) (by simp) 4
  simp only [Pi.pow_apply] at hm
  rw [← hm, mgf_fun_id_gaussianReal]
  simp only [zero_mul, zero_add, show 4 = 3 + 1 from rfl, iteratedDeriv_succ',
    show 3 = 2 + 1 from rfl, show 2 = 1 + 1 from rfl, iteratedDeriv_zero,
    gaussian_mgf_deriv, gaussian_mgf_deriv_two, gaussian_mgf_deriv_three]
  rw [deriv_fun_mul (by fun_prop) (by fun_prop)]
  rw [deriv_fun_add (by fun_prop) (by fun_prop)]
  simp [deriv_const_mul_id]

theorem gaussian_polynomial_integrable (v : ℝ≥0) (p : ℝ[X]) :
    Integrable (fun x : ℝ => p.eval x) (gaussianReal 0 v) := by
  simp_rw [Polynomial.eval_eq_sum_range]
  apply integrable_finsetSum
  intro k _
  exact (gaussian_pow_integrable v k).const_mul _

noncomputable def gaussianIntegral (v : ℝ≥0) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := ∫ x, p.eval x ∂gaussianReal 0 v
  map_add' p q := by
    simp only [eval_add]
    exact integral_add (gaussian_polynomial_integrable v p) (gaussian_polynomial_integrable v q)
  map_smul' a p := by
    simp only [eval_smul, smul_eq_mul, RingHom.id_apply]
    exact integral_const_mul _ _

@[simp] theorem gaussianIntegral_C (v : ℝ≥0) (a : ℝ) : gaussianIntegral v (C a) = a := by
  simp [gaussianIntegral]

@[simp] theorem gaussianIntegral_one (v : ℝ≥0) : gaussianIntegral v 1 = 1 := by
  simpa only [map_one] using gaussianIntegral_C v 1

@[simp] theorem gaussianIntegral_X (v : ℝ≥0) : gaussianIntegral v X = 0 := by
  simp [gaussianIntegral]

@[simp] theorem gaussianIntegral_X_two (v : ℝ≥0) : gaussianIntegral v (X ^ 2) = (v : ℝ) :=
  by simpa [gaussianIntegral] using gaussian_moment_two v

@[simp] theorem gaussianIntegral_X_three (v : ℝ≥0) : gaussianIntegral v (X ^ 3) = 0 :=
  by simpa [gaussianIntegral] using gaussian_moment_three v

@[simp] theorem gaussianIntegral_X_four (v : ℝ≥0) :
    gaussianIntegral v (X ^ 4) = 3 * (v : ℝ) ^ 2 := by
  simpa [gaussianIntegral] using gaussian_moment_four v

theorem gaussianIntegral_C_mul (v : ℝ≥0) (a : ℝ) (p : ℝ[X]) :
    gaussianIntegral v (C a * p) = a * gaussianIntegral v p := by
  rw [← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul]

/-- Orthogonality, with the unnormalized Hermite factorial convention used
by the actual graph matrices. This includes zero-dimensional degenerate Gaussians. -/
theorem sampleHermite_orthogonal (d : ℕ) (i j : Fin 3) :
    ∫ x : ℝ, (sampleHermite d i).eval x * (sampleHermite d j).eval x
      ∂gaussianReal 0 (d : ℝ≥0)⁻¹ =
        if i = j then (i.val.factorial : ℝ) * (1 / (d : ℝ)) ^ i.val else 0 := by
  simp_rw [← eval_mul]
  change gaussianIntegral (d : ℝ≥0)⁻¹ (sampleHermite d i * sampleHermite d j) = _
  have hv : ((d : ℝ≥0)⁻¹ : ℝ) = 1 / (d : ℝ) := by simp
  have h₂ : (X : ℝ[X]) * X = X ^ 2 := by ring
  have h₃ : (X : ℝ[X]) * X ^ 2 = X ^ 3 := by ring
  have h₃' : (X : ℝ[X]) ^ 2 * X = X ^ 3 := by ring
  have h₄ : (X : ℝ[X]) ^ 2 * X ^ 2 = X ^ 4 := by ring
  fin_cases i <;> fin_cases j <;> norm_num [sampleHermite_two, sampleHermite_one,
    sampleHermite_zero, sub_mul, mul_sub, mul_comm (X : ℝ[X]) (C _),
    h₂, h₃, h₃', h₄, map_sub, gaussianIntegral_C_mul, hv]; ring

end EllipsoidFitting.Graph

end

/-! ## `gaussian_poly` -/

section

/-!
# Integrability of polynomial statistics of the Gaussian sample

Every polynomial statistic (`IsPolyFn`) is integrable under `gaussianSample d m`, since Gaussians
have moments of all orders. This discharges the integrability side condition of the trace method
(`trace_to_norm`) for the graph matrices (`graph/boundary_norm.lean`).

## Main statements

* `gaussianSample_eq_map_curry`: uncurrying identifies `gaussianSample d m` with `m d` i.i.d.
  real Gaussian coordinates.
* `IsPolyFn.integrable`: polynomial statistics are `gaussianSample d m`-integrable.
-/

open MeasureTheory ProbabilityTheory Matrix Polynomial
open scoped NNReal ENNReal

namespace EllipsoidFitting

variable {d m : ℕ}

/-- Uncurrying `(Fin m → Fin d → ℝ) ≃ (Fin m × Fin d → ℝ)` identifies `gaussianSample d m` with
the i.i.d. product of `m d` copies of `𝒩(0, 1/d)`. -/
theorem gaussianSample_eq_map_curry (d m : ℕ) :
    (Measure.pi fun _ : Fin m × Fin d => gaussianReal 0 (d : ℝ≥0)⁻¹).map
      (MeasurableEquiv.curry (Fin m) (Fin d) ℝ) = gaussianSample d m := by
  have := Measure.infinitePi_map_curry
    (fun (_ : Fin m) (_ : Fin d) => gaussianReal 0 (d : ℝ≥0)⁻¹)
  simp only [Measure.infinitePi_eq_pi] at this
  exact this

namespace IsPolyFn

/-- Real powers `x ↦ x ^ k` are integrable under every real Gaussian (`memLp_id_gaussianReal`). -/
private theorem integrable_pow_gaussianReal (μ : ℝ) (v : ℝ≥0) (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k) (gaussianReal μ v) := by
  have hk : MemLp id (k : ℝ≥0∞) (gaussianReal μ v) := by
    simpa using memLp_id_gaussianReal (μ := μ) (v := v) (k : ℝ≥0)
  refine hk.integrable_norm_pow'.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  simp [norm_pow]

/-- A polynomial in the coordinates is integrable under a product of identical probability
measures on `ℝ` having all moments: expand into monomials and use `Integrable.fintype_prod`. -/
private theorem integrable_eval_pi {ι : Type*} [Fintype ι] {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hν : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) ν)
    (P : MvPolynomial ι ℝ) :
    Integrable (fun x : ι → ℝ => MvPolynomial.eval x P) (Measure.pi fun _ : ι => ν) := by
  have heq : (fun x : ι → ℝ => MvPolynomial.eval x P) =
      fun x => ∑ s ∈ P.support, P.coeff s * ∏ i, x i ^ s i := by
    funext x
    exact MvPolynomial.eval_eq' x P
  rw [heq]
  refine integrable_finsetSum _ fun s _ => ?_
  exact (Integrable.fintype_prod (f := fun i (y : ℝ) => y ^ s i) (μ := fun _ : ι => ν)
    fun i => hν (s i)).const_mul _

/-- **Polynomial statistics are integrable** under `gaussianSample d m`: monomials are products
of powers of independent Gaussian coordinates, and Gaussians have all moments
(`memLp_id_gaussianReal`).

Paper: Quantitative-sharpening note §7.3: trace order and norm transfer. -/
theorem integrable {f : (Fin m → Fin d → ℝ) → ℝ} (hf : IsPolyFn f) :
    Integrable f (gaussianSample d m) := by
  obtain ⟨P, hP⟩ := hf
  rw [← gaussianSample_eq_map_curry, integrable_map_equiv]
  have hcomp : f ∘ MeasurableEquiv.curry (Fin m) (Fin d) ℝ =
      fun x => MvPolynomial.eval x P := by
    funext x
    simp [hP]
  rw [hcomp]
  exact integrable_eval_pi (integrable_pow_gaussianReal 0 _) P

end IsPolyFn

end EllipsoidFitting

end

/-! ## `gaussian_expectation` -/

section

/-!
# Exact expectations of Gaussian polynomial statistics

The expectation of a multivariate polynomial is the finite sum of its coefficients times
the corresponding products of one-dimensional Gaussian moments. This is an exact identity;
the graph-counting and asymptotic estimates required by `OriginalGraphEstimates` remain
separate from this expansion.
-/

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators NNReal ENNReal

namespace EllipsoidFitting

variable {d m : ℕ}

/-- The centered Gaussian moments, evaluated by the exact two-step recurrence. -/
noncomputable def centeredGaussianMoment (variance : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | n + 2 => variance * (n + 1 : ℕ) * centeredGaussianMoment variance n

/-- Even centered Gaussian moments have the usual odd-factor product. -/
theorem centeredGaussianMoment_even (variance : ℝ) (n : ℕ) :
    centeredGaussianMoment variance (2 * n) =
      (∏ i ∈ Finset.range n, (2 * i + 1 : ℝ)) * variance ^ n := by
  induction n with
  | zero => simp [centeredGaussianMoment]
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 2 by omega, centeredGaussianMoment,
      ih, Finset.prod_range_succ, pow_succ]
    push_cast
    ring

/-- Every odd centered Gaussian moment vanishes. -/
theorem centeredGaussianMoment_odd (variance : ℝ) (n : ℕ) :
    centeredGaussianMoment variance (2 * n + 1) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega,
      centeredGaussianMoment, ih, mul_zero]

theorem centeredGaussianMoment_nonneg {variance : ℝ} (hvariance : 0 ≤ variance) (n : ℕ) :
    0 ≤ centeredGaussianMoment variance n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [centeredGaussianMoment]
  | one => simp [centeredGaussianMoment]
  | more n ih _ =>
    exact mul_nonneg (mul_nonneg hvariance (Nat.cast_nonneg _)) ih

private theorem centeredGaussianMGF_deriv (variance : ℝ) :
    deriv (fun t => Real.exp (variance * t ^ 2 / 2)) =
      fun t => variance * (t * Real.exp (variance * t ^ 2 / 2)) := by
  ext t
  rw [_root_.deriv_exp (by fun_prop)]
  simp only [deriv_div_const, differentiableAt_const, differentiableAt_fun_id, Nat.cast_ofNat,
    DifferentiableAt.fun_pow, deriv_fun_mul, deriv_const', zero_mul, deriv_fun_pow,
    Nat.add_one_sub_one, pow_one, deriv_id'', mul_one, zero_add]
  ring

/-- The exact recurrence for all scalar centered Gaussian moments. -/
theorem integral_gaussian_pow_add_two (variance : ℝ≥0) (n : ℕ) :
    (∫ x : ℝ, x ^ (n + 2) ∂gaussianReal 0 variance) =
      (variance : ℝ) * (n + 1 : ℕ) *
        ∫ x : ℝ, x ^ n ∂gaussianReal 0 variance := by
  have hm := iteratedDeriv_mgf_zero (X := fun x : ℝ => x)
    (μ := gaussianReal 0 variance) (by simp) (n + 2)
  have hn := iteratedDeriv_mgf_zero (X := fun x : ℝ => x)
    (μ := gaussianReal 0 variance) (by simp) n
  simp only [Pi.pow_apply] at hm hn
  rw [← hm, ← hn]
  simp only [mgf_fun_id_gaussianReal, zero_mul, zero_add]
  rw [show n + 2 = (n + 1) + 1 from rfl, iteratedDeriv_succ',
    centeredGaussianMGF_deriv, iteratedDeriv_const_mul_field,
    iteratedDeriv_fun_mul (by fun_prop) (by fun_prop)]
  rw [Finset.sum_eq_single 1]
  · simp [iteratedDeriv_fun_id_zero, Nat.choose_one_right, mul_assoc]
  · intro i _ hi
    simp [iteratedDeriv_fun_id_zero, hi]
  · intro h
    exact (h (Finset.mem_range.mpr (by omega))).elim

/-- Scalar Gaussian integration is computed by the explicit moment recurrence. -/
theorem integral_gaussian_pow_eq_moment (variance : ℝ≥0) (n : ℕ) :
    (∫ x : ℝ, x ^ n ∂gaussianReal 0 variance) =
      centeredGaussianMoment variance n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [centeredGaussianMoment]
  | one => simp [centeredGaussianMoment, integral_id_gaussianReal]
  | more n ih _ =>
    rw [centeredGaussianMoment, integral_gaussian_pow_add_two, ih]

/-- The independent-coordinate moment attached to a sample monomial. -/
noncomputable def gaussianMonomialMoment (d m : ℕ)
    (s : (Fin m × Fin d) →₀ ℕ) : ℝ :=
  ∏ i : Fin m × Fin d,
    centeredGaussianMoment ((d : ℝ≥0)⁻¹ : ℝ) (s i)

theorem gaussianMonomialMoment_nonneg (s : (Fin m × Fin d) →₀ ℕ) :
    0 ≤ gaussianMonomialMoment d m s :=
  Finset.prod_nonneg fun _ _ => centeredGaussianMoment_nonneg (by positivity) _

/-- Any odd coordinate multiplicity makes the whole independent Gaussian monomial vanish. -/
theorem gaussianMonomialMoment_eq_zero_of_odd (s : (Fin m × Fin d) →₀ ℕ)
    (i : Fin m × Fin d) (n : ℕ) (hi : s i = 2 * n + 1) :
    gaussianMonomialMoment d m s = 0 := by
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [hi, centeredGaussianMoment_odd]

/-- Exact coefficient formula for the expectation of a sample polynomial. -/
noncomputable def gaussianPolynomialExpectation (d m : ℕ)
    (P : MvPolynomial (Fin m × Fin d) ℝ) : ℝ :=
  ∑ s ∈ P.support, P.coeff s * gaussianMonomialMoment d m s

/-- The finite absolute coefficient sum gives an unconditional exact moment upper bound. -/
theorem abs_gaussianPolynomialExpectation_le
    (P : MvPolynomial (Fin m × Fin d) ℝ) :
    |gaussianPolynomialExpectation d m P| ≤
      ∑ s ∈ P.support, |P.coeff s| * gaussianMonomialMoment d m s := by
  classical
  unfold gaussianPolynomialExpectation
  calc
    _ ≤ ∑ s ∈ P.support, |P.coeff s * gaussianMonomialMoment d m s| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      rw [abs_mul, abs_of_nonneg (gaussianMonomialMoment_nonneg s)]

/-- Independence factors the expectation of every sample monomial. -/
theorem integral_sample_monomial (s : (Fin m × Fin d) →₀ ℕ) :
    (∫ v : Fin m → Fin d → ℝ,
      ∏ i : Fin m × Fin d, v i.1 i.2 ^ s i ∂gaussianSample d m) =
      gaussianMonomialMoment d m s := by
  rw [← gaussianSample_eq_map_curry, integral_map_equiv]
  simpa only [gaussianMonomialMoment, MeasurableEquiv.curry_apply,
    Prod.mk.eta, NNReal.coe_inv, integral_gaussian_pow_eq_moment] using
    (integral_fintype_prod_eq_prod
      (μ := fun _ : Fin m × Fin d => gaussianReal 0 (d : ℝ≥0)⁻¹)
      (fun i (x : ℝ) => x ^ s i))

/-- The integral of a sample polynomial is its coefficient moment expansion. -/
theorem integral_sample_polynomial (P : MvPolynomial (Fin m × Fin d) ℝ) :
    (∫ v : Fin m → Fin d → ℝ,
      MvPolynomial.eval (fun i : Fin m × Fin d => v i.1 i.2) P
        ∂gaussianSample d m) = gaussianPolynomialExpectation d m P := by
  classical
  simp_rw [MvPolynomial.eval_eq']
  rw [integral_finsetSum]
  · simp only [gaussianPolynomialExpectation, integral_const_mul,
      integral_sample_monomial]
  · intro s _
    apply IsPolyFn.integrable
    apply IsPolyFn.smul
    apply IsPolyFn.prod
    intro i _
    exact (IsPolyFn.coord i.1 i.2).pow (s i)

namespace IsPolyFn

/-- A chosen representing polynomial computes the exact expectation of a polynomial statistic. -/
theorem integral_eq_of_polynomial {f : (Fin m → Fin d → ℝ) → ℝ}
    (P : MvPolynomial (Fin m × Fin d) ℝ)
    (hP : ∀ v, f v = MvPolynomial.eval
      (fun i : Fin m × Fin d => v i.1 i.2) P) :
    (∫ v, f v ∂gaussianSample d m) = gaussianPolynomialExpectation d m P := by
  simp_rw [hP]
  exact integral_sample_polynomial P

/-- Every polynomial statistic has a finite exact Gaussian coefficient expansion. -/
theorem exists_integral_eq {f : (Fin m → Fin d → ℝ) → ℝ} (hf : IsPolyFn f) :
    ∃ P : MvPolynomial (Fin m × Fin d) ℝ,
      (∀ v, f v = MvPolynomial.eval
        (fun i : Fin m × Fin d => v i.1 i.2) P) ∧
      (∫ v, f v ∂gaussianSample d m) = gaussianPolynomialExpectation d m P := by
  obtain ⟨P, hP⟩ := hf
  exact ⟨P, hP, integral_eq_of_polynomial P hP⟩

end IsPolyFn

namespace Graph.BipartiteShape

/-- The concrete polynomial matrix of an injectively labeled Hermite graph. -/
noncomputable def matrixPolynomial (τ : BipartiteShape) (d m : ℕ) :
    Matrix (Fin d) (Fin d) (MvPolynomial (Fin m × Fin d) ℝ) := by
  classical
  exact fun i j => ∑ s : Fin τ.squares ↪ Fin m, ∑ c : Fin τ.circles ↪ Fin d,
    if c τ.left = i ∧ c τ.right = j then
      ∏ a, ∏ b, (sampleHermite d (τ.index a b)).eval₂ MvPolynomial.C
        (MvPolynomial.X (s a, c b))
    else 0

/-- Evaluating the concrete graph polynomial recovers the graph matrix entry. -/
theorem matrixPolynomial_eval (τ : BipartiteShape) (v : Fin m → Fin d → ℝ)
    (i j : Fin d) :
    MvPolynomial.eval (fun p : Fin m × Fin d => v p.1 p.2)
      (τ.matrixPolynomial d m i j) = τ.matrix v i j := by
  classical
  simp only [matrixPolynomial, matrix, map_sum]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro c _
  split_ifs with h
  · simp only [map_prod, labelingWeight]
    apply Finset.prod_congr rfl
    intro a _
    apply Finset.prod_congr rfl
    intro b _
    rw [Polynomial.hom_eval₂]
    simp [MvPolynomial.eval]
  · simp only [map_zero]

end Graph.BipartiteShape

namespace Graph.ProperRecursion

open Quantitative

/-- The explicit sample-polynomial matrix associated to a finite derivation expansion. -/
noncomputable def evaluatePolynomial (d m : ℕ) (f : DerivationTree →₀ ℝ) :
    Matrix (Fin d) (Fin d) (MvPolynomial (Fin m × Fin d) ℝ) :=
  Finsupp.linearCombination ℝ
    (fun t => (Cactus.encode t).toShape.matrixPolynomial d m) f

theorem evaluatePolynomial_eval (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) (i j : Fin d) :
    MvPolynomial.eval (fun p : Fin m × Fin d => v p.1 p.2)
      (evaluatePolynomial d m f i j) = evaluate v f i j := by
  classical
  simp only [evaluatePolynomial, evaluate, Finsupp.linearCombination_apply,
    Finsupp.sum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum,
    MvPolynomial.smul_eval, BipartiteShape.matrixPolynomial_eval]

/-- Matrix powers commute with evaluation of their polynomial entries. -/
theorem evaluatePolynomial_pow_eval (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) (k : ℕ) (i j : Fin d) :
    MvPolynomial.eval (fun p : Fin m × Fin d => v p.1 p.2)
      ((evaluatePolynomial d m f ^ k) i j) = (evaluate v f ^ k) i j := by
  induction k generalizing i j with
  | zero =>
    by_cases hij : i = j <;> simp [pow_zero, hij]
  | succ k ih =>
    simp only [pow_succ, Matrix.mul_apply, map_sum, map_mul, ih,
      evaluatePolynomial_eval]

/-- The explicit polynomial whose expectation is the `k`th graph trace moment. -/
noncomputable def traceMomentPolynomial (d m : ℕ)
    (f : DerivationTree →₀ ℝ) (k : ℕ) : MvPolynomial (Fin m × Fin d) ℝ :=
  (evaluatePolynomial d m f ^ k).trace

theorem traceMomentPolynomial_eval (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) (k : ℕ) :
    MvPolynomial.eval (fun p : Fin m × Fin d => v p.1 p.2)
      (traceMomentPolynomial d m f k) = (evaluate v f ^ k).trace := by
  simp only [traceMomentPolynomial, Matrix.trace, Matrix.diag, map_sum,
    evaluatePolynomial_pow_eval]

/-- Exact graph trace moments, expressed directly through the concrete polynomial coefficients. -/
theorem integral_evaluate_trace_pow (f : DerivationTree →₀ ℝ) (k : ℕ) :
    (∫ v, (evaluate v f ^ k).trace ∂gaussianSample d m) =
      gaussianPolynomialExpectation d m (traceMomentPolynomial d m f k) := by
  simpa only [traceMomentPolynomial_eval] using
    (integral_sample_polynomial (traceMomentPolynomial d m f k))

/-- All trace moments of a finite graph expansion have exact finite coefficient formulas. -/
theorem evaluate_trace_moment_expansion (f : DerivationTree →₀ ℝ) (k : ℕ) :
    ∃ P : MvPolynomial (Fin m × Fin d) ℝ,
      (∀ v, (evaluate v f ^ k).trace = MvPolynomial.eval
        (fun i : Fin m × Fin d => v i.1 i.2) P) ∧
      (∫ v, (evaluate v f ^ k).trace ∂gaussianSample d m) =
        gaussianPolynomialExpectation d m P := by
  refine ⟨traceMomentPolynomial d m f k, ?_, integral_evaluate_trace_pow f k⟩
  intro v
  exact (traceMomentPolynomial_eval f v k).symm

end Graph.ProperRecursion

end EllipsoidFitting

end
