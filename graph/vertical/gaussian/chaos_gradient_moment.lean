import graph.vertical.gaussian.gradient_moment
import graph.vertical.gaussian.pair_polynomial_integrability
import graph.vertical.gaussian.linear_hilbert_moment

/-!
# Chaos gradient moment

This module collects the following parts, each in its own section:

- `smoothing_parameters`
- `creation_hilbert_moment`
- `gradient_constant`
- `chaos_gradient_moment`
-/

/-! ## `smoothing_parameters` -/

section

open scoped Classical

namespace EllipsoidFitting.Graph.GaussianPolynomialEnergy

noncomputable def smoothingNoise (D : ℕ) : ℝ :=
  Real.sqrt (1 / (2 * (D + 1 : ℝ)))

noncomputable def smoothingScale (D : ℕ) : ℝ :=
  Real.sqrt (1 - 1 / (2 * (D + 1 : ℝ)))

theorem smoothing_variance_bounds (D : ℕ) :
    0 < 1 / (2 * (D + 1 : ℝ)) ∧ 1 / (2 * (D + 1 : ℝ)) ≤ 1 / 2 := by
  constructor
  · positivity
  · apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (D + 1 : ℝ))
      (by norm_num : (0 : ℝ) < 2)).mpr
    nlinarith [Nat.cast_nonneg (α := ℝ) D]

theorem smoothingNoise_sq (D : ℕ) :
    smoothingNoise D ^ 2 = 1 / (2 * (D + 1 : ℝ)) :=
  Real.sq_sqrt (smoothing_variance_bounds D).1.le

theorem smoothingScale_sq (D : ℕ) :
    smoothingScale D ^ 2 = 1 - 1 / (2 * (D + 1 : ℝ)) := by
  apply Real.sq_sqrt
  linarith [(smoothing_variance_bounds D).2]

theorem smoothing_rotation (D : ℕ) :
    smoothingScale D ^ 2 + smoothingNoise D ^ 2 = 1 := by
  rw [smoothingNoise_sq, smoothingScale_sq]
  ring

/-- A small rotation depending on the chaos degree has a polynomial cost.
Bernoulli's inequality controls its Mehler eigenvalue uniformly in degree. -/
theorem smoothing_factor_lower (D k : ℕ) (hk : k ≤ D) :
    1 ≤ 4 * (D + 1 : ℝ) *
      (smoothingNoise D ^ 2 * (smoothingScale D ^ k) ^ 2) := by
  let v : ℝ := 1 / (2 * (D + 1 : ℝ))
  have hv : 0 < v := (smoothing_variance_bounds D).1
  have hvhalf : v ≤ 1 / 2 := (smoothing_variance_bounds D).2
  have hcancel : 2 * (D + 1 : ℝ) * v = 1 := by
    dsimp [v]
    field_simp
  have hDv : (D : ℝ) * v ≤ 1 / 2 := by nlinarith
  have hkv : (k : ℝ) * v ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hv.le).trans hDv
  have hbern := one_add_mul_le_pow (a := -v) (by linarith : (-2 : ℝ) ≤ -v) k
  have hpow : (1 / 2 : ℝ) ≤ (1 - v) ^ k := by
    simpa only [sub_eq_add_neg] using (by linarith : (1 / 2 : ℝ) ≤ (1 + -v) ^ k)
  have hpow' : (smoothingScale D ^ k) ^ 2 = (1 - v) ^ k := by
    calc
      _ = (smoothingScale D ^ 2) ^ k := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ = _ := by rw [smoothingScale_sq]
  rw [smoothingNoise_sq, hpow']
  change 1 ≤ 4 * (D + 1 : ℝ) * (v * (1 - v) ^ k)
  nlinarith [mul_le_mul_of_nonneg_left hpow hv.le]

end EllipsoidFitting.Graph.GaussianPolynomialEnergy

end

/-! ## `creation_hilbert_moment` -/

section

open Polynomial MeasureTheory ProbabilityTheory
open scoped BigOperators Classical NNReal

namespace EllipsoidFitting.Graph.GaussianCreationMoment
open GaussianMehler GaussianPolynomialEnergy

variable {σ A : Type*} [Fintype σ] [Fintype A]

noncomputable def divergencePolynomial (d : ℕ) (H : σ → A → MvPolynomial σ ℝ) (a : A) :
    MvPolynomial σ ℝ := ∑ i : σ, creationOperator d i (H i a)

noncomputable def divergenceEnergyPolynomial (d : ℕ) (H : σ → A → MvPolynomial σ ℝ) :
    MvPolynomial σ ℝ := ∑ a : A, divergencePolynomial d H a ^ 2

@[simp] theorem eval_divergenceEnergyPolynomial (d : ℕ)
    (H : σ → A → MvPolynomial σ ℝ) (x : σ → ℝ) :
    MvPolynomial.eval x (divergenceEnergyPolynomial d H) =
      ∑ a : A, MvPolynomial.eval x (divergencePolynomial d H a) ^ 2 := by
  simp only [divergenceEnergyPolynomial, map_sum, map_pow]

/-- Jensen is applied simultaneously to every actual output coordinate;
its constant does not contain the output dimension. -/
theorem divergence_pointwise_moment_le (d D : ℕ)
    (H : σ → A → MvPolynomial σ ℝ) (hH : ∀ i a, H i a ∈ chaosSubmodule d D)
    (q : ℕ) (x : σ → ℝ) (t s : ℝ) (ht : t ^ 2 + s ^ 2 = 1) :
    ((s * t ^ D) ^ 2) ^ q * MvPolynomial.eval x (divergenceEnergyPolynomial d H) ^ q ≤
      ∫ y, (∑ a : A, rotatedKernel H t s x y a ^ 2) ^ q
        ∂GaussianLinearHilbertMoment.iidGaussian σ (d : NNReal)⁻¹ := by
  have hi (a : A) : Integrable (fun y => rotatedKernel H t s x y a)
      (GaussianLinearHilbertMoment.iidGaussian σ (d : NNReal)⁻¹) := by
    simpa only [eval_rotatedColumnPolynomial] using
      EllipsoidFitting.Graph.GaussianLinearHilbertMoment.integrable_iid_polynomial_eval (d : NNReal)⁻¹ (rotatedColumnPolynomial H t s x a)
  have hsq (a : A) : Integrable (fun y => rotatedKernel H t s x y a ^ 2)
      (GaussianLinearHilbertMoment.iidGaussian σ (d : NNReal)⁻¹) := by
    have heq : (fun y : σ → ℝ => MvPolynomial.eval y (rotatedColumnPolynomial H t s x a ^ 2)) =
        (fun y => rotatedKernel H t s x y a ^ 2) := by
      funext y
      rw [MvPolynomial.eval_pow, eval_rotatedColumnPolynomial]
    rw [← heq]
    exact EllipsoidFitting.Graph.GaussianLinearHilbertMoment.integrable_iid_polynomial_eval (d : NNReal)⁻¹ (rotatedColumnPolynomial H t s x a ^ 2)
  have hp : Integrable (fun y => (∑ a : A, rotatedKernel H t s x y a ^ 2) ^ q)
      (GaussianLinearHilbertMoment.iidGaussian σ (d : NNReal)⁻¹) := by
    have heq : (fun y : σ → ℝ => MvPolynomial.eval y
        ((∑ a : A, rotatedColumnPolynomial H t s x a ^ 2) ^ q)) =
        (fun y => (∑ a : A, rotatedKernel H t s x y a ^ 2) ^ q) := by
      funext y
      rw [MvPolynomial.eval_pow, map_sum]
      simp only [MvPolynomial.eval_pow, eval_rotatedColumnPolynomial]
    rw [← heq]
    exact EllipsoidFitting.Graph.GaussianLinearHilbertMoment.integrable_iid_polynomial_eval (d : NNReal)⁻¹
      ((∑ a : A, rotatedColumnPolynomial H t s x a ^ 2) ^ q)
  have hj := MPInsertion.GaussianIBP.finite_integral_energy_pow_le
    (fun a y => rotatedKernel H t s x y a) q hi hsq hp
  have hfirst (a : A) :
      (∫ y, rotatedKernel H t s x y a ∂GaussianLinearHilbertMoment.iidGaussian σ (d : NNReal)⁻¹) =
      s * t ^ D * MvPolynomial.eval x (divergencePolynomial d H a) :=
    integral_sum_rotated_coordinate_chaos d D (fun i => H i a) (fun i => hH i a) x t s ht
  simp_rw [hfirst, mul_pow, ← Finset.mul_sum] at hj
  simpa only [eval_divergenceEnergyPolynomial, mul_pow] using hj

/-- The exact two-copy rotation leaves a single independent Gaussian linear
form after Jensen; all source derivatives remain in the creation operator. -/
theorem divergence_rotated_moment_le (d D : ℕ)
    (H : σ → A → MvPolynomial σ ℝ) (hH : ∀ i a, H i a ∈ chaosSubmodule d D)
    (q : ℕ) (t s : ℝ) (ht : t ^ 2 + s ^ 2 = 1) :
    ((s * t ^ D) ^ 2) ^ q *
      (∫ x, MvPolynomial.eval x (divergenceEnergyPolynomial d H) ^ q
        ∂GaussianLinearHilbertMoment.iidGaussian σ (d : NNReal)⁻¹) ≤
      ((2 * (q : ℝ)) ^ q * ((d : ℝ)⁻¹) ^ q) *
        ∫ x, MvPolynomial.eval x (fieldEnergyPolynomial H) ^ q
          ∂GaussianLinearHilbertMoment.iidGaussian σ (d : NNReal)⁻¹ := by
  have hi := integrable_rotatedKernel_energy_pow (d : NNReal)⁻¹ H q t s ht
  have hraw := integral_mono_of_nonneg
    (Filter.Eventually.of_forall (fun x => mul_nonneg
      (pow_nonneg (sq_nonneg (s * t ^ D)) q)
      (pow_nonneg (by rw [eval_divergenceEnergyPolynomial]; positivity) q)))
    hi.integral_prod_left
    (Filter.Eventually.of_forall (fun x => divergence_pointwise_moment_le d D H hH q x t s ht))
  rw [integral_const_mul] at hraw
  apply hraw.trans
  rw [integral_rotatedKernel_energy_pow (d : NNReal)⁻¹ H q t s ht]
  simpa only [NNReal.coe_inv, NNReal.coe_natCast] using
    integral_linearKernel_energy_pow_le (d : NNReal)⁻¹ H q

/-- Dimension-free Hilbert creation/divergence moment on the original
variance-1/d coordinate law. Its chaos-degree cost is polynomial. -/
theorem integral_divergenceEnergy_pow_le (d D : ℕ)
    (H : σ → A → MvPolynomial σ ℝ) (hH : ∀ i a, H i a ∈ chaosSubmodule d D)
    (q : ℕ) :
    (∫ x, MvPolynomial.eval x (divergenceEnergyPolynomial d H) ^ q
      ∂GaussianLinearHilbertMoment.iidGaussian σ (d : NNReal)⁻¹) ≤
      (8 * (q : ℝ) * (D + 1 : ℝ) / d) ^ q *
        ∫ x, MvPolynomial.eval x (fieldEnergyPolynomial H) ^ q
          ∂GaussianLinearHilbertMoment.iidGaussian σ (d : NNReal)⁻¹ := by
  by_cases hq : q = 0
  · subst q
    simp
  let t := smoothingScale D
  let s := smoothingNoise D
  let B : ℝ := 4 * (D + 1 : ℝ)
  let c : ℝ := (s * t ^ D) ^ 2
  let E : ℝ := ∫ x, MvPolynomial.eval x (divergenceEnergyPolynomial d H) ^ q
    ∂GaussianLinearHilbertMoment.iidGaussian σ (d : NNReal)⁻¹
  let F : ℝ := ∫ x, MvPolynomial.eval x (fieldEnergyPolynomial H) ^ q
    ∂GaussianLinearHilbertMoment.iidGaussian σ (d : NNReal)⁻¹
  change E ≤ (8 * (q : ℝ) * (D + 1 : ℝ) / d) ^ q * F
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hfactor : 1 ≤ B * c := by
    simpa only [B, c, mul_pow] using smoothing_factor_lower D D le_rfl
  have hraw := divergence_rotated_moment_le d D H hH q t s (smoothing_rotation D)
  change c ^ q * E ≤ ((2 * (q : ℝ)) ^ q * ((d : ℝ)⁻¹) ^ q) * F at hraw
  have he : 0 ≤ E :=
    integral_nonneg (fun x => pow_nonneg (by rw [eval_divergenceEnergyPolynomial]; positivity) q)
  have hcoef : B * (2 * (q : ℝ)) * (d : ℝ)⁻¹ = 8 * (q : ℝ) * (D + 1 : ℝ) / d := by
    dsimp [B]
    rw [div_eq_mul_inv]
    ring
  calc
    E ≤ (B * c) ^ q * E := le_mul_of_one_le_left he (one_le_pow₀ hfactor)
    _ = B ^ q * (c ^ q * E) := by rw [mul_pow]; ring
    _ ≤ B ^ q * (((2 * (q : ℝ)) ^ q * ((d : ℝ)⁻¹) ^ q) * F) :=
      mul_le_mul_of_nonneg_left hraw (pow_nonneg hB q)
    _ = (B * (2 * (q : ℝ)) * (d : ℝ)⁻¹) ^ q * F := by simp only [mul_pow, mul_assoc]
    _ = _ := by rw [hcoef]

/-- The same bound for actual curried iid samples and the original sample
polynomials; no surrogate source or conditional independence is assumed. -/
theorem divergence_chaos_moment_le {d m : ℕ}
    (D : ℕ) (H : (Fin m × Fin d) → A → SamplePoly d m)
    (hH : ∀ i a, H i a ∈ chaosSubmodule d D) (q : ℕ) :
    expectation d m (divergenceEnergyPolynomial d H ^ q) ≤
      (8 * (q : ℝ) * (D + 1 : ℝ) / d) ^ q * expectation d m (fieldEnergyPolynomial H ^ q) := by
  simp only [expectation, LinearMap.coe_mk, AddHom.coe_mk, map_pow]
  rw [integral_sample_eq_flat d m (fun x => MvPolynomial.eval x (divergenceEnergyPolynomial d H) ^ q),
    integral_sample_eq_flat d m (fun x => MvPolynomial.eval x (fieldEnergyPolynomial H) ^ q)]
  exact integral_divergenceEnergy_pow_le d D H hH q

end EllipsoidFitting.Graph.GaussianCreationMoment

end

/-! ## `gradient_constant` -/

section

open Polynomial MeasureTheory
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.GaussianPolynomialEnergy

/-- Full Hilbert-valued gradient high moments, with polynomial chaos-degree
cost and the original 1/d Gaussian normalization. -/
theorem gradient_moment_le_at_smoothing {d m : ℕ} {A : Type*} [Fintype A]
    (hd : 0 < d) (D : ℕ) (P : A → SamplePoly d m)
    (q : ℕ)
    (hfirst : ∀x : Fin m → Fin d → ℝ, ∀a (i : Fin m × Fin d),
      expectation d m (MvPolynomial.X i *
        affineSamplePolynomial (smoothingScale D) (smoothingNoise D) x (P a)) =
      (d : ℝ)⁻¹ * smoothingNoise D * smoothingScale D ^ (D - 1) *
        MvPolynomial.eval (fun j => x j.1 j.2) (MvPolynomial.pderiv i (P a))) :
    expectation d m ((gradientEnergyPolynomial P) ^ q) ≤
      (4 * (d : ℝ) * (D + 1 : ℝ)) ^ q *
        expectation d m ((hilbertEnergyPolynomial P) ^ q) := by
  let t := smoothingScale D
  let s := smoothingNoise D
  let K : ℝ := 4 * (d : ℝ) * (D + 1 : ℝ)
  let c : ℝ := ((d : ℝ)⁻¹ * s * t ^ (D - 1)) ^ 2
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hν : 0 < (d : ℝ)⁻¹ := inv_pos.mpr hdR
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hraw := gradient_energy_moment_le_of_first_moment P t s
    (smoothing_rotation D) (D - 1) q
    hfirst
  change c ^ q * expectation d m ((gradientEnergyPolynomial P) ^ q) ≤
    ((d : ℝ)⁻¹) ^ q * expectation d m ((hilbertEnergyPolynomial P) ^ q) at hraw
  have hfactor : (d : ℝ)⁻¹ ≤ K * c := by
    have hh := mul_le_mul_of_nonneg_left
      (smoothing_factor_lower D (D - 1) (Nat.sub_le D 1)) hν.le
    calc
      _ ≤ (d : ℝ)⁻¹ * (4 * (D + 1 : ℝ) *
          (s ^ 2 * (t ^ (D - 1)) ^ 2)) := by simpa only [mul_one] using hh
      _ = K * c := by
        dsimp [K, c]
        field_simp
  have henergy : 0 ≤ expectation d m ((gradientEnergyPolynomial P) ^ q) :=
    expectation_nonneg _ (fun _ => by
      simp only [gradientEnergyPolynomial, map_pow, map_sum]
      positivity)
  have h := calc
    ((d : ℝ)⁻¹) ^ q * expectation d m ((gradientEnergyPolynomial P) ^ q) ≤
        (K * c) ^ q * expectation d m ((gradientEnergyPolynomial P) ^ q) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hν.le hfactor q) henergy
    _ = K ^ q * (c ^ q * expectation d m ((gradientEnergyPolynomial P) ^ q)) := by
      rw [mul_pow]
      ring
    _ ≤ K ^ q * (((d : ℝ)⁻¹) ^ q *
        expectation d m ((hilbertEnergyPolynomial P) ^ q)) :=
      mul_le_mul_of_nonneg_left hraw (pow_nonneg hK q)
    _ = ((d : ℝ)⁻¹) ^ q * (K ^ q *
        expectation d m ((hilbertEnergyPolynomial P) ^ q)) := by ring
  exact (mul_le_mul_iff_right₀ (pow_pos hν q)).mp h


end EllipsoidFitting.Graph.GaussianPolynomialEnergy

end

/-! ## `chaos_gradient_moment` -/

section

open Polynomial MeasureTheory
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.GaussianPolynomialEnergy
open GaussianMehler

theorem first_moment_affine_of_chaos {d m : ℕ} (D : ℕ) (P : SamplePoly d m)
    (hP : P ∈ chaosSubmodule d D) (x : Fin m → Fin d → ℝ)
    (i : Fin m × Fin d) (t s : ℝ) (ht : t ^ 2 + s ^ 2 = 1) :
    expectation d m (MvPolynomial.X i * affineSamplePolynomial t s x P) =
      (d : ℝ)⁻¹ * s * t ^ (D - 1) *
        MvPolynomial.eval (fun j => x j.1 j.2) (MvPolynomial.pderiv i P) := by
  simp only [expectation, LinearMap.coe_mk, AddHom.coe_mk, map_mul,
    MvPolynomial.eval_X, affineSamplePolynomial_eval]
  rw [integral_sample_eq_flat d m (fun y : Fin m × Fin d → ℝ =>
    y i * MvPolynomial.eval (fun j => t * x j.1 j.2 + s * y j) P)]
  exact integral_coordinate_chaos d D P hP (fun j => x j.1 j.2) i t s ht

/-- Full Hilbert-valued gradient high moments, with polynomial chaos-degree
cost and the original 1/d Gaussian normalization. -/
theorem gradient_chaos_moment_le {d m : ℕ} {A : Type*} [Fintype A]
    (hd : 0 < d) (D : ℕ) (P : A → SamplePoly d m)
    (hP : ∀a, P a ∈ chaosSubmodule d D) (q : ℕ) :
    expectation d m ((gradientEnergyPolynomial P) ^ q) ≤
      (4 * (d : ℝ) * (D + 1 : ℝ)) ^ q *
        expectation d m ((hilbertEnergyPolynomial P) ^ q) := by
  apply gradient_moment_le_at_smoothing hd D P q
  intro x a i
  exact first_moment_affine_of_chaos D (P a) (hP a) x i
    (smoothingScale D) (smoothingNoise D) (smoothing_rotation D)

end EllipsoidFitting.Graph.GaussianPolynomialEnergy

end
