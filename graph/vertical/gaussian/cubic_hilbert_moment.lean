import graph.vertical.gaussian.linear_hilbert_moment

/-!
# Cubic hilbert moment

This module collects the following parts, each in its own section:

- `product_linear_moment`
- `product_hilbert_moment`
- `conditional_cubic_moment`
- `cubic_hilbert_moment`
-/

/-! ## `product_linear_moment` -/

section

open MeasureTheory Polynomial ProbabilityTheory
open scoped BigOperators Classical ENNReal NNReal

namespace EllipsoidFitting.Graph.GaussianProductLinearMoment
open GaussianLinearHilbertMoment

theorem integral_linear_even_le {I : Type*} [Fintype I]
    (ν : ℝ≥0) (a : I → ℝ) (q : ℕ) :
    (∫x, (linearForm a x) ^ (2 * q) ∂iidGaussian I ν) ≤
      (2 * (q : ℝ)) ^ q * (ν : ℝ) ^ q * (∑i, a i ^ 2) ^ q := by
  simpa only [pow_abs_two_mul, mul_pow] using integral_iid_linear_even_le ν a q

theorem product_linear_even_moment_le {I : Type*} [Fintype I]
    (ν : ℝ≥0) (a b : I → ℝ) (q : ℕ) :
    (∫x, (linearForm a x * linearForm b x) ^ (2 * q) ∂iidGaussian I ν) ≤
      (4 * (q : ℝ)) ^ (2 * q) * (ν : ℝ) ^ (2 * q) *
        ((∑i, a i ^ 2) * (∑i, b i ^ 2)) ^ q := by
  let f : (I → ℝ) → ℝ := fun x => (linearForm a x) ^ (2 * q)
  let g : (I → ℝ) → ℝ := fun x => (linearForm b x) ^ (2 * q)
  have hf : MemLp f (ENNReal.ofReal 2) (iidGaussian I ν) := by
    simpa only [f, map_pow, eval_linearPoly, ENNReal.ofReal_ofNat, Nat.cast_ofNat] using
      memLp_iid_polynomial_eval_nat ν ((linearPoly a) ^ (2 * q)) 2
  have hg : MemLp g (ENNReal.ofReal 2) (iidGaussian I ν) := by
    simpa only [g, map_pow, eval_linearPoly, ENNReal.ofReal_ofNat, Nat.cast_ofNat] using
      memLp_iid_polynomial_eval_nat ν ((linearPoly b) ^ (2 * q)) 2
  have hfg := integral_mul_le_Lp_mul_Lq_of_nonneg
    (by norm_num [Real.holderConjugate_iff] : (2 : ℝ).HolderConjugate 2)
    (Filter.Eventually.of_forall (fun x => by
      dsimp [f]; rw [pow_mul]; exact pow_nonneg (sq_nonneg _) q))
    (Filter.Eventually.of_forall (fun x => by
      dsimp [g]; rw [pow_mul]; exact pow_nonneg (sq_nonneg _) q)) hf hg
  have hroot (c : I → ℝ) :
      (∫x, (linearForm c x) ^ (4 * q) ∂iidGaussian I ν) ^ (1 / 2 : ℝ) ≤
        (4 * (q : ℝ)) ^ q * (ν : ℝ) ^ q * (∑i, c i ^ 2) ^ q := by
    have hm := integral_linear_even_le ν c (2 * q)
    have he : (2 * (2 * q : ℕ)) = 4 * q := by omega
    rw [he] at hm
    push_cast at hm
    have hn : 0 ≤ ∫x, (linearForm c x) ^ (4 * q) ∂iidGaussian I ν :=
      integral_nonneg (fun _ => by rw [pow_mul]; positivity)
    have hr := Real.rpow_le_rpow hn hm (by norm_num : (0 : ℝ) ≤ 1 / 2)
    calc
      _ ≤ ((4 * (q : ℝ)) ^ (2 * q) * (ν : ℝ) ^ (2 * q) *
          (∑i, c i ^ 2) ^ (2 * q)) ^ (1 / 2 : ℝ) := by
        convert hr using 1
        rw [show 2 * (2 * (q : ℝ)) = 4 * (q : ℝ) by ring]
      _ = _ := by
        have hp (x : ℝ) : x ^ (2 * q) = (x ^ q) ^ 2 := by
          rw [Nat.mul_comm 2 q, pow_mul]
        rw [show (4 * (q : ℝ)) ^ (2 * q) * (ν : ℝ) ^ (2 * q) *
            (∑i, c i ^ 2) ^ (2 * q) =
            ((4 * (q : ℝ)) ^ q * (ν : ℝ) ^ q * (∑i, c i ^ 2) ^ q) ^ 2 by
          simp only [hp, mul_pow]]
        rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
  have hroota := hroot a
  have hrootb := hroot b
  have hle := mul_le_mul hroota hrootb (Real.rpow_nonneg
    (integral_nonneg (fun _ => by rw [pow_mul]; positivity)) _) (by positivity)
  have heval : (∫x, f x * g x ∂iidGaussian I ν) =
      ∫x, (linearForm a x * linearForm b x) ^ (2 * q) ∂iidGaussian I ν := by
    apply integral_congr_ae
    filter_upwards [] with x
    simp only [f, g, mul_pow]
  rw [heval] at hfg
  have hf2 : (∫x, f x ^ (2 : ℝ) ∂iidGaussian I ν) =
      ∫x, (linearForm a x) ^ (4 * q) ∂iidGaussian I ν := by
    simp only [f, Real.rpow_two, ← pow_mul, show 2 * q * 2 = 4 * q by omega]
  have hg2 : (∫x, g x ^ (2 : ℝ) ∂iidGaussian I ν) =
      ∫x, (linearForm b x) ^ (4 * q) ∂iidGaussian I ν := by
    simp only [g, Real.rpow_two, ← pow_mul, show 2 * q * 2 = 4 * q by omega]
  rw [hf2, hg2] at hfg
  apply hfg.trans (hle.trans_eq _)
  simp only [mul_pow, show 2 * q = q + q by omega, pow_add]
  ring

end EllipsoidFitting.Graph.GaussianProductLinearMoment

end

/-! ## `product_hilbert_moment` -/

section

open MeasureTheory Polynomial ProbabilityTheory
open scoped BigOperators Classical ENNReal NNReal

namespace EllipsoidFitting.Graph.GaussianProductLinearMoment
open GaussianLinearHilbertMoment

def productCoefficientEnergy {I A : Type*} [Fintype I] [Fintype A]
    (a b : A → I → ℝ) : ℝ := ∑j, (∑i, a j i ^ 2) * (∑i, b j i ^ 2)

def productHilbertEnergy {I A : Type*} [Fintype I] [Fintype A]
    (a b : A → I → ℝ) (x : I → ℝ) : ℝ :=
  ∑j, (linearForm (a j) x * linearForm (b j) x) ^ 2

noncomputable def productEnergyPoly {I A : Type*} [Fintype I] [Fintype A]
    (a b : A → I → ℝ) : MvPolynomial I ℝ :=
  ∑j, (linearPoly (a j) * linearPoly (b j)) ^ 2

theorem eval_productEnergyPoly {I A : Type*} [Fintype I] [Fintype A]
    (a b : A → I → ℝ) (x : I → ℝ) :
    MvPolynomial.eval x (productEnergyPoly a b) = productHilbertEnergy a b x := by
  simp only [productEnergyPoly, productHilbertEnergy, map_sum, map_pow,
    map_mul, eval_linearPoly]

theorem product_square_memLp {I : Type*} [Fintype I]
    (ν : ℝ≥0) (a b : I → ℝ) (q : ℕ) :
    MemLp (fun x => (linearForm a x * linearForm b x) ^ 2)
      (q : ℝ≥0∞) (iidGaussian I ν) := by
  have he : (fun x : I → ℝ => MvPolynomial.eval x ((linearPoly a * linearPoly b) ^ 2)) =
      (fun x => (linearForm a x * linearForm b x) ^ 2) := by
    funext x
    rw [MvPolynomial.eval_pow, MvPolynomial.eval_mul, eval_linearPoly, eval_linearPoly]
  rw [← he]
  exact memLp_iid_polynomial_eval_nat ν ((linearPoly a * linearPoly b) ^ 2) q

theorem lpNorm_product_square_le {I : Type*} [Fintype I]
    (ν : ℝ≥0) (a b : I → ℝ) (q : ℕ) (hq : 0 < q) :
    lpNorm (fun x => (linearForm a x * linearForm b x) ^ 2)
      (q : ℝ≥0∞) (iidGaussian I ν) ≤
      (4 * (q : ℝ)) ^ 2 * (ν : ℝ) ^ 2 * (∑i, a i ^ 2) * (∑i, b i ^ 2) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by exact_mod_cast hq.ne') (by simp)
    (product_square_memLp ν a b q).aestronglyMeasurable, ENNReal.toReal_natCast]
  have he : (∫x : I → ℝ, ‖(linearForm a x * linearForm b x) ^ 2‖ ^ (q : ℝ)
      ∂iidGaussian I ν) =
      ∫x, (linearForm a x * linearForm b x) ^ (2 * q) ∂iidGaussian I ν := by
    apply integral_congr_ae
    filter_upwards [] with x
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.rpow_natCast, ← pow_mul]
  rw [he]
  have hm := product_linear_even_moment_le ν a b q
  have hn : 0 ≤ ∫x, (linearForm a x * linearForm b x) ^ (2 * q) ∂iidGaussian I ν :=
    integral_nonneg (fun _ => by rw [pow_mul]; positivity)
  calc
    _ ≤ (((4 * (q : ℝ)) ^ 2 * (ν : ℝ) ^ 2 * (∑i, a i ^ 2) *
          (∑i, b i ^ 2)) ^ q) ^ ((q : ℝ)⁻¹) := by
      apply Real.rpow_le_rpow hn _ (by positivity)
      convert hm using 1
      simp only [mul_pow, ← pow_mul]
      ring
    _ = _ := Real.pow_rpow_inv_natCast (by positivity) hq.ne'

theorem memLp_productHilbertEnergy_nat {I A : Type*} [Fintype I] [Fintype A]
    (ν : ℝ≥0) (a b : A → I → ℝ) (q : ℕ) :
    MemLp (productHilbertEnergy a b) (q : ℝ≥0∞) (iidGaussian I ν) := by
  simpa only [eval_productEnergyPoly] using
    memLp_iid_polynomial_eval_nat ν (productEnergyPoly a b) q

theorem integrable_productHilbertEnergy_pow {I A : Type*} [Fintype I] [Fintype A]
    (ν : ℝ≥0) (a b : A → I → ℝ) (q : ℕ) :
    Integrable (fun x => productHilbertEnergy a b x ^ q) (iidGaussian I ν) := by
  simpa only [map_pow, eval_productEnergyPoly] using
    integrable_iid_polynomial_eval ν (productEnergyPoly a b ^ q)

/-- Products of correlated Gaussian linear forms have a dimension-free
Hilbert moment. Every output energy is charged before the finite sum. -/
theorem integral_productHilbertEnergy_pow_le {I A : Type*} [Fintype I] [Fintype A]
    (ν : ℝ≥0) (a b : A → I → ℝ) (q : ℕ) :
    (∫x, productHilbertEnergy a b x ^ q ∂iidGaussian I ν) ≤
      ((4 * (q : ℝ)) ^ 2 * (ν : ℝ) ^ 2 * productCoefficientEnergy a b) ^ q := by
  by_cases hq0 : q = 0
  · subst q; simp
  have hq : 0 < q := Nat.pos_of_ne_zero hq0
  have hp (x : I → ℝ) : 0 ≤ productHilbertEnergy a b x :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hnorm : lpNorm (productHilbertEnergy a b) (q : ℝ≥0∞) (iidGaussian I ν) ≤
      (4 * (q : ℝ)) ^ 2 * (ν : ℝ) ^ 2 * productCoefficientEnergy a b := by
    have he : productHilbertEnergy a b =
        ∑j : A, (fun x => (linearForm (a j) x * linearForm (b j) x) ^ 2) := by
      funext x
      simp only [productHilbertEnergy, Finset.sum_apply]
    rw [he]
    refine (lpNorm_sum_le (fun j _ => product_square_memLp ν (a j) (b j) q)
      (by exact_mod_cast hq)).trans ?_
    calc
      _ ≤ ∑j : A, (4 * (q : ℝ)) ^ 2 * (ν : ℝ) ^ 2 *
          (∑i, a j i ^ 2) * (∑i, b j i ^ 2) :=
        Finset.sum_le_sum (fun j _ => lpNorm_product_square_le ν (a j) (b j) q hq)
      _ = _ := by
        unfold productCoefficientEnergy
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
  have he : (∫x : I → ℝ, ‖productHilbertEnergy a b x‖ ^
      ((q : ℝ≥0∞).toReal) ∂iidGaussian I ν) =
      ∫x, productHilbertEnergy a b x ^ q ∂iidGaussian I ν := by
    apply integral_congr_ae
    filter_upwards [] with x
    simp only [ENNReal.toReal_natCast, Real.rpow_natCast, Real.norm_of_nonneg (hp x)]
  rw [lpNorm_eq_integral_norm_rpow_toReal (by exact_mod_cast hq.ne') (by simp)
    (memLp_productHilbertEnergy_nat ν a b q).aestronglyMeasurable,
    he, ENNReal.toReal_natCast] at hnorm
  have hM : 0 ≤ ∫x, productHilbertEnergy a b x ^ q ∂iidGaussian I ν :=
    integral_nonneg (fun x => pow_nonneg (hp x) q)
  have h := pow_le_pow_left₀ (Real.rpow_nonneg hM _) hnorm q
  rw [Real.rpow_inv_natCast_pow hM hq.ne'] at h
  exact h

end EllipsoidFitting.Graph.GaussianProductLinearMoment

end

/-! ## `conditional_cubic_moment` -/

section

open MeasureTheory Polynomial ProbabilityTheory
open scoped BigOperators Classical ENNReal NNReal

namespace EllipsoidFitting.Graph.GaussianConditionalCubicMoment
open GaussianLinearHilbertMoment GaussianProductLinearMoment

def cubicForm {I : Type*} [Fintype I] (A : I → I → ℝ)
    (z x y : I → ℝ) : ℝ :=
  ∑i, x i * linearForm (fun j => A i j * z j) x * y i

theorem linearForm_single {I : Type*} [Fintype I] (i : I) (x : I → ℝ) :
    linearForm (Pi.single i (1 : ℝ)) x = x i := by
  simp [linearForm, Pi.single_apply]

theorem productEnergy_coordinate_left {I : Type*} [Fintype I]
    (A : I → I → ℝ) (z x : I → ℝ) :
    productHilbertEnergy (fun i => Pi.single i (1 : ℝ))
      (fun i j => A i j * z j) x =
      ∑i, (x i * linearForm (fun j => A i j * z j) x) ^ 2 := by
  simp only [productHilbertEnergy, linearForm_single]

theorem productCoefficientEnergy_coordinate_left {I : Type*} [Fintype I]
    (A : I → I → ℝ) (z : I → ℝ) :
    productCoefficientEnergy (fun i => Pi.single i (1 : ℝ))
      (fun i j => A i j * z j) = ∑i, ∑j, (A i j * z j) ^ 2 := by
  have hs (i : I) : (∑j : I, (Pi.single i (1 : ℝ) j) ^ 2) = (1 : ℝ) := by
    simp [Pi.single_apply]
  simp only [productCoefficientEnergy, hs, one_mul]

/-- The repeated first-copy coordinate is retained. Conditioning the
second Gaussian copy and charging the true coefficient energy gives a
dimension-free degree-three moment, with its exact variance power. -/
theorem integral_cubic_even_le {I : Type*} [Fintype I]
    (ν : ℝ≥0) (A : I → I → ℝ) (z : I → ℝ) (q : ℕ) :
    (∫x, ∫y, cubicForm A z x y ^ (2 * q) ∂iidGaussian I ν ∂iidGaussian I ν) ≤
      (2 * (q : ℝ)) ^ q * (4 * (q : ℝ)) ^ (2 * q) * (ν : ℝ) ^ (3 * q) *
        (∑i, ∑j, (A i j * z j) ^ 2) ^ q := by
  have hcond (x : I → ℝ) :
      (∫y, cubicForm A z x y ^ (2 * q) ∂iidGaussian I ν) ≤
        (2 * (q : ℝ)) ^ q * (ν : ℝ) ^ q *
          (∑i, (x i * linearForm (fun j => A i j * z j) x) ^ 2) ^ q :=
    integral_linear_even_le ν (fun i => x i * linearForm (fun j => A i j * z j) x) q
  have hi : Integrable (fun x : I → ℝ => (2 * (q : ℝ)) ^ q * (ν : ℝ) ^ q *
      (∑i, (x i * linearForm (fun j => A i j * z j) x) ^ 2) ^ q) (iidGaussian I ν) := by
    simpa only [productEnergy_coordinate_left] using
      (integrable_productHilbertEnergy_pow ν (fun i => Pi.single i (1 : ℝ))
        (fun i j => A i j * z j) q).const_mul ((2 * (q : ℝ)) ^ q * (ν : ℝ) ^ q)
  have h := integral_mono_of_nonneg
    (Filter.Eventually.of_forall (fun x => integral_nonneg (fun y => by rw [pow_mul]; positivity)))
    hi (Filter.Eventually.of_forall hcond)
  rw [integral_const_mul] at h
  have hp := integral_productHilbertEnergy_pow_le ν
    (fun i => Pi.single i (1 : ℝ)) (fun i j => A i j * z j) q
  rw [productCoefficientEnergy_coordinate_left] at hp
  simp only [productEnergy_coordinate_left] at hp
  apply h.trans ((mul_le_mul_of_nonneg_left hp (by positivity)).trans_eq _)
  simp only [mul_pow, ← pow_mul]
  have hv : (ν : ℝ) ^ q * (ν : ℝ) ^ (2 * q) = (ν : ℝ) ^ (3 * q) := by
    rw [← pow_add, show q + 2 * q = 3 * q by omega]
  calc
    _ = (2 * (q : ℝ)) ^ q * (4 * (q : ℝ)) ^ (2 * q) *
        ((ν : ℝ) ^ q * (ν : ℝ) ^ (2 * q)) *
        (∑i, ∑j, (A i j * z j) ^ 2) ^ q := by simp only [mul_pow]; ring
    _ = _ := by rw [hv]; simp only [mul_pow]

theorem coefficientEnergy_le_of_column_energy {I : Type*} [Fintype I]
    (A : I → I → ℝ) (z : I → ℝ) (C : ℝ)
    (hA : ∀j, ∑i, A i j ^ 2 ≤ C ^ 2) :
    (∑i, ∑j, (A i j * z j) ^ 2) ≤ C ^ 2 * ∑j, z j ^ 2 := by
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  simp only [mul_pow]
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hA j) (sq_nonneg _)

theorem integral_cubic_even_le_of_column_energy {I : Type*} [Fintype I]
    (ν : ℝ≥0) (A : I → I → ℝ) (z : I → ℝ) (C : ℝ)
    (hA : ∀j, ∑i, A i j ^ 2 ≤ C ^ 2) (q : ℕ) :
    (∫x, ∫y, cubicForm A z x y ^ (2 * q) ∂iidGaussian I ν ∂iidGaussian I ν) ≤
      (2 * (q : ℝ)) ^ q * (4 * (q : ℝ)) ^ (2 * q) * (ν : ℝ) ^ (3 * q) *
        (C ^ 2 * ∑j, z j ^ 2) ^ q := by
  refine (integral_cubic_even_le ν A z q).trans ?_
  apply mul_le_mul_of_nonneg_left
  · exact pow_le_pow_left₀ (by positivity) (coefficientEnergy_le_of_column_energy A z C hA) q
  · positivity

end EllipsoidFitting.Graph.GaussianConditionalCubicMoment

end

/-! ## `cubic_hilbert_moment` -/

section

open MeasureTheory Polynomial ProbabilityTheory
open scoped BigOperators Classical ENNReal NNReal

namespace EllipsoidFitting.Graph.GaussianConditionalCubicMoment
open GaussianLinearHilbertMoment GaussianProductLinearMoment

def cubicHilbertEnergy {I J : Type*} [Fintype I] [Fintype J]
    (A : I → I → ℝ) (Z : J → I → ℝ) (x y : I → ℝ) : ℝ :=
  ∑c, cubicForm A (Z c) x y ^ 2

theorem integral_cubicHilbertEnergy_pow_le {I J : Type*} [Fintype I] [Fintype J]
    (ν : ℝ≥0) (A : I → I → ℝ) (Z : J → I → ℝ) (q : ℕ) :
    (∫x, ∫y, cubicHilbertEnergy A Z x y ^ q ∂iidGaussian I ν ∂iidGaussian I ν) ≤
      ((2 * (q : ℝ)) * (4 * (q : ℝ)) ^ 2 * (ν : ℝ) ^ 3 *
        (∑c, ∑i, ∑j, (A i j * Z c j) ^ 2)) ^ q := by
  let H : (I → ℝ) → I → J → ℝ := fun x i c =>
    x i * linearForm (fun j => A i j * Z c j) x
  let a : J × I → I → ℝ := fun ci => Pi.single ci.2 1
  let b : J × I → I → ℝ := fun ci j => A ci.2 j * Z ci.1 j
  have he (x : I → ℝ) : coefficientEnergy (H x) = productHilbertEnergy a b x := by
    simp only [H, a, b, coefficientEnergy, productHilbertEnergy,
      Fintype.sum_prod_type, linearForm_single]
  have hcoef : productCoefficientEnergy a b =
      ∑c, ∑i, ∑j, (A i j * Z c j) ^ 2 := by
    unfold productCoefficientEnergy
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro c _
    exact productCoefficientEnergy_coordinate_left A (Z c)
  have hi : Integrable (fun x => coefficientEnergy (H x) ^ q) (iidGaussian I ν) := by
    simp_rw [he]
    exact integrable_productHilbertEnergy_pow ν a b q
  have h := integral_conditional_hilbertEnergy_pow_le (iidGaussian I ν) ν H q hi
  have hkernel (x y : I → ℝ) : hilbertEnergy (H x) y = cubicHilbertEnergy A Z x y := rfl
  simp_rw [hkernel, he] at h
  have hp := integral_productHilbertEnergy_pow_le ν a b q
  rw [hcoef] at hp
  apply h.trans ((mul_le_mul_of_nonneg_left hp (by positivity)).trans_eq _)
  rw [← mul_pow]
  rw [← mul_pow]
  congr 1
  ring

theorem integral_cubicHilbertEnergy_pow_le_of_column_energy
    {I J : Type*} [Fintype I] [Fintype J]
    (ν : ℝ≥0) (A : I → I → ℝ) (Z : J → I → ℝ) (C : ℝ)
    (hcol : ∀j, ∑i, A i j ^ 2 ≤ C ^ 2) (q : ℕ) :
    (∫x, ∫y, cubicHilbertEnergy A Z x y ^ q ∂iidGaussian I ν ∂iidGaussian I ν) ≤
      ((2 * (q : ℝ)) * (4 * (q : ℝ)) ^ 2 * (ν : ℝ) ^ 3 *
        (C ^ 2 * ∑c, ∑j, Z c j ^ 2)) ^ q := by
  refine (integral_cubicHilbertEnergy_pow_le ν A Z q).trans ?_
  apply pow_le_pow_left₀ (by positivity)
  apply mul_le_mul_of_nonneg_left
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun c _ => coefficientEnergy_le_of_column_energy A (Z c) C hcol)
  · positivity

end EllipsoidFitting.Graph.GaussianConditionalCubicMoment

end
