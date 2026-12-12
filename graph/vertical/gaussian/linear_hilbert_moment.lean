import graph.gaussian.centered_quadratic_moment
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.Probability.ProductMeasure

/-!
# Linear hilbert moment

This module collects the following parts, each in its own section:

- `creation_lp_tools`
- `linear_hilbert_moment`
-/

/-! ## `creation_lp_tools` -/

section

open Polynomial Matrix MeasureTheory
open scoped BigOperators Classical ENNReal NNReal
namespace EllipsoidFitting.Graph.MPInsertion.GaussianIBP
open GaussianQuadratic

/-- Finite-dimensional Jensen in squared Hilbert energy, without any
output-dimension factor or a choice of spectral basis. -/
 theorem finite_integral_energy_pow_le {α I : Type*} [MeasurableSpace α] [Fintype I]
    {μ : Measure α} [IsProbabilityMeasure μ] (f : I → α → ℝ) (q : ℕ)
    (hf : ∀i,Integrable (f i) μ) (hff : ∀i,Integrable (fun x=>(f i x)^2) μ)
    (hpow : Integrable (fun x=>(∑i : I,(f i x)^2)^q) μ) :
    (∑i : I,(∫x,f i x ∂μ)^2)^q≤∫x,(∑i : I,(f i x)^2)^q ∂μ := by
  have hscalar (i : I) : (∫x,f i x ∂μ)^2≤∫x,(f i x)^2 ∂μ := by
    exact (even_two.convexOn_pow (𝕜:=ℝ)).map_integral_le (by fun_prop)
      isClosed_univ (Filter.Eventually.of_forall (fun _=>Set.mem_univ _)) (hf i) (hff i)
  have henergy : (∑i : I,(∫x,f i x ∂μ)^2)≤∫x,∑i : I,(f i x)^2 ∂μ := by
    rw [integral_finsetSum _ (fun i _=>hff i)]
    exact Finset.sum_le_sum (fun i _=>hscalar i)
  have hn : 0≤∑i : I,(∫x,f i x ∂μ)^2:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hi : Integrable (fun x=>∑i : I,(f i x)^2) μ:=integrable_finsetSum _ (fun i _=>hff i)
  have hj : (∫x,∑i : I,(f i x)^2 ∂μ)^q≤∫x,(∑i : I,(f i x)^2)^q ∂μ :=
    (convexOn_pow q).map_integral_le (by fun_prop) isClosed_Ici
      (Filter.Eventually.of_forall (fun x=>Finset.sum_nonneg (fun i _=>sq_nonneg (f i x)))) hi hpow
  exact (pow_le_pow_left₀ hn henergy q).trans hj

/-- A rectangular Hilbert-valued Gaussian linear form has dimension-free
Lp squared-energy constant2q. -/
 theorem lpNorm_linear_hilbert_energy_le {n : ℕ} {I : Type*} [Fintype I]
    (A : I → Fin n → ℝ) (q : ℕ) (hq : 0< q) :
    lpNorm (fun z : Fin n → ℝ=>∑i : I,(A i ⬝ᵥ z)^2) (q : ℝ≥0∞) (standardGaussian n)≤
      2*(q : ℝ)*(∑i : I,∑a : Fin n,(A i a)^2) := by
  have he : (fun z : Fin n → ℝ=>∑i : I,(A i ⬝ᵥ z)^2)=
      ∑i : I,(fun z : Fin n → ℝ=>(A i ⬝ᵥ z)^2) := by
    funext z
    simp only [Finset.sum_apply]
  rw [he]
  calc
    _≤∑i : I,lpNorm (fun z : Fin n → ℝ=>(A i ⬝ᵥ z)^2) (q : ℝ≥0∞) (standardGaussian n):=
      lpNorm_sum_le (fun i _=>linear_square_memLp (A i) q) (by exact_mod_cast hq)
    _≤∑i : I,2*(q : ℝ)*(A i ⬝ᵥ A i):=
      Finset.sum_le_sum (fun i _=>lpNorm_linear_square_le (A i) q hq)
    _=_:=by simp only [dotProduct,pow_two,Finset.mul_sum]

 theorem integral_linear_hilbert_energy_pow_le {n : ℕ} {I : Type*} [Fintype I]
    (A : I → Fin n → ℝ) (q : ℕ) (hq : 0< q) :
    (∫z : Fin n → ℝ,(∑i : I,(A i ⬝ᵥ z)^2)^q ∂standardGaussian n)≤
      (2*(q : ℝ))^q*(∑i : I,∑a : Fin n,(A i a)^2)^q := by
  let f : (Fin n → ℝ) → ℝ:=fun z=>∑i : I,(A i ⬝ᵥ z)^2
  have hf : MemLp f (q : ℝ≥0∞) (standardGaussian n):=
    memLp_finsetSum Finset.univ (fun i _=>linear_square_memLp (A i) q)
  have hfn (z : Fin n → ℝ) : 0≤ f z:=Finset.sum_nonneg (fun i _=>sq_nonneg _)
  have he : lpNorm f (q : ℝ≥0∞) (standardGaussian n)=
      (∫z : Fin n → ℝ,(f z)^q ∂standardGaussian n)^((q : ℝ)⁻¹) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by exact_mod_cast hq.ne') (by simp) hf.aestronglyMeasurable]
    simp only [ENNReal.toReal_natCast,Real.rpow_natCast,Real.norm_of_nonneg (hfn _)]
  have hp:=pow_le_pow_left₀ (lpNorm_nonneg : 0≤ lpNorm f (q : ℝ≥0∞) (standardGaussian n))
    (lpNorm_linear_hilbert_energy_le A q hq) q
  rw [he,Real.rpow_inv_natCast_pow
    (integral_nonneg (fun z=>pow_nonneg (hfn z) q)) hq.ne'] at hp
  simpa only [mul_pow] using hp

end EllipsoidFitting.Graph.MPInsertion.GaussianIBP

end

/-! ## `linear_hilbert_moment` -/

section

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped BigOperators Classical ENNReal NNReal

namespace EllipsoidFitting.Graph.GaussianLinearHilbertMoment

noncomputable def iidGaussian (I : Type*) [Fintype I] (ν : ℝ≥0) : Measure (I → ℝ) :=
  Measure.pi fun _ : I => gaussianReal 0 ν

instance iidGaussian_probability (I : Type*) [Fintype I] (ν : ℝ≥0) :
    IsProbabilityMeasure (iidGaussian I ν) := by unfold iidGaussian; infer_instance

def linearForm {I : Type*} [Fintype I] (h z : I → ℝ) : ℝ := ∑ i, h i * z i

theorem continuous_linearForm {I : Type*} [Fintype I] (h : I → ℝ) :
    Continuous (linearForm h) := by
  unfold linearForm
  exact continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_apply i))

def coefficientEnergy {I A : Type*} [Fintype I] [Fintype A] (H : I → A → ℝ) : ℝ :=
  ∑ a, ∑ i, (H i a) ^ 2

def hilbertEnergy {I A : Type*} [Fintype I] [Fintype A]
    (H : I → A → ℝ) (z : I → ℝ) : ℝ := ∑ a, (linearForm (fun i => H i a) z) ^ 2

noncomputable def linearPoly {I : Type*} [Fintype I] (h : I → ℝ) : MvPolynomial I ℝ :=
  ∑ i, MvPolynomial.C (h i) * MvPolynomial.X i

noncomputable def energyPoly {I A : Type*} [Fintype I] [Fintype A]
    (H : I → A → ℝ) : MvPolynomial I ℝ :=
  ∑ a, linearPoly (fun i => H i a) ^ 2

@[simp] theorem eval_linearPoly {I : Type*} [Fintype I] (h z : I → ℝ) :
    MvPolynomial.eval z (linearPoly h) = linearForm h z := by
  simp only [linearPoly, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, linearForm]

@[simp] theorem eval_energyPoly {I A : Type*} [Fintype I] [Fintype A]
    (H : I → A → ℝ) (z : I → ℝ) :
    MvPolynomial.eval z (energyPoly H) = hilbertEnergy H z := by
  simp only [energyPoly, map_sum, map_pow, eval_linearPoly, hilbertEnergy]

theorem integrable_iid_polynomial_eval {I : Type*} [Fintype I]
    (ν : ℝ≥0) (P : MvPolynomial I ℝ) :
    Integrable (fun z => MvPolynomial.eval z P) (iidGaussian I ν) := by
  have he : (fun z : I → ℝ => MvPolynomial.eval z P) =
      fun z => ∑ s ∈ P.support, P.coeff s * ∏ i, z i ^ s i := by
    funext z
    exact MvPolynomial.eval_eq' z P
  rw [he]
  refine integrable_finsetSum _ fun s _ => ?_
  exact (Integrable.fintype_prod
    (f := fun i (x : ℝ) => x ^ s i) (μ := fun _ : I => gaussianReal 0 ν)
    (fun i => gaussian_pow_integrable ν (s i))).const_mul _

theorem memLp_iid_polynomial_eval_nat {I : Type*} [Fintype I]
    (ν : ℝ≥0) (P : MvPolynomial I ℝ) (n : ℕ) :
    MemLp (fun z => MvPolynomial.eval z P) (n : ℝ≥0∞) (iidGaussian I ν) := by
  have hm : AEStronglyMeasurable (fun z : I → ℝ => MvPolynomial.eval z P)
      (iidGaussian I ν) := P.continuous_eval.measurable.aestronglyMeasurable
  by_cases hn : n = 0
  · subst n
    simpa only [Nat.cast_zero] using memLp_zero_iff_aestronglyMeasurable.mpr hm
  have hi : Integrable (fun z : I → ℝ => ‖MvPolynomial.eval z P‖ ^ n)
      (iidGaussian I ν) := by
    simpa only [map_pow, norm_pow] using (integrable_iid_polynomial_eval ν (P ^ n)).norm
  apply (integrable_norm_rpow_iff hm (by exact_mod_cast hn) (by simp)).mp
  simpa only [ENNReal.toReal_natCast, Real.rpow_natCast] using hi

theorem iidGaussian_eq_map_sqrt (I : Type*) [Fintype I] (ν : ℝ≥0) :
    iidGaussian I ν = (iidGaussian I 1).map (fun z => Real.sqrt (ν : ℝ) • z) := by
  have hf : (fun z : I → ℝ => Real.sqrt (ν : ℝ) • z) =
      fun z i => (fun x : ℝ => Real.sqrt (ν : ℝ) * x) (z i) := by rfl
  rw [hf]
  unfold iidGaussian
  rw [Measure.pi_map_pi (fun _ => by fun_prop)]
  congr 1
  funext i
  rw [gaussianReal_map_const_mul]
  congr 1
  · simp
  · ext
    simp [Real.sq_sqrt ν.coe_nonneg]

noncomputable def linearVariance {I : Type*} [Fintype I] (h : I → ℝ) : ℝ≥0 :=
  (∑ i, h i ^ 2).toNNReal

theorem linearVariance_coe {I : Type*} [Fintype I] (h : I → ℝ) :
    (linearVariance h : ℝ) = ∑ i, h i ^ 2 :=
  Real.coe_toNNReal _ (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

/-- Exact scalar law on the original finite coordinate set. -/
theorem standard_linearGaussian_map {I : Type*} [Fintype I] (h : I → ℝ) :
    (iidGaussian I 1).map (linearForm h) = gaussianReal 0 (linearVariance h) := by
  let L : StrongDual ℝ (EuclideanSpace ℝ I) := innerSL ℝ (WithLp.toLp 2 h)
  have hf : linearForm h = L ∘ WithLp.toLp 2 := by
    funext z
    change (∑ i, h i * z i) = inner ℝ (WithLp.toLp 2 h) (WithLp.toLp 2 z)
    rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
    rfl
  have hv : ‖L‖ ^ 2 = ∑ i, h i ^ 2 := by
    dsimp only [L]
    rw [innerSL_apply_norm, EuclideanSpace.real_norm_sq_eq]
  rw [hf, ← Measure.map_map (by fun_prop) (WithLp.measurable_toLp 2 (I → ℝ))]
  change ((Measure.pi (fun _ : I => gaussianReal 0 1)).map (WithLp.toLp 2)).map L = _
  rw [ProbabilityTheory.map_pi_eq_stdGaussian, IsGaussian.map_eq_gaussianReal,
    ProbabilityTheory.integral_strongDual_stdGaussian, ProbabilityTheory.variance_dual_stdGaussian, hv]
  rfl

theorem integral_standard_linear_even_le {I : Type*} [Fintype I] (h : I → ℝ) (q : ℕ) :
    (∫ z, |linearForm h z| ^ (2 * q) ∂iidGaussian I 1) ≤
      (2 * (q : ℝ) * (∑ i, h i ^ 2)) ^ q := by
  have he : (∫ z, |linearForm h z| ^ (2 * q) ∂iidGaussian I 1) =
      (∏ i ∈ Finset.range q, (2 * i + 1 : ℝ)) * (∑ i, h i ^ 2) ^ q := by
    calc
      _ = ∫ x : ℝ, |x| ^ (2 * q) ∂gaussianReal 0 (linearVariance h) := by
        rw [← standard_linearGaussian_map h,
          integral_map (continuous_linearForm h).measurable.aemeasurable (by fun_prop)]
      _ = _ := by
        simp_rw [pow_abs_two_mul]
        rw [integral_gaussian_pow_eq_moment, centeredGaussianMoment_even, linearVariance_coe]
  have hp : (∏ i ∈ Finset.range q, (2 * i + 1 : ℝ)) ≤ (2 * (q : ℝ)) ^ q := by
    calc
      _ ≤ ∏ _i ∈ Finset.range q, 2 * (q : ℝ) := by
        apply Finset.prod_le_prod₀
        · intro i _
          positivity
        · intro i hi
          have hi' := Finset.mem_range.mp hi
          exact_mod_cast (show 2 * i + 1 ≤ 2 * q by omega)
      _ = _ := by simp
  rw [he, mul_pow]
  exact mul_le_mul_of_nonneg_right hp (pow_nonneg
    (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) q)

theorem integral_iid_linear_even_le {I : Type*} [Fintype I]
    (ν : ℝ≥0) (h : I → ℝ) (q : ℕ) :
    (∫ z, |linearForm h z| ^ (2 * q) ∂iidGaussian I ν) ≤
      (2 * (q : ℝ) * (ν : ℝ) * (∑ i, h i ^ 2)) ^ q := by
  have hlinear (z : I → ℝ) : linearForm h (Real.sqrt (ν : ℝ) • z) =
      linearForm (fun i => Real.sqrt (ν : ℝ) * h i) z := by
    simp only [linearForm, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hf : Continuous (fun z : I → ℝ => |linearForm h z| ^ (2 * q)) :=
    (continuous_linearForm h).abs.pow (2 * q)
  rw [iidGaussian_eq_map_sqrt I ν, integral_map (by fun_prop)
    hf.measurable.aestronglyMeasurable]
  simp_rw [hlinear]
  have hm := integral_standard_linear_even_le (fun i => Real.sqrt (ν : ℝ) * h i) q
  have he : (∑ i, (Real.sqrt (ν : ℝ) * h i) ^ 2) = (ν : ℝ) * ∑ i, h i ^ 2 := by
    simp only [mul_pow, Real.sq_sqrt ν.coe_nonneg, Finset.mul_sum]
  simpa only [he, mul_assoc] using hm

theorem linear_square_memLp {I : Type*} [Fintype I]
    (ν : ℝ≥0) (h : I → ℝ) (q : ℕ) :
    MemLp (fun z => (linearForm h z) ^ 2) (q : ℝ≥0∞) (iidGaussian I ν) := by
  have he : (fun z : I → ℝ => MvPolynomial.eval z ((linearPoly h) ^ 2)) =
      (fun z => (linearForm h z) ^ 2) := by
    funext z
    rw [MvPolynomial.eval_pow, eval_linearPoly]
  rw [← he]
  exact memLp_iid_polynomial_eval_nat ν ((linearPoly h) ^ 2) q

theorem lpNorm_linear_square_le {I : Type*} [Fintype I]
    (ν : ℝ≥0) (h : I → ℝ) (q : ℕ) (hq : 0 < q) :
    lpNorm (fun z => (linearForm h z) ^ 2) (q : ℝ≥0∞) (iidGaussian I ν) ≤
      2 * (q : ℝ) * (ν : ℝ) * (∑ i, h i ^ 2) := by
  have hm := (linear_square_memLp ν h q).aestronglyMeasurable
  have he :
      (∫ z : I → ℝ, ‖(linearForm h z) ^ 2‖ ^ ((q : ℝ≥0∞).toReal) ∂iidGaussian I ν) =
        ∫ z, |linearForm h z| ^ (2 * q) ∂iidGaussian I ν := by
    apply integral_congr_ae
    filter_upwards [] with z
    rw [ENNReal.toReal_natCast, Real.rpow_natCast, norm_pow, Real.norm_eq_abs, ← pow_mul]
  rw [lpNorm_eq_integral_norm_rpow_toReal (by exact_mod_cast hq.ne') (by simp) hm, he,
    ENNReal.toReal_natCast]
  have hM : 0 ≤ ∫ z, |linearForm h z| ^ (2 * q) ∂iidGaussian I ν := integral_nonneg (fun _ => by positivity)
  calc
    _ ≤ ((2 * (q : ℝ) * (ν : ℝ) * (∑ i, h i ^ 2)) ^ q) ^ ((q : ℝ)⁻¹) :=
      Real.rpow_le_rpow hM (integral_iid_linear_even_le ν h q) (by positivity)
    _ = _ := Real.pow_rpow_inv_natCast (by positivity) hq.ne'

theorem hilbertEnergy_nonneg {I A : Type*} [Fintype I] [Fintype A]
    (H : I → A → ℝ) (z : I → ℝ) : 0 ≤ hilbertEnergy H z :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem memLp_hilbertEnergy_nat {I A : Type*} [Fintype I] [Fintype A]
    (ν : ℝ≥0) (H : I → A → ℝ) (q : ℕ) :
    MemLp (hilbertEnergy H) (q : ℝ≥0∞) (iidGaussian I ν) := by
  simpa only [eval_energyPoly] using memLp_iid_polynomial_eval_nat ν (energyPoly H) q

theorem integrable_hilbertEnergy_pow {I A : Type*} [Fintype I] [Fintype A]
    (ν : ℝ≥0) (H : I → A → ℝ) (q : ℕ) :
    Integrable (fun z => hilbertEnergy H z ^ q) (iidGaussian I ν) := by
  simpa only [map_pow, eval_energyPoly] using integrable_iid_polynomial_eval ν (energyPoly H ^ q)

/-- The output dimension never appears: finite Minkowski sums the true
column energies before taking the Gaussian moment. -/
theorem integral_iid_hilbertEnergy_pow_le {I A : Type*} [Fintype I] [Fintype A]
    (ν : ℝ≥0) (H : I → A → ℝ) (q : ℕ) :
    (∫ z, hilbertEnergy H z ^ q ∂iidGaussian I ν) ≤
      (2 * (q : ℝ)) ^ q * (ν : ℝ) ^ q * coefficientEnergy H ^ q := by
  by_cases hq0 : q = 0
  · subst q
    simp
  have hq : 0 < q := Nat.pos_of_ne_zero hq0
  have hnorm : lpNorm (hilbertEnergy H) (q : ℝ≥0∞) (iidGaussian I ν) ≤
      2 * (q : ℝ) * (ν : ℝ) * coefficientEnergy H := by
    have he : hilbertEnergy H = ∑ a : A, (fun z : I → ℝ => (linearForm (fun i => H i a) z) ^ 2) := by
      funext z
      simp only [hilbertEnergy, Finset.sum_apply]
    rw [he]
    calc
      _ ≤ ∑ a : A, lpNorm (fun z : I → ℝ => (linearForm (fun i => H i a) z) ^ 2)
          (q : ℝ≥0∞) (iidGaussian I ν) :=
        lpNorm_sum_le (fun a _ => linear_square_memLp ν (fun i => H i a) q) (by exact_mod_cast hq)
      _ ≤ ∑ a : A, 2 * (q : ℝ) * (ν : ℝ) * (∑ i, (H i a) ^ 2) :=
        Finset.sum_le_sum (fun a _ => lpNorm_linear_square_le ν (fun i => H i a) q hq)
      _ = _ := by simp only [coefficientEnergy, Finset.mul_sum]
  have he :
      (∫ z : I → ℝ, ‖hilbertEnergy H z‖ ^ ((q : ℝ≥0∞).toReal) ∂iidGaussian I ν) =
        ∫ z, hilbertEnergy H z ^ q ∂iidGaussian I ν := by
    apply integral_congr_ae
    filter_upwards [] with z
    simp only [ENNReal.toReal_natCast, Real.rpow_natCast, Real.norm_eq_abs,
      abs_of_nonneg (hilbertEnergy_nonneg H z)]
  rw [lpNorm_eq_integral_norm_rpow_toReal (by exact_mod_cast hq.ne') (by simp)
    (memLp_hilbertEnergy_nat ν H q).aestronglyMeasurable, he, ENNReal.toReal_natCast] at hnorm
  have hM : 0 ≤ ∫ z, hilbertEnergy H z ^ q ∂iidGaussian I ν :=
    integral_nonneg (fun z => pow_nonneg (hilbertEnergy_nonneg H z) q)
  have hp := pow_le_pow_left₀ (Real.rpow_nonneg hM _) hnorm q
  rw [Real.rpow_inv_natCast_pow hM hq.ne'] at hp
  simpa only [mul_pow] using hp

/-- Conditional coefficients may be any fixed real tensor after the outer
variable is frozen; the outer energy is the only integrability hypothesis. -/
theorem integral_conditional_hilbertEnergy_pow_le
    {Ω I A : Type*} [MeasurableSpace Ω] [Fintype I] [Fintype A]
    (μ : Measure Ω) (ν : ℝ≥0) (H : Ω → I → A → ℝ) (q : ℕ)
    (hI : Integrable (fun x => coefficientEnergy (H x) ^ q) μ) :
    (∫ x, ∫ z, hilbertEnergy (H x) z ^ q ∂iidGaussian I ν ∂μ) ≤
      ((2 * (q : ℝ)) ^ q * (ν : ℝ) ^ q) *
        ∫ x, coefficientEnergy (H x) ^ q ∂μ := by
  have hh := integral_mono_of_nonneg
    (Filter.Eventually.of_forall (fun x => integral_nonneg (fun z =>
      pow_nonneg (hilbertEnergy_nonneg (H x) z) q)))
    (hI.const_mul ((2 * (q : ℝ)) ^ q * (ν : ℝ) ^ q))
    (Filter.Eventually.of_forall (fun x => integral_iid_hilbertEnergy_pow_le ν (H x) q))
  simpa only [integral_const_mul] using hh

theorem gaussianSample_hilbertEnergy_isPolyFn {A : Type*} [Fintype A]
    {d m : ℕ} (H : Fin m → Fin d → A → ℝ) :
    IsPolyFn (fun Y : Fin m → Fin d → ℝ => ∑ a, (∑ i, ∑ j, Y i j * H i j a) ^ 2) := by
  exact IsPolyFn.sum Finset.univ (fun a _ =>
    (IsPolyFn.sum Finset.univ (fun i _ => IsPolyFn.sum Finset.univ
      (fun j _ => (IsPolyFn.coord i j).mul (IsPolyFn.const (H i j a))))).pow 2)

theorem integrable_gaussianSample_hilbertEnergy_pow {A : Type*} [Fintype A]
    {d m : ℕ} (H : Fin m → Fin d → A → ℝ) (q : ℕ) :
    Integrable (fun Y : Fin m → Fin d → ℝ => (∑ a, (∑ i, ∑ j, Y i j * H i j a) ^ 2) ^ q)
      (gaussianSample d m) := (gaussianSample_hilbertEnergy_isPolyFn H).pow q |>.integrable

/-- The original normalized iid sample, with no dimension factor in the
constant, for any fixed finite real coefficient tensor. -/
theorem integral_gaussianSample_hilbert_even_le {A : Type*} [Fintype A]
    {d m : ℕ} (H : Fin m → Fin d → A → ℝ) (q : ℕ) :
    (∫ Y : Fin m → Fin d → ℝ, (∑ a, (∑ i, ∑ j, Y i j * H i j a) ^ 2) ^ q
      ∂gaussianSample d m) ≤
      (2 * (q : ℝ)) ^ q * ((d : ℝ)⁻¹) ^ q * (∑ a, ∑ i, ∑ j, (H i j a) ^ 2) ^ q := by
  have hmap : (iidGaussian (Fin m × Fin d) (d : ℝ≥0)⁻¹).map
      (MeasurableEquiv.curry (Fin m) (Fin d) ℝ) = gaussianSample d m := by
    simpa only [Measure.infinitePi_eq_pi, iidGaussian, gaussianSample, gaussianPoint] using
      Measure.infinitePi_map_curry (fun _ : Fin m => fun _ : Fin d => gaussianReal 0 (d : ℝ≥0)⁻¹)
  have hf : Continuous (fun Y : Fin m → Fin d → ℝ =>
      (∑ a, (∑ i, ∑ j, Y i j * H i j a) ^ 2) ^ q) := by fun_prop
  rw [← hmap, integral_map (MeasurableEquiv.curry (Fin m) (Fin d) ℝ).measurable.aemeasurable
    hf.measurable.aestronglyMeasurable]
  have hh := integral_iid_hilbertEnergy_pow_le (d : ℝ≥0)⁻¹
    (fun (p : Fin m × Fin d) a => H p.1 p.2 a) q
  simpa only [hilbertEnergy, linearForm, coefficientEnergy, Fintype.sum_prod_type,
    NNReal.coe_inv, NNReal.coe_natCast, mul_comm, MeasurableEquiv.coe_curry,
    Function.curry] using hh

end EllipsoidFitting.Graph.GaussianLinearHilbertMoment

end
