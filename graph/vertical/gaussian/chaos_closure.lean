import graph.gaussian.hermite_differentiation
import graph.gaussian.centered_quadratic_moment
import graph.vertical.gaussian.linear_hilbert_moment
import random_matrix.hermite_contractions
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Chaos closure

This module collects the following parts, each in its own section:

- `flat_law`
- `mehler_scalar`
- `mehler_tensor`
- `chaos_closure`
-/

/-! ## `flat_law` -/

section

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.GaussianMehler
variable {σ : Type*} [Fintype σ]

end EllipsoidFitting.Graph.GaussianMehler

end

/-! ## `mehler_scalar` -/

section

open Polynomial MeasureTheory ProbabilityTheory
open scoped BigOperators Classical NNReal
namespace EllipsoidFitting.Graph.GaussianMehler

noncomputable def affinePolynomial (t s x : ℝ) : ℝ[X] := C (t*x)+C s*X

theorem gaussianIntegral_affine_mul (ν : NNReal) (t s x : ℝ) (P : ℝ[X]) :
    gaussianIntegral ν (affinePolynomial t s x*P)=
      t*x*gaussianIntegral ν P+s*gaussianIntegral ν (X*P) := by
  unfold affinePolynomial
  rw [add_mul,map_add,gaussianIntegral_C_mul,
    show C s*X*P=C s*(X*P) by ring,gaussianIntegral_C_mul]

theorem derivative_comp_affine (P : ℝ[X]) (t s x : ℝ) :
    (P.comp (affinePolynomial t s x)).derivative=
      C s*(P.derivative.comp (affinePolynomial t s x)) := by
  rw [derivative_comp]
  simp only [affinePolynomial,derivative_add,derivative_C,derivative_mul,
    derivative_X,zero_mul,zero_add,mul_one]

/-- The literal noise first moment, with its original variance factor. -/
theorem gaussianIntegral_X_shiftedHermite (d n : ℕ) (t s x : ℝ) :
    gaussianIntegral (d : NNReal)⁻¹ (X*((sampleHermite d n).comp (affinePolynomial t s x)))=
      (d : ℝ)⁻¹*s*(n : ℝ)*gaussianIntegral (d : NNReal)⁻¹
        ((sampleHermite d (n-1)).comp (affinePolynomial t s x)) := by
  rw [gaussianIntegral_X_mul,derivative_comp_affine,gaussianIntegral_C_mul,
    sampleHermite_derivative,mul_comp,C_comp,gaussianIntegral_C_mul]
  simp only [NNReal.coe_inv,NNReal.coe_natCast]
  ring

private theorem shiftedHermite_integral_step (d n : ℕ) (t s x : ℝ)
    (ht : t^2+s^2=1) :
    gaussianIntegral (d : NNReal)⁻¹ ((sampleHermite d (n+2)).comp (affinePolynomial t s x))=
      t*x*gaussianIntegral (d : NNReal)⁻¹ ((sampleHermite d (n+1)).comp (affinePolynomial t s x))-
      (d : ℝ)⁻¹*(n+1 : ℝ)*t^2*
        gaussianIntegral (d : NNReal)⁻¹ ((sampleHermite d n).comp (affinePolynomial t s x)) := by
  have hrec : sampleHermite d (n+2)=X*sampleHermite d (n+1)-
      C ((n+1 : ℝ)/d)*sampleHermite d n := by
    simp only [sampleHermite]
  rw [hrec]
  simp only [sub_comp,mul_comp,X_comp,C_comp]
  rw [map_sub,gaussianIntegral_affine_mul,gaussianIntegral_C_mul,gaussianIntegral_X_shiftedHermite]
  simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,div_eq_mul_inv]
  have hs : s^2-1= -t^2:=by linarith [ht]
  calc
    _=t*x*gaussianIntegral (d : NNReal)⁻¹
        ((sampleHermite d (n+1)).comp (affinePolynomial t s x))+
      (d : ℝ)⁻¹*(n+1 : ℝ)*(s^2-1)*
        gaussianIntegral (d : NNReal)⁻¹ ((sampleHermite d n).comp (affinePolynomial t s x)) := by ring
    _=_:=by rw [hs];ring

/-- Exact scalar Mehler identity, for every Hermite index and also at d=0. -/
theorem gaussianIntegral_shiftedHermite (d n : ℕ) (t s x : ℝ) (ht : t^2+s^2=1) :
    gaussianIntegral (d : NNReal)⁻¹ ((sampleHermite d n).comp (affinePolynomial t s x))=
      t^n*(sampleHermite d n).eval x := by
  induction n using Nat.twoStepInduction with
  | zero => simp only [sampleHermite_zero,one_comp,gaussianIntegral_one,pow_zero,eval_one,mul_one]
  | one => simp only [sampleHermite_one,X_comp,affinePolynomial,map_add,gaussianIntegral_C,
      gaussianIntegral_C_mul,gaussianIntegral_X,mul_zero,add_zero,pow_one,eval_X]
  | more n ih0 ih1 =>
    rw [shiftedHermite_integral_step d n t s x ht,ih0,ih1]
    have hrec : sampleHermite d (n+2)=X*sampleHermite d (n+1)-
        C ((n+1 : ℝ)/d)*sampleHermite d n := by simp only [sampleHermite]
    rw [hrec]
    simp only [eval_sub,eval_mul,eval_X,eval_C,pow_succ,div_eq_mul_inv]
    ring

/-- Exact first-noise-coordinate Mehler identity. -/
theorem gaussianIntegral_X_shiftedHermite_eq_derivative (d n : ℕ) (t s x : ℝ)
    (ht : t^2+s^2=1) :
    gaussianIntegral (d : NNReal)⁻¹ (X*((sampleHermite d n).comp (affinePolynomial t s x)))=
      (d : ℝ)⁻¹*s*t^(n-1)*(sampleHermite d n).derivative.eval x := by
  rw [gaussianIntegral_X_shiftedHermite,gaussianIntegral_shiftedHermite d (n-1) t s x ht,
    sampleHermite_derivative,eval_mul,eval_C]
  ring

theorem integral_shiftedHermite (d n : ℕ) (t s x : ℝ) (ht : t^2+s^2=1) :
    (∫y : ℝ,(sampleHermite d n).eval (t*x+s*y) ∂gaussianReal 0 (d : NNReal)⁻¹)=
      t^n*(sampleHermite d n).eval x := by
  simpa only [gaussianIntegral,LinearMap.coe_mk,AddHom.coe_mk,eval_comp,
    affinePolynomial,eval_add,eval_C,eval_mul,eval_X] using
      gaussianIntegral_shiftedHermite d n t s x ht

theorem integral_X_shiftedHermite (d n : ℕ) (t s x : ℝ) (ht : t^2+s^2=1) :
    (∫y : ℝ,y*(sampleHermite d n).eval (t*x+s*y) ∂gaussianReal 0 (d : NNReal)⁻¹)=
      (d : ℝ)⁻¹*s*t^(n-1)*(sampleHermite d n).derivative.eval x := by
  simpa only [gaussianIntegral,LinearMap.coe_mk,AddHom.coe_mk,eval_mul,eval_X,eval_comp,
    affinePolynomial,eval_add,eval_C] using
      gaussianIntegral_X_shiftedHermite_eq_derivative d n t s x ht

end EllipsoidFitting.Graph.GaussianMehler

end

/-! ## `mehler_tensor` -/

section

open Polynomial MeasureTheory ProbabilityTheory
open scoped BigOperators Classical NNReal
namespace EllipsoidFitting.Graph.GaussianMehler
variable {σ : Type*} [Fintype σ]

/-- Independence of every literal finite coordinate, without a hidden
integrability assumption or a change in the original variance. -/
theorem integral_coordinate_mul_prod (ν : NNReal) (i : σ) (f : σ→ℝ→ℝ) :
    (∫y : σ→ℝ,y i*∏j : σ,f j (y j) ∂GaussianLinearHilbertMoment.iidGaussian σ ν)=
      (∫z : ℝ,z*f i z ∂gaussianReal 0 ν)*
        ∏j∈Finset.univ.erase i,∫z : ℝ,f j z ∂gaussianReal 0 ν := by
  have he (y : σ→ℝ) : y i*∏j : σ,f j (y j)=
      ∏j : σ,(if j=i then y j else 1)*f j (y j) := by
    rw [Finset.prod_mul_distrib]
    simp
  simp_rw [he]
  unfold GaussianLinearHilbertMoment.iidGaussian
  rw [integral_fintype_prod_eq_prod (fun j (z : ℝ)=>(if j=i then z else 1)*f j z),
    ←Finset.mul_prod_erase Finset.univ
    (fun j : σ=>∫z : ℝ,(if j=i then z else 1)*f j z ∂gaussianReal 0 ν) (Finset.mem_univ i)]
  simp only [ite_true]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  simp only [ite_eq_right (Finset.mem_erase.mp hj).1,one_mul]

/-- Exact tensor Mehler identity at the original variance 1/d. -/
theorem integral_hermiteTensor (d : ℕ) (n : σ→ℕ) (x : σ→ℝ)
    (t s : ℝ) (ht : t^2+s^2=1) :
    (∫y : σ→ℝ,MvPolynomial.eval (fun i=>t*x i+s*y i) (hermiteTensorPolynomial d n)
      ∂GaussianLinearHilbertMoment.iidGaussian σ (d : NNReal)⁻¹)=
      t^(∑i : σ,n i)*MvPolynomial.eval x (hermiteTensorPolynomial d n) := by
  simp_rw [hermiteTensorPolynomial_eval]
  unfold GaussianLinearHilbertMoment.iidGaussian
  rw [integral_fintype_prod_eq_prod (fun i (z : ℝ)=>(sampleHermite d (n i)).eval (t*x i+s*z))]
  simp_rw [integral_shiftedHermite d _ t s _ ht]
  rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]

/-- Exact first-noise-coordinate Mehler identity. This is the input to
first-projection Bessel, so no degree-exponential derivative estimate is used. -/
theorem integral_coordinate_hermiteTensor (d : ℕ) (n : σ→ℕ) (x : σ→ℝ)
    (i : σ) (t s : ℝ) (ht : t^2+s^2=1) :
    (∫y : σ→ℝ,y i*MvPolynomial.eval (fun j=>t*x j+s*y j) (hermiteTensorPolynomial d n)
      ∂GaussianLinearHilbertMoment.iidGaussian σ (d : NNReal)⁻¹)=
      (d : ℝ)⁻¹*s*t^((∑j : σ,n j)-1)*
        MvPolynomial.eval x (MvPolynomial.pderiv i (hermiteTensorPolynomial d n)) := by
  simp_rw [hermiteTensorPolynomial_eval]
  rw [integral_coordinate_mul_prod (d : NNReal)⁻¹ i
    (fun j (z : ℝ)=>(sampleHermite d (n j)).eval (t*x j+s*z)),integral_X_shiftedHermite d (n i) t s (x i) ht]
  simp_rw [integral_shiftedHermite d _ t s _ ht]
  rw [hermiteTensorPolynomial_pderiv_eval,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  by_cases hn : n i=0
  · simp only [hn,sampleHermite_zero,derivative_one,eval_zero,mul_zero,zero_mul]
  · have hs : (∑j : σ,n j)=n i+∑j∈Finset.univ.erase i,n j :=
      (Finset.add_sum_erase Finset.univ n (Finset.mem_univ i)).symm
    have hp : ((∑j : σ,n j)-1)=(n i-1)+(∑j∈Finset.univ.erase i,n j) := by omega
    rw [hp,pow_add]
    ring

end EllipsoidFitting.Graph.GaussianMehler

end
