import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Weighted binomial bound

This module collects the following parts, each in its own section:

- `polynomial_divided_difference`: Genuine polynomial divided differences with repeated nodes allowed
- `damped_convolution`: Summing geometrically damped MP collision responses
- `recurrence_series`: Exact MP recurrence as a Jacobi generating family
- `weighted_binomial_bound`: The sharp weighted binomial envelope for leading MP partitions
-/

/-! ## `polynomial_divided_difference` -/

section

/-! # Genuine polynomial divided differences with repeated nodes allowed

The first-order operator is the actual monic quotient by X-a. Its Newton
identity, linearity and Leibniz rule hold without requiring distinct nodes.
The literal finite monomial sum makes the coefficient convolution explicit.
-/

open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MPDividedDifference

noncomputable def differenceAt (a : ℝ) : ℝ[X] →ₗ[ℝ] ℝ[X] :=
  Polynomial.divByMonicHom (X-C a)

theorem differenceAt_mul_identity (a : ℝ) (p : ℝ[X]) :
    (X-C a)*differenceAt a p=p-C (p.eval a) := by
  change (X-C a)*(p /ₘ (X-C a))=p-C (p.eval a)
  rw [Polynomial.X_sub_C_mul_divByMonic_eq_sub_modByMonic,
    Polynomial.modByMonic_X_sub_C_eq_C_eval]

theorem differenceAt_unique (a : ℝ) (p q : ℝ[X])
    (hq : (X-C a)*q=p-C (p.eval a)) : differenceAt a p=q := by
  apply mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero a)
  exact (differenceAt_mul_identity a p).trans hq.symm

@[simp] theorem differenceAt_C (a c : ℝ) : differenceAt a (C c)=0 := by
  apply differenceAt_unique
  simp only [Polynomial.eval_C,sub_self,mul_zero]

@[simp] theorem differenceAt_X (a : ℝ) : differenceAt a X=1 := by
  apply differenceAt_unique
  simp only [mul_one,Polynomial.eval_X]

theorem differenceAt_C_mul (a c : ℝ) (p : ℝ[X]) :
    differenceAt a (C c*p)=C c*differenceAt a p := by
  rw [←Polynomial.smul_eq_C_mul,map_smul,Polynomial.smul_eq_C_mul]

/-- Newton's exact Leibniz identity, with an overlapping evaluation node. -/
theorem differenceAt_mul (a : ℝ) (p q : ℝ[X]) :
    differenceAt a (p*q)=differenceAt a p*q+C (p.eval a)*differenceAt a q := by
  apply differenceAt_unique
  calc
    _=((X-C a)*differenceAt a p)*q+C (p.eval a)*((X-C a)*differenceAt a q) := by ring
    _=(p-C (p.eval a))*q+C (p.eval a)*(q-C (q.eval a)) := by
      rw [differenceAt_mul_identity,differenceAt_mul_identity]
    _=p*q-C ((p*q).eval a) := by
      simp only [Polynomial.eval_mul,Polynomial.C_mul]
      ring

theorem differenceAt_X_mul (a : ℝ) (p : ℝ[X]) :
    differenceAt a (X*p)=p+C a*differenceAt a p := by
  rw [differenceAt_mul,differenceAt_X,one_mul,Polynomial.eval_X]

/-- A genuine polynomial divided difference also specializes continuously
to a repeated node: its value there is the actual polynomial derivative. -/
theorem differenceAt_eval_self (a : ℝ) (p : ℝ[X]) :
    (differenceAt a p).eval a=p.derivative.eval a := by
  have h := congrArg (Polynomial.eval a)
    (Polynomial.divByMonic_add_X_sub_C_mul_derivative_divByMonic_eq_derivative p a)
  simpa only [differenceAt,Polynomial.divByMonicHom_apply,Polynomial.eval_add,
    Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,
    sub_self,zero_mul,add_zero] using h

theorem differenceAt_X_pow_succ (a : ℝ) (n : ℕ) :
    differenceAt a (X^(n+1))=
      ∑ i∈Finset.range (n+1),C (a^i)*X^(n-i) := by
  induction n with
  | zero => simp only [Nat.zero_add,pow_one,differenceAt_X,Finset.sum_range_one,pow_zero,
      Polynomial.C_1,Nat.sub_self,one_mul]
  | succ n ih =>
    change differenceAt a (X^(n+2))=∑ i∈Finset.range (n+2),C (a^i)*X^(n+1-i)
    calc
      _=differenceAt a (X*X^(n+1)) := by rw [←pow_succ']
      _=X^(n+1)+C a*(∑ i∈Finset.range (n+1),C (a^i)*X^(n-i)) := by
        rw [differenceAt_X_mul,ih]
      _=_ := by
        conv_rhs => rw [Finset.sum_range_succ']
        simp only [Nat.sub_zero,pow_zero,Polynomial.C_1,one_mul]
        rw [Finset.mul_sum,add_comm]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        rw [show n+1-(i+1)=n-i by omega,pow_succ,Polynomial.C_mul]
        ring

/-- Explicit finite coefficient formula for the actual quotient operator. -/
theorem differenceAt_coefficient_sum (a : ℝ) (p : ℝ[X]) :
    differenceAt a p=∑ j∈Finset.range (p.natDegree+1),
      C (p.coeff j)*differenceAt a (X^j) := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
  simp only [map_sum,differenceAt_C_mul]

end EllipsoidFitting.Graph.MPDividedDifference

end

/-! ## `damped_convolution` -/

section

/-! # Summing geometrically damped MP collision responses

A polynomial propagator of degree k costs (k+1)ρ^k on a confined
spectral window. If the actual forcing at level j has geometric damping,
its complete finite response has a bound independent of both cutoffs.
The hypothesis on the actual forcing remains a separate obligation.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MPForcedRecurrence

/-- The full absolute MP propagator kernel has a finite universal mass. -/
theorem hasSum_damped_kernel {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    HasSum (fun k : ℕ => (k+1 : ℝ)*ρ^k) (1/(1-ρ)^2) := by
  have hn : ‖ρ‖ < 1 := by simpa only [Real.norm_eq_abs,abs_of_nonneg hρ0] using hρ1
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one hn).add
    (hasSum_geometric_of_lt_one hρ0 hρ1)
  convert h using 1
  · funext k
    ring
  · have hne : 1-ρ ≠ 0 := ne_of_gt (sub_pos.mpr hρ1)
    field_simp
    ring

theorem finite_damped_kernel_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (s : Finset ℕ) : ∑ k ∈ s,(k+1 : ℝ)*ρ^k ≤ 1/(1-ρ)^2 := by
  exact sum_le_hasSum s (fun k _ => mul_nonneg (by positivity) (pow_nonneg hρ0 k))
    (hasSum_damped_kernel hρ0 hρ1)

theorem finite_geometric_mass_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (s : Finset ℕ) : ∑ j ∈ s,r^j ≤ (1-r)⁻¹ := by
  exact sum_le_hasSum s (fun j _ => pow_nonneg hr0 j)
    (hasSum_geometric_of_lt_one hr0 hr1)

variable {E : Type*} [NormedAddCommGroup E]

/-- Arbitrary finite restrictions retain the same cap-independent bound.
Signs and matrix orientations may be part of D; no positivity of D is used. -/
theorem norm_finite_damped_response_le {δ r ρ : ℝ} (hδ : 0 ≤ δ)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (D : ℕ → ℕ → E) (outer : Finset ℕ) (inner : ℕ → Finset ℕ)
    (hD : ∀ j ∈ outer, ∀ k ∈ inner j,
      ‖D j k‖ ≤ δ*r^j*((k+1 : ℝ)*ρ^k)) :
    ‖∑ j ∈ outer,∑ k ∈ inner j,D j k‖ ≤ δ/(1-r)/(1-ρ)^2 := by
  have hρ : 0 ≤ 1/(1-ρ)^2 := by positivity
  have hj (j : ℕ) (hj : j ∈ outer) :
      ‖∑ k ∈ inner j,D j k‖ ≤ δ*r^j*(1/(1-ρ)^2) := by
    calc
      _ ≤ ∑ k ∈ inner j,‖D j k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ inner j,δ*r^j*((k+1 : ℝ)*ρ^k) := Finset.sum_le_sum (hD j hj)
      _ = δ*r^j*(∑ k ∈ inner j,(k+1 : ℝ)*ρ^k) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (finite_damped_kernel_le hρ0 hρ1 _)
        (mul_nonneg hδ (pow_nonneg hr0 j))
  calc
    _ ≤ ∑ j ∈ outer,‖∑ k ∈ inner j,D j k‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ outer,δ*r^j*(1/(1-ρ)^2) := Finset.sum_le_sum hj
    _ = δ*(1/(1-ρ)^2)*(∑ j ∈ outer,r^j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ ≤ δ*(1/(1-ρ)^2)*(1-r)⁻¹ :=
      mul_le_mul_of_nonneg_left (finite_geometric_mass_le hr0 hr1 _) (mul_nonneg hδ hρ)
    _ = _ := by ring

/-- With the concrete enlarged MP window the propagator mass is at most256. -/
theorem norm_finite_mp_response_le {δ r : ℝ} (hδ : 0 ≤ δ)
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (D : ℕ → ℕ → E) (outer : Finset ℕ) (inner : ℕ → Finset ℕ)
    (hD : ∀ j ∈ outer, ∀ k ∈ inner j,
      ‖D j k‖ ≤ δ*r^j*((k+1 : ℝ)*(15/16 : ℝ)^k)) :
    ‖∑ j ∈ outer,∑ k ∈ inner j,D j k‖ ≤ 256*δ/(1-r) := by
  have h := norm_finite_damped_response_le hδ hr0 hr1
    (by norm_num : (0 : ℝ) ≤ 15/16) (by norm_num : (15/16 : ℝ) < 1) D outer inner hD
  convert h using 1
  ring

end EllipsoidFitting.Graph.MPForcedRecurrence

end

/-! ## `recurrence_series` -/

section

/-! # Exact MP recurrence as a Jacobi generating family

A scalar MP moment recurrence produces an explicit family of formal power
series satisfying every polynomial-basis transition. This is algebraic;
there is no moment-growth or spectral-confinement assumption.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MPInverse

noncomputable def mpRecurrenceSeries (M : ℕ → ℝ) : PowerSeries ℝ := PowerSeries.mk M
noncomputable def mpRecurrenceTailSeries (M : ℕ → ℝ) : PowerSeries ℝ :=
  PowerSeries.mk (fun n => M (n+1))

def IsMPMomentRecurrence (γ : ℝ) (M : ℕ → ℝ) : Prop :=
  M 0=1 ∧ ∀ n,M (n+1)=(1-γ)*M n+γ*∑ i∈Finset.range (n+1),M i*M (n-i)

theorem mpRecurrenceSeries_shift {M : ℕ → ℝ} (hM0 : M 0=1) :
    mpRecurrenceSeries M=1+PowerSeries.X*mpRecurrenceTailSeries M := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [mpRecurrenceSeries,mpRecurrenceTailSeries,hM0]
  | succ n => simp [mpRecurrenceSeries,mpRecurrenceTailSeries,PowerSeries.coeff_succ_X_mul]

theorem mpRecurrenceTailSeries_eq {γ : ℝ} {M : ℕ → ℝ} (hM : IsMPMomentRecurrence γ M) :
    mpRecurrenceTailSeries M=
      PowerSeries.C (1-γ)*mpRecurrenceSeries M+PowerSeries.C γ*(mpRecurrenceSeries M)^2 := by
  apply PowerSeries.ext
  intro n
  simp only [map_add,PowerSeries.coeff_C_mul]
  simp only [mpRecurrenceTailSeries,mpRecurrenceSeries,PowerSeries.coeff_mk,pow_two]
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simpa only [PowerSeries.coeff_mk] using hM.2 n

/-- The tail is exactly the shifted semicircle generating series. -/
theorem mpRecurrenceTailSeries_quadratic {γ : ℝ} {M : ℕ → ℝ}
    (hM : IsMPMomentRecurrence γ M) :
    mpRecurrenceTailSeries M=1+PowerSeries.C (1+γ)*PowerSeries.X*mpRecurrenceTailSeries M+
      PowerSeries.C γ*PowerSeries.X^2*(mpRecurrenceTailSeries M)^2 := by
  calc
    mpRecurrenceTailSeries M=PowerSeries.C (1-γ)*mpRecurrenceSeries M+
        PowerSeries.C γ*(mpRecurrenceSeries M)^2 := mpRecurrenceTailSeries_eq hM
    _=_ := by
      simp only [mpRecurrenceSeries_shift hM.1,map_sub,map_add,map_one]
      ring

noncomputable def mpJacobiSeries (γ : ℝ) (M : ℕ → ℝ) (j : ℕ) : PowerSeries ℝ :=
  PowerSeries.C (γ^j)*PowerSeries.X^j*(mpRecurrenceTailSeries M)^j*mpRecurrenceSeries M

@[simp] theorem mpJacobiSeries_zero (γ : ℝ) (M : ℕ → ℝ) :
    mpJacobiSeries γ M 0=mpRecurrenceSeries M := by simp [mpJacobiSeries]

theorem mpJacobiSeries_root {γ : ℝ} {M : ℕ → ℝ} (hM : IsMPMomentRecurrence γ M) :
    mpJacobiSeries γ M 0=1+PowerSeries.X*(mpJacobiSeries γ M 0+mpJacobiSeries γ M 1) := by
  have ht : mpRecurrenceTailSeries M=mpRecurrenceSeries M+
      PowerSeries.C γ*PowerSeries.X*mpRecurrenceTailSeries M*mpRecurrenceSeries M := by
    calc
      mpRecurrenceTailSeries M=PowerSeries.C (1-γ)*mpRecurrenceSeries M+
          PowerSeries.C γ*(mpRecurrenceSeries M)^2 := mpRecurrenceTailSeries_eq hM
      _=_ := by
        simp only [mpRecurrenceSeries_shift hM.1,map_sub,map_one]
        ring
  simp only [mpJacobiSeries_zero]
  calc
    mpRecurrenceSeries M=1+PowerSeries.X*mpRecurrenceTailSeries M := mpRecurrenceSeries_shift hM.1
    _=1+PowerSeries.X*(mpRecurrenceSeries M+mpJacobiSeries γ M 1) := by
      conv_lhs => rw [ht]
      simp only [mpJacobiSeries,pow_one]

/-- Every positive basis index has the correct Jacobi transition. -/
theorem mpJacobiSeries_step {γ : ℝ} {M : ℕ → ℝ} (hM : IsMPMomentRecurrence γ M) (j : ℕ) :
    mpJacobiSeries γ M (j+1)=PowerSeries.X*(mpJacobiSeries γ M (j+2)+
      PowerSeries.C (1+γ)*mpJacobiSeries γ M (j+1)+PowerSeries.C γ*mpJacobiSeries γ M j) := by
  have ht := mpRecurrenceTailSeries_quadratic hM
  have he := congrArg (fun T : PowerSeries ℝ =>
    PowerSeries.C (γ^(j+1))*PowerSeries.X^(j+1)*(mpRecurrenceTailSeries M)^j*mpRecurrenceSeries M*T) ht
  simp only [mpJacobiSeries,pow_succ,map_mul] at he ⊢
  linear_combination he

@[simp] theorem mpJacobiSeries_constantCoeff (γ : ℝ) {M : ℕ → ℝ}
    (hM0 : M 0=1) (j : ℕ) :
    PowerSeries.coeff 0 (mpJacobiSeries γ M j)=if j=0 then 1 else 0 := by
  cases j with
  | zero => simp [mpRecurrenceSeries,hM0]
  | succ j =>
    simp [mpJacobiSeries,pow_succ,PowerSeries.coeff_mul]

end EllipsoidFitting.Graph.MPInverse

end

/-! ## `weighted_binomial_bound` -/

section

/-! # The sharp weighted binomial envelope for leading MP partitions

The square-binomial envelope has the exact MP upper-edge exponential
base, rather than an unrelated absolute constant to the trace length.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

theorem mp_weighted_binomial_square_sum_le (k : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) :
    (∑ C∈Finset.range (k+1),(k.choose C : ℝ)^2*γ^C) ≤
      (1+Real.sqrt γ)^(2*k) := by
  have hs := Real.sqrt_nonneg γ
  have hsq := Real.sq_sqrt hγ
  have hterm (C : ℕ) : (k.choose C : ℝ)^2*γ^C=
      ((k.choose C : ℝ)*(Real.sqrt γ)^C)^2 := by
    rw [mul_pow,←pow_mul,show C*2=2*C by omega,pow_mul,hsq]
  have hbin : (∑ C∈Finset.range (k+1),(k.choose C : ℝ)*(Real.sqrt γ)^C)=
      (1+Real.sqrt γ)^k := by
    simpa only [one_pow,mul_one,one_mul,mul_comm,add_comm] using (add_pow (Real.sqrt γ) 1 k).symm
  calc
    _=∑ C∈Finset.range (k+1),((k.choose C : ℝ)*(Real.sqrt γ)^C)^2 :=
      Finset.sum_congr rfl (fun C _ => hterm C)
    _ ≤ (∑ C∈Finset.range (k+1),(k.choose C : ℝ)*(Real.sqrt γ)^C)^2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg (fun C _ => by positivity)
    _=_ := by rw [hbin,←pow_mul,show k*2=2*k by omega]

end EllipsoidFitting.Graph.CompressedLiftGram

end
