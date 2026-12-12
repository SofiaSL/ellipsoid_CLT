import graph.mp.weighted_binomial_bound
import graph.mp.orthogonal_window_criterion
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Series coefficient support

This module collects the following parts, each in its own section:

- `recurrence_functional_identity`: MP convolution moments equal the canonical orthogonal functional
- `cyclic_root_series`: Cyclic rooting removes the spurious constant mode of core powers
- `jacobi_coefficient_bessel`: A complete ordinary signed MP coefficient response satisfies Bessel in the clean core mode. In particular this functional has no cyclic k factor; the original coupled source moments use ordinary coeff
- `jacobi_clean_tensor_bound`: Local clean-index tensors have only a polynomial cutoff cost per incident clean cell. Each original polynomial is evaluated with all its signs before this square-sum bound.
- `paired_core_bessel`: A genuinely coupled signed pair of MP coefficient functionals. The shared clean-core mode is summed jointly before Cauchy--Schwarz.
- `series_coefficient_support`: Ordinary signed responses have exact finite support in their clean mode. This permits completing affine length fibers without introducing any coefficient norm or an artificial boundary term.
-/

/-! ## `recurrence_functional_identity` -/

section

/-! # MP convolution moments equal the canonical orthogonal functional

The proof compares the complete Jacobi transition family coefficient by
coefficient. It requires only the exact convolution identity, not any
unproved orthogonality, limiting moment estimate, or spectral statement.
-/

open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MPInverse

noncomputable def mpJacobiPolynomialMoment (γ : ℝ) (n j : ℕ) : ℝ :=
  mpMomentFunctional γ (X^n*mpMonicOrthogonal γ j)

@[simp] theorem mpJacobiPolynomialMoment_initial (γ : ℝ) (j : ℕ) :
    mpJacobiPolynomialMoment γ 0 j=if j=0 then 1 else 0 := by
  simp [mpJacobiPolynomialMoment]

theorem mpJacobiPolynomialMoment_root (γ : ℝ) (n : ℕ) :
    mpJacobiPolynomialMoment γ (n+1) 0=
      mpJacobiPolynomialMoment γ n 0+mpJacobiPolynomialMoment γ n 1 := by
  have hid : (X : ℝ[X])^(n+1)*mpMonicOrthogonal γ 0=
      X^n*mpMonicOrthogonal γ 0+X^n*mpMonicOrthogonal γ 1 := by
    simp only [mpMonicOrthogonal_zero,mpMonicOrthogonal_one,pow_succ,map_one]
    ring
  simp only [mpJacobiPolynomialMoment,hid,map_add]

theorem mpJacobiPolynomialMoment_step (γ : ℝ) (n j : ℕ) :
    mpJacobiPolynomialMoment γ (n+1) (j+1)=
      mpJacobiPolynomialMoment γ n (j+2)+(1+γ)*mpJacobiPolynomialMoment γ n (j+1)+
        γ*mpJacobiPolynomialMoment γ n j := by
  have hid : (X : ℝ[X])^(n+1)*mpMonicOrthogonal γ (j+1)=
      X^n*mpMonicOrthogonal γ (j+2)+C (1+γ)*(X^n*mpMonicOrthogonal γ (j+1))+
        C γ*(X^n*mpMonicOrthogonal γ j) := by
    rw [mpMonicOrthogonal_add_two,pow_succ]
    ring
  unfold mpJacobiPolynomialMoment
  rw [hid,map_add,map_add,mpMomentFunctional_C_mul,mpMomentFunctional_C_mul]

/-- All entries of the Jacobi generating family are identified, not only
its root entry. This keeps the induction closed without an analytic limit. -/
theorem mpJacobiSeries_coeff_eq_polynomialMoment {γ : ℝ} {M : ℕ → ℝ}
    (hM : IsMPMomentRecurrence γ M) (n j : ℕ) :
    PowerSeries.coeff n (mpJacobiSeries γ M j)=mpJacobiPolynomialMoment γ n j := by
  induction n generalizing j with
  | zero => rw [mpJacobiSeries_constantCoeff γ hM.1,mpJacobiPolynomialMoment_initial]
  | succ n ih =>
    cases j with
    | zero =>
      have hh := congrArg (PowerSeries.coeff (n+1)) (mpJacobiSeries_root hM)
      simp only [map_add,PowerSeries.coeff_one,show n+1≠0 by omega,ite_false,
        zero_add,PowerSeries.coeff_succ_X_mul,ih] at hh
      exact hh.trans (mpJacobiPolynomialMoment_root γ n).symm
    | succ j =>
      have hh := congrArg (PowerSeries.coeff (n+1)) (mpJacobiSeries_step hM j)
      rw [PowerSeries.coeff_succ_X_mul,map_add,map_add,PowerSeries.coeff_C_mul,
        PowerSeries.coeff_C_mul] at hh
      simp only [ih] at hh
      exact hh.trans (mpJacobiPolynomialMoment_step γ n j).symm

/-- Exact NC/MP convolution moments feed directly into the orthogonal
functional, preserving every polynomial coefficient sign. -/
theorem mpRecurrence_monomial_eq_functional {γ : ℝ} {M : ℕ → ℝ}
    (hM : IsMPMomentRecurrence γ M) (n : ℕ) :
    M n=mpMomentFunctional γ (X^n) := by
  simpa only [mpJacobiSeries_zero,mpRecurrenceSeries,PowerSeries.coeff_mk,
    mpJacobiPolynomialMoment,mpMonicOrthogonal_zero,mul_one] using
    mpJacobiSeries_coeff_eq_polynomialMoment hM n 0

/-- The polynomial moment sum has exact Jacobi cancellations. -/
theorem mpRecurrence_polynomial_eq_functional {γ : ℝ} {M : ℕ → ℝ}
    (hM : IsMPMomentRecurrence γ M) (p : ℝ[X]) :
    (∑ n∈Finset.range (p.natDegree+1),p.coeff n*M n)=mpMomentFunctional γ p := by
  conv_rhs => rw [p.as_sum_range]
  simp only [map_sum,←Polynomial.C_mul_X_pow_eq_monomial,mpMomentFunctional_C_mul,
    mpRecurrence_monomial_eq_functional hM]

end EllipsoidFitting.Graph.MPInverse

end

/-! ## `cyclic_root_series` -/

section

/-! # Cyclic rooting removes the spurious constant mode of core powers

These identities retain the exact factor k from marking a cyclic trace.
They apply to the literal formal MP series; no graph rotation or core
reconstruction count is assumed here.
-/

open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MPInverse

noncomputable def mpCoreTreeSeries (M : ℕ → ℝ) : PowerSeries ℝ :=
  PowerSeries.X*mpRecurrenceTailSeries M

/-- Exact inverse boundary polynomial of the root moment series. -/
theorem mpRecurrenceSeries_root_inverse {γ : ℝ} {M : ℕ → ℝ}
    (hM : IsMPMomentRecurrence γ M) :
    mpRecurrenceSeries M*(1-PowerSeries.X-
      PowerSeries.C γ*PowerSeries.X^2*mpRecurrenceTailSeries M)=1 := by
  have hh := mpJacobiSeries_root hM
  simp only [mpJacobiSeries,pow_zero,pow_one,map_one,one_mul,mul_one] at hh
  linear_combination hh

/-- An unrooted tree-power kernel is an exact difference of three Jacobi
series. The two shifted terms must remain signed until cyclic rooting. -/
theorem mpCoreTreeSeries_pow_mul_parameter {γ : ℝ} {M : ℕ → ℝ}
    (hM : IsMPMomentRecurrence γ M) (j : ℕ) :
    PowerSeries.C (γ^j)*(mpCoreTreeSeries M)^j=
      mpJacobiSeries γ M j-PowerSeries.X*mpJacobiSeries γ M j-
        PowerSeries.X*mpJacobiSeries γ M (j+1) := by
  calc
    _=(PowerSeries.C (γ^j)*(mpCoreTreeSeries M)^j)*
      (mpRecurrenceSeries M*(1-PowerSeries.X-
        PowerSeries.C γ*PowerSeries.X^2*mpRecurrenceTailSeries M)) := by
          rw [mpRecurrenceSeries_root_inverse hM,mul_one]
    _=_ := by
      simp only [mpJacobiSeries,mpCoreTreeSeries,mul_pow,pow_succ,map_mul]
      ring

theorem mpCoreTreeSeries_succ_coeff {γ : ℝ} {M : ℕ → ℝ}
    (hM : IsMPMomentRecurrence γ M) (n j : ℕ) :
    γ^j*PowerSeries.coeff (n+1) ((mpCoreTreeSeries M)^j)=
      mpMomentFunctional γ (X^n*((X-1)*mpMonicOrthogonal γ j-
        mpMonicOrthogonal γ (j+1))) := by
  have hh := congrArg (PowerSeries.coeff (n+1))
    (mpCoreTreeSeries_pow_mul_parameter hM j)
  simp only [PowerSeries.coeff_C_mul,map_sub,PowerSeries.coeff_succ_X_mul,
    mpJacobiSeries_coeff_eq_polynomialMoment hM,mpJacobiPolynomialMoment] at hh
  have hp : (X : ℝ[X])^n*((X-1)*mpMonicOrthogonal γ j-mpMonicOrthogonal γ (j+1))=
      X^(n+1)*mpMonicOrthogonal γ j-X^n*mpMonicOrthogonal γ j-
        X^n*mpMonicOrthogonal γ (j+1) := by rw [pow_succ];ring
  rw [hp,map_sub,map_sub]
  exact hh

/-- The same signed polynomial coefficients with their literal k rooting
factor become a genuine derivative functional. No p(0)/X term is created. -/
theorem mpCoreTreeSeries_rooted_polynomial_functional {γ : ℝ} {M : ℕ → ℝ}
    (hM : IsMPMomentRecurrence γ M) (p : ℝ[X]) (j : ℕ) :
    (∑ k∈Finset.range (p.natDegree+1),(k : ℝ)*p.coeff k*
      (γ^j*PowerSeries.coeff k ((mpCoreTreeSeries M)^j)))=
      mpMomentFunctional γ (p.derivative*((X-1)*mpMonicOrthogonal γ j-
        mpMonicOrthogonal γ (j+1))) := by
  let R := (X-1)*mpMonicOrthogonal γ j-mpMonicOrthogonal γ (j+1)
  have hder : p.derivative=∑ k∈Finset.range (p.natDegree+1),
      C (p.coeff k*(k : ℝ))*X^(k-1) := by
    conv_lhs => rw [p.as_sum_range]
    simp only [map_sum,derivative_C_mul_X_pow,←C_mul_X_pow_eq_monomial]
  rw [hder,Finset.sum_mul,map_sum]
  apply Finset.sum_congr rfl
  intro k _
  cases k with
  | zero => simp
  | succ k =>
    rw [mpCoreTreeSeries_succ_coeff hM]
    simp only [Nat.add_sub_cancel,mul_assoc,mpMomentFunctional_C_mul]
    ring

/-- The true first Jacobi diagonal cancels the remaining boundary term at
positive core degree. -/
theorem mpMonicOrthogonal_cyclic_root_kernel (γ : ℝ) (j : ℕ) :
    (X-1)*mpMonicOrthogonal γ (j+1)-mpMonicOrthogonal γ (j+2)=
      C γ*(mpMonicOrthogonal γ (j+1)+mpMonicOrthogonal γ j) := by
  rw [mpMonicOrthogonal_add_two]
  simp only [map_add,map_one]
  ring

end EllipsoidFitting.Graph.MPInverse

end

/-! ## `jacobi_coefficient_bessel` -/

section

/-! A complete ordinary signed MP coefficient response satisfies Bessel
in the clean core mode. In particular this functional has no cyclic k
factor; the original coupled source moments use ordinary coefficients. -/
open Polynomial
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MPInverse

noncomputable def mpSeriesCoefficientFunctional (p : ℝ[X]) (S : PowerSeries ℝ) : ℝ:=
  ∑k ∈ Finset.range (p.natDegree+1),p.coeff k*PowerSeries.coeff k S

 theorem mpSeriesCoefficientFunctional_C_mul (p : ℝ[X]) (S : PowerSeries ℝ) (a : ℝ) :
    mpSeriesCoefficientFunctional p (PowerSeries.C a*S)=a*mpSeriesCoefficientFunctional p S:=by
  unfold mpSeriesCoefficientFunctional
  simp only [PowerSeries.coeff_C_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

 theorem mpSeriesCoefficientFunctional_jacobi {γ : ℝ} {M : ℕ → ℝ}
    (hM : IsMPMomentRecurrence γ M) (p : ℝ[X]) (j : ℕ) :
    mpSeriesCoefficientFunctional p (mpJacobiSeries γ M j)=
      mpMomentFunctional γ (p*mpMonicOrthogonal γ j):=by
  unfold mpSeriesCoefficientFunctional
  simp_rw [mpJacobiSeries_coeff_eq_polynomialMoment hM,mpJacobiPolynomialMoment]
  conv_rhs=>rw [p.as_sum_range]
  simp only [Finset.sum_mul,map_sum,←C_mul_X_pow_eq_monomial,mul_assoc,mpMomentFunctional_C_mul]

 theorem mpSeriesCoefficientFunctional_core_monic {γ : ℝ} {M : ℕ → ℝ}
    (hM : IsMPMomentRecurrence γ M) (p : ℝ[X]) (j : ℕ) :
    γ^j*mpSeriesCoefficientFunctional p (mpRecurrenceSeries M*(mpCoreTreeSeries M)^j)=
      mpMomentFunctional γ (p*mpMonicOrthogonal γ j):=by
  have he : mpJacobiSeries γ M j=
      PowerSeries.C (γ^j)*(mpRecurrenceSeries M*(mpCoreTreeSeries M)^j):=by
    unfold mpJacobiSeries mpCoreTreeSeries
    rw [mul_pow]
    ring
  rw [←mpSeriesCoefficientFunctional_C_mul,←he]
  exact mpSeriesCoefficientFunctional_jacobi hM p j

 theorem mpSeriesCoefficientFunctional_core_bessel {γ : ℝ} {M : ℕ → ℝ}
    (hγ : 0 < γ) (hM : IsMPMomentRecurrence γ M) (p : ℝ[X]) (S : Finset ℕ) :
    (∑j ∈ S,γ^j*(mpSeriesCoefficientFunctional p (mpRecurrenceSeries M*(mpCoreTreeSeries M)^j))^2) ≤
      mpMomentFunctional γ (p^2):=by
  have hterm (j : ℕ) :
      γ^j*(mpSeriesCoefficientFunctional p (mpRecurrenceSeries M*(mpCoreTreeSeries M)^j))^2=
        (mpMomentFunctional γ (p*mpMonicOrthogonal γ j))^2/γ^j:=by
    rw [←mpSeriesCoefficientFunctional_core_monic hM p j,mul_pow]
    field_simp [(pow_pos hγ j).ne']
  simp_rw [hterm]
  exact mpMomentFunctional_monic_bessel hγ p S

 theorem mpSeriesCoefficientFunctional_propagator_core_bessel {γ : ℝ} {M : ℕ → ℝ}
    (hγ : 0 < γ) (hγ1 : γ ≤ 3/4) (hM : IsMPMomentRecurrence γ M) (n : ℕ) (S : Finset ℕ) :
    (∑j ∈ S,γ^j*(mpSeriesCoefficientFunctional (mpOrthogonal γ n)
      (mpRecurrenceSeries M*(mpCoreTreeSeries M)^j))^2) ≤4*γ^n:=
  (mpSeriesCoefficientFunctional_core_bessel hγ hM _ S).trans
    (mpMomentFunctional_propagator_square_le hγ.le hγ1 n)

end EllipsoidFitting.Graph.MPInverse

end

/-! ## `jacobi_clean_tensor_bound` -/

section

/-! Local clean-index tensors have only a polynomial cutoff cost per
incident clean cell. Each original polynomial is evaluated with all its
signs before this square-sum bound. -/
open Polynomial
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MPInverse

 theorem mpSeriesCoefficientFunctional_core_mode_sq_le {γ : ℝ} {M : ℕ → ℝ}
    (hγ : 0 < γ) (hM : IsMPMomentRecurrence γ M) (p : ℝ[X]) (j : ℕ) :
    γ^j*(mpSeriesCoefficientFunctional p (mpRecurrenceSeries M*(mpCoreTreeSeries M)^j))^2 ≤
      mpMomentFunctional γ (p^2):=by
  simpa only [Finset.sum_singleton] using mpSeriesCoefficientFunctional_core_bessel hγ hM p {j}

 theorem mpSeriesCoefficientFunctional_core_mode_array_sq_le {A : Type} [Fintype A]
    {γ : ℝ} {M : ℕ → ℝ} (hγ : 0 < γ) (hM : IsMPMomentRecurrence γ M)
    (p : ℝ[X]) (mode : A → ℕ) :
    (∑a : A,γ^(mode a)*(mpSeriesCoefficientFunctional p
      (mpRecurrenceSeries M*(mpCoreTreeSeries M)^(mode a)))^2) ≤
        (Fintype.card A : ℝ)*mpMomentFunctional γ (p^2):=by
  calc
    _≤∑_a : A,mpMomentFunctional γ (p^2):=by
      apply Finset.sum_le_sum
      intro a _
      exact mpSeriesCoefficientFunctional_core_mode_sq_le hγ hM p (mode a)
    _=_:=by simp

 theorem mpSeriesCoefficientFunctional_clean_tensor_sq_le {γ : ℝ} {M : ℕ → ℝ}
    (hγ : 0 < γ) (hM : IsMPMomentRecurrence γ M) (p : ℝ[X]) (s L : ℕ) :
    (∑r : Fin s → Fin (L+1),γ^(∑i : Fin s,(r i).val)*
      (mpSeriesCoefficientFunctional p (mpRecurrenceSeries M*
        (mpCoreTreeSeries M)^(∑i : Fin s,(r i).val)))^2) ≤
      ((L+1 : ℝ)^s)*mpMomentFunctional γ (p^2):=by
  have h:=mpSeriesCoefficientFunctional_core_mode_array_sq_le hγ hM p
    (fun r : Fin s → Fin (L+1)=>∑i : Fin s,(r i).val)
  simpa only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_add,Nat.cast_one] using h

 theorem mpSeriesCoefficientFunctional_propagator_clean_tensor_sq_le {γ : ℝ} {M : ℕ → ℝ}
    (hγ : 0 < γ) (hγ1 : γ ≤ 3/4) (hM : IsMPMomentRecurrence γ M) (n s L : ℕ) :
    (∑r : Fin s → Fin (L+1),γ^(∑i : Fin s,(r i).val)*
      (mpSeriesCoefficientFunctional (mpOrthogonal γ n) (mpRecurrenceSeries M*
        (mpCoreTreeSeries M)^(∑i : Fin s,(r i).val)))^2) ≤
      ((L+1 : ℝ)^s)*(4*γ^n):=
  (mpSeriesCoefficientFunctional_clean_tensor_sq_le hγ hM _ s L).trans
    (mul_le_mul_of_nonneg_left (mpMomentFunctional_propagator_square_le hγ.le hγ1 n) (by positivity))

end EllipsoidFitting.Graph.MPInverse

end

/-! ## `paired_core_bessel` -/

section

/-! A genuinely coupled signed pair of MP coefficient functionals.
The shared clean-core mode is summed jointly before Cauchy--Schwarz. -/
open Polynomial
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MPInverse

 theorem finite_weighted_pair_square_le {A : Type} (S : Finset A) (w a b : A → ℝ)
    (hw : ∀i ∈ S,0 ≤ w i) :
    (∑i ∈ S,w i*a i*b i)^2 ≤ (∑i ∈ S,w i*(a i)^2)*(∑i ∈ S,w i*(b i)^2):=by
  have hc:=Finset.sum_mul_sq_le_sq_mul_sq S (fun i=>Real.sqrt (w i)*a i) (fun i=>Real.sqrt (w i)*b i)
  have he : (∑i ∈ S,Real.sqrt (w i)*a i*(Real.sqrt (w i)*b i))=∑i ∈ S,w i*a i*b i:=by
    apply Finset.sum_congr rfl
    intro i hi
    calc
      _=(Real.sqrt (w i))^2*(a i*b i):=by ring
      _=_:=by rw [Real.sq_sqrt (hw i hi)];ring
  have ha : (∑i ∈ S,(Real.sqrt (w i)*a i)^2)=∑i ∈ S,w i*(a i)^2:=by
    apply Finset.sum_congr rfl
    intro i hi
    rw [mul_pow,Real.sq_sqrt (hw i hi)]
  have hb : (∑i ∈ S,(Real.sqrt (w i)*b i)^2)=∑i ∈ S,w i*(b i)^2:=by
    apply Finset.sum_congr rfl
    intro i hi
    rw [mul_pow,Real.sq_sqrt (hw i hi)]
  rw [he,ha,hb] at hc
  exact hc

 theorem mpSeriesCoefficientFunctional_paired_core_sq_le {γ : ℝ} {M : ℕ → ℝ}
    (hγ : 0 < γ) (hM : IsMPMomentRecurrence γ M) (p q : ℝ[X]) (S : Finset ℕ) :
    (∑j ∈ S,γ^j*mpSeriesCoefficientFunctional p (mpRecurrenceSeries M*(mpCoreTreeSeries M)^j)*
      mpSeriesCoefficientFunctional q (mpRecurrenceSeries M*(mpCoreTreeSeries M)^j))^2 ≤
        mpMomentFunctional γ (p^2)*mpMomentFunctional γ (q^2):=by
  have hpair:=finite_weighted_pair_square_le S (fun j=>γ^j)
    (fun j=>mpSeriesCoefficientFunctional p (mpRecurrenceSeries M*(mpCoreTreeSeries M)^j))
    (fun j=>mpSeriesCoefficientFunctional q (mpRecurrenceSeries M*(mpCoreTreeSeries M)^j))
    (fun j _=>pow_nonneg hγ.le j)
  exact hpair.trans (mul_le_mul (mpSeriesCoefficientFunctional_core_bessel hγ hM p S)
    (mpSeriesCoefficientFunctional_core_bessel hγ hM q S)
    (Finset.sum_nonneg (fun j _=>mul_nonneg (pow_nonneg hγ.le j) (sq_nonneg _)))
    (mpMomentFunctional_square_nonneg hγ.le p))

end EllipsoidFitting.Graph.MPInverse

end

/-! ## `series_coefficient_support` -/

section

/-! Ordinary signed responses have exact finite support in their clean
mode. This permits completing affine length fibers without introducing
any coefficient norm or an artificial boundary term. -/
open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MPInverse

 theorem independent_gap_mode_normal_form (T : PowerSeries ℝ) (j : ℕ) :
    T*(PowerSeries.X*T)^j=PowerSeries.X^j*T^(j+1):=by
  rw [mul_pow,pow_succ]
  ring

 theorem mpSeriesCoefficientFunctional_independent_gap_mode_eq_zero
    (p : ℝ[X]) (T : PowerSeries ℝ) (j : ℕ) (hj : p.natDegree< j) :
    mpSeriesCoefficientFunctional p (T*(PowerSeries.X*T)^j)=0:=by
  rw [independent_gap_mode_normal_form]
  unfold mpSeriesCoefficientFunctional
  apply Finset.sum_eq_zero
  intro k hk
  have hkl : k< p.natDegree+1:=Finset.mem_range.mp hk
  have hnot : ¬j≤ k:=by omega
  rw [PowerSeries.coeff_X_pow_mul',ite_eq_right hnot,mul_zero]

end EllipsoidFitting.Graph.MPInverse

end
