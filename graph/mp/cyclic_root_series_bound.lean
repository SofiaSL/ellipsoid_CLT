import graph.mp.divided_difference_square
import graph.finite.mp.logarithmic_ratio
import graph.mp.orthogonal_window_criterion
import graph.mp.divided_difference_mixed_nodes
import graph.mp.series_coefficient_support

/-!
# Cyclic root series bound

This module collects the following parts, each in its own section:

- `divided_difference_scaling`: Exact finite-scale divided differences
- `orthogonal_derivative_bound`: Genuine detector derivatives retain MP variance decay
- `orthogonal_derivative_insertions`: Cyclic detector derivatives with actual MP basis insertions
- `cyclic_root_series_bound`: Variance compensation in the literal even cyclic MP series
-/

/-! ## `divided_difference_scaling` -/

section

/-! # Exact finite-scale divided differences

The original finite feature scale is retained before any signed sum.
Each genuine quotient consumes exactly one inverse scale factor. The
identities allow repeated nodes and do not need a nonzero scale until
rewriting the scalar factor as a natural power with subtracted degree.
-/

open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MPDividedDifference
open MPInverse

theorem differenceAt_comp_linear (t x : ℝ) (p : ℝ[X]) :
    differenceAt x (p.comp (C t*X))=
      C t*(differenceAt (t*x) p).comp (C t*X) := by
  apply differenceAt_unique
  have hlinear : (X-C (t*x) : ℝ[X]).comp (C t*X)=C t*(X-C x) := by
    simp only [sub_comp,X_comp,Polynomial.C_mul,mul_comp,C_comp]
    ring
  calc
    _=((X-C (t*x))*differenceAt (t*x) p).comp (C t*X) := by
      rw [mul_comp,hlinear]
      ring
    _=(p-C (p.eval (t*x))).comp (C t*X) := by
      rw [differenceAt_mul_identity]
    _=_ := by
      simp only [sub_comp,C_comp,eval_comp,eval_mul,eval_C,eval_X]

theorem iteratedDifference_comp_linear (t : ℝ) (xs : List ℝ) (p : ℝ[X]) :
    iteratedDifference xs (p.comp (C t*X))=
      C (t^xs.length)*(iteratedDifference (xs.map (fun x => t*x)) p).comp (C t*X) := by
  induction xs generalizing p with
  | nil => simp only [iteratedDifference,LinearMap.id_apply,List.length_nil,
      List.map_nil,pow_zero,Polynomial.C_1,one_mul]
  | cons x xs ih =>
    change iteratedDifference xs (differenceAt x (p.comp (C t*X)))=_
    rw [differenceAt_comp_linear,iteratedDifference_C_mul,ih]
    simp only [List.length_cons,List.map_cons,iteratedDifference,LinearMap.comp_apply]
    rw [pow_succ,Polynomial.C_mul]
    ring

/-- Exact factor, valid even when the requested quotient order exceeds
its polynomial degree. No truncated subtraction is used here. -/
theorem finiteMPOrthogonal_iteratedDifference (a γ : ℝ) (n : ℕ) (xs : List ℝ) :
    iteratedDifference xs (finiteMPOrthogonal a γ n)=
      C (a^n*(a⁻¹)^xs.length)*
        (iteratedDifference (xs.map (fun x => a⁻¹*x)) (mpOrthogonal (γ/a) n)).comp (C a⁻¹*X) := by
  rw [finiteMPOrthogonal,iteratedDifference_C_mul,iteratedDifference_comp_linear,
    Polynomial.C_mul]
  ring

theorem finiteMPOrthogonal_square_iteratedDifference (a γ : ℝ) (n : ℕ) (xs : List ℝ) :
    iteratedDifference xs ((finiteMPOrthogonal a γ n)^2)=
      C (a^(2*n)*(a⁻¹)^xs.length)*
        (iteratedDifference (xs.map (fun x => a⁻¹*x)) ((mpOrthogonal (γ/a) n)^2)).comp (C a⁻¹*X) := by
  rw [finiteMPOrthogonal,mul_pow,←Polynomial.pow_comp,←Polynomial.C_pow,
    iteratedDifference_C_mul,iteratedDifference_comp_linear]
  rw [←pow_mul,show n*2=2*n by omega,Polynomial.C_mul]
  ring

theorem finiteScale_quotient_factor {a : ℝ} (ha : a ≠ 0) {n r : ℕ} (hr : r ≤ n) :
    a^n*(a⁻¹)^r=a^(n-r) := by
  rw [inv_pow,←pow_sub₀ a ha hr]

theorem finiteMPOrthogonal_iteratedDifference_of_order_le {a : ℝ} (ha : a ≠ 0)
    (γ : ℝ) (n : ℕ) (xs : List ℝ) (hr : xs.length ≤ n) :
    iteratedDifference xs (finiteMPOrthogonal a γ n)=
      C (a^(n-xs.length))*
        (iteratedDifference (xs.map (fun x => a⁻¹*x)) (mpOrthogonal (γ/a) n)).comp (C a⁻¹*X) := by
  rw [finiteMPOrthogonal_iteratedDifference,finiteScale_quotient_factor ha hr]

theorem finiteMPOrthogonal_square_iteratedDifference_of_order_le {a : ℝ} (ha : a ≠ 0)
    (γ : ℝ) (n : ℕ) (xs : List ℝ) (hr : xs.length ≤ 2*n) :
    iteratedDifference xs ((finiteMPOrthogonal a γ n)^2)=
      C (a^(2*n-xs.length))*
        (iteratedDifference (xs.map (fun x => a⁻¹*x)) ((mpOrthogonal (γ/a) n)^2)).comp (C a⁻¹*X) := by
  rw [finiteMPOrthogonal_square_iteratedDifference,finiteScale_quotient_factor ha hr]

/-- The literal finite square-branch sum at the original scale. Each
branch still has precisely the original scaled node list. -/
theorem finiteMPOrthogonal_square_difference_expansion (a γ : ℝ) (n : ℕ)
    (xs : List ℝ) (y : ℝ) :
    (iteratedDifference xs ((finiteMPOrthogonal a γ n)^2)).eval y=
      (a^(2*n)*(a⁻¹)^xs.length)*
        ∑ b : SquareDifferenceBranch (xs.map (fun x => a⁻¹*x)) n,
          mpSquareBranchValue (γ/a) (xs.map (fun x => a⁻¹*x)) n b (a⁻¹*y) := by
  rw [finiteMPOrthogonal_square_iteratedDifference]
  simp only [eval_mul,eval_C,eval_comp,eval_X]
  rw [mpIteratedDifference_square_expansion]

end EllipsoidFitting.Graph.MPDividedDifference

end

/-! ## `orthogonal_derivative_bound` -/

section

/-! # Genuine detector derivatives retain MP variance decay

The derivative is obtained from the repeated-node quotient identity.
The square derivative has a literal three-mode convolution, so cyclic
root weights can be kept signed before applying the moment functional.
-/

open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MPInverse
open MPDividedDifference

theorem mpOrthogonal_derivative_convolution (γ : ℝ) (n : ℕ) :
    (mpOrthogonal γ (n+1)).derivative=
      ∑ i∈Finset.range (n+1),mpOrthogonal γ i*mpOrthogonal γ (n-i) := by
  apply Polynomial.funext
  intro x
  rw [←differenceAt_eval_self,mpOrthogonal_difference_eval_convolution]
  simp only [Polynomial.eval_finsetSum,Polynomial.eval_mul]

theorem mpOrthogonal_square_derivative_convolution (γ : ℝ) (n : ℕ) :
    ((mpOrthogonal γ (n+1))^2).derivative=
      C (2 : ℝ)*∑ i∈Finset.range (n+1),
        mpOrthogonal γ (n+1)*(mpOrthogonal γ i*mpOrthogonal γ (n-i)) := by
  rw [pow_two,Polynomial.derivative_mul]
  simp_rw [mpOrthogonal_derivative_convolution]
  have hl : (∑ i∈Finset.range (n+1),mpOrthogonal γ i*mpOrthogonal γ (n-i))*
      mpOrthogonal γ (n+1)=∑ i∈Finset.range (n+1),
        mpOrthogonal γ (n+1)*(mpOrthogonal γ i*mpOrthogonal γ (n-i)) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hl,Finset.mul_sum,Polynomial.C_ofNat]
  ring

theorem mpMomentFunctional_square_derivative_abs_le {γ : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (n : ℕ) :
    |mpMomentFunctional γ (((mpOrthogonal γ (n+1))^2).derivative)| ≤
      2*((n+1 : ℕ) : ℝ)*((2*n+2 : ℕ) : ℝ)^3*(Real.sqrt γ)^(2*n+1) := by
  have ht (i : ℕ) (hi : i∈Finset.range (n+1)) :
      |mpMomentFunctional γ
        (mpOrthogonal γ (n+1)*(mpOrthogonal γ i*mpOrthogonal γ (n-i)))| ≤
          ((2*n+2 : ℕ) : ℝ)^3*(Real.sqrt γ)^(2*n+1) := by
    have hi' : i ≤ n := by have hh := Finset.mem_range.mp hi;omega
    have hd : n+1+(i+(n-i))=2*n+1 := by omega
    have hb := mpMomentFunctional_propagator_list_abs_le γ hγ hγ1 [n+1,i,n-i]
    simpa only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
      List.sum_cons,List.sum_nil,Nat.add_zero,List.length_cons,List.length_nil,hd,
      show 1+(2*n+1)=2*n+2 by omega] using hb
  rw [mpOrthogonal_square_derivative_convolution,mpMomentFunctional_C_mul,map_sum,
    abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ ≤ 2*(∑ i∈Finset.range (n+1),|mpMomentFunctional γ
        (mpOrthogonal γ (n+1)*(mpOrthogonal γ i*mpOrthogonal γ (n-i)))|) :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
    _ ≤ 2*(∑ _i∈Finset.range (n+1),
        ((2*n+2 : ℕ) : ℝ)^3*(Real.sqrt γ)^(2*n+1)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum ht) (by norm_num)
    _=_ := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul];ring

/-- Exact derivative scaling; the finite parameter a is retained. -/
theorem finiteMPOrthogonal_derivative (a γ : ℝ) (n : ℕ) :
    (finiteMPOrthogonal a γ n).derivative=
      C (a^n*a⁻¹)*((mpOrthogonal (γ/a) n).derivative).comp (C a⁻¹*X) := by
  rw [finiteMPOrthogonal,Polynomial.derivative_C_mul,Polynomial.derivative_comp,
    Polynomial.derivative_C_mul_X,Polynomial.C_mul]
  ring

theorem finiteMPOrthogonal_square_derivative (a γ : ℝ) (n : ℕ) :
    ((finiteMPOrthogonal a γ n)^2).derivative=
      C (a^(2*n)*a⁻¹)*(((mpOrthogonal (γ/a) n)^2).derivative).comp (C a⁻¹*X) := by
  rw [finiteMPOrthogonal,mul_pow,←Polynomial.pow_comp,←Polynomial.C_pow,
    Polynomial.derivative_C_mul,Polynomial.derivative_comp,Polynomial.derivative_C_mul_X]
  rw [←pow_mul,show n*2=2*n by omega,Polynomial.C_mul]
  ring


/-- The cyclic-root X factor cancels the derivative's inverse scale
exactly, before applying the signed moment functional. -/
theorem finiteMPOrthogonal_X_square_derivative_comp_scale {a : ℝ} (ha : a ≠ 0)
    (γ : ℝ) (n : ℕ) :
    (X*((finiteMPOrthogonal a γ n)^2).derivative).comp (C a*X)=
      C (a^(2*n))*(X*(((mpOrthogonal (γ/a) n)^2).derivative)) := by
  have hp : ((finiteMPOrthogonal a γ n)^2).comp (C a*X)=
      C (a^(2*n))*(mpOrthogonal (γ/a) n)^2 := by
    rw [Polynomial.pow_comp,finiteMPOrthogonal_comp_scale ha,mul_pow,←Polynomial.C_pow,
      ←pow_mul,show n*2=2*n by omega]
  have h := congrArg Polynomial.derivative hp
  rw [Polynomial.derivative_comp,Polynomial.derivative_C_mul_X,Polynomial.derivative_C_mul] at h
  calc
    _=X*(C a*(((finiteMPOrthogonal a γ n)^2).derivative).comp (C a*X)) := by
      simp only [Polynomial.mul_comp,Polynomial.X_comp]
      ring
    _=X*(C (a^(2*n))*(((mpOrthogonal (γ/a) n)^2).derivative)) := by rw [h]
    _=_ := by ring

end EllipsoidFitting.Graph.MPInverse

end

/-! ## `orthogonal_derivative_insertions` -/

section

/-! # Cyclic detector derivatives with actual MP basis insertions

A fixed positive core degree inserts a true MP basis polynomial. The
literal derivative convolution and positive product rule retain its
variance degree; no attachment multiplicity is assumed here.
-/

open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MPInverse

theorem mpMomentFunctional_propagator_square_derivative_abs_le {γ : ℝ}
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (n m : ℕ) :
    |mpMomentFunctional γ (mpOrthogonal γ m*((mpOrthogonal γ (n+1))^2).derivative)| ≤
      2*((n+1 : ℕ) : ℝ)*((m+2*n+2 : ℕ) : ℝ)^4*(Real.sqrt γ)^(m+2*n+1) := by
  have hc : mpOrthogonal γ m*((mpOrthogonal γ (n+1))^2).derivative=
      C (2 : ℝ)*∑ i∈Finset.range (n+1),
        mpOrthogonal γ m*(mpOrthogonal γ (n+1)*(mpOrthogonal γ i*mpOrthogonal γ (n-i))) := by
    rw [mpOrthogonal_square_derivative_convolution]
    calc
      _=C (2 : ℝ)*(mpOrthogonal γ m*∑ i∈Finset.range (n+1),
          mpOrthogonal γ (n+1)*(mpOrthogonal γ i*mpOrthogonal γ (n-i))) := by ring
      _=_ := by rw [Finset.mul_sum]
  have ht (i : ℕ) (hi : i∈Finset.range (n+1)) :
      |mpMomentFunctional γ (mpOrthogonal γ m*(mpOrthogonal γ (n+1)*
        (mpOrthogonal γ i*mpOrthogonal γ (n-i))))| ≤
          ((m+2*n+2 : ℕ) : ℝ)^4*(Real.sqrt γ)^(m+2*n+1) := by
    have hi' : i ≤ n := by have hh := Finset.mem_range.mp hi;omega
    have hd : m+(n+1+(i+(n-i)))=m+2*n+1 := by omega
    have hb := mpMomentFunctional_propagator_list_abs_le γ hγ hγ1 [m,n+1,i,n-i]
    simpa only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
      List.sum_cons,List.sum_nil,Nat.add_zero,List.length_cons,List.length_nil,hd,
      show 1+(m+2*n+1)=m+2*n+2 by omega] using hb
  rw [hc,mpMomentFunctional_C_mul,map_sum,abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ ≤ 2*(∑ i∈Finset.range (n+1),|mpMomentFunctional γ
        (mpOrthogonal γ m*(mpOrthogonal γ (n+1)*(mpOrthogonal γ i*mpOrthogonal γ (n-i))))|) :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
    _ ≤ 2*(∑ _i∈Finset.range (n+1),
        ((m+2*n+2 : ℕ) : ℝ)^4*(Real.sqrt γ)^(m+2*n+1)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum ht) (by norm_num)
    _=_ := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul];ring

/-- The true MP basis insertion loses only a constant factor. The
variance coefficient in S_(j+1)=U_(j+1)+gamma U_j pays its missing degree. -/
theorem mpMomentFunctional_monic_square_derivative_abs_le {γ : ℝ}
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (n j : ℕ) :
    |mpMomentFunctional γ (mpMonicOrthogonal γ j*((mpOrthogonal γ (n+1))^2).derivative)| ≤
      4*((n+1 : ℕ) : ℝ)*((j+2*n+2 : ℕ) : ℝ)^4*(Real.sqrt γ)^(j+2*n+1) := by
  let s := Real.sqrt γ
  have hs0 : 0 ≤ s := Real.sqrt_nonneg γ
  have hs1 : s ≤ 1 := Real.sqrt_le_one.mpr hγ1
  have hsq : s^2=γ := Real.sq_sqrt hγ
  cases j with
  | zero =>
    have hh := mpMomentFunctional_propagator_square_derivative_abs_le hγ hγ1 n 0
    simp only [mpMonicOrthogonal_zero,mpOrthogonal_zero,one_mul,Nat.zero_add] at hh ⊢
    apply hh.trans
    have hp : 0 ≤ ((n+1 : ℕ) : ℝ)*((2*n+2 : ℕ) : ℝ)^4*
        (Real.sqrt γ)^(2*n+1) := by positivity
    nlinarith
  | succ j =>
    let q := ((mpOrthogonal γ (n+1))^2).derivative
    let A := 2*((n+1 : ℕ) : ℝ)*((j+1+2*n+2 : ℕ) : ℝ)^4*s^(j+1+2*n+1)
    have ha : |mpMomentFunctional γ (mpOrthogonal γ (j+1)*q)| ≤ A :=
      mpMomentFunctional_propagator_square_derivative_abs_le hγ hγ1 n (j+1)
    have hb := mpMomentFunctional_propagator_square_derivative_abs_le hγ hγ1 n j
    have hvar : γ*s^(j+2*n+1) ≤ s^(j+1+2*n+1) := by
      rw [←hsq,←pow_add,show 2+(j+2*n+1)=(j+1+2*n+1)+1 by omega,pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg hs0 _) hs1
    have hpoly : 2*((n+1 : ℕ) : ℝ)*((j+2*n+2 : ℕ) : ℝ)^4 ≤
        2*((n+1 : ℕ) : ℝ)*((j+1+2*n+2 : ℕ) : ℝ)^4 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (show j+2*n+2 ≤ j+1+2*n+2 by omega)) _
    have hb' : γ*|mpMomentFunctional γ (mpOrthogonal γ j*q)| ≤ A := by
      calc
        _ ≤ γ*(2*((n+1 : ℕ) : ℝ)*((j+2*n+2 : ℕ) : ℝ)^4*s^(j+2*n+1)) :=
          mul_le_mul_of_nonneg_left hb hγ
        _=(2*((n+1 : ℕ) : ℝ)*((j+2*n+2 : ℕ) : ℝ)^4)*(γ*s^(j+2*n+1)) := by ring
        _ ≤ A := mul_le_mul hpoly hvar (mul_nonneg hγ (pow_nonneg hs0 _)) (by positivity)
    have htarget : 4*((n+1 : ℕ) : ℝ)*((j+1+2*n+2 : ℕ) : ℝ)^4*s^(j+1+2*n+1)=2*A := by
      dsimp only [A]
      ring
    change |mpMomentFunctional γ (mpMonicOrthogonal γ (j+1)*q)| ≤
      4*((n+1 : ℕ) : ℝ)*((j+1+2*n+2 : ℕ) : ℝ)^4*s^(j+1+2*n+1)
    rw [htarget]
    rw [mpMonicOrthogonal_eq_propagator,add_mul,mul_assoc,map_add,mpMomentFunctional_C_mul]
    calc
      _ ≤ |mpMomentFunctional γ (mpOrthogonal γ (j+1)*q)|+
          |γ*mpMomentFunctional γ (mpOrthogonal γ j*q)| := abs_add_le _ _
      _ ≤ A+A := by rw [abs_mul,abs_of_nonneg hγ];exact add_le_add ha hb'
      _=2*A := by ring

end EllipsoidFitting.Graph.MPInverse

end

/-! ## `cyclic_root_series_bound` -/

section

/-! # Variance compensation in the literal even cyclic MP series

A cycle with 2 ell core steps carries gamma^ell, rather than gamma^(2 ell).
The derivative functional retains exactly the missing variance degree. This
bounds the actual formal series coefficients; graph-family identification
remains a separate combinatorial statement.
-/

open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MPInverse

noncomputable def mpEvenCyclicRootFunctional (γ : ℝ) (M : ℕ → ℝ)
    (p : ℝ[X]) (ell : ℕ) : ℝ :=
  ∑ k∈Finset.range (p.natDegree+1),(k : ℝ)*p.coeff k*
    (γ^ell*PowerSeries.coeff k ((mpCoreTreeSeries M)^(2*ell)))

theorem mpEvenCyclicRootFunctional_compensate {γ : ℝ} {M : ℕ → ℝ}
    (hM : IsMPMomentRecurrence γ M) (p : ℝ[X]) (ell : ℕ) :
    γ^ell*mpEvenCyclicRootFunctional γ M p ell=
      mpMomentFunctional γ (p.derivative*((X-1)*mpMonicOrthogonal γ (2*ell)-
        mpMonicOrthogonal γ (2*ell+1))) := by
  rw [mpEvenCyclicRootFunctional,Finset.mul_sum]
  calc
    _=∑ k∈Finset.range (p.natDegree+1),(k : ℝ)*p.coeff k*
        (γ^(2*ell)*PowerSeries.coeff k ((mpCoreTreeSeries M)^(2*ell))) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [show 2*ell=ell+ell by omega,pow_add]
      ring
    _=_ := mpCoreTreeSeries_rooted_polynomial_functional hM p (2*ell)

theorem mpMomentFunctional_even_cyclic_detector_abs_le {γ : ℝ}
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (n r : ℕ) :
    |mpMomentFunctional γ (((mpOrthogonal γ (n+1))^2).derivative*
      ((X-1)*mpMonicOrthogonal γ (2*(r+1))-mpMonicOrthogonal γ (2*(r+1)+1)))| ≤
      γ^(r+1)*(8*((n+1 : ℕ) : ℝ)*((2*(r+1)+2*n+2 : ℕ) : ℝ)^4*γ^(n+1)) := by
  let s := Real.sqrt γ
  have hs0 : 0 ≤ s := Real.sqrt_nonneg γ
  have hs1 : s ≤ 1 := Real.sqrt_le_one.mpr hγ1
  have hsq : s^2=γ := Real.sq_sqrt hγ
  let L : ℕ := 2*(r+1)+2*n+2
  let K : ℝ := 4*((n+1 : ℕ) : ℝ)*(L : ℝ)^4
  have hK : 0 ≤ K := by positivity
  have heven := mpMomentFunctional_monic_square_derivative_abs_le hγ hγ1 n (2*(r+1))
  have hodd := mpMomentFunctional_monic_square_derivative_abs_le hγ hγ1 n (2*r+1)
  have hpoly : 4*((n+1 : ℕ) : ℝ)*((2*r+1+2*n+2 : ℕ) : ℝ)^4 ≤ K := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by
      exact_mod_cast (show 2*r+1+2*n+2≤ L by dsimp [L];omega)) _
  have hvariance : γ*s^(2*r+1+2*n+1)=γ^(r+1)*γ^(n+1) := by
    have hi : 2*r+1+2*n+1=2*(r+n+1) := by omega
    rw [hi,pow_mul,hsq]
    rw [show r+n+1=r+(n+1) by omega,pow_add,pow_succ γ r]
    ring
  have hvariance' : γ*s^(2*(r+1)+2*n+1)≤γ^(r+1)*γ^(n+1) := by
    rw [show 2*(r+1)+2*n+1=(2*r+1+2*n+1)+1 by omega,pow_succ]
    calc
      _=(γ*s^(2*r+1+2*n+1))*s := by ring
      _≤γ*s^(2*r+1+2*n+1) := mul_le_of_le_one_right (by positivity) hs1
      _=_ := hvariance
  have heven' : γ*|mpMomentFunctional γ
      (mpMonicOrthogonal γ (2*(r+1))*((mpOrthogonal γ (n+1))^2).derivative)| ≤
      K*(γ^(r+1)*γ^(n+1)) := by
    calc
      _≤γ*(K*s^(2*(r+1)+2*n+1)) := mul_le_mul_of_nonneg_left heven hγ
      _=K*(γ*s^(2*(r+1)+2*n+1)) := by ring
      _≤_ := mul_le_mul_of_nonneg_left hvariance' hK
  have hodd' : γ*|mpMomentFunctional γ
      (mpMonicOrthogonal γ (2*r+1)*((mpOrthogonal γ (n+1))^2).derivative)| ≤
      K*(γ^(r+1)*γ^(n+1)) := by
    calc
      _≤γ*((4*((n+1 : ℕ) : ℝ)*((2*r+1+2*n+2 : ℕ) : ℝ)^4)*
        s^(2*r+1+2*n+1)) := mul_le_mul_of_nonneg_left hodd hγ
      _≤γ*(K*s^(2*r+1+2*n+1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpoly (by positivity)) hγ
      _=K*(γ^(r+1)*γ^(n+1)) := by rw [←hvariance];ring
  have hi : 2*(r+1)=(2*r+1)+1 := by omega
  rw [hi,mpMonicOrthogonal_cyclic_root_kernel]
  rw [mul_comm _ (C γ*_),mul_assoc,mpMomentFunctional_C_mul,add_mul,map_add,abs_mul,
    abs_of_nonneg hγ]
  calc
    _≤γ*(|mpMomentFunctional γ (mpMonicOrthogonal γ (2*r+1+1)*
        ((mpOrthogonal γ (n+1))^2).derivative)|+
      |mpMomentFunctional γ (mpMonicOrthogonal γ (2*r+1)*
        ((mpOrthogonal γ (n+1))^2).derivative)|) :=
      mul_le_mul_of_nonneg_left (abs_add_le _ _) hγ
    _≤ K*(γ^(r+1)*γ^(n+1))+K*(γ^(r+1)*γ^(n+1)) := by
      rw [mul_add]
      exact add_le_add (by simpa only [hi] using heven') hodd'
    _=_ := by dsimp [K,L];ring_nf

theorem mpEvenCyclicRootFunctional_detector_abs_le {γ : ℝ} {M : ℕ → ℝ}
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hM : IsMPMomentRecurrence γ M) (n r : ℕ) :
    |mpEvenCyclicRootFunctional γ M ((mpOrthogonal γ (n+1))^2) (r+1)| ≤
      8*((n+1 : ℕ) : ℝ)*((2*(r+1)+2*n+2 : ℕ) : ℝ)^4*γ^(n+1) := by
  have h := mpMomentFunctional_even_cyclic_detector_abs_le hγ.le hγ1 n r
  rw [←mpEvenCyclicRootFunctional_compensate hM,abs_mul,
    abs_of_nonneg (pow_nonneg hγ.le _)] at h
  exact (mul_le_mul_iff_right₀ (pow_pos hγ (r+1))).mp h

end EllipsoidFitting.Graph.MPInverse

end
