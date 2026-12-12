import graph.mp.graph
import graph.mp.weighted_binomial_bound
import graph.mp.inverse
import Mathlib.Algebra.Polynomial.Sequence
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Orthogonal window criterion

This module collects the following parts, each in its own section:

- `kernel_propagator`: The MP orthogonal propagator on the zero mode
- `monic_orthogonal_basis`: The true monic MP orthogonal basis
- `monic_orthogonality`: Exact orthogonality for the limiting MP functional
- `orthogonal_bessel`: Exact finite Parseval and Bessel identities for the genuine monic MP basis. These apply to ordinary polynomial coefficient functionals, including coupled-copy clean-run contractions.
- `orthogonal_divided_difference`: Exact Chebyshev divided-difference convolution
- `orthogonal_outside_window`: The MP orthogonal polynomial detects both spectral edges
- `orthogonal_window_criterion`: Orthogonal moments detect both edges of the actual MP window
-/

/-! ## `kernel_propagator` -/

section

/-! # The MP orthogonal propagator on the zero mode

The graph polynomial has geometric kernel value, whereas the orthogonal
propagator has a bounded nondecaying kernel value. These exact formulas
keep a false whole-space contraction out of the vertical comparison.
-/

open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MPInverse

/-- The shifted orthogonal mode at zero is an alternating geometric sum. -/
theorem mpOrthogonal_eval_zero (γ : ℝ) (n : ℕ) :
    (mpOrthogonal γ n).eval 0=(-1 : ℝ)^n*∑ j ∈ Finset.range (n+1),γ^j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := mpGraphPolynomial_eval_zero γ (n+1)
    rw [mpGraphPolynomial_succ,eval_add,ih] at h
    rw [Finset.sum_range_succ,pow_succ]
    have hp : (-γ)^(n+1)=(-1 : ℝ)^n*(-1)*γ^(n+1) := by
      rw [show -γ=(-1 : ℝ)*γ by ring,mul_pow,pow_succ (-1 : ℝ)]
    rw [hp] at h
    nlinarith only [h]

/-- The orthogonal kernel mode is uniformly bounded in the aspect window. -/
theorem mpOrthogonal_eval_zero_abs_le_four {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 3/4) (n : ℕ) :
    |(mpOrthogonal γ n).eval 0| ≤ 4 := by
  rw [mpOrthogonal_eval_zero,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  have hs : 0 ≤ ∑ j ∈ Finset.range (n+1),γ^j :=
    Finset.sum_nonneg (fun j _ => pow_nonneg hγ0 j)
  rw [abs_of_nonneg hs]
  have hγ : γ < 1 := by linarith
  have hf := MPForcedRecurrence.finite_geometric_mass_le hγ0 hγ (Finset.range (n+1))
  have hden : (1/4 : ℝ) ≤ 1-γ := by linarith
  have hi : (1-γ)⁻¹ ≤ (1/4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hden
  norm_num at hi
  exact hf.trans hi

/-- In particular the orthogonal zero mode cannot satisfy geometric decay. -/
theorem one_le_mpOrthogonal_eval_zero_abs {γ : ℝ} (hγ : 0 ≤ γ) (n : ℕ) :
    1 ≤ |(mpOrthogonal γ n).eval 0| := by
  rw [mpOrthogonal_eval_zero,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  have hs : 0 ≤ ∑ j ∈ Finset.range (n+1),γ^j :=
    Finset.sum_nonneg (fun j _ => pow_nonneg hγ j)
  rw [abs_of_nonneg hs]
  have h := Finset.single_le_sum (f := fun j : ℕ => γ^j)
    (fun j _ => pow_nonneg hγ j) (show 0 ∈ Finset.range (n+1) by simp)
  simpa only [pow_zero] using h

end EllipsoidFitting.Graph.MPInverse

end

/-! ## `monic_orthogonal_basis` -/

section

/-! # The true monic MP orthogonal basis

The first Jacobi diagonal is 1; subsequent diagonals are 1+γ.
This basis retains that boundary condition and has exact triangular
connection coefficients with the shifted Chebyshev propagator.
-/

open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MPInverse

noncomputable def mpMonicOrthogonal (γ : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X-C 1
  | n+2 => (X-C (1+γ))*mpMonicOrthogonal γ (n+1)-C γ*mpMonicOrthogonal γ n

@[simp] theorem mpMonicOrthogonal_zero (γ : ℝ) : mpMonicOrthogonal γ 0=1 := rfl
@[simp] theorem mpMonicOrthogonal_one (γ : ℝ) : mpMonicOrthogonal γ 1=X-C 1 := rfl

theorem mpMonicOrthogonal_add_two (γ : ℝ) (n : ℕ) :
    mpMonicOrthogonal γ (n+2)=(X-C (1+γ))*mpMonicOrthogonal γ (n+1)-C γ*mpMonicOrthogonal γ n := rfl

theorem mpMonicOrthogonal_eq_propagator (γ : ℝ) (n : ℕ) :
    mpMonicOrthogonal γ (n+1)=mpOrthogonal γ (n+1)+C γ*mpOrthogonal γ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp;ring
  | one =>
    rw [mpMonicOrthogonal_add_two γ 0,mpOrthogonal_add_two γ 0]
    simp only [Nat.zero_add,mpMonicOrthogonal_one,mpMonicOrthogonal_zero,
      mpOrthogonal_one,mpOrthogonal_zero,mul_one,map_add,map_one]
    ring
  | more n ih0 ih1 =>
    rw [show n+2+1=(n+1)+2 by omega,mpMonicOrthogonal_add_two,ih1,ih0,
      mpOrthogonal_add_two γ (n+1),mpOrthogonal_add_two γ n]
    ring

theorem mpMonicOrthogonal_isMonicOfDegree (γ : ℝ) (n : ℕ) :
    IsMonicOfDegree (mpMonicOrthogonal γ n) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => exact isMonicOfDegree_X_sub_one 1
  | more n ih0 ih1 =>
    rw [mpMonicOrthogonal_add_two]
    have hprod : IsMonicOfDegree ((X-C (1+γ))*mpMonicOrthogonal γ (n+1)) (n+2) := by
      convert (isMonicOfDegree_X_sub_one (1+γ)).mul ih1 using 1
      omega
    apply hprod.sub
    exact (natDegree_C_mul_le _ _).trans_lt (by rw [ih0.natDegree_eq];omega)

noncomputable def mpMonicSequence (γ : ℝ) : Polynomial.Sequence ℝ where
  elems' := mpMonicOrthogonal γ
  degree_eq' n := by
    have h := mpMonicOrthogonal_isMonicOfDegree γ n
    rw [Polynomial.degree_eq_natDegree h.monic.ne_zero,h.natDegree_eq]

noncomputable def mpMonicBasis (γ : ℝ) : Module.Basis ℕ ℝ ℝ[X] :=
  (mpMonicSequence γ).basis (fun n => by
    change IsUnit (mpMonicOrthogonal γ n).leadingCoeff
    rw [(mpMonicOrthogonal_isMonicOfDegree γ n).leadingCoeff_eq]
    exact isUnit_one)

@[simp] theorem mpMonicBasis_apply (γ : ℝ) (n : ℕ) :
    mpMonicBasis γ n=mpMonicOrthogonal γ n := by
  exact Polynomial.Sequence.basis_eq_self _ _ _

/-- The canonical limiting MP functional, defined by an actual polynomial
basis coordinate rather than by an assumed moment estimate. -/
noncomputable def mpMomentFunctional (γ : ℝ) : ℝ[X] →ₗ[ℝ] ℝ :=
  (Finsupp.lapply 0).comp (mpMonicBasis γ).repr.toLinearMap

@[simp] theorem mpMomentFunctional_basis (γ : ℝ) (n : ℕ) :
    mpMomentFunctional γ (mpMonicOrthogonal γ n)=if n=0 then 1 else 0 := by
  change (mpMonicBasis γ).repr (mpMonicOrthogonal γ n) 0=_
  rw [←mpMonicBasis_apply,Module.Basis.repr_self]
  simp only [Finsupp.single_apply]

/-- Exact triangular connection, including the zeroth boundary. -/
theorem mpOrthogonal_eq_monic_sum (γ : ℝ) (n : ℕ) :
    mpOrthogonal γ n=∑ j∈Finset.range (n+1),C ((-γ)^(n-j))*mpMonicOrthogonal γ j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := mpMonicOrthogonal_eq_propagator γ n
    have hid : mpOrthogonal γ (n+1)=mpMonicOrthogonal γ (n+1)-C γ*mpOrthogonal γ n := by
      rw [h];ring
    rw [hid,ih]
    conv_rhs => rw [Finset.sum_range_succ]
    have hterm : ∀ j∈Finset.range (n+1),
        C ((-γ)^(n+1-j))*mpMonicOrthogonal γ j=
          -C γ*(C ((-γ)^(n-j))*mpMonicOrthogonal γ j) := by
      intro j hj
      rw [show n+1-j=(n-j)+1 by have hh:=Finset.mem_range.mp hj;omega,pow_succ,map_mul,map_neg]
      ring
    rw [Finset.sum_congr rfl hterm,←Finset.mul_sum]
    simp only [Nat.sub_self,pow_zero,map_one,one_mul]
    ring

end EllipsoidFitting.Graph.MPInverse

end

/-! ## `monic_orthogonality` -/

section

/-! # Exact orthogonality for the limiting MP functional

All cancellations use polynomial identities and the canonical basis
coordinate functional. No random matrix moment bound is assumed.
-/

open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MPInverse

@[simp] theorem mpMomentFunctional_C_mul (γ a : ℝ) (p : ℝ[X]) :
    mpMomentFunctional γ (C a*p)=a*mpMomentFunctional γ p := by
  rw [←smul_eq_C_mul,map_smul,smul_eq_mul]

noncomputable def mpBasisProductMoment (γ : ℝ) (n m : ℕ) : ℝ :=
  mpMomentFunctional γ (mpMonicOrthogonal γ n*mpMonicOrthogonal γ m)

theorem mpBasisProductMoment_comm (γ : ℝ) (n m : ℕ) :
    mpBasisProductMoment γ n m=mpBasisProductMoment γ m n := by
  simp only [mpBasisProductMoment,mul_comm]

@[simp] theorem mpBasisProductMoment_zero (γ : ℝ) (m : ℕ) :
    mpBasisProductMoment γ 0 m=if m=0 then 1 else 0 := by
  simp only [mpBasisProductMoment,mpMonicOrthogonal_zero,one_mul,mpMomentFunctional_basis]

theorem mpBasisProductMoment_one_succ (γ : ℝ) (m : ℕ) :
    mpBasisProductMoment γ 1 (m+1)=if m=0 then γ else 0 := by
  have hid : mpMonicOrthogonal γ 1*mpMonicOrthogonal γ (m+1)=
      mpMonicOrthogonal γ (m+2)+C γ*mpMonicOrthogonal γ m+
        C γ*mpMonicOrthogonal γ (m+1) := by
    rw [mpMonicOrthogonal_one,mpMonicOrthogonal_add_two]
    simp only [map_add,map_one]
    ring
  rw [mpBasisProductMoment,hid,map_add,map_add,mpMomentFunctional_C_mul,
    mpMomentFunctional_C_mul,mpMomentFunctional_basis,mpMomentFunctional_basis,mpMomentFunctional_basis]
  by_cases hm : m=0 <;> simp [hm]

theorem mpBasisProductMoment_rec (γ : ℝ) (n m : ℕ) :
    mpBasisProductMoment γ (n+2) (m+1)=
      mpBasisProductMoment γ (n+1) (m+2)+γ*mpBasisProductMoment γ (n+1) m-
        γ*mpBasisProductMoment γ n (m+1) := by
  have hid : mpMonicOrthogonal γ (n+2)*mpMonicOrthogonal γ (m+1)=
      mpMonicOrthogonal γ (n+1)*mpMonicOrthogonal γ (m+2)+
        C γ*(mpMonicOrthogonal γ (n+1)*mpMonicOrthogonal γ m)-
        C γ*(mpMonicOrthogonal γ n*mpMonicOrthogonal γ (m+1)) := by
    rw [mpMonicOrthogonal_add_two γ n,mpMonicOrthogonal_add_two γ m]
    ring
  simp only [mpBasisProductMoment,hid,map_sub,map_add,mpMomentFunctional_C_mul]

/-- Exact Favard orthogonality, including the exceptional first diagonal. -/
theorem mpMomentFunctional_monic_product (γ : ℝ) (n m : ℕ) :
    mpMomentFunctional γ (mpMonicOrthogonal γ n*mpMonicOrthogonal γ m)=
      if n=m then γ^n else 0 := by
  change mpBasisProductMoment γ n m=_
  induction n using Nat.twoStepInduction generalizing m with
  | zero => simp only [mpBasisProductMoment_zero,pow_zero];split_ifs <;> simp_all
  | one =>
    cases m with
    | zero => rw [mpBasisProductMoment_comm,mpBasisProductMoment_zero];simp
    | succ m => rw [mpBasisProductMoment_one_succ];split_ifs <;> simp_all
  | more n ih0 ih1 =>
    cases m with
    | zero => rw [mpBasisProductMoment_comm,mpBasisProductMoment_zero];simp
    | succ m =>
      rw [mpBasisProductMoment_rec,ih1,ih1,ih0]
      split_ifs <;> (try omega) <;> simp_all [pow_succ] <;> ring

/-- The new basis vector is perpendicular to the entire earlier propagator. -/
theorem mpMomentFunctional_monic_propagator_cross (γ : ℝ) (n : ℕ) :
    mpMomentFunctional γ (mpMonicOrthogonal γ (n+1)*mpOrthogonal γ n)=0 := by
  rw [mpOrthogonal_eq_monic_sum,Finset.mul_sum,map_sum]
  apply Finset.sum_eq_zero
  intro j hj
  have hjn : j < n+1 := Finset.mem_range.mp hj
  have hid : mpMonicOrthogonal γ (n+1)*(C ((-γ)^(n-j))*mpMonicOrthogonal γ j)=
      C ((-γ)^(n-j))*(mpMonicOrthogonal γ (n+1)*mpMonicOrthogonal γ j) := by ring
  rw [hid,mpMomentFunctional_C_mul,mpMomentFunctional_monic_product,ite_eq_right (by omega),mul_zero]

/-- The shifted propagator has its exact limiting squared norm. -/
theorem mpMomentFunctional_propagator_square (γ : ℝ) (n : ℕ) :
    mpMomentFunctional γ ((mpOrthogonal γ n)^2)=
      γ^n*∑ j∈Finset.range (n+1),γ^j := by
  induction n with
  | zero =>
    simp only [mpOrthogonal_zero,one_pow,pow_zero,Nat.zero_add,Finset.sum_range_one,mul_one]
    simpa only [mpMonicOrthogonal_zero,ite_true] using mpMomentFunctional_basis γ 0
  | succ n ih =>
    have hconn : mpOrthogonal γ (n+1)=mpMonicOrthogonal γ (n+1)-C γ*mpOrthogonal γ n := by
      rw [mpMonicOrthogonal_eq_propagator];ring
    have hid : (mpOrthogonal γ (n+1))^2=
        mpMonicOrthogonal γ (n+1)*mpMonicOrthogonal γ (n+1)-
          C (2*γ)*(mpMonicOrthogonal γ (n+1)*mpOrthogonal γ n)+
          C (γ^2)*(mpOrthogonal γ n)^2 := by
      rw [hconn]
      simp only [map_mul,map_pow,map_ofNat]
      ring
    rw [hid,map_add,map_sub,mpMomentFunctional_C_mul,mpMomentFunctional_C_mul,
      mpMomentFunctional_monic_product,ite_eq_left rfl,mpMomentFunctional_monic_propagator_cross,ih]
    have hsum : (∑ j∈Finset.range (n+1+1),γ^j)=
        1+γ*∑ j∈Finset.range (n+1),γ^j := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero,pow_succ',←Finset.mul_sum]
      ring
    rw [hsum,pow_succ]
    ring

/-- Uniform bound at the original aspect normalization, with no exponential
entropy factor in the polynomial degree. -/
theorem mpMomentFunctional_propagator_square_le {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 3/4) (n : ℕ) :
    mpMomentFunctional γ ((mpOrthogonal γ n)^2) ≤ 4*γ^n := by
  rw [mpMomentFunctional_propagator_square]
  have hsum := MPForcedRecurrence.finite_geometric_mass_le hγ0
    (show γ < 1 by linarith) (Finset.range (n+1))
  have hinv : (1-γ)⁻¹ ≤ 4 := by
    have hh := inv_anti₀ (by norm_num : (0 : ℝ) < 1/4) (show (1/4 : ℝ) ≤ 1-γ by linarith)
    norm_num at hh
    exact hh
  nlinarith [mul_le_mul_of_nonneg_left (hsum.trans hinv) (pow_nonneg hγ0 n)]

end EllipsoidFitting.Graph.MPInverse

end

/-! ## `orthogonal_bessel` -/

section

/-! Exact finite Parseval and Bessel identities for the genuine monic
MP basis. These apply to ordinary polynomial coefficient functionals,
including coupled-copy clean-run contractions. -/
open Polynomial
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MPInverse

 theorem mpMonicBasis_expansion (γ : ℝ) (p : ℝ[X]) :
    (∑i ∈ ((mpMonicBasis γ).repr p).support,
      C ((mpMonicBasis γ).repr p i)*mpMonicOrthogonal γ i)=p:=by
  simpa only [Finsupp.linearCombination_apply,Finsupp.sum,smul_eq_C_mul,mpMonicBasis_apply]
    using (mpMonicBasis γ).linearCombination_repr p

 theorem mpMomentFunctional_monic_coefficient (γ : ℝ) (p : ℝ[X]) (n : ℕ) :
    mpMomentFunctional γ (p*mpMonicOrthogonal γ n)=
      ((mpMonicBasis γ).repr p n)*γ^n:=by
  let c:=(mpMonicBasis γ).repr p
  have hp:=mpMonicBasis_expansion γ p
  calc
    _=mpMomentFunctional γ ((∑i ∈ c.support,C (c i)*mpMonicOrthogonal γ i)*mpMonicOrthogonal γ n):=
      congrArg (fun q : ℝ[X]=>mpMomentFunctional γ (q*mpMonicOrthogonal γ n)) hp.symm
    _=∑i ∈ c.support,c i*(if i=n then γ^i else 0):=by
      simp only [Finset.sum_mul,map_sum,mul_assoc,mpMomentFunctional_C_mul,mpMomentFunctional_monic_product]
    _=c n*γ^n:=by
      rw [Finset.sum_eq_single n]
      · simp
      · intro i _ hin
        simp [hin]
      · intro hn
        have hc : c n=0:=Finsupp.notMem_support_iff.mp hn
        rw [hc,zero_mul]
    _=_:=rfl

 theorem mpMomentFunctional_square_parseval (γ : ℝ) (p : ℝ[X]) :
    mpMomentFunctional γ (p^2)=
      ∑i ∈ ((mpMonicBasis γ).repr p).support,
        (((mpMonicBasis γ).repr p i)^2)*γ^i:=by
  let c:=(mpMonicBasis γ).repr p
  have hp:=mpMonicBasis_expansion γ p
  calc
    _=mpMomentFunctional γ ((∑i ∈ c.support,C (c i)*mpMonicOrthogonal γ i)*p):=by
      rw [pow_two]
      exact congrArg (fun q : ℝ[X]=>mpMomentFunctional γ (q*p)) hp.symm
    _=∑i ∈ c.support,c i*mpMomentFunctional γ (mpMonicOrthogonal γ i*p):=by
      simp only [Finset.sum_mul,map_sum,mul_assoc,mpMomentFunctional_C_mul]
    _=∑i ∈ c.support,(c i)^2*γ^i:=by
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_comm (mpMonicOrthogonal γ i),mpMomentFunctional_monic_coefficient]
      change c i*(c i*γ^i)=c i^2*γ^i
      ring
    _=_:=rfl

 theorem mpMomentFunctional_square_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (p : ℝ[X]) :
    0 ≤ mpMomentFunctional γ (p^2):=by
  rw [mpMomentFunctional_square_parseval]
  exact Finset.sum_nonneg (fun i _=>mul_nonneg (sq_nonneg _) (pow_nonneg hγ i))

 theorem mpMomentFunctional_monic_bessel {γ : ℝ} (hγ : 0 < γ) (p : ℝ[X]) (S : Finset ℕ) :
    (∑i ∈ S,(mpMomentFunctional γ (p*mpMonicOrthogonal γ i))^2/γ^i) ≤
      mpMomentFunctional γ (p^2):=by
  let c:=(mpMonicBasis γ).repr p
  have hterm (i : ℕ) : (mpMomentFunctional γ (p*mpMonicOrthogonal γ i))^2/γ^i=
      (c i)^2*γ^i:=by
    rw [mpMomentFunctional_monic_coefficient,mul_pow]
    change (c i)^2*(γ^i)^2/γ^i=(c i)^2*γ^i
    field_simp [(pow_pos hγ i).ne']
  simp_rw [hterm]
  rw [mpMomentFunctional_square_parseval]
  change (∑i ∈ S,(c i)^2*γ^i) ≤∑i ∈ c.support,(c i)^2*γ^i
  calc
    _≤∑i ∈ S ∪ c.support,(c i)^2*γ^i:=by
      apply Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      intro i _ _
      exact mul_nonneg (sq_nonneg _) (pow_nonneg hγ.le i)
    _=∑i ∈ c.support,(c i)^2*γ^i:=by
      symm
      apply Finset.sum_subset Finset.subset_union_right
      intro i _ hi
      rw [Finsupp.notMem_support_iff.mp hi,zero_pow (by norm_num : (2 : ℕ)≠0),zero_mul]

end EllipsoidFitting.Graph.MPInverse

end

/-! ## `orthogonal_divided_difference` -/

section

/-! # Exact Chebyshev divided-difference convolution

The actual polynomial quotient of U_(n+1) by X-a is a finite sum of two
original U modes. No difference of scalar nodes is divided by, so the
identity includes coinciding and repeated nodes.
-/

open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MPInverse
open MPDividedDifference

noncomputable def mpDifferenceConvolution (γ a : ℝ) (n : ℕ) : ℝ[X] :=
  ∑ i∈Finset.range (n+1),C ((mpOrthogonal γ i).eval a)*mpOrthogonal γ (n-i)

theorem mpOrthogonal_eval_add_two (γ a : ℝ) (n : ℕ) :
    (mpOrthogonal γ (n+2)).eval a=
      (a-(1+γ))*(mpOrthogonal γ (n+1)).eval a-γ*(mpOrthogonal γ n).eval a := by
  rw [mpOrthogonal_add_two]
  simp only [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C]

theorem mpOrthogonal_difference_add_two (γ a : ℝ) (n : ℕ) :
    differenceAt a (mpOrthogonal γ (n+2))=mpOrthogonal γ (n+1)+
      C (a-(1+γ))*differenceAt a (mpOrthogonal γ (n+1))-
        C γ*differenceAt a (mpOrthogonal γ n) := by
  rw [mpOrthogonal_add_two,sub_mul]
  simp only [map_sub,differenceAt_X_mul,differenceAt_C_mul]
  ring

@[simp] theorem mpDifferenceConvolution_zero (γ a : ℝ) : mpDifferenceConvolution γ a 0=1 := by
  simp [mpDifferenceConvolution,mpOrthogonal_zero]

theorem mpDifferenceConvolution_one_leading (γ a : ℝ) (n : ℕ) :
    mpDifferenceConvolution γ a (n+1)=mpOrthogonal γ (n+1)+
      ∑ i∈Finset.range (n+1),C ((mpOrthogonal γ (i+1)).eval a)*mpOrthogonal γ (n-i) := by
  unfold mpDifferenceConvolution
  rw [Finset.sum_range_succ']
  simp only [Nat.sub_zero,mpOrthogonal_zero,Polynomial.eval_one,Polynomial.C_1,one_mul]
  have hi (i : ℕ) : n+1-(i+1)=n-i := by omega
  simp only [hi]
  exact add_comm _ _

theorem mpDifferenceConvolution_two_leading (γ a : ℝ) (n : ℕ) :
    mpDifferenceConvolution γ a (n+2)=mpOrthogonal γ (n+2)+
      C ((mpOrthogonal γ 1).eval a)*mpOrthogonal γ (n+1)+
        ∑ i∈Finset.range (n+1),C ((mpOrthogonal γ (i+2)).eval a)*mpOrthogonal γ (n-i) := by
  rw [mpDifferenceConvolution_one_leading,Finset.sum_range_succ']
  have hi (i : ℕ) : n+1-(i+1)=n-i := by omega
  simp only [Nat.sub_zero,hi,Nat.add_assoc]
  ring

theorem mpDifferenceConvolution_add_two (γ a : ℝ) (n : ℕ) :
    mpDifferenceConvolution γ a (n+2)=mpOrthogonal γ (n+2)+
      C (a-(1+γ))*mpDifferenceConvolution γ a (n+1)-
        C γ*mpDifferenceConvolution γ a n := by
  have hs : (∑ i∈Finset.range (n+1),C ((mpOrthogonal γ (i+2)).eval a)*mpOrthogonal γ (n-i))=
      C (a-(1+γ))*(∑ i∈Finset.range (n+1),
        C ((mpOrthogonal γ (i+1)).eval a)*mpOrthogonal γ (n-i))-
          C γ*mpDifferenceConvolution γ a n := by
    unfold mpDifferenceConvolution
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [mpOrthogonal_eval_add_two,Polynomial.C_sub,Polynomial.C_mul,Polynomial.C_mul]
    ring
  rw [mpDifferenceConvolution_two_leading,hs,mpDifferenceConvolution_one_leading]
  simp only [mpOrthogonal_one,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
  ring

/-- Exact first-order U convolution for the genuine polynomial quotient. -/
theorem mpOrthogonal_difference_convolution (γ a : ℝ) (n : ℕ) :
    differenceAt a (mpOrthogonal γ (n+1))=mpDifferenceConvolution γ a n := by
  induction n using Nat.twoStepInduction with
  | zero =>
    simp only [Nat.zero_add,mpOrthogonal_one,map_sub,differenceAt_X,differenceAt_C,
      sub_zero,mpDifferenceConvolution_zero]
  | one =>
    have hd0 : differenceAt a (mpOrthogonal γ 0)=0 := by
      rw [mpOrthogonal_zero,←Polynomial.C_1,differenceAt_C]
    have hd1 : differenceAt a (mpOrthogonal γ 1)=1 := by
      simp only [mpOrthogonal_one,map_sub,differenceAt_X,differenceAt_C,sub_zero]
    rw [show 1+1=0+2 by omega,mpOrthogonal_difference_add_two]
    simp only [Nat.zero_add,hd0,hd1,mul_zero,sub_zero,mul_one]
    rw [mpDifferenceConvolution_one_leading γ a 0]
    simp [mpOrthogonal_one,mpOrthogonal_zero,Polynomial.C_sub]
  | more n ih0 ih1 =>
    rw [show n+2+1=(n+1)+2 by omega,mpOrthogonal_difference_add_two,ih1,ih0,
      mpDifferenceConvolution_add_two]

/-- Evaluating at any second node gives the divided difference, including
its continuous repeated-node specialization when the nodes coincide. -/
theorem mpOrthogonal_difference_eval_convolution (γ a b : ℝ) (n : ℕ) :
    (differenceAt a (mpOrthogonal γ (n+1))).eval b=
      ∑ i∈Finset.range (n+1),(mpOrthogonal γ i).eval a*(mpOrthogonal γ (n-i)).eval b := by
  rw [mpOrthogonal_difference_convolution]
  simp only [mpDifferenceConvolution,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C]

end EllipsoidFitting.Graph.MPInverse

end

/-! ## `orthogonal_outside_window` -/

section

/-! # The MP orthogonal polynomial detects both spectral edges

A direct positive recurrence gives exponential growth outside a thickened
MP band. The lower bound retains the aspect ratio normalization and treats
the two edges through the exact parity of the original monic polynomial.
-/

open Polynomial
open scoped Classical
namespace EllipsoidFitting.Graph.MPInverse
open Quantitative

private theorem variance_one_positive_growth {R x : ℝ} (hR : 1 ≤ R) (hx : 2*R ≤ x)
    (n : ℕ) : 0 ≤ (varianceChebyshev 1 n).eval x ∧
      (2*R-1)*(varianceChebyshev 1 n).eval x ≤ (varianceChebyshev 1 (n+1)).eval x := by
  induction n with
  | zero => simp only [Nat.zero_add,varianceChebyshev_zero,varianceChebyshev_one,eval_one,eval_X];constructor <;> linarith
  | succ n ih =>
    have hn : (varianceChebyshev 1 n).eval x ≤ (varianceChebyshev 1 (n+1)).eval x := by
      nlinarith
    have hp : 0 ≤ (varianceChebyshev 1 (n+1)).eval x := ih.1.trans hn
    refine ⟨hp,?_⟩
    rw [show n+1+1=n+2 by omega,varianceChebyshev_add_two]
    simp only [eval_sub,eval_mul,eval_X,eval_C,one_mul]
    have hm := mul_le_mul_of_nonneg_right hx hp
    nlinarith

private theorem variance_one_positive_lower {R x : ℝ} (hR : 1 ≤ R) (hx : 2*R ≤ x)
    (n : ℕ) : (2*R-1)^n ≤ (varianceChebyshev 1 n).eval x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    exact (mul_le_mul_of_nonneg_left ih (by linarith)).trans
      (variance_one_positive_growth hR hx n).2

private theorem varianceChebyshev_eval_negate (v x : ℝ) (n : ℕ) :
    (varianceChebyshev v n).eval (-x)=(-1 : ℝ)^n*(varianceChebyshev v n).eval x := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [varianceChebyshev_add_two]
    simp only [eval_sub,eval_mul,eval_X,eval_C,ih0,ih1]
    rw [pow_succ (-1 : ℝ) n,show n+2=n+1+1 by omega,pow_succ (-1 : ℝ) (n+1),pow_succ (-1 : ℝ) n]
    ring

/-- The normalized monic recurrence grows at either edge, without a
coefficient triangle bound or an assumed spectral theorem. -/
theorem variance_one_abs_lower_outside {R x : ℝ} (hR : 1 ≤ R) (hx : 2*R ≤ |x|)
    (n : ℕ) : (2*R-1)^n ≤ |(varianceChebyshev 1 n).eval x| := by
  by_cases hx0 : 0 ≤ x
  · exact (variance_one_positive_lower hR (by simpa only [abs_of_nonneg hx0] using hx) n).trans
      (le_abs_self _)
  · have hnx : 2*R ≤ -x := by simpa only [abs_of_neg (lt_of_not_ge hx0)] using hx
    have hp := variance_one_positive_lower hR hnx n
    have hid := varianceChebyshev_eval_negate 1 (-x) n
    rw [neg_neg] at hid
    rw [hid,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    exact hp.trans (le_abs_self _)

/-- Exact variance normalization followed by the two-sided growth bound. -/
theorem abs_varianceChebyshev_lower_outside {γ R x : ℝ}
    (hγ : 0 < γ) (hR : 1 ≤ R) (hx : 2*Real.sqrt γ*R ≤ |x|) (n : ℕ) :
    (Real.sqrt γ*(2*R-1))^n ≤ |(varianceChebyshev γ n).eval x| := by
  have hs : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ
  have harg : 2*R ≤ |(Real.sqrt γ)⁻¹*x| := by
    rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr hs.le),inv_mul_eq_div]
    apply (le_div_iff₀ hs).mpr
    nlinarith
  have he : (varianceChebyshev γ n).eval x=
      (Real.sqrt γ)^n*(varianceChebyshev 1 n).eval ((Real.sqrt γ)⁻¹*x) := by
    rw [varianceChebyshev_normalize γ hγ n]
    simp only [eval_mul,eval_C,eval_comp,eval_X]
  rw [he,abs_mul,abs_of_nonneg (pow_nonneg hs.le _),mul_pow]
  exact mul_le_mul_of_nonneg_left (variance_one_abs_lower_outside hR harg n)
    (pow_nonneg hs.le n)

/-- This lower bound detects both the lower and upper MP spectral edges
with the same normalization γ^(n/2). -/
theorem mpOrthogonal_eval_lower_outside {γ R x : ℝ}
    (hγ : 0 < γ) (hR : 1 ≤ R)
    (hx : 2*Real.sqrt γ*R ≤ |x-(1+γ)|) (n : ℕ) :
    (Real.sqrt γ*(2*R-1))^n ≤ |(mpOrthogonal γ n).eval x| := by
  simpa only [mpOrthogonal,eval_comp,eval_sub,eval_X,eval_C] using
    abs_varianceChebyshev_lower_outside hγ hR hx n

end EllipsoidFitting.Graph.MPInverse

end

/-! ## `orthogonal_window_criterion` -/

section

/-! # Orthogonal moments detect both edges of the actual MP window

A spectral value outside either edge forces a large norm of the actual
orthogonal matrix polynomial. This deterministic implication is the bridge
from the forthcoming sharp Wick moment count to actual confinement.
-/

open Matrix Polynomial
open scoped Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.MPInverse

variable {m : ℕ}

theorem shifted_qfBound_of_spectrum {A : Mat m} (hA : A.IsSymm) {c r : ℝ}
    (hband : ∀ x∈spectrum ℝ A,|x-c| ≤ r) : QFBound (A-c • (1 : Mat m)) r := by
  have hs : IsSelfAdjoint A := (isHermitian_iff_isSymm.mpr hA).isSelfAdjoint
  have hb : QFBound (cfc (fun x : ℝ => (X-C c).eval x) A) r :=
    QFBound_cfc hA (fun x hx => by simpa only [eval_sub,eval_X,eval_C] using hband x hx)
  rw [cfc_polynomial (X-C c) A hs] at hb
  simpa only [map_sub,aeval_X,aeval_C,Algebra.algebraMap_eq_smul_one] using hb

/-- Each actual spectral polynomial value is below its true matrix norm. -/
theorem abs_polynomial_eval_le_norm_aeval {A : Mat m} (hA : A.IsSymm)
    (p : ℝ[X]) {x : ℝ} (hx : x∈spectrum ℝ A) : |p.eval x| ≤ ‖aeval A p‖ := by
  have hs : IsSelfAdjoint A := (isHermitian_iff_isSymm.mpr hA).isSelfAdjoint
  rw [←cfc_polynomial p A hs]
  simpa only [Real.norm_eq_abs] using
    norm_apply_le_norm_cfc (fun z : ℝ => p.eval z) A hx
      ((Matrix.finite_spectrum A).continuousOn _) hs

/-- A bad upper OR lower MP edge entails a large orthogonal polynomial.
The threshold keeps the exact variance factor γ^(n/2). -/
theorem mpOrthogonal_norm_lower_of_window_failure {A : Mat m} (hA : A.IsSymm)
    {γ R : ℝ} (hγ : 0 < γ) (hR : 1 ≤ R) (n : ℕ)
    (hfail : ¬QFBound (A-(1+γ) • (1 : Mat m)) (2*Real.sqrt γ*R)) :
    (Real.sqrt γ*(2*R-1))^n ≤ ‖aeval A (mpOrthogonal γ n)‖ := by
  by_contra hn
  have hband (x : ℝ) (hx : x∈spectrum ℝ A) : |x-(1+γ)| ≤ 2*Real.sqrt γ*R := by
    by_contra hout
    have hlow := mpOrthogonal_eval_lower_outside hγ hR (le_of_lt (lt_of_not_ge hout)) n
    have hup := abs_polynomial_eval_le_norm_aeval hA (mpOrthogonal γ n) hx
    exact (not_le.mp hn).not_ge (hlow.trans hup)
  exact hfail (shifted_qfBound_of_spectrum hA hband)

end EllipsoidFitting.Graph.MPInverse

end
