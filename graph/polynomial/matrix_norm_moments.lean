import graph.mp.divided_difference_square
import graph.backtrack_leading_covariance
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Matrix norm moments

This module collects the following parts, each in its own section:

- `attachment_convolution`: Exact signed coefficient convolution over genuine attachment lengths
- `matrix_norm_moments`: Actual polynomial matrix norm moments are integrable
-/

/-! ## `attachment_convolution` -/

section

/-! # Exact signed coefficient convolution over genuine attachment lengths

The actual iterated quotient gives the complete homogeneous length sum.
The finite degree branches are constructed, rather than supplied by an
attachment or counting premise. Every original polynomial coefficient
retains its sign before any moment or norm is applied.
-/

open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MPDividedDifference

theorem iteratedDifference_coefficient_sum (xs : List ℝ) (p : ℝ[X]) :
    iteratedDifference xs p=∑ k∈Finset.range (p.natDegree+1),
      C (p.coeff k)*iteratedDifference xs (X^k) := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
  simp only [map_sum,iteratedDifference_C_mul]

noncomputable def monomialBranchTerm :
    (xs : List ℝ) → (n : ℕ) → DifferenceBranch xs.length n → ℝ[X]
  | [],n,_ => X^n
  | _::_,0,b => nomatch b
  | a::xs,n+1,b => C (a^b.1.val)*monomialBranchTerm xs (n-b.1.val) b.2

theorem monomialIteratedDifference_expansion (xs : List ℝ) (n : ℕ) :
    iteratedDifference xs (X^n)=
      ∑ b : DifferenceBranch xs.length n,monomialBranchTerm xs n b := by
  induction xs generalizing n with
  | nil =>
    change X^n=∑ _b : DifferenceBranch 0 n,X^n
    let : Unique (DifferenceBranch 0 n) := inferInstanceAs (Unique Unit)
    rw [Fintype.sum_unique]
  | cons a xs ih =>
    cases n with
    | zero =>
      change iteratedDifference xs (differenceAt a (X^0))=_
      have hz : differenceAt a (X^0)=0 := by
        rw [pow_zero,←Polynomial.C_1,differenceAt_C]
      rw [hz,map_zero]
      exact (Finset.sum_eq_zero (fun b _ => nomatch b)).symm
    | succ n =>
      change iteratedDifference xs (differenceAt a (X^(n+1)))=
        ∑ b : (Σ i : Fin (n+1),DifferenceBranch xs.length (n-i.val)),
          C (a^b.1.val)*monomialBranchTerm xs (n-b.1.val) b.2
      rw [differenceAt_X_pow_succ,
        ←Fin.sum_univ_eq_sum_range (fun i : ℕ => C (a^i)*X^(n-i)) (n+1),map_sum]
      simp only [iteratedDifference_C_mul]
      simp_rw [ih]
      rw [Fintype.sum_sigma]
      simp only [Finset.mul_sum]

theorem monomialBranchTerm_eval_product (xs : List ℝ) (n : ℕ)
    (b : DifferenceBranch xs.length n) (y : ℝ) :
    (monomialBranchTerm xs n b).eval y=
      (((differenceBranchDegrees xs.length n b).zip (xs++[y])).map
        (fun z : ℕ×ℝ => z.2^z.1)).prod := by
  induction xs generalizing n with
  | nil => simp only [List.length_nil,monomialBranchTerm,differenceBranchDegrees,List.nil_append,List.zip_cons_cons,
      List.zip_nil_left,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
      Polynomial.eval_pow,Polynomial.eval_X]
  | cons a xs ih =>
    cases n with
    | zero => exact nomatch b
    | succ n =>
      rcases b with ⟨i,b⟩
      simp only [monomialBranchTerm,Polynomial.eval_mul,Polynomial.eval_C,List.length_cons,differenceBranchDegrees,
        List.cons_append,List.zip_cons_cons,List.map_cons,List.prod_cons]
      rw [ih]

/-- This is the literal signed polynomial coefficient convolution in the
nonnegative attachment lengths, before any graph moment is applied. -/
theorem iteratedDifference_eval_coefficient_convolution (xs : List ℝ) (p : ℝ[X]) (y : ℝ) :
    (iteratedDifference xs p).eval y=
      ∑ k∈Finset.range (p.natDegree+1),p.coeff k*
        ∑ b : DifferenceBranch xs.length k,
          (((differenceBranchDegrees xs.length k b).zip (xs++[y])).map
            (fun z : ℕ×ℝ => z.2^z.1)).prod := by
  rw [iteratedDifference_coefficient_sum]
  simp only [Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C]
  simp_rw [monomialIteratedDifference_expansion,Polynomial.eval_finsetSum,
    monomialBranchTerm_eval_product]

end EllipsoidFitting.Graph.MPDividedDifference

end

/-! ## `matrix_norm_moments` -/

section

/-! # Actual polynomial matrix norm moments are integrable -/

open MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting

/-- Polynomial coordinate statistics are continuous in the finite sample. -/
theorem IsPolyFn.continuous {d m : ℕ} {f : (Fin m → Fin d → ℝ) → ℝ}
    (hf : IsPolyFn f) : Continuous f := by
  obtain ⟨P,hP⟩ := hf
  have hc : Continuous (fun v : Fin m → Fin d → ℝ =>
      MvPolynomial.eval (fun p : Fin m × Fin d => v p.1 p.2) P) :=
    P.continuous_eval.comp (by fun_prop)
  convert hc using 1
  funext v
  exact hP v

namespace Graph.OriginalEstimatesProof

/-- Alternating the actual matrix with its transpose converts its norm
moment into a symmetric trace, including nonsymmetric collision sectors. -/
theorem norm_four_mul_le_trace_mul_transpose {d q : ℕ} (A : Mat d) (hq : 0 < q) :
    ‖A‖^(4*q) ≤ ((A*A.transpose)^(2*q)).trace := by
  have ht := Matrix.l2_opNorm_conjTranspose A
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at ht
  have hh := Matrix.l2_opNorm_conjTranspose_mul_self A.transpose
  rw [Matrix.conjTranspose_eq_transpose_of_trivial,Matrix.transpose_transpose,ht] at hh
  have hb := norm_even_le_symmetric_trace (Matrix.isSymm_mul_transpose_self A) hq
  rw [hh,← pow_two,← pow_mul] at hb
  convert hb using 1
  congr 1
  omega

/-- The operator norm topology agrees with the finite entry topology. -/
theorem continuous_polynomial_matrix {d m n : ℕ}
    (A : (Fin m → Fin d → ℝ) → Mat n)
    (hA : ∀ i l, IsPolyFn (fun v => A v i l)) : Continuous A := by
  exact continuous_pi (fun i => continuous_pi (fun l => (hA i l).continuous))

/-- No moment-existence assumption is needed for the norm of an actual
entrywise-polynomial Gaussian matrix. -/
theorem integrable_polynomial_matrix_norm_four_mul {d m n q : ℕ}
    (A : (Fin m → Fin d → ℝ) → Mat n)
    (hA : ∀ i l, IsPolyFn (fun v => A v i l)) (hq : 0 < q) :
    Integrable (fun v => ‖A v‖^(4*q)) (gaussianSample d m) := by
  have hprod (i l : Fin n) : IsPolyFn (fun v => (A v*(A v).transpose) i l) := by
    simp only [Matrix.mul_apply,Matrix.transpose_apply]
    exact IsPolyFn.sum _ (fun c _ => (hA i c).mul (hA l c))
  have htrace := (IsPolyFn.trace_pow hprod (2*q)).integrable
  apply htrace.mono' ((continuous_polynomial_matrix A hA).norm.pow _).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun v => by
    change ‖‖A v‖^(4*q)‖ ≤ _
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    exact norm_four_mul_le_trace_mul_transpose (A v) hq)

/-- Every lower integer norm moment exists as well. -/
theorem integrable_polynomial_matrix_norm_pow {d m n : ℕ}
    (A : (Fin m → Fin d → ℝ) → Mat n)
    (hA : ∀ i l, IsPolyFn (fun v => A v i l)) (p : ℕ) :
    Integrable (fun v => ‖A v‖^p) (gaussianSample d m) := by
  have hh := integrable_polynomial_matrix_norm_four_mul A hA (Nat.succ_pos p)
  have hhR : Integrable (fun v => ‖A v‖^((4*(p+1) : ℕ) : ℝ)) (gaussianSample d m) := by
    simpa only [Real.rpow_natCast] using hh
  have hlo := integrable_norm_rpow_of_le (continuous_polynomial_matrix A hA).aestronglyMeasurable
    (Nat.cast_nonneg p : (0 : ℝ) ≤ p)
    (Nat.cast_nonneg (4*(p+1)) : (0 : ℝ) ≤ (4*(p+1) : ℕ))
    (show (p : ℝ) ≤ (4*(p+1) : ℕ) by exact_mod_cast (by omega : p ≤ 4*(p+1))) hhR
  simpa only [Real.rpow_natCast] using hlo

end Graph.OriginalEstimatesProof
end EllipsoidFitting

end
