import graph.vertical.angular.matrix_insertion
import graph.mp.gram_primal_inverse_eventual
import graph.mp.forced_recurrence
import graph.mp.inverse_insertion
import graph.mp.weighted_binomial_bound
import graph.vertical.angular.leverage_decomposition
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Inverse uniform second insertion

This module collects the following parts, each in its own section:

- `inverse_second_insertion_algebra`
- `inverse_uniform_first_insertion`
- `inverse_uniform_second_insertion`
-/

/-! ## `inverse_second_insertion_algebra` -/

section

open Matrix Polynomial
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MPInsertion
open MPInverse MPForcedRecurrence GaussianIBP
variable {m : ℕ}

noncomputable def secondInsertionLinear (G M : Mat m) : ℝ[X] →ₗ[ℝ] Mat m where
  toFun p := matrixSecondInsertion G p M
  map_add' := matrixSecondInsertion_add G M
  map_smul' c p := by
    change (c • p).sum (fun n a => a • secondInsertionWord G n M) =
      c • p.sum (fun n a => a • secondInsertionWord G n M)
    rw [Polynomial.sum_smul_index p c _ (fun n => by simp)]
    simp only [Polynomial.smul_sum, smul_smul]

theorem matrixSecondInsertion_sub (G M : Mat m) (p q : ℝ[X]) :
    matrixSecondInsertion G (p-q) M = matrixSecondInsertion G p M-matrixSecondInsertion G q M :=
  (secondInsertionLinear G M).map_sub p q

theorem matrixSecondInsertion_C_mul (G M : Mat m) (c : ℝ) (p : ℝ[X]) :
    matrixSecondInsertion G (C c*p) M = c • matrixSecondInsertion G p M := by
  rw [←Polynomial.smul_eq_C_mul]
  exact (secondInsertionLinear G M).map_smul c p

@[simp] theorem matrixSecondInsertion_C (G M : Mat m) (c : ℝ) :
    matrixSecondInsertion G (C c) M = 0 := by
  rw [←Polynomial.monomial_zero_left, matrixSecondInsertion_monomial]
  simp [secondInsertionWord]

@[simp] theorem matrixSecondInsertion_one (G M : Mat m) : matrixSecondInsertion G 1 M = 0 := by
  simpa only [Polynomial.C_1] using matrixSecondInsertion_C G M 1

@[simp] theorem matrixSecondInsertion_X (G M : Mat m) : matrixSecondInsertion G X M = 0 := by
  rw [←Polynomial.monomial_one_one_eq_X, matrixSecondInsertion_monomial]
  simp [secondInsertionWord]

theorem matrixSecondInsertion_X_mul (G M : Mat m) (p : ℝ[X]) :
    matrixSecondInsertion G (X*p) M =
      (2 : ℝ) • (M*matrixInsertion G p M)+G*matrixSecondInsertion G p M := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [mul_add, matrixSecondInsertion_add, map_add, LinearMap.add_apply, ihp, ihq, smul_add]
    abel
  | monomial n c =>
    rw [Polynomial.X_mul_monomial, matrixSecondInsertion_monomial,
      matrixSecondInsertion_monomial, matrixInsertion_monomial]
    simp only [LinearMap.smul_apply, secondInsertionWord, smul_add, smul_smul,
      mul_smul_comm ]
    module

theorem matrixSecondInsertion_X_sub_C_mul (G M : Mat m) (p : ℝ[X]) (c : ℝ) :
    matrixSecondInsertion G ((X-C c)*p) M =
      (2 : ℝ) • (M*matrixInsertion G p M)+(G-c • (1 : Mat m))*matrixSecondInsertion G p M := by
  rw [sub_mul, matrixSecondInsertion_sub, matrixSecondInsertion_X_mul, matrixSecondInsertion_C_mul]
  simp only [sub_mul, smul_mul_assoc, one_mul]
  abel

theorem matrixSecondInsertion_mpOrthogonal_add_two (γ : ℝ) (G M : Mat m) (n : ℕ) :
    matrixSecondInsertion G (mpOrthogonal γ (n+2)) M =
      (2 : ℝ) • (M*matrixInsertion G (mpOrthogonal γ (n+1)) M)+
        (G-(1+γ) • (1 : Mat m))*matrixSecondInsertion G (mpOrthogonal γ (n+1)) M-
          γ • matrixSecondInsertion G (mpOrthogonal γ n) M := by
  rw [mpOrthogonal_add_two, matrixSecondInsertion_sub,
    matrixSecondInsertion_X_sub_C_mul, matrixSecondInsertion_C_mul]

noncomputable def leftMatrixOperator (G : Mat m) : Mat m →ₗ[ℝ] Mat m where
  toFun X := G*X
  map_add' X Y := mul_add G X Y
  map_smul' c X := mul_smul_comm c G X

theorem leftMatrixOperator_shifted_apply (γ : ℝ) (G X : Mat m) :
    shiftedOperator γ (leftMatrixOperator G) X = (G-(1+γ) • (1 : Mat m))*X := by
  simp only [shiftedOperator, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    leftMatrixOperator, LinearMap.coe_mk, AddHom.coe_mk, sub_mul, smul_mul_assoc, one_mul]

theorem leftMatrixOperator_propagator_apply (γ : ℝ) (G X : Mat m) (n : ℕ) :
    propagator γ (leftMatrixOperator G) n X = aeval G (mpOrthogonal γ n)*X := by
  induction n using Nat.twoStepInduction with
  | zero => simp [mpOrthogonal_zero]
  | one => simp [mpOrthogonal_one, leftMatrixOperator_shifted_apply, Algebra.algebraMap_eq_smul_one, add_smul]
  | more n ih0 ih1 =>
    rw [propagator_add_two_apply, leftMatrixOperator_shifted_apply, ih0, ih1,
      aeval_mpOrthogonal_add_two]
    simp only [sub_mul, smul_mul_assoc, mul_assoc]

/-- Exact ordered second response. Its forcing is the actual first
insertion, with M retained on the left; no commuting rule is used. -/
theorem matrixSecondInsertion_mpOrthogonal_eq_response (γ : ℝ) (G M : Mat m) (n : ℕ) :
    matrixSecondInsertion G (mpOrthogonal γ n) M =
      response γ (leftMatrixOperator G)
        (fun r => (2 : ℝ) • (M*matrixInsertion G (mpOrthogonal γ r) M)) n := by
  let g : ℕ → Mat m := fun r => matrixSecondInsertion G (mpOrthogonal γ r) M
  have hg0 : g 0 = 0 := by simp [g, mpOrthogonal_zero]
  have hg1 : g 1 = 0 := by simp [g, mpOrthogonal_one, matrixSecondInsertion_sub, matrixSecondInsertion_add]
  have hf : forcing γ (leftMatrixOperator G) g =
      fun r => (2 : ℝ) • (M*matrixInsertion G (mpOrthogonal γ r) M) := by
    funext r
    cases r with
    | zero => simp [forcing, hg0, hg1, mpOrthogonal_zero]
    | succ r =>
      rw [forcing, leftMatrixOperator_shifted_apply]
      dsimp only [g]
      rw [matrixSecondInsertion_mpOrthogonal_add_two]
      module
  have hh := sequence_eq_propagator_add_response γ (leftMatrixOperator G) g n
  rw [hg0, map_zero, zero_add, hf] at hh
  exact hh

end EllipsoidFitting.Graph.MPInsertion

end

/-! ## `inverse_uniform_first_insertion` -/

section

open Matrix Polynomial
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.MPInsertion
open MPInverse MPForcedRecurrence CompressedLiftGram GaussianIBP
variable {m : ℕ}

theorem insertion_triangle_le_rectangle (N : ℕ) (f : ℕ×ℕ → ℝ)
    (hf : ∀a, 0 ≤ f a) :
    (∑n∈Finset.range N, ∑a∈Finset.HasAntidiagonal.antidiagonal n, f a) ≤
      ∑a∈(Finset.range (N+1)) ×ˢ (Finset.range (N+1)), f a := by
  have hd : Set.PairwiseDisjoint (↑(Finset.range N) : Set ℕ)
      (fun n : ℕ => Finset.HasAntidiagonal.antidiagonal n) := by
    intro n hn k hk hne
    apply Finset.disjoint_left.mpr
    intro a ha hb
    exact hne ((Finset.HasAntidiagonal.mem_antidiagonal.mp ha).symm.trans
      (Finset.HasAntidiagonal.mem_antidiagonal.mp hb))
  rw [←Finset.sum_biUnion hd]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro a ha
    obtain ⟨n, hn, ha⟩ := Finset.mem_biUnion.mp ha
    have hnN := Finset.mem_range.mp hn
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp ha
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
  · intro a _ _
    exact hf a

theorem sum_norm_mpOrthogonal_insertion_succ_le {G : Mat m} (M : Mat m) {γ : ℝ}
    (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hG : QFBound (G-(1+γ) • (1 : Mat m)) (2*Real.sqrt γ*(1001/1000 : ℝ))) (N : ℕ) :
    (∑n∈Finset.range N, ‖matrixInsertion G (mpOrthogonal γ (n+1)) M‖) ≤ 65536*‖M‖ := by
  let a : ℕ → ℝ := fun n => (n+1 : ℝ)*(15/16 : ℝ)^n
  have ha (n : ℕ) : 0 ≤ a n := by dsimp [a]; positivity
  have hsum : (∑n∈Finset.range (N+1), a n) ≤ 256 := by
    have hs := finite_damped_kernel_le
      (by norm_num : (0 : ℝ) ≤ 15/16) (by norm_num : (15/16 : ℝ) < 1) (Finset.range (N+1))
    norm_num at hs
    exact hs
  have hp (n : ℕ) : ‖aeval G (mpOrthogonal γ n)‖ ≤ a n := by
    simpa only [a, Nat.cast_add, Nat.cast_one] using
      norm_aeval_mpOrthogonal_le_of_mp_window hγ hγ1 hG n
  have ht (r s : ℕ) :
      ‖aeval G (mpOrthogonal γ r)*M*aeval G (mpOrthogonal γ s)‖ ≤ ‖M‖*(a r*a s) := by
    calc
      _ ≤ (‖aeval G (mpOrthogonal γ r)‖*‖M‖)*‖aeval G (mpOrthogonal γ s)‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (a r*‖M‖)*a s :=
        mul_le_mul (mul_le_mul_of_nonneg_right (hp r) (norm_nonneg _)) (hp s)
          (norm_nonneg _) (mul_nonneg (ha r) (norm_nonneg _))
      _ = _ := by ring
  calc
    _ ≤ ∑n∈Finset.range N, ∑rs∈Finset.HasAntidiagonal.antidiagonal n,
        ‖M‖*(a rs.1*a rs.2) := by
      apply Finset.sum_le_sum
      intro n _
      rw [matrixInsertion_mpOrthogonal_antidiagonal]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun rs _ => ht rs.1 rs.2))
    _ ≤ ∑rs∈(Finset.range (N+1)) ×ˢ (Finset.range (N+1)), ‖M‖*(a rs.1*a rs.2) :=
      insertion_triangle_le_rectangle N _ (fun rs => by positivity)
    _ = ‖M‖*((∑r∈Finset.range (N+1), a r)*(∑s∈Finset.range (N+1), a s)) := by
      simp only [Finset.sum_product, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
    _ ≤ ‖M‖*(256*256) := mul_le_mul_of_nonneg_left
      (mul_le_mul hsum hsum (Finset.sum_nonneg (fun n _ => ha n)) (by norm_num)) (norm_nonneg _)
    _ = _ := by ring

theorem sum_norm_mpOrthogonal_insertion_le {G : Mat m} (M : Mat m) {γ : ℝ}
    (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hG : QFBound (G-(1+γ) • (1 : Mat m)) (2*Real.sqrt γ*(1001/1000 : ℝ))) (N : ℕ) :
    (∑n∈Finset.range N, ‖matrixInsertion G (mpOrthogonal γ n) M‖) ≤ 65536*‖M‖ := by
  cases N with
  | zero => simp
  | succ N =>
    rw [Finset.sum_range_succ']
    simp only [mpOrthogonal_zero, matrixInsertion_one, LinearMap.zero_apply, norm_zero, add_zero]
    exact sum_norm_mpOrthogonal_insertion_succ_le M hγ hγ1 hG N

/-- A genuine noncommuting, cutoff-independent first derivative estimate.
The matrix direction remains between its two original MP factors. -/
theorem norm_matrixInsertion_mpInverse_uniform {G : Mat m} (M : Mat m) {γ : ℝ}
    (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hG : QFBound (G-(1+γ) • (1 : Mat m)) (2*Real.sqrt γ*(1001/1000 : ℝ))) (L : ℕ) :
    ‖matrixInsertion G (mpInversePolynomial γ L) M‖ ≤ 65536*‖M‖ := by
  have hs (n : ℕ) : (-1 : ℝ[X])^n = C ((-1 : ℝ)^n) := by simp
  rw [mpInversePolynomial]
  simp only [map_sum, LinearMap.sum_apply, hs, matrixInsertion_C_mul, LinearMap.smul_apply]
  apply (norm_sum_le _ _).trans
  simp only [norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact sum_norm_mpOrthogonal_insertion_le M hγ hγ1 hG (L+1)

theorem norm_eval_angular_mpInverse_derivative_le {d : ℕ} (v : Fin m → Fin d → ℝ)
    (a b : Fin d) {γ : ℝ} (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ))) (L : ℕ) :
    ‖evalPolyMatrix (fun rc => v rc.1 rc.2)
      (angularPolyMatrix a b (aeval (offdiagGramPolynomial d m) (mpInversePolynomial γ L)))‖ ≤
      65536*‖evalPolyMatrix (fun rc => v rc.1 rc.2)
        (angularPolyMatrix a b (offdiagGramPolynomial d m))‖ := by
  rw [eval_angular_aeval_matrix, offdiagGramPolynomial_eval]
  exact norm_matrixInsertion_mpInverse_uniform _ hγ hγ1 hG L

end EllipsoidFitting.Graph.MPInsertion

end

/-! ## `inverse_uniform_second_insertion` -/

section

open Matrix Polynomial
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.MPInsertion
open MPInverse MPForcedRecurrence CompressedLiftGram GaussianIBP
variable {m : ℕ}

theorem sum_strict_convolution_le_product (a b : ℕ → ℝ)
    (ha : ∀n, 0 ≤ a n) (hb : ∀n, 0 ≤ b n) (N : ℕ) :
    (∑n∈Finset.range N, ∑r∈Finset.range n, a (n-1-r)*b r) ≤
      (∑k∈Finset.range N, a k)*(∑r∈Finset.range N, b r) := by
  cases N with
  | zero => simp
  | succ N =>
    calc
      _ = ∑n∈Finset.range N, ∑r∈Finset.range (n+1), a (n-r)*b r := by
        rw [Finset.sum_range_succ']
        simp only [Nat.add_sub_cancel, Finset.sum_range_zero, add_zero]
      _ = ∑r∈Finset.range N, ∑k∈Finset.range (N-r), a k*b r :=
        Finset.sum_range_diag_flip N (fun r k => a k*b r)
      _ ≤ ∑r∈Finset.range N, ∑k∈Finset.range (N+1), a k*b r := by
        apply Finset.sum_le_sum
        intro r _
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact Finset.range_mono (by omega)
        · intro k _ _
          exact mul_nonneg (ha k) (hb r)
      _ ≤ ∑r∈Finset.range (N+1), ∑k∈Finset.range (N+1), a k*b r := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact Finset.range_mono (by omega)
        · intro r _ _
          exact Finset.sum_nonneg (fun k _ => mul_nonneg (ha k) (hb r))
      _ = _ := by simp only [Finset.mul_sum, Finset.sum_mul]

theorem sum_norm_left_mp_response_le {G : Mat m} {γ : ℝ}
    (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hG : QFBound (G-(1+γ) • (1 : Mat m)) (2*Real.sqrt γ*(1001/1000 : ℝ)))
    (F : ℕ → Mat m) (N : ℕ) :
    (∑n∈Finset.range N, ‖response γ (leftMatrixOperator G) F n‖) ≤
      256*(∑r∈Finset.range N, ‖F r‖) := by
  let a : ℕ → ℝ := fun n => (n+1 : ℝ)*(15/16 : ℝ)^n
  have ha (n : ℕ) : 0 ≤ a n := by dsimp [a]; positivity
  have hp (n : ℕ) (X : Mat m) :
      ‖propagator γ (leftMatrixOperator G) n X‖ ≤ a n*‖X‖ := by
    rw [leftMatrixOperator_propagator_apply]
    apply (norm_mul_le _ _).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    simpa only [a, Nat.cast_add, Nat.cast_one] using
      norm_aeval_mpOrthogonal_le_of_mp_window hγ hγ1 hG n
  have hi (n r : ℕ) (hr : r ∈ Finset.range n) :
      ‖impulse γ (leftMatrixOperator G) (n-r) (F r)‖ ≤ a (n-1-r)*‖F r‖ := by
    have hn : n-r=(n-1-r)+1 := by have hh := Finset.mem_range.mp hr; omega
    rw [hn, impulse_succ]
    exact hp _ _
  have hs : (∑n∈Finset.range N, a n) ≤ 256 := by
    have hh := finite_damped_kernel_le (by norm_num : (0 : ℝ) ≤ 15/16)
      (by norm_num : (15/16 : ℝ) < 1) (Finset.range N)
    norm_num at hh
    exact hh
  calc
    _ ≤ ∑n∈Finset.range N, ∑r∈Finset.range n, a (n-1-r)*‖F r‖ := by
      apply Finset.sum_le_sum
      intro n _
      unfold response
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun r hr => hi n r hr))
    _ ≤ (∑n∈Finset.range N, a n)*(∑r∈Finset.range N, ‖F r‖) :=
      sum_strict_convolution_le_product a (fun r => ‖F r‖) ha (fun _ => norm_nonneg _) N
    _ ≤ _ := mul_le_mul_of_nonneg_right hs (Finset.sum_nonneg (fun _ _ => norm_nonneg _))

/-- The ordered second MP response is bounded before summing the inverse
signs. Three genuine propagator masses give 2·256³, independently of L. -/
theorem sum_norm_mpOrthogonal_secondInsertion_le {G : Mat m} (M : Mat m) {γ : ℝ}
    (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hG : QFBound (G-(1+γ) • (1 : Mat m)) (2*Real.sqrt γ*(1001/1000 : ℝ))) (N : ℕ) :
    (∑n∈Finset.range N, ‖matrixSecondInsertion G (mpOrthogonal γ n) M‖) ≤
      33554432*‖M‖^2 := by
  simp_rw [matrixSecondInsertion_mpOrthogonal_eq_response]
  apply (sum_norm_left_mp_response_le hγ hγ1 hG _ N).trans
  have hsum : (∑r∈Finset.range N, ‖(2 : ℝ) • (M*matrixInsertion G (mpOrthogonal γ r) M)‖) ≤
      2*‖M‖*(∑r∈Finset.range N, ‖matrixInsertion G (mpOrthogonal γ r) M‖) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro r _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)
  have hfirst := sum_norm_mpOrthogonal_insertion_le M hγ hγ1 hG N
  calc
    _ ≤ 256*(2*‖M‖*(∑r∈Finset.range N, ‖matrixInsertion G (mpOrthogonal γ r) M‖)) :=
      mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ 256*(2*‖M‖*(65536*‖M‖)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hfirst (by positivity)) (by norm_num)
    _ = _ := by ring

theorem norm_matrixSecondInsertion_mpInverse_uniform {G : Mat m} (M : Mat m) {γ : ℝ}
    (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hG : QFBound (G-(1+γ) • (1 : Mat m)) (2*Real.sqrt γ*(1001/1000 : ℝ))) (L : ℕ) :
    ‖matrixSecondInsertion G (mpInversePolynomial γ L) M‖ ≤ 33554432*‖M‖^2 := by
  change ‖secondInsertionLinear G M (mpInversePolynomial γ L)‖ ≤ _
  have hs (n : ℕ) : (-1 : ℝ[X])^n = C ((-1 : ℝ)^n) := by simp
  rw [mpInversePolynomial, map_sum]
  change ‖∑n∈Finset.range (L+1), matrixSecondInsertion G
    ((-1 : ℝ[X])^n*mpOrthogonal γ n) M‖ ≤ _
  simp only [hs, matrixSecondInsertion_C_mul]
  apply (norm_sum_le _ _).trans
  simp only [norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact sum_norm_mpOrthogonal_secondInsertion_le M hγ hγ1 hG (L+1)

/-- The actual polynomial angular kernel Hessian, on the original MP
window. This pointwise estimate does not localize any Ward identity. -/
theorem norm_angularKernelHessian_mpInverse_le {d : ℕ}
    (v : Fin m → Fin d → ℝ) (a b : Fin d) {γ : ℝ}
    (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ))) (L : ℕ) :
    ‖evalPolyMatrix (fun rc => v rc.1 rc.2)
      (angularKernelHessian a b (mpInversePolynomial γ L))‖ ≤
      33554432*‖evalPolyMatrix (fun rc => v rc.1 rc.2)
        (angularPolyMatrix a b (offdiagGramPolynomial d m))‖^2 := by
  rw [angularKernelHessian_eval]
  exact norm_matrixSecondInsertion_mpInverse_uniform _ hγ hγ1 hG L

theorem norm_eval_angular_mpInverse_twice_le {d : ℕ}
    (v : Fin m → Fin d → ℝ) (a b : Fin d) {γ : ℝ}
    (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ))) (L : ℕ) :
    ‖evalPolyMatrix (fun rc => v rc.1 rc.2)
      (angularPolyMatrix a b (angularPolyMatrix a b
        (aeval (offdiagGramPolynomial d m) (mpInversePolynomial γ L))))‖ ≤
      65536*‖evalPolyMatrix (fun rc => v rc.1 rc.2)
        (angularPolyMatrix a b (angularPolyMatrix a b (offdiagGramPolynomial d m)))‖+
      33554432*‖evalPolyMatrix (fun rc => v rc.1 rc.2)
        (angularPolyMatrix a b (offdiagGramPolynomial d m))‖^2 := by
  rw [eval_angular_aeval_matrix_twice, offdiagGramPolynomial_eval]
  exact (norm_add_le _ _).trans (add_le_add
    (norm_matrixInsertion_mpInverse_uniform _ hγ hγ1 hG L)
    (norm_matrixSecondInsertion_mpInverse_uniform _ hγ hγ1 hG L))

end EllipsoidFitting.Graph.MPInsertion

end
