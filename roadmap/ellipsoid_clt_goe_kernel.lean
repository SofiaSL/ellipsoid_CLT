import roadmap.ellipsoid_clt_goe_chebyshev
import roadmap.ellipsoid_clt_goe_moments

/-!
# The two-variable semicircle recurrence in Chebyshev coordinates

Multiplication by the coordinate shifts one Chebyshev mode up and one mode down.
A convolution with the semicircle moments shifts a coefficient up by one.
These two identities diagonalize the mixed trace recurrence.
-/

noncomputable section
open Filter MeasureTheory Polynomial
namespace EllipsoidFitting.CriticalCLT.GOE
open Quantitative Graph.OriginalEstimatesProof

private def coeffPower (n j : ℕ) := chebCoeff (fun x => x ^ n) j

private lemma coeffPower_zero (n : ℕ) : coeffPower n 0 = unitSemicircleMoment n := by
  simp [coeffPower, chebCoeff, unitSemicircleMoment]

private lemma coeffPower_one (n : ℕ) : coeffPower n 1 = unitSemicircleMoment (n+1) := by
  simp only [coeffPower, chebCoeff_one_eq, unitSemicircleMoment, pow_succ]

private lemma coeffPower_vanish {n j : ℕ} (h : n < j) : coeffPower n j = 0 := by
  unfold coeffPower
  simpa only [eval_X_pow] using chebCoeff_polynomial_eq_zero_of_degree_lt ((X:ℝ[X])^n) j
    (by rw [degree_X_pow]; exact_mod_cast h)

private lemma coeffPower_step (n j : ℕ) :
    coeffPower (n+1) (j+1) = coeffPower n (j+2) + coeffPower n j := by
  have hpt (x : ℝ) :
      x^(n+1) * (Chebyshev.U ℝ (↑(j+1:ℕ))).eval (x/2) * semicircleDensity x =
      x^n * (Chebyshev.U ℝ (↑(j+2:ℕ))).eval (x/2) * semicircleDensity x +
        x^n * (Chebyshev.U ℝ (j:ℤ)).eval (x/2) * semicircleDensity x := by
    push_cast
    rw [Chebyshev.U_add_two, eval_sub, eval_mul, eval_mul, eval_ofNat, eval_X]
    ring
  unfold coeffPower chebCoeff
  simp_rw [hpt]
  exact integral_add
    (integrable_mul_semicircleDensity
      (g := fun x => x^n * (Chebyshev.U ℝ (↑(j+2:ℕ))).eval (x/2)) (by fun_prop))
    (integrable_mul_semicircleDensity
      (g := fun x => x^n * (Chebyshev.U ℝ (j:ℤ)).eval (x/2)) (by fun_prop))

private lemma coeffPower_shift (n j : ℕ) : coeffPower n (j+1) =
    ∑ k ∈ Finset.range n, unitSemicircleMoment k * coeffPower (n-1-k) j := by
  induction n generalizing j with
  | zero => simp [coeffPower_vanish]
  | succ n ih =>
    cases j with
    | zero =>
      simp only [zero_add, coeffPower_one, coeffPower_zero]
      exact semicircle_recursion _
    | succ j =>
      rw [coeffPower_step, ih, ih, ← Finset.sum_add_distrib, Finset.sum_range_succ _ n,
        Nat.add_sub_cancel, Nat.sub_self, coeffPower_vanish (by omega : 0 < j+1), mul_zero,
        add_zero]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.mp hk
      rw [show n-k = n-1-k+1 by omega, coeffPower_step, mul_add]

private lemma coeffPower_shift_right (n j : ℕ) : coeffPower n (j+1) =
    ∑ k ∈ Finset.range n, coeffPower k j * unitSemicircleMoment (n-1-k) := by
  rw [coeffPower_shift, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  rw [show n-1-(n-1-k) = k by omega, mul_comm]

private def kernelAt (r : ℝ) (N n m : ℕ) :=
  ∑ j ∈ Finset.range N, coeffPower n j * coeffPower m j * r^j

private lemma kernelAt_step (r : ℝ) {N n : ℕ} (m : ℕ) (hn : n+1 < N) :
    kernelAt r N (n+1) m =
    (∑ j ∈ Finset.range N, coeffPower n (j+1) * coeffPower m j * r^j) +
      r * ∑ j ∈ Finset.range N, coeffPower n j * coeffPower m (j+1) * r^j := by
  cases N with
  | zero => omega
  | succ N =>
    rw [kernelAt, Finset.sum_range_succ', Finset.sum_range_succ'
      (fun j => coeffPower n (j+1) * coeffPower m j * r^j) N,
      Finset.sum_range_succ (fun j => coeffPower n j * coeffPower m (j+1) * r^j) N,
      coeffPower_vanish (show n < N by omega), zero_mul, zero_mul, add_zero,
      coeffPower_zero (n+1), zero_add, coeffPower_one n]
    rw [add_right_comm _ (unitSemicircleMoment _ * _ * _), Finset.mul_sum,
      ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coeffPower_step, pow_succ]
    ring

private lemma kernelAt_recursion (r : ℝ) {N n : ℕ} (m : ℕ) (hn : n+1 < N) :
    kernelAt r N (n+1) m =
      (∑ k ∈ Finset.range n, unitSemicircleMoment k * kernelAt r N (n-1-k) m) +
      r * ∑ k ∈ Finset.range m, kernelAt r N n k * unitSemicircleMoment (m-1-k) := by
  rw [kernelAt_step r m hn]
  congr 1
  · simp only [coeffPower_shift n, kernelAt, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
  · congr 1
    simp only [coeffPower_shift_right m, kernelAt, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring

private lemma mixed_monomial {R : ℕ → ℕ → ℝ} {r : ℝ}
    (h0 : ∀ m, R 0 m = unitSemicircleMoment m)
    (h : ∀ n m, R (n+1) m =
      (∑ k ∈ Finset.range n, unitSemicircleMoment k * R (n-1-k) m) +
      r * ∑ k ∈ Finset.range m, R n k * unitSemicircleMoment (m-1-k))
    {N n : ℕ} (m : ℕ) (hn : n < N) : R n m = kernelAt r N n m := by
  induction n using Nat.strong_induction_on generalizing m with
  | ind n ih =>
    cases n with
    | zero =>
      rw [h0, kernelAt, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hn)]
      · simp [coeffPower_zero, unitSemicircleMoment, integral_semicircleDensity]
      · intro j _ hj
        rw [coeffPower_vanish (Nat.pos_of_ne_zero hj), zero_mul, zero_mul]
    | succ n =>
      rw [h, kernelAt_recursion r m hn]
      congr 1
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [ih (n-1-k) (by omega) m (by omega)]
      · congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [ih n (by omega) k (by omega)]

private lemma coeff_eval_expand {p : ℝ[X]} {n : ℕ} (hp : p.natDegree < n) (j : ℕ) :
    chebCoeff (fun x => p.eval x) j = ∑ k ∈ Finset.range n, p.coeff k * coeffPower k j := by
  unfold chebCoeff
  simp_rw [eval_eq_sum_range' hp, Finset.sum_mul]
  rw [integral_finsetSum _ (fun k _ => integrable_mul_semicircleDensity
    (g := fun x => p.coeff k * x^k * (Chebyshev.U ℝ j).eval (x/2)) (by fun_prop))]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [coeffPower, chebCoeff, mul_assoc, integral_const_mul]

/-- The weighted Chebyshev pairing of two polynomial tests equals their mixed moment
under the semicircle recurrence. The cutoff only needs to cover the first degree. -/
theorem mixed_kernel {R : ℕ → ℕ → ℝ} {r : ℝ}
    (h0 : ∀ m, R 0 m = unitSemicircleMoment m)
    (h : ∀ n m, R (n+1) m =
      (∑ k ∈ Finset.range n, unitSemicircleMoment k * R (n-1-k) m) +
      r * ∑ k ∈ Finset.range m, R n k * unitSemicircleMoment (m-1-k))
    (p q : ℝ[X]) {n m N : ℕ} (hp : p.natDegree < n) (hq : q.natDegree < m)
    (hp' : p.natDegree < N) (_hq' : q.natDegree < N) :
    (∑ k ∈ Finset.range n, ∑ l ∈ Finset.range m, (p.coeff k * q.coeff l) * R k l) =
    ∑ j ∈ Finset.range N, chebCoeff (fun x => p.eval x) j *
      chebCoeff (fun x => q.eval x) j * r^j := by
  have hw (k l : ℕ) : (p.coeff k * q.coeff l) * R k l =
      (p.coeff k * q.coeff l) * kernelAt r N k l := by
    by_cases hk : k < N
    · rw [mixed_monomial h0 h l hk]
    · simp [coeff_eq_zero_of_natDegree_lt (show p.natDegree < k by omega)]
  simp only [hw, coeff_eval_expand hp, coeff_eval_expand hq, kernelAt, Finset.sum_mul_sum]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.range N) (t := Finset.range n)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

end EllipsoidFitting.CriticalCLT.GOE
