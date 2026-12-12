module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-! # Uniform error of a truncated binomial aspect factor

When the product of the integer exponent and the aspect perturbation has
size at most one half, truncation at degree h-1 costs at most twice the
h-th power of that product. -/

public section

open scoped BigOperators
namespace EllipsoidFitting.Roadmap.ProfileEscape

theorem truncated_aspect_error (a h : ℕ) (x : ℝ) (hs : (a:ℝ)*|x| ≤ 1/2) :
    |(1+x)^a - ∑ j ∈ Finset.range h, (a.choose j:ℝ)*x^j| ≤ 2*((a:ℝ)*|x|)^h := by
  let w (j : ℕ) := (a.choose j:ℝ)*x^j
  let z := (a:ℝ)*|x|
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hp : (1+x)^a = ∑ j ∈ Finset.range (a+1), w j := by
    rw [add_comm,add_pow]
    simp [w,mul_comm]
  have hpad : (∑ j ∈ Finset.range (a+1), w j) = ∑ j ∈ Finset.range (h+(a+1)), w j := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro j _ hj
    have hja : a < j := by simpa using hj
    simp [w,Nat.choose_eq_zero_of_lt hja]
  have ht (j : ℕ) : |w j| ≤ z^j := by
    rw [show |w j| = (a.choose j:ℝ)*|x|^j by simp [w,abs_mul,abs_pow]]
    dsimp only [z]
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow a j) (by positivity)
  change |(1+x)^a - ∑ j ∈ Finset.range h, w j| ≤ 2*z^h
  rw [hp,hpad,Finset.sum_range_add,add_sub_cancel_left]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ j ∈ Finset.range (a+1), z^h*(1/2:ℝ)^j := Finset.sum_le_sum fun j _ =>
      (ht (h+j)).trans ((pow_add z h j).le.trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz hs j) (pow_nonneg hz _)))
    _ ≤ z^h*2 := by
      rw [←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_geometric_two_le _) (pow_nonneg hz _)
    _ = _ := mul_comm ..

end EllipsoidFitting.Roadmap.ProfileEscape
