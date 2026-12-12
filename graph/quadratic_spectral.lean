import graph.construction.moments
import graph.middle.tail_moments
import graph.fixed.cost

/-!
# Quadratic spectral

This module collects the following parts, each in its own section:

- `quadratic_spectral`: Sharp spectral bounds at a quadratic degree cost
- `quadratic_spectral_budget`: Weighted nonideal errors for linear vertex and log-coefficient budgets
-/

/-! ## `quadratic_spectral` -/

section

/-! # Sharp spectral bounds at a quadratic degree cost

A polylogarithmic trace order makes the relative Markov margin smaller than
the inverse eighth power of the activation degree. The two-radius trace bound
is linear in coefficient mass, including for the first-exit expansion.
-/

open Filter Topology Asymptotics MeasureTheory
namespace EllipsoidFitting.Graph.ProperRecursion
open Quantitative OriginalEstimatesProof.CorePhysical


private theorem eventually_noise_fits_log_margin :
    ∀ᶠ d : ℕ in atTop, 4 * Real.log (d : ℝ)^4 ≤ Real.exp (Real.log d / 4) := by
  have hh := (((isLittleO_pow_exp_pos_mul_atTop 4 (show (0:ℝ) < 1/4 by norm_num)).const_mul_left 4).comp_tendsto
    tendsto_log_dimension).eventuallyLE
  filter_upwards [hh] with d hd
  exact (le_abs_self _).trans (by simpa only [Function.comp_apply, id_eq,
    Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _), div_eq_inv_mul, one_div, mul_one] using hd)

/-- The two-radius noise fits a fraction of the inverse-eighth-power margin
when the quadratic vertex and log-coefficient costs fit a fixed dimension budget. -/
private theorem noise_cap_of_quadratic_cost {d K V : ℕ} {B A : ℝ} (hK : 1 ≤ K) (hB : 1 ≤ B)
    (hd : 0 < d) (hV : (V : ℝ) ≤ (B+1)*(K : ℝ)^2)
    (hA : A ≤ Real.exp (B * (K : ℝ)^2))
    (hcost : 10*(B+1)*(K : ℝ)^2 ≤ Real.log (d : ℝ)/4)
    (hroom : 4 * Real.log (d : ℝ)^4 ≤ Real.exp (Real.log d / 4)) :
    2 * ((3:ℝ)^(3*V) / Real.sqrt d) * A ≤ ((K : ℝ)^8)⁻¹ / 4 := by
  have hk : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hK2 := one_le_pow₀ hk (n := 2)
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hL : (K : ℝ)^2 ≤ Real.log (d : ℝ) := by
    nlinarith [mul_nonneg (show 0 ≤ B by linarith) (sq_nonneg (K : ℝ))]
  have h3 : (3:ℝ)^(3*V) ≤ Real.exp (6*(V : ℝ)) := by
    calc
      _ ≤ (Real.exp 2)^(3*V) := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 2]) _
      _ = _ := by rw [←Real.exp_nat_mul]; push_cast; ring_nf
  have hprod : 2 * (3:ℝ)^(3*V) * A ≤ Real.exp (Real.log d / 4) := by
    calc
      _ ≤ (Real.exp 1 * Real.exp (6*(V : ℝ))) * Real.exp (B*(K : ℝ)^2) :=
        mul_le_mul_of_nonneg_left hA (by positivity) |>.trans
          (mul_le_mul_of_nonneg_right (mul_le_mul (by linarith [Real.add_one_le_exp 1]) h3
            (by positivity) (Real.exp_nonneg _)) (Real.exp_nonneg _))
      _ ≤ _ := by
        rw [←Real.exp_add, ←Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith [mul_nonneg (show 0 ≤ B by linarith) (sq_nonneg (K : ℝ))]
  have hs : Real.sqrt (d : ℝ) = Real.exp (Real.log d / 4) * Real.exp (Real.log d / 4) := by
    rw [←Real.exp_add, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hd']
    congr 1
    ring
  have hk8 : (K : ℝ)^8 ≤ Real.log (d : ℝ)^4 := by
    simpa only [← pow_mul] using pow_le_pow_left₀ (sq_nonneg (K : ℝ)) hL 4
  have hks : 4*(K : ℝ)^8 ≤ Real.exp (Real.log d / 4) := (mul_le_mul_of_nonneg_left hk8 (by norm_num : (0:ℝ) ≤ 4)).trans hroom
  rw [show 2 * (3^(3*V) / Real.sqrt d) * A = (2 * 3^(3*V) * A) / Real.sqrt d by ring, hs]
  have hE := Real.exp_pos (Real.log d / 4)
  calc
    _ ≤ Real.exp (Real.log d / 4) / (Real.exp (Real.log d / 4) * Real.exp (Real.log d / 4)) :=
      div_le_div_of_nonneg_right hprod (by positivity)
    _ = (Real.exp (Real.log d / 4))⁻¹ := by field_simp
    _ ≤ _ := by
      rw [div_eq_mul_inv ((K:ℝ)^8)⁻¹ 4, ← mul_inv_rev]
      exact (inv_le_inv₀ hE (by positivity)).mpr hks



end EllipsoidFitting.Graph.ProperRecursion

end

/-! ## `quadratic_spectral_budget` -/

section

/-! # Weighted nonideal errors for linear vertex and log-coefficient budgets -/

open Filter Topology Asymptotics
namespace EllipsoidFitting.Graph
open Quantitative

private theorem linear_vertex_cap {c : ℝ} (hc : 1 ≤ c) (K : ℕ → ℕ)
    (hK : ∀ᶠ d in atTop, 1 ≤ K d)
    (hcost : ∀ᶠ d in atTop, quarticGraphCost c * (K d : ℝ)^2 ≤ Real.log (d : ℝ)/4) :
    ∀ᶠ d in atTop, c*(K d : ℝ) ≤ Real.log (d : ℝ) := by
  have hc' : c ≤ quarticGraphCost c := by unfold quarticGraphCost; nlinarith [sq_nonneg (c+1)]
  filter_upwards [hK,hcost] with d hk hd
  have hk1 : 1 ≤ (K d : ℝ) := by exact_mod_cast hk
  have hk2 : (K d : ℝ) ≤ (K d : ℝ)^2 := by nlinarith [sq_nonneg ((K d : ℝ)-1)]
  have h1 := mul_le_mul_of_nonneg_left hk2 (by linarith : 0 ≤ c)
  have h2 := mul_le_mul_of_nonneg_right hc' (sq_nonneg (K d : ℝ))
  nlinarith [mul_nonneg (show 0 ≤ c by linarith) (Nat.cast_nonneg (K d) : (0:ℝ)≤ K d)]



end EllipsoidFitting.Graph

end
