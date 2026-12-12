import graph.original.rates
import graph.construction.limits

/-!
# Cost

This module collects the following parts, each in its own section:

- `cost_rates`: Graph errors at a fixed quartic cost
- `cost_construction`: Threshold construction at a fixed quartic graph cost
-/

/-! ## `cost_rates` -/

section

/-! # Graph errors at a fixed quartic cost

A fixed quadratic vertex and log-coefficient budget only spends a fixed multiple
of the fourth power of the activation degree. Keeping that cost below a quarter
of the log dimension leaves a power of the dimension for every logarithmic margin.
-/

open Filter Topology Asymptotics

namespace EllipsoidFitting.Graph
open Quantitative

/-- The exponent constant of the weighted moment error for a common
quadratic vertex and log-coefficient cap `c K²`. -/
def quarticGraphCost (c : ℝ) : ℝ := 100 * (c + 1) ^ 2 + c



/-- A fixed exponential cost below `log d / 4` can be absorbed against
every fixed power of the logarithm. -/
theorem log_power_margin_of_fixed_cost (C q p : ℝ) (n : ℕ → ℝ)
    (hcost : ∀ᶠ d in atTop, C * n d ^ 4 ≤ Real.log (d : ℝ) / 4) :
    nonidealEnvelope C q n =o[atTop] (fun d => Real.log (d : ℝ) ^ p) := by
  have hdom : Tendsto (fun d : ℕ => Real.log (d : ℝ) ^ (q - p) *
      Real.exp (-(1 / 4 : ℝ) * Real.log (d : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (q - p) (1 / 4) (by norm_num)).comp
      tendsto_log_dimension
  apply isLittleO_of_tendsto'
  · filter_upwards [tendsto_log_dimension.eventually_gt_atTop 0] with d hd hz
    exact ((Real.rpow_pos_of_pos hd p).ne' hz).elim
  · refine squeeze_zero' ?_ ?_ hdom
    · filter_upwards [tendsto_log_dimension.eventually_gt_atTop 0] with d hd
      exact div_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg hd.le _))
        (Real.rpow_nonneg hd.le _)
    · filter_upwards [hcost, tendsto_log_dimension.eventually_gt_atTop 0] with d hc hd
      have he : nonidealEnvelope C q n d / Real.log (d : ℝ) ^ p =
          Real.exp (-Real.log (d : ℝ) / 2 + C * n d ^ 4) * Real.log (d : ℝ) ^ (q - p) := by
        rw [Real.rpow_sub hd]
        unfold nonidealEnvelope
        ring
      rw [he, mul_comm (Real.log (d : ℝ) ^ (q - p))]
      apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith))
        (Real.rpow_nonneg hd.le _)

end EllipsoidFitting.Graph

end

/-! ## `cost_construction` -/

section

/-! # Threshold construction at a fixed quartic graph cost

The degree is supplied as a sequence. All geometry constants are selected
before the sequence, so the degree prefactor can meet a finite budget.
-/

open Filter Topology Asymptotics MeasureTheory
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.ProperRecursion
open Quantitative VerticalTailVariance

/-- Exponential decay in a diverging, possibly rounded degree beats any of
its fixed powers independently of the degree's relationship to dimension. -/
theorem geometric_degree_isLittleO {K : ℕ → ℕ} (hK : Tendsto K atTop atTop)
    (n : ℕ) (s : ℝ) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    (fun d => (K d : ℝ) ^ n * r ^ K d) =o[atTop] (fun d => (K d : ℝ) ^ s) := by
  let c := -Real.log r
  have hc : 0 < c := neg_pos.mpr (Real.log_neg hr hr1)
  have h : (fun x : ℝ => x ^ n * Real.exp (-c * x)) =o[atTop]
      (fun x => Real.exp (-(c / 2) * x)) := by
    simpa only [Real.rpow_natCast, mul_comm] using
      (isLittleO_exp_mul_rpow_of_lt (n : ℝ) (show -c < -(c / 2) by linarith))
  have he (k : ℕ) : Real.exp (-c * (k : ℝ)) = r ^ k := by
    dsimp [c]
    rw [neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log hr]
  simpa only [Function.comp_def, he] using
    (h.trans (isLittleO_exp_neg_mul_rpow_atTop (show 0 < c / 2 by linarith) s)).comp_tendsto
      (tendsto_natCast_atTop_atTop.comp hK)

private theorem fixed_path_tail_small {K : ℕ → ℕ} (hK : Tendsto K atTop atTop)
    (hKpow : (fun d => (K d : ℝ) ^ (-8 : ℝ)) =o[atTop] sharpenedSlack 0)
    (m D S : ℕ → ℕ) (γ B δ e : ℕ → ℝ) (b : ℕ → ℕ → ℝ)
    (f : ℕ → DerivationTree →₀ ℝ)
    (I : ∀ d, OriginalGraphEstimates d (m d) (sharpenedTraceOrder 0 d) (γ d))
    (hγ : ∀ᶠ d in atTop, 0 ≤ γ d ∧ γ d ≤ 3 / 4)
    (hB : ∀ᶠ d in atTop, B d ≤ 25 * (12 * (K d : ℝ) + 3))
    (he0 : ∀ᶠ d in atTop, 0 ≤ e d) (he : e =o[atTop] sharpenedSlack 0)
    (hδ : ∀ᶠ d in atTop, 0 ≤ δ d ∧ δ d ≤ 1)
    (hni : (fun d => (I d).nonideal (pathTailVertexBudget (D d) (S d) (K d))
      (pathTailL1Budget (b d) (D d) (f d))) =o[atTop] sharpenedSlack 0) :
    (fun d => pathTailRadius (I d) (b d) (D d) (S d) (K d)
      (f d) (B d) (δ d) (e d)) =o[atTop] sharpenedSlack 0 := by
  let n := fun d => (I d).nonideal (pathTailVertexBudget (D d) (S d) (K d))
    (pathTailL1Budget (b d) (D d) (f d)) + e d
  have hn0 : ∀ᶠ d in atTop, 0 ≤ n d := he0.mono (fun d hd => add_nonneg
    ((I d).nonideal_nonneg _ _) hd)
  have hgeom := ((geometric_degree_isLittleO hK 1 (-16)
    (show (0 : ℝ) < 3 / 4 by norm_num) (by norm_num)).const_mul_left 384000).def
    (show (0 : ℝ) < 1 by norm_num)
  apply IsBigO.trans_isLittleO (g := fun d => 4 * (K d : ℝ) ^ (-8 : ℝ) + 2 * n d) ?_
    ((hKpow.const_mul_left 4).add ((hni.add he).const_mul_left 2))
  apply IsBigO.of_norm_eventuallyLE
  filter_upwards [hδ, hn0, hgeom, hγ, hB, hK.eventually_ge_atTop 1]
    with d hδd hnd hgeomd hγd hBd hKd
  have hk : (1 : ℝ) ≤ K d := by exact_mod_cast hKd
  have hgeom' : 384000 * ((K d : ℝ) * (3 / 4 : ℝ) ^ K d) ≤ (K d : ℝ) ^ (-16 : ℝ) := by
    simpa only [pow_one, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤
      384000 * ((K d : ℝ) * (3 / 4 : ℝ) ^ K d)),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _), one_mul] using hgeomd
  have hp := pow_le_pow_left₀ hγd.1 hγd.2 (K d)
  have hm := mul_le_mul hBd hp (pow_nonneg hγd.1 _)
    (show 0 ≤ 25 * (12 * (K d : ℝ) + 3) by positivity)
  have hvar : 1024 * B d * γ d ^ K d ≤ (K d : ℝ) ^ (-(16 : ℝ)) := by
    calc
      _ ≤ 1024 * (25 * (12 * (K d : ℝ) + 3) * (3 / 4 : ℝ) ^ K d) := by linarith
      _ ≤ 384000 * ((K d : ℝ) * (3 / 4 : ℝ) ^ K d) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hk) (show 0 ≤ (3 / 4 : ℝ) ^ K d by positivity)]
      _ ≤ _ := hgeom'
  change ‖boundaryRadius (δ d) (1024 * B d * γ d ^ K d) (n d)‖ ≤ _
  rw [Real.norm_of_nonneg (boundaryRadius_nonneg hδd.1 hnd)]
  simpa only [show -(16 / 2 : ℝ) = -8 by norm_num] using
    boundaryRadius_le_power hδd.1 hδd.2 hnd (Nat.cast_nonneg (K d)) hvar


end EllipsoidFitting.Graph.ProperRecursion

end
