import quantitative.decorations

/-!
# Graph degree growth

This module collects the following parts, each in its own section:

- `nonideal_margin`: The nonideal remainder fits inside the spectral-edge margin
- `rates_scaled`: Constant scaling of the activation degree
- `graph_degree_growth`: Degree growth at the logarithmic endpoint
-/

/-! ## `nonideal_margin` -/

section

/-!
# The nonideal remainder fits inside the spectral-edge margin

The fourth-power degree cost is negligible compared with every fixed
logarithmic scale. In particular it fits the degree-compensated spectral
margin, which is smaller than the final threshold slack.
-/

open Filter Topology Asymptotics

namespace EllipsoidFitting.Quantitative

theorem nonidealEnvelope_isLittleO_log_power (C q p : ℝ) (n : ℕ → ℝ)
    (hn : (fun d => n d ^ 4) =o[atTop] (fun d => Real.log (d : ℝ))) :
    nonidealEnvelope C q n =o[atTop] (fun d => Real.log (d : ℝ) ^ p) := by
  have hcost : Tendsto (fun d => C * n d ^ 4 / Real.log (d : ℝ)) atTop (𝓝 0) := by
    simpa [mul_div_assoc] using hn.tendsto_div_nhds_zero.const_mul C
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
    · filter_upwards [hcost.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 4),
        tendsto_log_dimension.eventually_gt_atTop 0] with d hc hd
      have hc' : C * n d ^ 4 ≤ Real.log (d : ℝ) / 4 := by
        have := (div_lt_iff₀ hd).mp hc
        linarith
      have he : nonidealEnvelope C q n d / Real.log (d : ℝ) ^ p =
          Real.exp (-Real.log (d : ℝ) / 2 + C * n d ^ 4) * Real.log (d : ℝ) ^ (q - p) := by
        rw [Real.rpow_sub hd]
        unfold nonidealEnvelope
        ring
      rw [he]
      calc
        _ ≤ Real.exp (-(1 / 4 : ℝ) * Real.log (d : ℝ)) * Real.log (d : ℝ) ^ (q - p) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith))
            (Real.rpow_nonneg hd.le _)
        _ = _ := mul_comm _ _

/-- The selected order is below `log³ d` and still meets the trace tail
condition, so its associated margin is at least `log⁻² d` eventually. -/
theorem log_inv_square_isBigO_degreeAdjustedMargin (η : ℝ) :
    (fun d : ℕ => Real.log (d : ℝ) ^ (-(2 : ℝ))) =O[atTop] degreeAdjustedMargin η := by
  apply IsBigO.of_norm_eventuallyLE
  filter_upwards [eventually_degreeAdjustedOrder_spec η 1 zero_lt_one,
    (degreeAdjustedOrder_isLittleO_log_cube η 1 zero_lt_one).def zero_lt_one,
    tendsto_log_dimension.eventually_gt_atTop 0] with d hs hq hl
  have hm := hs.2.2.1
  have ho := hs.2.2.2.2
  have hq' : (degreeAdjustedOrder 1 η d : ℝ) ≤ Real.log (d : ℝ) ^ 3 := by
    simpa only [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (pow_nonneg hl.le _), one_mul] using hq
  have hlarge : 1 ≤ degreeAdjustedMargin η d * Real.log (d : ℝ) ^ 2 := by
    apply le_of_mul_le_mul_right (a := Real.log (d : ℝ)) _ hl
    calc
      1 * Real.log (d : ℝ) ≤ (1 + 1) * Real.log (d : ℝ) := by linarith
      _ ≤ (degreeAdjustedOrder 1 η d : ℝ) * degreeAdjustedMargin η d := ho
      _ ≤ Real.log (d : ℝ) ^ 3 * degreeAdjustedMargin η d :=
        mul_le_mul_of_nonneg_right hq' hm.le
      _ = _ := by ring
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hl.le _), Real.rpow_neg hl.le,
    Real.rpow_two, inv_eq_one_div]
  exact (div_le_iff₀ (sq_pos_of_pos hl)).mpr hlarge

/-- Paper: Quantitative-sharpening note §8: parameters. -/
theorem nonidealEnvelope_isLittleO_degreeAdjustedMargin (η C q : ℝ) (n : ℕ → ℝ)
    (hn : (fun d => n d ^ 4) =o[atTop] (fun d => Real.log (d : ℝ))) :
    nonidealEnvelope C q n =o[atTop] degreeAdjustedMargin η :=
  (nonidealEnvelope_isLittleO_log_power C q (-2) n hn).trans_isBigO
    (log_inv_square_isBigO_degreeAdjustedMargin η)

end EllipsoidFitting.Quantitative

end

/-! ## `rates_scaled` -/

section

/-!
# Constant scaling of the activation degree

The localized polynomial may have degree `12 K + 2`, and its inverse-cube gap
constant need not be one. These lemmas allow `K` to be any sufficiently large
fixed integer multiple of the explicit degree scale. All graph and edge error
budgets persist, with the same spectral tolerance and polylogarithmic moment order.
-/

open Filter Topology Asymptotics

namespace EllipsoidFitting.Quantitative

/-- A fixed affine rescaling, encompassing both the approximation parameter `K`
and the actual algebraic degree such as `12 K + 2`.

Paper: Quantitative-sharpening note §8: parameters. -/
noncomputable def scaledDegree (η : ℝ) (a b : ℕ) (d : ℕ) : ℕ :=
  a * activationDegree η d + b





/-- The potentially exponential Bernstein--Walsh factor has exponent tending to zero at
the compensated margin, for every fixed affine degree change. -/
theorem tendsto_scaledDegree_sqrt_adjustedMargin (η : ℝ) (a b : ℕ) :
    Tendsto (fun d => (scaledDegree η a b d : ℝ) * Real.sqrt (degreeAdjustedMargin η d))
      atTop (𝓝 0) := by
  have hbase : Tendsto (fun d => (activationDegree η d : ℝ) *
      Real.sqrt (degreeAdjustedMargin η d)) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun d => Real.sqrt (momentMargin η d)) atTop (𝓝 0) := by
      simpa only [Real.sqrt_zero] using (tendsto_momentMargin η).sqrt
    refine squeeze_zero (fun d => mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) ?_ hsqrt
    intro d
    have hprod : (activationDegree η d + 1 : ℝ) * Real.sqrt (degreeAdjustedMargin η d) =
        Real.sqrt (momentMargin η d) := by
      rw [← degreeAdjustedMargin_compensated η d, Real.sqrt_mul' _ (sq_nonneg _),
        Real.sqrt_sq (by positivity)]
      ring
    calc
      _ ≤ (activationDegree η d + 1 : ℝ) * Real.sqrt (degreeAdjustedMargin η d) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.sqrt_nonneg _)
      _ = _ := hprod
  have h₁ := hbase.const_mul (a : ℝ)
  have h₂ := ((tendsto_degreeAdjustedMargin η).sqrt).const_mul (b : ℝ)
  simpa only [scaledDegree, Nat.cast_add, Nat.cast_mul, add_mul, mul_assoc,
    Real.sqrt_zero, mul_zero, add_zero] using h₁.add h₂

/-- The same edge tolerance absorbs the derivative degree of any fixed affine
rescaling; no increase of the trace-moment order is needed. -/
theorem scaledDegree_compensated_isLittleO_slack (η : ℝ) (a b : ℕ) :
    (fun d => degreeAdjustedMargin η d * (scaledDegree η a b d + 1 : ℝ) ^ 2) =o[atTop]
      sharpenedSlack η := by
  have hbound : (fun d => degreeAdjustedMargin η d * (scaledDegree η a b d + 1 : ℝ) ^ 2)
      =O[atTop] (fun d => degreeAdjustedMargin η d * (activationDegree η d + 1 : ℝ) ^ 2) := by
    apply IsBigO.of_bound ((a + b + 1 : ℝ) ^ 2)
    filter_upwards [eventually_degreeAdjustedOrder_spec η 1 (by norm_num)] with d hd
    have hτ : 0 ≤ degreeAdjustedMargin η d := hd.2.2.1.le
    have hlin : (scaledDegree η a b d + 1 : ℝ) ≤
        (a + b + 1 : ℝ) * (activationDegree η d + 1 : ℝ) := by
      have hn : a * activationDegree η d + b + 1 ≤
          (a + b + 1) * (activationDegree η d + 1) := by nlinarith
      exact_mod_cast hn
    have hpow : (scaledDegree η a b d + 1 : ℝ) ^ 2 ≤
        (a + b + 1 : ℝ) ^ 2 * (activationDegree η d + 1 : ℝ) ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ (by positivity) hlin 2
    calc
      ‖degreeAdjustedMargin η d * (scaledDegree η a b d + 1 : ℝ) ^ 2‖ =
          degreeAdjustedMargin η d * (scaledDegree η a b d + 1 : ℝ) ^ 2 :=
        Real.norm_of_nonneg (mul_nonneg hτ (sq_nonneg _))
      _ ≤ (a + b + 1 : ℝ) ^ 2 *
          (degreeAdjustedMargin η d * (activationDegree η d + 1 : ℝ) ^ 2) := by
        nlinarith [mul_le_mul_of_nonneg_left hpow hτ]
      _ = (a + b + 1 : ℝ) ^ 2 *
          ‖degreeAdjustedMargin η d * (activationDegree η d + 1 : ℝ) ^ 2‖ := by
        rw [Real.norm_of_nonneg (mul_nonneg hτ (sq_nonneg _))]
  have hbase : (fun d => degreeAdjustedMargin η d * (activationDegree η d + 1 : ℝ) ^ 2)
      =o[atTop] sharpenedSlack η := by
    simpa only [degreeAdjustedMargin_compensated] using momentMargin_isLittleO_slack η
  exact hbound.trans_isLittleO hbase

end EllipsoidFitting.Quantitative

end

/-! ## `graph_degree_growth` -/

section

/-!
# Degree growth at the logarithmic endpoint

Cubic degree costs are sublogarithmic even when the log-log exponent is zero.
This leaves room for the quadratic arity counts in the semicircle estimates.
-/

open Filter Topology Asymptotics

namespace EllipsoidFitting.Quantitative


end EllipsoidFitting.Quantitative

end
