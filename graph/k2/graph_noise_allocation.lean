import graph.unrestricted_wick_pairing_count
import graph.proper.correction
import graph.coefficient_bounds

/-!
# Graph noise allocation

This module collects the following parts, each in its own section:

- `metadata_smallness`: Uniform smallness of the sharp decoder's polynomial metadata
- `graph_noise_allocation`: Matching the cost-two radius to the requested graph noise
-/

/-! ## `metadata_smallness` -/

section

/-!
# Uniform smallness of the sharp decoder's polynomial metadata

Any fixed polynomial in the trace and vertex pools satisfies the exact
integer-power certificate used by the cost-two allocation, uniformly for
Dv at most log d. This is numerical bookkeeping; it supplies no overlap
count or tree-placement reconstruction hypothesis.
-/

set_option maxRecDepth 2000
open Filter Topology Asymptotics
namespace EllipsoidFitting.Graph.K2ScalarEnvelope
open Quantitative

theorem eventually_polynomial_metadata_certificate (ε : ℝ) {B : ℝ}
    (hB : 0 ≤ B) (M : ℕ) :
    ∀ᶠ d : ℕ in atTop, ∀ Dv : ℕ, (Dv : ℝ) ≤ Real.log (d : ℝ) →
      (4 * (B * (((2 * sharpenedTraceOrder ε d : ℕ) + 1 : ℝ) *
        (Dv + 1 : ℝ)) ^ M)) ^ 100 ≤ d := by
  let C : ℝ := (4 * B * 6 ^ M) ^ 100
  have hlim : Tendsto (fun d : ℕ =>
      C * Real.log (d : ℝ) ^ (400 * M) / (d : ℝ)) atTop (𝓝 0) := by
    have ht := ((isLittleO_log_rpow_rpow_atTop ((400 * M : ℕ) : ℝ)
      (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop).const_mul C
    simpa only [Real.rpow_natCast, Real.rpow_one, mul_zero, mul_div_assoc,
      Function.comp_def] using ht
  filter_upwards [(sharpenedTraceOrder_isLittleO_log_cube ε).def zero_lt_one,
    tendsto_log_dimension.eventually_ge_atTop 1,
    eventually_gt_atTop (0 : ℕ),
    hlim.eventually_le_const (by norm_num : (0 : ℝ) < 1)]
    with d hq hL hd hsmall Dv hDv
  let L := Real.log (d : ℝ)
  have hL1 : 1 ≤ L := hL
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  have hq' : (sharpenedTraceOrder ε d : ℝ) ≤ L ^ 3 := by
    simpa only [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans hL) 3), one_mul, L] using hq
  have hL3 : 1 ≤ L ^ 3 := one_le_pow₀ hL1
  have hpool : (((2 * sharpenedTraceOrder ε d : ℕ) + 1 : ℝ) *
      (Dv + 1 : ℝ)) ≤ 6 * L ^ 4 := by
    have hqpool : ((2 * sharpenedTraceOrder ε d : ℕ) + 1 : ℝ) ≤ 3 * L ^ 3 := by
      push_cast
      linarith
    have hDpool : (Dv + 1 : ℝ) ≤ 2 * L := by dsimp [L] at *; linarith
    calc
      _ ≤ (3 * L ^ 3) * (2 * L) :=
        mul_le_mul hqpool hDpool (by positivity) (by positivity)
      _ = _ := by ring
  have hmeta : (4 * (B * (((2 * sharpenedTraceOrder ε d : ℕ) + 1 : ℝ) *
      (Dv + 1 : ℝ)) ^ M)) ^ 100 ≤ C * L ^ (400 * M) := by
    calc
      _ ≤ (4 * (B * (6 * L ^ 4) ^ M)) ^ 100 := by
        gcongr
      _ = _ := by
        rw [show 4 * (B * (6 * L ^ 4) ^ M) =
          (4 * B * 6 ^ M) * ((L ^ 4) ^ M) by rw [mul_pow]; ring, mul_pow]
        change C * ((L ^ 4) ^ M) ^ 100 = C * L ^ (400 * M)
        congr 1
        rw [← pow_mul, ← pow_mul]
        congr 1
        omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hnum : C * L ^ (400 * M) ≤ (d : ℝ) := by
    exact (div_le_one hdR).mp hsmall
  exact hmeta.trans hnum

end EllipsoidFitting.Graph.K2ScalarEnvelope

end

/-! ## `graph_noise_allocation` -/

section

/-!
# Matching the cost-two radius to the requested graph noise

The homogeneous coefficient estimate is uniform in the variance and the
coefficient budget. Its numerical noise term is dominated by the original
coefficient moment factor whenever the trace and vertex budgets are positive.
-/

open Filter
namespace EllipsoidFitting.Graph.K2ScalarEnvelope
open Quantitative

/-- The numerical radius has the coefficient dependence required by the
original estimate, including coefficient budgets below one. -/
theorem cost_two_noise_mul_budget_le {d q Dv : ℕ} {A : ℝ}
    (hq : 1 ≤ q) (hDv : 1 ≤ Dv) (_hA : 0 ≤ A) :
    ((3 : ℝ)^(3*Dv) / Real.sqrt d) * A ≤
      (d : ℝ)^(-1/2 : ℝ) * coefficientMomentFactor (max 1 A) q Dv := by
  have hmax : 1 ≤ max (1 : ℝ) A := le_max_left _ _
  have hmaxA : A ≤ max (1 : ℝ) A := le_max_right _ _
  have hpowA : A ≤ max (1 : ℝ) A ^ (3*Dv) := by
    calc
      _ ≤ max (1 : ℝ) A := hmaxA
      _ = max (1 : ℝ) A ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ hmax (by omega)
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hDvR : (1 : ℝ) ≤ Dv := by exact_mod_cast hDv
  have hqd : (1 : ℝ) ≤ (q : ℝ)*Dv := one_le_mul_of_one_le_of_one_le hqR hDvR
  have hqd2 : (1 : ℝ) ≤ ((q : ℝ)*Dv)^2 := one_le_pow₀ hqd
  have hfactor : (3 : ℝ)^(3*Dv) * A ≤ coefficientMomentFactor (max 1 A) q Dv := by
    unfold coefficientMomentFactor
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left hpowA (by positivity)).trans
      (le_mul_of_one_le_right (by positivity) hqd2)
  have hscale : (d : ℝ)^(-1/2 : ℝ) = 1 / Real.sqrt d := by
    rw [Real.sqrt_eq_rpow,show (-1/2 : ℝ) = -(1/2) by ring,Real.rpow_neg (Nat.cast_nonneg d)]
    simp only [one_div]
  rw [hscale]
  calc
    _ = (1 / Real.sqrt d) * ((3 : ℝ)^(3*Dv)*A) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hfactor (by positivity)

/-- Only a factor two is spent to include the full leading step-word
alphabet. No power of a coefficient normalization enters the noise. -/
theorem full_cost_two_radius_le_graph_radius {d q Dv : ℕ} {A x : ℝ}
    (hq : 1 ≤ q) (hDv : 1 ≤ Dv) (hA : 0 ≤ A) :
    2*x + (2*((3 : ℝ)^(3*Dv) / Real.sqrt d))*A ≤
      2*x + 2*((d : ℝ)^(-1/2 : ℝ) * coefficientMomentFactor (max 1 A) q Dv) := by
  have hh := cost_two_noise_mul_budget_le (d := d) hq hDv hA
  nlinarith

end EllipsoidFitting.Graph.K2ScalarEnvelope

end
