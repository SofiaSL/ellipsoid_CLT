import graph.horizontal.source
import graph.gaussian.coordinate_even_tail

/-!
# Sample norm coordinate event

This module collects the following parts, each in its own section:

- `used_row_original_budget_absorption`: The used-row correction fits the original raw graph noise exactly
- `sample_norm_coordinate_event`: A genuine joint sample-norm and coordinate event at logarithmic orders
-/

/-! ## `used_row_original_budget_absorption` -/

section

/-! # The used-row correction fits the original raw graph noise exactly

Only the original target budgets appear. The enlarged inverse cap does not
enter this estimate, and the prescribed coefficient factor is unchanged.
-/

open Filter MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.HorizontalSourceMoments
open Quantitative ProperRecursion OriginalEstimatesProof

/-- The full used-row numerator fits the literal raw coefficient moment
factor, including its vertex square and its original exponent. -/
theorem usedRow_numerator_le_raw_coefficient_factor {q N Dv : ℕ} (hq : 1 ≤ q)
    {A : ℝ} (hA : 0 ≤ A) :
    8*(Dv : ℝ)*A*4^Dv ≤ coefficientMomentFactor (rawCoefficientBudget N A) q
      (rawVertexBudget N Dv) := by
  let B : ℝ := 3*rawCoefficientBudget N A
  let V : ℕ := rawVertexBudget N Dv
  have hN : (1 : ℝ) ≤ (N+1 : ℕ) := by exact_mod_cast (show 1 ≤ N+1 by omega)
  have hB3 : 3 ≤ B := by
    have hh : (0 : ℝ) ≤ 144*(N+1 : ℝ)*A := by positivity
    dsimp only [B,rawCoefficientBudget]
    nlinarith
  have hBA : 3*A ≤ B := by
    dsimp only [B,rawCoefficientBudget]
    have hh := mul_le_mul_of_nonneg_right hN hA
    push_cast at hh ⊢
    nlinarith
  have hB0 : 0 ≤ B := by linarith
  have hB1 : 1 ≤ B := by linarith
  have hBsq : 8*A ≤ B^2 := by
    have hh := mul_le_mul hB3 hBA (by positivity : (0 : ℝ) ≤ 3*A) hB0
    nlinarith
  have hfour : (4 : ℝ) ≤ B^2 := by nlinarith
  have hpow4 : (4 : ℝ)^Dv ≤ B^(2*Dv) := by
    simpa only [pow_mul] using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hfour Dv
  have hspare : 2*Dv+2 ≤ 3*V := by dsimp only [V,rawVertexBudget];omega
  have hcoef : 8*A*4^Dv ≤ B^(3*V) := by
    calc
      _ ≤ B^2*B^(2*Dv) := mul_le_mul hBsq hpow4 (by positivity) (sq_nonneg B)
      _ = B^(2*Dv+2) := by rw [←pow_add];congr 1;omega
      _ ≤ _ := pow_le_pow_right₀ hB1 hspare
  have hV1 : 1 ≤ V := by dsimp only [V,rawVertexBudget];omega
  have hDvV : Dv ≤ V := by dsimp only [V,rawVertexBudget];omega
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hV1R : (1 : ℝ) ≤ V := by exact_mod_cast hV1
  have hqV : (V : ℝ) ≤ (q : ℝ)*V := le_mul_of_one_le_left (Nat.cast_nonneg V) hqR
  have hDvR : (Dv : ℝ) ≤ V := by exact_mod_cast hDvV
  have hsquare : (Dv : ℝ) ≤ ((q : ℝ)*V)^2 := by nlinarith
  change 8*(Dv : ℝ)*A*4^Dv ≤ B^(3*V)*((q : ℝ)*V)^2
  calc
    _ = (8*A*4^Dv)*(Dv : ℝ) := by ring
    _ ≤ _ := mul_le_mul hcoef hsquare (Nat.cast_nonneg Dv) (pow_nonneg hB0 _)

/-- The actual inverse-square used-row radius is absorbed with constant one
by the original raw noise expression, at every positive dimension and order. -/
theorem usedRow_radius_le_original_raw_noise {d q N Dv : ℕ} (hd : 1 ≤ d) (hq : 1 ≤ q)
    {A : ℝ} (hA : 0 ≤ A) :
    8*(Dv : ℝ)*A*4^Dv/(d : ℝ)^2 ≤ (d : ℝ)^(-1/2 : ℝ)*
      coefficientMomentFactor (rawCoefficientBudget N A) q (rawVertexBudget N Dv) := by
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hscale : 1/(d : ℝ)^2 ≤ (d : ℝ)^(-1/2 : ℝ) := by
    calc
      _ = (d : ℝ)^(-2 : ℝ) := by
        rw [show (-2 : ℝ)=-(2 : ℝ) by norm_num,Real.rpow_neg (Nat.cast_nonneg d),Real.rpow_two]
        simp only [one_div]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hdR (by norm_num : (-2 : ℝ) ≤ -1/2)
  have hc := usedRow_numerator_le_raw_coefficient_factor (N := N) (Dv := Dv) hq hA
  calc
    _ ≤ coefficientMomentFactor (rawCoefficientBudget N A) q (rawVertexBudget N Dv)/(d : ℝ)^2 :=
      div_le_div_of_nonneg_right hc (sq_nonneg _)
    _ = (1/(d : ℝ)^2)*coefficientMomentFactor (rawCoefficientBudget N A) q
        (rawVertexBudget N Dv) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hscale (coefficientMomentFactor_nonneg
      (by dsimp only [rawCoefficientBudget];positivity) _)

end EllipsoidFitting.Graph.HorizontalSourceMoments

end

/-! ## `sample_norm_coordinate_event` -/

section

/-! # A genuine joint sample-norm and coordinate event at logarithmic orders -/

open Filter Topology MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Classical ENNReal
namespace EllipsoidFitting.Graph.H2RowNorm
variable {d m : ℕ}

 theorem inverse_order_power_le_dim_six {q : ℕ} (hd : 0 < d)
    (hqlog : 3*Real.log (d : ℝ) ≤ 2*(q : ℝ)) {b : ℝ}
    (hb : 0 < b) (hbexp : Real.exp 2 ≤ b) :
    b⁻¹^(2*q) ≤ (d : ℝ)^(-6 : ℝ) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hbl : (2 : ℝ) ≤ Real.log b := by
    rw [←Real.log_exp 2]
    exact Real.log_le_log (Real.exp_pos _) hbexp
  have hqn : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  rw [←Real.rpow_natCast,Real.rpow_def_of_pos (inv_pos.mpr hb),Real.log_inv,
    Real.rpow_def_of_pos hdR]
  apply Real.exp_le_exp.mpr
  push_cast
  nlinarith [mul_nonneg (sub_nonneg.mpr hbl) (show (0 : ℝ) ≤ 2*(q : ℝ) by positivity)]

 theorem simultaneous_norm_coordinate_tail_le (q : ℕ) (hq : 0 < q)
    (hd : 16 ≤ d) (hm : (m : ℝ) ≤ (d : ℝ)^2)
    (hqlog : 3*Real.log (d : ℝ) ≤ 2*(q : ℝ))
    (hqexp : Real.exp 2 ≤ 2*(q : ℝ)) :
    gaussianSample d m {v | (∃ a : Fin m,
      ((4*q : ℕ) : ℝ)^2/Real.sqrt (d : ℝ) < |fluctuation v a|) ∨
      (∃ a : Fin m, ∃ c : Fin d,
      ((2*q : ℕ) : ℝ)^2/Real.sqrt (d : ℝ) < |v a c|)} ≤
        ENNReal.ofReal (1/(8*(d : ℝ)^2)) := by
  have hd0 : 0 < d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hd16 : (16 : ℝ) ≤ d := by exact_mod_cast hd
  have h2q : (0 : ℝ) < ((2*q : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2*q)
  have h4q : (0 : ℝ) < ((4*q : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 4*q)
  have htail2 := inverse_order_power_le_dim_six hd0 hqlog h2q (by simpa using hqexp)
  have htail4 := inverse_order_power_le_dim_six hd0 hqlog h4q (by
    push_cast
    linarith [Real.exp_pos (2 : ℝ)])
  have hr : (m : ENNReal)*ENNReal.ofReal (((4*q : ℕ) : ℝ)⁻¹^(2*q)) ≤
      ENNReal.ofReal (1/(16*(d : ℝ)^2)) := by
    rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (Nat.cast_nonneg m)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ (d : ℝ)^2*(d : ℝ)^(-6 : ℝ) := mul_le_mul hm htail4
        (pow_nonneg (inv_nonneg.mpr h4q.le) _) (sq_nonneg _)
      _ ≤ _ := by
        rw [Real.rpow_neg hdR.le,Real.rpow_ofNat]
        have he : (d : ℝ)^2*((d : ℝ)^6)⁻¹=1/(d : ℝ)^4 := by
          field_simp

        rw [he]
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        nlinarith [mul_nonneg (sq_nonneg (d : ℝ))
          (show (0 : ℝ) ≤ (d : ℝ)^2-16 by nlinarith)]
  have hc : ((m*d : ℕ) : ENNReal)*ENNReal.ofReal (((2*q : ℕ) : ℝ)⁻¹^(2*q)) ≤
      ENNReal.ofReal (1/(16*(d : ℝ)^2)) := by
    rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (Nat.cast_nonneg (m*d))]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ ((d : ℝ)^2*(d : ℝ))*(d : ℝ)^(-6 : ℝ) :=
        mul_le_mul (by simpa only [Nat.cast_mul] using mul_le_mul_of_nonneg_right hm hdR.le)
          htail2 (pow_nonneg (inv_nonneg.mpr h2q.le) _) (by positivity)
      _ ≤ _ := by
        rw [Real.rpow_neg hdR.le,Real.rpow_ofNat]
        have he : (d : ℝ)^2*(d : ℝ)*((d : ℝ)^6)⁻¹=1/(d : ℝ)^3 := by
          field_simp

        rw [he]
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        nlinarith [mul_nonneg (sq_nonneg (d : ℝ)) (sub_nonneg.mpr hd16)]
  have hu := measure_union_le (μ := gaussianSample d m)
    {v : Fin m → Fin d → ℝ | ∃ a : Fin m,
      ((4*q : ℕ) : ℝ)^2/Real.sqrt (d : ℝ) < |fluctuation v a|}
    {v : Fin m → Fin d → ℝ | ∃ a : Fin m, ∃ c : Fin d,
      ((2*q : ℕ) : ℝ)^2/Real.sqrt (d : ℝ) < |v a c|}
  apply hu.trans
  calc
    _ ≤ ENNReal.ofReal (1/(16*(d : ℝ)^2))+ENNReal.ofReal (1/(16*(d : ℝ)^2)) :=
      add_le_add ((exists_fluctuation_tail_quadratic_order q hq hd0).trans hr)
        ((exists_coordinate_tail_square_order q hq hd0).trans hc)
    _ = _ := by rw [←ENNReal.ofReal_add (by positivity) (by positivity)];congr 1;field_simp;ring

 theorem eventually_simultaneous_norm_coordinate_tail_le :
    ∀ᶠ d : ℕ in atTop, ∀ (m q : ℕ), (m : ℝ) ≤ (d : ℝ)^2 →
      3*Real.log (d : ℝ) ≤ 2*(q : ℝ) →
      gaussianSample d m {v | (∃ a : Fin m,
        ((4*q : ℕ) : ℝ)^2/Real.sqrt (d : ℝ) < |fluctuation v a|) ∨
        (∃ a : Fin m, ∃ c : Fin d,
        ((2*q : ℕ) : ℝ)^2/Real.sqrt (d : ℝ) < |v a c|)} ≤
          ENNReal.ofReal (1/(8*(d : ℝ)^2)) := by
  have hl := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (Real.exp 2))
  filter_upwards [eventually_ge_atTop (16 : ℕ),hl] with d hd hl m q hm hqlog
  have hqexp : Real.exp 2 ≤ 2*(q : ℝ) := by
    change Real.exp 2 ≤ Real.log (d : ℝ) at hl
    linarith [Real.exp_pos (2 : ℝ)]
  have hq : 0 < q := by
    have hp := Real.exp_pos (2 : ℝ)
    have hqr : (0 : ℝ) < q := by linarith
    exact_mod_cast hqr
  exact simultaneous_norm_coordinate_tail_le q hq hd hm hqlog hqexp

end EllipsoidFitting.Graph.H2RowNorm

end
