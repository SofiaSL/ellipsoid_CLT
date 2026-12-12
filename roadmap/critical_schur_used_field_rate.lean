import roadmap.critical_schur_full_normal_calibrated

open Filter Topology
open scoped Classical
namespace EllipsoidFitting.Roadmap.VerticalPolynomial
open Quantitative EllipsoidFitting.Graph polynomialWitness
local notation "horizon" => (fun d : ℕ=>⌈1280*Real.log (d:ℝ)⌉₊)

private noncomputable def usedTailConstant : ℝ := 144000000000*(128+256*540016^2*300000001)

/-- The logarithmic cost from the signed column-occupied source and all its
primitive prefixes fits in half of the prescribed activation slack. -/
theorem used_field_rate {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) :
    ∀ᶠ d : ℕ in atTop, ∀L : ℕ,L≤ horizon d → ∀M : ℝ,M≤300000000 →
      144000000000*((L:ℝ)+1)^6 * (128+256*(540000+8*(1+Real.log (12*degree ε d+2:ℕ)))^2*
        (M+(L:ℝ)^2))/((d:ℝ)*(seedRate ε d)^2) ≤ usedTailConstant*(d:ℝ)^(-(ε/2)) := by
  filter_upwards [eventually_ge_atTop (26:ℕ),horizon_fourth_rpow (show 0<ε/6 by positivity)] with d hd hT L hL M hM
  let x := (horizon d:ℝ)+2
  have hd1 : 1≤(d:ℝ) := by exact_mod_cast (by omega : 1≤ d)
  have hd0 := zero_lt_one.trans_le hd1
  have hx : 1≤ x := by dsimp only [x];linarith only [Nat.cast_nonneg (α:=ℝ) (horizon d)]
  have h0 : 0≤ x := zero_le_one.trans hx
  have hL0 : 0≤(L:ℝ) := Nat.cast_nonneg _
  have hL1 : (L:ℝ)+1≤ x := by dsimp only [x]; linarith only [show (L:ℝ)≤ horizon d by exact_mod_cast hL]
  have hLx : (L:ℝ)≤ x := by linarith only [hL1]
  have h1x : 1≤ x^2 := one_le_pow₀ hx
  have hk := (degree_bounds hu (by omega : 1≤ d)).2
  have hy : (d:ℝ)^exponent ε≤(d:ℝ) := by
    nth_rw 2 [←Real.rpow_one (d:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hd1 (by unfold exponent;linarith only [hε])
  have hD : ((12*degree ε d+2:ℕ):ℝ)≤26*(d:ℝ) := by
    push_cast;linarith only [hk,hy,hd1]
  have hlog : Real.log ((12*degree ε d+2:ℕ):ℝ)≤(horizon d:ℝ) := by
    have ht := Real.log_le_log (by positivity) hD
    rw [Real.log_mul (by norm_num) hd0.ne'] at ht
    have h26 := Real.log_le_log (by norm_num : (0:ℝ)<26) (by exact_mod_cast hd : (26:ℝ)≤ d)
    have hN := Nat.le_ceil (1280*Real.log (d:ℝ))
    change 1280*Real.log (d:ℝ)≤(horizon d:ℝ) at hN
    linarith only [ht,h26,hN,Real.log_nonneg hd1]
  let A := 540000+8*(1+Real.log ((12*degree ε d+2:ℕ):ℝ))
  have hA0 : 0≤ A := by
    dsimp only [A]
    have h := Real.log_nonneg (show (1:ℝ)≤((12*degree ε d+2:ℕ):ℝ) by exact_mod_cast (by omega : 1≤12*degree ε d+2))
    linarith only [h]
  have hA : A≤540016*x := by dsimp only [A,x];linarith only [hlog,Nat.cast_nonneg (α:=ℝ) (horizon d)]
  have hMx : M+(L:ℝ)^2≤300000001*x^2 := by
    have hb := pow_le_pow_left₀ hL0 hLx 2
    linarith only [hM,hb,h1x]
  have hf : 128+256*A^2*(M+(L:ℝ)^2)≤(128+256*540016^2*300000001)*x^4 := by
    have ha := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA0 hA 2) (by norm_num : (0:ℝ)≤256)
    have hprod := (mul_le_mul_of_nonneg_left hMx (by positivity : 0≤256*A^2)).trans
      (mul_le_mul_of_nonneg_right ha (by positivity : 0≤300000001*x^2))
    have hpow := one_le_pow₀ hx (n:=4)
    nlinarith only [hprod,hpow]
  have hnum : 144000000000*((L:ℝ)+1)^6*(128+256*A^2*(M+(L:ℝ)^2)) ≤ usedTailConstant*x^10 := by
    have h := (mul_le_mul_of_nonneg_left hf (by positivity : 0≤144000000000*((L:ℝ)+1)^6)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hL1 6)
        (by norm_num : (0:ℝ)≤144000000000)) (by positivity))
    exact h.trans_eq (by dsimp only [usedTailConstant];ring)
  have hx12 : x^10 ≤ (d:ℝ)^(ε/2) := by
    apply (pow_le_pow_right₀ hx (by decide : 10≤12)).trans
    rw [show x^12=(x^4)^3 by ring]
    apply (pow_le_pow_left₀ (by positivity) hT 3).trans_eq
    rw [←Real.rpow_mul_natCast hd0.le];congr 1;push_cast;ring
  have hdR : (d:ℝ)*(seedRate ε d)^2=(d:ℝ)^ε := by
    unfold seedRate
    rw [←Real.rpow_mul_natCast hd0.le]
    nth_rw 1 [←Real.rpow_one (d:ℝ)]
    rw [←Real.rpow_add hd0];congr 1;push_cast;ring
  rw [hdR]
  apply (div_le_div_of_nonneg_right (hnum.trans (mul_le_mul_of_nonneg_left hx12
    (by dsimp only [usedTailConstant];norm_num))) (Real.rpow_nonneg hd0.le ε)).trans_eq
  rw [mul_div_assoc,←Real.rpow_sub hd0]; congr 2;ring

end EllipsoidFitting.Roadmap.VerticalPolynomial
