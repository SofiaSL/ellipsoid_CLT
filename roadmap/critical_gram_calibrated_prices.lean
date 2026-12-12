import roadmap.critical_gram_frame_schedule

/-! # Dimension powers for the fourth-trace and finite-backtrack estimates -/

open Filter Topology
namespace EllipsoidFitting.Roadmap.CriticalGram

/-- On the entire halving horizon a quadratic fourth-trace bound costs
one power of the frequency after taking its square root. The ordinary
Gaussian backtrack and the discarded word tails fit the same budget. -/
theorem calibrated_gram_error_prices {ε : ℝ} (he : 0<ε) (hu : ε<1/2)
    (k : ℕ) {T B : ℝ} (hT : 0≤ T) (hB : 0≤ B) :
    ∀ᶠ d : ℕ in atTop, let r := (d:ℝ)^(-(1/2:ℝ)+ε/8)
      ∀j : ℕ, 1≤ j → j≤2^k*(2*(12*degree ε d+2)) →
        (d:ℝ)*(T*(j:ℝ)^2/d) ≤ ((j:ℝ)*d*r^2/4)^2 ∧
        2*(d:ℝ)*(3/(d:ℝ)^12)^2+2*(B*(j:ℝ)^2/d) ≤ (j:ℝ)*d*r^3/4 := by
  have grow {a : ℝ} (ha : 0< a) (b : ℝ) : ∀ᶠ d : ℕ in atTop,b≤(d:ℝ)^a :=
    ((tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop b
  filter_upwards [calibrated_gram_horizon he hu k,grow (by positivity : 0<ε/2) (16*T),
    grow (by norm_num : (0:ℝ)<1/4) (72+8*B),eventually_ge_atTop (1:ℕ)]
    with d hL hfour htwo hd r j hj jl
  let x := (d:ℝ)
  have hx : 1≤ x := by dsimp only [x]; exact_mod_cast hd
  have hx0 := zero_lt_one.trans_le hx
  have hj' : (1:ℝ)≤ j := by exact_mod_cast hj
  have hjL : (j:ℝ)≤ x^(1/4:ℝ) := (Nat.cast_le.mpr jl).trans hL.2
  have mulpow (n a : ℕ) :
      x^n*r^a = x^((n:ℝ)+(-(1/2:ℝ)+ε/8)*(a:ℝ)) := by
    dsimp only [r]
    change x^n*(x^(-(1/2:ℝ)+ε/8))^a = _
    rw [←Real.rpow_mul_natCast hx0.le,←Real.rpow_natCast x n,←Real.rpow_add hx0]
  constructor
  · have p : x^2*r^4 = x^(ε/2) := (mulpow 2 4).trans (by congr 1; push_cast; ring)
    have hh : T≤ x^2*r^4/16 := by rw [p]; linarith only [hfour]
    change x*(T*(j:ℝ)^2/x) ≤ ((j:ℝ)*x*r^2/4)^2
    calc _ = (j:ℝ)^2*T := by field_simp
         _ ≤ (j:ℝ)^2*(x^2*r^4/16) := mul_le_mul_of_nonneg_left hh (sq_nonneg _)
         _ = _ := by ring
  · have hw : x^(1/4:ℝ) * x^(1/4:ℝ) ≤ x^2*r^3 := by
      rw [←Real.rpow_add hx0,mulpow]
      exact Real.rpow_le_rpow_of_exponent_le hx (by push_cast; linarith only [he])
    have xq := Real.one_le_rpow hx (by norm_num : (0:ℝ)≤1/4)
    have charge : 72+8*B*j ≤ x^2*r^3 := by
      have h := mul_le_mul_of_nonneg_right htwo (Real.rpow_nonneg hx0.le (1/4:ℝ))
      have hjB := mul_le_mul_of_nonneg_left hjL hB
      nlinarith only [hw,h,xq,hjB]
    have residual : 2*x*(3/x^12)^2 ≤ 18/x := by
      rw [div_pow,←mul_div_assoc,div_le_div_iff₀ (by positivity) hx0]
      have hh := pow_le_pow_right₀ hx (by decide : 2≤24)
      rw [←pow_mul]
      calc _ = 18*x^2 := by ring
           _ ≤ 18*x^24 := mul_le_mul_of_nonneg_left hh (by norm_num)
    have cost := mul_le_mul_of_nonneg_left charge (Nat.cast_nonneg (α:=ℝ) j)
    change 2*x*(3/x^12)^2+2*(B*(j:ℝ)^2/x) ≤ (j:ℝ)*x*r^3/4
    apply (add_le_add residual le_rfl).trans
    rw [←mul_div_assoc,←add_div,div_le_iff₀ hx0]
    nlinarith only [cost,hj']

/-- The fourth-trace multiplier may grow with the dimension up to
d^(ε/2)/16. The ordinary backtrack estimate uses the same constant B. -/
theorem calibrated_gram_error_prices_varying {ε : ℝ} (he : 0<ε) (hu : ε<1/2)
    (k : ℕ) {T : ℕ → ℝ} {B : ℝ} (hT : ∀ᶠ d : ℕ in atTop,16*T d≤(d:ℝ)^(ε/2)) (hB : 0≤ B) :
    ∀ᶠ d : ℕ in atTop, let r := (d:ℝ)^(-(1/2:ℝ)+ε/8)
      ∀j : ℕ, 1≤ j → j≤2^k*(2*(12*degree ε d+2)) →
        (d:ℝ)*(T d*(j:ℝ)^2/d) ≤ ((j:ℝ)*d*r^2/4)^2 ∧
        2*(d:ℝ)*(3/(d:ℝ)^12)^2+2*(B*(j:ℝ)^2/d) ≤ (j:ℝ)*d*r^3/4 := by
  filter_upwards [calibrated_gram_error_prices he hu k (T:=0) le_rfl hB,hT,eventually_gt_atTop (0:ℕ)]
    with d price mult hd r j hj jl
  refine ⟨?_,(price j hj jl).2⟩
  have pos : (0:ℝ)< d := by exact_mod_cast hd
  have p : (d:ℝ)^2*r^4=(d:ℝ)^(ε/2) := by
    dsimp only [r]
    rw [←Real.rpow_mul_natCast pos.le,←Real.rpow_natCast (d:ℝ) 2,←Real.rpow_add pos]
    congr 1
    push_cast
    ring
  rw [←p] at mult
  calc _ = (j:ℝ)^2*T d := by field_simp
       _ ≤ (j:ℝ)^2*((d:ℝ)^2*r^4/16) := mul_le_mul_of_nonneg_left (by linarith only [mult]) (sq_nonneg _)
       _ = _ := by ring

end EllipsoidFitting.Roadmap.CriticalGram
