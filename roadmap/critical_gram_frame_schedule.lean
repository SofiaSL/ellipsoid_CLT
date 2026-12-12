import roadmap.critical_window_schedule

/-! # The cubic recurrence bound at the calibrated critical degree -/

open Filter Topology
namespace EllipsoidFitting.Roadmap.CriticalGram

/-- For each fixed number of halvings, the full working horizon costs only
`d^(−ε/2)` in the Gram recurrence. The bound also leaves room to absorb
the finite backtrack in a first power of the frequency. -/
theorem calibrated_gram_horizon {ε : ℝ} (he : 0<ε) (hu : ε<1/2) (k : ℕ) :
    ∀ᶠ d : ℕ in atTop, let L := 2^k*(2*(12*degree ε d+2))
      4*(L:ℝ)^3*(d:ℝ)^(-(1/2:ℝ)+ε/8) ≤ (d:ℝ)^(-ε/2) ∧ (L:ℝ) ≤ (d:ℝ)^(1/4:ℝ) := by
  let C : ℝ := 52*(2:ℝ)^k
  have big {a : ℝ} (ha : 0< a) (b : ℝ) : ∀ᶠ d : ℕ in atTop,b≤(d:ℝ)^a :=
    ((tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop b
  filter_upwards [eventually_ge_atTop (1:ℕ),big (by positivity : 0<3*ε/8) (4*C^3),
    big (by norm_num : (0:ℝ)<1/12) C] with d hd hc hc'
  let x := (d:ℝ)
  have hx : 1≤ x := by dsimp only [x]; exact_mod_cast hd
  have hx' := zero_lt_one.trans_le hx
  have hκ := Real.one_le_rpow hx (exponent_pos hu).le
  have hK := (degree_bounds hu hd).2
  let L := 2^k*(2*(12*degree ε d+2))
  have hL : (L:ℝ)≤ C*x^(exponent ε) := by
    dsimp only [L,C]
    push_cast
    change (2:ℝ)^k*(2*(12*(degree ε d:ℝ)+2)) ≤ 52*2^k*x^(exponent ε)
    rw [mul_right_comm (52:ℝ),mul_comm _ ((2:ℝ)^k)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [hK,hκ]
  constructor
  · have a := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hL 3) (by norm_num : 0≤(4:ℝ))) (Real.rpow_nonneg hx'.le (-(1/2:ℝ)+ε/8))
    apply a.trans
    calc
      4*(C*x^(exponent ε))^3*x^(-(1/2:ℝ)+ε/8) = (4*C^3)*x^(-(7*ε)/8) := by
        have hsum : exponent ε * (3:ℝ)+ (-(1/2:ℝ)+ε/8) = -(7*ε)/8 := by unfold exponent; ring
        rw [mul_pow,←Real.rpow_mul_natCast hx'.le]
        rw [←hsum,Real.rpow_add hx' (exponent ε * (3:ℝ)) (-(1/2:ℝ)+ε/8)]
        push_cast
        ring
      _ ≤ x^(3*ε/8)*x^(-(7*ε)/8) := mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hx'.le _)
      _ = _ := by rw [←Real.rpow_add hx']; congr 1; ring
  · apply hL.trans
    calc
      _ ≤ x^(1/12:ℝ)*x^(exponent ε) := mul_le_mul_of_nonneg_right hc' (Real.rpow_nonneg hx'.le _)
      _ ≤ _ := by
        rw [←Real.rpow_add hx']
        apply Real.rpow_le_rpow_of_exponent_le hx
        dsimp only [exponent]
        linarith only [he]

end EllipsoidFitting.Roadmap.CriticalGram
