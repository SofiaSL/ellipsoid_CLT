import roadmap.critical_profile_placements

/-! # Explicit degree budget for the recovered fourth moment

Keep the word length and the retained tree cutoff below a common scale
`H`, so that the profile volume is at most `3 H²`. The dimension gain
from seven or more deficit units absorbs the larger volume exponent.
Both estimates then have a summable geometric deficit tail with leading
price `H¹⁵/d` whenever the dimension pays a fixed multiple of `H¹⁹`. -/

open scoped Classical
namespace EllipsoidFitting.Graph.HorizontalPins

noncomputable def degreeBudgetBase (B : ℝ) : ℝ := 3^8*max 1 B
noncomputable def degreeBudgetConstant (B : ℝ) : ℝ := 3^15*(max 1 B)^5

private theorem absorb_deficit_power {w : ℕ} {A D T X : ℝ} (hA : 0 ≤ A) (hD : 0 < D)
    (hT : 0 ≤ T) (hTD : 2*T ≤ D) (hx : D^(w+5)*X ≤ A*D^4*T^w) :
    X ≤ A/D*(1/2:ℝ)^w := by
  apply le_of_mul_le_mul_left (a:=D^(w+5)) _ (by positivity)
  have ht := pow_le_pow_left₀ hT (show T ≤ D*(1/2:ℝ) by linarith only [hTD]) w
  calc
    _ ≤ A*D^4*(D*(1/2:ℝ))^w := hx.trans (mul_le_mul_of_nonneg_left ht (by positivity))
    _ = _ := by rw [mul_pow,pow_add]; field_simp [hD.ne']

/-- Above deficit six the raw profile volume estimate alone suffices for
the common geometric tail. All dependence on the profile constant and
on the chosen degree scale is explicit. -/
theorem large_deficit_degree_bound {d N z : ℕ} {B H X : ℝ} (hB : 0 ≤ B) (hH : 1 ≤ H)
    (hN : (N:ℝ) ≤ 3*H^2) (hd : 2*degreeBudgetBase B*H^19 ≤ (d:ℝ)) (hz : 7 ≤ z)
    (hX : (d:ℝ)^(z+3)*X ≤ B^(z+3)*(d:ℝ)^4*(N:ℝ)^(15+8*(z-2))) :
    X ≤ degreeBudgetConstant B*H^15/(d:ℝ)*(1/2:ℝ)^(z-2) := by
  let w := z-2
  let b := max 1 B
  have hb : 1 ≤ b := le_max_left 1 B
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  have hH0 : 0 < H := zero_lt_one.trans_le hH
  have hL : 0 < degreeBudgetBase B := by unfold degreeBudgetBase; exact mul_pos (by norm_num) hb0
  have hd0 : 0 < (d:ℝ) := lt_of_lt_of_le (by positivity) hd
  have hw : 5 ≤ w := by dsimp [w]; omega
  have he : z+3=w+5 := by dsimp [w]; omega
  have hV := pow_le_pow_left₀ (Nat.cast_nonneg N) hN (15+8*w)
  have hbpow := pow_le_pow_left₀ hB (le_max_right 1 B) (z+3)
  have hbudget : (2*(degreeBudgetBase B*H^19)) ≤ (d:ℝ) := by simpa only [mul_assoc] using hd
  apply absorb_deficit_power (w:=w) (T:=degreeBudgetBase B*H^19) (by
    unfold degreeBudgetConstant; positivity) hd0 (by positivity) hbudget
  rw [← he]
  have hstep := mul_le_mul (mul_le_mul_of_nonneg_right hbpow (by positivity : 0 ≤ (d:ℝ)^4))
    hV (pow_nonneg (Nat.cast_nonneg _) _) (by positivity)
  apply hX.trans (hstep.trans ?_)
  have hh : H^(2*(15+8*w)) ≤ H^(15+19*w) := pow_le_pow_right₀ hH (by omega)
  calc
    b^(z+3)* (d:ℝ)^4*(3*H^2)^(15+8*w)
        = (b^(w+5)*((d:ℝ)^4*3^(15+8*w)))*H^(2*(15+8*w)) := by
          rw [he, mul_pow, ←pow_mul]; ring
    _ ≤ (b^(w+5)*((d:ℝ)^4*3^(15+8*w)))*H^(15+19*w) :=
          mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by
      dsimp only [degreeBudgetConstant,degreeBudgetBase,b]
      simp only [pow_add,pow_mul,mul_pow]
      ring

/-- The moment estimate for the finitely many small deficits obeys the
same degree and dimension budget. The statement applies at any deficit
where its stronger input estimate has been proved. -/
theorem small_deficit_degree_bound {d z : ℕ} {B C H X : ℝ} (hC : 0 ≤ C) (hH : 1 ≤ H)
    (hd : 2*degreeBudgetBase B*H^19 ≤ (d:ℝ)) (hz : 2 ≤ z)
    (hX : (d:ℝ)^(z+3)*X ≤ C*(d:ℝ)^4*H^(3*z+9)) :
    X ≤ C*H^15/(d:ℝ)*(1/2:ℝ)^(z-2) := by
  let w := z-2
  have hH0 : 0 < H := zero_lt_one.trans_le hH
  have hB : 1 ≤ degreeBudgetBase B :=
    by unfold degreeBudgetBase; exact one_le_mul_of_one_le_of_one_le (by norm_num) (le_max_left ..)
  have hL0 : 0 < degreeBudgetBase B := zero_lt_one.trans_le hB
  have hd0 : 0 < (d:ℝ) := lt_of_lt_of_le (by positivity) hd
  have he : z+3=w+5 := by dsimp [w]; omega
  have hpow : 3*z+9=15+3*w := by dsimp [w]; omega
  have hbudget : (2*(degreeBudgetBase B*H^19)) ≤ (d:ℝ) := by simpa only [mul_assoc] using hd
  apply absorb_deficit_power (w:=w) (T:=degreeBudgetBase B*H^19) (by positivity) hd0 (by positivity) hbudget
  rw [← he]
  have hscale : H^3 ≤ degreeBudgetBase B*H^19 :=
    (pow_le_pow_right₀ hH (by decide : 3≤19)).trans (le_mul_of_one_le_left (by positivity) hB)
  calc
    _ ≤ (C*H^15)*(d:ℝ)^4*(H^3)^w := hX.trans_eq (by rw [hpow,pow_add,pow_mul]; ring)
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hscale w) (by positivity)

end EllipsoidFitting.Graph.HorizontalPins
