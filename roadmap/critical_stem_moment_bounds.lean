import roadmap.critical_stem_moments

/-! # Dimension-normalized moments of the maximal-cost stem word

The limiting bare-stem coefficient combines with the Hermite scale to
cancel the powers of two contributed by column permutations in the
physical moment counts.
-/

open Filter

namespace EllipsoidFitting.Roadmap.StemComb.TopMoment

/-- The common scalar after applying the limiting coefficient of each
bare stem to the native Gaussian row factors. -/
noncomputable def normalizedScale (j k d : ℕ) : ℝ :=
  (Real.sqrt ((2/(d : ℝ)^2)^(k+1)))⁻¹^(j+1) * wordScale j k d

theorem normalizedScale_sq (j k d : ℕ) (hd : 0< d) :
    (normalizedScale j k d)^2 = (2^((j+1)*k)*(d : ℝ)^(2*((j+1)*(k+1))))⁻¹ := by
  let R := (j+1)*(k+1)
  let T := (j+1)*k
  have hr : R=(j+1)+T := by dsimp [R,T]; ring
  have hd' : (d : ℝ)≠0 := (Nat.cast_pos.mpr hd).ne'
  have sqroot (x : ℝ) (hx : 0≤ x) (b : ℕ) : ((Real.sqrt x)^b)^2=x^b := by
    rw [←pow_mul,Nat.mul_comm b 2,pow_mul,Real.sq_sqrt hx]
  have hl : ((Real.sqrt ((2/(d : ℝ)^2)^(k+1)))⁻¹^(j+1))^2 =
      ((2 : ℝ)^R/(d:ℝ)^(2*R))⁻¹ := by
    rw [inv_pow,inv_pow,sqroot _ (by positivity),←pow_mul,Nat.mul_comm (k+1) (j+1)]
    simp only [R,div_pow,←pow_mul]
  rw [normalizedScale,mul_pow,hl,wordScale_eq,mul_pow,sqroot _ (by norm_num)]
  change ((2 : ℝ)^R/(d : ℝ)^(2*R))⁻¹*(2^(j+1)*((1/(d : ℝ))^(2*R))^2) =
    (2^T*(d : ℝ)^(2*R))⁻¹
  rw [one_div,inv_pow,show (2 : ℝ)^R=2^(j+1)*2^T by rw [←pow_add,←hr]]
  field_simp

/-- Lower bound for the normalized limiting second moment, after
division by the dimension in the Frobenius statistic. -/
theorem normalized_second_lower (j k d L : ℕ) (hd : 0< d)
    (hL : d.descFactorial (2*((j+1)*(k+1))+1)*2^((j+1)*k)≤ L) :
    (d.descFactorial (2*((j+1)*(k+1))+1) : ℝ)/(d : ℝ)^(2*((j+1)*(k+1))+1) ≤
      (normalizedScale j k d)^2*(L : ℝ)/d := by
  let R := (j+1)*(k+1)
  let T := (j+1)*k
  let D := d.descFactorial (2*R+1)
  have hd' : (d : ℝ)≠0 := (Nat.cast_pos.mpr hd).ne'
  change (D : ℝ)/(d : ℝ)^(2*R+1)≤_
  calc
    _ = (normalizedScale j k d)^2*((D*2^T : ℕ) : ℝ)/d := by
      rw [normalizedScale_sq _ _ _ hd,pow_succ]
      push_cast
      dsimp only [R,T]
      field_simp
    _ ≤ _ := by gcongr

/-- The two dimension normalizations in the fourth moment cancel the
remaining two free endpoint labels in the physical four-copy count. -/
theorem normalized_fourth_upper (j k d L : ℕ) (hd : 0< d)
    (hL : L≤2*baseCount*2^(2*((j+1)*(k+1)-(j+1)))*d^(4*((j+1)*(k+1))+2)) :
    (normalizedScale j k d)^4*(L : ℝ)/(d : ℝ)^2 ≤ 2*baseCount := by
  let R := (j+1)*(k+1)
  let T := (j+1)*k
  have hr : R-(j+1)=T := by
    have : R=T+(j+1) := by dsimp [R,T]; ring
    omega
  have hd' : (d : ℝ)≠0 := (Nat.cast_pos.mpr hd).ne'
  calc
    _ ≤ (normalizedScale j k d)^4*((2*baseCount*2^(2*(R-(j+1)))*d^(4*R+2) : ℕ) : ℝ)/(d : ℝ)^2 := by
      gcongr
    _ = 2*baseCount := by
      rw [show (normalizedScale j k d)^4=((normalizedScale j k d)^2)^2 by ring, normalizedScale_sq _ _ _ hd,hr]
      push_cast
      rw [show 2*T=T*2 by omega,pow_mul,show 4*R+2=(2*R)*2+2 by omega,pow_add,pow_mul]
      dsimp only [R,T]
      field_simp
      simp only [pow_add,pow_mul,pow_one]
      ring

/-- An arbitrary sign of square one disappears in both even moments;
the finite labeling loss retains its full even power. -/
theorem signed_scale_even (sign loss scale : ℝ) (hs : sign^2=1) (n : ℕ) :
    (sign*loss*scale)^(2*n)=loss^(2*n)*scale^(2*n) := by
  simp only [mul_pow,pow_mul,hs,one_mul]

/-- On the selected dimensions, the proportion of injective labels in
the two-copy lower bound is already at least three quarters for every
(n ≥ 2). -/
theorem selected_column_ratio {n : ℕ} (hn : 2≤ n) :
    (3/4 : ℝ) ≤ Graph.finiteLabelRatio (n^72) (2*n^18+1) := by
  have hp : 0< n := by omega
  have h18 : 1≤ n^18 := Nat.one_le_pow _ _ hp
  have h36 : 36≤ n^36 := (show 36≤2^36 by decide).trans (Nat.pow_le_pow_left hn _)
  have hb : 4*(2*n^18+1)^2 ≤ n^72 := by
    calc _ ≤ 4*(3*n^18)^2 := by gcongr; omega
         _ = 36*n^36 := by ring
         _ ≤ n^36*n^36 := Nat.mul_le_mul_right _ h36
         _ = _ := by ring
  have hpos : 0 < ((n^72 : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos hp _)
  have h' : (4 : ℝ)*((2*n^18+1 : ℕ) : ℝ)^2 ≤ ((n^72 : ℕ) : ℝ) := by exact_mod_cast hb
  have hq : ((2*n^18+1 : ℕ) : ℝ)^2/((n^72 : ℕ) : ℝ) ≤ 1/4 := by
    apply (div_le_iff₀ hpos).2
    linarith
  linarith [(Graph.finiteLabelRatio_deficit_le (pow_pos hp 72) (2*n^18+1)).2]

/-- The length restrictions on the four-copy count hold eventually for
(J,K,R,d) = (n⁸,n¹⁰,n¹⁸,n⁷²). -/
theorem selected_fourth_size : ∀ᶠ n : ℕ in Filter.atTop,
    (n^8)^2 ≤ n^18 ∧ 2*((49*stepCount^6)*(n^18)^3)≤ n^72 := by
  let C := 2*(49*stepCount^6)
  filter_upwards [Filter.eventually_ge_atTop C,Filter.eventually_gt_atTop (0 : ℕ)] with n hc hn
  have h : n≤ n^18 := by simpa using (Nat.pow_le_pow_right hn (by decide : 1≤18))
  constructor
  · rw [←pow_mul]
    exact Nat.pow_le_pow_right hn (by decide)
  · calc _ = C*n^54 := by dsimp only [C]; ring
         _ ≤ n^18*n^54 := Nat.mul_le_mul_right _ (hc.trans h)
         _ = _ := by ring

end EllipsoidFitting.Roadmap.StemComb.TopMoment
