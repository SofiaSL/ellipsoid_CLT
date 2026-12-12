import Mathlib

/-!
# KS Lemma 2.15: self-concordance along a segment (worker A05)

Koehler–Sohn (arXiv:2608.27372), Lemma 2.15, in its scalar form. Let `φ(t) = B(θ + t u)` with
derivatives `φ1, φ2, φ3` on `[0, a]`, `φ2 ≥ 0` (convexity) and the self-concordance inequality
`|φ3| ≤ 2 φ2^{3/2}` (SC). Put `r = √(φ2 0) = ‖u‖_{B,θ}` and `D = φ 1 - φ 0 - φ1 0`
(the Bregman divergence `D_B(θ + u, θ)`).

* `sc_inv_sqrt_lipschitz` : `|1/√(φ2 t + ε) - 1/√(φ2 0 + ε)| ≤ t` (all `ε > 0`);
* `sc_lower_pointwise`, `sc_upper_pointwise` : the bounds
  `ρ²/(1+tρ)² ≤ φ2 t + ε` and (for `tρ < 1`) `φ2 t + ε ≤ ρ²/(1-tρ)²`, `ρ = √(φ2 0 + ε)`;
* `bregman_ge_omega` : `ω(r) = r - log(1+r) ≤ D`;
* `bregman_le_omegaStar` : `D ≤ ω*(ρ) - ε/2` for `ρ = √(r² + ε) < 1`;
* `lemma_2_15_i` : if `D ≤ ω(1/2)` then `r ≤ 1/2` and `r²/3 ≤ D`;
* `lemma_2_15_ii` : if `r ≤ 1/2` then `|D - r²/2| ≤ (2/3) r³`.

The feasibility part of (ii) (Dikin ellipsoid: `r < 1 ⇒ θ + u ∈ D`) is not in this file.
-/

open Real Set Filter Topology

namespace EllipsoidFitting.TighterWindow.KS214

/-! ## Elementary scalar facts -/

/-- A function with nonnegative derivative on `[0, a]` is monotone there. -/
theorem le_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a : ℝ}
    (hf : ∀ t ∈ Icc 0 a, HasDerivAt f (f' t) t) (h0 : ∀ t ∈ Icc 0 a, 0 ≤ f' t)
    {t : ℝ} (ht : t ∈ Icc 0 a) : f 0 ≤ f t := by
  have ha : 0 ≤ a := ht.1.trans ht.2
  have hmono : MonotoneOn f (Icc 0 a) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') (convex_Icc 0 a)
      (fun x hx => (hf x hx).continuousAt.continuousWithinAt) (fun x hx => ?_) (fun x hx => ?_)
    · exact (hf x (interior_subset hx)).hasDerivWithinAt
    · exact h0 x (interior_subset hx)
  exact hmono (left_mem_Icc.mpr ha) ht ht.1

/-- Convexity comparison: `ψ 0 = 0`, `ψ' 0 = 0`, `ψ'' ≥ 0` on `[0, a]` give `ψ ≥ 0` on `[0, a]`. -/
theorem nonneg_of_second_deriv_nonneg {ψ ψ1 ψ2 : ℝ → ℝ} {a : ℝ}
    (h1 : ∀ t ∈ Icc 0 a, HasDerivAt ψ (ψ1 t) t) (h2 : ∀ t ∈ Icc 0 a, HasDerivAt ψ1 (ψ2 t) t)
    (hψ0 : ψ 0 = 0) (hψ10 : ψ1 0 = 0) (hpos : ∀ t ∈ Icc 0 a, 0 ≤ ψ2 t) {t : ℝ}
    (ht : t ∈ Icc 0 a) : 0 ≤ ψ t := by
  have hψ1 : ∀ s ∈ Icc 0 a, 0 ≤ ψ1 s := fun s hs => by
    have := le_of_hasDerivAt_nonneg h2 hpos hs; rwa [hψ10] at this
  have := le_of_hasDerivAt_nonneg h1 hψ1 ht
  rwa [hψ0] at this

/-- `log (1 + r) ≤ r - r²/2 + r³/3` for `r ≥ 0`. -/
theorem log_one_add_le_cubic {r : ℝ} (hr : 0 ≤ r) : Real.log (1 + r) ≤ r - r ^ 2 / 2 + r ^ 3 / 3 := by
  let F : ℝ → ℝ := fun z => z - z ^ 2 / 2 + z ^ 3 / 3 - Real.log (1 + z)
  have hd : ∀ z ∈ Icc 0 r, HasDerivAt F (1 - z + z ^ 2 - 1 / (1 + z)) z := by
    intro z hz
    have h1 : HasDerivAt (fun z : ℝ => 1 + z) 1 z := (hasDerivAt_id z).const_add 1
    have h2 := h1.log (by linarith [hz.1])
    have h3 : HasDerivAt (fun z : ℝ => z - z ^ 2 / 2 + z ^ 3 / 3) (1 - z + z ^ 2) z := by
      have := (((hasDerivAt_id z).sub ((hasDerivAt_pow 2 z).div_const 2)).add
        ((hasDerivAt_pow 3 z).div_const 3))
      exact this.congr_deriv (by norm_num)
    convert h3.sub h2 using 1
  have hpos : ∀ z ∈ Icc 0 r, 0 ≤ 1 - z + z ^ 2 - 1 / (1 + z) := by
    intro z hz
    have hz0 := hz.1
    have : 1 - z + z ^ 2 - 1 / (1 + z) = z ^ 3 / (1 + z) := by field_simp; ring
    rw [this]; positivity
  have := le_of_hasDerivAt_nonneg hd hpos (right_mem_Icc.mpr hr)
  simp only [F] at this
  norm_num at this
  linarith

/-- `-log (1 - ρ) - ρ - ρ²/2 ≤ ρ³/(3(1-ρ))` for `0 ≤ ρ < 1`. -/
theorem neg_log_one_sub_le {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    -Real.log (1 - ρ) - ρ - ρ ^ 2 / 2 ≤ ρ ^ 3 / (3 * (1 - ρ)) := by
  let F : ℝ → ℝ := fun z => z ^ 3 / (3 * (1 - z)) + Real.log (1 - z) + z + z ^ 2 / 2
  have hd : ∀ z ∈ Icc 0 ρ, HasDerivAt F
      ((3 * z ^ 2 * (3 * (1 - z)) - z ^ 3 * (-3)) / (3 * (1 - z)) ^ 2 + (-1) / (1 - z) + 1 + z) z := by
    intro z hz
    have hz1 : 1 - z ≠ 0 := by linarith [hz.2]
    have hA : HasDerivAt (fun z : ℝ => 1 - z) (-1) z := by
      simpa using (hasDerivAt_id z).const_sub 1
    have hB : HasDerivAt (fun z : ℝ => 3 * (1 - z)) (-3) z := by
      simpa using hA.const_mul 3
    have hC := ((hasDerivAt_pow 3 z).div hB (mul_ne_zero three_ne_zero hz1))
    have hL := hA.log hz1
    have hP : HasDerivAt (fun z : ℝ => z ^ 2 / 2) z z := by
      have := (hasDerivAt_pow 2 z).div_const 2
      convert this using 1; push_cast; ring
    exact (((hC.add hL).add (hasDerivAt_id z)).add hP).congr_deriv (by norm_num)
  have hpos : ∀ z ∈ Icc 0 ρ, 0 ≤
      (3 * z ^ 2 * (3 * (1 - z)) - z ^ 3 * (-3)) / (3 * (1 - z)) ^ 2 + (-1) / (1 - z) + 1 + z := by
    intro z hz
    have hz0 := hz.1
    have hz1 : 0 < 1 - z := by linarith [hz.2]
    have : (3 * z ^ 2 * (3 * (1 - z)) - z ^ 3 * (-3)) / (3 * (1 - z)) ^ 2 + (-1) / (1 - z) + 1 + z
        = z ^ 3 / (3 * (1 - z) ^ 2) := by
      field_simp; ring
    rw [this]; positivity
  have := le_of_hasDerivAt_nonneg hd hpos (right_mem_Icc.mpr h0)
  simp only [F] at this
  norm_num at this
  linarith

/-- `ω(r) = r - log (1 + r)`. -/
noncomputable def omega (r : ℝ) : ℝ := r - Real.log (1 + r)
/-- `ω*(r) = -r - log (1 - r)`. -/
noncomputable def omegaStar (r : ℝ) : ℝ := -r - Real.log (1 - r)

theorem omega_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : omega a ≤ omega b := by
  unfold omega
  have h1 : 0 < 1 + a := by linarith
  have hlog : Real.log (1 + b) - Real.log (1 + a) ≤ (1 + b) / (1 + a) - 1 := by
    rw [← Real.log_div (by linarith) h1.ne']
    exact Real.log_le_sub_one_of_pos (div_pos (by linarith) h1)
  have : (1 + b) / (1 + a) - 1 ≤ b - a := by
    rw [div_sub_one h1.ne', div_le_iff₀ h1]; nlinarith
  linarith

theorem omega_strict {a b : ℝ} (ha : 0 < a) (hab : a < b) : omega a < omega b := by
  unfold omega
  have h1 : 0 < 1 + a := by linarith
  have hlog : Real.log (1 + b) - Real.log (1 + a) ≤ (1 + b) / (1 + a) - 1 := by
    rw [← Real.log_div (by linarith) h1.ne']
    exact Real.log_le_sub_one_of_pos (div_pos (by linarith) h1)
  have : (1 + b) / (1 + a) - 1 < b - a := by
    rw [div_sub_one h1.ne', div_lt_iff₀ h1]; nlinarith
  linarith

theorem omega_ge_sq_div_three {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1 / 2) : r ^ 2 / 3 ≤ omega r := by
  unfold omega
  have := log_one_add_le_cubic h0
  nlinarith [sq_nonneg r]

/-! ## The ODE bounds from (SC) -/

section SC

variable {φ φ1 φ2 φ3 : ℝ → ℝ} {a : ℝ}

theorem sc_inv_sqrt_lipschitz (hd3 : ∀ t ∈ Icc 0 a, HasDerivAt φ2 (φ3 t) t)
    (hg0 : ∀ t ∈ Icc 0 a, 0 ≤ φ2 t) (hsc : ∀ t ∈ Icc 0 a, |φ3 t| ≤ 2 * (φ2 t * √(φ2 t)))
    {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : t ∈ Icc 0 a) :
    |(√(φ2 t + ε))⁻¹ - (√(φ2 0 + ε))⁻¹| ≤ t := by
  have hpos : ∀ s ∈ Icc 0 a, 0 < φ2 s + ε := fun s hs => by linarith [hg0 s hs]
  have hder : ∀ s ∈ Icc 0 a, HasDerivAt (fun s => (√(φ2 s + ε))⁻¹)
      (-(φ3 s / (2 * √(φ2 s + ε))) / (√(φ2 s + ε)) ^ 2) s := by
    intro s hs
    have h1 := ((hd3 s hs).add_const ε).sqrt (hpos s hs).ne'
    exact h1.inv (Real.sqrt_pos.mpr (hpos s hs)).ne'
  have hbound : ∀ s ∈ Ico 0 a, ‖-(φ3 s / (2 * √(φ2 s + ε))) / (√(φ2 s + ε)) ^ 2‖ ≤ 1 := by
    intro s hs
    have hs' := Ico_subset_Icc_self hs
    set q := √(φ2 s + ε)
    have hq : 0 < q := Real.sqrt_pos.mpr (hpos s hs')
    have hqq : q ^ 2 = φ2 s + ε := Real.sq_sqrt (hpos s hs').le
    have hg := hg0 s hs'
    have hsg : √(φ2 s) ≤ q := Real.sqrt_le_sqrt (by linarith)
    have hcube : φ2 s * √(φ2 s) ≤ q ^ 3 := by
      have : φ2 s ≤ q ^ 2 := by linarith
      calc φ2 s * √(φ2 s) ≤ q ^ 2 * q :=
            mul_le_mul this hsg (Real.sqrt_nonneg _) (sq_nonneg _)
        _ = q ^ 3 := by ring
    rw [Real.norm_eq_abs, abs_div, abs_neg, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * q),
      abs_of_pos (by positivity : (0:ℝ) < q ^ 2), div_div, div_le_one (by positivity)]
    have := hsc s hs'
    nlinarith
  have := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun s => (√(φ2 s + ε))⁻¹)
    (fun s hs => (hder s hs).hasDerivWithinAt) hbound t ht
  simpa [Real.norm_eq_abs] using this

theorem sc_lower_pointwise (hd3 : ∀ t ∈ Icc 0 a, HasDerivAt φ2 (φ3 t) t)
    (hg0 : ∀ t ∈ Icc 0 a, 0 ≤ φ2 t) (hsc : ∀ t ∈ Icc 0 a, |φ3 t| ≤ 2 * (φ2 t * √(φ2 t)))
    {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : t ∈ Icc 0 a) :
    (√(φ2 0 + ε)) ^ 2 / (1 + t * √(φ2 0 + ε)) ^ 2 ≤ φ2 t + ε := by
  have h := sc_inv_sqrt_lipschitz hd3 hg0 hsc hε ht
  have h0 : 0 ∈ Icc 0 a := ⟨le_rfl, ht.1.trans ht.2⟩
  set ρ := √(φ2 0 + ε)
  have hρ : 0 < ρ := Real.sqrt_pos.mpr (by linarith [hg0 0 h0])
  set q := √(φ2 t + ε)
  have hq : 0 < q := Real.sqrt_pos.mpr (by linarith [hg0 t ht])
  have hqq : q ^ 2 = φ2 t + ε := Real.sq_sqrt (by linarith [hg0 t ht])
  have h1 : q⁻¹ ≤ ρ⁻¹ + t := by linarith [(abs_le.mp h).2]
  have h2 : ρ / (1 + t * ρ) ≤ q := by
    have ht0 := ht.1
    rw [div_le_iff₀ (by positivity)]
    have : 1 ≤ q * (ρ⁻¹ + t) := by
      have := mul_le_mul_of_nonneg_left h1 hq.le
      rwa [mul_inv_cancel₀ hq.ne'] at this
    have e : q * (ρ⁻¹ + t) * ρ = q * (1 + t * ρ) := by field_simp
    nlinarith
  rw [← hqq, ← div_pow]
  exact pow_le_pow_left₀ (by have := ht.1; positivity) h2 2

theorem sc_upper_pointwise (hd3 : ∀ t ∈ Icc 0 a, HasDerivAt φ2 (φ3 t) t)
    (hg0 : ∀ t ∈ Icc 0 a, 0 ≤ φ2 t) (hsc : ∀ t ∈ Icc 0 a, |φ3 t| ≤ 2 * (φ2 t * √(φ2 t)))
    {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : t ∈ Icc 0 a) (htρ : t * √(φ2 0 + ε) < 1) :
    φ2 t + ε ≤ (√(φ2 0 + ε)) ^ 2 / (1 - t * √(φ2 0 + ε)) ^ 2 := by
  have h := sc_inv_sqrt_lipschitz hd3 hg0 hsc hε ht
  have h0 : 0 ∈ Icc 0 a := ⟨le_rfl, ht.1.trans ht.2⟩
  set ρ := √(φ2 0 + ε)
  have hρ : 0 < ρ := Real.sqrt_pos.mpr (by linarith [hg0 0 h0])
  set q := √(φ2 t + ε)
  have hq : 0 < q := Real.sqrt_pos.mpr (by linarith [hg0 t ht])
  have hqq : q ^ 2 = φ2 t + ε := Real.sq_sqrt (by linarith [hg0 t ht])
  have h1 : ρ⁻¹ - t ≤ q⁻¹ := by linarith [(abs_le.mp h).1]
  have hd : 0 < 1 - t * ρ := by linarith
  have h2 : q ≤ ρ / (1 - t * ρ) := by
    rw [le_div_iff₀ hd]
    have : q * (ρ⁻¹ - t) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left h1 hq.le
      rwa [mul_inv_cancel₀ hq.ne'] at this
    have e : q * (ρ⁻¹ - t) * ρ = q * (1 - t * ρ) := by field_simp
    nlinarith
  rw [← hqq, ← div_pow]
  exact pow_le_pow_left₀ hq.le h2 2

/-! ## Bregman bounds on `[0, 1]` -/

variable (hd1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ1 t) t)
  (hd2 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ1 (φ2 t) t)
  (hd3 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ2 (φ3 t) t)
  (hg0 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ φ2 t)
  (hsc : ∀ t ∈ Icc (0 : ℝ) 1, |φ3 t| ≤ 2 * (φ2 t * √(φ2 t)))
include hd1 hd2 hd3 hg0 hsc

/-- Lower Bregman bound at level `ε`: `ω(ρ) - ε/2 ≤ D`, `ρ = √(φ2 0 + ε)`. -/
theorem bregman_ge_omega_eps {ε : ℝ} (hε : 0 < ε) :
    omega (√(φ2 0 + ε)) - ε / 2 ≤ φ 1 - φ 0 - φ1 0 := by
  set ρ := √(φ2 0 + ε) with hρdef
  have hρ : 0 < ρ := Real.sqrt_pos.mpr (by linarith [hg0 0 (left_mem_Icc.mpr zero_le_one)])
  let ψ : ℝ → ℝ := fun t => φ t - φ 0 - φ1 0 * t - (t * ρ - Real.log (1 + t * ρ)) + ε * t ^ 2 / 2
  let ψ1 : ℝ → ℝ := fun t => φ1 t - φ1 0 - (ρ - ρ / (1 + t * ρ)) + ε * t
  let ψ2 : ℝ → ℝ := fun t => φ2 t - ρ ^ 2 / (1 + t * ρ) ^ 2 + ε
  have hpos1 : ∀ t ∈ Icc (0 : ℝ) 1, 0 < 1 + t * ρ := fun t ht => by nlinarith [ht.1]
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt ψ (ψ1 t) t := by
    intro t ht
    have hA : HasDerivAt (fun t : ℝ => 1 + t * ρ) ρ t := by
      simpa using ((hasDerivAt_id t).mul_const ρ).const_add 1
    have hL := hA.log (hpos1 t ht).ne'
    have hq : HasDerivAt (fun t : ℝ => ε * t ^ 2 / 2) (ε * t) t := by
      have := ((hasDerivAt_pow 2 t).const_mul ε).div_const 2
      convert this using 1; push_cast; ring
    have hlin : HasDerivAt (fun t : ℝ => φ1 0 * t) (φ1 0) t := by
      simpa using (hasDerivAt_id t).const_mul (φ1 0)
    have hlin2 : HasDerivAt (fun t : ℝ => t * ρ) ρ t := by simpa using (hasDerivAt_id t).mul_const ρ
    have := ((((hd1 t ht).sub_const (φ 0)).sub hlin).sub (hlin2.sub hL)).add hq
    convert this using 1
  have h2 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt ψ1 (ψ2 t) t := by
    intro t ht
    have hA : HasDerivAt (fun t : ℝ => 1 + t * ρ) ρ t := by
      simpa using ((hasDerivAt_id t).mul_const ρ).const_add 1
    have hD := (hasDerivAt_const t ρ).div hA (hpos1 t ht).ne'
    have hlin : HasDerivAt (fun t : ℝ => ε * t) ε t := by simpa using (hasDerivAt_id t).const_mul ε
    have := ((((hd2 t ht).sub_const (φ1 0)).sub ((hasDerivAt_const t ρ).sub hD))).add hlin
    convert this using 1
    simp only [ψ2]; field_simp; ring
  have hp : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ ψ2 t := by
    intro t ht
    have := sc_lower_pointwise hd3 hg0 hsc hε ht
    simp only [ψ2]
    rw [← hρdef] at this
    have e : ρ ^ 2 / (1 + t * ρ) ^ 2 = (ρ / (1 + t * ρ)) ^ 2 := by rw [div_pow]
    linarith
  have h00 : ψ 0 = 0 := by simp [ψ]
  have h10 : ψ1 0 = 0 := by simp [ψ1]
  have := nonneg_of_second_deriv_nonneg h1 h2 h00 h10 hp (right_mem_Icc.mpr zero_le_one)
  simp only [ψ, one_mul, one_pow, mul_one] at this
  unfold omega
  linarith

/-- Upper Bregman bound at level `ε` (for `ρ = √(φ2 0 + ε) < 1`): `D ≤ ω*(ρ) - ε/2`. -/
theorem bregman_le_omegaStar_eps {ε : ℝ} (hε : 0 < ε) (hρ1 : √(φ2 0 + ε) < 1) :
    φ 1 - φ 0 - φ1 0 ≤ omegaStar (√(φ2 0 + ε)) - ε / 2 := by
  set ρ := √(φ2 0 + ε) with hρdef
  have hρ : 0 < ρ := Real.sqrt_pos.mpr (by linarith [hg0 0 (left_mem_Icc.mpr zero_le_one)])
  let ψ : ℝ → ℝ := fun t =>
    φ 0 + φ1 0 * t + (-(t * ρ) - Real.log (1 - t * ρ)) - ε * t ^ 2 / 2 - φ t
  let ψ1 : ℝ → ℝ := fun t => φ1 0 + (-ρ + ρ / (1 - t * ρ)) - ε * t - φ1 t
  let ψ2 : ℝ → ℝ := fun t => ρ ^ 2 / (1 - t * ρ) ^ 2 - ε - φ2 t
  have hpos1 : ∀ t ∈ Icc (0 : ℝ) 1, 0 < 1 - t * ρ := fun t ht => by nlinarith [ht.1, ht.2]
  have hA : ∀ t, HasDerivAt (fun t : ℝ => 1 - t * ρ) (-ρ) t := fun t => by
    simpa using ((hasDerivAt_id t).mul_const ρ).const_sub 1
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt ψ (ψ1 t) t := by
    intro t ht
    have hL := (hA t).log (hpos1 t ht).ne'
    have hq : HasDerivAt (fun t : ℝ => ε * t ^ 2 / 2) (ε * t) t := by
      have := ((hasDerivAt_pow 2 t).const_mul ε).div_const 2
      convert this using 1; push_cast; ring
    have hlin : HasDerivAt (fun t : ℝ => φ1 0 * t) (φ1 0) t := by
      simpa using (hasDerivAt_id t).const_mul (φ1 0)
    have hlin2 : HasDerivAt (fun t : ℝ => t * ρ) ρ t := by simpa using (hasDerivAt_id t).mul_const ρ
    have := (((hlin.const_add (φ 0)).add (hlin2.neg.sub hL)).sub hq).sub (hd1 t ht)
    convert this using 1
    simp only [ψ1]; field_simp; ring
  have h2 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt ψ1 (ψ2 t) t := by
    intro t ht
    have hD := (hasDerivAt_const t ρ).div (hA t) (hpos1 t ht).ne'
    have hlin : HasDerivAt (fun t : ℝ => ε * t) ε t := by simpa using (hasDerivAt_id t).const_mul ε
    have := ((((hasDerivAt_const t ρ).neg.add hD).const_add (φ1 0)).sub hlin).sub (hd2 t ht)
    convert this using 1
    simp only [ψ2]; field_simp; ring
  have hp : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ ψ2 t := by
    intro t ht
    have htρ : t * ρ < 1 := by nlinarith [ht.1, ht.2]
    have := sc_upper_pointwise hd3 hg0 hsc hε ht htρ
    simp only [ψ2]
    linarith
  have h00 : ψ 0 = 0 := by simp [ψ]
  have h10 : ψ1 0 = 0 := by simp [ψ1]
  have := nonneg_of_second_deriv_nonneg h1 h2 h00 h10 hp (right_mem_Icc.mpr zero_le_one)
  simp only [ψ, one_mul, one_pow, mul_one] at this
  unfold omegaStar
  linarith

/-- `ω(r) ≤ D` with `r = √(φ2 0) = ‖u‖_{B,θ}`. -/
theorem bregman_ge_omega : omega (√(φ2 0)) ≤ φ 1 - φ 0 - φ1 0 := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h := bregman_ge_omega_eps hd1 hd2 hd3 hg0 hsc (ε := 2 * ε) (by linarith)
  have hm := omega_mono (Real.sqrt_nonneg (φ2 0))
    (Real.sqrt_le_sqrt (by linarith : φ2 0 ≤ φ2 0 + 2 * ε))
  linarith

/-- **KS Lemma 2.15 (i)** with `ρ₀ = 1/2`, `c₀ = ω(1/2)`, `c = 1/3`. -/
theorem lemma_2_15_i (hD : φ 1 - φ 0 - φ1 0 ≤ omega (1 / 2)) :
    √(φ2 0) ≤ 1 / 2 ∧ (√(φ2 0)) ^ 2 / 3 ≤ φ 1 - φ 0 - φ1 0 := by
  have hge := bregman_ge_omega hd1 hd2 hd3 hg0 hsc
  have hr : √(φ2 0) ≤ 1 / 2 := by
    by_contra h
    push Not at h
    have := omega_strict (by norm_num : (0 : ℝ) < 1 / 2) h
    linarith
  exact ⟨hr, (omega_ge_sq_div_three (Real.sqrt_nonneg _) hr).trans hge⟩

/-- **KS Lemma 2.15 (ii)** (Taylor part) with `C = 2/3`: for `r ≤ 1/2`,
`|D - r²/2| ≤ (2/3) r³`, i.e. `|B(θ+u) - B(θ) - DB[u] - D²B[u,u]/2| ≤ (2/3)‖u‖³`. -/
theorem lemma_2_15_ii (hr : √(φ2 0) ≤ 1 / 2) :
    |φ 1 - φ 0 - φ1 0 - φ2 0 / 2| ≤ 2 / 3 * (√(φ2 0)) ^ 3 := by
  have h00 := hg0 0 (left_mem_Icc.mpr zero_le_one)
  set r := √(φ2 0) with hrdef
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrr : r ^ 2 = φ2 0 := Real.sq_sqrt h00
  rw [abs_le]
  constructor
  · have hge := bregman_ge_omega hd1 hd2 hd3 hg0 hsc
    have hl := log_one_add_le_cubic hr0
    unfold omega at hge
    rw [← hrdef] at hge
    nlinarith [pow_nonneg hr0 3]
  · -- upper side via `ε → 0⁺`
    let G : ℝ → ℝ := fun ε => √(φ2 0 + ε)
    let F : ℝ → ℝ := fun ε => G ε ^ 3 / (3 * (1 - G ε))
    have hGc : Continuous G := by fun_prop
    have hG0 : G 0 = r := by simp [G, hrdef]
    have hFt : Tendsto F (𝓝[>] 0) (𝓝 (F 0)) := by
      have : ContinuousAt F 0 := by
        refine ContinuousAt.div (hGc.continuousAt.pow 3) (continuousAt_const.mul
          (continuousAt_const.sub hGc.continuousAt))
          (show 3 * (1 - G 0) ≠ 0 by rw [hG0]; intro h; nlinarith)
      exact this.tendsto.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), φ 1 - φ 0 - φ1 0 - φ2 0 / 2 ≤ F ε := by
      have hlt : ∀ᶠ ε in 𝓝 (0 : ℝ), G ε < 1 :=
        hGc.continuousAt.eventually_lt continuousAt_const (by rw [hG0]; linarith)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hlt] with ε hε hG1
      have hε' : (0 : ℝ) < ε := hε
      have hup := bregman_le_omegaStar_eps hd1 hd2 hd3 hg0 hsc hε' hG1
      have hGsq : G ε ^ 2 = φ2 0 + ε := Real.sq_sqrt (by linarith)
      have hlog := neg_log_one_sub_le (Real.sqrt_nonneg _) hG1
      unfold omegaStar at hup
      simp only [F]
      change -Real.log (1 - G ε) - G ε - G ε ^ 2 / 2 ≤ G ε ^ 3 / (3 * (1 - G ε)) at hlog
      change φ 1 - φ 0 - φ1 0 ≤ -G ε - Real.log (1 - G ε) - ε / 2 at hup
      nlinarith
    have hlim := ge_of_tendsto hFt hev
    have hF0 : F 0 = r ^ 3 / (3 * (1 - r)) := by simp only [F, hG0]
    rw [hF0] at hlim
    have hfin : r ^ 3 / (3 * (1 - r)) ≤ 2 / 3 * r ^ 3 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [pow_nonneg hr0 3]
    linarith

end SC

end EllipsoidFitting.TighterWindow.KS214
