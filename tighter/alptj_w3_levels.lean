import tighter.alptj_w3_numerics

/-!
# Level-by-level scalar bounds for the (5.2) assembly (W3, ALPTJ plan L8)

`s_k = alptjCard m ℓ k`, `ε_k = alptjEps θ k`, `ε'_k = ε_k/2` (the mesh of the sign-closed nets).
The bounds, all in terms of `R_k = alptjR m N θ k`:
* L4 requirement: `2 s_k log(12eN/(s_k ε'_k)) ≤ 4R_k` (`k ≥ 1`), `≤ 4R_ℓ` (`k = 0`).
* L5 factor: `(6eN/(s_k ε'_k))^{s_k} ≤ exp(2R_k)`.
* Pool sizes: `(eN(3/ε_t)/s_t)^{s_t} ≤ exp(2R_t)` (`t ≥ 1`), `≤ exp(R_ℓ)` (`t = 0`).
-/

open Finset Real

namespace EllipsoidFitting.TighterWindow

theorem w3_level_log {s : ℕ} {b C D : ℝ} (hs : 1 ≤ s) (hsb : (s : ℝ) ≤ b)
    (hbC : b * Real.exp 1 ≤ C) (hCD : C / b ≤ D) : (s : ℝ) * Real.log (C / s) ≤ b * Real.log D := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hb : 0 < b := lt_of_lt_of_le hs0 hsb
  have hC : 0 < C := lt_of_lt_of_le (by positivity) hbC
  refine (w3_slog hs0 hsb hbC).trans (mul_le_mul_of_nonneg_left ?_ hb.le)
  exact Real.log_le_log (by positivity) hCD

theorem w3_level_pow {s : ℕ} {b C D : ℝ} (hs : 1 ≤ s) (hsb : (s : ℝ) ≤ b)
    (hbC : b * Real.exp 1 ≤ C) (hCD : C / b ≤ D) : (C / s) ^ s ≤ Real.exp (b * Real.log D) := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hb : 0 < b := lt_of_lt_of_le hs0 hsb
  have hC : 0 < C := lt_of_lt_of_le (by positivity) hbC
  calc (C / s) ^ s = Real.exp (s * Real.log (C / s)) := by
        rw [← Real.log_pow, Real.exp_log (by positivity)]
    _ ≤ _ := Real.exp_le_exp.mpr (w3_level_log hs hsb hbC hCD)

theorem w3_aux_ineq {m N θ e P a : ℝ} (hm0 : 0 < m) (hmN : m ≤ N) (_hθ0 : 0 < θ) (hθ : θ ≤ 1)
    (he : 0 < e) (hP : 1 ≤ P) (ha : 1 ≤ a) : m * e * θ ≤ a * e * N * P := by
  have h1 : m * θ ≤ N := by nlinarith
  have hN : 0 < N := by linarith
  have h2 : N ≤ a * N * P := by
    have : 1 ≤ a * P := by nlinarith
    nlinarith
  calc m * e * θ = e * (m * θ) := by ring
    _ ≤ e * N := by gcongr
    _ ≤ e * (a * N * P) := by gcongr
    _ = a * e * N * P := by ring

section

variable {m N ℓ : ℕ} {θ : ℝ} (hm : 1 ≤ m) (hmN : m ≤ N) (hℓ : 2 ^ ℓ ≤ m) (hθ : 0 < θ)
  (hθ4 : θ < 1 / 4)
include hm hmN hℓ hθ hθ4

omit hℓ hθ hθ4 in
private theorem aux_pos : (0 : ℝ) < m ∧ (m : ℝ) ≤ N ∧ (0 : ℝ) < N ∧ (2 : ℝ) ≤ Real.exp 1 := by
  refine ⟨by exact_mod_cast hm, by exact_mod_cast hmN, by exact_mod_cast (show 0 < N by omega), ?_⟩
  have := Real.add_one_le_exp (1 : ℝ); linarith

theorem w3_l4_level {k : ℕ} (hk : k ≤ ℓ) (hk0 : k ≠ 0) :
    (alptjCard m ℓ k : ℝ) * 2 * Real.log (12 * Real.exp 1 * N / (alptjCard m ℓ k * (alptjEps θ k / 2)))
      ≤ 4 * alptjR m N θ k := by
  obtain ⟨hm0, hmN', hN0, he⟩ := aux_pos hm hmN
  have hθ1 : θ ≤ 1 := by linarith
  have he0 : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hε : alptjEps θ k = θ * (2 : ℝ)⁻¹ ^ k := by simp [alptjEps, hk0]
  set C := 12 * Real.exp 1 * N / (alptjEps θ k / 2)
  have hC : C = 24 * Real.exp 1 * N * 2 ^ k / θ := by
    simp only [C, hε, inv_pow]; field_simp; ring
  have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hlog := w3_level_log (b := 2 * m / 2 ^ k) (C := C)
    (D := 12 * Real.exp 1 * N * 4 ^ k / (θ * m)) (alptjCard_pos hℓ hk) (alptjCard_le_real hk0)
    (by
      rw [hC, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hθ]
      have := w3_aux_ineq hm0 hmN' hθ hθ1 he0 (one_le_mul_of_one_le_of_one_le h2k h2k)
        (show (1 : ℝ) ≤ 12 by norm_num)
      linarith)
    (by
      rw [hC, show (4 : ℝ) ^ k = 2 ^ k * 2 ^ k by rw [← mul_pow]; norm_num]
      apply le_of_eq; field_simp; ring)
  have heq : 12 * Real.exp 1 * N / (alptjCard m ℓ k * (alptjEps θ k / 2)) = C / alptjCard m ℓ k := by
    simp only [C]; rw [div_div, mul_comm (alptjCard m ℓ k : ℝ)]
  rw [heq]
  unfold alptjR
  have : 2 * (m : ℝ) / 2 ^ k * Real.log (12 * Real.exp 1 * N * 4 ^ k / (θ * m)) =
      2 * ((m : ℝ) / 2 ^ k * Real.log (12 * Real.exp 1 * N * 4 ^ k / (θ * m))) := by ring
  linarith

theorem w3_l4_level0 :
    (alptjCard m ℓ 0 : ℝ) * 2 * Real.log (12 * Real.exp 1 * N / (alptjCard m ℓ 0 * (alptjEps θ 0 / 2)))
      ≤ 4 * alptjR m N θ ℓ := by
  obtain ⟨hm0, hmN', hN0, he⟩ := aux_pos hm hmN
  have hθ1 : θ ≤ 1 := by linarith
  have he0 : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hε : alptjEps θ 0 = θ / 4 := by simp [alptjEps]
  set C := 12 * Real.exp 1 * N / (alptjEps θ 0 / 2)
  have hC : C = 96 * Real.exp 1 * N / θ := by simp only [C, hε]; field_simp; ring
  have h2l : (1 : ℝ) ≤ 2 ^ ℓ := one_le_pow₀ (by norm_num)
  set Q := 12 * Real.exp 1 * N / (θ * m)
  have hQ : 48 ≤ Q := by
    simp only [Q]; rw [le_div_iff₀ (by positivity)]
    have : θ * m ≤ m / 4 := by nlinarith
    nlinarith
  have hD : 8 * Q * 2 ^ ℓ ≤ (12 * Real.exp 1 * N * 4 ^ ℓ / (θ * m)) ^ 2 := by
    have : 12 * Real.exp 1 * N * 4 ^ ℓ / (θ * m) = Q * (2 ^ ℓ * 2 ^ ℓ) := by
      simp only [Q]; rw [show (4 : ℝ) ^ ℓ = 2 ^ ℓ * 2 ^ ℓ by rw [← mul_pow]; norm_num]; ring
    rw [this]
    set P := (2 : ℝ) ^ ℓ * 2 ^ ℓ
    have h1 : (1 : ℝ) ≤ P := one_le_mul_of_one_le_of_one_le h2l h2l
    have h2 : 2 ^ ℓ ≤ P := le_mul_of_one_le_right (by positivity) h2l
    have hQ0 : 0 ≤ Q := by linarith
    calc 8 * Q * 2 ^ ℓ ≤ 8 * Q * P := by gcongr
      _ ≤ Q * Q * P := by gcongr; linarith
      _ ≤ Q * Q * P * P := le_mul_of_one_le_right (by positivity) h1
      _ = (Q * P) ^ 2 := by ring
  have hlog := w3_level_log (b := m / 2 ^ ℓ) (C := C) (D := 8 * Q * 2 ^ ℓ)
    (alptjCard_pos hℓ (Nat.zero_le _)) alptjCard_zero_le_real
    (by
      rw [hC, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hθ]
      have := w3_aux_ineq hm0 hmN' hθ hθ1 he0 h2l (show (1 : ℝ) ≤ 96 by norm_num)
      linarith)
    (by rw [hC]; simp only [Q]; apply le_of_eq; field_simp; ring)
  have hlogD : Real.log (8 * Q * 2 ^ ℓ) ≤ 2 * Real.log (12 * Real.exp 1 * N * 4 ^ ℓ / (θ * m)) := by
    have h := Real.log_pow (12 * Real.exp 1 * N * 4 ^ ℓ / (θ * m)) 2
    push_cast at h
    rw [← h]; exact Real.log_le_log (by positivity) hD
  have heq : 12 * Real.exp 1 * N / (alptjCard m ℓ 0 * (alptjEps θ 0 / 2)) = C / alptjCard m ℓ 0 := by
    simp only [C]; rw [div_div, mul_comm (alptjCard m ℓ 0 : ℝ)]
  rw [heq]
  unfold alptjR
  have hb : (0 : ℝ) ≤ m / 2 ^ ℓ := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hlogD hb]

theorem w3_l5_level {k : ℕ} (hk : k ≤ ℓ) (hk0 : k ≠ 0) :
    (6 * Real.exp 1 * N / (alptjCard m ℓ k * (alptjEps θ k / 2))) ^ alptjCard m ℓ k ≤
      Real.exp (2 * alptjR m N θ k) := by
  obtain ⟨hm0, hmN', hN0, he⟩ := aux_pos hm hmN
  have hθ1 : θ ≤ 1 := by linarith
  have he0 : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hε : alptjEps θ k = θ * (2 : ℝ)⁻¹ ^ k := by simp [alptjEps, hk0]
  set C := 6 * Real.exp 1 * N / (alptjEps θ k / 2)
  have hC : C = 12 * Real.exp 1 * N * 2 ^ k / θ := by
    simp only [C, hε, inv_pow]; field_simp; ring
  have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hpow := w3_level_pow (b := 2 * m / 2 ^ k) (C := C)
    (D := 12 * Real.exp 1 * N * 4 ^ k / (θ * m)) (alptjCard_pos hℓ hk) (alptjCard_le_real hk0)
    (by
      rw [hC, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hθ]
      have := w3_aux_ineq hm0 hmN' hθ hθ1 he0 (one_le_mul_of_one_le_of_one_le h2k h2k)
        (show (1 : ℝ) ≤ 6 by norm_num)
      linarith)
    (by
      rw [hC, show (4 : ℝ) ^ k = 2 ^ k * 2 ^ k by rw [← mul_pow]; norm_num]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : (0:ℝ) < Real.exp 1 := by positivity
      field_simp
      nlinarith [mul_pos (mul_pos h1 hN0) (mul_pos hm0 hθ), pow_pos (two_pos : (0:ℝ) < 2) k])
  have heq : 6 * Real.exp 1 * N / (alptjCard m ℓ k * (alptjEps θ k / 2)) = C / alptjCard m ℓ k := by
    simp only [C]; rw [div_div, mul_comm (alptjCard m ℓ k : ℝ)]
  rw [heq]
  refine hpow.trans (le_of_eq ?_)
  unfold alptjR; congr 1; ring

theorem w3_pool_level {t : ℕ} (ht : t ≤ ℓ) (ht0 : t ≠ 0) :
    (Real.exp 1 * N * (3 / alptjEps θ t) / alptjCard m ℓ t) ^ alptjCard m ℓ t ≤
      Real.exp (2 * alptjR m N θ t) := by
  obtain ⟨hm0, hmN', hN0, he⟩ := aux_pos hm hmN
  have hθ1 : θ ≤ 1 := by linarith
  have he0 : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hε : alptjEps θ t = θ * (2 : ℝ)⁻¹ ^ t := by simp [alptjEps, ht0]
  set C := Real.exp 1 * N * (3 / alptjEps θ t)
  have hC : C = 3 * Real.exp 1 * N * 2 ^ t / θ := by
    simp only [C, hε, inv_pow]; field_simp
  have h2k : (1 : ℝ) ≤ 2 ^ t := one_le_pow₀ (by norm_num)
  have hpow := w3_level_pow (b := 2 * m / 2 ^ t) (C := C)
    (D := 12 * Real.exp 1 * N * 4 ^ t / (θ * m)) (alptjCard_pos hℓ ht) (alptjCard_le_real ht0)
    (by
      rw [hC, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hθ]
      have := w3_aux_ineq hm0 hmN' hθ hθ1 he0 (one_le_mul_of_one_le_of_one_le h2k h2k)
        (show (1 : ℝ) ≤ 3 / 2 by norm_num)
      linarith)
    (by
      rw [hC, show (4 : ℝ) ^ t = 2 ^ t * 2 ^ t by rw [← mul_pow]; norm_num]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : (0:ℝ) < Real.exp 1 := by positivity
      field_simp
      nlinarith [mul_pos (mul_pos h1 hN0) (mul_pos hm0 hθ), pow_pos (two_pos : (0:ℝ) < 2) t])
  refine hpow.trans (le_of_eq ?_)
  unfold alptjR; congr 1; ring

theorem w3_pool_level0 :
    (Real.exp 1 * N * (3 / alptjEps θ 0) / alptjCard m ℓ 0) ^ alptjCard m ℓ 0 ≤
      Real.exp (alptjR m N θ ℓ) := by
  obtain ⟨hm0, hmN', hN0, he⟩ := aux_pos hm hmN
  have hθ1 : θ ≤ 1 := by linarith
  have he0 : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hε : alptjEps θ 0 = θ / 4 := by simp [alptjEps]
  set C := Real.exp 1 * N * (3 / alptjEps θ 0)
  have hC : C = 12 * Real.exp 1 * N / θ := by simp only [C, hε]; field_simp; ring
  have h2l : (1 : ℝ) ≤ 2 ^ ℓ := one_le_pow₀ (by norm_num)
  have hpow := w3_level_pow (b := m / 2 ^ ℓ) (C := C)
    (D := 12 * Real.exp 1 * N * 4 ^ ℓ / (θ * m)) (alptjCard_pos hℓ (Nat.zero_le _))
    alptjCard_zero_le_real
    (by
      rw [hC, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hθ]
      have := w3_aux_ineq hm0 hmN' hθ hθ1 he0 h2l (show (1 : ℝ) ≤ 12 by norm_num)
      linarith)
    (by
      rw [hC, show (4 : ℝ) ^ ℓ = 2 ^ ℓ * 2 ^ ℓ by rw [← mul_pow]; norm_num]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : (0:ℝ) < Real.exp 1 := by positivity
      field_simp
      nlinarith [mul_pos (mul_pos h1 hN0) (mul_pos hm0 hθ), pow_pos (two_pos : (0:ℝ) < 2) ℓ])
  refine hpow.trans (le_of_eq ?_)
  unfold alptjR; congr 1

end

end EllipsoidFitting.TighterWindow
