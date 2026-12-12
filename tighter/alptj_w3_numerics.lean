import tighter.alptj_w3_defs
import tighter.alptj_w3_approx

/-!
# Scalar estimates for the (5.2) assembly (W3, ALPTJ plan L8)

* `w3_count`: `∑_{|E| ≤ s} x^{|E|} ≤ (e N x/s)^s` for `x ≥ 1`, `1 ≤ s ≤ N`.
* `w3_pow_le_exp`: `(C/s)^s ≤ exp(b log(C/b))` for `1 ≤ s ≤ b`, `e b ≤ C`. The map
  `s ↦ s log(C/s)` increases on `(0, C/e]`.
* `alptjR` facts: `R_k = (m/2^k)(Λ + k log 4)` with `Λ = log(12eN/(θm)) ≥ log 16`, `R_{k+1} ≤ (3/4)R_k`,
  `R` antitone, and `∑_{k<t≤ℓ} R_t ≤ 3 R_k`.
* Level-size facts for `alptjCard`.
-/

open Finset Real

namespace EllipsoidFitting.TighterWindow

/-- Counting sets with weights: `∑_{|E| ≤ s} x^{|E|} ≤ (e N x/s)^s`. -/
theorem w3_count {N s : ℕ} (hs : 1 ≤ s) (hsN : s ≤ N) {x : ℝ} (hx : 1 ≤ x) :
    ∑ E ∈ (univ : Finset (Finset (Fin N))).filter (fun E => E.card ≤ s), x ^ E.card ≤
      (Real.exp 1 * N * x / s) ^ s := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hsN' : (s : ℝ) ≤ N := by exact_mod_cast hsN
  set lam := (s : ℝ) / (N * x)
  have hx0 : 0 < x := by linarith
  have hlam0 : 0 < lam := by positivity
  have hlam1 : lam ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  have h1 : lam ^ s * ∑ E ∈ (univ : Finset (Finset (Fin N))).filter (fun E => E.card ≤ s),
      x ^ E.card ≤ ∑ E : Finset (Fin N), (lam * x) ^ E.card := by
    rw [Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun E hE => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun E _ _ => by positivity))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hE
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hlam0.le hlam1 hE) (by positivity)
  have h2 : ∑ E : Finset (Fin N), (lam * x) ^ E.card = (lam * x + 1) ^ N := by
    have := Finset.sum_pow_mul_eq_add_pow (lam * x) 1 (univ : Finset (Fin N))
    simp only [one_pow, mul_one, Finset.card_univ, Fintype.card_fin, Finset.powerset_univ] at this
    exact this
  have h3 : (lam * x + 1) ^ N ≤ Real.exp s := by
    have hl : lam * x = s / N := by simp only [lam]; field_simp
    rw [hl]
    calc ((s : ℝ) / N + 1) ^ N ≤ Real.exp ((s : ℝ) / N) ^ N := by
          apply pow_le_pow_left₀ (by positivity)
          have := Real.add_one_le_exp ((s : ℝ) / N); linarith
      _ = Real.exp s := by rw [← Real.exp_nat_mul]; congr 1; field_simp
  have h4 : Real.exp s = Real.exp 1 ^ s := by rw [← Real.exp_nat_mul, mul_one]
  have hfin : (Real.exp 1 * N * x / s) ^ s = Real.exp 1 ^ s / lam ^ s := by
    rw [← div_pow]; congr 1; simp only [lam]; field_simp
  rw [hfin, le_div_iff₀ (by positivity), mul_comm]
  linarith

/-- `s log(C/s) ≤ b log(C/b)` for `0 < s ≤ b` and `e b ≤ C`. -/
theorem w3_slog {s b C : ℝ} (hs : 0 < s) (hsb : s ≤ b) (hbC : b * Real.exp 1 ≤ C) :
    s * Real.log (C / s) ≤ b * Real.log (C / b) := by
  have hb : 0 < b := lt_of_lt_of_le hs hsb
  have hC : 0 < C := lt_of_lt_of_le (by positivity) hbC
  have hsplit : Real.log (C / s) = Real.log (C / b) + Real.log (b / s) := by
    rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; field_simp
  have hlog1 : 1 ≤ Real.log (C / b) := by
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hb, mul_comm]; exact hbC
  have hbs : s * Real.log (b / s) ≤ b - s := by
    have := Real.log_le_sub_one_of_pos (show 0 < b / s by positivity)
    have h2 : s * (b / s - 1) = b - s := by field_simp
    nlinarith
  rw [hsplit]
  nlinarith

/-- `(C/n)^n ≤ exp(b log(C/b))` for `1 ≤ n ≤ b`, `e b ≤ C`. -/
theorem w3_pow_le_exp {n : ℕ} {b C : ℝ} (hn : 1 ≤ n) (hnb : (n : ℝ) ≤ b)
    (hbC : b * Real.exp 1 ≤ C) : (C / n) ^ n ≤ Real.exp (b * Real.log (C / b)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hb : 0 < b := lt_of_lt_of_le hn0 hnb
  have hC : 0 < C := lt_of_lt_of_le (by positivity) hbC
  calc (C / n) ^ n = Real.exp (n * Real.log (C / n)) := by
        rw [← Real.log_pow, Real.exp_log (by positivity)]
    _ ≤ _ := Real.exp_le_exp.mpr (w3_slog hn0 hnb hbC)

/-! ## The rate `R_k` -/

/-- `Λ = log(12 e N/(θ m))`. -/
noncomputable def w3Lam (m N : ℕ) (θ : ℝ) : ℝ := Real.log (12 * Real.exp 1 * N / (θ * m))

section R

variable {m N : ℕ} {θ : ℝ}

theorem w3Lam_ge (hm : 1 ≤ m) (hmN : m ≤ N) (hθ : 0 < θ) (hθ4 : θ < 1 / 4) :
    2 * Real.log 4 ≤ w3Lam m N θ := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hmN' : (m : ℝ) ≤ N := by exact_mod_cast hmN
  have he : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  rw [show (2 : ℝ) * Real.log 4 = Real.log (4 ^ 2) by rw [Real.log_pow]; norm_num, w3Lam]
  apply Real.log_le_log (by norm_num)
  rw [le_div_iff₀ (by positivity)]
  have : θ * m ≤ m / 4 := by nlinarith
  nlinarith

theorem w3R_eq (hm : 1 ≤ m) (hmN : m ≤ N) (hθ : 0 < θ) (k : ℕ) :
    alptjR m N θ k = (m : ℝ) / 2 ^ k * (w3Lam m N θ + k * Real.log 4) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  unfold alptjR w3Lam
  congr 1
  rw [← Real.log_pow, ← Real.log_mul (by positivity) (by positivity)]
  congr 1; field_simp

variable (hm : 1 ≤ m) (hmN : m ≤ N) (hθ : 0 < θ) (hθ4 : θ < 1 / 4)
include hm hmN hθ hθ4

theorem w3R_nonneg (k : ℕ) : 0 ≤ alptjR m N θ k := by
  rw [w3R_eq hm hmN hθ]
  have := w3Lam_ge hm hmN hθ hθ4
  have : 0 < Real.log 4 := Real.log_pos (by norm_num)
  apply mul_nonneg (by positivity)
  have : (0 : ℝ) ≤ k * Real.log 4 := by positivity
  linarith

theorem alptjR_succ (k : ℕ) : alptjR m N θ (k + 1) ≤ 3 / 4 * alptjR m N θ k := by
  rw [w3R_eq hm hmN hθ, w3R_eq hm hmN hθ]
  have hΛ := w3Lam_ge hm hmN hθ hθ4
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have hk : (0 : ℝ) ≤ k := by positivity
  rw [pow_succ, ← div_div]
  set P := (m : ℝ) / 2 ^ k
  have hP : 0 ≤ P := by positivity
  push_cast
  nlinarith [mul_nonneg hP hk, mul_nonneg hP h4.le, mul_le_mul_of_nonneg_left hΛ hP]

theorem alptjR_anti {k k' : ℕ} (h : k ≤ k') : alptjR m N θ k' ≤ alptjR m N θ k := by
  induction k', h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have := alptjR_succ hm hmN hθ hθ4 j
    have := w3R_nonneg hm hmN hθ hθ4 j
    linarith

theorem alptjR_tail (k ℓ : ℕ) :
    ∑ t : Fin (ℓ + 1), (if k < t.val then alptjR m N θ t else 0) ≤ 3 * alptjR m N θ k := by
  rw [Fin.sum_univ_eq_sum_range (fun t => if k < t then alptjR m N θ t else 0) (ℓ + 1)]
  -- invariant: ∑_{t < k+1+j, t > k} R_t + 3 R_{k+j} ≤ 3 R_k
  have hinv : ∀ j, ∑ t ∈ Finset.range (k + 1 + j), (if k < t then alptjR m N θ t else 0) +
      3 * alptjR m N θ (k + j) ≤ 3 * alptjR m N θ k := by
    intro j
    induction j with
    | zero =>
      have : ∑ t ∈ Finset.range (k + 1), (if k < t then alptjR m N θ t else 0) = 0 := by
        apply Finset.sum_eq_zero; intro t ht
        rw [Finset.mem_range] at ht; rw [if_neg (by omega)]
      simp [this]
    | succ j ih =>
      rw [show k + 1 + (j + 1) = (k + 1 + j) + 1 by ring, Finset.sum_range_succ,
        if_pos (by omega)]
      have := alptjR_succ hm hmN hθ hθ4 (k + j)
      rw [show k + (j + 1) = k + j + 1 by ring]
      rw [show k + 1 + j = k + j + 1 by ring] at ih ⊢
      linarith
  rcases le_or_gt (ℓ + 1) (k + 1) with h | h
  · rw [Finset.sum_eq_zero]
    · have := w3R_nonneg hm hmN hθ hθ4 k; linarith
    · intro t ht; rw [Finset.mem_range] at ht; rw [if_neg (by omega)]
  · obtain ⟨j, hj⟩ : ∃ j, ℓ + 1 = k + 1 + j := ⟨ℓ - k, by omega⟩
    rw [hj]
    have := hinv j
    have := w3R_nonneg hm hmN hθ hθ4 (k + j)
    linarith

end R

/-! ## Level sizes -/

theorem alptjCard_pos {m ℓ : ℕ} (hℓ : 2 ^ ℓ ≤ m) {k : ℕ} (hk : k ≤ ℓ) : 1 ≤ alptjCard m ℓ k := by
  unfold alptjCard
  split_ifs with h0
  · exact (Nat.one_le_div_iff (by positivity)).mpr hℓ
  · have h2k : 2 ^ k ≤ m := (Nat.pow_le_pow_right two_pos hk).trans hℓ
    have h1 : 1 ≤ m / 2 ^ k := (Nat.one_le_div_iff (by positivity)).mpr h2k
    -- m / 2^(k-1) ≥ 2 (m / 2^k)
    have h2 : 2 * (m / 2 ^ k) ≤ m / 2 ^ (k - 1) := by
      rw [Nat.le_div_iff_mul_le (by positivity)]
      have : 2 ^ k = 2 ^ (k - 1) * 2 := by rw [← pow_succ]; congr 1; omega
      calc 2 * (m / 2 ^ k) * 2 ^ (k - 1) = m / 2 ^ k * 2 ^ k := by rw [this]; ring
        _ ≤ m := Nat.div_mul_le_self _ _
    omega

theorem alptjCard_le_real {m ℓ k : ℕ} (hk0 : k ≠ 0) :
    (alptjCard m ℓ k : ℝ) ≤ 2 * m / 2 ^ k := by
  unfold alptjCard
  rw [if_neg hk0]
  have h1 : ((m / 2 ^ (k - 1) - m / 2 ^ k : ℕ) : ℝ) ≤ ((m / 2 ^ (k - 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_le _ _
  refine h1.trans ((Nat.cast_div_le).trans (le_of_eq ?_))
  have : (2 : ℝ) ^ k = 2 ^ (k - 1) * 2 := by rw [← pow_succ]; congr 1; omega
  push_cast
  rw [this]; field_simp

theorem alptjCard_zero_le_real {m ℓ : ℕ} : (alptjCard m ℓ 0 : ℝ) ≤ m / 2 ^ ℓ := by
  unfold alptjCard; rw [if_pos rfl]
  refine (Nat.cast_div_le).trans (le_of_eq ?_); push_cast; rfl

theorem alptjCard_le {m ℓ k : ℕ} : alptjCard m ℓ k ≤ m := by
  unfold alptjCard; split_ifs
  · exact Nat.div_le_self _ _
  · exact (Nat.sub_le _ _).trans (Nat.div_le_self _ _)

theorem sum_alptjCard (m ℓ : ℕ) : ∑ k : Fin (ℓ + 1), alptjCard m ℓ k = m := by
  rw [Fin.sum_univ_succ]
  simp only [alptjCard, Fin.val_zero, if_pos, Fin.val_succ, Nat.succ_ne_zero, if_false,
    Nat.add_sub_cancel]
  have : ∀ j, ∑ i : Fin j, (m / 2 ^ (i.val) - m / 2 ^ (i.val + 1)) = m - m / 2 ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      have h1 : m / 2 ^ (j + 1) ≤ m / 2 ^ j := Nat.div_le_div_left (Nat.pow_le_pow_right two_pos (by omega)) (by positivity)
      have h2 : m / 2 ^ j ≤ m := Nat.div_le_self _ _
      omega
  rw [this]
  have : m / 2 ^ ℓ ≤ m := Nat.div_le_self _ _
  omega

end EllipsoidFitting.TighterWindow
