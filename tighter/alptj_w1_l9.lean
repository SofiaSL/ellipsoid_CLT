import tighter.alptj_w3_defs
import tighter.alptj51_consumers

/-!
# ALPTJ plan L9: (5.2) at the optimal level `ℓ` ⇒ (5.1) (worker W1)

`alptj51c_of_alptj52 : ALPTJ52 → ALPTJ51c` with `C₀ = 41472`.

With `Λ = log(12eN/(θm))` and `L = log(2N/(θm))`:
* `alptjR_eq`: `R_k = (m/2^k)(Λ + k log 4)`;
* `Λ ≥ 4`, `L ≤ Λ ≤ 3L`;
* `sum_term_le`: `∑_{k=1}^ℓ √(2^{k+1}/m) R_k ≤ 10 √m Λ` (geometric series in `r = √(1/2)`);
* `exists_level`: some `ℓ` with `2^ℓ ≤ m` and `√m Λ ≤ R_ℓ ≤ 4 √m Λ` (the largest admissible `ℓ`);
* hence `6γ ≤ C₀ ψ K √m L`, `R_ℓ ≥ √m L`, `1 + 2ℓ ≤ 1 + 3 log m`; the event of (5.1) is contained
  in that of (5.2) because `BmLe` is monotone. Centering is not used.
-/

open MeasureTheory ProbabilityTheory Real Finset

namespace EllipsoidFitting.TighterWindow

section scalar

variable {m N : ℕ} {θ : ℝ}

/-- `Λ = log(12 e N/(θ m))`. -/
noncomputable def alptjLam (m N : ℕ) (θ : ℝ) : ℝ := Real.log (12 * Real.exp 1 * N / (θ * m))

theorem alptj_ratio_ge (hm : 1 ≤ m) (hmN : m ≤ N) (hθ : 0 < θ) (hθ' : θ < 1 / 4) :
    4 ≤ (N : ℝ) / (θ * m) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hN : (m : ℝ) ≤ N := by exact_mod_cast hmN
  rw [le_div_iff₀ (by positivity)]
  nlinarith

theorem alptjR_eq (hm : 1 ≤ m) (hmN : m ≤ N) (hθ : 0 < θ) (k : ℕ) :
    alptjR m N θ k = (m : ℝ) / 2 ^ k * (alptjLam m N θ + k * Real.log 4) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hN : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le hm hmN)
  unfold alptjR alptjLam
  congr 1
  rw [show 12 * Real.exp 1 * N * 4 ^ k / (θ * m) = 12 * Real.exp 1 * N / (θ * m) * 4 ^ k by ring,
    Real.log_mul (by positivity) (by positivity), Real.log_pow]

theorem alptjLam_ge (hm : 1 ≤ m) (hmN : m ≤ N) (hθ : 0 < θ) (hθ' : θ < 1 / 4) :
    4 ≤ alptjLam m N θ := by
  have h4 := alptj_ratio_ge hm hmN hθ hθ'
  unfold alptjLam
  have hpos : 0 < 12 * Real.exp 1 * N / (θ * m) := by
    have : (0 : ℝ) < N / (θ * m) := by linarith
    rw [mul_div_assoc]; positivity
  rw [Real.le_log_iff_exp_le hpos]
  have he := Real.exp_one_lt_d9
  have he0 := Real.exp_pos 1
  have e4 : Real.exp 4 = Real.exp 1 * Real.exp 1 ^ 3 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  rw [e4, mul_div_assoc]
  have h3 : Real.exp 1 ^ 3 ≤ 48 := by
    have : Real.exp 1 ^ 3 ≤ 2.7182818286 ^ 3 := pow_le_pow_left₀ he0.le he.le 3
    linarith [show (2.7182818286 : ℝ) ^ 3 ≤ 48 by norm_num]
  nlinarith

/-- `L = log(2N/(θm))`. -/
theorem alptjL_le_lam (hm : 1 ≤ m) (hmN : m ≤ N) (hθ : 0 < θ) (hθ' : θ < 1 / 4) :
    Real.log (2 * N / (θ * m)) ≤ alptjLam m N θ := by
  have h4 := alptj_ratio_ge hm hmN hθ hθ'
  unfold alptjLam
  apply Real.log_le_log (by rw [mul_div_assoc]; positivity)
  rw [mul_div_assoc, mul_div_assoc]
  have : (2 : ℝ) ≤ 12 * Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  nlinarith

theorem alptjL_nonneg (hm : 1 ≤ m) (hmN : m ≤ N) (hθ : 0 < θ) (hθ' : θ < 1 / 4) :
    0 ≤ Real.log (2 * N / (θ * m)) := by
  have h4 := alptj_ratio_ge hm hmN hθ hθ'
  apply Real.log_nonneg; rw [mul_div_assoc]; linarith

theorem alptjLam_le_three_L (hm : 1 ≤ m) (hmN : m ≤ N) (hθ : 0 < θ) (hθ' : θ < 1 / 4) :
    alptjLam m N θ ≤ 3 * Real.log (2 * N / (θ * m)) := by
  have h4 := alptj_ratio_ge hm hmN hθ hθ'
  set X := 2 * (N : ℝ) / (θ * m)
  have hX : 8 ≤ X := by simp only [X, mul_div_assoc]; linarith
  have e : 12 * Real.exp 1 * N / (θ * m) = 6 * Real.exp 1 * X := by
    simp only [X]; ring
  unfold alptjLam
  rw [e, show (3 : ℝ) * Real.log X = ((3 : ℕ) : ℝ) * Real.log X by norm_num, ← Real.log_pow]
  apply Real.log_le_log (by positivity)
  have he := Real.exp_one_lt_d9
  have hX2 : 6 * Real.exp 1 ≤ X ^ 2 := by nlinarith
  have hX0 : 0 ≤ X := by linarith
  calc 6 * Real.exp 1 * X ≤ X ^ 2 * X := mul_le_mul_of_nonneg_right hX2 hX0
    _ = X ^ 3 := by ring

theorem sqrt_term_eq (m k : ℕ) (hm : 1 ≤ m) :
    Real.sqrt ((2 : ℝ) ^ (k + 1) / m) * ((m : ℝ) / 2 ^ k) =
      Real.sqrt (2 * m) * Real.sqrt (1 / 2) ^ k := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hb : (0 : ℝ) ≤ (m : ℝ) / 2 ^ k := by positivity
  have h1 : Real.sqrt ((2 : ℝ) ^ (k + 1) / m) * ((m : ℝ) / 2 ^ k) =
      Real.sqrt ((2 : ℝ) ^ (k + 1) / m * ((m : ℝ) / 2 ^ k) ^ 2) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hb]
  have h2 : (2 : ℝ) ^ (k + 1) / m * ((m : ℝ) / 2 ^ k) ^ 2 = 2 * m * (1 / 2) ^ k := by
    rw [one_div_pow]; field_simp; ring
  have h3 : Real.sqrt ((1 / 2 : ℝ) ^ k) = Real.sqrt (1 / 2) ^ k := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), ← pow_mul, mul_comm, pow_mul,
      Real.sq_sqrt (by norm_num)]
  rw [h1, h2, Real.sqrt_mul (by positivity), h3]

/-- `∑_{k=1}^ℓ √(2^{k+1}/m) R_k ≤ 10 √m Λ`. -/
theorem sum_term_le {m N : ℕ} {θ : ℝ} (hm : 1 ≤ m) (hmN : m ≤ N) (hθ : 0 < θ) (hθ' : θ < 1 / 4)
    (ℓ : ℕ) :
    ∑ k ∈ Finset.Icc 1 ℓ, Real.sqrt ((2 : ℝ) ^ (k + 1) / m) * alptjR m N θ k ≤
      10 * Real.sqrt m * alptjLam m N θ := by
  set Λ := alptjLam m N θ
  have hΛ := alptjLam_ge hm hmN hθ hθ'
  set r := Real.sqrt (1 / 2 : ℝ)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hrlo : 0.7 ≤ r := by nlinarith
  have hrhi : r ≤ 0.71 := by nlinarith
  have hr1 : r < 1 := by linarith
  have hl4 : Real.log 4 ≤ 1.3863 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    have := Real.log_two_lt_d9; push_cast; linarith
  have hl40 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have e : ∀ k ∈ Finset.Icc 1 ℓ, Real.sqrt ((2 : ℝ) ^ (k + 1) / m) * alptjR m N θ k =
      Real.sqrt (2 * m) * (r ^ k * (Λ + k * Real.log 4)) := fun k _ => by
    rw [alptjR_eq hm hmN hθ, ← mul_assoc, sqrt_term_eq m k hm, mul_assoc]
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
  have hnorm : ‖r‖ < 1 := by rw [Real.norm_of_nonneg hr0]; exact hr1
  have hS : HasSum (fun k : ℕ => r ^ k * (Λ + k * Real.log 4))
      (Λ * (1 - r)⁻¹ + Real.log 4 * (r / (1 - r) ^ 2)) := by
    have h1 := (hasSum_geometric_of_lt_one hr0 hr1).mul_left Λ
    have h2 := (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).mul_left (Real.log 4)
    convert h1.add h2 using 1
    funext k; ring
  have hsum := sum_le_hasSum (Finset.Icc 1 ℓ) (fun k _ => by positivity) hS
  have hb1 : (1 - r)⁻¹ ≤ 3.45 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hb2 : r / (1 - r) ^ 2 ≤ 8.45 := by
    rw [div_le_iff₀ (by nlinarith)]; nlinarith
  have hB : Λ * (1 - r)⁻¹ + Real.log 4 * (r / (1 - r) ^ 2) ≤ 6.4 * Λ := by
    have hΛ0 : 0 ≤ Λ := by linarith
    have : Real.log 4 * (r / (1 - r) ^ 2) ≤ 1.3863 * 8.45 :=
      mul_le_mul hl4 hb2 (by positivity) (by norm_num)
    nlinarith
  have hs2 : Real.sqrt (2 * m) ≤ 1.4143 * Real.sqrt m := by
    rw [Real.sqrt_mul (by norm_num)]
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hsm : 0 ≤ Real.sqrt m := Real.sqrt_nonneg _
  calc Real.sqrt (2 * m) * ∑ k ∈ Finset.Icc 1 ℓ, r ^ k * (Λ + k * Real.log 4)
      ≤ Real.sqrt (2 * m) * (6.4 * Λ) :=
        mul_le_mul_of_nonneg_left (hsum.trans hB) (Real.sqrt_nonneg _)
    _ ≤ 1.4143 * Real.sqrt m * (6.4 * Λ) :=
        mul_le_mul_of_nonneg_right hs2 (by linarith)
    _ ≤ 10 * Real.sqrt m * Λ := by nlinarith

/-- **Choice of the level `ℓ`**: the largest `ℓ ≤ log₂ m` with `R_ℓ ≥ √m Λ`. -/
theorem exists_level {m N : ℕ} {θ : ℝ} (hm : 1 ≤ m) (hmN : m ≤ N) (hθ : 0 < θ)
    (hθ' : θ < 1 / 4) :
    ∃ ℓ : ℕ, 2 ^ ℓ ≤ m ∧ Real.sqrt m * alptjLam m N θ ≤ alptjR m N θ ℓ ∧
      alptjR m N θ ℓ ≤ 4 * Real.sqrt m * alptjLam m N θ := by
  classical
  set Λ := alptjLam m N θ
  have hΛ := alptjLam_ge hm hmN hθ hθ'
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hsm1 : 1 ≤ Real.sqrt m := by rw [Real.one_le_sqrt]; exact hm'
  have hsmm : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt (by linarith)
  have hl40 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  let P : ℕ → Prop := fun ℓ => 2 ^ ℓ ≤ m ∧ Real.sqrt m * Λ ≤ alptjR m N θ ℓ
  have hP0 : P 0 := by
    refine ⟨by simpa using hm, ?_⟩
    rw [alptjR_eq hm hmN hθ]
    simp only [pow_zero, div_one, Nat.cast_zero, zero_mul, add_zero]
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    nlinarith
  set b := Nat.log 2 m
  set ℓ := Nat.findGreatest P b
  have hPℓ : P ℓ := Nat.findGreatest_spec (P := P) (Nat.zero_le b) hP0
  have hle : ℓ ≤ b := Nat.findGreatest_le b
  refine ⟨ℓ, hPℓ.1, hPℓ.2, ?_⟩
  rcases lt_or_eq_of_le hle with hlt | heq
  · have hnot : ¬ P (ℓ + 1) := Nat.findGreatest_is_greatest (Nat.lt_succ_self ℓ) hlt
    have hpow : 2 ^ (ℓ + 1) ≤ m :=
      (Nat.pow_le_pow_right two_pos hlt).trans (Nat.pow_log_le_self 2 (by omega))
    have hR1 : alptjR m N θ (ℓ + 1) < Real.sqrt m * Λ := by
      by_contra h; exact hnot ⟨hpow, not_lt.mp h⟩
    have h2 : alptjR m N θ ℓ ≤ 2 * alptjR m N θ (ℓ + 1) := by
      rw [alptjR_eq hm hmN hθ, alptjR_eq hm hmN hθ, pow_succ]
      have : (0 : ℝ) ≤ (m : ℝ) / 2 ^ ℓ := by positivity
      have e : 2 * ((m : ℝ) / (2 ^ ℓ * 2) * (Λ + ((ℓ + 1 : ℕ) : ℝ) * Real.log 4)) =
          (m : ℝ) / 2 ^ ℓ * (Λ + ((ℓ : ℝ) + 1) * Real.log 4) := by
        push_cast; field_simp
      rw [e]
      apply mul_le_mul_of_nonneg_left _ this
      nlinarith
    nlinarith
  · have hlt : m < 2 ^ (ℓ + 1) := by rw [heq]; exact Nat.lt_pow_succ_log_self (by norm_num) m
    have hpowℓ : 2 ^ ℓ ≤ m := hPℓ.1
    have hlt' : (m : ℝ) < 2 * 2 ^ ℓ := by
      have : ((m : ℕ) : ℝ) < ((2 ^ (ℓ + 1) : ℕ) : ℝ) := by exact_mod_cast hlt
      push_cast at this; rw [pow_succ] at this; linarith
    have hq : (m : ℝ) / 2 ^ ℓ ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have hlog : (ℓ : ℝ) * Real.log 4 ≤ 4 * Real.sqrt m := by
      have h1 : (ℓ : ℝ) * Real.log 4 = 2 * Real.log ((2 : ℝ) ^ ℓ) := by
        rw [Real.log_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
      have h2 : Real.log ((2 : ℝ) ^ ℓ) ≤ Real.log m :=
        Real.log_le_log (by positivity) (by exact_mod_cast hpowℓ)
      have h3 : Real.log m = 2 * Real.log (Real.sqrt m) := by
        rw [Real.log_sqrt (by linarith)]; ring
      have h4 : Real.log (Real.sqrt m) ≤ Real.sqrt m - 1 :=
        Real.log_le_sub_one_of_pos (by linarith)
      linarith
    rw [alptjR_eq hm hmN hθ]
    have hA : 0 ≤ Λ + (ℓ : ℝ) * Real.log 4 := by positivity
    calc (m : ℝ) / 2 ^ ℓ * (Λ + ℓ * Real.log 4) ≤ 2 * (Λ + ℓ * Real.log 4) :=
          mul_le_mul_of_nonneg_right hq hA
      _ ≤ 4 * Real.sqrt m * Λ := by nlinarith

end scalar

theorem bmLe_mono {n N m : ℕ} {X : Fin N → Fin n → ℝ} {b b' : ℝ} (h : BmLe X m b)
    (hb : b ^ 2 ≤ b' ^ 2) : BmLe X m b' :=
  fun z hz hz1 => (h z hz hz1).trans hb

theorem alptjR_nonneg {m N : ℕ} {θ : ℝ} (hm : 1 ≤ m) (hmN : m ≤ N) (hθ : 0 < θ)
    (hθ' : θ < 1 / 4) (k : ℕ) : 0 ≤ alptjR m N θ k := by
  rw [alptjR_eq hm hmN hθ]
  have := alptjLam_ge hm hmN hθ hθ'
  have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  positivity

/-- **L9: (5.2) at the optimal level ⇒ (5.1)**, with `C₀ = 41472`. -/
theorem alptj51c_of_alptj52 (h : ALPTJ52) : ALPTJ51c := by
  refine ⟨41472, by norm_num, fun n N m ν _ ψ θ K hm hmN hθ hθ' hK _hcent hψ c hc => ?_⟩
  obtain ⟨ℓ, hpow, hRlo, hRhi⟩ := exists_level hm hmN hθ hθ'
  have h52 := h n N m ℓ ν ψ θ K hm hmN hpow hθ hθ' hK hψ c hc
  set L := Real.log (2 * N / (θ * m))
  set Λ := alptjLam m N θ
  set γ := alptjGamma m N ψ θ K ℓ
  set B := 41472 * ψ * K * Real.sqrt m * L
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have : {X : Fin N → Fin 0 → ℝ | (∀ i, Real.sqrt (∑ k, X i k ^ 2) ≤ c) ∧
        ¬ BmLe X m (Real.sqrt (max (B ^ 2) (max (c * B) (24 * θ * c ^ 2))))} = ∅ := by
      ext X
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_not]
      intro _ z _ _
      simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, Finset.sum_const_zero,
        sub_zero, abs_zero]
      exact sq_nonneg _
    rw [this, measure_empty]; exact bot_le
  have hN : 0 < N := lt_of_lt_of_le hm hmN
  have hψ0 : 0 < ψ := (hψ ⟨0, hN⟩ (Pi.single ⟨0, hn⟩ 1) (by simp [Pi.single_apply])).1
  have hK0 : (0 : ℝ) < K := by linarith
  have hΛ := alptjLam_ge hm hmN hθ hθ'
  have hLΛ := alptjL_le_lam hm hmN hθ hθ'
  have hΛL := alptjLam_le_three_L hm hmN hθ hθ'
  have hL0 := alptjL_nonneg hm hmN hθ hθ'
  have hsm : 0 ≤ Real.sqrt m := Real.sqrt_nonneg _
  have hS := sum_term_le hm hmN hθ hθ' ℓ
  have hS0 : 0 ≤ ∑ k ∈ Finset.Icc 1 ℓ, Real.sqrt ((2 : ℝ) ^ (k + 1) / m) * alptjR m N θ k :=
    Finset.sum_nonneg fun k _ =>
      mul_nonneg (Real.sqrt_nonneg _) (alptjR_nonneg hm hmN hθ hθ' k)
  have hR0 : 0 ≤ alptjR m N θ ℓ := alptjR_nonneg hm hmN hθ hθ' ℓ
  have hγ0 : 0 ≤ γ := by
    simp only [γ, alptjGamma]; positivity
  have hγB : 6 * γ ≤ B := by
    have hin : alptjR m N θ ℓ + 2 * ∑ k ∈ Finset.Icc 1 ℓ,
        Real.sqrt ((2 : ℝ) ^ (k + 1) / m) * alptjR m N θ k ≤ 72 * (Real.sqrt m * L) := by
      have : Real.sqrt m * Λ ≤ 3 * (Real.sqrt m * L) := by nlinarith
      nlinarith
    have hpk : 0 ≤ 96 * ψ * K := by positivity
    calc 6 * γ = 6 * (96 * ψ * K) * (alptjR m N θ ℓ + 2 * ∑ k ∈ Finset.Icc 1 ℓ,
          Real.sqrt ((2 : ℝ) ^ (k + 1) / m) * alptjR m N θ k) := by simp only [γ, alptjGamma]; ring
      _ ≤ 6 * (96 * ψ * K) * (72 * (Real.sqrt m * L)) := by gcongr
      _ = B := by simp only [B]; ring
  -- the event of (5.1) is contained in that of (5.2)
  have hsub : {X : Fin N → Fin n → ℝ | (∀ i, Real.sqrt (∑ k, X i k ^ 2) ≤ c) ∧
      ¬ BmLe X m (Real.sqrt (max (B ^ 2) (max (c * B) (24 * θ * c ^ 2))))} ⊆
      {X | (∀ i, Real.sqrt (∑ k, X i k ^ 2) ≤ c) ∧
        ¬ BmLe X m (Real.sqrt (max ((6 * γ) ^ 2) (max (c * (6 * γ)) (24 * θ * c ^ 2))))} := by
    intro X ⟨h1, h2⟩
    refine ⟨h1, fun h3 => h2 (bmLe_mono h3 ?_)⟩
    have hM0 : 0 ≤ max ((6 * γ) ^ 2) (max (c * (6 * γ)) (24 * θ * c ^ 2)) :=
      le_max_of_le_left (sq_nonneg _)
    have hM0' : 0 ≤ max (B ^ 2) (max (c * B) (24 * θ * c ^ 2)) :=
      le_max_of_le_left (sq_nonneg _)
    rw [Real.sq_sqrt hM0, Real.sq_sqrt hM0']
    apply max_le_max (pow_le_pow_left₀ (by positivity) hγB 2)
    exact max_le_max (mul_le_mul_of_nonneg_left hγB hc) le_rfl
  refine (measure_mono hsub).trans (h52.trans (ENNReal.ofReal_le_ofReal ?_))
  have hl : 2 * (ℓ : ℝ) ≤ 3 * Real.log m := by
    have h1 : (ℓ : ℝ) * Real.log 2 ≤ Real.log m := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) (by exact_mod_cast hpow)
    have h2 := Real.log_two_gt_d9
    have : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
    nlinarith
  have he : Real.exp (-(2 * K * alptjR m N θ ℓ)) ≤ Real.exp (-(2 * K * Real.sqrt m * L)) := by
    apply Real.exp_le_exp.mpr
    have : Real.sqrt m * L ≤ alptjR m N θ ℓ := le_trans (by nlinarith) hRlo
    nlinarith
  apply mul_le_mul (by linarith) he (Real.exp_pos _).le
  have : 0 ≤ (ℓ : ℝ) := Nat.cast_nonneg _
  linarith


end EllipsoidFitting.TighterWindow
