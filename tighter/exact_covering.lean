import Mathlib
import tighter.exact_covering_opnorm

/-!
# KS Lemma 3.10: covering the nuclear ball by `‖·‖_{1,2}`-balls (worker A13)

Unconditional proof of A03's named hypothesis `LtNuclearCovering`
(`tighter/exact_lighttail_block.lean`), by the iterated dual-Sudakov route (A12 / A03):

* the covering is by operator-norm balls (every column norm is at most `‖·‖_op`);
* `‖X‖_F² ≤ ‖X‖_* ‖X‖_op` turns an op-cell of radius `r²/(8R)` of the nuclear ball `R·B_*`
  into a Frobenius ball of half the radius; each halving costs `log N ≤ 128 M² R²/r² + log 2`
  by dual Sudakov (Gaussian shift inequality + packing), with `M = Mop p q` the Gaussian
  op-norm median bound;
* a final dual-Sudakov step reaches op-scale `γ`.

Main results:

* `ltNuclearCovering_of_le_pow`: if `R ≤ γ 4^k` then
  `LtNuclearCovering p q R γ ⌊2^(k+1) exp((2 + 128/3) Mop² R/γ)⌋₊`;
* `ltNuclearCovering_ratio`: for `ρ ≥ 1`,
  `LtNuclearCovering p q (γ ρ) γ ⌊exp(3300 (p+q) ρ)⌋₊` (no dependence on `γ`).
-/

namespace EllipsoidFitting.TighterWindow

open MeasureTheory Real Matrix

variable {p q : ℕ}

theorem rectNucLe_neg_A13 {B : Matrix (Fin p) (Fin q) ℝ} {s : ℝ} (h : RectNucLe B s) :
    RectNucLe (-B) s := by
  intro Δ hΔ
  have hΔ' : RectOpLe (-Δ) := fun x => by simpa [Matrix.neg_mulVec] using hΔ x
  have := h (-Δ) hΔ'
  simpa [Matrix.mul_neg, Matrix.neg_mul, Matrix.trace_neg] using this

theorem rectNucLe_add_A13 {A B : Matrix (Fin p) (Fin q) ℝ} {s r : ℝ} (hA : RectNucLe A s)
    (hB : RectNucLe B r) : RectNucLe (A + B) (s + r) := by
  intro Δ hΔ
  rw [Matrix.mul_add, Matrix.trace_add]
  exact add_le_add (hA Δ hΔ) (hB Δ hΔ)

/-- **KS Lemma 3.10 (explicit two-parameter form).** -/
theorem ltNuclearCovering_of_le_pow (p q : ℕ) {R γ : ℝ} (hR : 0 < R) (hγ : 0 < γ) (k : ℕ)
    (hk : R ≤ γ * 4 ^ k) :
    LtNuclearCovering p q R γ ⌊2 ^ (k + 1) * exp ((2 + 128 / 3) * Mop p q ^ 2 * R / γ)⌋₊ := by
  set K : Set (Fin p → Fin q → ℝ) := {X | RectNucLe (Matrix.of X) R}
  have hK : ∀ x ∈ K, ∀ y ∈ K, msq (x - y) ≤ 2 * R * opN (x - y) := by
    intro x hx y hy
    have h := rectNucLe_add_A13 (show RectNucLe (Matrix.of x) R from hx)
      (rectNucLe_neg_A13 (show RectNucLe (Matrix.of y) R from hy))
    have e : Matrix.of x + -Matrix.of y = Matrix.of (x - y) := by
      ext a j; simp [sub_eq_add_neg]
    rw [e] at h
    have := msq_le_of_rectNucLe h
    linarith
  have hK0 : ∀ x ∈ K, msq x ≤ R ^ 2 := by
    intro x hx
    have h1 := msq_le_of_rectNucLe (show RectNucLe (Matrix.of x) R from hx)
    have h2 : opN x ≤ Real.sqrt (msq x) := by
      refine opN_le x fun u w hu hw => ?_
      rw [cbil_eq_mdot]
      have h3 := mdot_sq_le (rk1 u w) x
      rw [msq_rk1] at h3
      have h4 : sqSum u * sqSum w ≤ 1 := by
        nlinarith [sqSum_nonneg u, sqSum_nonneg w]
      have h5 : mdot (rk1 u w) x ^ 2 ≤ msq x := by
        nlinarith [msq_nonneg x]
      calc mdot (rk1 u w) x ≤ |mdot (rk1 u w) x| := le_abs_self _
        _ = Real.sqrt (mdot (rk1 u w) x ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt (msq x) := Real.sqrt_le_sqrt h5
    set s := Real.sqrt (msq x)
    have hs : s ^ 2 = msq x := Real.sq_sqrt (msq_nonneg x)
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have h6 : s ^ 2 ≤ R * s := by
      rw [hs]; exact h1.trans (mul_le_mul_of_nonneg_left h2 hR.le)
    have h7 : s ≤ R := by
      rcases hs0.eq_or_lt with h0 | h0
      · rw [← h0]; exact hR.le
      · nlinarith
    rw [← hs]
    exact pow_le_pow_left₀ hs0 h7 2
  set r0 := Real.sqrt (R * γ)
  have hr0 : 0 < r0 := Real.sqrt_pos.mpr (by positivity)
  have hr0sq : r0 ^ 2 = R * γ := Real.sq_sqrt (by positivity)
  have hk' : R ≤ r0 * 2 ^ k := by
    have h4 : ((2 : ℝ) ^ k) ^ 2 = 4 ^ k := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have h1 : R ^ 2 ≤ (r0 * 2 ^ k) ^ 2 := by
      rw [mul_pow, hr0sq, h4]
      have := mul_le_mul_of_nonneg_left hk hR.le
      nlinarith
    exact (pow_le_pow_iff_left₀ hR.le (by positivity) two_ne_zero).mp h1
  obtain ⟨G, hG, hcov⟩ := cov_of_diam opN_isCovGauge (Mop_pos p q) hγ hR hr0 (opN_median p q) K
    hK hK0 k hk'
  have hexp : 2 * Mop p q ^ 2 * r0 ^ 2 / γ ^ 2 + 128 / 3 * Mop p q ^ 2 * R ^ 2 / r0 ^ 2 =
      (2 + 128 / 3) * Mop p q ^ 2 * R / γ := by
    rw [hr0sq]; field_simp
  rw [hexp] at hG
  refine ⟨G, Nat.le_floor hG, fun A hA => ?_⟩
  obtain ⟨Y, hY, hAY⟩ := hcov A hA
  refine ⟨Y, hY, fun j => ?_⟩
  have h1 := colSq_le_opN_sq (fun a b => A a b - Y a b) j
  exact h1.trans (pow_le_pow_left₀ (opN_nonneg _) hAY 2)

theorem LtNuclearCovering.mono {R γ : ℝ} {N N' : ℕ} (h : LtNuclearCovering p q R γ N)
    (hN : N ≤ N') : LtNuclearCovering p q R γ N' := by
  obtain ⟨net, hc, hn⟩ := h
  exact ⟨net, hc.trans hN, hn⟩

theorem Mop_sq_le (p q : ℕ) (hpq : 1 ≤ p + q) : Mop p q ^ 2 ≤ 72 * (p + q) := by
  rw [Mop_sq]
  have h9 : Real.log 9 ≤ 8 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 9 by norm_num); linarith
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hpq' : (1 : ℝ) ≤ p + q := by exact_mod_cast hpq
  have : ((p : ℝ) + q) * Real.log 9 ≤ (p + q) * 8 := by gcongr
  nlinarith

/-- **KS Lemma 3.10 (γ-free form).** For `ρ ≥ 1`, the nuclear ball of radius `γρ` has a
`‖·‖_{1,2}`-net at scale `γ` with at most `exp(3300 (p+q) ρ)` points. -/
theorem ltNuclearCovering_ratio (p q : ℕ) (hpq : 1 ≤ p + q) {γ ρ : ℝ} (hγ : 0 < γ)
    (hρ : 1 ≤ ρ) : LtNuclearCovering p q (γ * ρ) γ ⌊exp (3300 * (p + q) * ρ)⌋₊ := by
  classical
  have hex : ∃ k : ℕ, ρ ≤ 4 ^ k := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ρ (by norm_num : (1 : ℝ) < 4)
    exact ⟨n, hn.le⟩
  set k := Nat.find hex
  have hk : ρ ≤ 4 ^ k := Nat.find_spec hex
  have h2k : (2 : ℝ) ^ (k + 1) ≤ 4 * ρ := by
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · rw [h0]; norm_num; linarith
    · obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hlt : ¬ ρ ≤ 4 ^ k' := Nat.find_min hex (by omega)
      push_neg at hlt
      have hz : ((2 : ℝ) ^ (k + 1)) ^ 2 = 16 * 4 ^ k' := by
        rw [hk', ← pow_mul, show (k' + 1 + 1) * 2 = 2 * k' + 4 by ring, pow_add, pow_mul]
        norm_num; ring
      have h1 : ((2 : ℝ) ^ (k + 1)) ^ 2 ≤ (4 * ρ) ^ 2 := by
        rw [hz]; nlinarith
      exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp h1
  have hR : 0 < γ * ρ := by positivity
  have h := ltNuclearCovering_of_le_pow p q hR hγ k (by
    have := mul_le_mul_of_nonneg_left hk hγ.le; linarith)
  refine h.mono (Nat.floor_le_floor ?_)
  have hM := Mop_sq_le p q hpq
  have hpq' : (1 : ℝ) ≤ p + q := by exact_mod_cast hpq
  have e1 : (2 + 128 / 3) * Mop p q ^ 2 * (γ * ρ) / γ = (2 + 128 / 3) * Mop p q ^ 2 * ρ := by
    field_simp
  rw [e1]
  have h3 : (2 + 128 / 3) * Mop p q ^ 2 * ρ ≤ 3216 * (p + q) * ρ := by
    have : (2 + 128 / 3) * Mop p q ^ 2 ≤ 3216 * (p + q) := by nlinarith
    nlinarith
  have h4 : 4 * ρ ≤ exp (4 * ((p + q) * ρ)) := by
    have := Real.add_one_le_exp (4 * ((p + q) * ρ))
    nlinarith
  calc (2 : ℝ) ^ (k + 1) * exp ((2 + 128 / 3) * Mop p q ^ 2 * ρ)
      ≤ exp (4 * ((p + q) * ρ)) * exp (3216 * (p + q) * ρ) := by
        gcongr; exact h2k.trans h4
    _ = exp (3220 * (p + q) * ρ) := by rw [← exp_add]; ring_nf
    _ ≤ exp (3300 * (p + q) * ρ) := by
        gcongr
        nlinarith

end EllipsoidFitting.TighterWindow
