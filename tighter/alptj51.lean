import tighter.alptj_defs

/-!
# ALPTJ Theorem 5.1 (`ALPTJ51`) and the bounded-rate form of Theorem 3.3 derived from it

* `ALPTJ51`: ALPTJ arXiv:0904.4723, Theorem 5.1, inequality (5.1), r = 1 (q = 1, s = 0), in the
  weaker per-`c` form: for every `c ≥ 0`,
  `P(maxᵢ|Xᵢ| ≤ c ∧ B_m² > max{B², cB, 24θc²}) ≤ (1 + 3 log m) exp(-2K√m log(2N/(θm)))`,
  `B = C₀ψK√m log(2N/(θm))`. The paper's event uses `C_m = maxᵢ|Xᵢ| ≤ c` and is monotone in `c`,
  so the paper implies this form.
* `ALPTJ33Bounded R C c`: the conclusion of `ALPTJ33` restricted to rates
  `ρ = √(m/n) log(eN/(m√(m/n))) ≤ R`.
* `alptj33Bounded_of_51 : ALPTJ51 → ∀ R ≥ 0, ∃ C c > 0, ALPTJ33Bounded R C c`. Take `θ = min(ρ, 1/8)`.
  Then `√(m/n) log(2N/(θm)) ≤ 3ρ`, `θ ≤ ρ` and `log(2N/(θm)) ≥ L/8`.
-/

open MeasureTheory ProbabilityTheory Real

namespace EllipsoidFitting.TighterWindow

/-- **ALPTJ, arXiv:0904.4723, Theorem 5.1, (5.1), r = 1.** -/
def ALPTJ51 : Prop :=
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (n N m : ℕ) (ν : Fin N → Measure (Fin n → ℝ))
    [∀ i, IsProbabilityMeasure (ν i)] (ψ θ K : ℝ), 1 ≤ m → m ≤ N → 0 < θ → θ < 1 / 4 → 1 ≤ K →
    (∀ i (y : Fin n → ℝ), ∑ k, y k ^ 2 = 1 → Psi1Le (ν i) (fun x => ∑ k, x k * y k) ψ) →
    ∀ c : ℝ, 0 ≤ c →
      Measure.pi ν {X | (∀ i, Real.sqrt (∑ k, X i k ^ 2) ≤ c) ∧
        ¬ BmLe X m (Real.sqrt (max ((C₀ * ψ * K * Real.sqrt m * Real.log (2 * N / (θ * m))) ^ 2)
          (max (c * (C₀ * ψ * K * Real.sqrt m * Real.log (2 * N / (θ * m)))) (24 * θ * c ^ 2))))} ≤
      ENNReal.ofReal ((1 + 3 * Real.log m) *
        Real.exp (-(2 * K * Real.sqrt m * Real.log (2 * N / (θ * m)))))

/-- The conclusion of `ALPTJ33` restricted to rates `≤ R`. -/
def ALPTJ33Bounded (R C c : ℝ) : Prop :=
  ∀ (n N m : ℕ) (ν : Fin N → Measure (Fin n → ℝ)) [∀ i, IsProbabilityMeasure (ν i)]
    (ψ θ K K' : ℝ), 1 ≤ m → m ≤ N → m ≤ n → 0 < θ → θ < 1 → 1 ≤ K → 1 ≤ K' →
    Real.sqrt ((m : ℝ) / n) * alptjLog n N m ≤ R →
    (∀ i (y : Fin n → ℝ), ∑ k, y k ^ 2 = 1 → Psi1Le (ν i) (fun x => ∑ k, x k * y k) ψ) →
    Measure.pi ν {X | ¬ RIPLe X m
        (C * (ψ * K + K') ^ 2 * (Real.sqrt ((m : ℝ) / n) * alptjLog n N m) + θ)} ≤
      ENNReal.ofReal (C * Real.exp (-(c * K * Real.sqrt m * alptjLog n N m))) +
      Measure.pi ν {X | ∃ i, K' * Real.sqrt n ≤ Real.sqrt (∑ k, X i k ^ 2)} +
      Measure.pi ν {X | ∃ i, θ ≤ |(∑ k, X i k ^ 2) / n - 1|}

/-! ## Deterministic bridge: `B_m` plus norm concentration gives RIP -/

theorem rip_of_bm {n N m : ℕ} (hn : 0 < n) {X : Fin N → Fin n → ℝ} {b θ : ℝ}
    (hB : BmLe X m b) (hθ : ∀ i, |(∑ k, X i k ^ 2) / n - 1| ≤ θ) :
    RIPLe X m (b ^ 2 / n + θ) := by
  intro z hz
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set s := ∑ i, z i ^ 2
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases eq_or_lt_of_le hs0 with h0 | hpos
  · have hz0 : ∀ i, z i = 0 := fun i =>
      pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp h0.symm i (Finset.mem_univ i))
    simp [hz0, ← h0]
  set r := Real.sqrt s
  have hr : 0 < r := Real.sqrt_pos.mpr hpos
  have hr2 : r ^ 2 = s := Real.sq_sqrt hs0
  set z' : Fin N → ℝ := fun i => z i / r
  have hz' : ∑ i, z' i ^ 2 = 1 := by
    simp only [z', div_pow, ← Finset.sum_div, hr2]; exact div_self hpos.ne'
  have hsupp : (Finset.univ.filter fun i => z' i ≠ 0) = Finset.univ.filter fun i => z i ≠ 0 := by
    ext i; simp [z', hr.ne']
  have hb := hB z' (hsupp ▸ hz) hz'
  have e1 : ∑ k, (∑ i, z i * X i k) ^ 2 = s * ∑ k, (∑ i, z' i * X i k) ^ 2 := by
    rw [Finset.mul_sum, ← hr2]; apply Finset.sum_congr rfl; intro k _
    rw [show ∑ i, z i * X i k = r * ∑ i, z' i * X i k by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by simp only [z']; field_simp]
    ring
  have e2 : ∑ i, z i ^ 2 * ∑ k, X i k ^ 2 = s * ∑ i, z' i ^ 2 * ∑ k, X i k ^ 2 := by
    rw [Finset.mul_sum, ← hr2]; apply Finset.sum_congr rfl; intro i _
    simp only [z']; field_simp
  have hA : |∑ k, (∑ i, z i * X i k) ^ 2 - ∑ i, z i ^ 2 * ∑ k, X i k ^ 2| ≤ b ^ 2 * s := by
    rw [e1, e2, ← mul_sub, abs_mul, abs_of_nonneg hs0, mul_comm]
    exact mul_le_mul_of_nonneg_right hb hs0
  have hC : |∑ i, z i ^ 2 * ∑ k, X i k ^ 2 - n * s| ≤ θ * n * s := by
    rw [show ∑ i, z i ^ 2 * ∑ k, X i k ^ 2 - n * s =
      ∑ i, z i ^ 2 * n * ((∑ k, X i k ^ 2) / n - 1) by
        simp only [s, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by field_simp; rw [mul_sub, Finset.mul_sum]]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |z i ^ 2 * n * ((∑ k, X i k ^ 2) / n - 1)| ≤ ∑ i, z i ^ 2 * n * θ :=
          Finset.sum_le_sum fun i _ => by
            rw [abs_mul, abs_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left (hθ i) (by positivity)
      _ = θ * n * s := by simp only [s, Finset.sum_mul, Finset.mul_sum]
                          exact Finset.sum_congr rfl fun i _ => by ring
  rw [show (b ^ 2 / n + θ) * s = (b ^ 2 * s + θ * n * s) / n by field_simp]
  rw [show (∑ k, (∑ i, z i * X i k) ^ 2) / n - s =
    ((∑ k, (∑ i, z i * X i k) ^ 2 - ∑ i, z i ^ 2 * ∑ k, X i k ^ 2) +
      (∑ i, z i ^ 2 * ∑ k, X i k ^ 2 - n * s)) / n by field_simp; ring]
  rw [abs_div, abs_of_pos hn', div_le_div_iff_of_pos_right hn']
  exact (abs_add_le _ _).trans (add_le_add hA hC)

end EllipsoidFitting.TighterWindow
