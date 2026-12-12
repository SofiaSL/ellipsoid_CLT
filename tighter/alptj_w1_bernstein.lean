import Mathlib
import tighter.alptj_w1_psi1

/-!
# Bernstein's inequality for centered `ψ₁` variables (ALPTJ Lemma 2.3, r = 1) (worker W1)

For independent **centered** `Yᵢ` with `‖Yᵢ‖_{ψ₁} ≤ ψ` (`Psi1Le`, `E exp(|Y|/ψ) ≤ 2`) and
coefficients with `∑ aᵢ² ≤ s₂`, `|aᵢ| ≤ s∞`:

  `P(|∑ aᵢ Yᵢ| ≥ t) ≤ 2 exp(−min(t²/(ψ² s₂), t/(ψ s∞)) / 64)`.

* `exp_le_one_add_add_sq_exp`: `eᵘ ≤ 1 + u + u² e^{|u|}`;
* `mgf_psi1_le`: centered `ψ₁` MGF bound `E e^{λY} ≤ e^{16 λ² ψ²}` for `|λ| ψ ≤ 1/2`;
* `chernoff_scalar`: the choice `λ = min(t/(32ψ²s₂), 1/(2ψs∞))`;
* `bernstein_psi1_upper`, `bernstein_psi1`: one- and two-sided tails under `Measure.pi μ`;
* `pi_cond_bernstein_linear`: the conditional version for `∑ᵢ aᵢ(X_E) ⟪Xᵢ, w(X_E)⟫` (coefficients
  vanishing on `E`), via `pi_le_of_frozen`.
-/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal

namespace EllipsoidFitting.TighterWindow

open EllipsoidFitting

/-- `eᵘ ≤ 1 + u + u² e^{|u|}` for all real `u`. -/
theorem exp_le_one_add_add_sq_exp (u : ℝ) : exp u ≤ 1 + u + u ^ 2 * exp |u| := by
  have h1 : 1 ≤ exp |u| := one_le_exp (abs_nonneg u)
  rcases le_or_gt |u| 1 with hu | hu
  · have := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hu)).2
    nlinarith [sq_nonneg u]
  · have hu2 : |u| ≤ u ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg u]
    rcases le_or_gt 0 u with h0 | h0
    · have : exp u ≤ exp |u| := exp_le_exp.mpr (le_abs_self u)
      rw [abs_of_nonneg h0] at hu hu2
      nlinarith [exp_pos |u|]
    · have : exp u ≤ 1 := exp_le_one_iff.mpr h0.le
      rw [abs_of_neg h0] at hu2
      nlinarith [exp_pos |u|]

/-- Monotonicity of `Psi1Le` in `ψ`. -/
theorem psi1_mono {α : Type*} [MeasurableSpace α] {μ : Measure α} {Y : α → ℝ} {ψ ψ' : ℝ}
    (hY : Measurable Y) (h : Psi1Le μ Y ψ) (hle : ψ ≤ ψ') : Psi1Le μ Y ψ' := by
  obtain ⟨hψ, hint, hI⟩ := h
  have hψ' : 0 < ψ' := hψ.trans_le hle
  have hpt : ∀ x, exp (|Y x| / ψ') ≤ exp (|Y x| / ψ) := fun x =>
    exp_le_exp.mpr (div_le_div_of_nonneg_left (abs_nonneg _) hψ hle)
  have hint' : Integrable (fun x => exp (|Y x| / ψ')) μ :=
    hint.mono' (by fun_prop) (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (exp_pos _).le]; exact hpt x)
  exact ⟨hψ', hint', (integral_mono hint' hint hpt).trans hI⟩

/-- **Centered `ψ₁` MGF.** If `E Y = 0`, `‖Y‖_{ψ₁} ≤ ψ` and `|λ| ψ ≤ 1/2`, then `e^{λY}` is
integrable and `E e^{λY} ≤ e^{16 λ² ψ²}`. -/
theorem mgf_psi1_le {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {Y : α → ℝ} {ψ : ℝ} (hY : Measurable Y) (h0 : ∫ x, Y x ∂μ = 0) (h : Psi1Le μ Y ψ) {l : ℝ}
    (hl : |l| * ψ ≤ 1 / 2) :
    Integrable (fun x => exp (l * Y x)) μ ∧ ∫ x, exp (l * Y x) ∂μ ≤ exp (16 * l ^ 2 * ψ ^ 2) := by
  obtain ⟨hψ, hint, hI⟩ := h
  set E : α → ℝ := fun x => exp (|Y x| / ψ)
  have hl' : |l| ≤ 1 / (2 * ψ) := by rw [le_div_iff₀ (by positivity)]; linarith
  -- pointwise bounds
  have hhalf : ∀ x, |l| * |Y x| ≤ |Y x| / (2 * ψ) := fun x => by
    rw [div_eq_mul_one_div, mul_comm (|Y x|)]
    exact mul_le_mul_of_nonneg_right hl' (abs_nonneg _)
  have hsq : ∀ x, Y x ^ 2 ≤ 8 * ψ ^ 2 * exp (|Y x| / (2 * ψ)) := fun x => by
    have q := quadratic_le_exp_of_nonneg (x := |Y x| / (2 * ψ)) (by positivity)
    have e : (|Y x| / (2 * ψ)) ^ 2 = Y x ^ 2 / (4 * ψ ^ 2) := by
      rw [div_pow, sq_abs]; ring
    rw [e] at q
    have : Y x ^ 2 / (4 * ψ ^ 2) / 2 ≤ exp (|Y x| / (2 * ψ)) := by
      nlinarith [abs_nonneg (Y x), show 0 ≤ |Y x| / (2 * ψ) by positivity]
    rw [div_div, div_le_iff₀ (by positivity)] at this
    linarith
  have hEE : ∀ x, exp (|Y x| / (2 * ψ)) * exp (|Y x| / (2 * ψ)) = E x := fun x => by
    rw [← exp_add]; congr 1; field_simp; ring
  have hexp_le : ∀ x, exp (l * Y x) ≤ E x := fun x => by
    apply exp_le_exp.mpr
    calc l * Y x ≤ |l * Y x| := le_abs_self _
      _ = |l| * |Y x| := abs_mul _ _
      _ ≤ |Y x| / (2 * ψ) := hhalf x
      _ ≤ |Y x| / ψ := div_le_div_of_nonneg_left (abs_nonneg _) hψ (by linarith)
  have hYle : ∀ x, |Y x| ≤ ψ * E x := fun x => by
    have := add_one_le_exp (|Y x| / ψ)
    have h2 : |Y x| / ψ ≤ E x := by simp only [E]; linarith
    rwa [div_le_iff₀ hψ, mul_comm] at h2
  have hpt : ∀ x, exp (l * Y x) ≤ 1 + l * Y x + 8 * l ^ 2 * ψ ^ 2 * E x := fun x => by
    have h1 := exp_le_one_add_add_sq_exp (l * Y x)
    have h2 : exp |l * Y x| ≤ exp (|Y x| / (2 * ψ)) := by
      rw [abs_mul]; exact exp_le_exp.mpr (hhalf x)
    have h3 : (l * Y x) ^ 2 * exp |l * Y x| ≤ 8 * l ^ 2 * ψ ^ 2 * E x := by
      rw [← hEE x]
      have hp : 0 ≤ exp (|Y x| / (2 * ψ)) := (exp_pos _).le
      calc (l * Y x) ^ 2 * exp |l * Y x| = l ^ 2 * (Y x ^ 2 * exp |l * Y x|) := by ring
        _ ≤ l ^ 2 * ((8 * ψ ^ 2 * exp (|Y x| / (2 * ψ))) * exp (|Y x| / (2 * ψ))) := by
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg l)
          exact mul_le_mul (hsq x) h2 (exp_pos _).le (by positivity)
        _ = _ := by ring
    linarith
  -- integrability
  have hYi : Integrable Y μ :=
    (hint.const_mul ψ).mono' hY.aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact hYle x)
  have hexpi : Integrable (fun x => exp (l * Y x)) μ :=
    hint.mono' (by fun_prop) (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (exp_pos _).le]; exact hexp_le x)
  have hdom : Integrable (fun x => 1 + l * Y x + 8 * l ^ 2 * ψ ^ 2 * E x) μ :=
    ((integrable_const 1).add (hYi.const_mul l)).add (hint.const_mul _)
  refine ⟨hexpi, ?_⟩
  calc ∫ x, exp (l * Y x) ∂μ ≤ ∫ x, (1 + l * Y x + 8 * l ^ 2 * ψ ^ 2 * E x) ∂μ :=
        integral_mono hexpi hdom hpt
    _ = 1 + l * ∫ x, Y x ∂μ + 8 * l ^ 2 * ψ ^ 2 * ∫ x, E x ∂μ := by
        rw [integral_add (f := fun x => 1 + l * Y x) (g := fun x => 8 * l ^ 2 * ψ ^ 2 * E x)
          ((integrable_const 1).add (hYi.const_mul l)) (hint.const_mul _),
          integral_add (f := fun _ => (1 : ℝ)) (g := fun x => l * Y x) (integrable_const 1)
            (hYi.const_mul l), integral_const_mul, integral_const_mul]
        simp
    _ ≤ 1 + 16 * l ^ 2 * ψ ^ 2 := by
        rw [h0, mul_zero, add_zero]
        nlinarith [sq_nonneg l, sq_nonneg ψ, mul_nonneg (sq_nonneg l) (sq_nonneg ψ)]
    _ ≤ exp (16 * l ^ 2 * ψ ^ 2) := by
        have := add_one_le_exp (16 * l ^ 2 * ψ ^ 2); linarith

/-- The Chernoff parameter choice `λ = min(t/(32P), 1/(2Q))`. -/
theorem chernoff_scalar {t P Q : ℝ} (ht : 0 < t) (hP : 0 < P) (hQ : 0 < Q) :
    -(min (t / (32 * P)) (1 / (2 * Q)) * t) + 16 * min (t / (32 * P)) (1 / (2 * Q)) ^ 2 * P ≤
      -(min (t ^ 2 / P) (t / Q) / 64) := by
  rcases min_cases (t / (32 * P)) (1 / (2 * Q)) with ⟨h, -⟩ | ⟨h, hlt⟩
  · rw [h]
    have e : -(t / (32 * P) * t) + 16 * (t / (32 * P)) ^ 2 * P = -(t ^ 2 / P / 64) := by
      field_simp; ring
    rw [e]
    have := min_le_left (t ^ 2 / P) (t / Q)
    linarith
  · rw [h]
    have h16 : 16 * P < Q * t := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hlt; linarith
    have e : -(1 / (2 * Q) * t) + 16 * (1 / (2 * Q)) ^ 2 * P = (-(Q * t) + 8 * P) / (2 * Q ^ 2) := by
      field_simp; ring
    rw [e]
    have hm := min_le_right (t ^ 2 / P) (t / Q)
    have h2 : (-(Q * t) + 8 * P) / (2 * Q ^ 2) ≤ -(t / Q / 64) := by
      rw [div_le_iff₀ (by positivity)]
      have : -(t / Q / 64) * (2 * Q ^ 2) = -(Q * t) / 32 := by field_simp; ring
      rw [this]; nlinarith
    linarith

/-- **Bernstein, upper tail.** Independent centered `ψ₁` variables under `Measure.pi μ`. -/
theorem bernstein_psi1_upper {ι : Type*} [Fintype ι] {α : Type*} [MeasurableSpace α]
    (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)] (Y : ι → α → ℝ)
    (hY : ∀ i, Measurable (Y i)) (h0 : ∀ i, ∫ x, Y i x ∂μ i = 0) {ψ : ℝ} (hψp : 0 < ψ)
    (hψ : ∀ i, Psi1Le (μ i) (Y i) ψ) (a : ι → ℝ) {s2 sinf : ℝ} (hs2 : ∑ i, a i ^ 2 ≤ s2)
    (hinf : ∀ i, |a i| ≤ sinf) (hs2p : 0 < s2) (hinfp : 0 < sinf) {t : ℝ} (ht : 0 < t) :
    (Measure.pi μ).real {x | t ≤ ∑ i, a i * Y i (x i)} ≤
      exp (-(min (t ^ 2 / (ψ ^ 2 * s2)) (t / (ψ * sinf)) / 64)) := by
  set P := ψ ^ 2 * s2
  set Q := ψ * sinf
  have hP : 0 < P := by positivity
  have hQ : 0 < Q := by positivity
  set l := min (t / (32 * P)) (1 / (2 * Q))
  have hl0 : 0 < l := lt_min (by positivity) (by positivity)
  have hlQ : l * Q ≤ 1 / 2 := by
    have := min_le_right (t / (32 * P)) (1 / (2 * Q))
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have hli : ∀ i, |l * a i| * ψ ≤ 1 / 2 := fun i => by
    rw [abs_mul, abs_of_pos hl0]
    calc l * |a i| * ψ ≤ l * sinf * ψ := by gcongr; exact hinf i
      _ = l * Q := by ring
      _ ≤ 1 / 2 := hlQ
  have hmgf := fun i => mgf_psi1_le (hY i) (h0 i) (hψ i) (hli i)
  set S : (ι → α) → ℝ := fun x => ∑ i, a i * Y i (x i)
  have hprod : ∀ x, exp (l * S x) = ∏ i, exp (l * a i * Y i (x i)) := fun x => by
    simp only [S, Finset.mul_sum, ← Real.exp_sum, mul_assoc]
  have hint : Integrable (fun x => exp (l * S x)) (Measure.pi μ) := by
    simp_rw [hprod]
    exact Integrable.fintype_prod (f := fun i y => exp (l * a i * Y i y)) fun i => (hmgf i).1
  have hI : ∫ x, exp (l * S x) ∂Measure.pi μ ≤ exp (16 * l ^ 2 * P) := by
    simp_rw [hprod]
    rw [integral_fintype_prod_eq_prod (f := fun i y => exp (l * a i * Y i y))]
    calc ∏ i, ∫ y, exp (l * a i * Y i y) ∂μ i ≤ ∏ i, exp (16 * (l * a i) ^ 2 * ψ ^ 2) :=
          Finset.prod_le_prod₀ (fun i _ => integral_nonneg fun _ => (exp_pos _).le)
            fun i _ => (hmgf i).2
      _ = exp (16 * l ^ 2 * ψ ^ 2 * ∑ i, a i ^ 2) := by
          rw [← Real.exp_sum, Finset.mul_sum]; congr 1
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ exp (16 * l ^ 2 * P) := by
          apply exp_le_exp.mpr
          simp only [P]
          have : 0 ≤ 16 * l ^ 2 * ψ ^ 2 := by positivity
          nlinarith
  have hset : {x | t ≤ S x} = {x | exp (l * t) ≤ exp (l * S x)} := by
    ext x; simp only [Set.mem_ofPred_eq, exp_le_exp]
    exact (mul_le_mul_iff_of_pos_left hl0).symm
  have hM := mul_meas_ge_le_integral_of_nonneg (μ := Measure.pi μ)
    (ae_of_all _ fun x => (exp_pos (l * S x)).le) hint (exp (l * t))
  rw [← hset] at hM
  have h2 : exp (l * t) * (Measure.pi μ).real {x | t ≤ S x} ≤ exp (16 * l ^ 2 * P) :=
    hM.trans hI
  have h3 : (Measure.pi μ).real {x | t ≤ S x} ≤ exp (-(l * t) + 16 * l ^ 2 * P) := by
    rw [exp_add, exp_neg, ← div_eq_inv_mul, le_div_iff₀ (exp_pos _), mul_comm]; exact h2
  exact h3.trans (exp_le_exp.mpr (chernoff_scalar ht hP hQ))

/-- **Bernstein's inequality for centered `ψ₁` variables (ALPTJ Lemma 2.3, r = 1).**
`P(|∑ aᵢ Yᵢ| ≥ t) ≤ 2 exp(−min(t²/(ψ² s₂), t/(ψ s∞))/64)` for all real `t`. -/
theorem bernstein_psi1 {ι : Type*} [Fintype ι] {α : Type*} [MeasurableSpace α]
    (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)] (Y : ι → α → ℝ)
    (hY : ∀ i, Measurable (Y i)) (h0 : ∀ i, ∫ x, Y i x ∂μ i = 0) {ψ : ℝ} (hψp : 0 < ψ)
    (hψ : ∀ i, Psi1Le (μ i) (Y i) ψ) (a : ι → ℝ) {s2 sinf : ℝ} (hs2 : ∑ i, a i ^ 2 ≤ s2)
    (hinf : ∀ i, |a i| ≤ sinf) (hs2p : 0 < s2) (hinfp : 0 < sinf) (t : ℝ) :
    Measure.pi μ {x | t ≤ |∑ i, a i * Y i (x i)|} ≤
      ENNReal.ofReal (2 * exp (-(min (t ^ 2 / (ψ ^ 2 * s2)) (t / (ψ * sinf)) / 64))) := by
  rcases le_or_gt t 0 with ht | ht
  · calc _ ≤ (1 : ℝ≥0∞) := prob_le_one
      _ ≤ _ := by
        rw [← ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        have hm : min (t ^ 2 / (ψ ^ 2 * s2)) (t / (ψ * sinf)) ≤ 0 :=
          (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg ht (by positivity))
        have : 1 ≤ exp (-(min (t ^ 2 / (ψ ^ 2 * s2)) (t / (ψ * sinf)) / 64)) :=
          one_le_exp (by linarith)
        linarith
  have hU := bernstein_psi1_upper μ Y hY h0 hψp hψ a hs2 hinf hs2p hinfp ht
  have hL := bernstein_psi1_upper μ Y hY h0 hψp hψ (fun i => -a i) (by simpa using hs2)
    (fun i => by simpa using hinf i) hs2p hinfp ht
  have hsub : {x : ι → α | t ≤ |∑ i, a i * Y i (x i)|} ⊆
      {x | t ≤ ∑ i, a i * Y i (x i)} ∪ {x | t ≤ ∑ i, -a i * Y i (x i)} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hx ⊢
    rcases le_abs'.mp hx with h | h
    · right; simp only [neg_mul, Finset.sum_neg_distrib]; linarith
    · left; exact h
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [← ofReal_measureReal (measure_ne_top _ _), ← ofReal_measureReal (measure_ne_top _ _),
    ← ENNReal.ofReal_add measureReal_nonneg measureReal_nonneg]
  apply ENNReal.ofReal_le_ofReal
  linarith

/-- `Psi1Le` of the linear form `⟪·, w⟫` at scale `ψ A` for `‖w‖₂ ≤ A` (including `w = 0`). -/
theorem psi1_linear_le {n : ℕ} {ν : Measure (Fin n → ℝ)} [IsProbabilityMeasure ν] {ψ : ℝ}
    (hψ : 0 < ψ)
    (hH1 : ∀ y : Fin n → ℝ, ∑ k, y k ^ 2 = 1 → Psi1Le ν (fun x => ∑ k, x k * y k) ψ)
    (w : Fin n → ℝ) {A : ℝ} (hA : 0 < A) (hwA : Real.sqrt (∑ k, w k ^ 2) ≤ A) :
    Psi1Le ν (fun x => ∑ k, x k * w k) (ψ * A) := by
  by_cases hw : w = 0
  · subst hw
    refine ⟨by positivity, ?_, ?_⟩ <;> simp
  · exact psi1_mono (by fun_prop) (psi1_linear hH1 w hw)
      (mul_le_mul_of_nonneg_left hwA hψ.le)

/-- **Conditional Bernstein (ALPTJ Lemma 5.2 setting).** `w = w(X)` and `a = a(X)` measurable,
depending only on `(Xᵢ)_{i∈E}`, with `aᵢ = 0` for `i ∈ E`; the `νᵢ` are centered and satisfy H1.
Then `P(‖w‖ ≤ A ∧ ∑ aᵢ² ≤ s₂ ∧ max|aᵢ| ≤ s∞ ∧ |∑ aᵢ ⟪Xᵢ, w⟫| ≥ t) ≤
2 exp(−min(t²/((ψA)² s₂), t/(ψA s∞))/64)`. -/
theorem pi_cond_bernstein_linear {n N : ℕ} {ν : Fin N → Measure (Fin n → ℝ)}
    [∀ i, IsProbabilityMeasure (ν i)] {ψ : ℝ} (hψ : 0 < ψ)
    (hH1 : ∀ i (y : Fin n → ℝ), ∑ k, y k ^ 2 = 1 → Psi1Le (ν i) (fun x => ∑ k, x k * y k) ψ)
    (hcent : ∀ i (y : Fin n → ℝ), ∫ x, ∑ k, x k * y k ∂ν i = 0)
    (E : Finset (Fin N))
    (w : (Fin N → Fin n → ℝ) → Fin n → ℝ) (hw : Measurable w)
    (a : (Fin N → Fin n → ℝ) → Fin N → ℝ) (ha : Measurable a)
    (hwE : ∀ X X' : Fin N → Fin n → ℝ, (∀ i ∈ E, X i = X' i) → w X = w X')
    (haE : ∀ X X' : Fin N → Fin n → ℝ, (∀ i ∈ E, X i = X' i) → a X = a X')
    (ha0 : ∀ X, ∀ i ∈ E, a X i = 0)
    {A s2 sinf : ℝ} (hA : 0 < A) (hs2 : 0 < s2) (hsinf : 0 < sinf) (t : ℝ) :
    Measure.pi ν {X | Real.sqrt (∑ k, w X k ^ 2) ≤ A ∧ ∑ i, a X i ^ 2 ≤ s2 ∧
        (∀ i, |a X i| ≤ sinf) ∧ t ≤ |∑ i, a X i * ∑ k, X i k * w X k|} ≤
      ENNReal.ofReal (2 * exp (-(min (t ^ 2 / ((ψ * A) ^ 2 * s2)) (t / ((ψ * A) * sinf)) / 64))) := by
  have hwk : ∀ k, Measurable fun X => w X k := fun k => (measurable_pi_apply k).comp hw
  have hai : ∀ i, Measurable fun X => a X i := fun i => (measurable_pi_apply i).comp ha
  have hmS : MeasurableSet {X : Fin N → Fin n → ℝ | Real.sqrt (∑ k, w X k ^ 2) ≤ A ∧
      ∑ i, a X i ^ 2 ≤ s2 ∧ (∀ i, |a X i| ≤ sinf) ∧ t ≤ |∑ i, a X i * ∑ k, X i k * w X k|} := by
    have hf1 : Measurable fun X : Fin N → Fin n → ℝ => Real.sqrt (∑ k, w X k ^ 2) :=
      (Finset.measurable_sum _ fun k _ => (hwk k).pow_const 2).sqrt
    have hf2 : Measurable fun X : Fin N → Fin n → ℝ => ∑ i, a X i ^ 2 :=
      Finset.measurable_sum _ fun i _ => (hai i).pow_const 2
    have hf3 : Measurable fun X : Fin N → Fin n → ℝ => |∑ i, a X i * ∑ k, X i k * w X k| :=
      (Finset.measurable_sum _ fun i _ => (hai i).mul (Finset.measurable_sum _ fun k _ =>
        Measurable.mul (f := fun X : Fin N → Fin n → ℝ => X i k) (by fun_prop) (hwk k))).abs
    have h4 : MeasurableSet {X : Fin N → Fin n → ℝ | ∀ i, |a X i| ≤ sinf} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i => measurableSet_le (hai i).abs measurable_const
    exact (measurableSet_le hf1 measurable_const).inter ((measurableSet_le hf2 measurable_const).inter
      (h4.inter (measurableSet_le measurable_const hf3)))
  refine pi_le_of_frozen ν E hmS fun X₀ => ?_
  set w₀ := w X₀
  set a₀ := a X₀
  set C : (Fin N → Fin n → ℝ) → Fin N → Fin n → ℝ := fun X i => if i ∈ E then X₀ i else X i
  have hwc : ∀ X, w (C X) = w₀ := fun X => hwE _ _ fun i hi => by simp [C, hi]
  have hac : ∀ X, a (C X) = a₀ := fun X => haE _ _ fun i hi => by simp [C, hi]
  have hsum : ∀ X : Fin N → Fin n → ℝ,
      ∑ i, a₀ i * ∑ k, C X i k * w₀ k = ∑ i, a₀ i * ∑ k, X i k * w₀ k := fun X =>
    Finset.sum_congr rfl fun i _ => by
      by_cases hi : i ∈ E
      · rw [show a₀ i = 0 from ha0 X₀ i hi]; simp
      · simp [C, hi]
  have hset : {X : Fin N → Fin n → ℝ | C X ∈ {X | Real.sqrt (∑ k, w X k ^ 2) ≤ A ∧
      ∑ i, a X i ^ 2 ≤ s2 ∧ (∀ i, |a X i| ≤ sinf) ∧ t ≤ |∑ i, a X i * ∑ k, X i k * w X k|}} =
      {X | Real.sqrt (∑ k, w₀ k ^ 2) ≤ A ∧ ∑ i, a₀ i ^ 2 ≤ s2 ∧ (∀ i, |a₀ i| ≤ sinf) ∧
        t ≤ |∑ i, a₀ i * ∑ k, X i k * w₀ k|} := by
    ext X; simp only [Set.mem_ofPred_eq, hwc, hac, hsum]
  change Measure.pi ν {X | C X ∈ _} ≤ _
  rw [hset]
  by_cases hcond : Real.sqrt (∑ k, w₀ k ^ 2) ≤ A ∧ ∑ i, a₀ i ^ 2 ≤ s2 ∧ (∀ i, |a₀ i| ≤ sinf)
  swap
  · have : {X : Fin N → Fin n → ℝ | Real.sqrt (∑ k, w₀ k ^ 2) ≤ A ∧ ∑ i, a₀ i ^ 2 ≤ s2 ∧
        (∀ i, |a₀ i| ≤ sinf) ∧ t ≤ |∑ i, a₀ i * ∑ k, X i k * w₀ k|} = ∅ := by
      ext X
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h => hcond ⟨h.1, h.2.1, h.2.2.1⟩
    rw [this, measure_empty]; exact bot_le
  obtain ⟨hwA, has2, hasinf⟩ := hcond
  refine (measure_mono (t := {X : Fin N → Fin n → ℝ | t ≤ |∑ i, a₀ i * ∑ k, X i k * w₀ k|})
    ?_).trans ?_
  · intro X hX; exact hX.2.2.2
  exact bernstein_psi1 ν (fun i x => ∑ k, x k * w₀ k) (fun i => by fun_prop)
    (fun i => hcent i w₀) (mul_pos hψ hA) (fun i => psi1_linear_le hψ (hH1 i) w₀ hA hwA)
    a₀ has2 hasinf hs2 hsinf t

end EllipsoidFitting.TighterWindow
