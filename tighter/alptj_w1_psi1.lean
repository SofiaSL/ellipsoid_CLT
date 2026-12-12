import Mathlib
import tighter.exact_upper_psi1

/-!
# ALPTJ plan, lemma L3: `ψ₁` tails and the conditional law of `⟪w, Xⱼ⟫` (worker W1)

ALPTJ (arXiv:0904.4723) Definition 2.1: `‖Y‖_{ψ₁} ≤ ψ` iff `E exp(|Y|/ψ) ≤ 2`
(`Psi1Le`, tighter/exact_upper_psi1.lean, worker A04).

* `psi1_tail`: `Psi1Le μ Y ψ → μ{|Y| ≥ t} ≤ 2 exp(−t/ψ)` (Markov on `exp(|Y|/ψ)`);
* `psi1_smul`: `‖cY‖_{ψ₁} ≤ |c| ψ`;
* `psi1_linear`, `psi1_linear_tail`: from hypothesis H1 (unit directions), for every fixed `w`,
  `‖⟪·, w⟫‖_{ψ₁} ≤ ψ ‖w‖` and `ν{|⟪x, w⟫| ≥ t} ≤ 2 exp(−t/(ψ‖w‖))`;
* `pi_psi1_linear_tail`: the same for the `j`-th column under `Measure.pi ν`;
* `pi_le_of_frozen`: conditioning on the coordinates in `E` (Fubini on
  `Measure.pi ν = (pi ν_E) ⊗ (pi ν_{Eᶜ})`): if every slice with the `E`-coordinates frozen has
  measure `≤ p`, then so does the set;
* `pi_cond_linear_tail`: the conditional law used in ALPTJ Lemma 5.2: for `w = w(X)` depending only
  on `(Xᵢ)_{i∈E}`, `j ∉ E` and `a > 0`,
  `P(‖w‖ ≤ a ∧ |⟪Xⱼ, w⟫| ≥ t) ≤ 2 exp(−t/(ψ a))`.
-/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal

namespace EllipsoidFitting.TighterWindow

open EllipsoidFitting

/-- **L3, `ψ₁` tail.** `‖Y‖_{ψ₁} ≤ ψ ⇒ μ{|Y| ≥ t} ≤ 2 e^{−t/ψ}` (real form). -/
theorem psi1_tail_real {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {Y : α → ℝ} {ψ : ℝ} (h : Psi1Le μ Y ψ) (t : ℝ) :
    μ.real {x | t ≤ |Y x|} ≤ 2 * exp (-t / ψ) := by
  obtain ⟨hψ, hint, hle⟩ := h
  have hset : {x | t ≤ |Y x|} = {x | exp (t / ψ) ≤ exp (|Y x| / ψ)} := by
    ext x
    simp only [Set.mem_ofPred_eq, exp_le_exp]
    exact (div_le_div_iff_of_pos_right hψ).symm
  have hM := mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (ae_of_all _ fun x => (exp_pos (|Y x| / ψ)).le) hint (exp (t / ψ))
  rw [← hset] at hM
  have h2 : exp (t / ψ) * μ.real {x | t ≤ |Y x|} ≤ 2 := hM.trans hle
  have e : exp (-t / ψ) = (exp (t / ψ))⁻¹ := by rw [neg_div, exp_neg]
  rw [e, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _), mul_comm]
  exact h2

/-- **L3, `ψ₁` tail** (measure form). -/
theorem psi1_tail {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {Y : α → ℝ} {ψ : ℝ} (h : Psi1Le μ Y ψ) (t : ℝ) :
    μ {x | t ≤ |Y x|} ≤ ENNReal.ofReal (2 * exp (-t / ψ)) := by
  rw [← ofReal_measureReal (measure_ne_top μ _)]
  exact ENNReal.ofReal_le_ofReal (psi1_tail_real h t)

/-- Scaling: `‖cY‖_{ψ₁} ≤ |c| ψ` for `c ≠ 0`. -/
theorem psi1_smul {α : Type*} [MeasurableSpace α] {μ : Measure α} {Y : α → ℝ} {ψ : ℝ}
    (h : Psi1Le μ Y ψ) {c : ℝ} (hc : c ≠ 0) :
    Psi1Le μ (fun x => c * Y x) (|c| * ψ) := by
  obtain ⟨hψ, hint, hle⟩ := h
  have e : (fun x => exp (|c * Y x| / (|c| * ψ))) = fun x => exp (|Y x| / ψ) := by
    funext x; congr 1; rw [abs_mul]; field_simp
  refine ⟨mul_pos (abs_pos.mpr hc) hψ, ?_, ?_⟩
  · rw [e]; exact hint
  · rw [e]; exact hle

/-- **L3, fixed direction.** Under H1 (`‖⟪·, y⟫‖_{ψ₁} ≤ ψ` for unit `y`), for every `w ≠ 0`,
`‖⟪·, w⟫‖_{ψ₁} ≤ ψ ‖w‖₂`. -/
theorem psi1_linear {n : ℕ} {ν : Measure (Fin n → ℝ)} {ψ : ℝ}
    (hH1 : ∀ y : Fin n → ℝ, ∑ k, y k ^ 2 = 1 → Psi1Le ν (fun x => ∑ k, x k * y k) ψ)
    (w : Fin n → ℝ) (hw : w ≠ 0) :
    Psi1Le ν (fun x => ∑ k, x k * w k) (ψ * Real.sqrt (∑ k, w k ^ 2)) := by
  set s := Real.sqrt (∑ k, w k ^ 2)
  have hS : 0 < ∑ k, w k ^ 2 := by
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hw
    exact lt_of_lt_of_le (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (by simpa using hk))))
      (Finset.single_le_sum (f := fun k => w k ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k))
  have hs : 0 < s := Real.sqrt_pos.mpr hS
  set y : Fin n → ℝ := fun k => w k / s
  have hy : ∑ k, y k ^ 2 = 1 := by
    simp only [y, div_pow, ← Finset.sum_div]
    rw [Real.sq_sqrt hS.le, div_self hS.ne']
  have h := psi1_smul (hH1 y hy) hs.ne'
  have e : (fun x : Fin n → ℝ => s * ∑ k, x k * y k) = fun x => ∑ k, x k * w k := by
    funext x; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by simp only [y]; field_simp
  rw [e, abs_of_pos hs, mul_comm] at h
  exact h

/-- **L3, fixed-direction tail.** Under H1, for every `w` and `t`,
`ν{|⟪x, w⟫| ≥ t} ≤ 2 exp(−t/(ψ‖w‖₂))` (for `w = 0` the bound reads `≤ 2`). -/
theorem psi1_linear_tail {n : ℕ} {ν : Measure (Fin n → ℝ)} [IsProbabilityMeasure ν] {ψ : ℝ}
    (hH1 : ∀ y : Fin n → ℝ, ∑ k, y k ^ 2 = 1 → Psi1Le ν (fun x => ∑ k, x k * y k) ψ)
    (w : Fin n → ℝ) (t : ℝ) :
    ν {x | t ≤ |∑ k, x k * w k|} ≤
      ENNReal.ofReal (2 * exp (-t / (ψ * Real.sqrt (∑ k, w k ^ 2)))) := by
  by_cases hw : w = 0
  · subst hw
    simp only [Pi.zero_apply, zero_pow two_ne_zero, Finset.sum_const_zero, Real.sqrt_zero,
      mul_zero, div_zero, exp_zero, mul_one]
    calc ν _ ≤ 1 := prob_le_one
      _ ≤ ENNReal.ofReal 2 := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)
  · exact psi1_tail (psi1_linear hH1 w hw) t


/-- **L3 under the product law.** The `j`-th column `Xⱼ` of `X ~ Measure.pi ν` satisfies the
fixed-direction tail. -/
theorem pi_psi1_linear_tail {n N : ℕ} {ν : Fin N → Measure (Fin n → ℝ)}
    [∀ i, IsProbabilityMeasure (ν i)] {ψ : ℝ}
    (hH1 : ∀ i (y : Fin n → ℝ), ∑ k, y k ^ 2 = 1 → Psi1Le (ν i) (fun x => ∑ k, x k * y k) ψ)
    (j : Fin N) (w : Fin n → ℝ) (t : ℝ) :
    Measure.pi ν {X : Fin N → Fin n → ℝ | t ≤ |∑ k, X j k * w k|} ≤
      ENNReal.ofReal (2 * exp (-t / (ψ * Real.sqrt (∑ k, w k ^ 2)))) := by
  have hm : MeasurableSet {x : Fin n → ℝ | t ≤ |∑ k, x k * w k|} :=
    measurableSet_le measurable_const (by fun_prop)
  have e := (measurePreserving_eval ν j).measure_preimage hm.nullMeasurableSet
  have : {X : Fin N → Fin n → ℝ | t ≤ |∑ k, X j k * w k|} =
      (fun X : Fin N → Fin n → ℝ => X j) ⁻¹' {x | t ≤ |∑ k, x k * w k|} := rfl
  rw [this, e]
  exact psi1_linear_tail (hH1 j) w t

/-- **Conditioning on the coordinates in `E`.** If, for every `X₀`, the set of `X` such that
`X` with its `E`-coordinates replaced by those of `X₀` lies in `S` has measure `≤ p`, then
`Measure.pi ν S ≤ p`. (Fubini for `Measure.pi ν ≅ (pi ν_E) ⊗ (pi ν_{Eᶜ})`.) -/
theorem pi_le_of_frozen {ι : Type*} [Fintype ι] [DecidableEq ι] {β : Type*} [MeasurableSpace β]
    (ν : ι → Measure β) [∀ i, IsProbabilityMeasure (ν i)] (E : Finset ι) {S : Set (ι → β)}
    (hS : MeasurableSet S) {p : ℝ≥0∞}
    (h : ∀ X₀ : ι → β,
      Measure.pi ν {X | (fun i => if i ∈ E then X₀ i else X i) ∈ S} ≤ p) :
    Measure.pi ν S ≤ p := by
  let φ := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => β) (· ∈ E)
  have hφ := measurePreserving_piEquivPiSubtypeProd ν (· ∈ E)
  have hS' : MeasurableSet (φ.symm ⁻¹' S) := φ.symm.measurable hS
  have h1 := hφ.measure_preimage hS'.nullMeasurableSet
  rw [show φ ⁻¹' (φ.symm ⁻¹' S) = S from by ext X; simp] at h1
  rw [h1, Measure.prod_apply hS']
  have hsnd := measurePreserving_snd.comp hφ
  have hslice : ∀ a : {i // i ∈ E} → β,
      (Measure.pi fun i : {i // i ∉ E} => ν i) (Prod.mk a ⁻¹' (φ.symm ⁻¹' S)) ≤ p := by
    intro a
    rcases (Prod.mk a ⁻¹' (φ.symm ⁻¹' S)).eq_empty_or_nonempty with he | ⟨b₀, -⟩
    · rw [he, measure_empty]; exact bot_le
    have hmeas : MeasurableSet (Prod.mk a ⁻¹' (φ.symm ⁻¹' S)) := measurable_prodMk_left hS'
    rw [← hsnd.measure_preimage hmeas.nullMeasurableSet]
    refine le_trans (le_of_eq ?_) (h (φ.symm (a, b₀)))
    congr 1
    ext X
    simp only [Set.mem_preimage, Function.comp_apply]
    have : φ.symm (a, (φ X).2) = fun i => if i ∈ E then φ.symm (a, b₀) i else X i := by
      funext i
      by_cases hi : i ∈ E
      · simp [φ, hi, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd]
      · simp [φ, hi, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd]
    rw [this]; exact Iff.rfl
  refine (lintegral_mono hslice).trans ?_
  rw [lintegral_const, measure_univ, mul_one]

/-- **L3, conditional law (ALPTJ Lemma 5.2, conditioning on `(Xᵢ)_{i∈E}`).** Let `w = w(X)` be a
measurable function of `X` depending only on the coordinates in `E`, and `j ∉ E`. Then for
`a > 0`, `P(‖w‖₂ ≤ a ∧ |⟪Xⱼ, w⟫| ≥ t) ≤ 2 exp(−t/(ψ a))`. -/
theorem pi_cond_linear_tail {n N : ℕ} {ν : Fin N → Measure (Fin n → ℝ)}
    [∀ i, IsProbabilityMeasure (ν i)] {ψ : ℝ}
    (hH1 : ∀ i (y : Fin n → ℝ), ∑ k, y k ^ 2 = 1 → Psi1Le (ν i) (fun x => ∑ k, x k * y k) ψ)
    (E : Finset (Fin N)) (j : Fin N) (hj : j ∉ E)
    (w : (Fin N → Fin n → ℝ) → Fin n → ℝ) (hw : Measurable w)
    (hwE : ∀ X X' : Fin N → Fin n → ℝ, (∀ i ∈ E, X i = X' i) → w X = w X')
    {a : ℝ} (ha : 0 < a) (hψ : 0 < ψ) (t : ℝ) :
    Measure.pi ν {X | Real.sqrt (∑ k, w X k ^ 2) ≤ a ∧ t ≤ |∑ k, X j k * w X k|} ≤
      ENNReal.ofReal (2 * exp (-t / (ψ * a))) := by
  have hmS : MeasurableSet
      {X : Fin N → Fin n → ℝ | Real.sqrt (∑ k, w X k ^ 2) ≤ a ∧ t ≤ |∑ k, X j k * w X k|} := by
    have hwk : ∀ k, Measurable fun X => w X k := fun k => (measurable_pi_apply k).comp hw
    have hf1 : Measurable fun X : Fin N → Fin n → ℝ => Real.sqrt (∑ k, w X k ^ 2) :=
      (Finset.measurable_sum _ fun k _ => (hwk k).pow_const 2).sqrt
    have hf2 : Measurable fun X : Fin N → Fin n → ℝ => |∑ k, X j k * w X k| :=
      (Finset.measurable_sum _ fun k _ =>
        ((measurable_pi_apply k).comp (measurable_pi_apply j)).mul (hwk k)).abs
    exact (measurableSet_le hf1 measurable_const).inter (measurableSet_le measurable_const hf2)
  refine pi_le_of_frozen ν E hmS fun X₀ => ?_
  set w₀ := w X₀
  have hwc : ∀ X : Fin N → Fin n → ℝ, w (fun i => if i ∈ E then X₀ i else X i) = w₀ :=
    fun X => hwE _ _ fun i hi => by simp [hi]
  have hjc : ∀ X : Fin N → Fin n → ℝ, (fun i => if i ∈ E then X₀ i else X i) j = X j :=
    fun X => by simp [hj]
  have hset : {X : Fin N → Fin n → ℝ | (fun i => if i ∈ E then X₀ i else X i) ∈
      {X | Real.sqrt (∑ k, w X k ^ 2) ≤ a ∧ t ≤ |∑ k, X j k * w X k|}} =
      {X | Real.sqrt (∑ k, w₀ k ^ 2) ≤ a ∧ t ≤ |∑ k, X j k * w₀ k|} := by
    ext X; simp only [Set.mem_ofPred_eq, hwc, hjc]
  rw [hset]
  set s := Real.sqrt (∑ k, w₀ k ^ 2)
  by_cases hsa : s ≤ a
  swap
  · have : {X : Fin N → Fin n → ℝ | s ≤ a ∧ t ≤ |∑ k, X j k * w₀ k|} = ∅ := by
      ext X; simp [hsa]
    rw [this, measure_empty]; exact bot_le
  have hsub : {X : Fin N → Fin n → ℝ | s ≤ a ∧ t ≤ |∑ k, X j k * w₀ k|} ⊆
      {X | t ≤ |∑ k, X j k * w₀ k|} := fun X hX => hX.2
  refine (measure_mono hsub).trans ?_
  rcases le_or_gt t 0 with ht | ht
  · calc _ ≤ (1 : ℝ≥0∞) := prob_le_one
      _ ≤ _ := by
        rw [← ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        have : 0 ≤ -t / (ψ * a) := div_nonneg (by linarith) (by positivity)
        linarith [one_le_exp this]
  by_cases hw0 : w₀ = 0
  · have : {X : Fin N → Fin n → ℝ | t ≤ |∑ k, X j k * w₀ k|} = ∅ := by
      ext X; simp [hw0]; linarith
    rw [this, measure_empty]; exact bot_le
  refine (pi_psi1_linear_tail hH1 j w₀ t).trans (ENNReal.ofReal_le_ofReal ?_)
  have hs0 : 0 < s := by
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hw0
    exact Real.sqrt_pos.mpr (lt_of_lt_of_le
      (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (by simpa using hk))))
      (Finset.single_le_sum (f := fun k => w₀ k ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ k)))
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by norm_num)
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left ht.le (by positivity) (mul_le_mul_of_nonneg_left hsa hψ.le)

end EllipsoidFitting.TighterWindow
