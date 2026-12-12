import tighter.ks_mean_v_adapter

/-!
# KS (38) under both row laws (worker A02)

For a symmetric `θ` and any `b`, with residual `r(z) = b - ⟨z, θ⟩`:

* `r4_lawW_le`: `∫ r⁴ d lawW ≤ 120 (λ‖θ‖² + b²)²` (A06's `integral_resid_fourth_le`);
* `r4_lawG_le`: `∫ r⁴ d lawG ≤ 120 (λ‖θ‖² + b²)²` (Gaussian: `E⟨G,θ⟩⁴ = 3 (λ‖θ‖²)²`);
* `r4_integrable_lawW`, `r4_integrable_lawG`.

So `RowLocalG`'s (38) input holds with `C₈ = 120` and `S = λ‖θ⁽ⁱ⁾‖² + b⁽ⁱ⁾²`.
-/

open MeasureTheory ProbabilityTheory Finset Matrix
open scoped RealInnerProductSpace

namespace EllipsoidFitting.TighterWindow.KSMeanGen

open EllipsoidFitting EllipsoidFitting.TighterWindow

variable {d : ℕ}

theorem continuous_resid (θ : SqMat d) (b : ℝ) :
    Continuous fun z : SqMat d => (b - TighterWindow.frobPair z θ) ^ 4 :=
  (continuous_const.sub (continuous_frobPair_left θ)).pow 4

theorem r4_integrable_lawW {θ : SqMat d} (hθ : θ.IsHermitian) (b : ℝ) :
    Integrable (fun z => (b - TighterWindow.frobPair z θ) ^ 4)
      (lawWg (stdGaussianPoint d) quadFeature) := by
  unfold lawWg
  rw [integrable_map_measure (continuous_resid θ b).aestronglyMeasurable
    continuous_quadFeature.measurable.aemeasurable]
  have h4 := integrable_frobPair_quadFeature_pow hθ (j := 4) (by norm_num)
  have h0 : Integrable (fun _ : Fin d → ℝ => (8 : ℝ) * b ^ 4) (stdGaussianPi d) := integrable_const _
  refine ((h4.const_mul 8).add h0).mono' ((continuous_resid θ b).comp
    continuous_quadFeature).aestronglyMeasurable (Filter.Eventually.of_forall fun g => ?_)
  simp only [Function.comp_apply, Real.norm_eq_abs, Pi.add_apply]
  rw [abs_of_nonneg (by positivity)]
  set y := TighterWindow.frobPair (quadFeature g) θ
  nlinarith [sq_nonneg (b + y), sq_nonneg (b - y), sq_nonneg (b ^ 2 - y ^ 2), sq_nonneg (b * y),
    sq_nonneg b, sq_nonneg y]

theorem r4_lawW_le (hd : 0 < d) {θ : SqMat d} (hθ : θ.IsHermitian) (b : ℝ) :
    ∫ z, (b - TighterWindow.frobPair z θ) ^ 4 ∂lawWg (stdGaussianPoint d) quadFeature ≤
      120 * (frobRidge θ + b ^ 2) ^ 2 := by
  unfold lawWg
  rw [integral_map continuous_quadFeature.measurable.aemeasurable
    (continuous_resid θ b).aestronglyMeasurable]
  exact integral_resid_fourth_le hd hθ b

/-- `⟨G, θ⟩ = √(2/d) ⟪ofMat θ, X⟫` for symmetric `θ`. -/
theorem frobPair_rowFeatG (X : MatE d) {θ : SqMat d} (hθ : θ.IsHermitian) :
    TighterWindow.frobPair (KSMean.rowFeatG d X) θ = Real.sqrt (2 / d) * ⟪X, ofMat θ⟫ := by
  have hs : θ.IsSymm := by
    unfold Matrix.IsSymm; simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hθ
  unfold KSMean.rowFeatG
  have hsm : ∀ (c : ℝ) (A : SqMat d), TighterWindow.frobPair (c • A) θ =
      c * TighterWindow.frobPair A θ := fun c A => by
    simp [TighterWindow.frobPair_apply, Finset.mul_sum, mul_assoc]
  rw [inner_ofMat, hsm, frobPair_eq_frobInner, frobInner_symPart _ hs]

theorem norm_sq_ofMat_eq (θ : SqMat d) :
    ‖ofMat θ‖ ^ 2 = ∑ i, ∑ j, θ i j ^ 2 := by
  rw [norm_sq_ofMat, frobInner_eq_sum]; simp [sq]

theorem integrable_inner_four (a : MatE d) :
    Integrable (fun X : MatE d => ⟪X, a⟫ ^ 4) (stdGaussian (MatE d)) := by
  have h4 : Integrable (fun X : MatE d => ‖X‖ ^ 4) (stdGaussian (MatE d)) := by
    have := (IsGaussian.memLp_id (stdGaussian (MatE d)) 4 (by simp)).integrable_norm_pow
      (by norm_num)
    simpa using this
  refine (h4.const_mul (‖a‖ ^ 4)).mono' (by fun_prop) (Filter.Eventually.of_forall fun X => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h := abs_real_inner_le_norm X a
  have h1 : ⟪X, a⟫ ^ 4 ≤ (‖X‖ * ‖a‖) ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul]
    apply pow_le_pow_left₀ (sq_nonneg _)
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  calc ⟪X, a⟫ ^ 4 ≤ (‖X‖ * ‖a‖) ^ 4 := h1
    _ = _ := by ring

theorem r4_integrable_lawG {θ : SqMat d} (hθ : θ.IsHermitian) (b : ℝ) :
    Integrable (fun z => (b - TighterWindow.frobPair z θ) ^ 4) (KSMean.lawG d) := by
  unfold KSMean.lawG
  rw [integrable_map_measure (continuous_resid θ b).aestronglyMeasurable
    KSMean.continuous_rowFeatG.measurable.aemeasurable]
  have h4 := (integrable_inner_four (ofMat θ)).const_mul (8 * Real.sqrt (2 / d) ^ 4)
  have h0 : Integrable (fun _ : MatE d => (8 : ℝ) * b ^ 4) (stdGaussian (MatE d)) :=
    integrable_const _
  refine (h4.add h0).mono' ((continuous_resid θ b).comp
    KSMean.continuous_rowFeatG).aestronglyMeasurable (Filter.Eventually.of_forall fun X => ?_)
  simp only [Function.comp_apply, Real.norm_eq_abs, Pi.add_apply]
  rw [abs_of_nonneg (by positivity), frobPair_rowFeatG X hθ]
  set y := Real.sqrt (2 / d) * ⟪X, ofMat θ⟫
  have hy : y ^ 4 = Real.sqrt (2 / d) ^ 4 * ⟪X, ofMat θ⟫ ^ 4 := by simp only [y]; ring
  nlinarith [sq_nonneg (b + y), sq_nonneg (b - y), sq_nonneg (b ^ 2 - y ^ 2), sq_nonneg (b * y),
    sq_nonneg b, sq_nonneg y]

theorem r4_lawG_le (hd : 0 < d) {θ : SqMat d} (hθ : θ.IsHermitian) (b : ℝ) :
    ∫ z, (b - TighterWindow.frobPair z θ) ^ 4 ∂KSMean.lawG d ≤
      120 * (frobRidge θ + b ^ 2) ^ 2 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hint := r4_integrable_lawG hθ b
  have hc : Continuous fun z : SqMat d => TighterWindow.frobPair z θ ^ 4 :=
    (continuous_frobPair_left θ).pow 4
  have hY4 : Integrable (fun z => TighterWindow.frobPair z θ ^ 4) (KSMean.lawG d) := by
    unfold KSMean.lawG
    rw [integrable_map_measure hc.aestronglyMeasurable
      KSMean.continuous_rowFeatG.measurable.aemeasurable]
    refine ((integrable_inner_four (ofMat θ)).const_mul (Real.sqrt (2 / d) ^ 4)).congr
      (Filter.Eventually.of_forall fun X => ?_)
    simp only [Function.comp_apply, frobPair_rowFeatG X hθ]; ring
  have hEY : ∫ z, TighterWindow.frobPair z θ ^ 4 ∂KSMean.lawG d = 3 * frobRidge θ ^ 2 := by
    unfold KSMean.lawG
    rw [integral_map KSMean.continuous_rowFeatG.measurable.aemeasurable hc.aestronglyMeasurable]
    have e : ∀ X : MatE d, TighterWindow.frobPair (KSMean.rowFeatG d X) θ ^ 4 =
        Real.sqrt (2 / d) ^ 4 * ⟪ofMat θ, X⟫ ^ 4 := fun X => by
      simp only [frobPair_rowFeatG X hθ, real_inner_comm]; ring
    simp_rw [e]
    rw [integral_const_mul, integral_inner_four, frobRidge,
      show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, Real.sq_sqrt (by positivity),
      norm_sq_ofMat_eq]
    ring
  have hpt : ∀ z, (b - TighterWindow.frobPair z θ) ^ 4 ≤ 8 * b ^ 4 + 8 * TighterWindow.frobPair z θ ^ 4 := fun z => by
    nlinarith [sq_nonneg (b + TighterWindow.frobPair z θ), sq_nonneg (b - TighterWindow.frobPair z θ), sq_nonneg (b ^ 2 - TighterWindow.frobPair z θ ^ 2),
      sq_nonneg (b * TighterWindow.frobPair z θ), sq_nonneg b, sq_nonneg (TighterWindow.frobPair z θ)]
  have hr : Integrable (fun z => 8 * b ^ 4 + 8 * TighterWindow.frobPair z θ ^ 4) (KSMean.lawG d) :=
    (integrable_const _).add (hY4.const_mul 8)
  calc ∫ z, (b - TighterWindow.frobPair z θ) ^ 4 ∂KSMean.lawG d ≤ ∫ z, (8 * b ^ 4 + 8 * TighterWindow.frobPair z θ ^ 4) ∂KSMean.lawG d :=
        integral_mono hint hr hpt
    _ = 8 * b ^ 4 + 8 * (3 * frobRidge θ ^ 2) := by
        rw [integral_add (integrable_const _) (hY4.const_mul 8)]
        rw [integral_const_mul 8 (fun z => TighterWindow.frobPair z θ ^ 4), hEY]
        simp
    _ ≤ 120 * (frobRidge θ + b ^ 2) ^ 2 := by
        have := frobRidge_nonneg θ
        nlinarith [sq_nonneg b, sq_nonneg (frobRidge θ), mul_nonneg this (sq_nonneg b)]

end EllipsoidFitting.TighterWindow.KSMeanGen
