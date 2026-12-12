import tighter.ks_row_moments

/-!
# `KSRowInput`: integrability and second-moment matching under both row laws (worker A10)

For a symmetric `θ` and any `b`, with residual `r(z) = b - ⟨z, θ⟩`, under
`lawW = lawWg (stdGaussianPoint d) quadFeature` and `lawG = KSMean.lawG d`:

* `r2_integrable_lawW`, `r2_integrable_lawG`;
* `r2_lawW_eq`, `r2_lawG_eq`: `∫ r² = frobRidge θ + b²` (so the two integrals match, `r2_match`);
* `integrable_r2_div`: `r²/(2(n + ℓ))` is integrable for any measurable `ℓ ≥ 0`;
* `integrable_psiRowG_lawW`, `integrable_psiRowG_lawG`: the insertion value is integrable
  (it lies between `0` and the anchor `F(I, 0; β)`, which is quadratic in the row).
-/

open MeasureTheory ProbabilityTheory Finset Matrix
open scoped RealInnerProductSpace

namespace EllipsoidFitting.TighterWindow.KSRowInputA10

open EllipsoidFitting EllipsoidFitting.TighterWindow EllipsoidFitting.TighterWindow.KSMeanGen

variable {d : ℕ}

/-- Expansion of a second moment from first/second moments and a fourth-moment bound. -/
theorem sub_sq_of_moments {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} (hYm : AEStronglyMeasurable Y μ) (h4 : Integrable (fun ω => Y ω ^ 4) μ) {F : ℝ}
    (m1 : ∫ ω, Y ω ∂μ = 0) (m2 : ∫ ω, Y ω ^ 2 ∂μ = F) (b : ℝ) :
    Integrable (fun ω => (b - Y ω) ^ 2) μ ∧ ∫ ω, (b - Y ω) ^ 2 ∂μ = F + b ^ 2 := by
  have h1 : Integrable Y μ := ((integrable_const 1).add h4).mono' hYm
    (Filter.Eventually.of_forall fun ω => by
      simp only [Real.norm_eq_abs, Pi.add_apply]
      have ha := abs_nonneg (Y ω)
      have h4' : Y ω ^ 4 = (|Y ω| ^ 2) ^ 2 := by rw [sq_abs]; ring
      rw [h4']
      rcases le_or_gt |Y ω| 1 with h | h
      · nlinarith [sq_nonneg (|Y ω| ^ 2)]
      · nlinarith [mul_le_mul h.le h.le zero_le_one ha])
  have h2 : Integrable (fun ω => Y ω ^ 2) μ := ((integrable_const 1).add h4).mono'
    (hYm.pow 2) (Filter.Eventually.of_forall fun ω => by
      simp only [Real.norm_eq_abs, Pi.add_apply]
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith [sq_nonneg (Y ω ^ 2 - 1)])
  have e : (fun ω => (b - Y ω) ^ 2) = fun ω => (b ^ 2 - 2 * b * Y ω) + Y ω ^ 2 := by
    funext ω; ring
  have hi : Integrable (fun ω => (b ^ 2 - 2 * b * Y ω) + Y ω ^ 2) μ :=
    ((integrable_const _).sub (h1.const_mul _)).add h2
  refine ⟨e ▸ hi, ?_⟩
  rw [e, integral_add (f := fun ω => b ^ 2 - 2 * b * Y ω) (g := fun ω => Y ω ^ 2)
      ((integrable_const _).sub (h1.const_mul _)) h2,
    integral_sub (f := fun _ => b ^ 2) (g := fun ω => 2 * b * Y ω) (integrable_const _)
      (h1.const_mul _), integral_const_mul, m1, m2]
  simp; ring

theorem isSymm_of_isHermitian {θ : SqMat d} (hθ : θ.IsHermitian) : θ.IsSymm := by
  unfold Matrix.IsSymm; simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hθ

theorem y4_integrable_lawW {θ : SqMat d} (hθ : θ.IsHermitian) :
    Integrable (fun z => TighterWindow.frobPair z θ ^ 4) (lawWg (stdGaussianPoint d) quadFeature) :=
  (r4_integrable_lawW hθ 0).congr (Filter.Eventually.of_forall fun z => by simp only [zero_sub]; ring)

theorem y4_integrable_lawG {θ : SqMat d} (hθ : θ.IsHermitian) :
    Integrable (fun z => TighterWindow.frobPair z θ ^ 4) (KSMean.lawG d) :=
  (r4_integrable_lawG hθ 0).congr (Filter.Eventually.of_forall fun z => by simp only [zero_sub]; ring)

theorem moments_lawW (hd : 0 < d) {θ : SqMat d} (hθ : θ.IsHermitian) :
    ∫ z, TighterWindow.frobPair z θ ∂lawWg (stdGaussianPoint d) quadFeature = 0 ∧
    ∫ z, TighterWindow.frobPair z θ ^ 2 ∂lawWg (stdGaussianPoint d) quadFeature = frobRidge θ := by
  obtain ⟨m1, m2⟩ := actual_feature_moments hd hθ
  have hc2 : Continuous fun z : SqMat d => TighterWindow.frobPair z θ ^ 2 :=
    (continuous_frobPair_left θ).pow 2
  unfold lawWg
  refine ⟨?_, ?_⟩
  · rw [integral_map continuous_quadFeature.measurable.aemeasurable
      (continuous_frobPair_left θ).aestronglyMeasurable]; exact m1
  · rw [integral_map continuous_quadFeature.measurable.aemeasurable hc2.aestronglyMeasurable]
    exact m2

theorem moments_lawG {θ : SqMat d} (hθ : θ.IsHermitian) :
    ∫ z, TighterWindow.frobPair z θ ∂KSMean.lawG d = 0 ∧
    ∫ z, TighterWindow.frobPair z θ ^ 2 ∂KSMean.lawG d = frobRidge θ := by
  obtain ⟨m1, m2⟩ := gaussian_feature_moments (d := d) θ
  have hs := isSymm_of_isHermitian hθ
  have hsym : (1 / 2 : ℝ) • (θ + θᵀ) = θ := by
    rw [hs.eq, ← two_smul ℝ θ, smul_smul]; norm_num
  rw [hsym] at m2
  have hc2 : Continuous fun z : SqMat d => TighterWindow.frobPair z θ ^ 2 :=
    (continuous_frobPair_left θ).pow 2
  unfold KSMean.lawG
  refine ⟨?_, ?_⟩
  · rw [integral_map KSMean.continuous_rowFeatG.measurable.aemeasurable
      (continuous_frobPair_left θ).aestronglyMeasurable]; exact m1
  · rw [integral_map KSMean.continuous_rowFeatG.measurable.aemeasurable hc2.aestronglyMeasurable]
    exact m2

theorem r2_lawW (hd : 0 < d) {θ : SqMat d} (hθ : θ.IsHermitian) (b : ℝ) :
    Integrable (fun z => (b - TighterWindow.frobPair z θ) ^ 2)
        (lawWg (stdGaussianPoint d) quadFeature) ∧
      ∫ z, (b - TighterWindow.frobPair z θ) ^ 2 ∂lawWg (stdGaussianPoint d) quadFeature =
        frobRidge θ + b ^ 2 :=
  sub_sq_of_moments (continuous_frobPair_left θ).aestronglyMeasurable (y4_integrable_lawW hθ)
    (moments_lawW hd hθ).1 (moments_lawW hd hθ).2 b

theorem r2_lawG {θ : SqMat d} (hθ : θ.IsHermitian) (b : ℝ) :
    Integrable (fun z => (b - TighterWindow.frobPair z θ) ^ 2) (KSMean.lawG d) ∧
      ∫ z, (b - TighterWindow.frobPair z θ) ^ 2 ∂KSMean.lawG d = frobRidge θ + b ^ 2 :=
  sub_sq_of_moments (continuous_frobPair_left θ).aestronglyMeasurable (y4_integrable_lawG hθ)
    (moments_lawG hθ).1 (moments_lawG hθ).2 b

/-- **Second-moment matching** of the residual under the two row laws. -/
theorem r2_match (hd : 0 < d) {θ : SqMat d} (hθ : θ.IsHermitian) (b : ℝ) :
    ∫ z, (b - TighterWindow.frobPair z θ) ^ 2 ∂lawWg (stdGaussianPoint d) quadFeature =
      ∫ z, (b - TighterWindow.frobPair z θ) ^ 2 ∂KSMean.lawG d := by
  rw [(r2_lawW hd hθ b).2, (r2_lawG hθ b).2]

/-- `r²/(2(n + ℓ))` is integrable whenever `r²` is and `ℓ ≥ 0` is measurable. -/
theorem integrable_r2_div {μ : Measure (SqMat d)} {r ℓ : SqMat d → ℝ} {n : ℕ} (hn : 0 < n)
    (hr : Integrable (fun z => r z ^ 2) μ) (hrm : Measurable r) (hℓm : Measurable ℓ)
    (hℓ : ∀ z, 0 ≤ ℓ z) : Integrable (fun z => r z ^ 2 / (2 * (n + ℓ z))) μ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine (hr.div_const (2 * n)).mono' ((hrm.pow_const 2).div
    (measurable_const.mul (measurable_const.add hℓm))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by have := hℓ z; positivity)]
  have := hℓ z
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)

/-! ### Integrability of the insertion value -/

variable {n : ℕ} {D : Set (SqMat d)} {B : SqMat d → ℝ}

theorem psiRowG_le (hD1 : (1 : SqMat d) ∈ D) (hB0 : ∀ R ∈ D, 0 ≤ B R) (hB1 : B 1 = 0)
    {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (φ : (Fin d → ℝ) → SqMat d)
    (x : Fin n → KSMean.Row d) (i : Fin n) (z : SqMat d) :
    0 ≤ psiRowG D B φ β γ x i z ∧
      psiRowG D B φ β γ x i z ≤ (1 / (2 * (n : ℝ))) *
        (∑ j, (TighterWindow.frobPair (hybRowsG φ x i j) 1) ^ 2 +
          (TighterWindow.frobPair z 1) ^ 2) + β * 2 * (frobRidge (1 : SqMat d) / 2) := by
  have h0 := phiD_nonneg (n := n) hD1 hB0 hβ hγ (Function.update (hybRowsG φ x i) i z)
  have h1 := phiD_le_anchor (n := n) hD1 hB0 hB1 hβ hγ (Function.update (hybRowsG φ x i) i z)
  refine ⟨h0, h1.trans ?_⟩
  unfold objF
  simp only [zero_sub, neg_sq, zero_pow (two_ne_zero), add_zero]
  have hsum : ∑ j, (TighterWindow.frobPair (Function.update (hybRowsG φ x i) i z j) 1) ^ 2 ≤
      ∑ j, (TighterWindow.frobPair (hybRowsG φ x i j) 1) ^ 2 + (TighterWindow.frobPair z 1) ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase (s := Finset.univ) (a := i)
        (f := fun j => (TighterWindow.frobPair (hybRowsG φ x i j) 1) ^ 2) (Finset.mem_univ i)]
    simp only [Function.update_self]
    have : ∑ j ∈ Finset.univ.erase i,
        (TighterWindow.frobPair (Function.update (hybRowsG φ x i) i z j) 1) ^ 2 =
        ∑ j ∈ Finset.univ.erase i, (TighterWindow.frobPair (hybRowsG φ x i j) 1) ^ 2 :=
      Finset.sum_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [this]
    nlinarith [sq_nonneg (TighterWindow.frobPair (hybRowsG φ x i i) 1)]
  have hc : 0 ≤ 1 / (2 * (n : ℝ)) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hsum hc]

theorem integrable_psiRowG_of {μ : Measure (SqMat d)} [IsProbabilityMeasure μ]
    (hg : GenData D B (stdGaussianPoint d) quadFeature) {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (x : Fin n → KSMean.Row d) (i : Fin n)
    (hI : Integrable (fun z => (TighterWindow.frobPair z 1) ^ 2) μ) :
    Integrable (psiRowG D B quadFeature β γ x i) μ := by
  set c0 := ∑ j, (TighterWindow.frobPair (hybRowsG quadFeature x i j) 1) ^ 2
  refine (((integrable_const c0).add hI).const_mul (1 / (2 * (n : ℝ))) |>.add
    (integrable_const (β * 2 * (frobRidge (1 : SqMat d) / 2)))).mono'
    (measurable_psiRowG hg hβ hγ x i).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
  obtain ⟨h0, h1⟩ := psiRowG_le hg.one_mem hg.nonneg hg.at_one hβ hγ quadFeature x i z
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  exact h1

theorem integrable_psiRowG_lawW (hd : 0 < d) (hg : GenData D B (stdGaussianPoint d) quadFeature)
    {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (x : Fin n → KSMean.Row d) (i : Fin n) :
    Integrable (psiRowG D B quadFeature β γ x i) (lawWg (stdGaussianPoint d) quadFeature) :=
  integrable_psiRowG_of hg hβ hγ x i
    ((r2_lawW hd Matrix.isHermitian_one 0).1.congr (Filter.Eventually.of_forall fun z => by simp))

theorem integrable_psiRowG_lawG (hg : GenData D B (stdGaussianPoint d) quadFeature)
    {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (x : Fin n → KSMean.Row d) (i : Fin n) :
    Integrable (psiRowG D B quadFeature β γ x i) (KSMean.lawG d) :=
  integrable_psiRowG_of hg hβ hγ x i
    ((r2_lawG Matrix.isHermitian_one 0).1.congr (Filter.Eventually.of_forall fun z => by simp))

end EllipsoidFitting.TighterWindow.KSRowInputA10
