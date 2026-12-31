import Mathlib

/-! # Concentration from two frequencies

If the second observable agrees up to a vanishing error with the fourth
power of the first, convergence of their means to c and c⁴ gives equality
in Jensen's inequality in the limit. A quadratic lower bound on the tangent
gap makes this quantitative.
-/

open Filter MeasureTheory Set
open scoped Topology
namespace EllipsoidFitting.CriticalCLT.PilotWidth

private lemma fourth_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (R S : Ω → ℝ) (c : ℝ)
    (hr : Measurable R) (hs : Measurable S) (hrb : ∀ ω, |R ω| ≤ 1) (hsb : ∀ ω, |S ω| ≤ 1)
    {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε) :
    2 * c^2 * δ^2 * μ.real {ω | δ ≤ |R ω - c|} ≤
      (∫ ω, S ω ∂μ) - c^4 - 4 * c^3 * ((∫ ω, R ω ∂μ) - c) +
        ε + 2 * μ.real {ω | ε ≤ |S ω - R ω ^ 4|} := by
  let A := {ω | δ ≤ |R ω - c|}
  let B := {ω | ε ≤ |S ω - R ω ^ 4|}
  have ha : MeasurableSet A := measurableSet_le measurable_const (hr.sub_const _).abs
  have hb : MeasurableSet B := measurableSet_le measurable_const (hs.sub (hr.pow_const _)).abs
  have hi : Integrable R μ := Integrable.of_bound hr.aestronglyMeasurable 1
    (.of_forall fun ω => (Real.norm_eq_abs _).le.trans (hrb ω))
  have hj : Integrable S μ := Integrable.of_bound hs.aestronglyMeasurable 1
    (.of_forall fun ω => (Real.norm_eq_abs _).le.trans (hsb ω))
  have hp (ω : Ω) : A.indicator (fun _ => 2 * c^2 * δ^2) ω ≤
      S ω - c^4 - 4 * c^3 * (R ω - c) + ε + B.indicator (fun _ => 2) ω := by
    have h₁ : A.indicator (fun _ => 2 * c^2 * δ^2) ω ≤ 2 * c^2 * (R ω-c)^2 := by
      by_cases h : ω ∈ A
      · rw [indicator_of_mem h, ← sq_abs (R ω-c)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le h _) (by positivity)
      rw [indicator_of_notMem h]
      positivity
    have h₂ : R ω ^ 4 ≤ S ω + ε + B.indicator (fun _ => 2) ω := by
      by_cases h : ω ∈ B
      · rw [indicator_of_mem h]
        have hr₄ := pow_le_pow_left₀ (abs_nonneg _) (hrb ω) 4
        rw [Even.pow_abs (by decide : Even 4)] at hr₄
        linarith only [hr₄, he, (abs_le.mp (hsb ω)).1]
      rw [indicator_of_notMem h]
      change ¬ ε ≤ |S ω - R ω ^ 4| at h
      linarith only [(abs_lt.mp (lt_of_not_ge h)).1]
    linarith only [h₁, h₂, sq_nonneg ((R ω+c)*(R ω-c))]
  have hu := hj.sub' (integrable_const (c^4))
  have hv := (hi.sub' (integrable_const c)).const_mul (4 * c^3)
  have hn := (integrable_const (μ := μ) (2 : ℝ)).indicator hb
  have h := integral_mono ((integrable_const (μ := μ) (2 * c^2 * δ^2)).indicator ha)
    (((hu.sub' hv).add (integrable_const ε)).add hn) hp
  rw [integral_indicator_const _ ha, integral_add' ((hu.sub' hv).add (integrable_const ε)) hn,
    integral_indicator_const _ hb, integral_add' (hu.sub' hv) (integrable_const _),
    integral_sub hu hv, integral_sub hj (integrable_const _), integral_const_mul,
    integral_sub hi (integrable_const _)] at h
  simpa only [smul_eq_mul, integral_const, probReal_univ, one_mul, mul_comm (μ.real A),
    mul_comm (μ.real B)] using h

/-- The two frequencies identify the realized variance in probability.
Paper: Companion Proposition 8.3, diagonal case. -/
theorem fourth_concentration {Ω : ℕ → Type*} [∀ d, MeasurableSpace (Ω d)]
    (μ : ∀ d, Measure (Ω d)) [∀ d, IsProbabilityMeasure (μ d)]
    (R S : ∀ d, Ω d → ℝ) {c : ℝ} (hc : 0 < c)
    (hr : ∀ d, Measurable (R d)) (hs : ∀ d, Measurable (S d))
    (hrb : ∀ d ω, |R d ω| ≤ 1) (hsb : ∀ d ω, |S d ω| ≤ 1)
    (hrc : Tendsto (fun d => ∫ ω, R d ω ∂μ d) atTop (𝓝 c))
    (hsc : Tendsto (fun d => ∫ ω, S d ω ∂μ d) atTop (𝓝 (c^4)))
    (h : ∀ δ > 0, Tendsto (fun d => (μ d).real {ω | δ ≤ |S d ω - R d ω ^ 4|}) atTop (𝓝 0)) :
    ∀ δ > 0, Tendsto (fun d => (μ d).real {ω | δ ≤ |R d ω - c|}) atTop (𝓝 0) := by
  intro δ hd
  refine tendsto_order.2 ⟨fun _ hb => .of_forall fun _ => hb.trans_le measureReal_nonneg,
    fun b hb => ?_⟩
  let ε := c^2 * δ^2 * b
  have he : 0 < ε := by unfold ε; positivity
  have ht := (((hsc.sub_const (c^4)).sub ((hrc.sub_const c).const_mul (4 * c^3))).add_const ε).add
    ((h ε he).const_mul 2)
  simp only [sub_self, mul_zero, zero_add, add_zero] at ht
  have ha : ε < 2 * c^2 * δ^2 * b := by unfold ε at *; linarith only [he]
  filter_upwards [ht.eventually_lt_const ha] with d h'
  exact lt_of_mul_lt_mul_left
    ((fourth_bound (μ d) (R d) (S d) c (hr d) (hs d) (hrb d) (hsb d) hd he).trans_lt h')
    (by positivity)

end EllipsoidFitting.CriticalCLT.PilotWidth
