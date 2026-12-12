import Mathlib

/-!
# Probability steps of the comparison: Chebyshev (KS (27)) and the anchor Markov bound

* `prob_abs_sub_ge_le_of_mean_var`: from a mean comparison `|EX - EY| ≤ A` (KS (25)) and the
  variances (KS (26)), Chebyshev gives `P(|X - Y| ≥ A + t) ≤ 4 (Var X + Var Y)/t²` (KS (27), with
  the explicit constant 4).
* `prob_ge_le_of_integral_le`: Markov's inequality in the form used for the anchor term
  `ε (F_W(I,0;β) + F_G(I,0;β))`.
* `prob_assembly`: the union bound combining both, for any pointwise inequality
  `U ≤ V + Y + c₀` (instantiated with KS (29)).

All statements are proved; the inputs (25), (26) and the anchor expectation are hypotheses of these
implications, discharged (conditionally) in `tighter/comparison_conditional.lean`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace EllipsoidFitting.TighterWindow

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Chebyshev step (KS (27) from (25)-(26)): `P(A + t ≤ |X - Y|) ≤ 4 (Var X + Var Y) / t²`. -/
theorem prob_abs_sub_ge_le_of_mean_var [IsFiniteMeasure μ] {X Y : Ω → ℝ} (hX : MemLp X 2 μ)
    (hY : MemLp Y 2 μ) {A t : ℝ} (hA : |μ[X] - μ[Y]| ≤ A) (ht : 0 < t) :
    μ {ω | A + t ≤ |X ω - Y ω|} ≤
      ENNReal.ofReal (4 * (variance X μ + variance Y μ) / t ^ 2) := by
  have ht2 : 0 < t / 2 := by linarith
  have hsub : {ω | A + t ≤ |X ω - Y ω|} ⊆
      {ω | t / 2 ≤ |X ω - μ[X]|} ∪ {ω | t / 2 ≤ |Y ω - μ[Y]|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra hc
    push Not at hc
    have : |X ω - Y ω| ≤ |X ω - μ[X]| + |μ[X] - μ[Y]| + |Y ω - μ[Y]| := by
      calc |X ω - Y ω| = |(X ω - μ[X]) + (μ[X] - μ[Y]) - (Y ω - μ[Y])| := by ring_nf
        _ ≤ |(X ω - μ[X]) + (μ[X] - μ[Y])| + |Y ω - μ[Y]| := abs_sub _ _
        _ ≤ _ := by gcongr; exact abs_add_le _ _
    linarith [hc.1, hc.2]
  calc μ {ω | A + t ≤ |X ω - Y ω|}
      ≤ μ ({ω | t / 2 ≤ |X ω - μ[X]|} ∪ {ω | t / 2 ≤ |Y ω - μ[Y]|}) := measure_mono hsub
    _ ≤ μ {ω | t / 2 ≤ |X ω - μ[X]|} + μ {ω | t / 2 ≤ |Y ω - μ[Y]|} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (variance X μ / (t / 2) ^ 2) + ENNReal.ofReal (variance Y μ / (t / 2) ^ 2) :=
        add_le_add (meas_ge_le_variance_div_sq hX ht2) (meas_ge_le_variance_div_sq hY ht2)
    _ = ENNReal.ofReal (4 * (variance X μ + variance Y μ) / t ^ 2) := by
        rw [← ENNReal.ofReal_add (by have := variance_nonneg X μ; positivity)
          (by have := variance_nonneg Y μ; positivity)]
        congr 1
        field_simp
        ring

/-- Markov step: if `Y ≥ 0` a.e. is integrable with `E Y ≤ M` and `h > 0`, then
`P(h ≤ Y) ≤ M / h`. -/
theorem prob_ge_le_of_integral_le [IsFiniteMeasure μ] {Y : Ω → ℝ} (hY0 : 0 ≤ᵐ[μ] Y)
    (hYi : Integrable Y μ) {M h : ℝ} (hM : ∫ ω, Y ω ∂μ ≤ M) (hh : 0 < h) :
    μ {ω | h ≤ Y ω} ≤ ENNReal.ofReal (M / h) := by
  have hmk := mul_meas_ge_le_integral_of_nonneg hY0 hYi h
  have hreal : μ.real {ω | h ≤ Y ω} ≤ M / h := by
    rw [le_div_iff₀ hh, mul_comm]; linarith
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ {ω | h ≤ Y ω})]
  exact ENNReal.ofReal_le_ofReal hreal

/-- Union-bound assembly: if `U ≤ V + Y + c₀` pointwise, then
`P(a + h + c₀ ≤ U) ≤ P(a ≤ V) + P(h ≤ Y)`. -/
theorem prob_assembly {U V Y : Ω → ℝ} {a h c₀ : ℝ} (hpt : ∀ ω, U ω ≤ V ω + Y ω + c₀) :
    μ {ω | a + h + c₀ ≤ U ω} ≤ μ {ω | a ≤ V ω} + μ {ω | h ≤ Y ω} := by
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro ω hω
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
  by_contra hc
  push Not at hc
  linarith [hpt ω, hc.1, hc.2]

/-- The full probability bound of the raw comparison, from (25), (26), the anchor expectation and
the pointwise barrier-removal inequality (29):
`P(A + t + h + c₀ ≤ |Φ_W - Φ_G|) ≤ 4(Var Φ_W^B + Var Φ_G^B)/t² + M/h`. -/
theorem prob_raw_comparison [IsFiniteMeasure μ] {PW PG XW XG Y : Ω → ℝ} {A t h c₀ M : ℝ}
    (hXW : MemLp XW 2 μ) (hXG : MemLp XG 2 μ) (hmean : |μ[XW] - μ[XG]| ≤ A) (ht : 0 < t)
    (hY0 : 0 ≤ᵐ[μ] Y) (hYi : Integrable Y μ) (hM : ∫ ω, Y ω ∂μ ≤ M) (hh : 0 < h)
    (hpt : ∀ ω, |PW ω - PG ω| ≤ |XW ω - XG ω| + Y ω + c₀) :
    μ {ω | A + t + h + c₀ ≤ |PW ω - PG ω|} ≤
      ENNReal.ofReal (4 * (variance XW μ + variance XG μ) / t ^ 2) + ENNReal.ofReal (M / h) :=
  (prob_assembly (a := A + t) hpt).trans
    (add_le_add (prob_abs_sub_ge_le_of_mean_var hXW hXG hmean ht)
      (prob_ge_le_of_integral_le hY0 hYi hM hh))

end EllipsoidFitting.TighterWindow
