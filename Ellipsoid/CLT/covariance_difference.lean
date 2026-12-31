import Ellipsoid.CLT.covariance_cut

/-! # Covariance transfer for the difference of two systems

Take the same probe and fresh row for both systems. The variance of the
energy difference plus the accumulated variance of the loss difference
has drift −4(1−q)² up to the local error and a correction for unequal radii.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace EllipsoidFitting.CriticalCLT.CovarianceCut
open TighterWindow

variable {d : ℕ}

/-! ## Integrability of the covariance after a common cut -/

section Integrability

open private first_preserving from Ellipsoid.CLT.covariance_cut

lemma probeCov_cut_integrable {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1)
    (a b : ℝ) (K M : SectionCone (MatE d)) :
    Integrable (fun g => probeCov c (K.cut (Level.rowVector a g))
      (M.cut (Level.rowVector b g))) (standardPointLaw d) := by
  have hf := cut_lp K a first_preserving
  have hg := cut_lp M b (mix_preserving hc)
  have hi := fiber_covariance (μ := standardPointLaw d) (ν := probes d) hf hg
  unfold probeCov
  exact hi

end Integrability

/-! ## The difference variance and its drift -/

/-- Conditional variance of the difference of the two energies at the same probe.
Paper: Companion Proposition 8.3, two systems. -/
def gap (K M : SectionCone (MatE d)) :=
  Var[fun g => K.energy g - M.energy g; stdGaussian (MatE d)]

lemma gap_nonneg (K M : SectionCone (MatE d)) : 0 ≤ gap K M :=
  variance_nonneg _ _

theorem gap_eq (K M : SectionCone (MatE d)) :
    gap K M = probeCov 1 K K + probeCov 1 M M - 2 * probeCov 1 K M := by
  rw [gap, variance_fun_sub (energy_lp K) (energy_lp M), probeCov_one, probeCov_one,
    probeCov_one, covariance_self (energy_lp K).aemeasurable,
    covariance_self (energy_lp M).aemeasurable]
  ring

lemma gap_cut_integrable (a b : ℝ) (K M : SectionCone (MatE d)) :
    Integrable (fun g => gap (K.cut (Level.rowVector a g))
      (M.cut (Level.rowVector b g))) (standardPointLaw d) := by
  simp_rw [gap_eq]
  have hi := probeCov_cut_integrable (d := d) (c := 1) (by simp)
  exact ((hi a a K K).fun_add (hi b b M M)).sub' ((hi a b K M).const_mul _)

/-- The predictable change in the variance of the difference, compensated
by the variance of the new loss difference, is the sum of the two diagonal
changes less twice the cross term.
Paper: Companion Proposition 8.3, two systems. -/
theorem gap_step (a b : ℝ) (K M : SectionCone (MatE d)) :
    (∫ g, gap (K.cut (Level.rowVector a g)) (M.cut (Level.rowVector b g))
        ∂standardPointLaw d) - gap K M +
      Var[fun g => dimensionLoss a K g - dimensionLoss b M g; standardPointLaw d] =
    step 1 a a K K + step 1 b b M M - 2 * step 1 a b K M := by
  have hi := probeCov_cut_integrable (d := d) (c := 1) (by simp)
  have hk := dimensionLoss_lp K a
  have hm := dimensionLoss_lp M b
  simp_rw [gap_eq, step]
  rw [integral_sub ((hi a a K K).fun_add (hi b b M M)) ((hi a b K M).const_mul 2),
    integral_add (hi a a K K) (hi b b M M), integral_const_mul, variance_fun_sub hk hm,
    covariance_self hk.aemeasurable, covariance_self hm.aemeasurable]
  ring

/-- The errors of the two diagonal and the cross terms, including the
correction for unequal radii. -/
def diffError (a b : ℝ) (K M : SectionCone (MatE d)) :=
  localError 1 a a K K + localError 1 b b M M + 2 * localError 1 a b K M +
    4 * |(radius M / radius K + radius K / radius M - 2) * overlap 1 K M|

/-- The common-probe drift is −4(1−q)² up to the stated error.
Paper: Companion Proposition 8.3, two systems. -/
theorem gap_step_bound (a b : ℝ) {K M : SectionCone (MatE d)}
    (hd : 0 < d) (hk : 0 < K.dimension) (hm : 0 < M.dimension) :
    |(∫ g, gap (K.cut (Level.rowVector a g)) (M.cut (Level.rowVector b g))
        ∂standardPointLaw d) - gap K M +
      Var[fun g => dimensionLoss a K g - dimensionLoss b M g; standardPointLaw d] +
      4 * (1 - overlap 1 K M)^2| ≤ diffError a b K M := by
  rw [gap_step]
  exact step_diff_bound a b hd hk hm

/-- Dropping the nonpositive drift gives the bound used for summation.
Paper: Companion Proposition 8.3, two systems. -/
theorem gap_step_le (a b : ℝ) {K M : SectionCone (MatE d)}
    (hd : 0 < d) (hk : 0 < K.dimension) (hm : 0 < M.dimension) :
    (∫ g, gap (K.cut (Level.rowVector a g)) (M.cut (Level.rowVector b g))
        ∂standardPointLaw d) - gap K M +
      Var[fun g => dimensionLoss a K g - dimensionLoss b M g; standardPointLaw d] ≤
    diffError a b K M :=
  (le_add_of_nonneg_right (by positivity)).trans (le_of_abs_le (gap_step_bound a b hd hk hm))

end EllipsoidFitting.CriticalCLT.CovarianceCut
