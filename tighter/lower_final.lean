import Mathlib
import tighter.lower_conditional
import tighter.lower_exactifier
import tighter.lower_hw
import tighter.gaussian_design
import tighter.gaussian_rotation

/-!
# Lower (SAT) side with the canonical Gaussian reference law (worker A03)

The reference-feature law is fixed to A04's canonical design (`tighter/gaussian_design.lean`,
`tighter/gaussian_rotation.lean`): `refFeatureSample d n` is the pushforward of
`designMeasure (MatE d) n` (i.i.d. `stdGaussian` on `d × d` matrices with the Frobenius inner
product) under `featG`, `G_i = √(2/d) (X_i + X_iᵀ)/2` (diagonal variance `2/d`, off-diagonal
variance `1/d`, i.e. covariance `(2/d) Id` on `Sym_d`).

The leave-one-out Hanson–Wright hypothesis is discharged (`looHansonWrightHyp_lowerK`) and the
exactifier hypothesis is replaced by the KS Section 3 sub-lemmas (`ksExactifierHyp_of_subLemmas`).
Remaining named hypotheses of `lower_tendsto_one_final`:
`KSBoxComparisonHyp`, `GaussianWitnessHyp` (both for the canonical law), `KSDualityLemma`,
`KSUpperHyp`, `KSSparseHyp`, `KSLightTailHyp`.
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace EllipsoidFitting.TighterWindow

open EllipsoidFitting

theorem measurable_featG (d n : ℕ) : Measurable fun X : Fin n → MatE d => featG X := by
  refine measurable_pi_iff.mpr fun i => ?_
  apply Continuous.measurable
  unfold featG symPart
  have : Continuous fun X : Fin n → MatE d => toMat (X i) :=
    continuous_toMat.comp (continuous_apply i)
  fun_prop

/-- The canonical Gaussian reference-feature law: `featG` of A04's i.i.d. design. -/
noncomputable def refFeatureSample (d n : ℕ) : Measure (Fin n → Mat d) :=
  (designMeasure (MatE d) n).map fun X => featG X

instance refFeatureSample.isProbabilityMeasure (d n : ℕ) :
    IsProbabilityMeasure (refFeatureSample d n) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_featG d n).aemeasurable).mpr inferInstance

theorem eventually_mMinus_pos (K : ℝ) : ∀ᶠ d : ℕ in atTop, 0 < mMinus (fK K) d := by
  filter_upwards [eventually_mMinus_mem (tendsto_fK K), eventually_ge_atTop 1] with d h hd
  have : (0 : ℝ) < (d : ℝ) ^ 2 / 5 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    positivity
  exact_mod_cast this.trans_le h.1

/-- **Lower side of the `f_K` window, every `K > 0`, with the reference law fixed.** -/
theorem lower_tendsto_one_final {K : ℝ} (hK : 0 < K)
    (hcmp : KSBoxComparisonHyp (mMinus (fK K)) betaL (lowerBoxK K)
      (fun d => refFeatureSample d (mMinus (fK K) d)))
    (hwit : GaussianWitnessHyp (mMinus (fK K)) (lowerBoxK K)
      (fun d => refFeatureSample d (mMinus (fK K) d)))
    (hdual : KSDualityLemma) (hup : KSUpperHyp (mMinus (fK K)))
    (hsp : KSSparseHyp (mMinus (fK K))) (hlt : KSLightTailHyp (mMinus (fK K)))
    (n : ℕ → ℕ) (hn : ∀ᶠ d in atTop, (n d : ℝ) ≤ (1 - fK K d) * center d) :
    Tendsto (fun d => fitProb d (n d)) atTop (𝓝 1) :=
  lower_tendsto_one_conditional hK (fun d => refFeatureSample d (mMinus (fK K) d))
    (fun _ => inferInstance) hcmp hwit (looHansonWrightHyp_lowerK hK)
    (ksExactifierHyp_of_subLemmas (eventually_mMinus_pos K) hdual hup hsp hlt) n hn

end EllipsoidFitting.TighterWindow
