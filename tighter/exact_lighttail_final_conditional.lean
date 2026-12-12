import Mathlib
import tighter.exact_tower_conditional
import tighter.exact_upper_uniform_conditional
import tighter.exact_lighttail_uniform

/-!
# Light-tail corollaries with the discharged pieces removed (worker A11)

KS Proposition 3.4 now rests only on:
* `ALPTJ33` (A04: ALPTJ Theorem 3.3, giving `KSFrobUpperHyp` and the upper bound (45)), and
* `NucCoveringHyp` (A12's form of KS Lemma 3.10, the nuclear-ball covering).
The fixed-pair bound KS (61) is A12's `ksFixedPairUniform_of_hyps`.
-/

open Filter Topology

namespace EllipsoidFitting.TighterWindow

/-- **Uniform KS Proposition 3.4** (A08's `KSLightTailUniform`) from `ALPTJ33` and the covering
hypothesis: there are `K, γ > 0` such that it holds for every `C0 > 0`. -/
theorem ksLightTailUniform_of_alptj_cov (hA : ALPTJ33) (hcov : NucCoveringHyp) :
    ∃ Cu K γ : ℝ, 0 < Cu ∧ 0 < K ∧ 0 < γ ∧ Stretch.KSUpperUniform Cu ∧
      ∀ C0 : ℝ, 0 < C0 → Stretch.KSLightTailUniform K γ C0 := by
  obtain ⟨Cu, hCu, hup⟩ := ksUpperUniform_of_alptj hA
  obtain ⟨K, γ, τ, hK, hγ, hτ, hfp⟩ :=
    ksFixedPairUniform_of_hyps (ksFrobUpperHyp_of_alptj hA) hcov hCu
  exact ⟨Cu, K, γ, hCu, hK, hγ, hup, fun C0 hC0 =>
    ksLightTailUniform_of_fixedPair hCu hγ hτ hup hfp hC0⟩

/-- `KSLightTailHyp m` for every `m ≤ 3d²/10`, from `ALPTJ33` and the covering hypothesis. -/
theorem ksLightTailHyp_of_alptj_cov (hA : ALPTJ33) (hcov : NucCoveringHyp) {m : ℕ → ℕ}
    (hm : ∀ᶠ d in atTop, (m d : ℝ) ≤ 3 * (d : ℝ) ^ 2 / 10) : KSLightTailHyp m :=
  ksLightTailHyp_of_fixedPair (le_sq_of_le_three_tenths hm) (ksUpperHyp_of_alptj' hA hm)
    (ksFixedPairHyp_of_hyps (ksFrobUpperHyp_of_alptj hA) hcov hm)

theorem eventually_mMinus_le_three_tenths (K : ℝ) :
    ∀ᶠ d : ℕ in atTop, (mMinus (fK K) d : ℝ) ≤ 3 * (d : ℝ) ^ 2 / 10 :=
  (eventually_mMinus_mem (tendsto_fK K)).mono fun _ h => h.2

/-- **Lower side** with `KSLightTailHyp` replaced by `KSFrobUpperHyp` + `NucCoveringHyp`. -/
theorem lower_tendsto_one_final4_frob_cov {K Cm n0 : ℝ} (hK : 0 < K) (hCm : 0 ≤ Cm)
    (hmean : LowerKSMeanInput Cm n0) (hup : KSUpperHyp (mMinus (fK K)))
    (h44 : KS44Hyp (mMinus (fK K))) (hF : KSFrobUpperHyp) (hcov : NucCoveringHyp)
    (n : ℕ → ℕ) (hn : ∀ᶠ d in atTop, (n d : ℝ) ≤ (1 - fK K d) * center d) :
    Tendsto (fun d => fitProb d (n d)) atTop (𝓝 1) :=
  lower_tendsto_one_final4_lighttail hK hCm hmean hup h44
    (ksFixedPairHyp_of_hyps hF hcov (eventually_mMinus_le_three_tenths K)) n hn

/-- **Lower side** with `KSUpperHyp` and `KSLightTailHyp` replaced by `ALPTJ33` +
`NucCoveringHyp`. -/
theorem lower_tendsto_one_final4_alptj_cov {K Cm n0 : ℝ} (hK : 0 < K) (hCm : 0 ≤ Cm)
    (hmean : LowerKSMeanInput Cm n0) (hA : ALPTJ33) (h44 : KS44Hyp (mMinus (fK K)))
    (hcov : NucCoveringHyp)
    (n : ℕ → ℕ) (hn : ∀ᶠ d in atTop, (n d : ℝ) ≤ (1 - fK K d) * center d) :
    Tendsto (fun d => fitProb d (n d)) atTop (𝓝 1) :=
  lower_tendsto_one_final4 hK hCm hmean (ksUpperHyp_of_alptj' hA (eventually_mMinus_le_three_tenths K))
    h44 (ksLightTailHyp_of_alptj_cov hA hcov (eventually_mMinus_le_three_tenths K)) n hn

end EllipsoidFitting.TighterWindow
