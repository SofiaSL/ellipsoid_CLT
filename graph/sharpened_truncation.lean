import graph.orbit_equality
import graph.truncation_variance
import graph.uniform_cutoff
import graph.universal.mass
import quantitative.rounding_asymptotics

/-!
# Sharpened truncation

This module collects the following parts, each in its own section:

- `retained_mass`: Exact retained leading variance and one shared size cutoff
- `sharpened_truncation`: A common hereditary graph truncation for the sharpened construction
-/

/-! ## `retained_mass` -/

section

/-!
# Exact retained leading variance and one shared size cutoff

Completing the proper graph fiber turns the orientation count into an
equality (`proper_finset_iso_row_eq`), so a proper coefficient vector that is
constant on graph-isomorphism fibers has exactly its ordered squared mass as
leading variance (`leadingVariance_eq_of_iso_invariant`). The retained vector
has this property, so its leading variance equals the scalar retained mass
(`retained_leadingVariance_eq`); at critical calibration this is the finite
total-size generating function (`retained_leadingVariance_eq_pgf`).

A single linear size cutoff then works for the positive activation and all
its admissible dual rescalings (`joint_retained_leadingVariance_of_uniform`).
Integer primal calibration adds only the explicit linear-size rounding defect.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph
open Quantitative BipartiteShape

namespace Cactus

/-- Completing the proper graph fiber gives the exact covariance row sum. -/
theorem leadingCovariance_row_eq (γ : ℝ) (t : DerivationTree) (s : Finset DerivationTree)
    (hs : ∀ u ∈ s, Proper u)
    (hfull : ∀ u, Proper u → Nonempty (Iso (encode t).toShape (encode u).toShape) → u ∈ s) :
    (∑ u ∈ s, leadingCovariance γ t u) = γ ^ t.cost := by
  rw [sum_leadingCovariance, proper_finset_iso_row_eq t s hs hfull]
  push_cast
  rw [← mul_pow]
  congr 1
  ring

end Cactus

namespace ProperRecursion

/-- A proper coefficient vector constant on actual graph-isomorphism fibers
has exactly its ordered squared mass as its leading paired-label variance.

Paper: Quantitative-sharpening note §6: leading variance and normalization. -/
theorem leadingVariance_eq_of_iso_invariant (γ : ℝ) (f : DerivationTree →₀ ℝ)
    (hp : ∀ t ∈ f.support, Cactus.Proper t)
    (hc : ∀ t u, Cactus.Proper t → Cactus.Proper u →
      Iso (Cactus.encode t).toShape (Cactus.encode u).toShape → f t = f u) :
    leadingVariance γ f = ∑ t ∈ f.support, γ ^ t.cost * (f t) ^ 2 := by
  unfold leadingVariance
  apply Finset.sum_congr rfl
  intro t ht
  have hclosed : ∀ u, Cactus.Proper u →
      Nonempty (Iso (Cactus.encode t).toShape (Cactus.encode u).toShape) → u ∈ f.support := by
    intro u hu ⟨e⟩
    apply Finsupp.mem_support_iff.mpr
    rw [← hc t u (hp t ht) hu e]
    exact Finsupp.mem_support_iff.mp ht
  calc
    _ = ∑ u ∈ f.support, (f t) ^ 2 * Cactus.leadingCovariance γ t u := by
      apply Finset.sum_congr rfl
      intro u hu
      by_cases he : Nonempty (Iso (Cactus.encode t).toShape (Cactus.encode u).toShape)
      · obtain ⟨e⟩ := he
        rw [← hc t u (hp t ht) (hp u hu) e]
        ring
      · have hz : Fintype.card (Iso (Cactus.encode t).toShape (Cactus.encode u).toShape) = 0 :=
          Fintype.card_eq_zero_iff.mpr ⟨fun e => he ⟨e⟩⟩
        simp [Cactus.leadingCovariance, hz]
    _ = (f t) ^ 2 * ∑ u ∈ f.support, Cactus.leadingCovariance γ t u := by
      rw [Finset.mul_sum]
    _ = γ ^ t.cost * (f t) ^ 2 := by
      rw [Cactus.leadingCovariance_row_eq γ t f.support hp hclosed]
      ring

/-- Exact retained normalization, with no graph-fiber or orientation-count
hypothesis: those are consequences of concrete cactus reconstruction.

Paper: Quantitative-sharpening note §6: leading variance and normalization. -/
theorem retained_leadingVariance_eq (b : ℕ → ℝ) (L D S : ℕ) (hlinear : b 1 = 0) (γ : ℝ) :
    leadingVariance γ (retained b L D S) =
      ∑ t ∈ (retained b L D S).support, γ ^ t.cost * (retained b L D S t) ^ 2 := by
  apply leadingVariance_eq_of_iso_invariant γ _ (retained_support_proper b L D S hlinear)
  intro t u ht hu e
  exact Cactus.retainedCoefficient_eq_of_iso ht hu e b L D S

/-- At critical calibration, the leading matrix variance is exactly the
finite scalar total-size generating function.

Paper: Quantitative-sharpening note §6: leading variance and normalization. -/
theorem retained_leadingVariance_eq_pgf (b : ℕ → ℝ) (L D S : ℕ) (hlinear : b 1 = 0)
    (hA : 0 < ∑ j : Fin (D + 1), b j.val ^ 2) {γ : ℝ}
    (hcrit : γ * (∑ j : Fin (D + 1), b j.val ^ 2) = 1 - γ) :
    leadingVariance γ (retained b L D S) =
      ((OffspringLaw.ofSquaredCoefficients (fun j : Fin (D + 1) => b j.val) hA).retainedSizePolynomial
        (geometricCost γ L) S).eval 1 := by
  rw [retained_leadingVariance_eq b L D S hlinear γ]
  exact retained_squared_mass b L D S hA hcrit

/-- The dual leading variance is critically normalized for its own actual
coefficient vector at every admissible aspect ratio. -/
theorem dual_retained_leadingVariance_critical (K L S : ℕ) {γ : ℝ}
    (hγ : 0 < γ) (hγ1 : γ < 1)
    (hA : dualRatio γ * (∑ j, positiveLocalizedOffspringCoefficients K j ^ 2) ≤ 1)
    (hC : positiveLocalizedOffspringCoefficients K 0 ≠ 0) :
    leadingVariance γ (retained (dualActivationCoefficients K (dualRatio γ)) L (12 * K + 2) S) =
      ((dualOffspringLaw (positiveLocalizedOffspringCoefficients K) (dualRatio γ)
        (dualRatio_pos hγ hγ1) hA hC).retainedSizePolynomial (geometricCost γ L) S).eval 1 := by
  have hρ := dualRatio_pos hγ hγ1
  have hm := dualActivationCoefficients_mass K (dualRatio γ) hρ.le hA hC
  have hmass : 0 < ∑ j : Fin (12 * K + 2 + 1),
      dualActivationCoefficients K (dualRatio γ) j.val ^ 2 := by rw [hm]; exact hρ
  have hcrit : γ * (∑ j : Fin (12 * K + 2 + 1),
      dualActivationCoefficients K (dualRatio γ) j.val ^ 2) = 1 - γ := by
    rw [hm, dualRatio, mul_div_cancel₀ _ hγ.ne']
  rw [retained_leadingVariance_eq_pgf _ _ _ _ (dualActivationCoefficients_one K _) hmass hcrit,
    dualActivationCoefficients_law K _ hρ hA hC]

/-- Two-sided normalization of the primal and dual retained leading variances
from one shared scalar cutoff `localizedSizeCutoff C K`, so that retained-mass
and omitted-mass certificates use literally the same cutoff.

Paper: Quantitative-sharpening note §6: leading variance and normalization. -/
theorem joint_retained_leadingVariance_of_uniform (K : ℕ) (C r₀ ρ M : ℝ)
    (hr₀half : (1 / 2 : ℝ) ≤ r₀) (hr₀ : r₀ < 1)
    (hsubK : (positiveLocalizedOffspringLaw K).mean ≤ ρ ∧
      (positiveLocalizedOffspringLaw K).secondMoment ≤ 32)
    (hconstant : 0 < positiveLocalizedOffspringCoefficients K 0) (hK1 : 1 ≤ K)
    (hcutK : ∀ (D : ℕ) (p : OffspringLaw D), (D : ℝ) ≤ 14 * (K : ℝ) →
      p.mean ≤ ρ → p.secondMoment ≤ 32 → ∀ γ : ℝ, 0 ≤ γ → γ ≤ r₀ →
        1 - (p.retainedSizePolynomial (geometricCost γ K) (localizedSizeCutoff C K)).eval 1 ≤
          3 * (K : ℝ) ^ (-M)) :
    let S := localizedSizeCutoff C K
    let A := activationMass (fun x => (positiveLocalizedActivation K).eval x)
    (∀ d : ℕ, 0 < d → 2 * (1 + A) ≤ (d : ℝ) ^ 2 →
      1 - 3 * (K : ℝ) ^ (-M) - (S : ℝ) * (2 * (1 + A) / (d : ℝ) ^ 2) ≤
        leadingVariance (aspect d (calibratedSampleSize A d))
          (retained (primalActivationCoefficients K) K (12 * K + 2) S) ∧
      leadingVariance (aspect d (calibratedSampleSize A d))
          (retained (primalActivationCoefficients K) K (12 * K + 2) S) ≤ 1) ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ r₀ → dualRatio γ * A ≤ 1 →
      1 - 3 * (K : ℝ) ^ (-M) ≤
        leadingVariance γ (retained (dualActivationCoefficients K (dualRatio γ)) K (12 * K + 2) S) ∧
      leadingVariance γ (retained (dualActivationCoefficients K (dualRatio γ)) K (12 * K + 2) S) ≤ 1 := by
  dsimp only
  let S := localizedSizeCutoff C K
  let A := activationMass (fun x => (positiveLocalizedActivation K).eval x)
  have hA1 : 1 ≤ A := by
    have h := positiveLocalizedActivation_gap_nonneg K
    dsimp [A]
    linarith
  have hD : ((12 * K + 2 : ℕ) : ℝ) ≤ 14 * (K : ℝ) := by
    have hK1' : (1 : ℝ) ≤ K := by exact_mod_cast hK1
    push_cast
    linarith
  have hcrit0 : 0 ≤ 1 / (1 + A) := by positivity
  have hcritHalf : 1 / (1 + A) ≤ (1 / 2 : ℝ) := by
    apply (div_le_iff₀ (by linarith : 0 < 1 + A)).mpr
    linarith
  have hprimal := hcutK (12 * K + 2) (positiveLocalizedOffspringLaw K) hD
    hsubK.1 hsubK.2 (1 / (1 + A)) hcrit0 (hcritHalf.trans hr₀half)
  constructor
  · intro d hd hround
    have hrounding := primal_retained_mass_rounding_defect K K S hd hround
    dsimp only at hrounding
    rw [← retained_leadingVariance_eq _ _ _ _ (primalActivationCoefficients_one K)] at hrounding
    have hcal := calibratedSampleSize_subcritical (show 0 ≤ A by linarith) hd
    refine ⟨by dsimp [A, S] at hprimal hrounding ⊢; linarith, ?_⟩
    rw [retained_leadingVariance_eq _ _ _ _ (primalActivationCoefficients_one K)]
    apply retained_squared_mass_le_one _ _ _ _ (primalActivationCoefficients_mass_pos K) hcal.1
    simpa only [primalActivationCoefficients_mass] using hcal.2
  · intro γ hγ hγr hγA
    have hγ1 := hγr.trans_lt hr₀
    have hρ := dualRatio_pos hγ hγ1
    have hA : dualRatio γ * (∑ j, positiveLocalizedOffspringCoefficients K j ^ 2) ≤ 1 := by
      simpa only [positiveLocalizedOffspringCoefficients_mass] using hγA
    have hC0 := hconstant.ne'
    let p := dualOffspringLaw (positiveLocalizedOffspringCoefficients K) (dualRatio γ) hρ hA hC0
    have hm : p.mean ≤ ρ :=
      (dualOffspringLaw_mean_le _ _ hρ hA hC0
        (positiveLocalizedOffspringCoefficients_mass_pos K)).trans hsubK.1
    have hs : p.secondMoment ≤ 32 :=
      (dualOffspringLaw_secondMoment_le _ _ hρ hA hC0
        (positiveLocalizedOffspringCoefficients_mass_pos K)).trans hsubK.2
    have hd := hcutK (12 * K + 2) p hD hm hs γ hγ.le hγr
    have he := dual_retained_leadingVariance_critical K K S hγ hγ1 hA hC0
    have hu := p.retainedSize_mass_le_one (geometricCost γ K)
      (geometricCost_nonnegative hγ.le hγ1.le K)
      (by rw [geometricCost_eval_one]; exact sub_le_self _ (pow_nonneg hγ.le _)) S
    rw [he]
    exact ⟨by linarith, hu⟩

end ProperRecursion
end EllipsoidFitting.Graph

end

/-! ## `sharpened_truncation` -/

section

/-!
# A common hereditary graph truncation for the sharpened construction

The residual left by truncating the actual signed expansion at a size cutoff has
leading variance bounded by the universal omitted squared mass
(`residual_leadingVariance_le_omitted`, the first-exit variance certificate).

The same activation and the same fixed linear size cutoff give both signed
primal and dual graph certificates, together with their nearly unit leading
variances (`sharpened_hereditary_truncation`). All graph counting, omitted mass,
and first-exit cancellation are conclusions. Norm transfer remains the separate
original high-moment input.
-/

open Filter Topology
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.ProperRecursion
open Quantitative

/-- The ordered squared mass of the first-exit residual is bounded by the
universal omitted squared mass.

Paper: Quantitative-sharpening note §6 (i)–(vi): common certificate. -/
theorem residual_squared_mass_le_omitted (b : ℕ → ℝ) (L D S : ℕ)
    (hA : 0 < ∑ j : Fin (D + 1), b j.val ^ 2) {γ : ℝ} (hγ : 0 ≤ γ)
    (hcrit : γ * (∑ j : Fin (D + 1), b j.val ^ 2) ≤ 1 - γ) :
    (∑ t ∈ (residual b L D S).support, γ ^ t.cost * (residual b L D S t) ^ 2) ≤
      ∑' t : DerivationTree, if S < t.cost then
        γ ^ t.cost * (fullCoefficient b L D t) ^ 2 else 0 := by
  calc
    _ = ∑ t ∈ (residual b L D S).support, γ ^ t.cost * (fullCoefficient b L D t) ^ 2 := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [residual_apply_of_firstExit b L D S t (residual_support_firstExit b L D S t ht)]
    _ ≤ _ := finite_squared_mass_le_omitted_tsum b L D S hA hγ hcrit _ (by
      intro t ht
      have h := residual_support_firstExit b L D S t ht
      cases t
      exact h.1)

/-- The certificate consumed by the construction: the leading variance of the
first-exit residual is at most any bound `E` on the omitted squared mass.

Paper: Quantitative-sharpening note §6 (i)–(vi): common certificate. -/
theorem residual_leadingVariance_le_omitted (b : ℕ → ℝ) (L D S : ℕ)
    (hA : 0 < ∑ j : Fin (D + 1), b j.val ^ 2) (hlinear : b 1 = 0) {γ E : ℝ} (hγ : 0 ≤ γ)
    (hcrit : γ * (∑ j : Fin (D + 1), b j.val ^ 2) ≤ 1 - γ)
    (homitted : (∑' t : DerivationTree, if S < t.cost then
      γ ^ t.cost * (fullCoefficient b L D t) ^ 2 else 0) ≤ E) :
    leadingVariance γ (residual b L D S) ≤ E :=
  (leadingVariance_le _ (residual_support_proper b L D S hlinear) hγ).trans
    ((residual_squared_mass_le_omitted b L D S hA hγ hcrit).trans homitted)

/-- The joint, concrete version of the hereditary truncation lemma. The
rounding term occurs only in the integer-calibrated primal variance.

Paper: Quantitative-sharpening note §6 (i)–(vi): common certificate. -/
structure SharpenedTruncation (K : ℕ) (C M : ℝ) : Prop where
  primal : ∀ γ : ℝ, 0 ≤ γ → γ ≤ 3 / 4 →
    γ * activationMass (fun x => (positiveLocalizedActivation K).eval x) ≤ 1 - γ →
    ∀ L : ℕ, leadingVariance γ
      (residual (primalActivationCoefficients K) L (12 * K + 2) (localizedSizeCutoff C K)) ≤
        (K : ℝ) ^ (-M)
  dual : ∀ γ : ℝ, 0 < γ → γ ≤ 3 / 4 →
    dualRatio γ * activationMass (fun x => (positiveLocalizedActivation K).eval x) ≤ 1 →
    ∀ L : ℕ, leadingVariance γ (residual (dualActivationCoefficients K (dualRatio γ)) L
      (12 * K + 2) (localizedSizeCutoff C K)) ≤ (K : ℝ) ^ (-M)
  primalMass : ∀ d : ℕ, 0 < d →
    2 * (1 + activationMass (fun x => (positiveLocalizedActivation K).eval x)) ≤ (d : ℝ) ^ 2 →
    let A := activationMass (fun x => (positiveLocalizedActivation K).eval x)
    let S := localizedSizeCutoff C K
    1 - 3 * (K : ℝ) ^ (-M) - (S : ℝ) * (2 * (1 + A) / (d : ℝ) ^ 2) ≤
      leadingVariance (aspect d (calibratedSampleSize A d))
        (retained (primalActivationCoefficients K) K (12 * K + 2) S) ∧
    leadingVariance (aspect d (calibratedSampleSize A d))
      (retained (primalActivationCoefficients K) K (12 * K + 2) S) ≤ 1
  dualMass : ∀ γ : ℝ, 0 < γ → γ ≤ 3 / 4 →
    dualRatio γ * activationMass (fun x => (positiveLocalizedActivation K).eval x) ≤ 1 →
    let S := localizedSizeCutoff C K
    1 - 3 * (K : ℝ) ^ (-M) ≤
      leadingVariance γ (retained (dualActivationCoefficients K (dualRatio γ)) K (12 * K + 2) S) ∧
    leadingVariance γ (retained (dualActivationCoefficients K (dualRatio γ)) K (12 * K + 2) S) ≤ 1

/-- The decorated progeny bound at aspect ratio at most 3/4 and offspring mean
at most 8/9 gives the linear cutoff factor `16128 * (M + 1)` for a tail of order `K⁻ᴹ`. -/
theorem sharpened_hereditary_truncation_explicit {M : ℝ} (hM : 0 ≤ M) :
    ∀ᶠ K : ℕ in atTop, SharpenedTruncation K (16128 * (M + 1)) M := by
  let C : ℝ := 16128 * (M + 1)
  let ρ : ℝ := 8/9
  have hCeq : 448 * (M + 1) / ((1 - (3/4 : ℝ)) * (1 - ρ)) = C := by dsimp [ρ, C]; ring
  obtain ⟨_, hcut⟩ := uniform_offspring_cutoff_explicit
    (r₀ := 3/4) (ρ := ρ) (by norm_num) (by norm_num) (by norm_num [ρ]) (by norm_num [ρ]) hM
  rw [hCeq] at hcut
  have hsub := positiveLocalizedOffspringLaw_moment_bounds
  filter_upwards [hsub, hcut, positiveLocalizedOffspringCoefficients_zero_eventually_half,
    eventually_ge_atTop (1 : ℕ)] with K hsubK hcutK hhalf hK1
  have hconstant : 0 < positiveLocalizedOffspringCoefficients K 0 :=
    lt_of_lt_of_le (by norm_num) hhalf
  have hD : ((12 * K + 2 : ℕ) : ℝ) ≤ 14 * (K : ℝ) := by
    have hK1' : (1 : ℝ) ≤ K := by exact_mod_cast hK1
    push_cast
    linarith
  have hmass := joint_retained_leadingVariance_of_uniform K C (3 / 4) ρ M
    (by norm_num) (by norm_num) hsubK hconstant hK1
    (fun D p hd hm hs γ hγ hγr => (hcutK D p hd hm hs γ hγ hγr).1)
  refine ⟨?_, ?_, hmass.1, hmass.2⟩
  · intro γ hγ hγr hcrit L
    have hc : γ * (∑ j : Fin (12 * K + 2 + 1), primalActivationCoefficients K j.val ^ 2) ≤
        1 - γ := by simpa only [primalActivationCoefficients_mass] using hcrit
    apply residual_leadingVariance_le_omitted _ _ _ _ (primalActivationCoefficients_mass_pos K)
      (primalActivationCoefficients_one K) hγ hc
    apply omitted_full_squared_mass_le _ _ _ _ (primalActivationCoefficients_mass_pos K) hγ hc
    intro n
    rw [primalActivationCoefficients_law K, BoundedTree.omitted_sum_weight]
    exact (hcutK (12 * K + 2) (positiveLocalizedOffspringLaw K) hD hsubK.1 hsubK.2
      γ hγ hγr).2 L n
  · intro γ hγ hγr hcrit L
    have hγ1 : γ < 1 := lt_of_le_of_lt hγr (by norm_num)
    have hr := dualRatio_pos hγ hγ1
    have hA : dualRatio γ * (∑ j, positiveLocalizedOffspringCoefficients K j ^ 2) ≤ 1 := by
      simpa only [positiveLocalizedOffspringCoefficients_mass] using hcrit
    have hC0 := hconstant.ne'
    have hm := dualActivationCoefficients_mass K (dualRatio γ) hr.le hA hC0
    have hmpos : 0 < ∑ j : Fin (12 * K + 2 + 1),
        dualActivationCoefficients K (dualRatio γ) j.val ^ 2 := by rw [hm]; exact hr
    have hc : γ * (∑ j : Fin (12 * K + 2 + 1),
        dualActivationCoefficients K (dualRatio γ) j.val ^ 2) ≤ 1 - γ := by
      rw [hm, dualRatio, mul_div_cancel₀ _ hγ.ne']
    apply residual_leadingVariance_le_omitted _ _ _ _ hmpos (dualActivationCoefficients_one K _)
      hγ.le hc
    apply omitted_full_squared_mass_le _ _ _ _ hmpos hγ.le hc
    intro n
    rw [dualActivationCoefficients_law K _ hr hA hC0, BoundedTree.omitted_sum_weight]
    have hpmean := (dualOffspringLaw_mean_le _ _ hr hA hC0
      (positiveLocalizedOffspringCoefficients_mass_pos K)).trans hsubK.1
    have hpsecond := (dualOffspringLaw_secondMoment_le _ _ hr hA hC0
      (positiveLocalizedOffspringCoefficients_mass_pos K)).trans hsubK.2
    exact (hcutK (12 * K + 2) _ hD hpmean hpsecond γ hγ.le hγr).2 L n

/-- One fixed cutoff constant works for every large activation degree, both
calibrations, and every path cap. No graph lifting or omitted-mass premise is
assumed.

Paper: Quantitative-sharpening note §6 (i)–(vi): common certificate. -/
theorem sharpened_hereditary_truncation {M : ℝ} (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ K : ℕ in atTop, SharpenedTruncation K C M := by
  exact ⟨16128 * (M + 1), by positivity, sharpened_hereditary_truncation_explicit hM⟩


end EllipsoidFitting.Graph.ProperRecursion

end
