import roadmap.critical_escape_head_budget
import roadmap.critical_escape_paired_rows

/-! # Absolute fourth moments of whole localized deficit strata

The geometric bound on the effective incidences makes the sparse-volume
estimate apply to every live term at the given deficit. In particular,
the full sixth stratum has fourth moment at most `d^(-2/3)` throughout
the calibrated window, uniformly in the word length. -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical HorizontalPins
  VerticalTailVariance HorizontalTasks
open private escape_length_decay from roadmap.critical_escape_minimum_stratum

/-- The absolute Wick sum at one deficit with the realized group volume bounded by `N`. -/
noncomputable def volumeStratumFourth (z d m n N : ℕ) (f : DerivationTree →₀ ℝ) : ℝ :=
  ∑ C : Fin 4 → Bool, ∑ X : SupportedOriginalWickInput f (4*(n+2)),
    if everyGroupVolume N (alternatingFlip 2) X.trees ∧ (dimensionDeficit X.trees X.pattern).toNat=z
    then |collisionFourthTerm d m C X| else 0

theorem volumeStratumFourth_nonneg (z d m n N : ℕ) (f : DerivationTree →₀ ℝ) :
    0 ≤ volumeStratumFourth z d m n N f := by
  unfold volumeStratumFourth
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

/-- The effective incidence cutoff `6z+12` includes every nonzero term in the stratum. -/
theorem volume_stratum_fourth_eq_head_sparse {z : ℕ} (hz : 0 < z) (d m n N : ℕ) (f : DerivationTree →₀ ℝ) :
    volumeStratumFourth z d m n N f = sparseVolumeFourthWithHeads 3 z (6*z+12) d m n N f := by
  unfold volumeStratumFourth sparseVolumeFourthWithHeads
  apply Finset.sum_congr rfl
  intro C _
  apply Finset.sum_congr rfl
  intro X _
  by_cases h : collisionFourthTerm d m C X = 0
  · simp [h]
  by_cases hfit : everyGroupVolume N (alternatingFlip 2) X.trees
  · by_cases he : (dimensionDeficit X.trees X.pattern).toNat=z
    · have hh : dimensionDeficit X.trees X.pattern=z := by omega
      simp [hfit,he,live_paired_effective_incidences_le C X h hh]
    · simp [he]
  · simp [hfit]

/-- Uniform per-level absolute estimate for the complete localized deficit `z`
when the fourth-root exponent fits its incidence budget. -/
theorem calibrated_volume_stratum_fourth {z : ℕ} (hz2 : 2 ≤ z) (hz6 : z ≤ 6)
    {ε p : ℝ} (hε : 0 < ε) (hu : ε < 1/2) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c) (hκ : exponent ε < p)
    (hp : (3*(z:ℝ)+10)*p < (z:ℝ)-1) :
    ∀ᶠ d : ℕ in atTop, ∀ n : ℕ, volumeStratumFourth z d (m d) n
      (suffixVolumeCap ε d ((witness hε hu).size d)) (retainedWith ε c (witness hε hu).size d) ≤ (d:ℝ)^(-4*p) := by
  have hp1 : p < 1 := by interval_cases z <;> norm_num at hp <;> linarith
  have hb : (4+((6*z+12:ℕ):ℝ)/2)*p < (z:ℝ)-1 := by push_cast; linarith only [hp]
  simpa only [volume_stratum_fourth_eq_head_sparse (show 0< z by omega)] using
    calibrated_head_sparse_volume_fourth hz2 hz6 hε hu fam hκ hp1 hb

/-- The fourth roots of the complete fixed-deficit terms are summable over
all scheduled escape levels when the degree exponent fits below the threshold. -/
theorem calibrated_volume_stratum_fourth_roots {z : ℕ} (hz2 : 2 ≤ z) (hz6 : z ≤ 6)
    {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c)
    (hbudget : (3*(z:ℝ)+10)*exponent ε < (z:ℝ)-1) :
    Tendsto (fun d : ℕ => ∑s∈Finset.Ico 2 (levels ε d),
      (volumeStratumFourth z d (m d) (s-2+1) (suffixVolumeCap ε d ((witness hε hu).size d))
        (retainedWith ε c (witness hε hu).size d))^(1/4:ℝ)) atTop (𝓝 0) := by
  have hden : 0 < 3*(z:ℝ)+10 := by positivity
  obtain ⟨p,hκ,hp⟩ := exists_between ((lt_div_iff₀ hden).mpr ((mul_comm ..).trans_lt hbudget))
  have H := calibrated_volume_stratum_fourth hz2 hz6 hε hu fam hκ ((mul_comm ..).trans_lt ((lt_div_iff₀ hden).mp hp))
  apply squeeze_zero' (.of_forall fun d => Finset.sum_nonneg fun s _ =>
    Real.rpow_nonneg (volumeStratumFourth_nonneg ..) _) _ (escape_length_decay hε hu hκ)
  filter_upwards [H] with d hd
  apply Finset.sum_le_sum
  intro s _
  apply (Real.rpow_le_rpow (volumeStratumFourth_nonneg ..) (hd (s-2+1)) (by norm_num : (0:ℝ)≤1/4)).trans_eq
  rw [←Real.rpow_mul (Nat.cast_nonneg d)]
  congr 1; ring

/-- At deficit six, fourth-root exponent one sixth works for every positive
endpoint parameter. -/
theorem calibrated_sixth_volume_fourth {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, ∀ n : ℕ, volumeStratumFourth 6 d (m d) n
      (suffixVolumeCap ε d ((witness hε hu).size d)) (retainedWith ε c (witness hε hu).size d) ≤ (d:ℝ)^(-(2/3):ℝ) := by
  have H := calibrated_volume_stratum_fourth (z:=6) (p:=1/6) (by decide) (by decide) hε hu fam
    (by unfold exponent; linarith) (by norm_num)
  norm_num at H ⊢
  exact H

/-- The complete sixth-deficit stratum has vanishing fourth-root sum. -/
theorem calibrated_sixth_volume_fourth_roots {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    Tendsto (fun d : ℕ => ∑s∈Finset.Ico 2 (levels ε d),
      (volumeStratumFourth 6 d (m d) (s-2+1) (suffixVolumeCap ε d ((witness hε hu).size d))
        (retainedWith ε c (witness hε hu).size d))^(1/4:ℝ)) atTop (𝓝 0) := by
  apply calibrated_volume_stratum_fourth_roots (by decide) (by decide) hε hu fam
  unfold exponent
  norm_num
  linarith

end EllipsoidFitting.Roadmap.ProfileEscape
