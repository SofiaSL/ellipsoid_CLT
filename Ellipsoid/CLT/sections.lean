import Ellipsoid.Library.graph.gaussian.centered_quadratic_moment
import Ellipsoid.Library.graph.semicircle.coarse_moment_transfer
import Ellipsoid.Library.graph.vertical.original_source_ibp
import Ellipsoid.CLT.pilot
import Ellipsoid.CLT.profile
import Ellipsoid.Library.roadmap.gaussian_rotation

/-! # Bounds from successive rank-one sections -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace EllipsoidFitting.CriticalCLT

/-- Displacement per dimension for true rank-one measurements.
The one-leg reference coefficient is `kappa`.
Paper: From three fixed levels to an unrestricted upper bound, Section 4. -/
def kappaT : ℝ := 352 / (225 * Real.pi ^ 2)

theorem kappaT_eq : kappaT = 22 * kappa / 25 := by
  unfold kappaT kappa
  ring

/-- Gain in the sample count per dimension over the one-leg reference. -/
def sectionShift : ℝ := 3 * kappa / 25

theorem sectionShift_eq : sectionShift = kappa - kappaT := by
  rw [sectionShift, kappaT_eq]
  ring

/-- Center of the unrestricted CLT. -/
def sectionCenter (d : ℕ) : ℝ := haarCenter d - kappaT * d

theorem sectionCenter_eq (d : ℕ) : sectionCenter d = center d + sectionShift * d := by
  rw [sectionCenter, center, sectionShift_eq]
  ring

/-- Keep the horizontal coordinate relative to the one-leg center. -/
def sectionProfile (α : ℝ) : ℝ := profile (α + sectionShift)

theorem continuous_sectionProfile : Continuous sectionProfile :=
  continuous_Phi.comp ((continuous_id.add continuous_const).div_const sigma)

/-- Probability of a pilot statistical dimension of at least r + εd. -/
def surplusProb (d m : ℕ) (ε : ℝ) : ℝ :=
  (Measure.pi fun _ : Fin m => standardPointLaw d).real (pilotSurplus d m ε)

/-- Failure of the restricted problem on a surplus, measured jointly. -/
def completionError (d m : ℕ) (ε : ℝ) : ℝ :=
  (Measure.pi fun _ : Fin m => standardPointLaw d).real
    (pilotSurplus d m ε \ {v | CappedFit v})

/-- Success of the unrestricted problem on a deficit. -/
def deficitFitProb (d m : ℕ) (ε : ℝ) : ℝ :=
  (Measure.pi fun _ : Fin m => standardPointLaw d).real
    ({v | HasEllipsoidFit v} \ pilotSurplus d m (-ε))

/-- Tail formulation of the Gaussian pilot law.
Paper: Successive sections, equation (2). -/
def PilotLaw (m : ℕ → ℕ) (α : ℝ) : Prop :=
  ∀ ε : ℝ, Tendsto (fun d => surplusProb d (m d) ε) atTop (𝓝 (sectionProfile (α - ε)))

/-- The final block admits a capped witness given a fixed positive surplus,
up to a joint error of vanishing probability.
Paper: Successive sections, Section 8. -/
def PilotCompletion (m : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun d => completionError d (m d) ε) atTop (𝓝 0)

/-- An unrestricted fit on a fixed pilot deficit has vanishing probability. -/
def PilotExclusion (m : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun d => deficitFitProb d (m d) ε) atTop (𝓝 0)

/-- The exact profile for unrestricted samples. -/
def ShiftedFitProfile : Prop := ∀ m α, CriticalScale m α →
  Tendsto (fun d => actualProb d (m d)) atTop (𝓝 (sectionProfile α))

/-- Sandwich the fitting event between two pilot events. Completion and
exclusion are charged only on the corresponding side of the sandwich.
Paper: The last block and the pilot surplus, pages 5–6. -/
private theorem pilot_bounds {d m : ℕ} (hd : 4 < d) (ε : ℝ) :
    surplusProb d m ε - completionError d m ε ≤ actualProb d m ∧
    actualProb d m ≤ surplusProb d m (-ε) + deficitFitProb d m ε := by
  let μ := Measure.pi fun _ : Fin m => standardPointLaw d
  let A := {v : Fin m → Fin d → ℝ | HasEllipsoidFit v}
  let C := {v : Fin m → Fin d → ℝ | CappedFit v}
  have hprob : actualProb d m = μ.real A := by
    unfold actualProb
    rw [fitProb_eq_std (by omega : 0 < d) m]
    rfl
  rw [hprob]
  constructor
  · have hc : μ.real (pilotSurplus d m ε ∩ C) + completionError d m ε = surplusProb d m ε :=
      measureReal_inter_add_sdiff (measurableSet_cappedFit d m)
    rw [← hc, add_sub_cancel_right]
    exact measureReal_mono fun _ h => CappedFit.hasEllipsoidFit h.2 hd
  · have he : μ.real (A ∩ pilotSurplus d m (-ε)) + deficitFitProb d m ε = μ.real A :=
      measureReal_inter_add_sdiff (measurableSet_pilotSurplus d m (-ε))
    exact he.symm.le.trans (add_le_add_left (measureReal_mono Set.inter_subset_right) _)

/-- Squeeze at fixed positive tolerance, then use continuity at zero.
Paper: From a sign to the last fitting prefix, page 43. -/
theorem fit_limit_of_pilot {m : ℕ → ℕ} {α : ℝ} (law : PilotLaw m α)
    (complete : PilotCompletion m) (exclude : PilotExclusion m) :
    Tendsto (fun d => actualProb d (m d)) atTop (𝓝 (sectionProfile α)) := by
  have side : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have cont : Continuous (fun ε : ℝ => sectionProfile (α - ε)) :=
    continuous_sectionProfile.comp (continuous_const.sub continuous_id)
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro b hb
    have near : ∀ᶠ ε in 𝓝[>] (0 : ℝ), b < sectionProfile (α - ε) :=
      cont.continuousAt.continuousWithinAt.tendsto.eventually_const_lt (by simpa using hb)
    obtain ⟨ε, he, hb'⟩ := (side.and near).exists
    have ht := (law ε).sub (complete ε he)
    rw [sub_zero] at ht
    filter_upwards [ht.eventually_const_lt hb', eventually_gt_atTop (4 : ℕ)] with d h hd
    exact h.trans_le (pilot_bounds hd ε).1
  · intro b hb
    have near : ∀ᶠ ε in 𝓝[>] (0 : ℝ), sectionProfile (α - -ε) < b :=
      (cont.comp continuous_neg).continuousAt.continuousWithinAt.tendsto.eventually_lt_const
        (by simpa using hb)
    obtain ⟨ε, he, hb'⟩ := (side.and near).exists
    have ht := (law (-ε)).add (exclude ε he)
    rw [add_zero] at ht
    filter_upwards [ht.eventually_lt_const hb', eventually_gt_atTop (4 : ℕ)] with d h hd
    exact (pilot_bounds hd ε).2.trans_lt h

end EllipsoidFitting.CriticalCLT
