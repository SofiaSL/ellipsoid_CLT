import Ellipsoid.Library.graph.gaussian.centered_quadratic_moment
import Ellipsoid.Library.graph.semicircle.coarse_moment_transfer
import Ellipsoid.Library.graph.vertical.original_source_ibp
import Ellipsoid.CLT.pilot
import Ellipsoid.CLT.profile
import Ellipsoid.Library.roadmap.gaussian_rotation

/-! # The surplus, the two sign tests and the fitting probability -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace EllipsoidFitting.CriticalCLT

/-- Law of the full Gaussian sample on which the pilot is computed. -/
abbrev pilotLawMeasure (d m : ℕ) := Measure.pi fun _ : Fin m => standardPointLaw d

/-- The dimension surplus Z_d = (D_{m₀} − r) / d.
Paper: Proposition 1.2. -/
def pilotSurplusRV {d m : ℕ} (v : Fin m → Fin d → ℝ) : ℝ :=
  (pilotDimension v - (lastBlockSize d : ℝ)) / d

/-- Probability of a pilot statistical dimension of at least r + εd. -/
def surplusProb (d m : ℕ) (ε : ℝ) : ℝ :=
  (pilotLawMeasure d m).real (pilotSurplus d m ε)

/-- Failure of the restricted problem on a surplus, measured jointly. -/
def completionError (d m : ℕ) (ε : ℝ) : ℝ :=
  (pilotLawMeasure d m).real
    (pilotSurplus d m ε \ {v | CappedFit v})

/-- Success of the unrestricted problem on a deficit. -/
def deficitFitProb (d m : ℕ) (ε : ℝ) : ℝ :=
  (pilotLawMeasure d m).real
    {v | HasEllipsoidFit v ∧ pilotSurplusRV v ≤ -ε}

/-- Tail formulation of the Gaussian pilot law.
Paper: Proposition 1.2. -/
def PilotLaw (m : ℕ → ℕ) (x : ℝ) : Prop :=
  ∀ ε : ℝ, Tendsto (fun d => surplusProb d (m d) ε) atTop (𝓝 (profile (x - ε)))

/-- The final block admits a capped witness given a fixed positive surplus,
up to a joint error of vanishing probability.
Paper: Proposition 2.5. -/
def PilotCompletion (m : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun d => completionError d (m d) ε) atTop (𝓝 0)

/-- An unrestricted fit on the closed deficit event has vanishing probability.
Paper: Proposition 2.8. -/
def PilotExclusion (m : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun d => deficitFitProb d (m d) ε) atTop (𝓝 0)

/-- The exact profile for unrestricted samples. -/
def FitProfile : Prop := ∀ m x, CriticalScale m x →
  Tendsto (fun d => actualProb d (m d)) atTop (𝓝 (profile x))

/-- Sandwich the fitting event between two pilot events. Completion and
exclusion are charged only on the corresponding side of the sandwich.
Paper: Theorem 1.1. -/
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
  · have hs : A ⊆ pilotSurplus d m (-ε) ∪ {v | HasEllipsoidFit v ∧ pilotSurplusRV v ≤ -ε} := by
      intro v hv
      rcases le_total (-ε) (pilotSurplusRV v) with h | h
      · left
        change lastBlockSize d + -ε * (d : ℝ) ≤ pilotDimension v
        rw [pilotSurplusRV, le_div_iff₀ (by positivity : (0:ℝ) < d), le_sub_iff_add_le,
          add_comm] at h
        exact h
      · exact Or.inr ⟨hv,h⟩
    exact (measureReal_mono hs).trans (measureReal_union_le _ _)

/-- Squeeze at fixed positive tolerance, then use continuity at zero.
Paper: Theorem 1.1. -/
theorem fit_limit_of_pilot {m : ℕ → ℕ} {x : ℝ} (law : PilotLaw m x)
    (complete : PilotCompletion m) (exclude : PilotExclusion m) :
    Tendsto (fun d => actualProb d (m d)) atTop (𝓝 (profile x)) := by
  have side : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have cont : Continuous (fun ε : ℝ => profile (x - ε)) :=
    continuous_profile.comp (continuous_const.sub continuous_id)
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro b hb
    have near : ∀ᶠ ε in 𝓝[>] (0 : ℝ), b < profile (x - ε) :=
      cont.continuousAt.continuousWithinAt.tendsto.eventually_const_lt (by simpa using hb)
    obtain ⟨ε, he, hb'⟩ := (side.and near).exists
    have ht := (law ε).sub (complete ε he)
    rw [sub_zero] at ht
    filter_upwards [ht.eventually_const_lt hb', eventually_gt_atTop (4 : ℕ)] with d h hd
    exact h.trans_le (pilot_bounds hd ε).1
  · intro b hb
    have near : ∀ᶠ ε in 𝓝[>] (0 : ℝ), profile (x - -ε) < b :=
      (cont.comp continuous_neg).continuousAt.continuousWithinAt.tendsto.eventually_lt_const
        (by simpa using hb)
    obtain ⟨ε, he, hb'⟩ := (side.and near).exists
    have ht := (law (-ε)).add (exclude ε he)
    rw [add_zero] at ht
    filter_upwards [ht.eventually_lt_const hb', eventually_gt_atTop (4 : ℕ)] with d h hd
    exact (pilot_bounds hd ε).2.trans_lt h

end EllipsoidFitting.CriticalCLT
