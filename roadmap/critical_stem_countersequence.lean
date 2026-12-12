import roadmap.critical_stem_finite_excess

/-! # Selecting sample counts for the backtracking obstruction -/

open Filter Topology MeasureTheory Matrix
open scoped BigOperators Classical ENNReal Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.Backtrack
open Quantitative EllipsoidFitting.Graph Graph.ProperRecursion Graph.OriginalEstimatesProof

/-- If arbitrarily large dimensions on a prescribed subsequence have a
bad event of probability bounded below, the row counts can be selected
as one sequence satisfying the same deterministic lower constraint. -/
theorem select_countersequence {α : Type*} [LinearOrder α] [TopologicalSpace α]
    [OrderTopology α] (F : ℕ → ℕ → α) (bound : ℕ → ℕ) (a b : α) (hab : a < b)
    (u : ℕ → ℕ) (hu : Tendsto u atTop atTop)
    (h : ∀ᶠ n : ℕ in atTop, ∃ m, bound (u n) ≤ m ∧ b ≤ F (u n) m) :
    ∃ m : ℕ → ℕ, (∀ d, bound d ≤ m d) ∧ ¬ Tendsto (fun d => F d (m d)) atTop (𝓝 a) := by
  classical
  let P (d t : ℕ) := bound d ≤ t ∧ b ≤ F d t
  let m (d : ℕ) := if hx : ∃ t, P d t then Classical.choose hx else bound d
  have hg (d) (hx : ∃ t, P d t) : P d (m d) := by
    simpa [m,hx] using Classical.choose_spec hx
  refine ⟨m, fun d => ?_, ?_⟩
  · by_cases hh : ∃ t, P d t
    · exact (hg d hh).1
    · simp [m,hh]
  · intro hf
    have hsmall := (hf.comp hu).eventually_lt_const hab
    obtain ⟨n,hn,hn'⟩ := (h.and hsmall).exists
    exact (not_lt_of_ge (hg (u n) hn).2) hn'

/-- The finite-sample escape event for the normalized bare-stem family. -/
noncomputable def stemFailure (K J : ℕ → ℕ) (r : ℕ → ℝ) (d m : ℕ) : ℝ≥0∞ :=
  let f := retained (bareCoefficients (stemScale (2/(d : ℝ)^2) (K d-1) m)) (K d) (12*K d+2) (K d)
  gaussianSample d m {x | ∃ s ∈ Finset.Ico 1 (J d), r d < ‖HorizontalJoin.backtrackNormCorrection f s x‖}

theorem finite_excess_on_stem_subsequence (K J B : ℕ → ℕ) (r : ℕ → ℝ)
    (hK : ∀ n, 2 ≤ n → K (n^72) = n^10)
    (hJ : ∀ n, 2 ≤ n → n^8+1 < J (n^72)) (hr' : ∀ n, 2 ≤ n → r (n^72) = 1/(n : ℝ)^45/4) :
    ∀ᶠ n : ℕ in atTop, ∃ m, max (n^72) (B (n^72)) ≤ m ∧
      ENNReal.ofReal (1/(48*(StemComb.baseCount : ℝ))) ≤ stemFailure K J r (n^72) m := by
  filter_upwards [StemComb.TopMoment.selected_fourth_size,eventually_ge_atTop (2:ℕ)] with n hsize hn
  let j := n^8-1
  let k := n^10-1
  let d := n^72
  let D := 12*n^10+2
  have hp : 0 < n := by omega
  have hjs : j+1=n^8 := Nat.sub_add_cancel (pow_pos hp _)
  have hks : k+1=n^10 := Nat.sub_add_cancel (pow_pos hp _)
  have hR : (j+1)*(k+1)=n^18 := by rw [hjs,hks,←pow_add]
  have hℓ : stemLoss d j k = 1-Graph.finiteExtensionRatio (n^72) (2*n^18+1) (2*n^10) := by
    rw [stemLoss,hR,hks]
  have hpos : 0 < stemLoss d j k := by
    rw [hℓ]
    exact lt_of_lt_of_le (by positivity) (selected_column_loss hn)
  have hr : r d < stemLoss d j k/2 := by
    rw [hℓ,show r d = 1/(n : ℝ)^45/4 from hr' n hn]
    exact selected_radius_lt_half_loss hn
  obtain ⟨m,hm,hbad⟩ := exists_sample_of_stem_bounds d D j k (pow_pos hp _) hpos
    (by rw [hR]; exact StemComb.TopMoment.selected_column_ratio hn)
    (by rw [hR,hjs]; exact hsize.1) (by rw [hR]; exact hsize.2) hr (B d)
  refine ⟨m,hm,hbad.trans (measure_mono ?_)⟩
  intro x hx
  refine ⟨j+2,Finset.mem_Ico.mpr ⟨by omega,?_⟩,?_⟩
  · simpa only [←hjs,Nat.add_assoc] using hJ n hn
  · change r d < ‖HorizontalJoin.backtrackNormCorrection (retained
      (bareCoefficients (stemScale (2/(d : ℝ)^2) (K d-1) m)) (K d) (12*K d+2) (K d)) (j+2) x‖
    rw [show K d = n^10 from hK n hn]
    change r d < ‖HorizontalJoin.backtrackNormCorrection (bareSampleFamily d k D m) (j+2) x‖ at hx
    simpa only [bareSampleFamily,hks,k,D] using hx

/-- For every set of cutoffs and radii whose values on the test subsequence
agree with the displayed powers, one can select a single sample sequence
and normalized coefficients for which the excess probability fails to vanish. -/
theorem arbitrary_schedule_excess (K J B : ℕ → ℕ) (r : ℕ → ℝ)
    (hK : ∀ n, 2 ≤ n → K (n^72) = n^10)
    (hJ : ∀ n, 2 ≤ n → n^8+1 < J (n^72)) (hr : ∀ n, 2 ≤ n → r (n^72) = 1/(n : ℝ)^45/4)
    (hk : ∀ᶠ d : ℕ in atTop, 1 ≤ K d) :
    ∃ (m : ℕ → ℕ) (c : ℕ → ℕ → ℝ), (∀ d, d ≤ m d) ∧ (∀ d, B d ≤ m d) ∧ (∀ d, c d 1 = 0) ∧
      (∀ᶠ d : ℕ in atTop, leadingVariance (aspect d (m d)) (retained (c d) (K d) (12*K d+2) (K d)) = 1) ∧
      ¬ Tendsto (fun d => gaussianSample d (m d) {x | ∃ s ∈ Finset.Ico 1 (J d),
        r d < ‖HorizontalJoin.backtrackNormCorrection (retained (c d) (K d) (12*K d+2) (K d)) s x‖}) atTop (𝓝 0) := by
  have hb : 0 < ENNReal.ofReal (1/(48*(StemComb.baseCount : ℝ))) := by
    apply ENNReal.ofReal_pos.mpr
    norm_num [StemComb.baseCount]
  have hu : Tendsto (fun n : ℕ => n^72) atTop atTop := tendsto_pow_atTop (by decide : (72:ℕ) ≠ 0)
  obtain ⟨m,hm,hbad⟩ := select_countersequence (stemFailure K J r) (fun d => max d (B d)) 0 _ hb _ hu (finite_excess_on_stem_subsequence K J B r hK hJ hr)
  let c (d : ℕ) := bareCoefficients (stemScale (2/(d : ℝ)^2) (K d-1) (m d))
  refine ⟨m,c,(fun d => (le_max_left _ _).trans (hm d)),(fun d => (le_max_right _ _).trans (hm d)),by simp [c,bareCoefficients],?_,hbad⟩
  filter_upwards [hk,eventually_ge_atTop (1:ℕ)] with d hk hd
  simpa only [bareSampleFamily,Nat.sub_add_cancel hk,c] using
    bareSample_variance hd (hd.trans ((le_max_left _ _).trans (hm d))) (K d-1) (12*K d+2)

end EllipsoidFitting.Roadmap.Backtrack
