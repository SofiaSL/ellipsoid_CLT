import roadmap.critical_escape_localized_tail
import roadmap.critical_recovered_edge
import roadmap.critical_window_tasks

/-! # The critical window from bounded signed suffix deficits

A summable budget for the signed suffix terms of deficits two through six
supplies the full escape estimate on each calibrated witness. The simultaneous
low-level and two vertical estimates then give both threshold limits. -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision ProfileEscape

/-- Fourth-root budgets for the five signed suffix strata on the actual
sample, summed along its entire escape horizon. -/
def SuffixDeficitTask (ε : ℝ) (m : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ) : Prop :=
  ∃ b : ℕ → ℕ → ℝ, (∀ᶠ d : ℕ in atTop, ∀ s ∈ Finset.Ico 2 (levels ε d), 0 ≤ b d s ∧
    suffixBelowFourth 7 ε d (m d) (s-2) (retainedWith ε c S d) ≤ (b d s)^4) ∧
    Tendsto (fun d => ∑s ∈ Finset.Ico 2 (levels ε d),b d s) atTop (𝓝 0)

/-- The cumulative positive-location random escape budget used by the edge detector. -/
def RandomEscapeGood (ε : ℝ) (m : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ) : Prop :=
  GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
    ∑ s ∈ Finset.Ico 2 (levels ε d), ‖randomCollisionPart (retainedWith ε c S d) s v‖ ≤ 1/8)

private theorem control_of_random_escape_and_low {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hs : ε ≤ 1/4)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    (low : HorizontalTasks.SimultaneousLowGood ε m c (witness hε hu).size)
    (htail : RandomEscapeGood ε m c (witness hε hu).size) :
    HorizontalWitnessControl ε m (witness hε hu).size c := by
  have hκ : 1 < 616*exponent ε := by unfold exponent; linarith
  apply HorizontalTasks.witness_control_of_edge_and_low hε hu _ low
  apply calibrated_edge_of_collision_budget hε hu hκ fam
  apply ((low.and htail).and (calibrated_backtrack_escape_of_degree hε hu hκ fam)).mono
  let f := retainedWith ε c (witness hε hu).size
  have hfirst := (tendsto_rpow_neg_atTop (show 0 < 1/2-ε/4 by linarith)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hfirst.eventually_le_const (by norm_num : (0:ℝ)<1/8)] with d hd v hv
  obtain ⟨⟨hl,ht⟩,hback⟩ := hv
  have h1 := hl 1 (Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩)
  change (d:ℝ)^(-(1/2-ε/4)) ≤ 1/8 at hd
  rw [show -(1/2-ε/4) = -(1/2)+ε/4 by ring] at hd
  have hsplit s (hpos : s ∈ Finset.Ico 2 (levels ε d)) :
      ‖semicircleCollision (f d) s v‖ ≤ ‖randomCollisionPart (f d) s v‖+‖backtrackNormCorrection (f d) s v‖ := by
    have he := semicircleCollision_eq_three_sectors (f d) (by have := (Finset.mem_Ico.mp hpos).1; omega : 0< s) v
    change _ = randomCollisionPart (f d) s v + backtrackNormCorrection (f d) s v at he
    rw [he]
    exact norm_add_le _ _
  have hrest := Finset.sum_le_sum hsplit
  rw [Finset.sum_add_distrib] at hrest
  have hsubset := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Ico_subset_Ico_left (by decide : 1≤2) (b:=levels ε d))
    (fun s _ _ => norm_nonneg (backtrackNormCorrection (f d) s v))
  have hj := polynomialEscapeLength_ge (degree ε) d
  change 12*degree ε d+2 ≤ levels ε d at hj
  rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < levels ε d)]
  change ‖semicircleCollision (f d) 1 v‖ + ∑s ∈ Finset.Ico 2 (levels ε d), ‖semicircleCollision (f d) s v‖ ≤ _
  exact (add_le_add (h1.trans hd) (hrest.trans (add_le_add ht (hsubset.trans hback)))).trans_eq (by norm_num)

/-- Solving the simultaneous low-level estimate, the cumulative random escape
estimate, and the two vertical estimates proves the critical window for
every positive exponent slack. -/
theorem criticalWindow_of_random_escape_tasks
    (low : OnCalibratedFamilies HorizontalTasks.SimultaneousLowGood)
    (escape : OnCalibratedFamilies RandomEscapeGood)
    (base : OnCalibratedFamilies VerticalPolynomial.TransverseBaseTask)
    (pairing : OnCalibratedFamilies VerticalPolynomial.ReferencePairingTask) :
    ∀ ε : ℝ, 0 < ε → CriticalWindow ε := by
  apply criticalWindow_of_calibrated_certificates
  · intro τ hτ hu hs
    let P := witness hτ hu
    have fam : IsCalibratedHorizontalFamily hτ hu P.sampleMinus P.primalCoefficients := Or.inl ⟨rfl,rfl⟩
    exact primal_construction_of_controls hτ hu hs
      (control_of_random_escape_and_low hτ hu hs fam (low hτ hu hs fam) (escape hτ hu hs fam))
      (VerticalPolynomial.vertical_of_tasks hτ hu hs fam (base hτ hu hs fam) (pairing hτ hu hs fam))
  · intro τ hτ hu hs
    let P := witness hτ hu
    have fam : IsCalibratedHorizontalFamily hτ hu P.samplePlus P.dualCoefficients := Or.inr ⟨rfl,rfl⟩
    have hl := low hτ hu hs fam
    exact dual_refutation_of_control_and_energies hτ hu hs
      (dual_construction_of_controls hτ hu hs
        (control_of_random_escape_and_low hτ hu hs fam hl (escape hτ hu hs fam))
        (VerticalPolynomial.vertical_of_tasks hτ hu hs fam (base hτ hu hs fam) (pairing hτ hu hs fam)))
      (dual_empirical_energies_of_collision_energy hτ hu (collision_energy_of_uniform_operator hτ hu hl))

/-- Solving the simultaneous low-level estimate, the signed suffix-deficit
estimate, and the two vertical estimates proves the critical window for
every positive exponent slack. -/
theorem criticalWindow_of_suffix_deficit_tasks
    (low : OnCalibratedFamilies HorizontalTasks.SimultaneousLowGood)
    (suffix : OnCalibratedFamilies SuffixDeficitTask)
    (base : OnCalibratedFamilies VerticalPolynomial.TransverseBaseTask)
    (pairing : OnCalibratedFamilies VerticalPolynomial.ReferencePairingTask) :
    ∀ ε : ℝ, 0 < ε → CriticalWindow ε := by
  apply criticalWindow_of_random_escape_tasks low _ base pairing
  intro τ hτ hu hs m c fam
  obtain ⟨b,hb,hlim⟩ := suffix hτ hu hs fam
  exact calibrated_escape_of_suffix_bounded_deficits hτ hu hs fam b hb hlim

end EllipsoidFitting.Roadmap
