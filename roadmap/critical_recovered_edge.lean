import roadmap.critical_recovered_escape

/-! # Retained spectral edge from the recovered fourth moment

At the calibrated samples, the certified truncation tail `3 K⁻⁶¹⁶`
is smaller than half an inverse dimension once `616 κ > 1`.
The backtrack estimate then combines with the fourth-moment bound
on all positive random collision locations in the exterior detector. -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision HorizontalJoin

private theorem truncation_tail_le_inverse_dimension {ε : ℝ} (hu : ε < 1/2) (hκ : 1 < 616*exponent ε) :
    ∀ᶠ d : ℕ in atTop, 3*(degree ε d:ℝ)^(-(616:ℝ)) ≤ 1/(2*(d:ℝ)) := by
  have h := (tendsto_rpow_atTop (show 0 < 616*exponent ε-1 by linarith)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h.eventually_ge_atTop 6,eventually_ge_atTop (1:ℕ)] with d hh hd
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hK := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hd' (exponent ε))
    (degree_bounds hu hd).1 (by norm_num : -(616:ℝ) ≤ 0)
  rw [←Real.rpow_mul hd'.le] at hK
  apply (mul_le_mul_of_nonneg_left hK (by norm_num : (0:ℝ) ≤ 3)).trans
  apply (le_div_iff₀ (by positivity : 0 < 2*(d:ℝ))).mpr
  have hprod : (d:ℝ)^(exponent ε * -(616:ℝ))*(d:ℝ)^(616*exponent ε-1)*(d:ℝ) = 1 := by
    rw [←Real.rpow_add hd',show exponent ε * -(616:ℝ)+(616*exponent ε-1) = -1 by ring,
      Real.rpow_neg_one,mul_comm, mul_inv_cancel₀ hd'.ne']
  change 6 ≤ (d:ℝ)^(616*exponent ε-1) at hh
  nlinarith only [hprod,mul_le_mul_of_nonneg_left hh
    (show 0 ≤ (d:ℝ)^(exponent ε * -(616:ℝ))*(d:ℝ) by positivity)]

/-- The two actual retained samples both have variance in `[1−1/d,1]`
throughout the polynomial degree range where the certified tail fits in `1/d`. -/
theorem calibrated_variance_of_degree {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hκ : 1 < 616*exponent ε) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d in atTop, let V := leadingVariance (aspect d (m d)) (retainedWith ε c (witness hε hu).size d)
      c d 1 = 0 ∧ 1-1/(d:ℝ) ≤ V ∧ V ≤ 1 := by
  let P := witness hε hu
  have ht : ∀ᶠ d in atTop, SharpenedTruncation (P.degree d) P.cutoff 616 :=
    (degree_tendsto hu).eventually truncation_616
  have htail := truncation_tail_le_inverse_dimension hu hκ
  rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · filter_upwards [ht,P.parameters,htail,rounding_le hε hu witnessCutoff_pos.le,
      P.eventually_primal_coefficients,eventually_gt_atTop (0:ℕ)] with d htr hp htl hr hc hd
    obtain ⟨hlo,hhi⟩ := htr.primalMass d hd hp.2.1
    change 1-3*(degree ε d:ℝ)^(-(616:ℝ))-
      (localizedSizeCutoff witnessCutoff (degree ε d):ℝ)*
      (2*(1+activationMass fun x => (positiveLocalizedActivation (degree ε d)).eval x)/(d:ℝ)^2) ≤
        leadingVariance (aspect d (P.sampleMinus d)) (retainedWith ε P.primalCoefficients P.size d) at hlo
    refine ⟨hc.1,?_,hhi⟩
    change 1-1/(d:ℝ) ≤ leadingVariance (aspect d (P.sampleMinus d)) (retainedWith ε P.primalCoefficients P.size d)
    have hsplit : 1/(d:ℝ) = 1/(2*(d:ℝ))+1/(2*(d:ℝ)) := by ring
    linarith only [hlo,htl,hr,hsplit]
  · filter_upwards [ht,P.eventually_scalar_parameters,htail,P.eventually_dual_coefficients,
      eventually_gt_atTop (0:ℕ)] with d htr hp htl hc hd
    obtain ⟨hlo,hhi⟩ := htr.dualMass (P.aspectPlus d) (by linarith [hp.2.2.1.1])
      hp.2.2.1.2 hp.2.2.2.2.2.1
    change 1-3*(degree ε d:ℝ)^(-(616:ℝ)) ≤ leadingVariance (aspect d (P.samplePlus d))
        (retainedWith ε P.dualCoefficients P.size d) at hlo
    refine ⟨hc.1,?_,hhi⟩
    change 1-1/(d:ℝ) ≤ leadingVariance (aspect d (P.samplePlus d)) (retainedWith ε P.dualCoefficients P.size d)
    have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
    have hle : 1/(2*(d:ℝ)) ≤ 1/(d:ℝ) := one_div_le_one_div_of_le hd' (by linarith)
    linarith only [hlo,htl,hle]

/-- The sum of all positive-location backtrack norms fits one quarter of the
escape detector's budget at either calibrated endpoint. -/
theorem calibrated_backtrack_escape_of_degree {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hκ : 1 < 616*exponent ε) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) => ∑s ∈ Finset.Ico 1 (levels ε d),
      ‖backtrackNormCorrection (retainedWith ε c (witness hε hu).size d) s v‖ ≤ 1/4) := by
  have hin := calibrated_profile_inputs hε hu fam
  apply BacktrackEscape.aggregate_good _ (hin.mono fun _ h => h.1.trans_le h.2.2.1)
    (C:=2*(1+12*(300000000:ℝ))^2*(1+300000000)) (by positivity) (levels_fourth_div_tendsto_zero hε hu)
  filter_upwards [hin,calibrated_variance_of_degree hε hu hκ fam] with d ⟨hd,_,hm,_,_,_,hM⟩ ⟨hc,hl,hu'⟩ s hs
  exact Backtrack.level_energy hd hm (by unfold aspect; positivity) (by unfold aspect; ring)
    (c d) (degree ε d) (12*degree ε d+2) ((witness hε hu).size d) hc (Finset.mem_Ico.mp hs).1 hl hu' hM

/-- A cumulative collision budget of one half implies the retained spectral
edge on either calibrated witness. -/
theorem calibrated_edge_of_collision_budget {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hlower : 1 < 616*exponent ε)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    (budget : GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ∑s ∈ Finset.Ico 1 (levels ε d), ‖semicircleCollision (retainedWith ε c (witness hε hu).size d) s v‖ ≤ 1/2)) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      QFBound (evaluate v (retainedWith ε c (witness hε hu).size d)) (2+edgeMargin ε d)) := by
  let P := witness hε hu
  let f := retainedWith ε c P.size
  have hterm : GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ‖horizontalRecurrenceLevel (f d) (levels ε d) v‖ ≤ d) := by
    have ht : Tendsto (fun d : ℕ => 2/(d:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    apply polynomialWitness.feedback_good_of_rate (r:=fun d => ENNReal.ofReal (2/(d:ℝ))) (by simpa using ENNReal.tendsto_ofReal ht)
    filter_upwards [calibrated_variance_of_degree hε hu hlower fam,eventually_gt_atTop (0:ℕ)] with d ⟨hc,_,hv⟩ hd
    have hj : 2 ≤ levels ε d := (by omega : 2≤12*degree ε d+2).trans (polynomialEscapeLength_ge _ _)
    simp_rw [not_le,horizontalRecurrenceLevel_pos _ (by omega : 0< levels ε d)]
    exact TerminalChain.retained_terminal_norm_failure hd (γ:=aspect d (m d)) (by unfold aspect; positivity)
      (by unfold aspect; apply le_of_eq; ring) _ _ _ _ hc hv _ hj
  apply (hterm.and budget).mono
  filter_upwards [polynomialEscapeLength_growth (degree ε)] with d hd v hv
  let D := 12*(degree ε d:ℝ)+2
  have hD : 2 ≤ D := by dsimp [D]; linarith only [Nat.cast_nonneg (α:=ℝ) (degree ε d)]
  have hD0 : 0 < D := by linarith
  apply retained_edge_of_collision_sum (f d) v (b:=1/(2*D)) (by positivity)
    ((div_le_iff₀ (by positivity)).mpr (by linarith)) _
    ((by omega : 2≤12*degree ε d+2).trans (polynomialEscapeLength_ge _ _)) hv.2 (hv.1.trans_lt hd)
  change (1/(2*D))^2 ≤ 1/(2*D^2)
  field_simp
  nlinarith only [sq_nonneg D]

/-- The calibrated backtrack supplies half the collision budget. A quarter
bound for the random part at all positive levels supplies the other half. -/
theorem calibrated_retained_edge_of_random {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hlower : 1 < 616*exponent ε)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    (hr : GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ∑s ∈ Finset.Ico 1 (levels ε d), ‖randomCollisionPart (retainedWith ε c (witness hε hu).size d) s v‖ ≤ 1/4)) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      QFBound (evaluate v (retainedWith ε c (witness hε hu).size d)) (2+edgeMargin ε d)) := by
  apply calibrated_edge_of_collision_budget hε hu hlower fam
  let f := retainedWith ε c (witness hε hu).size
  have hb := calibrated_backtrack_escape_of_degree hε hu hlower fam
  apply (hr.and hb).mono
  exact .of_forall fun d v hv => by
    have hsplit (s : ℕ) (hs : s ∈ Finset.Ico 1 (levels ε d)) :
        ‖semicircleCollision (f d) s v‖ ≤ ‖randomCollisionPart (f d) s v‖+‖backtrackNormCorrection (f d) s v‖ := by
      have hh := semicircleCollision_eq_three_sectors (f d) (Finset.mem_Ico.mp hs).1 v
      change semicircleCollision (f d) s v = randomCollisionPart (f d) s v+backtrackNormCorrection (f d) s v at hh
      rw [hh]
      exact norm_add_le _ _
    have hh := Finset.sum_le_sum hsplit
    rw [Finset.sum_add_distrib] at hh
    exact hh.trans ((add_le_add hv.1 hv.2).trans_eq (by norm_num))

/-- The retained matrix on each calibrated witness has spectral radius
at most `2 + edgeMargin ε d` with probability tending to one for
`1/616 < κ < 1/19`. -/
theorem calibrated_retained_edge_of_degree {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hlower : 1 < 616*exponent ε) (hdegree : exponent ε < 1/19)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      QFBound (evaluate v (retainedWith ε c (witness hε hu).size d)) (2+edgeMargin ε d)) :=
  calibrated_retained_edge_of_random hε hu hlower fam
    (calibrated_positive_random_escape (by norm_num) hε hu hdegree fam)

end EllipsoidFitting.Roadmap.ProfileEscape
