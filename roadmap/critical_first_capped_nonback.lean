import roadmap.critical_first_eighth_cutoff
import roadmap.critical_nonback_cell_lift

/-! # Capping the first marked nonbacktracking field

On either calibrated Gaussian sample, the first marked random collision can be
replaced at inverse-square-root radius by the nonbacktracking field on trees
with bounded height and stems. The cutoff can then be raised to floor(log d/16)
in the eight-copy moment of the capped field. -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators ENNReal Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin ShortTrees OriginalEstimatesProof
  FirstFluctuation ShortCollision HorizontalTasks Quantitative.polynomialWitness
open private small_tree_capped from roadmap.critical_nonback_cell_lift
open private calibrated_backtrack_inputs from roadmap.critical_window_construction
open private calibrated_twelfth_budget from roadmap.critical_fluctuation_first_high_tail
open private filter_cost_eq sector_diff_poly trace_eight_integrable from roadmap.critical_first_eighth_nonback
open private calibrated_short_first_nonback nonback_nested_cutoff from roadmap.critical_first_eighth_cutoff

private theorem calibrated_correction_cap_difference {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε c (witness hε hu).size d
      ∀ v : Fin (m d) → Fin d → ℝ, ‖backtrackNormCorrection f 1 v -
        backtrackNormCorrection (f.filter (cappedTree ε d)) 1 v‖ ≤ 20/(d:ℝ)^80 := by
  filter_upwards [calibrated_excluded_mass hε hu fam,calibrated_backtrack_inputs hε hu hs fam]
    with d hmass ⟨hd,hdm,hc,_,_,_⟩ f v
  let γ := aspect d (m d)
  have hcal : (m d:ℝ)/(d:ℝ)^2=γ/2 := by unfold γ aspect; ring
  have hl := retained_terminal_filter_loss hd (hd.trans_le hdm) (show 0≤ γ by unfold γ aspect; positivity)
    (c d) (degree ε d) (12*degree ε d+2) ((witness hε hu).size d) hc (cappedTree ε d)
  change 0 ≤ normTerminalCoefficient γ f d (m d)-normTerminalCoefficient γ (f.filter (cappedTree ε d)) d (m d) ∧
    normTerminalCoefficient γ f d (m d)-normTerminalCoefficient γ (f.filter (cappedTree ε d)) d (m d) ≤
      2*excludedMass γ f (cappedTree ε d) at hl
  have : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  rw [backtrackNormCorrection_one_eq_scalar hd (hd.trans_le hdm) hcal,
    backtrackNormCorrection_one_eq_scalar hd (hd.trans_le hdm) hcal,←sub_smul,sub_sub_sub_cancel_right,
    norm_smul,norm_one,mul_one,Real.norm_eq_abs,abs_of_nonneg hl.1]
  exact hl.2.trans ((mul_le_mul_of_nonneg_left hmass (by norm_num : (0:ℝ)≤2)).trans_eq (by ring))

private theorem first_replacement_good {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let f := retainedWith ε c (witness hε hu).size d
      ‖semicircleCollision f 1 v - semicircleCollision (f.filter (cappedTree ε d)) 1 v‖ ≤ 5/(d:ℝ)^16) := by
  apply feedback_good_of_rate (feedback_rate_square (1/22))
  filter_upwards [calibrated_tree_replacement hε hu hs fam,eventually_ge_atTop (2:ℕ)] with d h hd
  let f := retainedWith ε c (witness hε hu).size d
  have hd1 : 1≤(d:ℝ) := by exact_mod_cast (show 1≤ d by omega)
  apply le_trans _ (h.trans (ENNReal.ofReal_le_ofReal ?_))
  · apply measure_mono
    intro v hv
    refine ⟨1,Finset.mem_Ico.mpr ⟨by decide,hd⟩,?_⟩
    rw [shortCollision_eq_filtered]
    exact lt_of_not_ge hv
  · apply (div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤22) (by positivity : 0<(d:ℝ)^2)
        (pow_le_pow_right₀ hd1 (show 2≤17 by decide))).trans_eq
    ring

private theorem filtered_center_good {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    (P : ℕ → DerivationTree → Prop) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let f := retainedWith ε c (witness hε hu).size d
      ‖centeredBacktrackLevel (f.filter (P d)) 1 v‖ ≤ (d:ℝ)^(-(7/12:ℝ))/256) := by
  obtain ⟨C,hC,hroot⟩ := rootedSquare_twelfth
  apply feedback_good_of_rate (feedback_rate_square 32)
  filter_upwards [calibrated_filtered_twelfth_of_root hε hu hs fam hC.le hroot,
    calibrated_twelfth_budget hε hu hC.le fam,eventually_gt_atTop (0:ℕ)] with d h hb hd
  simpa only [not_le] using (filtered_backtrack_operator_twelfth _ (mul_nonneg hC.le (by positivity))
    (by positivity : 0<(d:ℝ)^(-(7/12:ℝ))/256) (h (P d))).trans (ENNReal.ofReal_le_ofReal hb)

private theorem cap_radius_budget {d : ℕ} (hd : 50 ≤ (d:ℝ)^(1/2:ℝ)) (hd1 : 1≤(d:ℝ)) :
    5/(d:ℝ)^16+20/(d:ℝ)^80+
      ((d:ℝ)^(-(7/12:ℝ))/256+(d:ℝ)^(-(7/12:ℝ))/256) ≤ (d:ℝ)^(-(1/2:ℝ)) := by
  have hd0 := zero_lt_one.trans_le hd1
  have h16 := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤5) hd0
    (le_self_pow₀ hd1 (by decide : 16≠0))
  have h80 := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤20) hd0
    (le_self_pow₀ hd1 (by decide : 80≠0))
  have he : (d:ℝ)^(-(1/2:ℝ))*(d:ℝ) = (d:ℝ)^(1/2:ℝ) := by
    convert (Real.rpow_add hd0 (-(1/2):ℝ) 1).symm using 1 <;> norm_num
  have hx : 25/(d:ℝ) ≤ (d:ℝ)^(-(1/2:ℝ))/2 := by
    apply (div_le_iff₀ hd0).mpr
    linarith only [he,hd]
  have hy := Real.rpow_le_rpow_of_exponent_le hd1 (show -(7/12:ℝ)≤ -(1/2) by norm_num)
  rw [show (25:ℝ)/d=5/d+20/d by ring] at hx
  linarith only [h16,h80,hx,hy,Real.rpow_nonneg hd0.le (-(1/2):ℝ)]

/-- At the first location the complete marked random field agrees to
inverse-square-root accuracy in probability with the capped nonbacktracking
field, for any deterministic short-cost schedule. -/
theorem calibrated_first_capped_nonback_good {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) (T : ℕ → ℕ) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let f := retainedWith ε c (witness hε hu).size d
      let g := shortInput (T d) f
      ‖(randomCollisionPart f 1 v-randomCollisionPart g 1 v) -
        (nonbacktrackingCollisionLevel (f.filter (cappedTree ε d)) 1 v -
          nonbacktrackingCollisionLevel g 1 v)‖ ≤ (d:ℝ)^(-(1/2:ℝ))) := by
  have hc := filtered_center_good hε hu hs fam (cappedTree ε)
  have ht := filtered_center_good hε hu hs fam (fun d t => t.cost ≤ T d)
  have he := first_replacement_good hε hu hs fam
  have hlim := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply ((he.and hc).and ht).mono
  filter_upwards [calibrated_correction_cap_difference hε hu hs fam,hlim.eventually_ge_atTop 50,
    eventually_ge_atTop (1:ℕ)] with d hb hlarge hd v H
  let f := retainedWith ε c (witness hε hu).size d
  let g := shortInput (T d) f
  let a := f.filter (cappedTree ε d)
  let S := semicircleCollision f 1 v-semicircleCollision a 1 v
  let B := backtrackNormCorrection f 1 v-backtrackNormCorrection a 1 v
  let X := centeredBacktrackLevel a 1 v-centeredBacktrackLevel g 1 v
  have hEq : (randomCollisionPart f 1 v-randomCollisionPart g 1 v) -
      (nonbacktrackingCollisionLevel a 1 v-nonbacktrackingCollisionLevel g 1 v) = S-B+X := by
    unfold S B X randomCollisionPart
    rw [semicircleCollision_eq_three_sectors f (s:=1) (by decide),
      semicircleCollision_eq_three_sectors a (s:=1) (by decide)]
    abel
  have hh := H.2
  dsimp only at hh
  rw [filter_cost_eq] at hh
  change ‖(randomCollisionPart f 1 v-randomCollisionPart g 1 v) -
      (nonbacktrackingCollisionLevel a 1 v-nonbacktrackingCollisionLevel g 1 v)‖ ≤ _
  rw [hEq]
  apply (norm_add_le _ _).trans
  apply (add_le_add ((norm_sub_le _ _).trans (add_le_add H.1.1 (hb v)))
    ((norm_sub_le _ _).trans (add_le_add H.1.2 hh))).trans
  exact cap_radius_budget hlarge (by exact_mod_cast hd)

private theorem shortInput_eq_capped {ε : ℝ} (hu : ε<1/2) :
    ∀ᶠ d : ℕ in atTop, ∀ T ≤ firstMomentTreeCutoff d, ∀ f : DerivationTree →₀ ℝ,
      shortInput T (f.filter (cappedTree ε d)) = shortInput T f := by
  filter_upwards [eventually_cap_near_optimal hu (κ:=720) (by norm_num),eventually_ge_atTop (1:ℕ)]
    with d hcal hd T hT f
  have hlog := Real.log_nonneg (show (1:ℝ)≤ d by exact_mod_cast hd)
  have hle : firstMomentTreeCutoff d ≤ logarithmicTreeCap d := by
    apply Nat.cast_le.mp (le_trans (Nat.floor_le (div_nonneg hlog (by norm_num))) (le_trans _ (Nat.le_ceil _)))
    linarith only [hlog]
  have hfit := hT.trans hle
  ext t
  by_cases ht : t.cost ≤ T
  · have ht' := ht.trans hfit
    have hcap : cappedTree ε d t := small_tree_capped (ht'.trans (hcal.2.2.trans (by omega))) ht' ht'
    simp [shortInput,ht,hcap]
  · simp [shortInput,ht]

/-- Below the enlarged first-location cutoff the height and stem filter
retains every tree. This permits the usual marked word expansion with its
entire support in the capped family. -/
theorem calibrated_first_shortInput_eq_capped {ε : ℝ} (hu : ε<1/2) :
    ∀ᶠ d : ℕ in atTop, ∀ f : DerivationTree →₀ ℝ,
      shortInput (markedTreeCutoff (1/32) d) (f.filter (cappedTree ε d)) =
        shortInput (markedTreeCutoff (1/32) d) f := by
  filter_upwards [shortInput_eq_capped hu,eventually_ge_atTop (1:ℕ)] with d h hd f
  apply h
  apply Nat.floor_mono
  change (1/32/100:ℝ)*Real.log d ≤ Real.log d/16
  linarith only [Real.log_nonneg (show 1≤(d:ℝ) by exact_mod_cast hd)]

/-- The strict cutoff upgrade in all eight nonbacktracking copies also
holds on the capped input with its original signed coefficients. -/
theorem calibrated_capped_nonback_cutoff_upgrade {ε : ℝ} (hε : 0<ε) (hu : ε<1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, let f := (retainedWith ε c (witness hε hu).size d).filter (cappedTree ε d)
      firstNonbackWickWords ε d (m d) (markedTreeCutoff (1/32) d) f ≤
        128*(firstNonbackWickWords ε d (m d) (firstMomentTreeCutoff d) f+2*(d:ℝ)^(-(9/4:ℝ))) := by
  filter_upwards [calibrated_short_first_nonback hε hu fam,calibrated_profile_inputs hε hu fam,
    shortInput_eq_capped hu] with d hshort hc hcap f
  let R := markedTreeCutoff (1/32) d
  let T := firstMomentTreeCutoff d
  have hd1 : 1≤(d:ℝ) := by exact_mod_cast hc.1
  have hrt : R ≤ T := by
    apply Nat.floor_mono
    change (1/32/100:ℝ)*Real.log d ≤ Real.log d/16
    linarith only [Real.log_nonneg hd1]
  apply (nonback_nested_cutoff hc.1 (hc.1.trans_le hc.2.2.1) hrt f).trans
  apply mul_le_mul_of_nonneg_left (add_le_add_right _ _) (by norm_num)
  dsimp only [f]
  rw [hcap T le_rfl]
  exact hshort R

private theorem first_nonback_operator_tail {ε : ℝ} {d m T : ℕ} (f : DerivationTree →₀ ℝ)
    {r : ℝ} (hr : 0 < r) :
    gaussianSample d m {v | r < ‖nonbacktrackingCollisionLevel f 1 v -
      nonbacktrackingCollisionLevel (shortInput T f) 1 v‖} ≤ ENNReal.ofReal (firstNonbackWickWords ε d m T f/r^8) := by
  let A := fun v : Fin m → Fin d → ℝ => nonbacktrackingCollisionLevel f 1 v -
      nonbacktrackingCollisionLevel (shortInput T f) 1 v
  let Y := fun v => ((A v*(A v).transpose)^4).trace
  let μ := gaussianSample d m
  have hi := trace_eight_integrable A (sector_diff_poly f (shortInput T f) false)
  have hp (v) : ‖A v‖^8 ≤ Y v := norm_four_mul_le_trace_mul_transpose (A v) (q:=2) (by decide)
  have hmark := mul_meas_ge_le_integral_of_nonneg (.of_forall fun v =>
    (pow_nonneg (norm_nonneg _) 8).trans (hp v)) hi (r^8)
  apply (measure_mono (t:={v | r^8 ≤ Y v}) (fun v hv =>
    (pow_le_pow_left₀ hr.le (le_of_lt hv) 8).trans (hp v))).trans
  rw [←ofReal_measureReal (measure_ne_top μ _)]
  apply ENNReal.ofReal_le_ofReal
  exact (le_div_iff₀' (pow_pos hr 8)).mpr (hmark.trans_eq (first_nonback_trace_eq_words ε T f))

/-- A one-sided eighth moment bound on capped trees with the enlarged mark
gives the full first marked operator bound in probability. The small strict
power gap absorbs the fixed moment and cutoff constants. -/
theorem calibrated_first_good_of_capped_eighth {ε p x C : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    (hxp : 8*x < p) (hp : p ≤ 9/4) (hx : x < 1/2)
    (H : ∀ᶠ d : ℕ in atTop, let f := (retainedWith ε c (witness hε hu).size d).filter (cappedTree ε d)
      firstNonbackWickWords ε d (m d) (firstMomentTreeCutoff d) f ≤ C*(d:ℝ)^(-p)) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let f := retainedWith ε c (witness hε hu).size d
      ‖randomCollisionPart f 1 v-randomCollisionPart (shortInput (markedTreeCutoff (1/32) d) f) 1 v‖ ≤
        (d:ℝ)^(-x)) := by
  let f := retainedWith ε c (witness hε hu).size
  let a := fun d => (f d).filter (cappedTree ε d)
  let T := markedTreeCutoff (1/32)
  let K := 128*(C+2)
  have hcap : GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ‖nonbacktrackingCollisionLevel (a d) 1 v -
        nonbacktrackingCollisionLevel (shortInput (T d) (a d)) 1 v‖ ≤ (d:ℝ)^(-x)/2) := by
    have hlim := (tendsto_rpow_neg_atTop (sub_pos.mpr hxp)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    apply feedback_good_of_rate (r:=fun d => ENNReal.ofReal ((K*2^8)*(d:ℝ)^(-(p-8*x))))
    · simpa only [mul_zero,Function.comp_apply,ENNReal.ofReal_zero] using
        ENNReal.tendsto_ofReal (hlim.const_mul (K*2^8))
    filter_upwards [H,calibrated_capped_nonback_cutoff_upgrade hε hu fam,eventually_ge_atTop (1:ℕ)]
      with d hh hcut hd
    have hd1 : 1≤(d:ℝ) := by exact_mod_cast hd
    have hd0 := zero_lt_one.trans_le hd1
    have hr : 0<(d:ℝ)^(-x)/2 := by positivity
    have hm : firstNonbackWickWords ε d (m d) (T d) (a d) ≤ K*(d:ℝ)^(-p) := by
      apply hcut.trans
      rw [show K*(d:ℝ)^(-p) = 128*(C*(d:ℝ)^(-p)+2*(d:ℝ)^(-p)) by dsimp [K]; ring]
      exact mul_le_mul_of_nonneg_left (add_le_add hh (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hd1 (neg_le_neg hp)) (by norm_num))) (by norm_num)
    simp only [not_le]
    apply (first_nonback_operator_tail (T:=T d) (a d) (ε:=ε) hr).trans (ENNReal.ofReal_le_ofReal ?_)
    apply (div_le_div_of_nonneg_right hm (pow_nonneg hr.le 8)).trans_eq
    rw [div_pow,div_div_eq_mul_div,←Real.rpow_mul_natCast hd0.le]
    rw [show -(p-8*x) = -p-(-x*↑(8:ℕ)) by push_cast; ring,Real.rpow_sub hd0]
    ring
  have herr := calibrated_first_capped_nonback_good hε hu hs fam T
  have hlim := (tendsto_rpow_atTop (sub_pos.mpr hx)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply (herr.and hcap).mono
  filter_upwards [calibrated_first_shortInput_eq_capped hu,hlim.eventually_ge_atTop 2,eventually_gt_atTop (0:ℕ)]
    with d hshort hlarge hd v hv
  have hbound := hv.2
  change ‖nonbacktrackingCollisionLevel (a d) 1 v -
    nonbacktrackingCollisionLevel (shortInput (T d) ((f d).filter (cappedTree ε d))) 1 v‖ ≤ _ at hbound
  rw [hshort (f d)] at hbound
  let A := randomCollisionPart (f d) 1 v-randomCollisionPart (shortInput (T d) (f d)) 1 v
  let N := nonbacktrackingCollisionLevel (a d) 1 v - nonbacktrackingCollisionLevel (shortInput (T d) (f d)) 1 v
  have hd0 : (0:ℝ)< d := by exact_mod_cast hd
  have habs : 2*(d:ℝ)^(-(1/2:ℝ)) ≤ (d:ℝ)^(-x) := by
    apply (mul_le_mul_of_nonneg_right hlarge (Real.rpow_nonneg hd0.le (-(1/2:ℝ)))).trans_eq
    change (d:ℝ)^(1/2-x)*(d:ℝ)^(-(1/2:ℝ))=_
    rw [←Real.rpow_add hd0]
    congr 1
    ring
  apply (norm_le_norm_sub_add A N).trans ((add_le_add hv.1 hbound).trans _)
  linarith only [habs]

end EllipsoidFitting.Roadmap.ProfileEscape
