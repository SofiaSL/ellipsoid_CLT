import roadmap.critical_window_construction
import roadmap.critical_remainder_random_rows
import roadmap.critical_mixed_leaf_covariance

/-!
# Critical mixed leaf fresh

This module collects the following parts, each in its own section:

- `critical_horizontal_tasks`: A per-location operator tail sufficient for the calibrated horizontal estimates
- `critical_mixed_calibrated`: The coefficient-energy input for the calibrated upper mixed score
- `critical_mixed_leaf_fresh`: The distinct-row sector of the leaf and the activated tail
-/

/-! ## `critical_horizontal_tasks` -/

section

/-! # A per-location operator tail sufficient for the calibrated horizontal estimates

Let D be the activation degree and J the escape length. The same marginal tail
test controls both witnesses. Up to 2D it pays the harmonic amplification of
the activation. Beyond 2D only the total escape norm needs a budget.
-/

open Filter Topology Asymptotics MeasureTheory Matrix
open scoped BigOperators Classical ENNReal Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.HorizontalTasks
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin RemainingScaffold
  OriginalEstimatesProof OriginalEstimatesProof.ActualMixedCollision Quantitative.polynomialWitness

/-- Test every location needed for either escape or the doubled Gram recurrence. -/
noncomputable def testedLevels (ε : ℝ) (d : ℕ) : Finset ℕ :=
  Finset.Icc 1 (max (levels ε d-1) (2*(12*degree ε d+2)))

/-- In the low block the stricter radius retains a power of slack for the harmonic sum. -/
noncomputable def levelRadius (ε : ℝ) (d s : ℕ) : ℝ :=
  let r := 1/(32*(levels ε d:ℝ))
  if s≤2*(12*degree ε d+2) then min r ((d:ℝ)^(-(1/2:ℝ)+ε/8)/8) else r

/-- A sufficient marginal probability estimate, independently provable at each location. -/
def LevelTail (ε : ℝ) (m : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ) : Prop :=
  ∀ᶠ d : ℕ in atTop, ∀ s ∈ testedLevels ε d,
    gaussianSample d (m d) {v | levelRadius ε d s <
      ‖semicircleCollision (retainedWith ε c S d) s v‖} ≤ ENNReal.ofReal (1/(d:ℝ)^2)

private theorem pos_levels (ε : ℝ) (d : ℕ) : 0 < levels ε d :=
  lt_of_lt_of_le (by omega : 0 < 12*degree ε d+2) (polynomialEscapeLength_ge _ _)


/-- The activation and Gram block, with only an inverse-square-root scale to prove. -/
def LowLevelTail (ε : ℝ) (m : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ) : Prop :=
  ∀ᶠ d : ℕ in atTop, ∀ s ∈ Finset.Icc 1 (2*(12*degree ε d+2)),
    gaussianSample d (m d) {v | (d:ℝ)^(-(1/2:ℝ)+ε/8)/8 <
      ‖semicircleCollision (retainedWith ε c S d) s v‖} ≤ ENNReal.ofReal (1/(d:ℝ)^2)

/-- The disjoint upper block concerns only escape to the terminal location. -/
def EscapeLevelTail (ε : ℝ) (m : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ) : Prop :=
  ∀ᶠ d : ℕ in atTop, ∀ s ∈ Finset.Ico (2*(12*degree ε d+2)+1) (levels ε d),
    gaussianSample d (m d) {v | 1/(32*(levels ε d:ℝ)) <
      ‖semicircleCollision (retainedWith ε c S d) s v‖} ≤ ENNReal.ofReal (1/(d:ℝ)^2)

/-- The escape radius eventually accommodates the whole low-block budget. -/
theorem low_radius_le_escape {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) :
    ∀ᶠ d : ℕ in atTop, (d:ℝ)^(-(1/2:ℝ)+ε/8)/8 ≤ 1/(32*(levels ε d:ℝ)) := by
  have hJ := (levels_fourth_div_tendsto_zero hε hu).eventually_le_const zero_lt_one
  have hp : 0<1/4-ε/8 := by linarith
  have hg := ((tendsto_rpow_neg_atTop hp).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_le_const (by norm_num : (0:ℝ)<1/4)
  filter_upwards [hJ,hg,eventually_gt_atTop (0:ℕ)] with d hJ hg hd
  have hd0 : 0<(d:ℝ) := by exact_mod_cast hd
  have hJ0 : 0<(levels ε d:ℝ) := by exact_mod_cast pos_levels ε d
  have hJ4 : (levels ε d:ℝ)^4 ≤ d := by
    simpa only [one_mul] using (div_le_iff₀ hd0).mp hJ
  have hJ' : (levels ε d:ℝ) ≤ (d:ℝ)^(1/4:ℝ) := by
    have hx := Real.rpow_le_rpow (pow_nonneg hJ0.le 4) hJ4 (by norm_num : (0:ℝ)≤1/4)
    simpa only [←Real.rpow_natCast_mul hJ0.le,show ((4:ℕ):ℝ)*(1/4)=1 by norm_num,Real.rpow_one] using hx
  have hprod := mul_le_mul_of_nonneg_right hJ' (by positivity : 0≤(d:ℝ)^(-(1/2:ℝ)+ε/8))
  rw [←Real.rpow_add hd0,show (1/4:ℝ)+(-(1/2)+ε/8)= -(1/4-ε/8) by ring] at hprod
  have hcap : (d:ℝ)^(-(1/2:ℝ)+ε/8)/8 ≤ 1/(32*(levels ε d:ℝ)) := by
    apply (le_div_iff₀ (by positivity)).mpr
    change (d:ℝ)^(-(1/4-ε/8))≤1/4 at hg
    linarith only [hprod.trans hg]
  exact hcap

/-- The low-block radius also fits escape once the dimension is large. -/
theorem levelTail_of_blocks {ε : ℝ} {m S : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (hε : 0<ε) (hu : ε<1/2) (low : LowLevelTail ε m c S) (escape : EscapeLevelTail ε m c S) :
    LevelTail ε m c S := by
  filter_upwards [low,escape,low_radius_le_escape hε hu] with d low escape hcap s hs
  by_cases h : s≤2*(12*degree ε d+2)
  · simpa only [levelRadius,h,ite_true,min_eq_right hcap] using low s (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hs).1,h⟩)
  · obtain ⟨hne,hmax⟩ := Finset.mem_Icc.mp hs
    have hs' : s ≤ max (levels ε d-1) (2*(12*degree ε d+2)) := hmax
    simpa only [levelRadius,h,ite_false] using escape s (Finset.mem_Ico.mpr (by omega))

private theorem low_mem {ε : ℝ} {d s : ℕ} (hs : s ∈ Finset.Icc 1 (2*(12*degree ε d+2))) :
    s ∈ testedLevels ε d := by
  obtain ⟨h,h'⟩ := Finset.mem_Icc.mp hs
  exact Finset.mem_Icc.mpr ⟨h,h'.trans (le_max_right ..)⟩

private theorem escape_mem {ε : ℝ} {d s : ℕ} (hs : s ∈ Finset.Ico 1 (levels ε d)) :
    s ∈ testedLevels ε d := by
  obtain ⟨h,h'⟩ := Finset.mem_Ico.mp hs
  exact Finset.mem_Icc.mpr ⟨h,(show s≤ levels ε d-1 by omega).trans (le_max_left ..)⟩

private theorem low_radius {ε : ℝ} {s d : ℕ} (hs : s ≤ 2*(12*degree ε d+2)) :
    levelRadius ε d s ≤ (d:ℝ)^(-(1/2:ℝ)+ε/8)/8 := by simp [levelRadius,hs]

private theorem escape_radius (ε : ℝ) (d s : ℕ) :
    levelRadius ε d s ≤ 1/(32*(levels ε d:ℝ)) := by
  unfold levelRadius
  split_ifs <;> simp

/-- Simultaneous control at every location used by the horizontal witnesses. -/
def CommonLevelGood (ε : ℝ) (m : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ) : Prop :=
  GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
    ∀ s ∈ testedLevels ε d, ‖semicircleCollision (retainedWith ε c S d) s v‖ ≤ levelRadius ε d s)

/-- Inverse-square marginals suffice on any chosen subset of the tested locations. -/
theorem common_good_on {ε : ℝ} {m S : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (hε : 0<ε) (hu : ε<1/2) (I : ℕ → Finset ℕ) (hI : ∀ d, I d ⊆ testedLevels ε d)
    (H : ∀ᶠ d : ℕ in atTop, ∀ s ∈ I d, gaussianSample d (m d)
      {v | levelRadius ε d s < ‖semicircleCollision (retainedWith ε c S d) s v‖} ≤ ENNReal.ofReal (1/(d:ℝ)^2)) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ∀ s ∈ I d, ‖semicircleCollision (retainedWith ε c S d) s v‖ ≤ levelRadius ε d s) := by
  have ht : Tendsto (fun d : ℕ => 2/(d:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply feedback_good_of_rate (r:=fun d => ENNReal.ofReal (2/(d:ℝ))) (by simpa using ENNReal.tendsto_ofReal ht)
  filter_upwards [H,levels_le_dimension hε hu,eventually_ge_atTop (1:ℕ)] with d h hJ hd
  let B (s : ℕ) := {v : Fin (m d) → Fin d → ℝ | levelRadius ε d s < ‖semicircleCollision (retainedWith ε c S d) s v‖}
  have hJn : levels ε d ≤ d := by exact_mod_cast hJ
  have hD : 12*degree ε d+2≤ levels ε d := polynomialEscapeLength_ge _ _
  have hc : ((I d).card:ℝ) ≤ 2*d := by
    exact_mod_cast ((Finset.card_le_card (hI d)).trans (show (testedLevels ε d).card ≤ 2*d by simp [testedLevels,Nat.card_Icc]; omega))
  apply (measure_mono (t:=⋃ s∈I d,B s) (by intro v hv; push Not at hv; simpa [B] using hv)).trans
    ((measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum h).trans ?_))
  rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),Finset.sum_const,nsmul_eq_mul]
  apply ENNReal.ofReal_le_ofReal
  have hd0 : 0<(d:ℝ) := by exact_mod_cast hd
  exact (mul_le_mul_of_nonneg_right hc (by positivity : 0≤1/(d:ℝ)^2)).trans_eq (by field_simp)

/-- The marginal estimates hold simultaneously after a union over at most 2d locations. -/
theorem common_good {ε : ℝ} {m S : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (hε : 0<ε) (hu : ε<1/2) (H : LevelTail ε m c S) : CommonLevelGood ε m c S :=
  common_good_on hε hu (testedLevels ε) (fun _ => Finset.Subset.rfl) H

/-- The first location occurs once, so its own failure probability may tend to zero at any rate. -/
theorem common_good_of_first_and_later {ε : ℝ} {m S : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (hε : 0<ε) (hu : ε<1/2)
    (first : GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ‖semicircleCollision (retainedWith ε c S d) 1 v‖ ≤ (d:ℝ)^(-(1/2:ℝ)+ε/8)/8))
    (later : ∀ᶠ d : ℕ in atTop, ∀ s ∈ Finset.Icc 2 (2*(12*degree ε d+2)), gaussianSample d (m d)
      {v | (d:ℝ)^(-(1/2:ℝ)+ε/8)/8 < ‖semicircleCollision (retainedWith ε c S d) s v‖} ≤
        ENNReal.ofReal (1/(d:ℝ)^2))
    (escape : EscapeLevelTail ε m c S) : CommonLevelGood ε m c S := by
  let I := fun d => (testedLevels ε d).erase 1
  have good := common_good_on (m:=m) (c:=c) (S:=S) hε hu I (fun _ => Finset.erase_subset _ _) (by
    filter_upwards [later,escape,low_radius_le_escape hε hu] with d hl he hcap s hs
    obtain ⟨hne,ht⟩ := Finset.mem_erase.mp hs
    obtain ⟨hpos,hub⟩ := Finset.mem_Icc.mp ht
    change s ≤ max (levels ε d-1) (2*(12*degree ε d+2)) at hub
    by_cases h : s ≤ 2*(12*degree ε d+2)
    · simpa only [levelRadius,h,ite_true,min_eq_right hcap] using hl s (Finset.mem_Icc.mpr (by omega))
    · simpa only [levelRadius,h,ite_false] using he s (Finset.mem_Ico.mpr (by omega)))
  apply (first.and good).mono
  filter_upwards [low_radius_le_escape hε hu] with d hcap v hv s hs
  by_cases h : s=1
  · subst s
    simpa only [levelRadius,show 1≤2*(12*degree ε d+2) by omega,ite_true,min_eq_right hcap] using hv.1
  · exact hv.2 s (Finset.mem_erase.mpr ⟨h,hs⟩)

/-- The common low-block event suffices for the calibrated upper Gram energy. -/
theorem low_good_of_common {ε : ℝ} {m S : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (hε : 0<ε) (H : CommonLevelGood ε m c S) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ∀ s ∈ Finset.Icc 1 (2*(12*degree ε d+2)),
        ‖semicircleCollision (retainedWith ε c S d) s v‖ ≤ (d:ℝ)^(-(1/2:ℝ)+ε/4)) := by
  apply GaussianSampleGood.mono H
  filter_upwards [eventually_ge_atTop (1:ℕ)] with d hd v hv s hs
  apply (hv s (low_mem hs)).trans ((low_radius (Finset.mem_Icc.mp hs).2).trans ?_)
  exact (div_le_self (by positivity) (by norm_num : (1:ℝ)≤8)).trans
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd) (by linarith))

theorem low_good {ε : ℝ} {m S : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (hε : 0<ε) (hu : ε<1/2) (H : LevelTail ε m c S) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ∀ s ∈ Finset.Icc 1 (2*(12*degree ε d+2)),
        ‖semicircleCollision (retainedWith ε c S d) s v‖ ≤ (d:ℝ)^(-(1/2:ℝ)+ε/4)) :=
  low_good_of_common hε (common_good hε hu H)

private theorem total_escape {ε : ℝ} {d m : ℕ} (f : DerivationTree →₀ ℝ) (v : Fin m → Fin d → ℝ)
    (h : ∀ s ∈ testedLevels ε d, ‖semicircleCollision f s v‖ ≤ levelRadius ε d s) :
    ∑ s ∈ Finset.Ico 1 (levels ε d), ‖semicircleCollision f s v‖ ≤ 1/32 := by
  have hj : 0<(levels ε d:ℝ) := by exact_mod_cast pos_levels ε d
  have hc : ((Finset.Ico 1 (levels ε d)).card:ℝ) ≤ levels ε d := by exact_mod_cast (by simp : (Finset.Ico 1 (levels ε d)).card ≤ levels ε d)
  have hh := Finset.sum_le_sum (fun s hs => (h s (escape_mem hs)).trans (escape_radius ε d s))
  simp only [Finset.sum_const,nsmul_eq_mul] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_right hc (by positivity : 0≤1/(32*(levels ε d:ℝ)))).trans_eq (by field_simp))

/-- Terminal-chain orthogonality supplies the edge from the same marginal tails. -/
theorem edge_good_of_common {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (hmc : IsCalibratedHorizontalFamily hε hu m c)
    (H : CommonLevelGood ε m c (witness hε hu).size) :
    let S := (witness hε hu).size
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      QFBound (evaluate v (retainedWith ε c S d)) (2+edgeMargin ε d)) := by
  intro S
  let P := witness hε hu
  have hdata : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) ∧
      (∀ᶠ d in atTop, c d 1 = 0) ∧ (∀ᶠ d in atTop, leadingVariance (aspect d (m d)) (retainedWith ε c S d) ≤ 1) := by
    rcases hmc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨P.endpointPrimalAdmissible,P.eventually_primal_coefficients.mono fun _ h => h.1,
        P.eventually_primal_variance.mono fun _ h => h.2⟩
    · exact ⟨P.endpointDualAdmissible,P.eventually_dual_coefficients.mono fun _ h => h.1,
        P.eventually_dual_variance.mono fun _ h => h.2⟩
  have hterm : GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ‖horizontalRecurrenceLevel (retainedWith ε c S d) (levels ε d) v‖ ≤ d) := by
    have ht : Tendsto (fun d : ℕ => 2/(d:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    apply feedback_good_of_rate (r:=fun d => ENNReal.ofReal (2/(d:ℝ))) (by simpa using ENNReal.tendsto_ofReal ht)
    filter_upwards [eventually_gt_atTop (0:ℕ),hdata.1.aspect_range,hdata.2.1,hdata.2.2] with d hd hg hc hv
    have hj : 2 ≤ levels ε d := (by omega : 2≤12*degree ε d+2).trans (polynomialEscapeLength_ge _ _)
    simp_rw [not_le,horizontalRecurrenceLevel_pos _ (by omega : 0< levels ε d)]
    exact TerminalChain.retained_terminal_norm_failure hd (by linarith only [hg.1])
      (by unfold aspect; apply le_of_eq; ring) _ _ _ _ hc hv _ hj
  apply (hterm.and H).mono
  filter_upwards [polynomialEscapeLength_growth (degree ε)] with d hd v hv
  let D := 12*(degree ε d:ℝ)+2
  have hD : 2≤ D := by dsimp [D]; linarith only [Nat.cast_nonneg (α:=ℝ) (degree ε d)]
  have hD0 : 0< D := by linarith
  apply retained_edge_of_collision_sum _ _ (b:=1/(2*D)) (by positivity)
    ((div_le_iff₀ (by positivity)).mpr (by linarith)) _
    ((by omega : 2≤12*degree ε d+2).trans (polynomialEscapeLength_ge _ _))
    ((total_escape _ _ hv.2).trans (by norm_num)) (hv.1.trans_lt hd)
  change (1/(2*D))^2 ≤ 1/(2*D^2)
  field_simp
  nlinarith only [sq_nonneg D]

theorem edge_good {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (hmc : IsCalibratedHorizontalFamily hε hu m c)
    (H : LevelTail ε m c (witness hε hu).size) :
    let S := (witness hε hu).size
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      QFBound (evaluate v (retainedWith ε c S d)) (2+edgeMargin ε d)) :=
  edge_good_of_common hε hu hmc (common_good hε hu H)

/-- The harmonic cost over the activation horizon fits inside every positive power. -/
theorem activation_harmonic_subpower {ε η : ℝ} (hε : 0<ε) (hu : ε<1/2) (hp : 0 < η) :
    ∀ᶠ d : ℕ in atTop, (4*Real.exp 2)*(1+Real.log (12*degree ε d+2:ℕ)) ≤ (d:ℝ)^η := by
  have hl := ((isLittleO_log_rpow_atTop hp).comp_tendsto (tendsto_natCast_atTop_atTop (R:=ℝ))).def
    (show 0<1/(8*Real.exp 2) by positivity)
  filter_upwards [hl,levels_le_dimension hε hu,eventually_ge_atTop (1:ℕ),
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1]
    with d hl hj hd h1
  have hd1 : (1:ℝ)≤ d := by exact_mod_cast hd
  have hcast : ((12*degree ε d+2:ℕ):ℝ) ≤ levels ε d := by exact_mod_cast polynomialEscapeLength_ge (degree ε) d
  have hD := hcast.trans hj
  have hlog := Real.log_le_log (by positivity) hD
  change 1≤ Real.log d at h1
  change ‖Real.log d‖ ≤ 1/(8*Real.exp 2)*‖(d:ℝ)^η‖ at hl
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hd1),Real.norm_eq_abs,abs_of_nonneg (by positivity)] at hl
  have hh := mul_le_mul_of_nonneg_left hl (show 0≤8*Real.exp 2 by positivity)
  have he : (8*Real.exp 2)*(1/(8*Real.exp 2)*(d:ℝ)^η)=(d:ℝ)^η := by field_simp
  rw [he] at hh
  exact (mul_le_mul_of_nonneg_left (show 1+Real.log (12*degree ε d+2:ℕ) ≤ 2*Real.log d by linarith) (by positivity : 0≤4*Real.exp 2)).trans (by linarith only [hh])

/-- Simultaneous operator bounds on the activation and dual-energy levels. -/
def SimultaneousLowGood (ε : ℝ) (m : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ) : Prop :=
  GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
    ∀ s ∈ Finset.Icc 1 (2*(12*degree ε d+2)),
      ‖semicircleCollision (retainedWith ε c S d) s v‖ ≤ (d:ℝ)^(-(1/2:ℝ)+ε/4))

/-- The higher-location signed activation estimate, using the independently obtained edge. -/
theorem later_good_of_edge_and_low {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (edge : GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      QFBound (evaluate v (retainedWith ε c (witness hε hu).size d)) (2+edgeMargin ε d)))
    (low : SimultaneousLowGood ε m c (witness hε hu).size) :
    let S := (witness hε hu).size
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ‖laterCollisionSum (degree ε d) (retainedWith ε c S d) v‖ ≤ seedRate ε d) := by
  intro S
  apply (edge.and low).mono
  filter_upwards [activation_harmonic_subpower hε hu (show 0 < ε/4 by positivity),eventually_ge_atTop (1:ℕ)] with d hh hd v hv
  obtain ⟨ht,ht',hts⟩ := edgeMargin_budget (ε:=ε) d
  apply (laterCollisionSum_harmonic_bound _ _ _ (by positivity : 0≤(d:ℝ)^(-(1/2:ℝ)+ε/4)) ht ht' hts hv.1
    (fun s hs => hv.2 s (Finset.mem_Icc.mpr (by obtain ⟨a,b⟩ := Finset.mem_Ico.mp hs; omega)))).trans
  refine (mul_le_mul_of_nonneg_right hh (by positivity)).trans_eq ?_
  unfold seedRate
  rw [←Real.rpow_add (by exact_mod_cast hd : 0<(d:ℝ))]
  congr 1
  ring

/-- The higher-location signed activation estimate, using the independently obtained edge. -/
theorem later_good_of_common {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (hmc : IsCalibratedHorizontalFamily hε hu m c)
    (H : CommonLevelGood ε m c (witness hε hu).size) :
    let S := (witness hε hu).size
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ‖laterCollisionSum (degree ε d) (retainedWith ε c S d) v‖ ≤ seedRate ε d) :=
  later_good_of_edge_and_low hε hu (edge_good_of_common hε hu hmc H) (low_good_of_common hε H)

theorem later_good {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (hmc : IsCalibratedHorizontalFamily hε hu m c)
    (H : LevelTail ε m c (witness hε hu).size) :
    let S := (witness hε hu).size
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ‖laterCollisionSum (degree ε d) (retainedWith ε c S d) v‖ ≤ seedRate ε d) :=
  later_good_of_common hε hu hmc (common_good hε hu H)

/-- Horizontal witness controls from independent spectral-edge and low-level estimates. -/
theorem witness_control_of_edge_and_low {ε : ℝ} (hε : 0<ε) (hu : ε<1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (edge : GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      QFBound (evaluate v (retainedWith ε c (witness hε hu).size d)) (2+edgeMargin ε d)))
    (low : SimultaneousLowGood ε m c (witness hε hu).size) :
    HorizontalWitnessControl ε m (witness hε hu).size c := by
  let S := (witness hε hu).size
  have hr := seedRate_small hε hu
  refine ⟨edge,fun d => seedRate ε d+seedRate ε d,hr.add hr,?_⟩
  apply ((edge.and low).and (later_good_of_edge_and_low hε hu edge low)).mono
  filter_upwards [firstCollisionPropagator_small hε hu,eventually_ge_atTop (1:ℕ)] with d hp hd v hv
  let K := degree ε d
  let f := retainedWith ε c S d
  have hd0 : 0<(d:ℝ) := by exact_mod_cast hd
  have hfirst := hv.1.2 1 (Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩)
  have hker := norm_aeval_le_of_QFBound hv.1.1 (firstCollisionPropagator K) (Real.rpow_nonneg hd0.le _) hp
  have hnorm := (norm_mul_le _ _).trans (mul_le_mul hker hfirst (norm_nonneg _) (Real.rpow_nonneg hd0.le _))
  have he : (d:ℝ)^(ε/4)*(d:ℝ)^(-(1/2)+ε/4)=seedRate ε d := by
    rw [←Real.rpow_add hd0]; unfold seedRate; congr 1; ring
  rw [he] at hnorm
  change QFBound (horizonErr _ _ (evaluate v f) (evaluateFramed v
    (properHorizontalPolynomial (activationCoefficients K) (12*K+2) f))) _
  apply RadialCoefficientTransfer.qfBound_of_symmetric_operatorNorm
  · rw [positiveLocalizedActivation_eq_variancePolynomial,horizonErr_variancePolynomial v _ (activationCoefficients_one K)]
    rw [Matrix.IsSymm,Matrix.transpose_sum]
    exact Finset.sum_congr rfl fun j _ => ((semicircleError_isSymm f j.val v).smul _).eq
  · rw [activation_horizon_signed_split]
    exact (norm_add_le _ _).trans (add_le_add hnorm hv.2)

/-- Both horizontal construction controls from one family of per-level probability tests. -/
theorem witness_control_of_common {ε : ℝ} (hε : 0<ε) (hu : ε<1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (hmc : IsCalibratedHorizontalFamily hε hu m c)
    (H : CommonLevelGood ε m c (witness hε hu).size) :
    HorizontalWitnessControl ε m (witness hε hu).size c :=
  witness_control_of_edge_and_low hε hu (edge_good_of_common hε hu hmc H) (low_good_of_common hε H)

theorem witness_control {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (_hs : ε≤1/4)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (hmc : IsCalibratedHorizontalFamily hε hu m c)
    (H : LevelTail ε m c (witness hε hu).size) :
    HorizontalWitnessControl ε m (witness hε hu).size c :=
  witness_control_of_common hε hu hmc (common_good hε hu H)

/-- The same second moments give a sixteenth of escape slack for finite-label backtracks. -/
theorem backtrack_good {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (hmc : IsCalibratedHorizontalFamily hε hu m c) :
    let S := (witness hε hu).size
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ∑ s ∈ Finset.Ico 1 (levels ε d), ‖backtrackNormCorrection (retainedWith ε c S d) s v‖ ≤ 1/16) := by
  intro S
  let P := witness hε hu
  let C : ℝ := 2*(1+12*300000000)^2*(1+300000000)
  have hC : 0≤ C := by dsimp [C]; positivity
  have hm : ∀ᶠ d : ℕ in atTop, 0 < m d := by
    rcases hmc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (feedback_dimensions P.endpointPrimalAdmissible).mono fun _ h => h.2.2
    · exact (feedback_dimensions P.endpointDualAdmissible).mono fun _ h => h.2.2
  have ht := (levels_fourth_div_tendsto_zero hε hu).const_mul (256*C)
  apply feedback_good_of_rate (r:=fun d => ENNReal.ofReal ((256*C)*((levels ε d:ℝ)^4/d))) (by simpa using ENNReal.tendsto_ofReal ht)
  filter_upwards [calibrated_backtrack_energy hε hu hs hmc,hm,eventually_gt_atTop (0:ℕ)] with d hB hm hd
  let J := levels ε d
  let I := Finset.Ico 1 J
  let f := retainedWith ε c S d
  let B := fun s (v : Fin (m d) → Fin d → ℝ) => backtrackNormCorrection f s v
  let Y := fun v => (J:ℝ)*∑ s ∈ I, ((B s v)^2).trace
  let μ := gaussianSample d (m d)
  have hcal : (m d:ℝ)/(d:ℝ)^2=aspect d (m d)/2 := by unfold aspect; ring
  have hi (s) (hs : s∈I) : Integrable (fun v => ((B s v)^2).trace) μ :=
    (IsPolyFn.trace_pow (backtrackNormCorrection_isPolyFn hd hm hcal f (Finset.mem_Ico.mp hs).1) 2).integrable
  have hn (s) (hs : s∈I) (v) : ‖B s v‖^2 ≤ ((B s v)^2).trace :=
    norm_even_le_symmetric_trace (backtrackNormCorrection_isSymm hd hm hcal f (Finset.mem_Ico.mp hs).1 v) (by decide : 0<1)
  have hc : (I.card:ℝ)≤ J := by exact_mod_cast (show I.card≤ J by simp [I])
  have hsq (v) : (∑ s ∈ I, ‖B s v‖)^2 ≤ Y v := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq I (fun _ => (1:ℝ)) (fun s => ‖B s v‖)
    simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at h
    exact h.trans (mul_le_mul hc (Finset.sum_le_sum fun s hs => hn s hs v)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))
  have hsum : (∫ v,Y v ∂μ) ≤ C*(J:ℝ)^4/d := by
    simp only [Y,integral_const_mul,integral_finsetSum I hi]
    calc _ ≤ (J:ℝ)*∑ _s ∈ I, C*(J:ℝ)^2/d := by
            apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (Nat.cast_nonneg _)
            intro s hs
            apply (hB s (Finset.mem_Ico.mp hs).1).trans
            have hle : (s:ℝ)≤ J := by exact_mod_cast (Finset.mem_Ico.mp hs).2.le
            gcongr
         _ = (J:ℝ)*((I.card:ℝ)*(C*(J:ℝ)^2/d)) := by simp
         _ ≤ (J:ℝ)*((J:ℝ)*(C*(J:ℝ)^2/d)) := by gcongr
         _ = _ := by ring
  apply (measure_mono (t:={v | 1/256 ≤ Y v}) ?_).trans
  · have h := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall (fun v => (sq_nonneg _).trans (hsq v)))
      ((integrable_finsetSum I hi).const_mul (J:ℝ) : Integrable Y μ) (1/256)
    rw [←ofReal_measureReal (measure_ne_top μ _)]
    apply ENNReal.ofReal_le_ofReal
    change _ ≤ 256*C*((J:ℝ)^4/d)
    calc _ ≤ 256*(C*(J:ℝ)^4/d) := by linarith only [h,hsum]
         _ = _ := by ring
  · intro v hv
    have h : 1/16 < ∑ s ∈ I, ‖B s v‖ := lt_of_not_ge hv
    exact (show (1/256:ℝ) ≤ (∑ s ∈ I, ‖B s v‖)^2 by nlinarith only [sq_nonneg ((∑ s ∈ I, ‖B s v‖)-1/16),h]).trans (hsq v)

/-- The separate random-sector escape task follows from the marginal test. -/
theorem escape_random_good {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (hmc : IsCalibratedHorizontalFamily hε hu m c)
    (H : LevelTail ε m c (witness hε hu).size) :
    let S := (witness hε hu).size
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ∑ s ∈ Finset.Ico 2 (levels ε d), ‖randomCollisionPart (retainedWith ε c S d) s v‖ ≤ 1/8) := by
  intro S
  apply ((common_good hε hu H).and (backtrack_good hε hu hs hmc)).mono
  exact Eventually.of_forall fun d v hv => by
    let f := retainedWith ε c S d
    let I := Finset.Ico 1 (levels ε d)
    have hsum (s) (hs : s∈I) : ‖randomCollisionPart f s v‖ ≤ ‖semicircleCollision f s v‖+‖backtrackNormCorrection f s v‖ := by
      have he := semicircleCollision_eq_three_sectors f (Finset.mem_Ico.mp hs).1 v
      change _=randomCollisionPart f s v+backtrackNormCorrection f s v at he
      rw [←add_sub_cancel_right (randomCollisionPart f s v) (backtrackNormCorrection f s v),←he]
      exact norm_sub_le _ _
    have h := Finset.sum_le_sum hsum
    rw [Finset.sum_add_distrib] at h
    have htot := total_escape _ _ hv.1
    apply (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left (by decide : 1≤2))
      (fun s _ _ => norm_nonneg (randomCollisionPart f s v))).trans
    linarith only [h,htot,hv.2]

/-- At the first level the small-tree piece and finite bias leave enough room
to bound the actual signed sum over all pairs containing a long tree. -/
theorem first_long_good {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (hmc : IsCalibratedHorizontalFamily hε hu m c)
    (H : LevelTail ε m c (witness hε hu).size) :
    let S := (witness hε hu).size
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ‖ShortCollision.firstLongPairs (ShortCollision.firstCutoff d) (retainedWith ε c S d) v‖ ≤
        (d:ℝ)^(-(1/2:ℝ)+ε/4)/4) := by
  intro S
  let P := witness hε hu
  let f := retainedWith ε c S
  have hdata : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) ∧ (∀ᶠ d in atTop, ∀ j, |c d j|≤5) := by
    rcases hmc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨P.endpointPrimalAdmissible,P.eventually_primal_coefficients.mono fun _ h => h.2⟩
    · exact ⟨P.endpointDualAdmissible,P.eventually_dual_coefficients.mono fun _ h => h.2⟩
  have hη : 0<ε/8 := by positivity
  have hshort : GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ‖randomCollisionPart (ShortCollision.shortInput (ShortCollision.firstCutoff d) (f d)) 1 v‖ ≤
        (d:ℝ)^(-(1/2:ℝ)+ε/8)/4) := by
    have ht := (tendsto_rpow_neg_atTop zero_lt_one).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    apply feedback_good_of_rate (r:=fun d => ENNReal.ofReal ((d:ℝ)^(-(1:ℝ)))) (by simpa using ENNReal.tendsto_ofReal ht)
    filter_upwards [ShortCollision.short_first_tail hη 1,feedback_dimensions hdata.1,hdata.2,eventually_ge_atTop (1:ℕ)]
      with d h hm hc hd
    have hm' : (m d:ℝ)/(d:ℝ)^2 ≤ 1 := by
      apply (div_le_iff₀ (by exact_mod_cast (show 0< d^2 by positivity))).mpr
      exact_mod_cast (show m d≤1*d^2 by simpa using hm.2.1)
    simpa only [not_le,Nat.cast_one] using h (m d) (f d) hm' (retained_coefficient_abs_le _ _ _ _ hc)
  apply ((common_good hε hu H).and hshort).mono
  filter_upwards [calibrated_first_collision_bias hε hu hs hmc,eventually_ge_atTop (1:ℕ),
    ((tendsto_rpow_atTop hη).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 4]
    with d hb hd hg v hv
  let r := (d:ℝ)^(-(1/2:ℝ)+ε/8)
  have hd1 : (1:ℝ)≤ d := by exact_mod_cast hd
  have hroom : 4*r ≤ (d:ℝ)^(-(1/2:ℝ)+ε/4) := by
    apply (mul_le_mul_of_nonneg_right hg (show 0≤ r by positivity)).trans_eq
    change (d:ℝ)^(ε/8)*(d:ℝ)^(-(1/2:ℝ)+ε/8)=_
    rw [←Real.rpow_add (zero_lt_one.trans_le hd1)]; congr 1; ring
  have hfirst := hv.1 1 (low_mem (Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩))
  have he := hfirst.trans (low_radius (by omega : 1≤2*(12*degree ε d+2)))
  have hb' := (hb v).trans (div_le_div_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le hd1 (show -(1/2:ℝ)≤-(1/2)+ε/8 by linarith)) (by norm_num : (0:ℝ)≤2))
  let T := randomCollisionPart (ShortCollision.shortInput (ShortCollision.firstCutoff d) (f d)) 1 v
  let B := backtrackNormCorrection (f d) 1 v
  let E := semicircleCollision (f d) 1 v
  let L := ShortCollision.firstLongPairs (ShortCollision.firstCutoff d) (f d) v
  have hid : E=T+L+B := by
    have h := semicircleCollision_eq_three_sectors (f d) (by decide : 0<1) v
    change _=randomCollisionPart (f d) 1 v+B at h
    rwa [ShortCollision.first_split (ShortCollision.firstCutoff d)] at h
  have hL : L=E-B-T := by rw [hid]; abel
  change ‖L‖≤_
  rw [hL]
  have hT : ‖T‖≤ r/4 := hv.2
  have hB : ‖B‖≤ r/2 := hb'
  have hE : ‖E‖≤ r/8 := he
  linarith only [norm_sub_le (E-B) T,norm_sub_le E B,hT,hB,hE,hroom,show 0≤ r by positivity]

end EllipsoidFitting.Roadmap.HorizontalTasks

end

/-! ## `critical_mixed_calibrated` -/

section

/-! # The coefficient-energy input for the calibrated upper mixed score -/

open MeasureTheory Filter
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap
open EllipsoidFitting.Graph Quantitative Quantitative.polynomialWitness FreshDiagonal

/-- Sum of the clipped one-column coefficient energies on the actual upper
sample, at the witness's retained cutoff and activation degree. -/
noncomputable def dualMixedCoefficientEnergy {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (d : ℕ) : ℝ :=
  let P := witness hε hu
  let J := scoreCoefficient (retainedWith ε P.dualCoefficients P.size d) (degree ε d)
  ∑ i : Fin d, ∫ v, min ((2/(d:ℝ))*frobInner (J v i) (J v i)) ((d:ℝ)^2)
    ∂gaussianSample d (P.samplePlus d)

/-- This bound on the calibrated coefficient energies suffices for the mixed
test in the upper-window proof. -/
theorem mixed_collision_trace_moment_of_coefficient_energy {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hE : ∀ᶠ d : ℕ in atTop, dualMixedCoefficientEnergy hε hu d ≤ (d:ℝ)^(1+ε/2)) :
    CriticalGram.ClippedSecondMoment (ε/2) (dualGramScore hε hu .mixed) := by
  let P := witness hε hu
  exact mixed_clippedSecondMoment_of_energy (n:=P.samplePlus) (K:=degree ε) (η:=ε/2)
    (fun d => retainedWith ε P.dualCoefficients P.size d)
    ((feedback_dimensions P.endpointDualAdmissible).mono fun _ h => h.2.2) hE

/-- By exchangeability it suffices to bound the clipped energy at column
zero by the slack alone, with the actual upper witness and degree schedule. -/
theorem mixed_collision_trace_moment_of_first_column {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hE : ∀ᶠ d : ℕ in atTop, ∀ hd : 0 < d,
      let P := witness hε hu
      let i : Fin d := ⟨0,hd⟩
      let J := scoreCoefficient (retainedWith ε P.dualCoefficients P.size d) (degree ε d)
      (∫ v, min ((2/(d:ℝ))*frobInner (J v i) (J v i)) ((d:ℝ)^2)
        ∂gaussianSample d (P.samplePlus d)) ≤ (d:ℝ)^(ε/2)) :
    CriticalGram.ClippedSecondMoment (ε/2) (dualGramScore hε hu .mixed) := by
  let P := witness hε hu
  filter_upwards [hE,feedback_dimensions P.endpointDualAdmissible,
    eventually_ge_atTop (1:ℕ)] with d he hm hd
  have hd' : 0 < d := by omega
  apply (mixedTrace_clipped_one_column hd' hm.2.2 (retainedWith ε P.dualCoefficients P.size d)
    (degree ε d) ⟨0,hd'⟩).trans
  rw [Real.rpow_add (Nat.cast_pos.mpr hd'),Real.rpow_one]
  exact mul_le_mul_of_nonneg_left (he hd') (Nat.cast_nonneg _)

end EllipsoidFitting.Roadmap

end

/-! ## `critical_mixed_leaf_fresh` -/

section

/-! # The distinct-row sector of the leaf and the activated tail

The leaf is tested on a row excluded from the horizontal tail. Cross terms
between different leaf rows survive only when each tail uses the other row.
The signed one-row deletion energy bounds those terms. -/

open Matrix MeasureTheory
open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.MixedLeaf
open EllipsoidFitting.Graph Quantitative Graph.ProperRecursion Graph.OriginalEstimatesProof
  RemainingScaffold.FreshQuadraticGate RemainingScaffold.ProductVariance Graph.VerticalMPCollision

private abbrev Smpl (d m : ℕ) := Fin m → Fin d → ℝ
open private deleted_poly from roadmap.critical_mixed_leaf_covariance

private theorem integral_by_row {d n : ℕ} (r : Fin (n+1)) (F : Smpl d (n+1) → ℝ) (hp : IsPolyFn F) :
    (∫ v,F v ∂gaussianSample d (n+1)) =
      ∫ w, ∫ x,F (r.insertNth x w) ∂gaussianPoint d ∂gaussianSample d n := by
  have h := insertNth_measurePreserving (μ:=gaussianPoint d) r
  change MeasurePreserving _ ((gaussianPoint d).prod (gaussianSample d n)) (gaussianSample d (n+1)) at h
  have hm := integral_map (μ:=(gaussianPoint d).prod (gaussianSample d n))
    h.measurable.aemeasurable hp.continuous.measurable.aestronglyMeasurable
  rw [h.map_eq] at hm
  exact hm.trans (integral_prod_symm _ (h.integrable_comp_of_integrable hp.integrable))

private theorem row_poly {d m : ℕ} (r : Fin m) (i j : Fin d) :
    IsPolyFn (fun v : Smpl d m => leafRow (v r) i j) := by
  obtain ⟨p,hp⟩ := FramedShape.leaf.toShape.matrix_isPolyFn (m:=1) i j
  refine ⟨MvPolynomial.rename (fun a : Fin 1 × Fin d => (r,a.2)) p,fun v => ?_⟩
  rw [MvPolynomial.eval_rename]
  exact hp _

/-- One summand of the distinct-row sector. -/
noncomputable def freshTest {d n : ℕ} (r : Fin (n+1)) (A : Smpl d n → Mat d) (v : Smpl d (n+1)) :=
  frobInner (leafRow (v r)) (A (deleteRow r v))

private theorem freshTest_poly {d n : ℕ} (r : Fin (n+1)) (A : Smpl d n → Mat d)
    (hp : ∀ i j, IsPolyFn fun v => A v i j) : IsPolyFn (freshTest r A) := by
  change IsPolyFn (fun v => frobInner (leafRow (v r)) (A (deleteRow r v)))
  simp only [frobInner_eq_sum]
  exact IsPolyFn.sum _ (fun i _ => IsPolyFn.sum _ (fun j _ =>
    (row_poly r i j).mul (deleted_poly r (hp i j))))

private theorem pair_integrable {d n : ℕ} (A : Smpl d n → Mat d)
    (hp : ∀ i j, IsPolyFn fun v => A v i j) :
    Integrable (fun v => frobInner (A v) (A v)) (gaussianSample d n) := by
  simp only [frobInner_eq_sum]
  exact (IsPolyFn.sum _ (fun i _ => IsPolyFn.sum _ (fun j _ => (hp i j).mul (hp i j)))).integrable

private noncomputable def gain (d : ℕ) : ℝ := 2*leafConstant/(d:ℝ)^3

private theorem gain_nonneg (d : ℕ) : 0 ≤ gain d :=
  div_nonneg (mul_nonneg (by norm_num) leafConstant_nonneg) (by positivity)

theorem freshTest_sq_le {d n : ℕ} (hd : 0< d) (r : Fin (n+1)) (A : Smpl d n → Mat d)
    (hp : ∀ i j, IsPolyFn fun v => A v i j) (hs : ∀ v, (A v).IsSymm) :
    (∫ v, freshTest r A v^2 ∂gaussianSample d (n+1)) ≤
      (2*leafConstant/(d:ℝ)^3)*∫ v, frobInner (A v) (A v) ∂gaussianSample d n := by
  have hpoly := (freshTest_poly r A hp).pow 2
  rw [integral_by_row r _ hpoly,←integral_const_mul]
  have h := insertNth_measurePreserving (μ:=gaussianPoint d) r
  change MeasurePreserving _ ((gaussianPoint d).prod (gaussianSample d n)) (gaussianSample d (n+1)) at h
  have hi : Integrable (fun p : (Fin d → ℝ) × Smpl d n => freshTest r A (r.insertNth p.1 p.2)^2)
      ((gaussianPoint d).prod (gaussianSample d n)) := h.integrable_comp_of_integrable hpoly.integrable
  apply integral_mono hi.integral_prod_right ((pair_integrable A hp).const_mul _)
  intro w
  change (∫ x, freshTest r A (r.insertNth x w)^2 ∂gaussianPoint d) ≤ _
  simpa only [freshTest,Fin.insertNth_apply_same,deleteRow_insertNth] using leafRow_pair_sq_le hd (A w) (hs w)

private theorem freshTest_orthogonal {d n : ℕ} (r : Fin (n+1)) (A : Smpl d n → Mat d)
    (ha : ∀ i j, IsPolyFn fun v => A v i j) (F : Smpl d (n+1) → ℝ) (hf : IsPolyFn F)
    (hF : ∀ w x, F (r.insertNth x w)=F (r.insertNth 0 w)) :
    (∫ v, freshTest r A v * F v ∂gaussianSample d (n+1)) = 0 := by
  rw [integral_by_row r _ ((freshTest_poly r A ha).mul hf)]
  have h (w : Smpl d n) : (∫ x, freshTest r A (r.insertNth x w)*F (r.insertNth x w) ∂gaussianPoint d)=0 := by
    have hh (x : Fin d → ℝ) : freshTest r A (r.insertNth x w)*F (r.insertNth x w) =
        frobInner (leafRow x) (A w) * F (r.insertNth 0 w) := by
      rw [hF w x]
      simp [freshTest]
    simp_rw [hh,integral_mul_const,leafRow_pair_mean,zero_mul]
  simp only [h,integral_zero]

private noncomputable def thin {d n : ℕ} (H : FramedCombination) (p : Fin (n+1)) (w : Smpl d (n+1)) :
    Mat d := evaluateFramed (deleteRow p w) H

private theorem thin_ignores {d n : ℕ} (H : FramedCombination) (r : Fin (n+2)) (p : Fin (n+1))
    {s : Fin (n+2)} (hs : r.succAbove p=s) (w : Smpl d (n+1)) (x : Fin d → ℝ) :
    freshTest r (thin H p) (s.insertNth x w) = freshTest r (thin H p) (s.insertNth 0 w) := by
  have hi (j : Fin (n+2)) (hj : j≠s) : s.insertNth (α:=fun _ => Fin d → ℝ) x w j = s.insertNth (α:=fun _ => Fin d → ℝ) 0 w j := by
    obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq hj
    simp
  have hr := Fin.ne_succAbove r p
  rw [hs] at hr
  have hd : deleteRow p (deleteRow r (s.insertNth x w)) = deleteRow p (deleteRow r (s.insertNth 0 w)) := by
    funext j
    apply hi
    rw [←hs]
    exact fun h => Fin.succAbove_ne p j (Fin.succAbove_right_injective h)
  simp only [freshTest,thin,hi r hr,hd]

/-- The sum of all leaf terms whose sample row is absent from the tail. -/
noncomputable def freshLeafScore {d n : ℕ} (H : FramedCombination) (v : Smpl d (n+1)) :=
  ∑ r, freshTest r (fun w => evaluateFramed w H) v

/-- The complementary terms are precisely the horizontal labelings using
the physical row of the leaf. -/
theorem leaf_pair_split {d n : ℕ} (H : FramedCombination) (v : Smpl d (n+1)) :
    frobInner (FramedShape.leaf.toShape.matrix v) (evaluateFramed v H) =
      freshLeafScore H v + ∑ r, frobInner (leafRow (v r))
        (evaluateFramed v H - evaluateFramed (deleteRow r v) H) := by
  have hleaf : FramedShape.leaf.toShape.matrix v = ∑ r, leafRow (v r) := by
    ext i j
    by_cases hij : i=j
    · subst j
      simp only [leafRow,Matrix.sum_apply,FramedShape.matrix_diag_eq_zero,Finset.sum_const_zero]
    · simp only [Matrix.sum_apply,leafRow,SeedAlgebra.leaf_matrix_apply_of_ne _ i j hij,Fin.sum_univ_one]
  have he (s : Finset (Fin (n+1))) :
      frobInner (∑ r ∈ s,leafRow (v r)) (evaluateFramed v H) =
        ∑ r ∈ s, frobInner (leafRow (v r)) (evaluateFramed v H) := by
    induction s using Finset.induction_on with
    | empty => simp [frobInner]
    | insert r s hr ih => simp only [Finset.sum_insert hr,frobInner_add_left,ih]
  rw [hleaf,he,freshLeafScore,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  rw [freshTest,frobInner_sub_right]
  ring

private theorem independent_cross {d n : ℕ} (hd : 0< d) (H : FramedCombination) (hH : H ∈ horizontalSpace)
    (r s : Fin (n+2)) (hrs : r≠s) {V : ℝ}
    (hV : ∀ p : Fin (n+1), (∫ w : Smpl d (n+1), frobInner (evaluateFramed w H-thin H p w)
      (evaluateFramed w H-thin H p w) ∂gaussianSample d (n+1)) ≤ V) :
    (∫ v, freshTest r (fun w => evaluateFramed w H) v * freshTest s (fun w => evaluateFramed w H) v
      ∂gaussianSample d (n+2)) ≤ gain d*V := by
  let A := fun w : Smpl d (n+1) => evaluateFramed w H
  let X := fun a => freshTest (d:=d) (n:=n+1) a A
  obtain ⟨p,hp⟩ := Fin.exists_succAbove_eq (Ne.symm hrs)
  obtain ⟨q,hq⟩ := Fin.exists_succAbove_eq hrs
  let Y := freshTest r (thin (d:=d) H p)
  let Z := freshTest s (thin (d:=d) H q)
  have hA (i j : Fin d) : IsPolyFn (fun w => A w i j) := evaluateFramed_isPolyFn H i j
  have hT (k : Fin (n+1)) (i j : Fin d) : IsPolyFn (fun w => thin (d:=d) H k w i j) :=
    deleted_poly k (evaluateFramed_isPolyFn H i j)
  have hX (a) := freshTest_poly a A hA
  have hY := freshTest_poly r _ (hT p)
  have hZ := freshTest_poly s _ (hT q)
  have h₁ := freshTest_orthogonal r A hA Z hZ (thin_ignores H s q hq)
  have h₂ := freshTest_orthogonal s A hA Y hY (thin_ignores H r p hp)
  have h₃ := freshTest_orthogonal r _ (hT p) Z hZ (thin_ignores H s q hq)
  let D := fun (a : Fin (n+2)) (k : Fin (n+1)) => freshTest a (fun w => A w-thin H k w)
  have hD (a k v) : D a k v = X a v - freshTest a (thin H k) v := by
    simp only [D,X,freshTest,frobInner_sub_right]
  have hdpoly (k : Fin (n+1)) (i j : Fin d) : IsPolyFn (fun w => (A w - thin H k w) i j) := by
    simpa only [Matrix.sub_apply,sub_eq_add_neg,neg_one_mul] using
      (hA i j).add ((hT k i j).smul (-1))
  have hbound (a k) : (∫ v,D a k v ^2 ∂gaussianSample d (n+2)) ≤ gain d*V :=
    (freshTest_sq_le hd a _ (hdpoly k) (fun w => (evaluateFramed_horizontalSpace_isSymm w H hH).sub
      (evaluateFramed_horizontalSpace_isSymm _ H hH))).trans
        (mul_le_mul_of_nonneg_left (hV k) (gain_nonneg d))
  have hdP (a k) : IsPolyFn (D a k) := freshTest_poly a _ (hdpoly k)
  let μ := gaussianSample d (n+2)
  have hex (v) : X r v * X s v =
      D r p v*D s q v + freshTest r A v*Z v + freshTest s A v*Y v - freshTest r (thin H p) v*Z v := by
    simp only [hD,Y,Z,X]
    ring
  change (∫ v,X r v*X s v ∂μ) ≤ _
  simp_rw [hex]
  have hI := ((hdP r p).mul (hdP s q)).integrable
  have hI₁ := ((hX r).mul hZ).integrable
  have hI₂ := ((hX s).mul hY).integrable
  have hI₃ := (hY.mul hZ).integrable
  dsimp only [μ,Y,Z]
  rw [integral_sub (f:=fun v => D r p v*D s q v + freshTest r A v*Z v + freshTest s A v*Y v)
    ((hI.add hI₁).add hI₂) hI₃,integral_add (f:=fun v => D r p v*D s q v + freshTest r A v*Z v) (hI.add hI₁) hI₂,
    integral_add hI hI₁,h₁,h₂,h₃,add_zero,add_zero,sub_zero]
  have hcs := integral_mono hI
    ((((hdP r p).pow 2).integrable.add ((hdP s q).pow 2).integrable).const_mul (1/2:ℝ))
    (fun v => show D r p v*D s q v ≤ 1/2*(D r p v^2+D s q v^2) by nlinarith only [sq_nonneg (D r p v-D s q v)])
  rw [integral_const_mul] at hcs
  simp only [Pi.add_apply] at hcs
  rw [integral_add ((hdP r p).pow 2).integrable ((hdP s q).pow 2).integrable] at hcs
  linarith only [hcs,hbound r p,hbound s q]

/-- Diagonal terms cost the energy of the signed tail. Distinct leaf rows
cost only its single-row deletion energy. -/
theorem freshLeafScore_sq_le {d n : ℕ} (hd : 0< d) (H : FramedCombination) (hH : H ∈ horizontalSpace) {U V : ℝ}
    (hU : (∫ w : Smpl d (n+1), frobInner (evaluateFramed w H) (evaluateFramed w H)
      ∂gaussianSample d (n+1)) ≤ U)
    (hV : ∀ p : Fin (n+1), (∫ w : Smpl d (n+1), frobInner (evaluateFramed w H-thin H p w)
      (evaluateFramed w H-thin H p w) ∂gaussianSample d (n+1)) ≤ V) :
    (∫ v : Smpl d (n+2), freshLeafScore H v ^2 ∂gaussianSample d (n+2)) ≤
      ((n+2:ℕ):ℝ)*(2*leafConstant/(d:ℝ)^3)*(U+((n+1:ℕ):ℝ)*V) := by
  let A := fun w : Smpl d (n+1) => evaluateFramed w H
  let X := fun a => freshTest (d:=d) (n:=n+1) a A
  have hX (a) := freshTest_poly a A (fun i j => evaluateFramed_isPolyFn H i j)
  change (∫ v,(∑ r,X r v)^2 ∂gaussianSample d (n+2)) ≤ _
  have hex (v) : (∑ i, X i v)^2 = ∑ i, ∑ j, X i v*X j v := by
    rw [pow_two,Finset.sum_mul]; simp only [Finset.mul_sum]
  simp_rw [hex]
  rw [integral_finsetSum _ (fun r _ => integrable_finsetSum _ (fun s _ => ((hX r).mul (hX s)).integrable))]
  simp_rw [integral_finsetSum _ (fun s _ => ((hX _).mul (hX s)).integrable)]
  have bound (r : Fin (n+2)) : (∑ s, ∫ v,X r v*X s v ∂gaussianSample d (n+2)) ≤
      gain d*U + ((n+1:ℕ):ℝ)*(gain d*V) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
    apply add_le_add
    · simp only [←sq]
      exact (freshTest_sq_le hd r A (fun i j => evaluateFramed_isPolyFn H i j)
        (fun w => evaluateFramed_horizontalSpace_isSymm w H hH)).trans
          (mul_le_mul_of_nonneg_left hU (gain_nonneg d))
    · apply (Finset.sum_le_sum (fun s hs => independent_cross hd H hH r s (Finset.mem_erase.mp hs).1.symm hV)).trans_eq
      simp
  apply (Finset.sum_le_sum (fun r _ => bound r)).trans_eq
  simp [gain]
  ring

/-- The actual retained polynomial has bounded distinct-row leaf variance at
quadratic sample size and bounded second child-cost moment. -/
theorem retained_fresh_leaf_bound {d n : ℕ} (hd : 0< d) {γ : ℝ} (hg : 0≤γ)
    (hcal : ((n+1:ℕ):ℝ)/(d:ℝ)^2=γ/2) (c : ℕ → ℝ) (L D S K : ℕ) (hc : c 1=0)
    (hV : leadingVariance γ (retained c L D S) ≤ 1) :
    let f := retained c L D S
    let H := properHorizontalPolynomial (activationCoefficients K) (12*K+2) f
    (∫ v : Smpl d (n+2), (freshLeafScore H v)^2 ∂gaussianSample d (n+2)) ≤
      ((n+2:ℕ):ℝ)/(d:ℝ)^2 * (2*leafConstant)*(32+16*FiniteForcing.costMoment γ f) := by
  intro f H
  have hmass : VerticalTailVariance.orderedMass γ f ≤ 1 := by
    rwa [retained_leadingVariance_eq _ _ _ _ hc] at hV
  have hf : ∀ t ∈ f.support, Cactus.Proper t := retained_support_proper _ _ _ _ hc
  have hH := properHorizontalPolynomial_mem_horizontalSpace (activationCoefficients K) (12*K+2) f hf
  have hU := near_source_energy (K:=K) hd hg hcal.le f hf hmass
  let M := FiniteForcing.costMoment γ f
  have hv (p : Fin (n+1)) :
      (∫ w : Smpl d (n+1), frobInner (evaluateFramed w H-thin H p w)
        (evaluateFramed w H-thin H p w) ∂gaussianSample d (n+1)) ≤ 16*d*M/((n+1:ℕ):ℝ) := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [mul_comm]
    exact ChainEnergy.deleted_source_energy hd p hg hcal c L D S K hc hV
  apply (freshLeafScore_sq_le hd H hH hU hv).trans_eq
  dsimp only [M]
  field_simp [Nat.cast_ne_zero.mpr hd.ne']

end EllipsoidFitting.Roadmap.MixedLeaf

end
