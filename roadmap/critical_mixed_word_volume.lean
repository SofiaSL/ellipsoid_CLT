import roadmap.critical_masked_trace_moment
import roadmap.critical_selected_word_transfer
import roadmap.critical_remainder_word_mass
import roadmap.critical_window_tasks
import roadmap.critical_fluctuation_level_upper

/-! # Volume-restricted fourth moments suffice for the calibrated mixed score -/

open Filter Topology MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.CriticalGram
open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof HorizontalJoin HorizontalTasks
open private calibrated_backtrack_inputs from roadmap.critical_window_construction
open private score_weights_subpower from roadmap.critical_window_tasks
open private secondCostBound from roadmap.critical_remainder_word_mass

private theorem word_cut_price {D W M ε : ℝ} (hd : 1≤ D) (hw : 0≤ W) (hw' : W≤ D)
    (hc : M≤ D) (he : 0<ε) (hW : W^2≤ D^(ε/8)) (hlarge : 36≤ D^(ε/4)) :
    2*((W*D*(3/D^12))^2+D^2*(M*(8/D^15))+W^2*Real.sqrt (D^3*D^(-(1:ℝ)+ε/4))) ≤ D^(1+ε/2) := by
  have hd0 := zero_lt_one.trans_le hd
  have r : 0≤3/D^12 := by positivity
  have htwo := pow_le_pow_right₀ hd (by decide : 2≤12)
  have hthree := pow_le_pow_right₀ hd (by decide : 3≤15)
  have err : W*D*(3/D^12)≤3 := by
    rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
    have q : W*D≤ D^2 := (mul_le_mul_of_nonneg_right hw' hd0.le).trans_eq (sq D).symm
    linarith only [q,htwo]
  have bad : D^2*(M*(8/D^15))≤8 := by
    rw [←mul_div_assoc,←mul_div_assoc,div_le_iff₀ (by positivity)]
    have q := mul_le_mul_of_nonneg_left hc (sq_nonneg D)
    nlinarith only [hthree,q]
  have sqp : (D^(1+ε/8))^2 = D^3*D^(-(1:ℝ)+ε/4) := by
    rw [←Real.rpow_mul_natCast hd0.le,←Real.rpow_natCast D 3,←Real.rpow_add hd0]
    congr 1
    push_cast
    ring
  have small : W^2*Real.sqrt (D^3*D^(-(1:ℝ)+ε/4)) ≤ D^(1+ε/4) := by
    rw [←sqp,Real.sqrt_sq (Real.rpow_nonneg hd0.le _)]
    apply (mul_le_mul_of_nonneg_right hW (Real.rpow_nonneg hd0.le _)).trans_eq
    rw [←Real.rpow_add hd0]; congr 1; ring
  have unit : 1≤ D^(1+ε/4) := Real.one_le_rpow hd (by linarith only [he])
  have big : 36*D^(1+ε/4)≤ D^(1+ε/2) := by
    apply (mul_le_mul_of_nonneg_right hlarge (Real.rpow_nonneg hd0.le _)).trans_eq
    rw [←Real.rpow_add hd0]; congr 1; ring
  have good := pow_le_pow_left₀ (mul_nonneg (mul_nonneg hw hd0.le) r) err 2
  linarith only [good,bad,small,big,unit]

/-- For the upper witness the original mixed score follows from a fourth
trace of order `s⁴ d^(-1+ε/4)` at each selected mode `s`. The discarded volume is
controlled by the calibrated coefficient distribution for all word lengths. -/
theorem mixed_moment_of_word_volume_fourths {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    (hfourth : let P := witness hε hu
      ∀ᶠ d : ℕ in atTop, let f := retainedWith ε P.dualCoefficients P.size d
        ∀j∈modes (degree ε d), (∫v : Fin (P.samplePlus d) → Fin d → ℝ,
          let A := selectedMode f (P.size d) (wordCostBudget ε d) j.val v
          ((A*A.transpose)^2).trace ∂gaussianSample d (P.samplePlus d)) ≤ (j.val:ℝ)^4*(d:ℝ)^(-(1:ℝ)+ε/4)) :
    ClippedSecondMoment (ε/2) (dualGramScore hε hu .mixed) := by
  let P := witness hε hu
  have fam : IsCalibratedHorizontalFamily hε hu P.samplePlus P.dualCoefficients := Or.inr ⟨rfl,rfl⟩
  have grow := ((tendsto_rpow_atTop (by positivity : 0<ε/4)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 36
  filter_upwards [hfourth,calibrated_backtrack_inputs hε hu hs fam,calibrated_word_mass hε hu hs fam,
    score_weights_subpower hε hu (by positivity : 0<ε/8),low_horizon_lt_dimension hε hu,grow]
    with d hF ⟨hd,hdm,hc,_,hV,_⟩ hword hweight hdim hlarge
  let f := retainedWith ε P.dualCoefficients P.size d
  let K := degree ε d
  let W := ∑j∈modes K, (j.val:ℝ)*|activationCoefficients K j.val|
  let B := wordCostBudget ε d
  have hγ : 0≤ aspect d (P.samplePlus d) := by unfold aspect; positivity
  have mass : VerticalTailVariance.orderedMass (aspect d (P.samplePlus d)) f ≤1 := by
    simpa only [VerticalTailVariance.orderedMass,f,retainedWith,retained_leadingVariance_eq _ _ _ _ hc] using hV
  have hm : Monotone B := by
    intro i j h
    unfold B wordCostBudget
    dsimp only [secondCostBound]
    gcongr
  have hcoup (j) (hj : j∈modes K) : gaussianSample d (P.samplePlus d) {v |
      3/(d:ℝ)^12<‖randomCollisionPart f j.val v-selectedMode f (P.size d) B j.val v‖} ≤ ENNReal.ofReal (8/(d:ℝ)^15) := by
    have hl := (Finset.mem_filter.mp hj).2
    obtain ⟨n,hn⟩ : ∃n,j.val=n+2 := ⟨j.val-2,by omega⟩
    rw [hn]
    exact random_tail_word_volume_failure (n:=n) hd hdm hγ (by unfold aspect; ring)
      f (retained_support_proper _ _ _ _ hc) mass (retained_support_cost _ _ _ _) B hm hword
  have h := mixed_trace_of_masked_fourths hd (hd.trans_le hdm) f B
    (by positivity : 0≤3/(d:ℝ)^12) (by positivity : 0≤8/(d:ℝ)^15) hcoup hF
  have hW0 : 0≤ W := Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
  have hWb : W≤ weightBound K := activation_first_weighted_abs K
  have hW : W^2≤(d:ℝ)^(ε/8) := by
    apply (pow_le_pow_left₀ hW0 hWb 2).trans
    change 3*(1+weightBound K+(weightBound K)^2)≤(d:ℝ)^(ε/8) at hweight
    linarith only [hweight,hW0.trans hWb,sq_nonneg (weightBound K)]
  have hd1 : (1:ℝ)≤ d := by exact_mod_cast hd
  have hWd : W≤ d := by
    have h := Real.rpow_le_rpow_of_exponent_le hd1 (by linarith only [hu] : ε/8≤1)
    rw [Real.rpow_one] at h
    nlinarith only [hW,h,hd1,sq_nonneg (W-1)]
  have card : ((modes K).card:ℝ)≤ d := by
    have h := Finset.card_le_univ (modes K)
    simp only [Fintype.card_fin] at h
    change 2*(12*K+2)< d at hdim
    exact_mod_cast (show (modes K).card≤ d by omega)
  apply h.trans (word_cut_price hd1 hW0 hWd card hε hW hlarge)

end EllipsoidFitting.Roadmap.CriticalGram
