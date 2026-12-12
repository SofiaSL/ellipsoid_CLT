import roadmap.critical_gram_sparse_scores

/-! # Dimension slack in the two original upper-sample Gram estimates -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.CriticalGram
open Quantitative EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof HorizontalTasks HorizontalJoin

/-- Both upper scores admit a loss d^η in the signed sparse fourth trace
for any fixed 0 ≤ η < ε/4, including its unrestricted first frequency. -/
theorem upper_scores_of_sparse_deficits_rpow {ε η : ℝ} (he : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    (hη : 0≤η) (gap : η<ε/4) {C : ℝ} (hC : 0≤ C)
    (low : let P := witness he hu
      ∀ᶠ d : ℕ in atTop, let S := P.size d
        let f := retainedWith ε P.dualCoefficients P.size d
        ∀s∈Finset.Ico 1 (levels ε d),gramSparseDeficits ε d (P.samplePlus d) S f s≤
          (C*(d:ℝ)^η)*(s:ℝ)^2/d) :
    ClippedSecondMoment (ε/2) (dualGramScore he hu .mixed) ∧ NonlinearGramFluctuation he hu := by
  let P := witness he hu
  have fam : IsCalibratedHorizontalFamily he hu P.samplePlus P.dualCoefficients := Or.inr ⟨rfl,rfl⟩
  obtain ⟨H,hH,err⟩ := calibrated_gram_fourth_incidence he hu hs fam
  let T (d : ℕ) := (C+H)*(d:ℝ)^η
  have grow {a : ℝ} (ha : η< a) (b : ℝ) : ∀ᶠ d : ℕ in atTop,b*(d:ℝ)^η≤(d:ℝ)^a := by
    filter_upwards [((tendsto_rpow_atTop (sub_pos.mpr ha)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop b,eventually_gt_atTop (0:ℕ)] with d h hd
    have p : (0:ℝ)< d := by exact_mod_cast hd
    change b≤(d:ℝ)^(a-η) at h
    exact (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg p.le _)).trans_eq
      (by rw [←Real.rpow_add p]; congr 1; ring)
  have four : ∀ᶠ d : ℕ in atTop,let f := retainedWith ε P.dualCoefficients P.size d
      ∀s∈Finset.Ico 1 (levels ε d), (∫v : Fin (P.samplePlus d) → Fin d → ℝ,
        let A := gramApproximation f (P.size d) (wordCostBudget ε d) s v
        ((A*A.transpose)^2).trace ∂gaussianSample d (P.samplePlus d)) ≤ T d*(s:ℝ)^2/d := by
    filter_upwards [err,low,eventually_ge_atTop (1:ℕ)] with d diff rem hd f s loc
    have hh := le_of_abs_le (diff s loc)
    have h := rem s loc
    have hr := Real.one_le_rpow (by exact_mod_cast hd : (1:ℝ)≤ d) hη
    have hcost : H*(s:ℝ)^2/d ≤ H*(d:ℝ)^η*(s:ℝ)^2/d :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hH hr)
        (sq_nonneg _)) (Nat.cast_nonneg d)
    dsimp only [T]
    rw [add_mul,add_mul,add_div]
    linarith only [hh,h,hcost]
  constructor
  · apply mixed_moment_of_word_volume_fourths he hu hs
    filter_upwards [four,fixed_horizon_lt_escape ε 1,grow gap (C+H),eventually_ge_atTop (1:ℕ)] with d bound horizon mult hd f j hj
    have two := (Finset.mem_filter.mp hj).2
    have one : 1≤ j.val := by omega
    have b := bound j.val (Finset.mem_Ico.mpr ⟨one,by have := j.isLt; omega⟩)
    simp only [gramApproximation,ite_eq_right (show j.val≠1 by omega)] at b
    have pos : (0:ℝ)< d := by exact_mod_cast hd
    apply b.trans
    rw [show (d:ℝ)^(-(1:ℝ)+ε/4)=(d:ℝ)^(ε/4)/d by
          rw [←Real.rpow_sub_one pos.ne']; congr 1; ring,←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ pos.le
    rw [mul_comm (T d)]
    exact mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast one : (1:ℝ)≤ j.val) (by decide : 2≤4))
      mult (mul_nonneg (add_nonneg hC hH) (Real.rpow_nonneg pos.le _)) (by positivity)
  · apply nonlinear_fluctuation_of_word_fourths_varying he hu hs (T:=T)
    · simpa only [T,mul_assoc] using grow (by linarith only [gap,he] : η<ε/2) (16*(C+H))
    · intro _ k
      filter_upwards [four,fixed_horizon_lt_escape ε (2^k*2)] with d bound hz f s h1 h2
      apply bound s (Finset.mem_Ico.mpr ⟨h1,?_⟩)
      rw [←Nat.mul_assoc] at h2
      exact h2.trans_lt hz

end EllipsoidFitting.Roadmap.CriticalGram
