import roadmap.critical_gram_sparse_fourths
import roadmap.critical_gram_word_fluctuation
import roadmap.critical_mixed_five_deficits

/-! # The two upper Gram estimates from one signed fourth-trace bound -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.CriticalGram
open Quantitative EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof HorizontalTasks HorizontalJoin

/-- The same frequency-dependent hypothesis controls the escape event on
either calibrated sample. -/
theorem escape_of_gram_sparse_deficits {ε : ℝ} (he : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily he hu m b)
    {C : ℝ} (hC : 0≤ C) (low : ∀ᶠ d in atTop,let S := (witness he hu).size d
      let f := retainedWith ε b (witness he hu).size d
      ∀s∈Finset.Ico 1 (levels ε d),gramSparseDeficits ε d (m d) S f s≤ C*(s:ℝ)^2/d)
    {r : ℝ} (hr : 0< r) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ∑s∈Finset.Ico 2 (levels ε d),‖randomCollisionPart (retainedWith ε b (witness he hu).size d) s v‖≤ r) := by
  apply calibrated_escape_of_sparse_deficits he hu hs fam hC _ hr
  filter_upwards [low] with d bound S f s loc
  have h := Finset.mem_Ico.mp loc
  have bnd := bound s (Finset.mem_Ico.mpr ⟨by omega,h.2⟩)
  simp only [gramSparseDeficits,ite_eq_right (show s≠1 by omega)] at bnd
  apply bnd.trans
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) s) (Nat.cast_le.mpr h.2.le) 2) hC) (Nat.cast_nonneg d)

/-- A quadratic frequency bound on the signed exceptional-incidence
remainder implies both original upper-sample fluctuation statements.
The first frequency is untruncated in the nonlinear score. -/
theorem upper_scores_of_sparse_deficits {ε : ℝ} (he : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {C : ℝ} (hC : 0≤ C) (low : let P := witness he hu
      ∀ᶠ d in atTop, let S := P.size d
        let f := retainedWith ε P.dualCoefficients P.size d
        ∀s∈Finset.Ico 1 (levels ε d),gramSparseDeficits ε d (P.samplePlus d) S f s≤ C*(s:ℝ)^2/d) :
    ClippedSecondMoment (ε/2) (dualGramScore he hu .mixed) ∧ NonlinearGramFluctuation he hu := by
  let P := witness he hu
  have fam : IsCalibratedHorizontalFamily he hu P.samplePlus P.dualCoefficients := Or.inr ⟨rfl,rfl⟩
  obtain ⟨H,hH,h⟩ := calibrated_gram_fourth_incidence he hu hs fam
  let T := C+H
  have hT : 0≤ T := add_nonneg hC hH
  have four : ∀ᶠ d in atTop,let f := retainedWith ε P.dualCoefficients P.size d
      ∀s∈Finset.Ico 1 (levels ε d), (∫v : Fin (P.samplePlus d) → Fin d → ℝ,
        let A := gramApproximation f (P.size d) (wordCostBudget ε d) s v
        ((A*A.transpose)^2).trace ∂gaussianSample d (P.samplePlus d)) ≤ T*(s:ℝ)^2/d := by
    filter_upwards [h,low] with d err rem f s loc
    have a := le_of_abs_le (err s loc)
    have b := rem s loc
    dsimp only [T]
    rw [add_mul,add_div]
    linarith only [a,b]
  constructor
  · apply mixed_moment_of_word_volume_fourths he hu hs
    have big := ((tendsto_rpow_atTop (by positivity : 0<ε/4)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop T
    filter_upwards [four,fixed_horizon_lt_escape ε 1,big,eventually_ge_atTop (1:ℕ)] with d bound hz hi hd f j hj
    have h2 := (Finset.mem_filter.mp hj).2
    have h1 : 1≤ j.val := by omega
    have hloc : j.val ∈ Finset.Ico 1 (levels ε d) := Finset.mem_Ico.mpr ⟨h1,by have := j.isLt; omega⟩
    have hjr : (1:ℝ)≤ j.val := by exact_mod_cast h1
    have dd : (0:ℝ)< d := by exact_mod_cast hd
    have b := bound j.val hloc
    simp only [gramApproximation,ite_eq_right (show j.val≠1 by omega)] at b
    apply b.trans
    rw [show (d:ℝ)^(-(1:ℝ)+ε/4)=(d:ℝ)^(ε/4)/d by rw [←Real.rpow_sub_one dd.ne']; congr 1; ring,
      ←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ dd.le
    rw [mul_comm T]
    exact mul_le_mul (pow_le_pow_right₀ hjr (by decide : 2≤4)) hi hT (by positivity)
  · apply nonlinear_fluctuation_of_word_fourths he hu hs hT
    intro _ k
    filter_upwards [four,fixed_horizon_lt_escape ε (2^k*2)] with d bound hz f s h1 h2
    apply bound s (Finset.mem_Ico.mpr ⟨h1,?_⟩)
    rw [←Nat.mul_assoc] at h2
    exact h2.trans_lt hz

end EllipsoidFitting.Roadmap.CriticalGram
