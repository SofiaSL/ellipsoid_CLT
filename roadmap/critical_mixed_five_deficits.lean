import roadmap.critical_observed_escape
import roadmap.critical_mixed_word_volume

/-! # The low-deficit estimate shared by the escape and mixed trace bounds -/

open Filter Topology Matrix MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.CriticalGram
open Quantitative EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof HorizontalTasks

/-- Any fixed multiple of the activation degree eventually fits strictly
below the escape length. -/
theorem fixed_horizon_lt_escape (ε : ℝ) (c : ℕ) :
    ∀ᶠ d : ℕ in atTop, c*(12*degree ε d+2)< levels ε d := by
  have big := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop ((c:ℝ)+1)
  filter_upwards [big,eventually_ge_atTop (1:ℕ)] with d hh hd
  let D := 12*degree ε d+2
  have hd0 : (0:ℝ)< d := by exact_mod_cast hd
  have hD : (0:ℝ)< D := by exact_mod_cast (show 0< D by dsimp [D]; omega)
  have hlog : (c:ℝ)+1 ≤ Real.log ((d:ℝ)+1) := hh.trans (Real.log_le_log hd0 (by linarith))
  have hl : (c:ℝ)*(D:ℝ) ≤ 8*(D:ℝ)*Real.log ((d:ℝ)+1) := by
    have h := mul_le_mul_of_nonneg_left hlog hD.le
    nlinarith only [h,hD.le,mul_nonneg (Nat.cast_nonneg c) hD.le]
  have hceil := hl.trans (Nat.le_ceil _)
  change c*D < D+⌈8*(12*(degree ε d:ℝ)+2)*Real.log ((d:ℝ)+1)⌉₊
  have hcast : (D:ℝ)=12*(degree ε d:ℝ)+2 := by simp [D,Nat.cast_add,Nat.cast_mul]
  have hc : c*D≤⌈8*(D:ℝ)*Real.log ((d:ℝ)+1)⌉₊ := by
    apply (Nat.cast_le (α:=ℝ)).mp
    rw [Nat.cast_mul]
    exact hceil
  rw [hcast] at hc
  have hp : 0< D := by exact_mod_cast hD
  omega

/-- A one-sided bound for the same five signed strata which enter escape
controls the original mixed trace, with the frequency retained in the bound. -/
theorem mixed_moment_of_five_deficits {ε : ℝ} (he : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {C : ℝ} (hC : 0≤ C)
    (low : let P := witness he hu
      ∀ᶠ d in atTop,let S := P.size d
        let f := retainedWith ε P.dualCoefficients P.size d
        ∀j∈modes (degree ε d), budgetedFiveDeficits ε d (P.samplePlus d) S f j.val ≤ C*(j.val:ℝ)^2/d) :
    ClippedSecondMoment (ε/2) (dualGramScore he hu .mixed) := by
  let P := witness he hu
  let H : ℝ := 2*(2*2^520)^104
  have hH : 0≤ H := by dsimp only [H]; positivity
  have fam : IsCalibratedHorizontalFamily he hu P.samplePlus P.dualCoefficients := Or.inr ⟨rfl,rfl⟩
  apply mixed_moment_of_word_volume_fourths he hu hs
  have big := ((tendsto_rpow_atTop (by positivity : 0<ε/4)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (C+H)
  filter_upwards [calibrated_budgeted_five_deficits he hu hs fam, low, big, fixed_horizon_lt_escape ε 1,
    eventually_ge_atTop (1:ℕ)] with d scan hl hc hD hd f j hj
  have hd0 : (0:ℝ)< d := by exact_mod_cast hd
  have h2 := (Finset.mem_filter.mp hj).2
  have hloc : j.val ∈ Finset.Ico 2 (levels ε d) := Finset.mem_Ico.mpr ⟨h2,by have := j.isLt; omega⟩
  have hraw := le_of_abs_le (scan j.val hloc).2
  have eq (v : Fin (P.samplePlus d) → Fin d → ℝ) :
      budgetedCollision ε (P.size d) f j.val v = selectedMode f (P.size d) (wordCostBudget ε d) j.val v := by
    obtain ⟨n,hn⟩ : ∃n,j.val=n+2 := ⟨j.val-2,by omega⟩
    rw [hn]
    rfl
  have hav := hl j hj
  let Z := ∫v : Fin (P.samplePlus d) → Fin d → ℝ, let A := budgetedCollision ε (P.size d) f j.val v
    ((A*A.transpose)^2).trace ∂gaussianSample d (P.samplePlus d)
  change Z-budgetedFiveDeficits ε d (P.samplePlus d) (P.size d) f j.val≤_ at hraw
  have err : 2*((2*(2:ℝ)^520)^104*(d:ℝ)⁻¹)=H/d := by dsimp only [H]; rw [div_eq_mul_inv]; ring
  rw [err] at hraw
  have hj1 : (1:ℝ)≤ j.val := by exact_mod_cast (by omega : 1≤ j.val)
  have hZ : Z≤((j.val:ℝ)^2*(C+H))/d := by
    have hh := div_le_div_of_nonneg_right (le_mul_of_one_le_right hH (one_le_pow₀ hj1 (n:=2))) hd0.le
    calc Z ≤ C*(j.val:ℝ)^2/d+H/d := by linarith only [hraw,hav]
         _ ≤ _ := (add_le_add le_rfl hh).trans_eq (by ring)
  change (∫v : Fin (P.samplePlus d) → Fin d → ℝ, let A := selectedMode f (P.size d) (wordCostBudget ε d) j.val v
    ((A*A.transpose)^2).trace ∂gaussianSample d (P.samplePlus d)) ≤ _
  have ez : (∫v : Fin (P.samplePlus d) → Fin d → ℝ, let A := selectedMode f (P.size d) (wordCostBudget ε d) j.val v
      ((A*A.transpose)^2).trace ∂gaussianSample d (P.samplePlus d)) = Z := by
    apply integral_congr_ae
    exact ae_of_all _ (fun v => congrArg (fun A : Mat d => ((A*A.transpose)^2).trace) (eq v).symm)
  rw [ez]
  apply hZ.trans
  rw [mul_div_assoc,show (d:ℝ)^(-(1:ℝ)+ε/4)=(d:ℝ)^(ε/4)/d by
    rw [←Real.rpow_sub_one hd0.ne']; congr 1; ring]
  exact mul_le_mul (pow_le_pow_right₀ hj1 (by decide : 2≤4)) (div_le_div_of_nonneg_right hc hd0.le)
    (div_nonneg (add_nonneg hC hH) hd0.le) (by positivity)

end EllipsoidFitting.Roadmap.CriticalGram
