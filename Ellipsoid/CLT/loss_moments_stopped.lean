import Ellipsoid.CLT.loss_moments
import Ellipsoid.CLT.loss_row

/-! # Taylor errors for the stopped pilot

The conditional estimates hold for every predictable stopping rule
that keeps the pilot inside its band. Centering changes the third
absolute moment by a constant factor. Summing over the first block
costs at most d².
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology
namespace EllipsoidFitting.CriticalCLT.PilotWidth
open CenteredLoss TighterWindow

private lemma abs_cube (x y : ℝ) : |x-y|^3 ≤ 8 * (|x|^3 + |y|^3) := by
  have h := abs_sub x y
  rcases le_total |x| |y| with h'|h'
  · exact (pow_le_pow_left₀ (abs_nonneg _) (show |x-y| ≤ 2 * |y| by linarith) 3).trans
      (by linarith only [show 0 ≤ |x|^3 by positivity])
  exact (pow_le_pow_left₀ (abs_nonneg _) (show |x-y| ≤ 2 * |x| by linarith) 3).trans
    (by linarith only [show 0 ≤ |y|^3 by positivity])

private lemma centered {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} (hi : Integrable Y μ) (hy : Integrable (fun g => |Y g| ^ 3) μ)
    {a : ℝ} (ha : 1 ≤ a) (hc : (∫ g, |Y g| ^ 3 ∂μ) ≤ a) (D : ℝ) (hd : 0 < D) :
    (∫ g, |(Y g - ∫ z, Y z ∂μ) / D| ^ 3 ∂μ) ≤ 16 * a / D^3 ∧
    (∫ g, ((Y g - ∫ z, Y z ∂μ) / D)^2 ∂μ) ≤ 17 * a / D^2 := by
  let c := ∫ z, Y z ∂μ
  have hm : |c|^3 ≤ a := by
    have h : |c| ≤ ∫ g, |Y g| ∂μ := by
      simpa only [c, Real.norm_eq_abs] using (norm_integral_le_integral_norm (μ := μ) Y)
    exact (pow_le_pow_left₀ (abs_nonneg _) h 3).trans
      (((convexOn_pow 3).map_integral_le (by fun_prop) isClosed_Ici
        (.of_forall fun g => abs_nonneg (Y g)) hi.abs hy).trans hc)
  have hj := (hy.fun_add (integrable_const (|c|^3))).const_mul 8
  have hk : (∫ g, 8 * (|Y g| ^ 3 + |c|^3) ∂μ) ≤ 16 * a := by
    rw [integral_const_mul, integral_add hy (integrable_const _), integral_const,
      probReal_univ, one_smul]
    linarith
  constructor
  · simp_rw [abs_div, abs_of_pos hd, div_pow, integral_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact (integral_mono_of_nonneg (.of_forall fun _ => by positivity) hj
      (.of_forall fun g => abs_cube (Y g) c)).trans hk
  · simp_rw [div_pow, integral_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
      ((integrable_const (1:ℝ)).fun_add hj) (.of_forall fun g => ?_)).trans ?_
    · refine (show (Y g - c)^2 ≤ 1 + |Y g - c|^3 from ?_).trans
        (add_le_add le_rfl (abs_cube (Y g) c))
      rw [← sq_abs]
      rcases le_total |Y g - c| 1 with h|h
      · linarith [pow_le_pow_left₀ (abs_nonneg _) h 2,
          show 0 ≤ |Y g - c|^3 by positivity]
      linarith [pow_le_pow_right₀ h (by decide : 2 ≤ 3)]
    · rw [integral_add (integrable_const _) hj, integral_const, probReal_univ, one_smul]
      linarith

variable {d m : ℕ}

private lemma increment_cube_int (K : SectionCone (MatE d)) :
    Integrable (fun g => |increment K g| ^ 3) (standardPointLaw d) := by
  have h := (Level.Joint.inc_lp 4 K).aestronglyMeasurable.aemeasurable
  refine Integrable.of_bound (h.abs.pow_const 3).aestronglyMeasurable
    ((1 + (d:ℝ)^2)^3) (.of_forall fun g => ?_)
  change ‖|increment K g| ^ 3‖ ≤ _
  rw [Real.norm_eq_abs, abs_pow, abs_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 3
  obtain ⟨h0,h1,_,h3⟩ := loss_bounds K le_rfl g (T := 0)
  rw [abs_le]
  constructor <;> linarith [sq_nonneg (d:ℝ)]

private lemma next_row (hd : 0 < d) (hp : 1 ≤ log d)
    {A : ℕ → Set (Fin m → Fin d → ℝ)} (ha : Adapted offset A)
    (i : Fin m) (v : Fin m → Fin d → ℝ)
    (hb : v ∈ A i.val →
      (∫ g, |increment (prefixCone v i.val) g| ^ 3 ∂standardPointLaw d) ≤ log d ^ 20) :
    fresh (fun w => |stoppedX offset A i.val w|^3) i.val v ≤ 16 * log d^20 / (d:ℝ)^3 ∧
      stoppedV offset A i.val v ≤ 17 * log d^20 / (d:ℝ)^2 := by
  simp only [stoppedV, fresh, dite_eq_left i.isLt]
  by_cases hv : v ∈ A i.val
  · let K := prefixCone v i.val
    have he (g) : stoppedX offset A i.val (Function.update v i g) =
        (increment K g - ∫ z, increment K z ∂standardPointLaw d) / d := by
      rw [stoppedX, indicator_of_mem ((ha.pastA _ v i le_rfl g).mpr hv),
        offset_update _ v i le_rfl, ha.past_drift _ v i le_rfl, fresh_increment hd]
      simp only [drift, fresh, dite_eq_left i.isLt, offset_update _ v i le_rfl, fresh_increment hd, K]
    simp_rw [he]
    exact centered ((Level.Joint.inc_lp 4 K).integrable (by norm_num))
      (increment_cube_int K) (one_le_pow₀ hp) (hb hv) _ (by positivity)
  have he (g) : stoppedX offset A i.val (Function.update v i g) = 0 :=
    indicator_of_notMem (mt (ha.pastA _ v i le_rfl g).mp hv) _
  simp only [he, abs_zero, zero_pow (by decide : (3:ℕ) ≠ 0),
    zero_pow (by decide : (2:ℕ) ≠ 0), integral_zero]
  constructor <;> positivity


section Limit

variable {n : ℕ → ℕ} {x : ℝ}
    (hm : CriticalScale n x)
    (A : ∀ d, ℕ → Set (Fin (n d) → Fin d → ℝ))
    (ha : ∀ d, Adapted offset (A d))
    (hb : ∀ d, ∀ l < pilotCount d (n d), ∀ v ∈ A d l, |offset l v| ≤ band d)

include hm ha hb in
theorem stopped_local :
    ∀ᶠ d in atTop, ∀ l < pilotCount d (n d), ∀ v,
      fresh (fun w => |stoppedX offset (A d) l w|^3) l v ≤ 16*log d^20/(d:ℝ)^3 ∧
      stoppedV offset (A d) l v ≤ 17*log d^20/(d:ℝ)^2 := by
  filter_upwards [fresh_third hm, eventually_gt_atTop (0:ℕ), log_atTop.eventually_ge_atTop 1]
    with d hc hd hp
  intro l hl v
  let i : Fin (n d) := ⟨l, hl.trans_le (Nat.sub_le _ _)⟩
  exact next_row hd hp (ha d) i v (fun hv => hc _ hl v (hb _ _ hl v hv))

private lemma log_ratio : Tendsto (fun d : ℕ => log d^20 / d) atTop (𝓝 0) := by
  simpa only [Function.comp_def, one_mul, add_zero] using
    (Real.tendsto_pow_log_div_mul_add_atTop 1 0 20 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))

include hm ha hb in
theorem stoppedV_small :
    ∀ ε > 0, Tendsto (fun d => (pilotLawMeasure d (n d)).real
      {v | ∃ l < pilotCount d (n d), ε ≤ stoppedV offset (A d) l v}) atTop (𝓝 0) := by
  intro ε hε
  have h := log_ratio.const_mul 17
  rw [mul_zero] at h
  apply tendsto_const_nhds.congr'
  filter_upwards [stopped_local hm A ha hb, h.eventually_lt_const hε,
    eventually_ge_atTop 1] with d he hlt hd
  have hu : 17*log d^20/(d:ℝ)^2 < ε := by
    rw [← mul_div_assoc] at hlt
    exact lt_of_le_of_lt (div_le_div_of_nonneg_left (by positivity)
      (by positivity) (le_self_pow₀ (by exact_mod_cast hd) (by decide))) hlt
  rw [show {v | ∃ l < pilotCount d (n d), ε ≤ stoppedV offset (A d) l v} = ∅ from
    eq_empty_of_forall_notMem (by
      rintro v ⟨l,hl,hv⟩
      exact hu.not_ge (hv.trans (he l hl v).2)), measureReal_empty]

include hm ha hb in
/-- The two accumulated Taylor errors for the first block vanish for any
predictable stopping rule confined to the width band.
Paper: Companion Lemma 8.4. -/
theorem stopped_errors :
    Tendsto (fun d => ∑ l ∈ Finset.range (pilotCount d (n d)),
      ∫ v, |stoppedX offset (A d) l v| ^ 3 ∂pilotLawMeasure d (n d)) atTop (𝓝 0) ∧
    Tendsto (fun d => ∑ l ∈ Finset.range (pilotCount d (n d)),
      ∫ v, stoppedV offset (A d) l v ^ 2 ∂pilotLawMeasure d (n d)) atTop (𝓝 0) := by
  have hx := (hm.pilotCount_div_sq.mul (log_ratio.const_mul 16))
  have hv := (hm.pilotCount_div_sq.mul ((log_ratio.const_mul 17).pow 2))
  simp only [mul_zero, zero_pow (by decide : (2:ℕ) ≠ 0)] at hx hv
  constructor
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hx
      (.of_forall fun _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity) ?_
    filter_upwards [stopped_local hm A ha hb, eventually_gt_atTop (0:ℕ)] with d h hd
    refine (Finset.sum_le_sum (g := fun _ => 16 * log d^20 / (d:ℝ)^3) ?_).trans_eq ?_
    · intro l hl
      have hl' : l < n d := (Finset.mem_range.mp hl).trans_le (Nat.sub_le _ _)
      rw [← integral_fresh hl' ((ha d).third l)]
      refine (integral_mono_of_nonneg (.of_forall fun v => ?_)
        (integrable_const _) (.of_forall fun v => (h l (Finset.mem_range.mp hl) v).1)).trans_eq
          (by simp)
      rw [fresh, dite_eq_left hl']
      exact integral_nonneg fun _ => by positivity
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv
      (.of_forall fun _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _) ?_
    filter_upwards [stopped_local hm A ha hb, eventually_gt_atTop (0:ℕ)] with d h hd
    refine (Finset.sum_le_sum (g := fun _ => (17 * log d^20 / (d:ℝ)^2)^2) ?_).trans_eq ?_
    · intro l hl
      refine (integral_mono ((ha d).square l) (integrable_const ((17 * log d^20 / (d:ℝ)^2)^2)) fun v => ?_).trans_eq (by simp)
      exact pow_le_pow_left₀ (stoppedV_nonneg _ _ _ _) (h l (Finset.mem_range.mp hl) v).2 2
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp

end Limit
end EllipsoidFitting.CriticalCLT.PilotWidth
