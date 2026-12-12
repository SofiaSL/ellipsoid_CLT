import roadmap.ellipsoid_clt_shift_raw
import roadmap.ellipsoid_clt_shift_initial

/-!
# Regression of the shifted first variation
-/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Matrix
open scoped RealInnerProductSpace Matrix.Norms.L2Operator Topology
namespace EllipsoidFitting.CriticalCLT.PilotWidth.Shift
open TighterWindow Spectral RowVariation GOE GOE.Mixed
variable {d : ℕ} {q a b : ℝ}

variable (K : SectionCone (MatE d)) (i : Bool)

def slope (q : ℝ) :=
  ∫ p, ⟪clipped i p.2,K.proj (p.1 + q • p.2)⟫ ∂law d

def factor (i : Bool) (q : ℝ) := √(1+q^2)*(q/√(1+q^2))^(degree i)

lemma rotation (q : ℝ) (g h : MatE d) :
    (1/√(1+q^2)) • g + (-(q/√(1+q^2))) • h +
      q • ((q/√(1+q^2)) • g + (1/√(1+q^2)) • h) = √(1+q^2) • g := by
  have he : 1/√(1+q^2) + q*(q/√(1+q^2)) = √(1+q^2) := by
    field_simp
    rw [Real.sq_sqrt (by positivity)]
  linear_combination (norm := module) he • g

lemma rotate_integral (hd : 2 ≤ d) (hl : 10^20 ≤ log d) (hq : q ∈ Icc (0:ℝ) 1) :
    let a := q / √(1+q^2)
    let b := 1 / √(1+q^2)
    let f := fun p : Pair d => ⟪test i (a • p.1 + b • p.2), K.proj p.1⟫
    Integrable f (law d) ∧
    (∫ p, ⟪test i p.2,K.proj (p.1 + q • p.2)⟫ ∂law d) =
      √(1+q^2)*(∫ p, f p ∂law d) := by
  intro a b f
  let F := fun p : Pair d => ⟪test i p.2,K.proj (p.1 + q • p.2)⟫
  have hr := GaussianPath.rotate_preserving (E:=MatE d) b (-a)
    (by rw [neg_sq];exact unit_sum q)
  have hi : Integrable F (law d) := test_int K i hd hl hq
  have h := hr.integrable_comp_of_integrable hi
  have he : (∫ p, F p ∂law d) = ∫ p, F (b • p.1 + -a • p.2,- -a • p.1 + b • p.2) ∂law d := by
    rw [← integral_map hr.measurable.aemeasurable (by rw [hr.map_eq];exact hi.aestronglyMeasurable),
      hr.map_eq]
  have hx (p : Pair d) : F (b • p.1 + -a • p.2,- -a • p.1 + b • p.2) = √(1+q^2)*f p := by
    unfold F f a b
    dsimp only
    rw [neg_neg,rotation,K.proj_smul _ (sqrt_nonneg _),real_inner_smul_right]
  simp only [Function.comp_def,hx] at h he
  exact ⟨(integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (by positivity : √(1+q^2) ≠ 0)) f).mp h,
    he.trans (integral_const_mul _ _)⟩

theorem regression_error (hd : 2 ≤ d) (hl : 10^20 ≤ log d) (hq : q ∈ Icc (0:ℝ) 1) :
    |slope K i q - factor i q * ∫ g, raw K i g ∂stdGaussian (MatE d)| ≤ 7*d := by
  have hd' : 0 < d := by omega
  have hd1 : 1 ≤ (d:ℝ) := by exact_mod_cast hd'
  let a := q/√(1+q^2)
  let b := 1/√(1+q^2)
  have hab : a^2+b^2=1 := by rw [add_comm];exact unit_sum _
  let F := fun p : Pair d => ⟪test i (a • p.1 + b • p.2),K.proj p.1⟫
  obtain ⟨hi,he⟩ := rotate_integral K i hd hl hq
  have hb : |(∫ p, F p ∂law d) - a^(degree i)*(∫ g, raw K i g ∂stdGaussian (MatE d))| ≤
      3*d := by
    rw [integral_prod _ hi,← integral_const_mul,← integral_sub hi.integral_prod_left
      ((raw_int K i hd).const_mul _),← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (charge_cost hd').1 ?_).trans_eq (charge_cost hd').2
    filter_upwards [hi.prod_right_ae] with g hg
    change ‖(∫ h, ⟪test i (a • g + b • h),K.proj g⟫ ∂stdGaussian (MatE d)) -
      a^(degree i)*⟪test i g,K.proj g⟫‖ ≤ _
    rw [regress hd' hab i g _ hg,add_sub_cancel_left,Real.norm_eq_abs]
    exact residual_control hd' hab i K g
  have ht := clip_error K i hd hl hq
  unfold slope factor
  refine (abs_sub_le _ _ _).trans ((add_le_add ht (show _ ≤ 2 * (3*(d:ℝ)) from ?_)).trans ?_)
  · rw [he,mul_assoc,← mul_sub,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    exact mul_le_mul (show √(1+q^2) ≤ 2 from Real.sqrt_le_iff.mpr
      ⟨by norm_num,by linarith [pow_le_one₀ hq.1 hq.2 (n:=2)]⟩) hb (abs_nonneg _) (by norm_num)
  · linarith [one_div_le_one_div_of_le zero_lt_one hd1]

lemma factor_bounds (hq : q ∈ Icc (0:ℝ) 1) : 0 ≤ factor i q ∧ factor i q ≤ 2*q^2 := by
  have hq' := hq.1
  have hh : 1 ≤ √(1+q^2) := Real.one_le_sqrt.mpr (by nlinarith)
  have hu := div_le_self hq' hh
  have ht : 2 ≤ degree i := by cases i <;> decide
  refine ⟨by unfold factor;positivity,?_⟩
  exact mul_le_mul (Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith [pow_le_one₀ hq.1 hq.2 (n:=2)]⟩)
    ((pow_le_pow_of_le_one (by positivity) (hu.trans hq.2) ht).trans
      (pow_le_pow_left₀ (by positivity) hu 2)) (by positivity) (by norm_num)

theorem regression_bound {q : ℝ} (hd : 2 ≤ d) (hl : 10^20 ≤ log d) (hq : q ∈ Icc (0:ℝ) 1) :
    |∫ p, ⟪clipped i p.2,K.proj (p.1 + q • p.2)⟫ ∂law d| ≤
      10^10*(d+q^2*(d:ℝ)^2) := by
  have he := regression_error K i hd hl hq
  apply (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans he)).trans
  rw [abs_mul,abs_of_nonneg (factor_bounds i hq).1]
  have h := mul_le_mul (factor_bounds i hq).2 (raw_size K i hd hl) (abs_nonneg _) (by positivity)
  linarith only [h,Nat.cast_nonneg (α:=ℝ) d,show 0 ≤ q^2*(d:ℝ)^2 by positivity]

theorem initial : Initial :=
  initial_of_regression @regression_bound

end EllipsoidFitting.CriticalCLT.PilotWidth.Shift
