import Ellipsoid.CLT.late_control
import Ellipsoid.CLT.shift_raw

/-! # Replacing the length by the square root of statistical dimension -/

noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Matrix
open scoped RealInnerProductSpace Matrix.Norms.L2Operator Topology
namespace EllipsoidFitting.CriticalCLT.PilotWidth.Shift
open TighterWindow Spectral RowVariation GOE GOE.Mixed
variable {d : ℕ} {q a b : ℝ}

open private PilotWidth.dim_bound PilotWidth.energy_int from Ellipsoid.CLT.row_tail
variable (K : SectionCone (MatE d)) (i : Bool)

def fluct (g : MatE d) := K.energy g + (K.dimension+1) - (2*√K.dimension)*‖K.proj g‖

lemma fluct_bound (g : MatE d) :
    |‖K.proj g‖-√K.dimension| ≤ fluct K g := by
  have h : 0 ≤ K.dimension := integral_nonneg K.energy_nonneg
  unfold fluct
  rw [K.energy_eq]
  have h' := sq_abs (‖K.proj g‖-√K.dimension)
  nlinarith only [h',sq_sqrt h,sq_nonneg (|‖K.proj g‖-√K.dimension|-1)]

lemma fluct_mean : Integrable (fluct K) (stdGaussian (MatE d)) ∧
    (∫ g, fluct K g ∂stdGaussian (MatE d)) ≤ 6 := by
  have hi := PilotWidth.energy_int K
  have ht := hi.fun_add (integrable_const (K.dimension+1))
  have hj := (Spectral.width_lower K).1.const_mul (2*√K.dimension)
  refine ⟨ht.sub' hj,?_⟩
  unfold fluct
  rw [integral_sub ht hj,integral_add hi (integrable_const _),integral_const,probReal_univ,one_smul,
    integral_const_mul]
  have h : LipschitzWith 1 (fun g => ‖K.proj g‖) := LipschitzWith.of_dist_le_mul fun g f =>
    (dist_norm_norm_le _ _).trans (K.proj_lipschitz.dist_le_mul g f)
  have hh := sq_mean_ge_matE h
  simp only [K.proj_norm_sq] at hh
  let M := ∫ g, ‖K.proj g‖ ∂stdGaussian (MatE d)
  have hm : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  have hk : K.dimension ≤ √K.dimension*M+5/2 := by
    have hδ : 0 ≤ K.dimension := integral_nonneg K.energy_nonneg
    change K.dimension-5/2 ≤ M^2 at hh
    rcases le_total M (√K.dimension) with h1|h1
    · nlinarith only [hh,mul_le_mul_of_nonneg_right h1 hm]
    · linarith only [sq_sqrt hδ, mul_le_mul_of_nonneg_left h1 (sqrt_nonneg K.dimension),
        sq (√K.dimension)]
  change K.dimension + (K.dimension+1) - (2*√K.dimension)*M ≤ 6
  linarith

lemma raw_eq (g : MatE d) : raw K i g = ‖K.proj g‖ * Late.score K i g := by
  rw [raw,test_eq,Late.score,unitProj,real_inner_smul_right,← mul_assoc]
  by_cases hv : K.proj g = 0
  · simp [hv]
  rw [mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv),one_mul]

lemma normalized_error (hd : 2 ≤ d) (hl : 10^20 ≤ log d) :
    |(∫ g, raw K i g ∂stdGaussian (MatE d)) -
      √K.dimension * mixed K (Late.test i)| ≤ 500*d := by
  have hd' : 0 < d := by omega
  have hD : 1 ≤ (d:ℝ) := by exact_mod_cast hd'
  let S : Set (Pair d) := Prod.snd ⁻¹' (Good d)ᶜ
  have hs : MeasurableSet S := measurable_snd (good_meas d).compl
  have hi : Integrable (fun p : Pair d => fluct K p.2) (law d) :=
    measurePreserving_snd.integrable_comp_of_integrable (fluct_mean K).1
  have hj := (envelope_int d).indicator hs
  let f (g : MatE d) := raw K i g - √K.dimension * Late.score K i g
  have he (p : Pair d) :
      ‖f p.2‖ ≤ 72*d*fluct K p.2 + 2*S.indicator envelope p := by
    rw [Real.norm_eq_abs]
    by_cases hp : p ∈ S
    · rw [indicator_of_mem hp]
      have hf := (abs_nonneg _).trans (fluct_bound K p.2)
      have ht : √K.dimension ≤ d := Real.sqrt_le_iff.mpr ⟨by positivity,PilotWidth.dim_bound K⟩
      have hc := (Late.score_norm K i p.2).trans (Late.test_growth hd i p.2)
      unfold f
      apply (abs_sub _ _).trans
      rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)]
      have ha := mul_le_mul ht hc (abs_nonneg _) (by positivity)
      have hb := raw_bound K i hd p
      unfold envelope at hb ⊢
      linarith only [hb,ha,mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) hf,
        show 0 ≤ (d:ℝ)^2*‖p.1‖^4 by positivity,
        show 0 ≤ (d:ℝ)^2*‖p.2‖^4 by positivity,sq_nonneg (d:ℝ)]
    rw [indicator_of_notMem hp,mul_zero,add_zero]
    unfold f
    rw [raw_eq,← sub_mul,abs_mul,mul_comm]
    exact mul_le_mul ((Late.score_norm _ _ _).trans (Late.score_good hd' i
      (notMem_compl_iff.mp hp))) (fluct_bound _ _) (abs_nonneg _) (by positivity)
  change |(∫ g, raw K i g ∂stdGaussian (MatE d)) -
    √K.dimension * (∫ g, Late.score K i g ∂stdGaussian (MatE d))| ≤ _
  rw [← integral_const_mul,← integral_sub (raw_int K i hd)
    ((Late.score_integrable hd K i).const_mul _)]
  change |∫ g, f g ∂stdGaussian (MatE d)| ≤ _
  rw [← Real.norm_eq_abs,← one_smul ℝ (∫ g, f g ∂stdGaussian (MatE d)),
    ← probReal_univ (μ:=stdGaussian (MatE d)),← integral_fun_snd]
  apply (norm_integral_le_of_norm_le
    ((hi.const_mul (72*d)).fun_add (hj.const_mul 2)) (.of_forall he)).trans
  rw [integral_add (hi.const_mul _) (hj.const_mul _),integral_const_mul,integral_const_mul,
    law,GaussianPath.pairLaw,integral_fun_snd (fluct K),probReal_univ,one_smul]
  have hsmall := envelope_small hd' hl hs (good_snd hd' hl)
  unfold law GaussianPath.pairLaw at hsmall
  linarith only [hsmall,one_div_le_one_div_of_le zero_lt_one hD,hD,
    mul_le_mul_of_nonneg_left (fluct_mean K).2 (Nat.cast_nonneg (α:=ℝ) d)]

end EllipsoidFitting.CriticalCLT.PilotWidth.Shift
