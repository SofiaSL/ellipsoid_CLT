import roadmap.ellipsoid_clt_shift_regression
import roadmap.ellipsoid_clt_level_free_base

/-!
# Uniform regression and clipping costs for unit directions

The unit direction may depend on the probe being conditioned on. The
bounds are uniform in that direction and have bounded expectation.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Matrix
open scoped RealInnerProductSpace Matrix.Norms.L2Operator Topology
namespace EllipsoidFitting.CriticalCLT.PilotWidth.Shift
open TighterWindow Spectral RowVariation GOE GOE.Mixed
variable {d : ℕ} {a b : ℝ}

private lemma scaled_charge {D x z : ℝ} (hD : 0 < D) :
    (3*x+√D*|z|)/4*D⁻¹ ≤ (x^2/D + D + z^2)/D := by
  have hx : x ≤ x^2/D + D/2 := by
    rw [← sub_le_iff_le_add,le_div_iff₀ hD]
    nlinarith [sq_nonneg (x-D/2)]
  have hz : √D*|z| ≤ D/2 + z^2 := by
    nlinarith [sq_nonneg (√D-|z|),sq_sqrt hD.le,sq_abs z]
  rw [← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (by linarith [sq_nonneg z,show 0 ≤ x^2/D by positivity]) hD.le

lemma residual_unit (hd : 0 < d) (hab : a^2+b^2=1) (i : Bool)
    (g v : MatE d) (hn : ‖v‖ ≤ 1) :
    |residual i a b g v| ≤ charge g / d := by
  have hD : 0 < (d:ℝ) := by positivity
  have hv : |(toMat v).trace| ≤ √d := by
    apply (trace_frob_bound _).trans
    rw [ofMat_toMat]
    exact mul_le_of_le_one_right (by positivity) hn
  have hb : b^2 ≤ 1 := by linarith [sq_nonneg a]
  have ha : |a| ≤ 1 := abs_le.mpr (by constructor <;> nlinarith [sq_nonneg b])
  cases i
  · simp only [residual,Bool.false_eq_true,↓reduceIte,abs_mul,abs_of_nonneg (sq_nonneg b),
      abs_of_nonneg (by positivity : 0 ≤ √((d:ℝ)/2)/3),abs_of_nonneg (by positivity : 0 ≤ (d:ℝ)⁻¹)]
    refine (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul
      (div_le_div_of_nonneg_right (sqrt_le_sqrt (by linarith : (d:ℝ)/2 ≤ d))
        (by norm_num)) hb (sq_nonneg _) (by positivity)) (by positivity)) hv
          (abs_nonneg _) (by positivity)).trans ?_
    rw [show √d/3 * 1 * (d:ℝ)⁻¹ * √d = 1/3 by
      field_simp;rw [Real.sq_sqrt (by positivity)]]
    apply le_trans (by norm_num : (1:ℝ)/3 ≤ 1)
    rw [one_le_div hD,charge]
    linarith only [show 0 ≤ ‖g‖^2/(d:ℝ) by positivity,sq_nonneg ⟪ofMat (1 : Mat d),g⟫]
  · have hh : |√((d:ℝ)/2)*(3*(toMat v * normalized g).trace +
        (toMat v).trace*(normalized g).trace)| ≤
        3*‖g‖+√d*|⟪ofMat (1 : Mat d),g⟫| := by
      rw [mul_add,mul_left_comm _ (3:ℝ),mul_left_comm _ (toMat v).trace,scale_trace hd]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3),abs_mul (toMat v).trace]
      exact add_le_add (mul_le_mul_of_nonneg_left ((scale_pair hd g v).trans
        (mul_le_of_le_one_left (norm_nonneg _) hn)) (by norm_num))
        (mul_le_mul_of_nonneg_right hv (abs_nonneg _))
    simp only [residual,↓reduceIte]
    rw [show ∀ x : ℝ, √((d:ℝ)/2)/4*(a*b^2)*(d:ℝ)⁻¹*x =
      a*b^2*(√((d:ℝ)/2)*x/4*(d:ℝ)⁻¹) from fun x => by ring,abs_mul]
    have hh1 : |a*b^2| ≤ 1 := by
      rw [abs_mul,abs_of_nonneg (sq_nonneg b)]
      exact (mul_le_of_le_one_left (sq_nonneg b) ha).trans hb
    apply (mul_le_of_le_one_left (abs_nonneg _) hh1).trans
    rw [abs_mul,abs_div,abs_of_nonneg (by positivity : 0 ≤ (d:ℝ)⁻¹),abs_of_pos (by norm_num : (0:ℝ)<4)]
    exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hh (by norm_num))
      (by positivity)).trans (scaled_charge hD)

lemma unit_growth (hd : 2 ≤ d) (i : Bool) (p : Pair d) : ‖test i p.2‖ ≤ envelope p := by
  let a := max (1:ℝ) ‖p.2‖
  have ha : 1 ≤ a := le_max_left _ _
  have hy : ‖p.2‖ ≤ a := le_max_right _ _
  have hu := Late.norm_test (by omega) i ha ((norm_normalized hd p.2).trans hy)
  have h4 : a^4 ≤ 1 + ‖p.1‖^4 + ‖p.2‖^4 := by
    unfold a
    rcases max_choice (1:ℝ) ‖p.2‖ with h|h <;> rw [h] <;>
      nlinarith [show 0 ≤ ‖p.1‖^4 by positivity,show 0 ≤ ‖p.2‖^4 by positivity]
  have hn : 1 ≤ (d:ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  rw [test_eq,envelope]
  apply hu.trans
  exact (mul_le_mul_of_nonneg_left
    (show a^3+2*a ≤ 3*(1+‖p.1‖^4+‖p.2‖^4) by
      linarith only [h4,pow_le_pow_right₀ ha (show 3 ≤ 4 by decide),
        le_self_pow₀ ha (by decide : (4:ℕ) ≠ 0)]) (Nat.cast_nonneg d)).trans
    (by rw [← mul_assoc];exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity))

lemma unit_test_int (hd : 2 ≤ d) (i : Bool) : Integrable (test i) (stdGaussian (MatE d)) := by
  have hm : MeasurePreserving Prod.snd (law d) (stdGaussian (MatE d)) := measurePreserving_snd
  apply (hm.integrable_comp (test_cont i).aestronglyMeasurable).mp
  exact (envelope_int d).mono' ((test_cont i).comp continuous_snd).aestronglyMeasurable
    (.of_forall (unit_growth hd i))

lemma unit_clip_error (hd : 2 ≤ d) (hl : 10^20 ≤ log d) (i : Bool) :
    (∫ p, ‖test i p.2 - clipped i p.2‖ ∂law d) ≤ 1 := by
  have hd' : 0 < d := by omega
  let S : Set (Pair d) := Prod.snd ⁻¹' (Good d)ᶜ
  have hs : MeasurableSet S := measurable_snd (good_meas d).compl
  have hi : Integrable (fun p : Pair d => test i p.2) (law d) :=
    measurePreserving_snd.integrable_comp_of_integrable (unit_test_int hd i)
  have hj : Integrable (fun p : Pair d => clipped i p.2) (law d) :=
    measurePreserving_snd.integrable_comp_of_integrable ((clip_lp i 1).integrable le_rfl)
  refine (integral_mono (hi.sub hj).norm ((envelope_int d).indicator hs) ?_).trans
    ((envelope_small hd' hl hs (good_snd hd' hl)).trans (div_le_one_of_le₀
      (by exact_mod_cast hd') (by positivity)))
  intro p
  change ‖test i p.2 - clipped i p.2‖ ≤ S.indicator envelope p
  by_cases h : p.2 ∈ Good d
  · rw [indicator_of_notMem (show p ∉ S from fun hp => hp h),clipped,indicator_of_mem h,sub_self,norm_zero]
  rw [indicator_of_mem (show p ∈ S from h),clipped,indicator_of_notMem h,sub_zero]
  exact unit_growth hd i p

end EllipsoidFitting.CriticalCLT.PilotWidth.Shift
