import roadmap.ellipsoid_clt_late_geometry
import roadmap.ellipsoid_clt_row_radial_average

/-!
# Regularity of the two polynomial statistics at a normalized projection
-/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Matrix
open scoped RealInnerProductSpace Topology
namespace EllipsoidFitting.CriticalCLT.PilotWidth.Late
open TighterWindow Spectral RowVariation GOE GOE.Mixed
variable {d j m : ℕ} {K : SectionCone (MatE d)} {g y x : MatE d}

open scoped Matrix.Norms.L2Operator
open GOE.Resolvent
open private GOE.Mixed.power_dist from roadmap.ellipsoid_clt_goe_mixed_lip

def test (b : Bool) : MatE d → Mat d := if b then thirdTest else secondTest

lemma norm_test (hd : 0 < d) (b : Bool) {s : ℝ} (hs : 1 ≤ s) (hg : ‖normalized g‖ ≤ s) :
    ‖ofMat (test b g)‖ ≤ d * (s^3 + 2*s) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have h := frob_operator (test b g)
  have hh : √((d:ℝ)/2) ≤ √d := sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α:=ℝ) d])
  apply h.trans
  rw [show (d:ℝ)*(s^3+2*s) = (√d*(s^3+2*s))*√d by
    rw [mul_right_comm,mul_self_sqrt (by positivity)]]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  cases b
  · change ‖(√((d:ℝ)/2)/3) • (normalized g ^ 2 - 1)‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    apply mul_le_mul (by linarith [sqrt_nonneg (d:ℝ)]) _ (norm_nonneg _) (by positivity)
    exact (norm_sub_le _ _).trans (add_le_add
      ((norm_pow_le _ _).trans ((pow_le_pow_left₀ (norm_nonneg _) hg _).trans
        (pow_le_pow_right₀ hs (by decide))))
      (by rw [norm_one];linarith))
  · change ‖(√((d:ℝ)/2)/4) • (normalized g ^ 3 - (2:ℝ) • normalized g)‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    apply mul_le_mul (by linarith [sqrt_nonneg (d:ℝ)]) _ (norm_nonneg _) (by positivity)
    apply (norm_sub_le _ _).trans
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact add_le_add ((norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hg _))
      (by gcongr)

lemma test_growth (hd : 2 ≤ d) (b : Bool) (g : MatE d) :
    ‖ofMat (test b g)‖ ≤ 3*(d:ℝ)*(1+‖g‖^4) := by
  have h := norm_test (by omega) b (le_max_left (1:ℝ) ‖g‖) ((norm_normalized hd g).trans (le_max_right _ _))
  apply h.trans
  rw [mul_comm (3:ℝ),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total ‖g‖ 1 with hl|hl
  · rw [max_eq_left hl];linarith [show 0 ≤ ‖g‖^4 by positivity]
  · rw [max_eq_right hl]
    linarith [pow_le_pow_right₀ hl (by decide : 3 ≤ 4),le_self_pow₀ hl (by decide : (4:ℕ) ≠ 0)]

lemma test_dist (hd : 2 ≤ d) (b : Bool) (hg : g ∈ Good d) (hy : y ∈ Good d) :
    ‖ofMat (test b g - test b y)‖ ≤ 10000 * ‖g-y‖ := by
  have hD : 0 < d := by omega
  have hs := (small_normalized hd).dist g y
  have hx := (small_normalized hd).bounded g hg
  have hz := (small_normalized hd).bounded y hy
  have he := GOE.Mixed.power_dist hD hx hz
  have hv : √((d:ℝ)/2)*(scale d*‖g-y‖) ≤ 2*‖g-y‖ := by
    unfold scale
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    rw [mul_comm (2:ℝ)]
    exact mul_le_mul (sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α:=ℝ) d]))
      (by rw [sqrt_le_iff];norm_num) (by positivity) (by positivity)
  cases b
  · simp only [test,Bool.false_eq_true,ite_false,secondTest,← smul_sub,sub_sub_sub_cancel_right]
    rw [Spectral.norm_scalar,abs_of_nonneg (by positivity)]
    refine (mul_le_mul (by linarith [sqrt_nonneg ((d:ℝ)/2)] : √((d:ℝ)/2)/3 ≤ √((d:ℝ)/2))
      ((he 2).trans (mul_le_mul_of_nonneg_left hs (by norm_num))) (norm_nonneg _)
        (by positivity)).trans ?_
    linarith [norm_nonneg (g-y)]
  · simp only [test,ite_true,thirdTest,← smul_sub]
    rw [sub_sub_sub_comm (normalized g^3),← smul_sub]
    rw [Spectral.norm_scalar,abs_of_nonneg (by positivity)]
    have hb := Spectral.norm_sub (normalized g^3-normalized y^3) ((2:ℝ) • (normalized g-normalized y))
    rw [Spectral.norm_scalar,abs_of_pos (by norm_num : (0:ℝ)<2)] at hb
    have h₃ := (he 3).trans (mul_le_mul_of_nonneg_left hs (by norm_num))
    have h₄ := mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2)
    apply (mul_le_mul (by linarith [sqrt_nonneg ((d:ℝ)/2)] : √((d:ℝ)/2)/4 ≤ √((d:ℝ)/2))
      (hb.trans (add_le_add h₃ h₄)) (norm_nonneg _) (by positivity)).trans
    linarith [norm_nonneg (g-y)]


def regular (K : SectionCone (MatE d)) :=
  Good d ∩ {g | √K.dimension/2 ≤ ‖K.proj g‖}

def score (K : SectionCone (MatE d)) (b : Bool) (g : MatE d) :=
  ⟪ofMat (test b g),unitProj K g⟫

lemma score_meas (K : SectionCone (MatE d)) (b : Bool) : Measurable (score K b) := by
  have hc : Continuous (fun g : MatE d => ofMat (test b g)) := by
    have ht := continuous_toMat (d:=d)
    cases b <;> simp only [test,ite_true,Bool.false_eq_true,ite_false] <;>
      simp only [secondTest,thirdTest,normalized,symPart,ofMat] <;> fun_prop
  exact hc.measurable.inner (unitProj_meas K)

lemma score_norm (K : SectionCone (MatE d)) (b : Bool) (g : MatE d) :
    |score K b g| ≤ ‖ofMat (test b g)‖ :=
  (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (unitProj_le K g))

lemma score_good (hd : 0 < d) (b : Bool) (hg : g ∈ Good d) :
    ‖ofMat (test b g)‖ ≤ 72*d :=
  (norm_test hd b (by norm_num) (normalized_norm hg)).trans_eq (by ring)

lemma unit_dist (hδ : 0 < K.dimension) (hg : g ∈ regular K) (hy : y ∈ regular K) :
    ‖unitProj K g - unitProj K y‖ ≤ (4/√K.dimension)*‖g-y‖ := by
  have hn (z : MatE d) (hz : z ∈ regular K) : ‖K.proj z‖ • unitProj K z = K.proj z := by
    have hp : 0 < ‖K.proj z‖ := lt_of_lt_of_le (by positivity) hz.2
    rw [unitProj,smul_smul,mul_inv_cancel₀ hp.ne',one_smul]
  have he : ‖K.proj g‖ • (unitProj K g - unitProj K y) =
      K.proj g-K.proj y + (‖K.proj y‖ - ‖K.proj g‖) • unitProj K y := by
    rw [smul_sub,hn g hg,sub_smul,hn y hy];abel
  have hx := norm_add_le (K.proj g-K.proj y) ((‖K.proj y‖ - ‖K.proj g‖) • unitProj K y)
  rw [← he,norm_smul,Real.norm_of_nonneg (norm_nonneg _),norm_smul,Real.norm_eq_abs] at hx
  have hh : ‖K.proj g-K.proj y‖ ≤ ‖g-y‖ := by simpa using K.proj_lipschitz.norm_sub_le g y
  have hb := abs_norm_sub_norm_le (K.proj y) (K.proj g)
  rw [norm_sub_rev] at hb
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [hx,hh,hb,mul_le_of_le_one_right (abs_nonneg (‖K.proj y‖-‖K.proj g‖)) (unitProj_le K y),
    mul_le_mul_of_nonneg_right hg.2 (norm_nonneg (unitProj K g-unitProj K y))]

lemma score_lip (hd : 2 ≤ d) (hδ : 0 < K.dimension) (hu : K.dimension ≤ (d:ℝ)^2)
    (b : Bool) (hg : g ∈ regular K) (hy : y ∈ regular K) :
    |score K b g-score K b y| ≤ (20000*d/√K.dimension)*‖g-y‖ := by
  have he : score K b g-score K b y =
      ⟪ofMat (test b g - test b y),unitProj K g⟫ +
      ⟪ofMat (test b y),unitProj K g-unitProj K y⟫ := by
    change _ = ⟪ofMat (test b g)-ofMat (test b y),_⟫ + _
    rw [inner_sub_left,inner_sub_right,sub_add_sub_cancel];rfl
  rw [he]
  have ht := (abs_real_inner_le_norm (ofMat (test b g - test b y)) (unitProj K g)).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (unitProj_le K g)).trans (test_dist hd b hg.1 hy.1))
  have hx := (abs_real_inner_le_norm (ofMat (test b y)) (unitProj K g-unitProj K y)).trans
    (mul_le_mul (score_good (by omega) b hy.1) (unit_dist hδ hg hy) (norm_nonneg _) (by positivity))
  apply (abs_add_le _ _).trans ((add_le_add ht hx).trans ?_)
  have h := Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _,hu⟩
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right h (norm_nonneg (g-y)),
    show 0 ≤ (d:ℝ)*‖g-y‖ by positivity]

end EllipsoidFitting.CriticalCLT.PilotWidth.Late
