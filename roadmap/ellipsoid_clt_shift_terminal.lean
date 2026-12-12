import roadmap.ellipsoid_clt_shift_regression
import roadmap.ellipsoid_clt_shift_normalize
import roadmap.ellipsoid_clt_shift_step
import roadmap.ellipsoid_clt_shift_simultaneous

/-!
# The two terminal angular tests and the resulting pilot comparison
-/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Matrix
open scoped RealInnerProductSpace Matrix.Norms.L2Operator Topology
namespace EllipsoidFitting.CriticalCLT.PilotWidth.Shift
open TighterWindow Spectral RowVariation GOE GOE.Mixed
variable {d : ℕ} {q a b : ℝ}

open private Offset.large_log from roadmap.ellipsoid_clt_offset_pilot

lemma factor_one (i : Bool) : 1/2 ≤ factor i 1 := by
  have h : (1:ℝ) ≤ √2 := Real.one_le_sqrt.mpr (by norm_num)
  have he : 1/2 ≤ √2*(1/√2)^3 := by
    field_simp
    rw [Real.sq_sqrt (by norm_num)]
  unfold factor
  rw [one_pow,one_add_one_eq_two]
  refine he.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity)
    (one_div_le_one_div_of_le zero_lt_one h |>.trans_eq (div_one 1))
    (by cases i <;> decide : degree i ≤ 3)) (by positivity))

private lemma slope_size {n L δ r c : ℝ} (h : Regime n L δ r)
    (hc : 2*δ + (2/L^32)*|c| ≤ 2*r + r/L^56) :
    |c| ≤ 2*r/L^24 := by
  have h0 := h.log0
  have hr := h.rpos
  have hh : n*L^70 ≤ r/L^56 := by
    rw [le_div_iff₀ (by positivity),mul_assoc,← pow_add]
    change n*L^126 ≤ r
    linarith only [h.high,hr]
  have ht : (2/L^32)*|c| ≤ 4*r/L^56 := by
    rw [show 4*r/L^56 = 4*(r/L^56) by ring]
    linarith only [hc,hh,(abs_le.mp h.band).1,show 0 ≤ r/L^56 by positivity]
  field_simp at ht ⊢
  linarith only [ht]

private lemma mixed_size {n L δ r c w x z : ℝ} (h : Regime n L δ r)
    (hc : |c| ≤ 2*r/L^24) (hw : 1/2 ≤ w) (he : |c-w*x| ≤ 7*n)
    (ht : |x-√δ*z| ≤ 500*n) : |z| ≤ (L^23)⁻¹ * √δ := by
  have h0 := h.log0
  have h1 := h.rpos
  have h2 := h.dpos
  have hn : 500*n ≤ r/L^24 := by
    rw [le_div_iff₀ (by positivity)]
    have hh := mul_le_mul_of_nonneg_right
      (show 5 ≤ L^102 from (by linarith only [h.large] : 5 ≤ L).trans
        (le_self_pow₀ h.log1 (by decide))) (show 0 ≤ 100*n*L^24 from by have := h.pos;positivity)
    linarith only [hh,h.high]
  have he' : |w*x| ≤ 7*n + |c| := by
    rw [abs_sub_comm] at he
    exact sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans he)
  rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ w)] at he'
  have ht' : |√δ*z| ≤ 500*n + |x| := by
    rw [abs_sub_comm] at ht
    exact sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans ht)
  rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)] at ht'
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos_of_pos h2)
  rw [mul_left_comm,Real.mul_self_sqrt h2.le,← div_eq_inv_mul]
  have hf : 7*(r/L^24) ≤ δ/L^23 := by
    field_simp
    linarith only [h.between.1,mul_le_mul_of_nonneg_right h.large h2.le,h2]
  rw [show 2*r/L^24 = 2*(r/L^24) by ring] at hc
  linarith only [ht',he',hc,hn,h.pos,mul_le_mul_of_nonneg_right hw (abs_nonneg x),hf]

theorem angular (K : SectionCone (MatE d)) {r : ℝ} (hd : 2 ≤ d)
    (h : Regime d (log d) K.dimension r) (i : Bool)
    (ht : ∀ s, U K i s 1 - 2*r ≤ r/log d^56) :
    |mixed K (Late.test i)| ≤ (log d^23)⁻¹ * √K.dimension := by
  have hq : (1:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  refine mixed_size h (slope_size (c:=slope K i 1) h ?_) (factor_one i)
    (regression_error K i hd h.large hq) (normalized_error K i hd h.large)
  have he (s : Bool) := (U_lower K i s hd h.large hq).trans (sub_le_iff_le_add'.mp (ht s))
  rcases le_total 0 (slope K i 1) with h1|h1
  · rw [abs_of_nonneg h1]
    have he' := he true
    simp only [weight,sign,↓reduceIte,one_mul,one_pow] at he'
    unfold slope
    simp only [div_eq_mul_inv] at he' ⊢
    linarith only [he']
  · rw [abs_of_nonpos h1]
    have he' := he false
    simp only [weight,sign,Bool.false_eq_true,↓reduceIte,one_mul,one_pow] at he'
    unfold slope
    simp only [div_eq_mul_inv] at he' ⊢
    linarith only [he']

theorem terminal : Terminal := by
  filter_upwards [eventually_ge_atTop 2,Offset.large_log (10^20)] with d hd hl
  intro m l v hr hb ht
  have h := regime (by omega) hl hr hb
  exact ⟨angular _ hd h false (ht false),angular _ hd h true (ht true)⟩

theorem simultaneous {n : ℕ → ℕ} {α : ℝ} (hm : CriticalScale n α) : MixedEstimate n :=
  mixedEstimate hm initial step terminal

end EllipsoidFitting.CriticalCLT.PilotWidth.Shift
