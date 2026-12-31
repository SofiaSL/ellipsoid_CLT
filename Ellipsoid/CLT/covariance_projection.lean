import Ellipsoid.CLT.covariance_nested
import Ellipsoid.CLT.covariance_cut

/-! # Concentration of the conditional row variances

Normalize each projected probe by the square root of its statistical
dimension. The squared norm of any bounded linear combination has small
variance. Clipping at a fixed radius makes the squared norm Lipschitz.
The discarded part costs only the two individual energy variances.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace Matrix.Norms.L2Operator
namespace EllipsoidFitting.CriticalCLT.CovarianceCut
open TighterWindow
open private first_preserving projected_lp average_energy from Ellipsoid.CLT.covariance_cut
open private PilotWidth.two_variance PilotWidth.proj_dist from Ellipsoid.CLT.loss_probe

variable {d : ℕ} {c r a b : ℝ} {K M : SectionCone (MatE d)}

/-- Common small parameter for the inverse projection length, the operator
norm of a unit direction and the mean shift of the fresh quadratic form.
Paper: Companion Section 8. -/
structure Regular (r a : ℝ) (K : SectionCone (MatE d)) : Prop where
  dim : 0 < K.dimension
  size : (Real.sqrt K.dimension)⁻¹ ≤ r
  sym : ∀ X ∈ K, (toMat X).IsHermitian
  op : ∀ X ∈ K, ‖toMat X‖ ≤ r * ‖X‖
  shift : |a| / Real.sqrt d ≤ r

def unitProj (K : SectionCone (MatE d)) (x : MatE d) :=
  (Real.sqrt K.dimension)⁻¹ • K.proj x

lemma Regular.pos (h : Regular r a K) : 0 < r :=
  lt_of_lt_of_le (by have := h.dim; positivity) h.size

lemma unitProj_sq (K : SectionCone (MatE d)) (x : MatE d) :
    ‖unitProj K x‖^2 = K.energy x / K.dimension := by
  have hd : 0 ≤ K.dimension := integral_nonneg K.energy_nonneg
  rw [unitProj, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
    Real.sq_sqrt hd, K.energy_eq, div_eq_inv_mul]

lemma Regular.lip (h : Regular r a K) (x y : MatE d) :
    ‖unitProj K x - unitProj K y‖ ≤ r * ‖x-y‖ := by
  rw [unitProj, unitProj, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul h.size (PilotWidth.proj_dist K x y) (norm_nonneg _) h.pos.le

variable {U : Probe d → MatE d}

lemma unit_sq_lp (K : SectionCone (MatE d))
    (hu : MeasurePreserving U (probes d) (stdGaussian (MatE d))) :
    MemLp (fun z => ‖unitProj K (U z)‖^2) 2 (probes d) := by
  simp_rw [unitProj_sq, div_eq_mul_inv]
  exact ((energy_lp K).comp_measurePreserving hu).mul_const _

lemma Regular.mean (h : Regular r a K)
    (hu : MeasurePreserving U (probes d) (stdGaussian (MatE d))) :
    (∫ z, ‖unitProj K (U z)‖^2 ∂probes d) = 1 := by
  simp_rw [unitProj_sq, integral_div, average_energy K hu, div_self h.dim.ne']

lemma Regular.variance (h : Regular r a K)
    (hu : MeasurePreserving U (probes d) (stdGaussian (MatE d))) :
    (∫ z, (‖unitProj K (U z)‖^2 - 1)^2 ∂probes d) ≤ 4*r^2 := by
  have hd := h.dim
  have hi : (∫ z, (K.energy (U z) - K.dimension)^2 ∂probes d) ≤ 4 * K.dimension := by
    have he := (hu.variance_fun_comp (energy_lp K).aemeasurable).le.trans K.energy_variance_le
    rw [variance_eq_integral (X := fun z => K.energy (U z)) ((energy_lp K).comp_measurePreserving hu).aemeasurable,
      average_energy K hu] at he
    exact he
  have eq (z) : ‖unitProj K (U z)‖^2 - 1 =
      (K.energy (U z) - K.dimension) / K.dimension := by
    rw [unitProj_sq, sub_div, div_self hd.ne']
  simp_rw [eq, div_pow, integral_div]
  refine (div_le_div_of_nonneg_right hi (sq_nonneg _)).trans ?_
  have hr := pow_le_pow_left₀ (by positivity) h.size 2
  rw [inv_pow, Real.sq_sqrt hd.le] at hr
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 4))
  field_simp

lemma Regular.fourth (h : Regular r a K) (hr : r ≤ 1)
    (hu : MeasurePreserving U (probes d) (stdGaussian (MatE d))) :
    (∫ z, (‖unitProj K (U z)‖^2)^2 ∂probes d) ≤ 5 := by
  have hv := h.variance hu
  have he := variance_eq_integral (unit_sq_lp K hu).aemeasurable
  rw [h.mean hu, variance_eq_sub (unit_sq_lp K hu), h.mean hu] at he
  simp only [Pi.pow_apply] at he
  nlinarith [h.pos]

/-! ## A bounded Lipschitz truncation -/

private def clamp (x : ℝ) := (min x 4)^2

private lemma clamp_lip {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |clamp x - clamp y| ≤ 8 * |x-y| := by
  have ha : |min x 4 - min y 4| ≤ |x-y| := by
    rw [abs_le]
    constructor <;> cases le_total x 4 <;> cases le_total y 4 <;>
      simp only [min_def] <;> split_ifs <;> linarith [le_abs_self (x-y), neg_le_abs (x-y)]
  have hb : |min x 4 + min y 4| ≤ 8 := by
    rw [abs_of_nonneg (by positivity)]
    linarith [min_le_right x 4, min_le_right y 4]
  rw [clamp, clamp, sq_sub_sq, abs_mul]
  exact mul_le_mul hb ha (abs_nonneg _) (by norm_num)

private lemma tail_sq {x y f : ℝ} (hf : 0 ≤ f) (h : f^2 ≤ 8 * (x+y)) :
    (f^2 - clamp f)^2 ≤ 128 * ((x-1)^2 + (y-1)^2) := by
  unfold clamp
  rcases le_total f 4 with he | he
  · rw [min_eq_left he, sub_self]
    nlinarith [sq_nonneg (x-1), sq_nonneg (y-1)]
  rw [min_eq_right he]
  exact (pow_le_pow_left₀ (by nlinarith : (0:ℝ) ≤ f^2-4^2)
    (by linarith : f^2-4^2 ≤ 8 * (x+y-2)) 2).trans (by nlinarith [sq_nonneg (x-y)])

private lemma clipped_variance (hr : 0 < r) {f : Probe d → ℝ}
    (hm : Measurable f) (hn : ∀ z, 0 ≤ f z)
    (hl : ∀ y x z, |f (x,y) - f (z,y)| ≤ 4*r * ‖x-z‖)
    (hk : ∀ x y z, |f (x,y) - f (x,z)| ≤ 4*r * ‖y-z‖) :
    MemLp (fun z => clamp (f z)) 2 (probes d) ∧
      Var[fun z => clamp (f z); probes d] ≤ 20480 * r^2 := by
  have hi : MemLp (fun z => clamp (f z)) 2 (probes d) := by
    refine MemLp.of_bound (by unfold clamp; fun_prop) (4^2) (.of_forall fun z => ?_)
    rw [clamp, Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (le_min (hn z) (by norm_num)) (min_le_right _ _) _
  refine ⟨hi, ?_⟩
  let g := fun z => clamp (f z) / (16*r)
  have h {x y : Probe d} {u : ℝ} (he : |f x - f y| ≤ 4*r*u) : |g x - g y| ≤ 2*u := by
    unfold g
    rw [← sub_div, abs_div, abs_of_pos (by positivity : 0 < 16*r), div_le_iff₀ (by positivity)]
    linarith only [clamp_lip (hn x) (hn y), he]
  have hg : MemLp g 2 (probes d) := by
    simp only [g, div_eq_mul_inv]
    exact hi.mul_const _
  have hb : Var[g; probes d] ≤ 80 := by
    rw [variance_eq_sub hg]
    exact PilotWidth.two_variance (fun y x z => h (hl y x z)) (fun x y z => h (hk x y z)) hg
  rw [show (fun z => clamp (f z)) = fun z => (16*r)*g z from
    funext fun z => by unfold g; field_simp, variance_const_mul]
  exact (mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans_eq (by ring)

/-! ## Polarization of two projected probes -/

variable {s t : ℝ}

def combo (c s t : ℝ) (K M : SectionCone (MatE d)) (z : Probe d) :=
  ‖s • unitProj K z.1 + t • unitProj M (mix c z)‖

lemma combo_sq (hs : |s| ≤ 2) (ht : |t| ≤ 2) (z : Probe d) :
    combo c s t K M z ^ 2 ≤ 8*(‖unitProj K z.1‖^2 + ‖unitProj M (mix c z)‖^2) := by
  unfold combo
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  refine (pow_le_pow_left₀ (by positivity) (add_le_add
    (mul_le_mul_of_nonneg_right hs (norm_nonneg _)) (mul_le_mul_of_nonneg_right ht (norm_nonneg _)))
    2).trans ?_
  nlinarith only [sq_nonneg (‖unitProj K z.1‖ - ‖unitProj M (mix c z)‖)]

lemma combo_lp (hc : c ∈ Icc (0:ℝ) 1) (hs : |s| ≤ 2) (ht : |t| ≤ 2) :
    MemLp (fun z => combo c s t K M z ^ 2) 2 (probes d) := by
  have h₁ := K.continuous_proj
  have h₂ := M.continuous_proj
  have hi := ((unit_sq_lp K first_preserving).add
    (unit_sq_lp M (mix_preserving hc))).const_mul (8:ℝ)
  refine hi.mono' (by unfold combo unitProj mix; fun_prop) (.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact combo_sq hs ht z

private lemma combo_clip (hx : Regular r a K) (hy : Regular r b M)
    (hc : c ∈ Icc (0:ℝ) 1) (hs : |s| ≤ 2) (ht : |t| ≤ 2) :
    MemLp (fun z => clamp (combo c s t K M z)) 2 (probes d) ∧
      Var[fun z => clamp (combo c s t K M z); probes d] ≤ 20480 * r^2 := by
  have h₁ := K.continuous_proj
  have h₂ := M.continuous_proj
  have h (z w : Probe d) {u : ℝ} (h₃ : ‖z.1-w.1‖ ≤ u) (h₄ : ‖mix c z - mix c w‖ ≤ u) :
      |combo c s t K M z - combo c s t K M w| ≤ 4*r*u := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [add_sub_add_comm, ← smul_sub, ← smul_sub]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have ha := (hx.lip _ _).trans (mul_le_mul_of_nonneg_left h₃ hx.pos.le)
    have hb := (hy.lip _ _).trans (mul_le_mul_of_nonneg_left h₄ hx.pos.le)
    exact (add_le_add (mul_le_mul hs ha (norm_nonneg _) (by norm_num))
      (mul_le_mul ht hb (norm_nonneg _) (by norm_num))).trans_eq (by ring)
  refine clipped_variance hx.pos (by unfold combo unitProj mix; fun_prop)
    (fun _ => norm_nonneg _) (fun y x z => h _ _ le_rfl ?_) (fun x y z => h _ _ (by simp) ?_)
  · simp only [mix, add_sub_add_right_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) ((abs_of_nonneg hc.1).le.trans hc.2)
  · simp only [mix, add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.sqrt_le_one.mpr (by nlinarith))

theorem combo_variance (hx : Regular r a K) (hy : Regular r b M)
    (hc : c ∈ Icc (0:ℝ) 1) (hs : |s| ≤ 2) (ht : |t| ≤ 2) :
    Var[fun z => combo c s t K M z ^ 2; probes d] ≤ 43008*r^2 := by
  obtain ⟨hf,hv⟩ := combo_clip hx hy hc hs ht
  let f := fun z => clamp (combo c s t K M z)
  let m := ∫ z, f z ∂probes d
  let X := fun z : Probe d => ‖unitProj K z.1‖^2
  let Y := fun z : Probe d => ‖unitProj M (mix c z)‖^2
  have hi := combo_lp (K := K) (M := M) hc hs ht
  have h₁ : Integrable (fun z => (X z - 1)^2) (probes d) :=
    ((unit_sq_lp K first_preserving).sub (memLp_const _)).integrable_sq
  have h₂ : Integrable (fun z => (Y z - 1)^2) (probes d) :=
    ((unit_sq_lp M (mix_preserving hc)).sub (memLp_const _)).integrable_sq
  have h₃ : Integrable (fun z => (f z - m)^2) (probes d) := (hf.sub (memLp_const m)).integrable_sq
  have h₄ : (∫ z, (f z - m)^2 ∂probes d) ≤ 20480 * r^2 :=
    (variance_eq_integral hf.aemeasurable).ge.trans hv
  rw [← variance_sub_const hi.aestronglyMeasurable m]
  refine (variance_le_expectation_sq (hi.sub (memLp_const m)).aestronglyMeasurable).trans ?_
  simp only [Pi.pow_apply, Pi.sub_apply]
  refine (integral_mono (hi.sub (memLp_const m)).integrable_sq
    (((h₁.fun_add h₂).const_mul (256:ℝ)).fun_add (h₃.const_mul (2:ℝ))) (fun z => ?_)).trans ?_
  · change (combo c s t K M z ^ 2 - m)^2 ≤
      256*((X z - 1)^2 + (Y z - 1)^2) + 2*(f z - m)^2
    have hb : (combo c s t K M z ^ 2 - f z)^2 ≤
        128*((X z - 1)^2 + (Y z - 1)^2) := tail_sq (norm_nonneg _) (combo_sq hs ht z)
    nlinarith only [hb, sq_nonneg (combo c s t K M z ^ 2 - 2*f z + m)]
  · rw [integral_add ((h₁.fun_add h₂).const_mul _) (h₃.const_mul _),
      integral_const_mul, integral_const_mul, integral_add h₁ h₂]
    have ha : (∫ z, (X z - 1)^2 ∂probes d) ≤ 4*r^2 := hx.variance first_preserving
    have hb : (∫ z, (Y z - 1)^2 ∂probes d) ≤ 4*r^2 := hy.variance (mix_preserving hc)
    linarith only [ha,hb,h₄]

theorem combo_mean (hx : Regular r a K) (hy : Regular r b M)
    (hc : c ∈ Icc (0:ℝ) 1) (s t : ℝ) :
    (∫ z, combo c s t K M z ^ 2 ∂probes d) =
      s^2 + 2*s*t*overlap c K M + t^2 := by
  have h₁ := first_preserving (d := d)
  have h₂ := mix_preserving (d := d) hc
  let I := fun z : Probe d => ⟪K.proj z.1, M.proj (mix c z)⟫
  have hi : Integrable I (probes d) :=
    ((projected_lp K h₁).norm.integrable_mul (projected_lp M h₂).norm).mono'
      ((projected_lp K h₁).aestronglyMeasurable.inner
        (projected_lp M h₂).aestronglyMeasurable)
      (.of_forall fun z => norm_inner_le_norm _ _)
  let R := Real.sqrt (K.dimension * M.dimension)
  have he (z : Probe d) : combo c s t K M z ^ 2 =
      s^2 * ‖unitProj K z.1‖^2 + 2*s*t*(I z / R) + t^2 * ‖unitProj M (mix c z)‖^2 := by
    have hD := hx.dim
    unfold combo R I
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
      unitProj, unitProj, real_inner_smul_left, real_inner_smul_right,
      Real.sqrt_mul hD.le, div_eq_mul_inv, mul_inv]
    ring
  have ha := ((unit_sq_lp K h₁).integrable one_le_two).const_mul (s^2)
  have hb := ((unit_sq_lp M h₂).integrable one_le_two).const_mul (t^2)
  have hm := (hi.div_const R).const_mul (2*s*t)
  simp_rw [he]
  rw [integral_add (ha.fun_add hm) hb, integral_add ha hm, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_div, hx.mean h₁, hy.mean h₂,
    mul_one, mul_one]
  rfl

/-- The fourth moment of the conditional norm differs from the square
of the deterministic variance by a uniform O(r²).
Paper: Companion Section 8.2, equation (8.4). -/
theorem combo_fourth (hx : Regular r a K) (hy : Regular r b M)
    (hc : c ∈ Icc (0:ℝ) 1) (hs : |s| ≤ 2) (ht : |t| ≤ 2) :
    |(∫ z, (combo c s t K M z ^ 2)^2 ∂probes d) -
      (s^2 + 2*s*t*overlap c K M + t^2)^2| ≤ 43008*r^2 := by
  have he := variance_eq_sub (combo_lp (K := K) (M := M) hc hs ht)
  simp only [Pi.pow_apply, combo_mean hx hy hc] at he
  rw [← he, abs_of_nonneg (variance_nonneg _ _)]
  exact combo_variance hx hy hc hs ht

end EllipsoidFitting.CriticalCLT.CovarianceCut
