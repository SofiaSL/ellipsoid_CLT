import Ellipsoid.CLT.covariance_projection
import Ellipsoid.CLT.covariance_combination

/-! # Joint moments of the two fresh row statistics

Condition on the probes. Each linear combination is a Gaussian quadratic
form with a small shift. Its fourth moment is three times the squared
conditional variance up to the trace error. Concentration replaces the
conditional variance by its mean. Polarization then gives both mixed
moments used in the covariance calculation.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace Matrix.Norms.L2Operator
namespace EllipsoidFitting.CriticalCLT.CovarianceCut
open TighterWindow
open private first_preserving from Ellipsoid.CLT.covariance_cut

variable {d : ℕ} {a b c r s t : ℝ} {K M : SectionCone (MatE d)}

def statistic (a : ℝ) (K : SectionCone (MatE d)) (U : Probe d → MatE d) (p : Joint d) :=
  ⟪Level.rowVector a p.1, K.proj (U p.2)⟫ / radius K

abbrev leftStat (a : ℝ) (K : SectionCone (MatE d)) := statistic a K Prod.fst
abbrev rightStat (c b : ℝ) (M : SectionCone (MatE d)) := statistic b M (mix c)

lemma statistic_meas (a : ℝ) (K : SectionCone (MatE d)) {U : Probe d → MatE d}
    (hu : Measurable U) : Measurable (statistic a K U) := by
  have h := K.continuous_proj
  have h' := Level.continuous_rowVector (d := d) a
  unfold statistic
  fun_prop

private def bias (a : ℝ) (K : SectionCone (MatE d)) (x : MatE d) :=
  a * (toMat (K.proj x)).trace / (Real.sqrt 2 * d^2 * radius K)

lemma unit_mem (K : SectionCone (MatE d)) (x : MatE d) : unitProj K x ∈ K :=
  K.smul_mem _ (K.proj_mem x) _ (by positivity)

private lemma normalize (hd : 0 < d) (K : SectionCone (MatE d)) :
    (d:ℝ) * radius K = Real.sqrt K.dimension :=
  mul_div_cancel₀ _ (by positivity)

private lemma stat_eq (hd : 0 < d) (a : ℝ) (K : SectionCone (MatE d)) (U : Probe d → MatE d)
    (z : Probe d) (g : Fin d → ℝ) :
    statistic a K U (g,z) = quadratic (unitProj K (U z)) (bias a K (U z)) g := by
  unfold statistic unitProj bias
  rw [row_quadratic, normalize hd]

private lemma bias_le (hd : 0 < d) (h : Regular r a K) (x : MatE d) :
    |bias a K x| ≤ r * ‖unitProj K x‖ := by
  have hp : 0 < radius K := by have := h.dim; unfold radius; positivity
  have he := row_mean_le a (K.proj x) hd hp
  rw [normalize hd, mul_div_right_comm |a| _ (Real.sqrt d)] at he
  exact he.trans (mul_le_mul_of_nonneg_right h.shift (norm_nonneg _))

private lemma integrate_row {F : Joint d → ℝ} {G E : Probe d → ℝ}
    (hm : Measurable F) (hn : ∀ p, 0 ≤ F p)
    (hf : ∀ z, Integrable (fun g => F (g,z)) (standardPointLaw d))
    (hg : Integrable G (probes d)) (he : Integrable E (probes d))
    (hb : ∀ z, |(∫ g, F (g,z) ∂standardPointLaw d) - G z| ≤ E z) :
    Integrable F (jointLaw d) ∧
    |(∫ p, F p ∂jointLaw d) - (∫ z, G z ∂probes d)| ≤ ∫ z, E z ∂probes d := by
  have hi : Integrable F (jointLaw d) := by
    refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr ⟨.of_forall hf, ?_⟩
    simp_rw [Real.norm_of_nonneg (hn _)]
    refine (hg.fun_add he).mono_nonneg (hm.stronglyMeasurable.integral_prod_left').aestronglyMeasurable
      (.of_forall fun z => integral_nonneg fun g => hn _) (.of_forall fun z => ?_)
    exact (sub_le_iff_le_add'.mp (abs_le.mp (hb z)).2)
  refine ⟨hi, ?_⟩
  rw [integral_prod_symm _ hi, ← integral_sub hi.integral_prod_right hg, ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le he (.of_forall fun z => by rw [Real.norm_eq_abs]; exact hb z)

lemma stat_second (hd : 0 < d) (h : Regular r a K)
    {U : Probe d → MatE d} (hu : MeasurePreserving U (probes d) (stdGaussian (MatE d))) :
    |(∫ p, statistic a K U p ^ 2 ∂jointLaw d) - 1| ≤ r^2 := by
  have ht := (unit_sq_lp K hu).integrable one_le_two
  have hi (z : Probe d) : Integrable (fun g => statistic a K U (g,z)^2) (standardPointLaw d) := by
    simp_rw [stat_eq hd]
    exact quadratic_pow_integrable _ _ _
  have he (z : Probe d) :
      |(∫ g, statistic a K U (g,z)^2 ∂standardPointLaw d) - ‖unitProj K (U z)‖^2| ≤
        r^2 * ‖unitProj K (U z)‖^2 := by
    simp_rw [stat_eq hd]
    rw [quadratic_second _ _ (h.sym _ (unit_mem _ _)), add_sub_cancel_left,
      abs_of_nonneg (sq_nonneg _), ← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (bias_le hd h _) _
  have hh := (integrate_row ((statistic_meas a K hu.measurable).pow_const 2)
    (fun _ => sq_nonneg _) hi ht (ht.const_mul (r^2)) he).2
  rwa [integral_const_mul, h.mean hu, mul_one] at hh

/-- The fourth moment of every linear combination in a fixed box agrees
with the Gaussian model up to a uniform error.
Paper: Companion Section 8.2, equation (8.4). -/
theorem joint_fourth (hd : 0 < d) (hr : r ≤ 1) (hx : Regular r a K) (hy : Regular r b M)
    (hc : c ∈ Icc (0:ℝ) 1) (hs : |s| ≤ 2) (ht : |t| ≤ 2) :
    Integrable (fun p => (s * leftStat a K p + t * rightStat c b M p)^4) (jointLaw d) ∧
    |(∫ p, (s * leftStat a K p + t * rightStat c b M p)^4 ∂jointLaw d) -
      3 * (s^2 + 2*s*t*overlap c K M + t^2)^2| ≤ 230000*r^2 := by
  let F := fun p => (s * leftStat a K p + t * rightStat c b M p)^4
  have hm : Measurable F := (((statistic_meas a K measurable_fst).const_mul s).add
    ((statistic_meas b M (mix_preserving hc).measurable).const_mul t)).pow_const _
  have hi (z : Probe d) : Integrable (fun g => F (g,z)) (standardPointLaw d) := by
    simp only [F, leftStat, rightStat, stat_eq hd, ← quadratic_smul, ← quadratic_add]
    exact quadratic_fourth_integrable _ _
  have he (z : Probe d) :
      |(∫ g, F (g,z) ∂standardPointLaw d) - 3 * (combo c s t K M z ^ 2)^2| ≤
      10000 * r^2 * ((‖unitProj K z.1‖^2)^2 + (‖unitProj M (mix c z)‖^2)^2) := by
    simp only [F, leftStat, rightStat, stat_eq hd]
    exact quadratic_combination _ _ _ _ _ _ r (hx.sym _ (unit_mem _ _))
      (hy.sym _ (unit_mem _ _)) (hx.op _ (unit_mem _ _)) (hy.op _ (unit_mem _ _))
      (bias_le hd hx _) (bias_le hd hy _) hx.pos.le hr hs ht
  have ha := (unit_sq_lp K first_preserving).integrable_sq
  have hb := (unit_sq_lp M (mix_preserving hc)).integrable_sq
  have hg := ((combo_lp (K := K) (M := M) hc hs ht).integrable_sq).const_mul (3:ℝ)
  obtain ⟨h₁,h₂⟩ := integrate_row hm (fun _ => by unfold F; positivity) hi hg
    ((ha.fun_add hb).const_mul (10000*r^2)) he
  refine ⟨h₁, ?_⟩
  rw [integral_const_mul, integral_const_mul, integral_add ha hb] at h₂
  have h₃ := mul_le_mul_of_nonneg_left
    (add_le_add (hx.fourth hr first_preserving) (hy.fourth hr (mix_preserving hc)))
    (show 0 ≤ 10000*r^2 by positivity)
  unfold F at h₂
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (h₂.trans h₃), abs_le.mp (combo_fourth hx hy hc hs ht),
    sq_nonneg r]

/-! ## Polarization -/

section Polarize

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X Y : Ω → ℝ} {q e : ℝ}

/-- The mixed fourth moments needed on the two rays and for the product of
losses. The same tolerance is valid for all three. -/
structure Fourth (μ : Measure Ω) (X Y : Ω → ℝ) (q e : ℝ) : Prop where
  xx : Integrable (fun p => X p ^ 4) μ
  yy : Integrable (fun p => Y p ^ 4) μ
  xy : Integrable (fun p => X p ^ 2 * Y p ^ 2) μ
  xxx : Integrable (fun p => X p ^ 3 * Y p) μ
  left : |(∫ p, X p ^ 4 ∂μ) - 3| ≤ e
  right : |(∫ p, Y p ^ 4 ∂μ) - 3| ≤ e
  product : |(∫ p, X p ^ 2 * Y p ^ 2 ∂μ) - (1 + 2*q^2)| ≤ e
  cubic : |(∫ p, X p ^ 3 * Y p ∂μ) - 3*q| ≤ e

private lemma polarize
    (h : ∀ s t : ℝ, |s| ≤ 2 → |t| ≤ 2 →
      Integrable (fun p => (s * X p + t * Y p)^4) μ ∧
      |(∫ p, (s * X p + t * Y p)^4 ∂μ) - 3 * (s^2 + 2*s*t*q + t^2)^2| ≤ e) :
    Fourth μ X Y q e := by
  have hx := h 1 0 (by norm_num) (by norm_num)
  have hy := h 0 1 (by norm_num) (by norm_num)
  norm_num at hx hy
  have h₁ := h 1 1 (by norm_num) (by norm_num)
  have h₂ := h 1 (-1) (by norm_num) (by norm_num)
  have h₃ := h 2 1 (by norm_num) (by norm_num)
  have h₄ := h 2 (-1) (by norm_num) (by norm_num)
  let f := fun (s t : ℝ) p => (s * X p + t * Y p)^4
  have he := (abs_nonneg _).trans hx.2
  have hp : (fun p => X p ^ 2 * Y p ^ 2) = fun p =>
      ((f 1 1 p + f 1 (-1) p) - 2*(X p ^ 4 + Y p ^ 4))/12 := by
    funext p
    unfold f
    ring
  have hu : (fun p => X p ^ 3 * Y p) = fun p =>
      ((f 2 1 p - f 2 (-1) p) - 2*(f 1 1 p - f 1 (-1) p))/48 := by
    funext p
    unfold f
    ring
  refine ⟨hx.1,hy.1,?_,?_,hx.2,hy.2,?_,?_⟩
  · rw [hp]
    exact ((h₁.1.fun_add h₂.1).sub' ((hx.1.fun_add hy.1).const_mul _)).div_const _
  · rw [hu]
    exact ((h₃.1.sub' h₄.1).sub' ((h₁.1.sub' h₂.1).const_mul _)).div_const _
  · rw [show (∫ p, X p^2 * Y p^2 ∂μ) = _ from congrArg (integral μ) hp]
    unfold f
    rw [integral_div, integral_sub (h₁.1.fun_add h₂.1) ((hx.1.fun_add hy.1).const_mul _),
      integral_add h₁.1 h₂.1, integral_const_mul, integral_add hx.1 hy.1, abs_le]
    constructor <;> linarith only [he, abs_le.mp hx.2, abs_le.mp hy.2, abs_le.mp h₁.2, abs_le.mp h₂.2]
  · rw [show (∫ p, X p^3 * Y p ∂μ) = _ from congrArg (integral μ) hu]
    unfold f
    rw [integral_div, integral_sub (h₃.1.sub' h₄.1) ((h₁.1.sub' h₂.1).const_mul _),
      integral_sub h₃.1 h₄.1, integral_const_mul, integral_sub h₁.1 h₂.1, abs_le]
    constructor <;> linarith only [he, abs_le.mp h₁.2, abs_le.mp h₂.2, abs_le.mp h₃.2, abs_le.mp h₄.2]

end Polarize

theorem joint_moments (hd : 0 < d) (hr : r ≤ 1) (hx : Regular r a K) (hy : Regular r b M)
    (hc : c ∈ Icc (0:ℝ) 1) :
    Fourth (jointLaw d) (leftStat a K) (rightStat c b M) (overlap c K M) (230000*r^2) :=
  polarize fun _ _ hs ht => joint_fourth hd hr hx hy hc hs ht

end EllipsoidFitting.CriticalCLT.CovarianceCut
