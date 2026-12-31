import Ellipsoid.CLT.goe_resolvent_stein
import Ellipsoid.CLT.gaussian_ode
import Ellipsoid.CLT.overlap
import Ellipsoid.CLT.row_tail

/-! # Gaussian approximation for the projection energy of a section

The rotation argument applies uniformly to the centered probe energy of
any fixed cone. Polarization reduces concentration of the gradient overlap
to concentration of norms of sums and differences of two projections.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT
open TighterWindow

namespace PilotWidth

/-- Conditional characteristic function of the centered probe energy on scale d. -/
def probeChar {d : ℕ} (K : SectionCone (MatE d)) (u : ℝ) :=
  ∫ g, Complex.exp (↑(u*((K.energy g - K.dimension)/d))*Complex.I) ∂stdGaussian (MatE d)

end PilotWidth

namespace GaussianPath

open private wave_arg cf cf_deriv from Ellipsoid.CLT.gaussian_ode
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {F : E → ℝ} {G : E → E}

private lemma mixed_deriv (h : Energy F G)
    (hi : Integrable (fun x => F x ^ 2) (stdGaussian E)) :
    HasDerivAt (mixed F)
      (Complex.I * (↑(∫ x, F x ^ 2 ∂stdGaussian E) : ℂ)) 0 := by
  have hc := h.continuous
  have hd : HasDerivAt (mixed F)
      (∫ x, (F x : ℂ) * (Complex.I * (F x * wave 0 (F x))) ∂stdGaussian E) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s x => (F x : ℂ) * wave s (F x))
      (F' := fun s x => (F x : ℂ) * (Complex.I * (F x * wave s (F x))))
      (x₀ := 0) (s := Set.univ) univ_mem
      (.of_forall fun _ => by unfold wave; fun_prop) ?_ (by unfold wave; fun_prop)
      (.of_forall fun x s _ => ?_) hi
      (.of_forall fun x s _ => (wave_arg (F x) s).const_mul _)).2
    · exact h.integrable.norm.mono' (by unfold wave; fun_prop) (.of_forall fun x => by simp)
    · simp [← sq]
  simpa [wave, mul_left_comm _ Complex.I, ← sq, ← Complex.ofReal_pow,
    integral_const_mul, integral_complex_ofReal] using hd

/-- The same integrated overlap discrepancy that controls the characteristic
function also controls the second moment, by differentiation at zero.
Paper: Lemma 3.3. -/
theorem Energy.second_error (h : Energy F G)
    (hi : Integrable (fun x => F x ^ 2) (stdGaussian E))
    {K : ℝ → ℝ} (hk : Continuous K) :
    |(∫ x, F x ^ 2 ∂stdGaussian E) - mass K| ≤ total G K := by
  let f := fun t : ℝ => mixed F t - t * Complex.I * ((mass K : ℂ) * cf F t)
  have h0 : f 0 = 0 := by simp [f, mixed, wave, integral_complex_ofReal, h.mean]
  have hb : 0 ≤ total G K := by simpa using (norm_nonneg _).trans (h.mixed_error hk 1)
  have he : ‖deriv f 0‖ ≤ total G K := by
    apply norm_deriv_le_of_lip' hb
    refine .of_forall fun t => ?_
    rw [h0, sub_zero, sub_zero, Real.norm_eq_abs, mul_comm (total G K)]
    exact h.mixed_error hk _
  have hm := (mixed_deriv h hi).sub ((((hasDerivAt_id' (0 : ℝ)).ofReal_comp).mul_const Complex.I).mul
    ((cf_deriv h 0).const_mul (mass K : ℂ)))
  have hc : cf F 0 = 1 := by simp [cf, wave]
  unfold f at he
  erw [hm.deriv] at he
  simpa only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul,
    add_zero, hc, mul_one, ← mul_sub, norm_mul, Complex.norm_I,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using he

private theorem Energy.char_variance (h : Energy F G)
    (hi : Integrable (fun x => F x ^ 2) (stdGaussian E))
    {K : ℝ → ℝ} (hk : Continuous K) (u : ℝ) :
    ‖charFun ((stdGaussian E).map F) u -
      charFun (gaussianReal 0 (∫ x, F x ^ 2 ∂stdGaussian E).toNNReal) u‖ ≤
        |u| * (2 * total G K) * |u| := by
  let V := ∫ x, F x ^ 2 ∂stdGaussian E
  apply h.char_bound (integral_nonneg fun _ => sq_nonneg _)
  intro t
  let w := ∫ x, wave t (F x) ∂stdGaussian E
  have hw : ‖w‖ ≤ 1 := by
    refine (norm_integral_le_integral_norm _).trans ?_
    simp
  refine (norm_sub_le_norm_sub_add_norm_sub _ (t * Complex.I * ((mass K : ℂ) * w)) _).trans ?_
  rw [show |t| * (2 * total G K) = |t| * total G K + |t| * total G K by ring]
  refine add_le_add (h.mixed_error hk t) ?_
  change ‖_ - t * Complex.I * ((V : ℂ) * w)‖ ≤ _
  rw [← mul_sub, ← sub_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_I,
    mul_one, Real.norm_eq_abs, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_sub_comm]
  exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (abs_nonneg _) hw).trans
    (h.second_error hi hk)) (abs_nonneg _)

end GaussianPath

namespace PilotWidth
open GaussianPath
variable {d : ℕ}

private lemma lip_lp {f : MatE d → ℝ} (hf : ∀ g k, |f g - f k| ≤ 2 * ‖g-k‖) :
    MemLp f 2 (stdGaussian (MatE d)) := by
  have hc : LipschitzWith 2 f := LipschitzWith.of_dist_le_mul fun g k => by
    simpa [Real.dist_eq, dist_eq_norm] using hf g k
  have hi := (IsGaussian.memLp_two_id (μ := stdGaussian (MatE d))).norm
  refine ((hi.const_mul (2 : ℝ)).add (memLp_const |f 0|)).mono' hc.continuous.aestronglyMeasurable
    (.of_forall fun x => ?_)
  change ‖f x‖ ≤ 2 * ‖x‖ + |f 0|
  rw [Real.norm_eq_abs, ← sub_le_iff_le_add]
  simpa using (abs_sub_abs_le_abs_sub (f x) (f 0)).trans (hf x 0)

/-! ## Concentration for two Gaussian inputs -/

private lemma two_variance {f : MatE d × MatE d → ℝ}
    (hl : ∀ y x z, |f (x,y) - f (z,y)| ≤ 2 * ‖x-z‖)
    (hr : ∀ x y z, |f (x,y) - f (x,z)| ≤ 2 * ‖y-z‖)
    (hf : MemLp f 2 (GaussianPath.pairLaw (MatE d))) :
    (∫ p, f p ^ 2 ∂GaussianPath.pairLaw (MatE d)) -
      (∫ p, f p ∂GaussianPath.pairLaw (MatE d)) ^ 2 ≤ 80 := by
  let μ := stdGaussian (MatE d)
  let a := fun x => ∫ y, f (x,y) ∂μ
  have hi (x) := (lip_lp (f := fun y => f (x,y)) (hr x)).integrable (by norm_num)
  have h2 (x) := (lip_lp (f := fun y => f (x,y)) (hr x)).integrable_sq
  have ha (x z) : |a x - a z| ≤ 2 * ‖x-z‖ := by
    unfold a
    rw [← integral_sub (hi x) (hi z), ← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le (integrable_const (2 * ‖x-z‖))
      (.of_forall fun y => by rw [Real.norm_eq_abs]; exact hl y x z)).trans_eq (by simp)
  have hlp := lip_lp ha
  have h := GOE.Resolvent.variance (by norm_num) ha
    (hlp.integrable (by norm_num)) hlp.integrable_sq
  have hm (x) : (∫ y, f (x,y)^2 ∂μ) ≤ a x ^ 2 + 40 := by
    have hc := GOE.Resolvent.variance (by norm_num)
      (f := fun y => f (x,y)) (hr x) (hi x) (h2 x)
    unfold a μ
    linarith only [(abs_le.mp hc).2]
  have hu := integral_mono hf.integrable_sq.integral_prod_left
    (hlp.integrable_sq.fun_add (integrable_const 40)) hm
  rw [integral_add hlp.integrable_sq (integrable_const _), integral_const, probReal_univ,
    one_smul] at hu
  rw [integral_prod _ hf.integrable_sq, integral_prod _ (hf.integrable (by norm_num))]
  change _ - (∫ x, a x ∂μ)^2 ≤ 80
  linarith only [(abs_le.mp h).2, hu]

private lemma square_concentration {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hd : 0 < d) (hi : MemLp f 2 μ)
    (hv : (∫ p, f p ^ 2 ∂μ) - (∫ p, f p ∂μ) ^ 2 ≤ 80)
    (hh : (∫ p, f p ^ 2 ∂μ) ≤ 4 * (d : ℝ)^2) :
    (∫ p, |f p ^ 2 - (∫ q, f q ∂μ)^2| ∂μ) ≤ 100 * d := by
  let a := ∫ p, f p ∂μ
  have hp : 0 < (d : ℝ) := by exact_mod_cast hd
  have h1 : Integrable (fun x => (f x - a)^2) μ := (hi.sub (memLp_const a)).integrable_sq
  have he : (∫ p, (f p - a)^2 ∂μ) = (∫ p, f p ^ 2 ∂μ) - a^2 := by
    have h := hi.integrable (by norm_num)
    simp_rw [sub_sq', mul_right_comm 2 (f _) a]
    rw [integral_sub (hi.integrable_sq.fun_add (integrable_const _)) (h.const_mul _),
      integral_add hi.integrable_sq (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul]
    unfold a
    ring
  have ha : a^2 ≤ 4 * (d : ℝ)^2 := by
    have hh' : 0 ≤ (∫ p, (f p - a)^2 ∂μ) := integral_nonneg fun _ => sq_nonneg _
    linarith only [hh, he, hh']
  refine (integral_mono (hi.integrable_sq.sub' (integrable_const (a^2))).abs
    ((h1.const_mul (d:ℝ)).fun_add
      ((hi.integrable_sq.fun_add (integrable_const (a^2))).div_const (d:ℝ)))
    (fun p => ?_)).trans ?_
  · change |f p ^ 2 - a^2| ≤ d*(f p-a)^2 + (f p^2+a^2)/d
    rw [abs_le]
    constructor <;> field_simp <;> nlinarith only [sq_nonneg (d*(f p-a) - (f p+a)/2),
      sq_nonneg (d*(f p-a) + (f p+a)/2), sq_nonneg (f p-a)]
  · rw [integral_add (h1.const_mul _) ((hi.integrable_sq.fun_add (integrable_const _)).div_const _),
      integral_const_mul, integral_div, integral_add hi.integrable_sq (integrable_const _),
      integral_const, probReal_univ, one_smul, he]
    have ht : (∫ p, f p ^ 2 ∂μ) - a^2 ≤ 80 := hv
    refine (add_le_add (mul_le_mul_of_nonneg_left ht hp.le)
      (div_le_div_of_nonneg_right (add_le_add hh ha) hp.le)).trans ?_
    field_simp
    linarith

variable (K : SectionCone (MatE d))

private def polar (a t : ℝ) (p : MatE d × MatE d) :=
  ‖K.proj (pos t p) + a • K.proj p.1‖

private lemma polar_bound {a : ℝ} (ha : |a| = 1) (t : ℝ) (p : MatE d × MatE d) :
    polar K a t p ≤ ‖pos t p‖ + ‖p.1‖ := by
  refine (norm_add_le _ _).trans (add_le_add (K.proj_norm_le _) ?_)
  rw [norm_smul, Real.norm_eq_abs, ha, one_mul]
  exact K.proj_norm_le _

private lemma polar_second {a : ℝ} (ha : |a| = 1) (t : ℝ) :
    MemLp (polar K a t) 2 (GaussianPath.pairLaw (MatE d)) ∧
    (∫ p, polar K a t p ^ 2 ∂GaussianPath.pairLaw (MatE d)) ≤ 4 * (d : ℝ)^2 := by
  have hp := pos_preserving (E := MatE d) t
  have hf : MeasurePreserving Prod.fst (GaussianPath.pairLaw (MatE d))
      (stdGaussian (MatE d)) := measurePreserving_fst
  have hi : Integrable (fun p => ‖pos t p‖^2) (GaussianPath.pairLaw (MatE d)) :=
    hp.integrable_comp_of_integrable integrable_norm_sq_matE
  have hj : Integrable (fun p => ‖p.1‖^2) (GaussianPath.pairLaw (MatE d)) :=
    hf.integrable_comp_of_integrable integrable_norm_sq_matE
  have hb (p) : polar K a t p ^ 2 ≤ 2 * (‖pos t p‖^2 + ‖p.1‖^2) := by
    apply (pow_le_pow_left₀ (norm_nonneg _) (polar_bound K ha t p) 2).trans
    nlinarith [sq_nonneg (‖pos t p‖ - ‖p.1‖)]
  have hc := K.continuous_proj
  have hm : Continuous (polar K a t) := by unfold polar pos; fun_prop
  have h := (hi.fun_add hj).const_mul (2 : ℝ)
  have hi' := h.mono_nonneg (hm.pow 2).aestronglyMeasurable
    (.of_forall fun _ => sq_nonneg _) (.of_forall hb)
  refine ⟨(memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hi',
    (integral_mono hi' h hb).trans_eq ?_⟩
  have he : (∫ p, ‖pos t p‖ ^ 2 ∂GaussianPath.pairLaw (MatE d)) = (d : ℝ)^2 := by
    rw [← integral_map hp.measurable.aemeasurable (f := fun x => ‖x‖^2)
      (by fun_prop), hp.map_eq, integral_norm_sq_matE]
  rw [integral_const_mul, integral_add hi hj, he,
    integral_fun_fst (fun x : MatE d => ‖x‖^2), integral_norm_sq_matE,
    probReal_univ, one_smul]
  ring

private lemma proj_dist (x y : MatE d) : ‖K.proj x - K.proj y‖ ≤ ‖x-y‖ := by
  simpa [dist_eq_norm] using K.proj_lipschitz.dist_le_mul x y

private lemma polar_bound_left {a : ℝ} (ha : |a| = 1) (t : ℝ) (y x z : MatE d) :
    |polar K a t (x,y) - polar K a t (z,y)| ≤ 2 * ‖x-z‖ := by
  unfold polar
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [add_sub_add_comm, ← smul_sub]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, ha, one_mul, two_mul]
  refine add_le_add ((proj_dist K _ _).trans ?_) (proj_dist K _ _)
  simp only [pos, add_sub_add_right_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)

private lemma polar_bound_right (a t : ℝ) (x y z : MatE d) :
    |polar K a t (x,y) - polar K a t (x,z)| ≤ 2 * ‖y-z‖ := by
  unfold polar
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [add_sub_add_right_eq_sub]
  refine (proj_dist K _ _).trans ?_
  simp only [pos, add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((Real.abs_sin_le_one _).trans (by norm_num)) (norm_nonneg _)

private def polarMean (a t : ℝ) :=
  ∫ p, polar K a t p ∂GaussianPath.pairLaw (MatE d)

private lemma polar_cont {a : ℝ} (ha : |a| = 1) : Continuous (polarMean K a) := by
  have hc := K.continuous_proj
  have hi : Integrable (fun p => 2 * radius p) (GaussianPath.pairLaw (MatE d)) := by
    simpa using (radius_pow (E := MatE d) 1).const_mul (2:ℝ)
  refine continuous_of_dominated (fun _ => by unfold polar pos; fun_prop)
    (fun t => .of_forall fun p => ?_) hi (.of_forall fun p => by unfold polar pos; fun_prop)
  have hp : 1 + ‖p.1‖ ≤ radius p := by simpa [pos] using (radius_bounds 0 p).1
  rw [Real.norm_of_nonneg (show 0 ≤ polar K a t p from norm_nonneg _)]
  exact (polar_bound K ha t p).trans (by linarith only [hp, (radius_bounds t p).1])

private lemma polar_concentration {a : ℝ} (ha : |a| = 1) (hd : 0 < d) (t : ℝ) :
    (∫ p, |polar K a t p ^ 2 - polarMean K a t ^ 2| ∂GaussianPath.pairLaw (MatE d)) ≤
      100 * d := by
  obtain ⟨hi, hb⟩ := polar_second K ha t
  exact square_concentration hd hi (two_variance (polar_bound_left K ha t)
    (polar_bound_right K a t) hi) hb

/-! ## The centered energy and its gradient -/

private def gradient (x : MatE d) := (1 / (d : ℝ)) • K.proj x

private def fluctuation (x : MatE d) := (K.energy x - K.dimension) / (2 * d)

private def kernel (t : ℝ) :=
  (polarMean K 1 t ^ 2 - polarMean K (-1) t ^ 2) / (4 * (d : ℝ)^2)

private lemma kernel_cont : Continuous (kernel K) :=
  (((polar_cont K (by norm_num : |(1:ℝ)| = 1)).pow 2).sub
    ((polar_cont K (by norm_num : |(-1:ℝ)| = 1)).pow 2)).div_const _

private lemma polar_identity (t : ℝ) (p : MatE d × MatE d) :
    overlap (gradient K) t p =
      (polar K 1 t p ^ 2 - polar K (-1) t p ^ 2) / (4 * (d : ℝ)^2) := by
  simp only [overlap, gradient, real_inner_smul_left, real_inner_smul_right,
    polar, one_smul, neg_smul, ← sub_eq_add_neg, norm_add_sq_real, norm_sub_sq_real]
  ring

private lemma overlap_concentration (hd : 0 < d) (t : ℝ) :
    discrepancy (gradient K) (kernel K) t ≤ 50 / d := by
  have hp := polar_concentration K (by norm_num : |(1:ℝ)| = 1) hd t
  have hn := polar_concentration K (by norm_num : |(-1:ℝ)| = 1) hd t
  let f := fun a p => |polar K a t p ^ 2 - polarMean K a t ^ 2|
  have hi {a : ℝ} (ha : |a| = 1) : Integrable (f a) (GaussianPath.pairLaw (MatE d)) :=
    ((polar_second K ha t).1.integrable_sq.sub' (integrable_const _)).abs
  have h := hi (by norm_num : |(1:ℝ)| = 1)
  have g := hi (by norm_num : |(-1:ℝ)| = 1)
  have hD : 0 < (d : ℝ) := by exact_mod_cast hd
  unfold discrepancy
  rw [← Real.norm_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  refine (norm_integral_le_of_norm_le ((h.fun_add g).div_const (4 * (d : ℝ)^2))
    (.of_forall fun p => ?_)).trans ?_
  · rw [Real.norm_eq_abs, abs_abs, polar_identity, kernel, ← sub_div,
      abs_div, abs_of_pos (show 0 < 4 * (d : ℝ)^2 by positivity), sub_sub_sub_comm]
    exact div_le_div_of_nonneg_right (abs_sub _ _) (by positivity)
  rw [integral_div, integral_add h g]
  refine (div_le_div_of_nonneg_right (add_le_add hp hn) (by positivity)).trans_eq ?_
  field_simp
  ring

open private energy_int dim_bound from Ellipsoid.CLT.row_tail

private lemma fluctuation_energy (hd : 0 < d) :
    Energy (fluctuation K) (gradient K) := by
  have hD : 0 < (d : ℝ) := by exact_mod_cast hd
  have h1 : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have he (g : MatE d) : ‖gradient K g‖ ^ 2 = (1 / (d : ℝ))^2 * K.energy g := by
    rw [gradient, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, K.energy_eq]
  refine ⟨(K.continuous_energy.sub continuous_const).div_const _,
    (continuous_const (y := 1 / (d:ℝ))).smul K.continuous_proj, ?_, ?_,
    ((energy_int K).sub' (integrable_const _)).div_const _, ?_, ?_, ?_⟩
  · intro γ w s h
    have hx := ((K.energy_hasFDeriv _).comp_hasDerivAt s h).sub_const K.dimension
    rw [gradient, real_inner_smul_left]
    convert hx.div_const (2 * d : ℝ) using 1
    · rfl
    change 1 / (d : ℝ) * ⟪K.proj (γ s), w⟫ = 2 * ⟪K.proj (γ s), w⟫ / (2 * d : ℝ)
    ring
  · refine ⟨1 + |K.dimension|, by positivity, fun g => ?_, fun g => ?_⟩
    · rw [gradient, norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul (((one_div_le_one_div_of_le zero_lt_one h1).trans
        (by simp)).trans (le_add_of_nonneg_right (abs_nonneg _)))
        ((K.proj_norm_le g).trans (le_add_of_nonneg_left zero_le_one)) (norm_nonneg _) (by positivity)
    · rw [fluctuation, abs_div, abs_of_pos (by positivity : 0 < 2 * (d:ℝ))]
      refine (div_le_self (abs_nonneg _) (by linarith)).trans ((abs_sub _ _).trans ?_)
      rw [abs_of_nonneg (K.energy_nonneg _), add_mul, one_mul]
      exact add_le_add ((K.energy_le g).trans (by nlinarith [norm_nonneg g]))
        (le_mul_of_one_le_right (abs_nonneg _) (by nlinarith [norm_nonneg g]))
  · unfold fluctuation
    rw [integral_div, integral_sub (energy_int K) (integrable_const _), integral_const,
      probReal_univ, one_smul, SectionCone.dimension, sub_self, zero_div]
  · simp_rw [he]
    exact (energy_int K).const_mul _
  · simp_rw [he]
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (dim_bound K) (by positivity : 0 ≤ (1 / (d : ℝ))^2)).trans ?_
    field_simp
    norm_num

private lemma fluctuation_square :
    Integrable (fun g => fluctuation K g ^ 2) (stdGaussian (MatE d)) := by
  have hi := (IsGaussian.memLp_id (stdGaussian (MatE d)) 4 (by norm_num)).integrable_norm_pow
    (p := 4) (by norm_num)
  have h : MemLp K.energy 2 (stdGaussian (MatE d)) := by
    apply (memLp_two_iff_integrable_sq K.continuous_energy.aestronglyMeasurable).mpr
    refine hi.mono_nonneg (K.continuous_energy.pow 2).aestronglyMeasurable
      (.of_forall fun _ => sq_nonneg _) (.of_forall fun g => ?_)
    exact (pow_le_pow_left₀ (K.energy_nonneg g) (K.energy_le g) 2).trans_eq (by simp [← pow_mul])
  unfold fluctuation
  simp_rw [div_pow]
  exact (h.sub (memLp_const K.dimension)).integrable_sq.div_const _

private lemma total_error (hd : 0 < d) :
    total (gradient K) (kernel K) ≤ 100 / d := by
  have hc := (fluctuation_energy K hd).discrepancy_continuous (kernel_cont K)
  refine (intervalIntegral.integral_mono_on (a := 0) (b := Real.pi/2) (by positivity)
    (hc.intervalIntegrable _ _) intervalIntegrable_const
    (fun t _ => overlap_concentration K hd t)).trans ?_
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have hp : 0 < (d : ℝ) := by exact_mod_cast hd
  field_simp
  linarith only [Real.pi_lt_four]

/-- The normalized conditional variance of projection energy. -/
def probeVariance : ℝ :=
  (∫ g, (K.energy g - K.dimension)^2 ∂stdGaussian (MatE d)) / (d : ℝ)^2

theorem probeVariance_nonneg : 0 ≤ probeVariance K :=
  div_nonneg (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)

/-- Uniform Gaussian approximation for the conditional probe, at its own
variance. No regularity assumption on the section is required.
Paper: Companion Proposition 8.3 (alternative estimate). -/
theorem probe_gaussian_bound (hd : 0 < d) (u : ℝ) :
    ‖probeChar K u - (↑(Real.exp (-(u^2) * probeVariance K / 2)) : ℂ)‖ ≤
      800 * u^2 / d := by
  have he := fluctuation_energy K hd
  have h := he.char_variance (fluctuation_square K) (kernel_cont K) (2*u)
  have hc : charFun ((stdGaussian (MatE d)).map (fluctuation K)) (2*u) = probeChar K u := by
    rw [charFun_apply_real, integral_map he.continuous.measurable.aemeasurable (by fun_prop)]
    unfold probeChar
    refine integral_congr_ae (.of_forall fun g => ?_)
    dsimp only [fluctuation]
    congr 1
    push_cast
    ring
  have hv : (∫ g, fluctuation K g ^ 2 ∂stdGaussian (MatE d)) = probeVariance K / 4 := by
    unfold probeVariance fluctuation
    simp_rw [div_pow, integral_div]
    ring
  rw [hc, charFun_gaussianReal, hv, Real.coe_toNNReal _
    (div_nonneg (probeVariance_nonneg K) (by norm_num))] at h
  have ha : ((↑(2*u) : ℂ) * ↑(0 : ℝ) * Complex.I -
      ↑(probeVariance K / 4) * (↑(2*u) : ℂ)^2 / 2) =
      ↑(-(u^2) * probeVariance K / 2 : ℝ) := by push_cast; ring
  rw [ha, ← Complex.ofReal_exp] at h
  refine h.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (total_error K hd) (by norm_num)) (abs_nonneg _))
    (abs_nonneg _)).trans_eq ?_)
  rw [mul_right_comm, ← sq, sq_abs]
  ring

/-- At the two test frequencies the real Gaussian factors are a and a⁴, with
a single error bound uniform in the choice of cone.
Paper: Companion Proposition 8.3 (alternative estimate). -/
theorem probe_gaussian (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ K : SectionCone (MatE d),
      ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ ‖probeChar K 1 - (a : ℂ)‖ ≤ ε ∧
        ‖probeChar K 2 - ((a^4 : ℝ) : ℂ)‖ ≤ ε := by
  have ht : Tendsto (fun d : ℕ => 3200 / (d:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_le_const hε, eventually_gt_atTop (0:ℕ)] with d he hd
  intro L
  refine ⟨Real.exp (-(1^2) * probeVariance L / 2), (Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr ?_, (probe_gaussian_bound L hd 1).trans ?_, ?_⟩
  · nlinarith only [probeVariance_nonneg L]
  · exact (div_le_div_of_nonneg_right (by norm_num : (800:ℝ) * 1^2 ≤ 3200)
      (Nat.cast_nonneg _)).trans he
  rw [← Real.exp_nat_mul, show ((4:ℕ):ℝ) * (-(1^2) * probeVariance L / 2) =
    -(2^2) * probeVariance L / 2 by norm_num; ring]
  exact (probe_gaussian_bound L hd 2).trans
    ((div_le_div_of_nonneg_right (by norm_num : (800:ℝ) * 2^2 ≤ 3200)
      (Nat.cast_nonneg _)).trans he)

end PilotWidth
end EllipsoidFitting.CriticalCLT
