import roadmap.ellipsoid_clt_goe_resolvent_mesh
import roadmap.ellipsoid_clt_spectral_trace

/-!
# Quantitative first and third absolute moments of normalized GOE spectra

Resolvent expectations at a finite set of imaginary parameters estimate
the empirical absolute moments. The error bounds are uniform in dimension,
and the finite sums have a dimension-independent comparison value.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Matrix WithLp Polynomial
open scoped RealInnerProductSpace Topology
namespace EllipsoidFitting.CriticalCLT.GOE.Resolvent
open TighterWindow
open Graph.MPInsertion.GaussianIBP Graph.GaussianLinearHilbertMoment
open Graph.OriginalEstimatesProof
open private average_integrable from roadmap.ellipsoid_clt_goe_approximation
open private Offset.spectral_mul from roadmap.ellipsoid_clt_offset_spectral

variable {d n : ℕ} {t L : ℝ}

/-! ## Functional calculus and moments -/

def positive (g : MatE d) := scale d • toMat (goePositive d g)

theorem positive_spec (g : MatE d) :
    positive g = specMat (symPart_isHermitian (toMat g)) (fun i => max (eig g i) 0) := by
  have he (i) : max (eig g i) 0 =
      scale d * max ((symPart_isHermitian (toMat g)).eigenvalues i) 0 := by
    rw [mul_max_of_nonneg _ _ (by unfold scale; positivity),mul_zero]
    rfl
  simp_rw [he]
  rw [specMat_smul]
  rfl

theorem power_spec (g : MatE d) (n : ℕ) :
    normalized g ^ n = specMat (symPart_isHermitian (toMat g)) (fun i => (eig g i)^n) := by
  have h := aeval_specMat (symPart_isHermitian (toMat g)) (eig g) (X^n : ℝ[X])
  simp only [map_pow,aeval_X,eval_pow,eval_X] at h
  rw [normalized_spectral]
  exact h

theorem avg_power (g : MatE d) (n : ℕ) :
    average (fun x => x^n) g = (d:ℝ)⁻¹*(normalized g ^ n).trace := by
  rw [power_spec,trace_specMat]
  rfl

theorem avg_positive (g : MatE d) (n : ℕ) :
    average (fun x => x^n*max x 0) g = (d:ℝ)⁻¹*(normalized g ^ n * positive g).trace := by
  rw [power_spec,positive_spec,Offset.spectral_mul,trace_specMat]
  rfl

theorem avg_power_cont (d n : ℕ) : Continuous (average (d := d) (fun x => x^n)) := by
  simp_rw [show average (d := d) (fun x => x^n) = _ from funext fun g => avg_power g n]
  have ht := continuous_toMat (d := d)
  unfold normalized symPart
  fun_prop

theorem avg_positive_cont (d n : ℕ) :
    Continuous (average (d := d) (fun x => x^n*max x 0)) := by
  rw [show average (d := d) (fun x => x^n*max x 0) = _ from funext fun g => avg_positive g n]
  have ht := continuous_toMat (d := d)
  have hg := (goePositive_lipschitz d).continuous
  unfold normalized symPart positive
  fun_prop

def absTest (n : ℕ) (x : ℝ) := x^n*|x|

theorem avg_abs_eq (g : MatE d) (n : ℕ) :
    average (absTest n) g =
      2*average (fun x => x^n*max x 0) g - average (fun x => x^(n+1)) g := by
  rw [average,average,average,← mul_assoc,mul_comm (2:ℝ),mul_assoc,← mul_sub,
    Finset.mul_sum _ _ (2:ℝ),← Finset.sum_sub_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  change absTest n (eig g i) = 2*((eig g i)^n*max (eig g i) 0) - (eig g i)^(n+1)
  rw [absTest,pow_succ]
  rcases le_total 0 (eig g i) with h|h
  · rw [abs_of_nonneg h,max_eq_left h]
    ring
  rw [abs_of_nonpos h,max_eq_right h]
  ring

theorem avg_abs_cont (d n : ℕ) : Continuous (average (d := d) (absTest n)) := by
  rw [show average (d := d) (absTest n) = _ from funext fun g => avg_abs_eq g n]
  exact (continuous_const.mul (avg_positive_cont d n)).sub (avg_power_cont d (n+1))

theorem power_integral (d n : ℕ) :
    Integrable (average (fun x => x^n)) (stdGaussian (MatE d)) ∧
    (∫ g, average (fun x => x^n) g ∂stdGaussian (MatE d)) = expect d (T d n) := by
  let μ := iidGaussian (Idx d) 1
  have hp : MeasurePreserving (WithLp.toLp 2) μ (stdGaussian (MatE d)) :=
    ⟨by fun_prop,map_pi_eq_stdGaussian⟩
  have hm := (avg_power_cont d n).aestronglyMeasurable (μ := stdGaussian (MatE d))
  rw [← hp.map_eq,integrable_map_measure (by rw [hp.map_eq]; exact hm)
    hp.measurable.aemeasurable,integral_map hp.measurable.aemeasurable
      (by rw [hp.map_eq]; exact hm)]
  simp only [Function.comp_def,← eval_T]
  exact ⟨integrable_iid_polynomial_eval 1 (T d n),rfl⟩

private theorem test_growth (n : ℕ) (x : ℝ) : |absTest n x| ≤ (X^(2*n)+X^2 : ℝ[X]).eval x := by
  rw [absTest,abs_mul,abs_abs,eval_add,eval_pow,eval_pow,eval_X,mul_comm 2 n,pow_mul]
  nlinarith only [sq_abs (x^n),sq_abs x,sq_nonneg (|x^n|-|x|),sq_nonneg x,sq_nonneg (x^n)]

theorem abs_integral (d n : ℕ) :
    Integrable (average (absTest n)) (stdGaussian (MatE d)) :=
  average_integrable _ _ (test_growth n) (avg_abs_cont d n).measurable

def absMean (d n : ℕ) := ∫ g, average (absTest n) g ∂stdGaussian (MatE d)
def absLimit (n : ℕ) := ∫ x, absTest n x * semicircleDensity x

theorem abs_limit (n : ℕ) :
    Tendsto (fun d => absMean d n) atTop (𝓝 (absLimit n)) :=
  average_limit _ (by unfold absTest; fun_prop) _ (test_growth n)
    fun d => (avg_abs_cont d n).measurable

/-! ## Expected resolvent terms -/

private theorem avg_kernel (hd : 0 < d) (ht : 0 < t) (g : MatE d) :
    average (kernel t) g = 1 - t*((U t g).trace / d) := by
  rw [average,U,trace_specMat]
  simp only [kernel_eq ht,Function.comp_apply,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum,eig]
  field_simp

private theorem integral_kernel (hd : 0 < d) (ht : 0 < t) :
    Integrable (average (kernel t)) (stdGaussian (MatE d)) ∧
      (∫ g, average (kernel t) g ∂stdGaussian (MatE d)) = 1-t*traceMean d t := by
  have hu := (trace_data (d := d) ht (U_cont ht) (fun g => U_bound g ht)).1
  have hi := (hu.div_const (d:ℝ)).const_mul t
  rw [show average (d := d) (kernel t) = _ from funext (avg_kernel hd ht)]
  refine ⟨(integrable_const _).sub hi,?_⟩
  rw [integral_sub (integrable_const _) hi,integral_const,probReal_univ,one_smul,
    integral_const_mul,integral_div,traceMean]

def weighted (n : ℕ) (t x : ℝ) := x^n * kernel t x

private theorem kernel_second (ht : 0 < t) (g : MatE d) :
    average (weighted 2 t) g = average (fun x => x^2) g - t^2*average (kernel t) g := by
  rw [average,average,average,mul_left_comm (t^2),← mul_sub,
    Finset.mul_sum _ _ (t^2),← Finset.sum_sub_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  change weighted 2 t (eig g i) = (eig g i)^2 - t^2*kernel t (eig g i)
  rw [weighted,kernel]
  field_simp
  ring

def response (n : ℕ) (t z e : ℝ) :=
  if n = 0 then 1-t*z else 1+e-t^2*(1-t*z)

theorem weighted_integral (hd : 0 < d) (ht : 0 < t) (hn : n = 0 ∨ n = 2) :
    Integrable (average (weighted n t)) (stdGaussian (MatE d)) ∧
    (∫ g, average (weighted n t) g ∂stdGaussian (MatE d)) =
      response n t (traceMean d t) (d:ℝ)⁻¹ := by
  obtain ⟨hi,he⟩ := integral_kernel hd ht
  rcases hn with rfl|rfl
  · rw [show weighted 0 t = kernel t by ext; simp [weighted]]
    exact ⟨hi,he⟩
  rw [show average (d := d) (weighted 2 t) = _ from funext (kernel_second ht)]
  obtain ⟨h2,e2⟩ := power_integral d 2
  refine ⟨h2.sub (hi.const_mul _),?_⟩
  rw [integral_sub h2 (hi.const_mul _),integral_const_mul,e2,E2 hd,he]
  rfl

private lemma scaled_error (hd : 0 < d) (hL : 1 ≤ L) (ht : 1/L ≤ t) (_hu : t ≤ 2*L) :
    |traceMean d t - profile t| ≤ 162*L^4/d := by
  have hp : 0 < L := by linarith
  have ht' : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hi : t⁻¹ ≤ L := (inv_le_comm₀ ht' hp).mpr (by rw [one_div] at ht; exact ht)
  have hh := pow_le_pow_left₀ (by positivity) hi 4
  have hk := (pow_le_pow_left₀ (by positivity) hi 2).trans (pow_le_pow_right₀ hL
    (by decide : (2:ℕ) ≤ 4))
  refine (trace_estimate hd ht').trans (div_le_div_of_nonneg_right ?_ (by positivity))
  rw [one_div,div_eq_mul_inv 80,← inv_pow,← inv_pow]
  linarith only [hh,hk]

private theorem response_error (hd : 0 < d) (hL : 1 ≤ L) (ht : 1/L ≤ t) (hu : t ≤ 2*L) :
    |response n t (traceMean d t) (d:ℝ)⁻¹ - response n t (profile t) 0| ≤ 1300*L^7/d := by
  have hp : 0 < L := by linarith
  have ht' : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hm : 0 < (d:ℝ) := by positivity
  have h := scaled_error hd hL ht hu
  have h1 := mul_le_mul hu h (abs_nonneg _) (by positivity)
  have h2 := mul_le_mul (pow_le_pow_left₀ ht'.le hu 3) h (abs_nonneg _) (by positivity)
  have h3 := one_le_pow₀ hL (n := 7)
  rw [response,response]
  split
  · rw [show 1-t*traceMean d t - (1-t*profile t) = -(t*(traceMean d t - profile t)) by ring,
      abs_neg,abs_mul,abs_of_pos ht']
    refine h1.trans ?_
    field_simp
    nlinarith
  rw [show 1+(d:ℝ)⁻¹ -t^2*(1-t*traceMean d t) - (1+0-t^2*(1-t*profile t)) =
    (d:ℝ)⁻¹ + t^3*(traceMean d t - profile t) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ (d:ℝ)⁻¹),abs_mul,abs_of_nonneg (by positivity : 0 ≤ t^3)]
  refine (add_le_add le_rfl h2).trans ?_
  field_simp
  linarith only [h3]

/-! ## Summation and passage to the limit -/

def empirical (n : ℕ) (L : ℝ) (g : MatE d) :=
  ∑ i ∈ Finset.range (nodes L), average (weighted n (parameter L (i+1))) g / L

def model (n : ℕ) (L : ℝ) :=
  ∑ i ∈ Finset.range (nodes L), response n (parameter L (i+1)) (profile (parameter L (i+1))) 0 / L

private theorem grid_bounds (hL : 1 ≤ L) (i : ℕ) (hi : i ∈ Finset.range (nodes L)) :
    1/L ≤ parameter L (i+1) ∧ parameter L (i+1) ≤ 2*L := by
  have hp : 0 < L := by linarith
  have hj : ((i+1:ℕ):ℝ) ≤ nodes L := by exact_mod_cast Finset.mem_range.mp hi
  have hu : (nodes L:ℝ) < L^2+1 := Nat.ceil_lt_add_one (by positivity)
  rw [parameter]
  constructor
  · exact div_le_div_of_nonneg_right (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) i]) hp.le
  · rw [div_le_iff₀ hp]
    nlinarith only [hL,hj,hu]

private theorem grid_estimate (hd : 0 < d) (hL : 1 ≤ L) (hn : n = 0 ∨ n = 2) :
    Integrable (empirical n L) (stdGaussian (MatE d)) ∧
    |(∫ g, empirical n L g ∂stdGaussian (MatE d)) - model n L| ≤ 2600*L^8/d := by
  have hp : 0 < L := by linarith
  have hi (i : ℕ) (_ : i ∈ Finset.range (nodes L)) :
      Integrable (fun g => average (weighted n (parameter L (i+1))) g / L)
        (stdGaussian (MatE d)) :=
    (weighted_integral hd (by unfold parameter; positivity) hn).1.div_const _
  refine ⟨integrable_finsetSum _ hi,?_⟩
  unfold empirical model
  rw [integral_finsetSum _ hi,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans
    (b := ∑ _ ∈ Finset.range (nodes L), 1300*L^7/d/L) (Finset.sum_le_sum fun i h => ?_) ?_)
  · have ht : 0 < parameter L (i+1) := by unfold parameter; positivity
    rw [integral_div,(weighted_integral hd ht hn).2,← sub_div,abs_div,abs_of_pos hp]
    exact div_le_div_of_nonneg_right
      (response_error hd hL (grid_bounds hL i h).1 (grid_bounds hL i h).2) hp.le
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_range]
  have hu : (nodes L:ℝ) < L^2+1 := Nat.ceil_lt_add_one (by positivity)
  field_simp
  nlinarith only [hu,hL]

private theorem empirical_eq (n : ℕ) (L : ℝ) (g : MatE d) :
    empirical n L g = average (fun x => x^n*approx L x) g := by
  unfold empirical average approx weighted
  simp only [Finset.mul_sum,Finset.sum_div]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem empirical_error (hL : 1 ≤ L) (hn : n = 0 ∨ n = 2) (g : MatE d) :
    |π/2*average (absTest n) g - empirical n L g| ≤
      (average (fun x => x^n) g + average (fun x => x^(n+2)) g)/L := by
  rw [empirical_eq]
  unfold average
  rw [mul_left_comm (π/2),← mul_sub,Finset.mul_sum _ _ (π/2),← Finset.sum_sub_distrib,
    abs_mul,abs_of_nonneg (by positivity : 0 ≤ (d:ℝ)⁻¹),← mul_add,← Finset.sum_add_distrib,
    mul_div_assoc,Finset.sum_div]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => ?_)) (by positivity)
  generalize √2 / √(d:ℝ) * (symPart_isHermitian (toMat g)).eigenvalues i = x
  have hx : 0 ≤ x^n := by rcases hn with rfl|rfl <;> positivity
  rw [absTest,mul_left_comm (π/2),← mul_sub,abs_mul,abs_of_nonneg hx]
  refine (mul_le_mul_of_nonneg_left (approx_error hL x) hx).trans_eq ?_
  dsimp only
  rw [pow_add]
  ring

private theorem power_bound (hd : 0 < d) (hn : n = 0 ∨ n = 2) :
    expect d (T d n) + expect d (T d (n+2)) ≤ 14 := by
  have h1 : (d:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hd)
  have h2 := pow_le_one₀ (by positivity) h1 (n := 2)
  rcases hn with rfl|rfl
  · rw [T_zero hd,E2 hd]
    have he : expect d 1 = 1 := by
      change (∫ z, MvPolynomial.eval z (1 : Poly d) ∂stdGaussianOn (Idx d)) = 1
      simp [stdGaussianOn]
    linarith
  rw [E2 hd,E4 hd]
  linarith

private theorem abs_approx (hd : 0 < d) (hL : 1 ≤ L) (hn : n = 0 ∨ n = 2) :
    |π/2*absMean d n - model n L| ≤ 14/L + 2600*L^8/d := by
  obtain ⟨hi,he⟩ := grid_estimate hd hL hn
  refine (abs_sub_le _ _ _).trans (add_le_add ?_ he)
  obtain ⟨ha,ea⟩ := power_integral d n
  obtain ⟨hb,eb⟩ := power_integral d (n+2)
  rw [absMean,← integral_const_mul,← integral_sub ((abs_integral d n).const_mul _) hi,
    ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((ha.add hb).div_const L) (.of_forall fun g => ?_)).trans ?_
  · rw [Real.norm_eq_abs]
    exact empirical_error hL hn g
  simp only [Pi.add_apply,integral_div,integral_add ha hb,ea,eb]
  exact div_le_div_of_nonneg_right (power_bound hd hn) (by linarith)

theorem abs_error (hd : 0 < d) (hL : 1 ≤ L) (hn : n = 0 ∨ n = 2) :
    |absMean d n - absLimit n| ≤ 28/L + 2600*L^8/d := by
  have h : |π/2*absLimit n - model n L| ≤ 14/L := by
    have hl := (((abs_limit n).const_mul (π/2)).sub_const (model n L)).abs
    have ht : Tendsto (fun d : ℕ => 14/L + 2600*L^8/d) atTop (𝓝 (14/L)) := by
      simpa only [add_zero] using
        (tendsto_const_nhds (x := 14/L)).add (tendsto_const_div_atTop_nhds_zero_nat (2600*L^8))
    exact le_of_tendsto_of_tendsto hl ht (by
      filter_upwards [eventually_gt_atTop (0:ℕ)] with d hd using abs_approx hd hL hn)
  have he := abs_sub_le (π/2*absMean d n) (model n L) (π/2*absLimit n)
  rw [abs_sub_comm (model n L),← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ π/2)] at he
  have hp : 1 ≤ π/2 := by linarith [Real.pi_gt_three]
  have h1 := le_mul_of_one_le_left (abs_nonneg (absMean d n - absLimit n)) hp
  have hu := abs_approx hd hL hn
  simp only [div_eq_mul_inv] at h hu h1 he ⊢
  linarith only [h1,he,h,hu]

open private large_log log_eventually from roadmap.ellipsoid_clt_offset_pilot

/-- Uniform quantitative semicircle law for the first and third absolute
moments, at any requested inverse-logarithmic rate. -/
theorem abs_error_log (hn : n = 0 ∨ n = 2) (k : ℕ) :
    ∀ᶠ d : ℕ in atTop, |absMean d n - absLimit n| ≤ (log (d:ℝ)^k)⁻¹ := by
  filter_upwards [large_log 2628,log_eventually ((k+1)*9),eventually_gt_atTop (0:ℕ)]
    with d hL hp hd
  have h : 1 ≤ log (d:ℝ) := by linarith
  have hl := one_le_pow₀ h (n := k+1)
  have ht : (0:ℝ) < d := by positivity
  rw [pow_mul] at hp
  refine (abs_error hd hl hn).trans ?_
  let L := log (d:ℝ)^(k+1)
  have he : 2600*L^8/d ≤ 2600/L := by
    have h0 : 0 < L := by unfold L; positivity
    field_simp
    exact hp
  refine le_trans (add_le_add le_rfl he) ?_
  unfold L
  rw [pow_succ]
  field_simp
  linarith only [hL]

/-! ## Evaluation of the limiting constants -/

private theorem abs_limit_outer (hn : n = 0 ∨ n = 2) :
    absLimit n = ∫ x, x^n * outerF x * semicircleDensity x := by
  have hodd : Odd (n+1) := by rcases hn with rfl|rfl <;> decide
  have hh (x : ℝ) : absTest n x * semicircleDensity x =
      x^n * outerF x * semicircleDensity x - x^(n+1) * semicircleDensity x := by
    rw [absTest,outerF,pow_succ]
    rcases le_total 0 x with hx|hx
    · rw [max_eq_left (by linarith),abs_of_nonneg hx]; ring
    rw [max_eq_right (by linarith),abs_of_nonpos hx]; ring
  unfold absLimit
  simp_rw [hh]
  have h1 := integrable_mul_semicircleDensity
    (g := fun x => x^n * outerF x) (by have := continuous_outerF; fun_prop)
  rw [integral_sub h1 (integrable_mul_semicircleDensity (g := fun x => x^(n+1)) (by fun_prop)),
    ← unitSemicircleMoment,unitSemicircleMoment_odd hodd,sub_zero]

theorem absLimit_zero : absLimit 0 = 8/(3*π) := by
  rw [abs_limit_outer (Or.inl rfl)]
  simpa using integral_outerF

theorem absLimit_two : absLimit 2 = 64/(15*π) := by
  have hc := Quantitative.chebCoeff_outerF_even 0
  norm_num at hc
  have hpol (x : ℝ) : (Chebyshev.U ℝ 2).eval (x/2) = x^2-1 := by
    rw [show (2:ℤ) = 0+2 by rfl,Chebyshev.U_add_two]
    norm_num [Chebyshev.U_one,Chebyshev.U_zero]
    ring
  have he (x : ℝ) : x^2 * outerF x * semicircleDensity x =
      outerF x * (Chebyshev.U ℝ 2).eval (x/2) * semicircleDensity x +
      outerF x * semicircleDensity x := by
    rw [hpol]
    ring
  rw [abs_limit_outer (Or.inr rfl)]
  simp_rw [he]
  have h1 := integrable_mul_semicircleDensity
    (g := fun x => outerF x * (Chebyshev.U ℝ 2).eval (x/2)) (by have := continuous_outerF; fun_prop)
  rw [integral_add h1 (integrable_mul_semicircleDensity continuous_outerF),integral_outerF]
  change chebCoeff outerF 2 + _ = _
  rw [hc]
  field_simp
  ring

end EllipsoidFitting.CriticalCLT.GOE.Resolvent
