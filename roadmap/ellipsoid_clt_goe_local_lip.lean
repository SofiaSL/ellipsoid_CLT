import roadmap.ellipsoid_clt_goe_contraction
import roadmap.ellipsoid_clt_offset_net

/-!
# Gaussian concentration with a local Lipschitz bound

A scalar statistic of polynomial growth admits a Lipschitz extension
from the bounded spectral region. Its expectation changes by a negligible
amount, using only an eighth Gaussian moment.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Matrix WithLp Finset
open scoped RealInnerProductSpace Matrix.Norms.L2Operator Topology NNReal
namespace EllipsoidFitting.CriticalCLT.GOE.Mixed
open TighterWindow Resolvent
open private Offset.large_log from roadmap.ellipsoid_clt_offset_pilot
open private Offset.large_sqrt from roadmap.ellipsoid_clt_offset_net
variable {d : ℕ}

def Good (d : ℕ) := {g : MatE d | ‖Spectral.probeMatrix g‖ ≤ 2}

theorem good_meas (d : ℕ) : MeasurableSet (Good d) :=
  measurableSet_le Spectral.probe_continuous.norm.measurable measurable_const

theorem good_tail (hd : 0 < d) :
    (stdGaussian (MatE d)).real (Good d)ᶜ ≤ 6*Real.exp (-((d:ℝ)/12500)) :=
  Spectral.probe_tail hd

theorem zero_good (d : ℕ) : (0 : MatE d) ∈ Good d := by
  simp [Good,Spectral.probeMatrix,Spectral.rawGOE,symPart]

private theorem eighth_scalar (g : MatE d) :
    ‖g‖^8 ≤ (d:ℝ)^6 * ∑ i, g i^8 := by
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg univ
    (f := fun i => g i ^ 2) (by norm_num : (1:ℝ) ≤ 4) (fun i _ => sq_nonneg _)
  rw [show (8:ℕ) = 2*4 by decide, pow_mul,EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs,sq_abs]
  norm_num [Fintype.card_prod,Real.rpow_ofNat] at h
  convert h using 1 ; ring_nf

private lemma coordinate_eighth (i : Fin d × Fin d) :
    (∫ g : MatE d, g i ^ 8 ∂stdGaussian (MatE d)) = 105 ∧
      Integrable (fun g : MatE d => g i^8) (stdGaussian (MatE d)) := by
  have hp : MeasurePreserving (fun x : MatE d => x i) (stdGaussian (MatE d)) (gaussianReal 0 1) := by
    refine ⟨(PiLp.continuous_apply _ _ _).measurable,?_⟩
    rw [← map_pi_eq_stdGaussian,Measure.map_map (PiLp.continuous_apply 2 (fun _ : Fin d × Fin d => ℝ) i).measurable (show Measurable (WithLp.toLp 2 : (Fin d × Fin d → ℝ) → MatE d) by fun_prop)]
    exact (measurePreserving_eval (fun _ => gaussianReal 0 1) i).map_eq
  have hi := Graph.gaussian_pow_integrable 1 8
  refine ⟨?_,hp.integrable_comp_of_integrable hi⟩
  have he : (∫ g : MatE d, g i^8 ∂stdGaussian (MatE d)) =
      ∫ t, t^8 ∂gaussianReal 0 1 := by
    rw [← hp.map_eq, integral_map hp.measurable.aemeasurable (by fun_prop)]
  rw [he,integral_gaussian_pow_add_two 1 6,integral_gaussian_pow_add_two 1 4,integral_gaussian_pow_add_two 1 2,
    integral_gaussian_pow_add_two 1 0]
  norm_num

theorem eighth_moment (d : ℕ) :
    (∫ g : MatE d, ‖g‖^8 ∂stdGaussian (MatE d)) ≤ 105*(d:ℝ)^8 := by
  have hi (i : Fin d × Fin d) := (coordinate_eighth i).2
  have h := (IsGaussian.memLp_id (stdGaussian (MatE d)) 8 (by norm_num)).integrable_norm_pow
    (p := 8) (by norm_num)
  apply (integral_mono h ((integrable_finsetSum univ (fun i _ => hi i)).const_mul ((d:ℝ)^6))
    eighth_scalar).trans
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => hi i)]
  simp only [fun i => (coordinate_eighth i).1, sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_mul]
  exact le_of_eq (by ring)

private theorem growth_int {f : MatE d → ℝ} {C : ℝ} (hc : Continuous f)
    (hb : ∀ g, |f g| ≤ C*(1+‖g‖^4)) : Integrable f (stdGaussian (MatE d)) := by
  have h := (IsGaussian.memLp_id (stdGaussian (MatE d)) 4 (by norm_num)).integrable_norm_pow
    (p := 4) (by norm_num)
  exact (((integrable_const (1:ℝ)).add h).const_mul C).mono' hc.aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hb x)

private theorem distant_mean {f F : MatE d → ℝ} {C : ℝ} (hd : 0 < d)
    (hf : Integrable f (stdGaussian (MatE d))) (hF : Integrable F (stdGaussian (MatE d)))
    (h : ∀ g, |f g - F g| ≤ C*(1+‖g‖^4)) (he : EqOn f F (Good d)) :
    |(∫g, f g ∂stdGaussian (MatE d)) - (∫g, F g ∂stdGaussian (MatE d))| ≤
      (d:ℝ)^10*(6*exp (-((d:ℝ)/12500))) + C^2/(d:ℝ)^10*(1+105*(d:ℝ)^8) := by
  let D := (d:ℝ)^10
  have hD : 0 < D := by unfold D; positivity
  have hi := (IsGaussian.memLp_id (stdGaussian (MatE d)) 8 (by norm_num)).integrable_norm_pow
    (p := 8) (by norm_num)
  have hj := ((integrable_const (1:ℝ)).fun_add hi).const_mul (C^2/D)
  have hk := (integrable_const (μ := stdGaussian (MatE d)) D).indicator (good_meas d).compl
  rw [← integral_sub hf hF,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hk.fun_add hj) (Eventually.of_forall fun g => ?_)).trans ?_
  · change ‖f g-F g‖ ≤ (Good d)ᶜ.indicator (fun _ => D) g + C^2/D*(1+‖g‖^8)
    by_cases hg : g ∈ Good d
    · rw [he hg,sub_self,norm_zero,Set.indicator_of_notMem (notMem_compl_iff.mpr hg)]
      positivity
    rw [Set.indicator_of_mem (mem_compl hg),Real.norm_eq_abs]
    refine (h g).trans ?_
    field_simp
    nlinarith [sq_nonneg (D-C),sq_nonneg (D-C*‖g‖^4),sq_nonneg C,sq_nonneg (C*‖g‖^4)]
  · rw [integral_add hk hj,integral_indicator (good_meas d).compl,setIntegral_const,
      smul_eq_mul,mul_comm _ D,integral_const_mul,integral_add (integrable_const _) hi,
      integral_const,probReal_univ,one_smul]
    exact add_le_add (mul_le_mul_of_nonneg_left (good_tail hd) hD.le)
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (eighth_moment d)) (by positivity))

private theorem small_error {C : ℝ} (hC : 1 ≤ C) (k : ℕ) :
    ∀ᶠ d : ℕ in atTop,
      (d:ℝ)^10*(6*exp (-((d:ℝ)/12500))) + (3*C)^2/(d:ℝ)^10*(1+105*(d:ℝ)^8)
        + C/d*√d ≤ (log (d:ℝ)^k)⁻¹ := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((11:ℕ):ℝ)
    ((12500:ℝ)⁻¹) (by norm_num)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have he : Tendsto (fun d : ℕ => (d:ℝ)^11 * exp (-((d:ℝ)/12500))) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.rpow_natCast, div_eq_mul_inv, mul_comm] using h
  filter_upwards [Offset.large_log (C+6+106*(3*C)^2), Offset.large_sqrt (k+1),
    eventually_gt_atTop (0:ℕ),he.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))]
    with d hL hp hd hx
  have hD : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hD' : 0 < (d:ℝ) := by positivity
  have hL' : 0 < log d := by nlinarith
  have hC' : 0 < C := by linarith
  have hu : √d ≤ d := by rw [Real.sqrt_le_iff]; exact ⟨hD'.le, by nlinarith⟩
  have hv : (1:ℝ) ≤ (d:ℝ)^8 := one_le_pow₀ hD
  have hw : (d:ℝ)^8 ≤ (d:ℝ)^9 := pow_le_pow_right₀ hD (by decide)
  calc
    _ ≤ 6/(d:ℝ) + 106*(3*C)^2/d + C/d*√d := by
      apply add_le_add_left
      apply add_le_add
      · rw [le_div_iff₀ hD']
        change (d:ℝ)^11 * exp (-((d:ℝ)/12500)) < 1 at hx
        linarith only [hx]
      · field_simp
        linarith only [hv,hw]
    _ ≤ (C+6+106*(3*C)^2)/√d := by
      rw [show C/d*√d = C/√d by field_simp; rw [Real.sq_sqrt hD'.le],add_div,add_div]
      linarith only [div_le_div_of_nonneg_left (show (0:ℝ) ≤ 6 by norm_num)
        (Real.sqrt_pos.mpr hD') hu,div_le_div_of_nonneg_left
        (show 0 ≤ 106*(3*C)^2 by positivity) (Real.sqrt_pos.mpr hD') hu]
    _ ≤ _ := by
      rw [div_le_iff₀ (by positivity),inv_mul_eq_div,le_div_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_right hL (by positivity : 0 ≤ log (d:ℝ)^k)).trans
        (by rwa [← pow_succ'])

private theorem extension_tail {F : MatE d → ℝ} {K : ℝ≥0} (hK : 0 < (K:ℝ))
    (hF : LipschitzWith K F) :
    (stdGaussian (MatE d)).real {g | K*√d < |F g - ∫ y, F y ∂stdGaussian (MatE d)|} ≤
      2*exp (-((d:ℝ)/12500)) := by
  have hf : LipschitzWith 1 (fun g => F g / (K:ℝ)) := by
    refine LipschitzWith.of_dist_le_mul fun g h => ?_
    rw [Real.dist_eq,← sub_div,abs_div,abs_of_pos hK,div_le_iff₀ hK,
      NNReal.coe_one,one_mul,mul_comm,← Real.dist_eq]
    exact hF.dist_le_mul _ _
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),ofReal_measureReal]
  refine (measure_mono ?_).trans ((concentration_matE hf (sqrt_nonneg (d:ℝ))).trans
    (ENNReal.ofReal_le_ofReal ?_))
  · intro g hg
    simp only [mem_ofPred_eq,integral_div,← sub_div,abs_div,abs_of_pos hK,le_div_iff₀ hK]
    rw [mul_comm]
    exact le_of_lt hg
  · rw [Real.sq_sqrt (by positivity),one_pow,mul_one]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [Real.exp_le_exp,neg_le_neg_iff,div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left pi_sq_lt_ten.le (Nat.cast_nonneg (α:=ℝ) d)]

theorem local_tail {C : ℝ} (hC : 1 ≤ C) (k : ℕ) :
    ∀ᶠ d : ℕ in atTop, ∀ f : MatE d → ℝ, Continuous f →
      (∀ g, |f g| ≤ C*(1+‖g‖^4)) →
      (∀ g ∈ Good d, ∀ h ∈ Good d, |f g-f h| ≤ C/d*‖g-h‖) →
      Integrable f (stdGaussian (MatE d)) ∧
      (stdGaussian (MatE d)).real
        {g | (log (d:ℝ)^k)⁻¹ < |f g - ∫ y, f y ∂stdGaussian (MatE d)|} ≤
      8*exp (-((d:ℝ)/12500)) := by
  filter_upwards [small_error hC k,eventually_gt_atTop (0:ℕ)] with d he hd
  intro f hc hb hl
  have hD : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hC' : 0 < C := by linarith
  have hf := growth_int hc hb
  let K : ℝ≥0 := ⟨C/d,by positivity⟩
  have hl' : LipschitzOnWith K f (Good d) := by
    refine LipschitzOnWith.of_dist_le_mul fun g hg h hh => ?_
    rw [Real.dist_eq,dist_eq_norm]
    exact hl g hg h hh
  obtain ⟨F,hF,hq⟩ := hl'.extend_real
  have hB (g : MatE d) : |F g| ≤ 2*C*(1+‖g‖^4) := by
    have hz : |F 0| ≤ C := by rw [← hq (zero_good d)]; simpa using hb 0
    have H := hF.dist_le_mul g 0
    rw [Real.dist_eq,dist_eq_norm,sub_zero] at H
    have h1 : (K:ℝ) ≤ C := div_le_self hC'.le hD
    have h2 : ‖g‖ ≤ 1+‖g‖^4 := by
      rcases le_total ‖g‖ 1 with h|h
      · linarith [show 0 ≤ ‖g‖^4 by positivity]
      · linarith [show ‖g‖^1 ≤ ‖g‖^4 by exact pow_le_pow_right₀ h (by decide)]
    have h3 := H.trans (mul_le_mul h1 h2 (norm_nonneg _) hC'.le)
    linarith only [(abs_sub_abs_le_abs_sub (F g) (F 0)),h3,hz,
      show 0 ≤ C*‖g‖^4 by positivity]
  have hh := distant_mean (C:=3*C) hd hf (growth_int hF.continuous hB)
    (fun g => (abs_sub _ _).trans (by linarith only [hb g,hB g])) hq
  have ht := extension_tail (K:=K) (show 0 < C/(d:ℝ) by positivity) hF
  refine ⟨hf,(measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add (good_tail hd) ht).trans_eq (by ring)))⟩
  intro g hg
  by_cases h : g ∈ Good d
  · right
    rw [mem_ofPred_eq, hq h] at hg
    rw [mem_ofPred_eq]
    change C/d*√d < _
    rw [abs_sub_comm] at hh
    linarith only [hg,he,hh,abs_sub_le (F g)
      (∫ y, F y ∂stdGaussian (MatE d)) (∫ y, f y ∂stdGaussian (MatE d))]
  · exact Or.inl h

end EllipsoidFitting.CriticalCLT.GOE.Mixed
