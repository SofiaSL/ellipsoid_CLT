import Ellipsoid.CLT.covariance_missed

/-! # Controlling the tail of the original ray

The integrand for a given sign vanishes unless that ray is still
decreasing. Cauchy–Schwarz bounds its mean by its second moment and
the probability of this event. Integrate in time after taking the mean.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT.CovarianceCut
open TighterWindow

variable {d : ℕ} {c R T C u δ σ : ℝ}

/-! ## Integrability of both signs at every time -/

section Moments

private lemma half_holder {p q : ℝ≥0∞} (hp : p ≠ 0)
    (he : p / 2 = q) : p.HolderTriple p q := by
  subst q
  constructor
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness)
    (ENNReal.inv_ne_top.mpr (ENNReal.div_ne_zero.mpr ⟨hp, by finiteness⟩))).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_div, ENNReal.toReal_ofNat, inv_div]
  ring

private lemma halve {n m : ℕ} (h : n = m * 2) : (n : ℝ≥0∞) / 2 = m := by
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  simp [h, ENNReal.toReal_div]

private lemma eight_half : (8 : ℝ≥0∞) / 2 = 4 := by exact_mod_cast halve (n := 8) (m := 4) rfl

local instance : (16:ℝ≥0∞).HolderTriple 16 8 :=
  half_holder (by norm_num) (by exact_mod_cast halve (n := 16) (m := 8) rfl)

local instance : (8:ℝ≥0∞).HolderTriple 8 4 := half_holder (by norm_num) eight_half

local instance : (4:ℝ≥0∞).HolderTriple 4 2 :=
  half_holder (by norm_num) (by exact_mod_cast halve (n := 4) (m := 2) rfl)

private lemma row_memLp (a : ℝ) : MemLp (Level.rowVector a) 8 (standardPointLaw d) := by
  have hr : MemLp radiusSq 8 (standardPointLaw d) := by
    refine memLp_finsetSum Finset.univ (f := fun i (g : Fin d → ℝ) => g i^2) fun i _ => ?_
    have hu : MemLp (fun g : Fin d → ℝ => g i) 16 (standardPointLaw d) :=
      (IsGaussian.memLp_id (gaussianReal 0 1) 16 (by finiteness)).comp_measurePreserving
        (measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) i)
    simp only [sq]
    exact hu.fun_mul hu
  have hs : MemLp (fun g => radiusSq g ^ 2) 4 (standardPointLaw d) := by
    simp only [sq]
    exact hr.fun_mul hr
  refine (memLp_norm_rpow_iff (Level.continuous_rowVector a).aestronglyMeasurable
    (q := 2) (by norm_num) (by finiteness)).mp ?_
  rw [eight_half, ENNReal.toReal_ofNat]
  simp only [Real.rpow_ofNat, Level.rowVector, norm_sq_ofMat, Level.row_sq, div_eq_mul_inv]
  exact ((hs.sub ((hr.mono_exponent (by norm_num : (4:ℝ≥0∞) ≤ 8)).const_mul _)).add
    (memLp_const _)).mul_const _

private lemma energy_fourth (K : SectionCone (MatE d)) {f : Joint d → MatE d}
    (hf : MemLp f 8 (jointLaw d)) :
    MemLp (fun p => K.energy (f p)) 4 (jointLaw d) := by
  have hi : MemLp (fun p => ‖f p‖ * ‖f p‖) 4 (jointLaw d) := hf.norm.fun_mul hf.norm
  refine hi.mono (K.continuous_energy.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (.of_forall fun p => ?_)
  rw [Real.norm_of_nonneg (K.energy_nonneg _), ← sq, Real.norm_of_nonneg (sq_nonneg _)]
  exact K.energy_le _

private lemma speed_fourth (a : ℝ) (K : SectionCone (MatE d)) (σ t : ℝ) :
    MemLp (fun p : Joint d =>
      Level.rise a K p.1 σ (p.2.1 - (σ*t) • Level.rowVector a p.1)) 4 (jointLaw d) := by
  have hr := (row_memLp (d := d) a).comp_fst (probes d)
  have hx : MemLp (fun p : Joint d => p.2.1) 8 (jointLaw d) :=
    ((IsGaussian.memLp_id _ _ (by finiteness)).comp_fst _).comp_snd _
  have hu := hx.sub (hr.const_smul (σ*t))
  have hi : MemLp (fun p : Joint d => |σ| * (‖Level.rowVector a p.1‖ *
      ‖p.2.1 - (σ*t) • Level.rowVector a p.1‖)) 4 (jointLaw d) :=
    (hr.norm.fun_mul hu.norm).const_mul _
  have hm := Level.continuous_rowVector (d := d) a
  have hk := K.continuous_proj
  refine hi.mono (by unfold Level.rise; fun_prop) (.of_forall fun p => ?_)
  rw [Level.rise, Real.norm_of_nonneg (le_max_right _ _), Real.norm_of_nonneg (by positivity)]
  refine max_le ((le_abs_self _).trans ?_) (by positivity)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (K.proj_norm_le _) (norm_nonneg _))) (abs_nonneg _)

theorem rayDifference_lp (hc : c ∈ Icc (0:ℝ) 1) (a : ℝ) (K M : SectionCone (MatE d))
    (σ t : ℝ) : MemLp (fun p => rayDifference c a K M p σ t) 2 (jointLaw d) := by
  have hh : MemLp (fun p : Joint d => mix c p.2) 8 (jointLaw d) :=
    ((IsGaussian.memLp_id _ _ (by finiteness)).comp_measurePreserving
      (mix_preserving hc)).comp_snd _
  have hr := (row_memLp (d := d) a).comp_fst (probes d)
  exact (speed_fourth a K σ t).fun_mul ((energy_fourth M hh).sub
    (energy_fourth M (hh.sub (hr.const_smul (σ*c*t)))))

end Moments

/-! ## Probability of an active ray -/

open private restricted_mean from Ellipsoid.CLT.covariance_missed
open private first_preserving from Ellipsoid.CLT.covariance_cut

/-- The speed in the indicated direction is still positive at time t. -/
def activeRay (a : ℝ) (K : SectionCone (MatE d)) (σ t : ℝ) : Set (Joint d) :=
  {p | 0 < Level.rise a K p.1 σ (p.2.1 - (σ*t) • Level.rowVector a p.1)}

lemma activeRay_meas (a : ℝ) (K : SectionCone (MatE d)) (σ t : ℝ) :
    MeasurableSet (activeRay a K σ t) := by
  have hm := Level.continuous_rowVector (d := d) a
  have hk := K.continuous_proj
  unfold activeRay Level.rise
  exact measurableSet_lt measurable_const (by fun_prop)

lemma activeRay_le (a : ℝ) (K : SectionCone (MatE d)) (t : ℝ) (hs : σ = 1 ∨ σ = -1) :
    (jointLaw d).real (activeRay a K σ t) ≤ Level.escapeProbability a K t := by
  have hp := (MeasurePreserving.id (standardPointLaw d)).prod (first_preserving (d := d))
  rw [Level.escapeProbability, ← hp.measureReal_preimage
    (Level.boundary_measurable a K t).nullMeasurableSet]
  refine measureReal_mono fun p h => ?_
  change K.escapes t p.2.1 (Level.rowVector a p.1)
  rcases hs with rfl | rfl
  · exact Or.inl (by simpa [activeRay, Level.rise] using h)
  exact Or.inr (by simpa [activeRay, Level.rise] using h)

/-- Cauchy–Schwarz on the support of the speed.
Paper: Companion Lemma 8.2. -/
theorem rayDifference_mean_le (hc : c ∈ Icc (0:ℝ) 1) (a : ℝ) (K M : SectionCone (MatE d))
    (σ t : ℝ) {B : ℝ} (hb : 0 ≤ B)
    (hv : (∫ p, rayDifference c a K M p σ t ^ 2 ∂jointLaw d) ≤ B^2) :
    |∫ p, rayDifference c a K M p σ t ∂jointLaw d| ≤
      B * Real.sqrt ((jointLaw d).real (activeRay a K σ t)) := by
  have hi := rayDifference_lp hc a K M σ t
  have hu : MemLp (fun p => |rayDifference c a K M p σ t|) 2 (jointLaw d) := hi.abs
  rw [← Real.sqrt_sq hb]
  refine restricted_mean (activeRay_meas a K σ t) hu (fun _ => abs_nonneg _)
    (by simpa only [sq_abs] using hv) (fun _ => le_rfl) ?_
  intro p hp
  have hz := le_of_not_gt (show ¬ 0 < Level.rise a K p.1 σ
    (p.2.1 - (σ*t) • Level.rowVector a p.1) from hp)
  rw [rayDifference, le_antisymm hz (le_max_right _ _), zero_mul]

/-! ## Integrate after taking the expectation -/

open private rayLaw along velocity moving static moving_integrable static_integrable
  mix_along velocity_sum old from Ellipsoid.CLT.covariance_ray

private lemma sign_integrable (hc : c ∈ Icc (0:ℝ) 1) (a : ℝ) (K M : SectionCone (MatE d))
    (hT : 0 ≤ T) (hs : σ = 1 ∨ σ = -1) :
    Integrable (fun p : Joint d × ℝ => rayDifference c a K M p.1 σ p.2) (rayLaw d T) := by
  have hv : Integrable (fun p => velocity a K σ p * old c M p.1.2) (rayLaw d T) := by
    have hr := Level.continuous_rowVector (d := d) a
    have hk := K.continuous_proj
    have hm := M.continuous_energy
    refine (static_integrable hc a K M hT).mono (by
      unfold velocity Level.rise along old mix
      fun_prop) (.of_forall fun p => ?_)
    have hn (s) : 0 ≤ velocity a K s p := le_max_right _ _
    rw [static, ← velocity_sum a K p, norm_mul, norm_mul, Real.norm_of_nonneg (hn σ),
      Real.norm_of_nonneg (add_nonneg (hn 1) (hn (-1)))]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rcases hs with rfl | rfl
    · exact le_add_of_nonneg_right (hn _)
    exact le_add_of_nonneg_left (hn _)
  refine (hv.sub' (moving_integrable hc a K M hT hs)).congr (.of_forall fun p => ?_)
  simp only [moving, old, mix_along]
  simp only [velocity, along, rayDifference]
  ring

def rayMean (c a : ℝ) (K M : SectionCone (MatE d)) (σ t : ℝ) :=
  ∫ p, rayDifference c a K M p σ t ∂jointLaw d

lemma rayMean_integrable (hc : c ∈ Icc (0:ℝ) 1) (a : ℝ) (K M : SectionCone (MatE d))
    (hT : 0 ≤ T) (hs : σ = 1 ∨ σ = -1) :
    IntegrableOn (rayMean c a K M σ) (Ioc 0 T) :=
  (sign_integrable hc a K M hT hs).integral_prod_right

private lemma originalPair_time (hc : c ∈ Icc (0:ℝ) 1) (a : ℝ) (K M : SectionCone (MatE d))
    (hT : 0 ≤ T) :
    originalPair c a T K M =
      2 * ∫ t in Ioc 0 T, rayMean c a K M 1 t + rayMean c a K M (-1) t := by
  have hi := (sign_integrable hc a K M hT (.inl (rfl : (1:ℝ) = 1))).fun_add
    (sign_integrable hc a K M hT (.inr (rfl : (-1:ℝ) = -1)))
  have he := (integral_prod _ hi).symm.trans (integral_prod_symm _ hi)
  unfold originalPair
  rw [he]
  congr 1
  refine integral_congr_ae (.of_forall fun t => ?_)
  exact integral_add ((rayDifference_lp hc a K M 1 t).integrable one_le_two)
    ((rayDifference_lp hc a K M (-1) t).integrable one_le_two)

/-- Bound the truncation error by the two absolute means on the
removed time interval.
Paper: Companion Lemma 8.2. -/
theorem originalPair_tail_means (hc : c ∈ Icc (0:ℝ) 1) (a : ℝ)
    (K M : SectionCone (MatE d)) (hR : 0 ≤ R) (hRT : R ≤ T) :
    |originalPair c a T K M - originalPair c a R K M| ≤
      ∫ t in Ioc R T, 2 * (|rayMean c a K M 1 t| + |rayMean c a K M (-1) t|) := by
  have hT := hR.trans hRT
  have hp := rayMean_integrable hc a K M hT (.inl (rfl : (1:ℝ) = 1))
  have hn := rayMean_integrable hc a K M hT (.inr (rfl : (-1:ℝ) = -1))
  have hi : IntegrableOn (fun t => rayMean c a K M 1 t + rayMean c a K M (-1) t) (Ioc 0 T) :=
    hp.fun_add hn
  have hs : Ioc R T ⊆ Ioc 0 T := Ioc_subset_Ioc hR le_rfl
  have hu := setIntegral_union (Ioc_disjoint_Ioc_of_le (le_refl R)) measurableSet_Ioc
    (hi.mono_set (Ioc_subset_Ioc le_rfl hRT)) (hi.mono_set hs)
  rw [Ioc_union_Ioc_eq_Ioc hR hRT] at hu
  rw [originalPair_time hc a K M hT, originalPair_time hc a K M hR, hu, ← mul_sub,
    add_sub_cancel_left, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((hp.mono_set hs).abs.fun_add (hn.mono_set hs).abs)
    (.of_forall fun t => ?_)
  rw [Real.norm_eq_abs]
  exact abs_add_le _ _

/-- A second moment envelope and a tail bound for each active sign
control the original-ray term after truncation.
Paper: Companion Lemma 8.2. -/
theorem originalPair_tail_of_active (hc : c ∈ Icc (0:ℝ) 1) (a : ℝ)
    (K M : SectionCone (MatE d)) (hR : 0 ≤ R) (hRT : R ≤ T) (hC : 0 ≤ C)
    (hv : ∀ t ∈ Ioc R T, ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      (∫ p, rayDifference c a K M p σ t ^ 2 ∂jointLaw d) ≤ (C*(1+t^2))^2)
    (ha : ∀ t ∈ Ioc R T, ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      (jointLaw d).real (activeRay a K σ t) ≤ Real.exp (-u*t) + δ^2) :
    |originalPair c a T K M - originalPair c a R K M| ≤
      ∫ t in Ioc R T, 4*C*(1+t^2)*Real.sqrt (Real.exp (-u*t) + δ^2) := by
  refine (originalPair_tail_means hc a K M hR hRT).trans ?_
  have hm : Continuous (fun t : ℝ => 4*C*(1+t^2)*Real.sqrt (Real.exp (-u*t)+δ^2)) := by fun_prop
  refine integral_mono_of_nonneg (.of_forall fun t => by positivity)
    (hm.integrableOn_Icc.mono_set Ioc_subset_Icc_self) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have he (σ : ℝ) (hs : σ = 1 ∨ σ = -1) :
      |rayMean c a K M σ t| ≤ C*(1+t^2)*Real.sqrt (Real.exp (-u*t) + δ^2) :=
    (rayDifference_mean_le hc a K M σ t (by positivity) (hv t ht σ hs)).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (ha t ht σ hs)) (by positivity))
  exact (mul_le_mul_of_nonneg_left (add_le_add (he 1 (.inl rfl)) (he (-1) (.inr rfl)))
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

/-- The two signs can both use the escape estimate already established
for the one-cut argument.
Paper: Companion Lemma 8.2. -/
theorem originalPair_tail (hc : c ∈ Icc (0:ℝ) 1) (a : ℝ)
    (K M : SectionCone (MatE d)) (hR : 0 ≤ R) (hRT : R ≤ T) (hC : 0 ≤ C)
    (hv : ∀ t ∈ Ioc R T, ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      (∫ p, rayDifference c a K M p σ t ^ 2 ∂jointLaw d) ≤ (C*(1+t^2))^2)
    (ha : ∀ t ∈ Ioc R T,
      Level.escapeProbability a K t ≤ Real.exp (-u*t) + δ^2) :
    |originalPair c a T K M - originalPair c a R K M| ≤
      ∫ t in Ioc R T, 4*C*(1+t^2)*Real.sqrt (Real.exp (-u*t) + δ^2) :=
  originalPair_tail_of_active hc a K M hR hRT hC hv fun t ht _ hs =>
    (activeRay_le a K t hs).trans (ha t ht)

/-! ## An explicit bound for the remaining integral -/

/-- Integral of (1+t²) exp(−vt) from R to infinity for v positive. -/
def exponentialTail (v R : ℝ) :=
  ((1+R^2)/v + 2*R/v^2 + 2/v^3) * Real.exp (-v*R)

private lemma tail_primitive (δ : ℝ) {v : ℝ} (hv : 0 < v) (t : ℝ) :
    HasDerivAt (fun s => |δ| * (s + s^3/3) - exponentialTail v s)
      ((1+t^2)*(Real.exp (-v*t)+|δ|)) t := by
  have ht := hasDerivAt_id' t
  have hp := (((((ht.pow 2).const_add 1).div_const v).add
    ((ht.const_mul 2).div_const (v^2))).add_const (2/v^3)).mul ((ht.const_mul (-v)).exp)
  have hq := (ht.add ((ht.pow 3).div_const 3)).const_mul |δ|
  convert hq.sub hp using 1
  · rfl
  simp only [Nat.cast_ofNat, Nat.reduceSub, Pi.add_apply, Pi.pow_apply, pow_one]
  field_simp
  ring

/-- The exponential part is controlled uniformly in T, while the
residual δ contributes at most a cubic in the upper cutoff.
Paper: Companion Lemma 8.2. -/
theorem rayTail_integral_le (δ : ℝ) (hR : 0 ≤ R) (hRT : R ≤ T) (hC : 0 ≤ C) (hu : 0 < u) :
    (∫ t in Ioc R T, 4*C*(1+t^2)*Real.sqrt (Real.exp (-u*t) + δ^2)) ≤
      4*C*(exponentialTail (u/2) R + |δ| * (T + T^3/3)) := by
  have hv : 0 < u/2 := by positivity
  let f := fun t : ℝ => (1+t^2)*(Real.exp (-(u/2)*t) + |δ|)
  have hf : Continuous f := by unfold f; fun_prop
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => tail_primitive δ hv t) (hf.intervalIntegrable R T)
  rw [intervalIntegral.integral_of_le hRT] at he
  have hT := hR.trans hRT
  refine le_trans (b := ∫ t in Ioc R T, 4*C * f t) ?_ ?_
  · refine integral_mono_of_nonneg (.of_forall fun _ => by positivity)
      ((hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self).const_mul _) ?_
    refine .of_forall fun t => ?_
    dsimp only [f]
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩) (by positivity)
    have hw : Real.exp (-(u/2)*t)^2 = Real.exp (-u*t) := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    nlinarith only [hw, sq_abs δ, mul_nonneg (Real.exp_pos (-(u/2)*t)).le (abs_nonneg δ)]
  rw [integral_const_mul, he]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hn : 0 ≤ exponentialTail (u/2) T := by unfold exponentialTail; positivity
  linarith only [hn, show 0 ≤ |δ| * (R + R^3/3) by positivity]

end EllipsoidFitting.CriticalCLT.CovarianceCut
