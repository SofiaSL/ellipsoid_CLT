import Ellipsoid.CLT.covariance_ray
import Ellipsoid.CLT.covariance_statistics
import Ellipsoid.CLT.level_boundary
import Ellipsoid.CLT.goe_local_lip

/-! # Missed rays in the mixed covariance

Two applications of Cauchy–Schwarz bound the error by the square root of
the escape probability times the fourth moments of the two energies.
The Gaussian eighth moment gives a bound uniform in both cones.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT.CovarianceCut
open TighterWindow

/-! ## Fourth moments on the exceptional set -/

section Moments

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private lemma cs_nonneg {U V : Ω → ℝ} (hu : MemLp U 2 μ) (hv : MemLp V 2 μ)
    (hp : ∀ x, 0 ≤ U x) (hq : ∀ x, 0 ≤ V x) :
    (∫ x, U x * V x ∂μ) ≤
      Real.sqrt (∫ x, U x ^ 2 ∂μ) * Real.sqrt (∫ x, V x ^ 2 ∂μ) := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all _ hp) (ae_of_all _ hq) (by simpa using hu) (by simpa using hv)
  simpa only [Real.rpow_ofNat, Real.sqrt_eq_rpow] using h

private lemma cs_fourth {F G : Ω → ℝ} {B : ℝ} (hb : 0 ≤ B)
    (hf : Measurable F) (hg : Measurable G)
    (hF : Integrable (fun x => F x ^ 4) μ) (hG : Integrable (fun x => G x ^ 4) μ)
    (h₁ : (∫ x, F x ^ 4 ∂μ) ≤ B) (h₂ : (∫ x, G x ^ 4 ∂μ) ≤ B) :
    MemLp (fun x => F x * G x) 2 μ ∧ (∫ x, (F x * G x)^2 ∂μ) ≤ B := by
  have hs {f : Ω → ℝ} (hm : Measurable f) (hi : Integrable (fun x => f x^4) μ) :
      MemLp (fun x => f x^2) 2 μ := by
    refine (memLp_two_iff_integrable_sq (hm.pow_const 2).aestronglyMeasurable).mpr ?_
    simpa only [← pow_mul, show 2*2 = (4:ℕ) by decide] using hi
  have hu := hs hf hF
  have hv := hs hg hG
  constructor
  · refine (memLp_two_iff_integrable_sq (hf.mul hg).aestronglyMeasurable).mpr ?_
    simp only [Pi.mul_apply, mul_pow]
    exact hu.integrable_mul hv
  simp only [mul_pow]
  refine (cs_nonneg hu hv (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)).trans ?_
  simp only [← pow_mul, show 2*2 = (4:ℕ) by decide]
  exact (mul_le_mul (Real.sqrt_le_sqrt h₁) (Real.sqrt_le_sqrt h₂) (by positivity)
    (by positivity)).trans_eq (Real.mul_self_sqrt hb)

private lemma restricted_mean [IsProbabilityMeasure μ] {f W : Ω → ℝ} {S : Set Ω} {B : ℝ}
    (hs : MeasurableSet S) (hw : MemLp W 2 μ) (hn : ∀ x, 0 ≤ W x)
    (hb : (∫ x, W x ^ 2 ∂μ) ≤ B) (hf : ∀ x, |f x| ≤ W x)
    (hz : ∀ x ∉ S, f x = 0) :
    |∫ x, f x ∂μ| ≤ Real.sqrt B * Real.sqrt (μ.real S) := by
  let χ := S.indicator (fun _ => (1:ℝ))
  have hχ : MemLp χ 2 μ := (memLp_const _).indicator hs.nullMeasurableSet
  have he : (∫ x, χ x ^ 2 ∂μ) = μ.real S := by
    rw [← integral_indicator_one hs]
    refine integral_congr_ae (.of_forall fun x => ?_)
    by_cases hx : x ∈ S <;> simp [χ,hx]
  have h := cs_nonneg hw hχ hn (fun _ => indicator_nonneg (fun _ _ => zero_le_one) _)
  rw [he] at h
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hw.integrable_mul hχ) (.of_forall fun x => ?_)).trans
    (h.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hb) (Real.sqrt_nonneg _)))
  by_cases hx : x ∈ S
  · simpa only [Pi.mul_apply, χ, indicator_of_mem hx, mul_one, Real.norm_eq_abs] using hf x
  simp only [Pi.mul_apply, χ, indicator_of_notMem hx, mul_zero, hz x hx, norm_zero, le_refl]

end Moments

/-! ## Gaussian control of missed rays -/

variable {d : ℕ} {c T : ℝ}

open private first_preserving from Ellipsoid.CLT.covariance_cut

private def major (u : MatE d) := max (‖u‖^2) ((d:ℝ)^2)

private lemma major_meas : Measurable (@major d) := by unfold major; fun_prop

private lemma major_moment {U : Joint d → MatE d}
    (hu : MeasurePreserving U (jointLaw d) (stdGaussian (MatE d))) :
    Integrable (fun x => major (U x) ^ 4) (jointLaw d) ∧
    (∫ x, major (U x) ^ 4 ∂jointLaw d) ≤ 106 * (d:ℝ)^8 := by
  have hi : Integrable (fun x : MatE d => ‖x‖^8) (stdGaussian (MatE d)) :=
    (IsGaussian.memLp_id (stdGaussian (MatE d)) 8 (by norm_num)).integrable_norm_pow
      (p := 8) (by norm_num)
  have hh (x : MatE d) : major x ^ 4 ≤ ‖x‖^8 + (d:ℝ)^8 := by
    rcases le_total (‖x‖^2) ((d:ℝ)^2) with h | h
    · rw [major, max_eq_right h, ← pow_mul]
      exact le_add_of_nonneg_left (by positivity)
    rw [major, max_eq_left h, ← pow_mul]
    exact le_add_of_nonneg_right (by positivity)
  have hk := hi.fun_add (integrable_const ((d:ℝ)^8))
  have hm : Integrable (fun x => major x ^ 4) (stdGaussian (MatE d)) :=
    hk.mono_nonneg (major_meas.pow_const 4).aestronglyMeasurable
      (.of_forall fun _ => by positivity) (.of_forall hh)
  refine ⟨hu.integrable_comp_of_integrable hm, ?_⟩
  have he : (∫ x, major (U x)^4 ∂jointLaw d) = ∫ u, major u ^ 4 ∂stdGaussian (MatE d) := by
    rw [← hu.map_eq, integral_map hu.measurable.aemeasurable
      (major_meas.pow_const 4).aestronglyMeasurable]
  rw [he]
  refine (integral_mono hm hk hh).trans ?_
  rw [integral_add hi (integrable_const _), integral_const, probReal_univ, one_smul]
  linarith only [GOE.Mixed.eighth_moment d]

private lemma missed_bound (c a : ℝ) (K M : SectionCone (MatE d)) (hT : 0 ≤ T)
    (p : Joint d) :
    |(leftLoss a K p - 2 * K.drop T p.2.1 (Level.rowVector a p.1)) *
      (M.energy (mix c p.2) - M.dimension)| ≤ major p.2.1 * major (mix c p.2) := by
  rw [abs_mul]
  refine mul_le_mul ?_ ?_ (abs_nonneg _) (le_max_of_le_left (sq_nonneg _))
  · rw [leftLoss, abs_of_nonneg (sub_nonneg.mpr (K.drop_le_full hT _ _))]
    refine le_max_of_le_left ?_
    exact (sub_le_self _ (mul_nonneg (by norm_num) (K.drop_bounds hT _ _).1)).trans
      ((sub_le_self _ ((K.cut _).energy_nonneg _)).trans (K.energy_le _))
  have h₀ : 0 ≤ M.dimension := integral_nonneg M.energy_nonneg
  have h₁ : M.dimension ≤ (d:ℝ)^2 :=
    (integral_mono ((energy_lp M).integrable one_le_two) integrable_norm_sq_matE
      M.energy_le).trans_eq integral_norm_sq_matE
  refine abs_sub_le_iff.mpr ⟨le_max_of_le_left ?_, le_max_of_le_right ?_⟩
  · exact (sub_le_self _ h₀).trans (M.energy_le _)
  exact (sub_le_self _ (M.energy_nonneg _)).trans h₁

/-- The mean missed-ray error costs at most eleven times d⁴ times the
square root of the probability of missing either sign. The second probe
need not be independent of the first one.
Paper: Companion Lemma 8.2. -/
theorem missedPair_le (hc : c ∈ Icc (0:ℝ) 1) (a : ℝ) (K M : SectionCone (MatE d))
    (hT : 0 ≤ T) :
    |missedPair c a T K M| ≤ 11 * (d:ℝ)^4 * Real.sqrt (Level.escapeProbability a K T) := by
  have hu : MeasurePreserving (fun p : Joint d => p.2.1) (jointLaw d) (stdGaussian (MatE d)) :=
    first_preserving.comp measurePreserving_snd
  have hv : MeasurePreserving (fun p : Joint d => mix c p.2) (jointLaw d) (stdGaussian (MatE d)) :=
    (mix_preserving hc).comp measurePreserving_snd
  obtain ⟨hi,he⟩ := major_moment hu
  obtain ⟨hj,hf⟩ := major_moment hv
  obtain ⟨hk,hb⟩ := cs_fourth (by positivity : 0 ≤ 106 * (d:ℝ)^8)
    (major_meas.comp hu.measurable) (major_meas.comp hv.measurable) hi hj he hf
  have hp := (MeasurePreserving.id (standardPointLaw d)).prod (first_preserving (d := d))
  have hs := Level.boundary_measurable a K T
  rw [Level.escapeProbability, ← hp.measureReal_preimage hs.nullMeasurableSet]
  unfold missedPair
  refine le_trans (restricted_mean (hp.measurable hs) hk (fun _ => mul_nonneg
    (le_max_of_le_left (sq_nonneg _)) (le_max_of_le_left (sq_nonneg _))) hb
    (missed_bound c a K M hT) ?_) (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  · intro p h
    rw [missed_eq_zero hT (p := p) h, zero_mul]
  rw [Real.sqrt_le_iff]
  exact ⟨by positivity, by nlinarith only [show 0 ≤ (d:ℝ)^8 by positivity]⟩

lemma missedPair_bound (hc : c ∈ Icc (0:ℝ) 1) (a : ℝ) (K M : SectionCone (MatE d))
    (hd : 0 < d) (hT : 0 ≤ T) {C : ℝ} (hs : Level.escapeProbability a K T ≤ C / (d:ℝ)^9) :
    |missedPair c a T K M| ≤ 11 * Real.sqrt (C / (d:ℝ)) := by
  refine (missedPair_le hc a K M hT).trans ?_
  rw [mul_assoc, ← Real.sqrt_sq (by positivity : 0 ≤ (d:ℝ)^4), ← Real.sqrt_mul (sq_nonneg _)]
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
  refine (mul_le_mul_of_nonneg_left hs (sq_nonneg ((d:ℝ)^4))).trans_eq ?_
  field_simp

/-- The O(d⁻⁹) escape estimate from the one-cut calculation suffices.
Paper: Companion Lemma 8.2. -/
theorem missedPair_small {c a T : ℕ → ℝ} {K M : ∀ d, SectionCone (MatE d)} {C : ℝ}
    (hc : ∀ᶠ d in atTop, c d ∈ Icc (0:ℝ) 1) (ht : ∀ᶠ d in atTop, 0 ≤ T d)
    (hp : ∀ᶠ d in atTop, Level.escapeProbability (a d) (K d) (T d) ≤ C / (d:ℝ)^9) :
    Tendsto (fun d => missedPair (c d) (a d) (T d) (K d) (M d)) atTop (𝓝 0) := by
  have hz := (tendsto_const_nhds (x := C)).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hu := hz.sqrt.const_mul 11
  rw [Real.sqrt_zero, mul_zero] at hu
  refine squeeze_zero_norm' ?_ hu
  filter_upwards [hc,ht,hp,eventually_gt_atTop (0:ℕ)] with d hd hT hs hpos
  rw [Real.norm_eq_abs]
  exact missedPair_bound hd (a d) (K d) (M d) hpos hT hs

/-! ## Comparing the loss with the squared row statistic -/

/-- The new projection lies on the cutting hyperplane. Projecting the
displacement onto the normal therefore gives a lower bound for the loss. -/
lemma projection_loss_lower (K : SectionCone (MatE d)) (x A : MatE d) :
    ⟪A, K.proj x⟫^2 ≤ ‖A‖^2 * (K.energy x - (K.cut A).energy x) := by
  have hm := (K.mem_cut A _).mp ((K.cut A).proj_mem x)
  have hp := Level.Free.projection_gap (K := K) (C := K.cut A)
    (fun _ h => ((K.mem_cut _ _).mp h).1) x
  have hi := pow_le_pow_left₀ (abs_nonneg _)
    (abs_real_inner_le_norm A (K.proj x - (K.cut A).proj x)) 2
  rw [sq_abs, inner_sub_right, hm.2, sub_zero, mul_pow] at hi
  exact hi.trans (mul_le_mul_of_nonneg_left hp (sq_nonneg _))

theorem leftStat_loss_lower (a : ℝ) (K : SectionCone (MatE d)) (p : Joint d) :
    radius K ^ 2 * leftStat a K p ^ 2 ≤ ‖Level.rowVector a p.1‖^2 * leftLoss a K p := by
  refine le_trans ?_ (projection_loss_lower K p.2.1 (Level.rowVector a p.1))
  unfold leftStat statistic
  rw [← mul_pow]
  by_cases hr : radius K = 0
  · rw [hr, zero_mul, zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _
  rw [mul_div_cancel₀ _ hr]

/-- A uniform quadratic approximation on a ray interval controls its
minimum, provided the quadratic minimizer lies in the interval and
neither sign escapes.
Paper: Companion Lemma 8.1. -/
theorem quadratic_loss_bound (K : SectionCone (MatE d)) (x A : MatE d)
    {r h e : ℝ} (hr : 0 < r) (hT : 0 ≤ T) (hh : |h| ≤ r*T)
    (hs : ¬ K.escapes T x A)
    (hq : ∀ t ∈ Icc (-T) T,
      |K.energy (x+t • A) - K.energy x - (2*t*r*h + t^2*r^2)| ≤ e) :
    |K.energy x - (K.cut A).energy x - h^2| ≤ e := by
  let S := (fun t : ℝ => K.energy (x+t • A)) '' Icc (-T) T
  have hl : K.energy x - h^2 - e ≤ sInf S := by
    refine le_csInf ((nonempty_Icc.mpr (neg_le_self hT)).image _) ?_
    rintro _ ⟨t,ht,rfl⟩
    nlinarith only [(abs_le.mp (hq t ht)).1, sq_nonneg (h+t*r)]
  let t := -h/r
  have ht : t ∈ Icc (-T) T := by
    unfold t
    rw [mem_Icc, ← abs_le, abs_div, abs_neg, abs_of_pos hr, div_le_iff₀ hr,
      mul_comm T]
    exact hh
  have hu : sInf S ≤ K.energy (x+t • A) :=
    csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact K.energy_nonneg _⟩ (mem_image_of_mem _ ht)
  have he : 2*t*r*h + t^2*r^2 = -h^2 := by unfold t; field_simp; ring
  have hd := K.drop_eq_of_not_escapes hT x A hs
  change 2 * ((K.energy x - sInf S) / 2) = _ at hd
  exact abs_le.mpr ⟨by linarith only [hd, hu, he, (abs_le.mp (hq t ht)).2],
    by linarith only [hd, hl]⟩

/-- Evaluate the loss estimate at the normalized row statistic.
Paper: Companion Lemma 8.1. -/
theorem leftLoss_quadratic (a : ℝ) (K : SectionCone (MatE d)) (p : Joint d)
    {e : ℝ} (hr : 0 < radius K) (hT : 0 ≤ T) (hh : |leftStat a K p| ≤ radius K*T)
    (hs : ¬ K.escapes T p.2.1 (Level.rowVector a p.1))
    (hq : ∀ t ∈ Icc (-T) T, |K.energy (p.2.1+t • Level.rowVector a p.1) - K.energy p.2.1 -
      (2*t*radius K*leftStat a K p + t^2*radius K^2)| ≤ e) :
    |leftLoss a K p - leftStat a K p ^ 2| ≤ e :=
  quadratic_loss_bound K _ _ hr hT hh hs hq

end EllipsoidFitting.CriticalCLT.CovarianceCut
