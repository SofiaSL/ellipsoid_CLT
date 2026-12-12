import roadmap.ellipsoid_clt_profile
import roadmap.ellipsoid_clt_models
import model.monotone
import random_matrix.overdetermined_fit
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-!
# The last fitting prefix and its central limit theorem

Realizes the threshold on a single finite Gaussian sample at each dimension. Its upper tails
are exactly the repository's fitting probabilities. It suffices to sample as many points as
there are symmetric matrix coordinates: the next constraint is already overdetermined almost
surely. The last section proves an equivalence for the historical one-leg centering.
Both the fitting profile and the corresponding CLT there are conditional.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal

namespace EllipsoidFitting.CriticalCLT

def symDim (d : ℕ) : ℕ := d * (d+1) / 2

abbrev Cloud (d : ℕ) := Fin (symDim d) → Fin d → ℝ

/-- Membership in the family of fitting prefixes of one cloud. -/
def prefixFits {d : ℕ} (v : Cloud d) (k : ℕ) : Prop :=
  ∃ h : k ≤ symDim d, HasEllipsoidFit (v ∘ Fin.castLE h)

def lastFit {d : ℕ} (v : Cloud d) : ℕ := by
  classical exact Nat.findGreatest (prefixFits v) (symDim d)

theorem prefixFits_zero {d : ℕ} (v : Cloud d) : prefixFits v 0 :=
  ⟨Nat.zero_le _, 0, Matrix.PosSemidef.zero, fun i => Fin.elim0 i⟩

theorem prefixFits_mono {d j k : ℕ} {v : Cloud d} (hjk : j ≤ k)
    (hk : prefixFits v k) : prefixFits v j := by
  obtain ⟨h, hfit⟩ := hk
  exact ⟨hjk.trans h, hfit.comp (Fin.castLE hjk)⟩

theorem le_lastFit_iff {d k : ℕ} (v : Cloud d) : k ≤ lastFit v ↔ prefixFits v k := by
  classical
  constructor
  · intro hk
    exact prefixFits_mono hk (Nat.findGreatest_spec (Nat.zero_le _) (prefixFits_zero v))
  · intro hk
    exact Nat.le_findGreatest hk.choose hk

theorem measurableSet_le_lastFit (d k : ℕ) :
    MeasurableSet {v : Cloud d | k ≤ lastFit v} := by
  simp only [le_lastFit_iff]
  by_cases h : k ≤ symDim d
  · have he : {v : Cloud d | prefixFits v k} =
        (fun v : Cloud d => v ∘ Fin.castLE h) ⁻¹' {u | HasEllipsoidFit u} := by
      ext v; exact ⟨fun h' => h'.choose_spec, fun h' => ⟨h, h'⟩⟩
    rw [he]
    exact (measurableSet_hasEllipsoidFit _ _).preimage (Measurable.of_eval fun i => measurable_pi_apply _)
  · have he : {v : Cloud d | prefixFits v k} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ hv => h hv.choose
    rw [he]; exact MeasurableSet.empty

/-- Exact equality, including k beyond the truncation (where both sides vanish). -/
theorem tail_lastFit (d k : ℕ) :
    (gaussianSample d (symDim d)).real {v : Cloud d | k ≤ lastFit v} = actualProb d k := by
  by_cases h : k ≤ symDim d
  · have he : {v : Cloud d | k ≤ lastFit v} =
        (fun v : Cloud d => v ∘ Fin.castLE h) ⁻¹' {u | HasEllipsoidFit u} := by
      ext v
      exact (le_lastFit_iff v).trans ⟨fun h' => h'.choose_spec, fun h' => ⟨h, h'⟩⟩
    unfold actualProb fitProb
    rw [Measure.real, he, (measurePreserving_comp_castLE (d := d) h).measure_preimage
      (measurableSet_hasEllipsoidFit d k).nullMeasurableSet]
  · have he : {v : Cloud d | k ≤ lastFit v} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun v hv => h ((le_lastFit_iff v).mp hv).choose
    rw [he, measureReal_empty, actualProb, fitProb_eq_zero_of_symm_dimension_lt (lt_of_not_ge h)]
    rfl

/-- Threshold in standard-deviation units. The value at d = 0 is immaterial. -/
def standardizedThreshold (d : ℕ) (v : Cloud d) : ℝ :=
  ((lastFit v : ℝ) - center d) / (sigma * d)

theorem measurable_lastFit (d : ℕ) : Measurable (@lastFit d) := by
  apply measurable_to_countable'
  intro n
  have hf : (@lastFit d) ⁻¹' {n} =
      {v : Cloud d | n ≤ lastFit v} \ {v : Cloud d | n+1 ≤ lastFit v} := by
    ext v
    change lastFit v = n ↔ n ≤ lastFit v ∧ ¬ n+1 ≤ lastFit v
    omega
  rw [hf]
  exact (measurableSet_le_lastFit d n).diff (measurableSet_le_lastFit d (n+1))

theorem measurable_standardizedThreshold (d : ℕ) : Measurable (standardizedThreshold d) := by
  have hlast := measurable_lastFit d
  unfold standardizedThreshold
  fun_prop

/-- Complement of the correct integer upper tail; exact at all sufficiently large dimensions. -/
theorem threshold_cdf_eq (x : ℝ) : ∀ᶠ d : ℕ in atTop,
    (gaussianSample d (symDim d)).real {v | standardizedThreshold d v ≤ x} =
      1 - actualProb d (crossingIndex x d) := by
  filter_upwards [crossingIndex_bounds x, eventually_gt_atTop (0 : ℕ)] with d h hd
  have hp : 0 < (d : ℝ) := by exact_mod_cast hd
  have he : {v : Cloud d | standardizedThreshold d v ≤ x} =
      {v : Cloud d | crossingIndex x d ≤ lastFit v}ᶜ := by
    ext v
    change ((lastFit v : ℝ) - center d) / (sigma * d) ≤ x ↔
      ¬ ⌊center d + sigma * x * d⌋₊ + 1 ≤ lastFit v
    rw [div_le_iff₀ (mul_pos sigma_pos hp), Nat.not_le, Nat.lt_succ_iff, Nat.le_floor_iff h.1]
    constructor <;> intro hv <;> linarith
  rw [he, probReal_compl_eq_one_sub (measurableSet_le_lastFit d _), tail_lastFit]

/-- Closed half-line probabilities determine weak convergence on the real line. -/
theorem tendsto_probabilityMeasure_of_Iic {μ : ℕ → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}
    (hIic : ∀ x : ℝ, Tendsto (fun n => (μ n : Measure ℝ).real (Iic x)) atTop
      (𝓝 ((ν : Measure ℝ).real (Iic x)))) : Tendsto μ atTop (𝓝 ν) := by
  apply (isPiSystem_Ioc (id : ℝ → ℝ) id).tendsto_probabilityMeasure_of_tendsto_of_mem
  · rintro s ⟨a, b, hab, rfl⟩
    exact measurableSet_Ioc
  · intro u hu x hx
    obtain ⟨a, b, ⟨ha, hb⟩, huz⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hu.mem_nhds hx)
    obtain ⟨c, hxc, hcb⟩ := exists_between hb
    exact ⟨Ioc a c, ⟨a, c, ha.trans hxc, rfl⟩, Ioc_mem_nhds ha hxc,
      fun z hz => huz ⟨hz.1, hz.2.trans_lt hcb⟩⟩
  · rintro s ⟨a, b, hab, rfl⟩
    change a < b at hab
    have hdiff (ρ : ProbabilityMeasure ℝ) :
        (ρ : Measure ℝ).real (Ioc a b) = (ρ : Measure ℝ).real (Iic b) - (ρ : Measure ℝ).real (Iic a) := by
      have he : Ioc a b = Iic b \ Iic a := by ext z; simp [and_comm]
      rw [he, measureReal_sdiff (Iic_subset_Iic.2 hab.le) measurableSet_Iic]
    have ht : Tendsto (fun d => (μ d : Measure ℝ).real (Ioc a b)) atTop
        (𝓝 ((ν : Measure ℝ).real (Ioc a b))) := by
      simpa only [hdiff] using (hIic b).sub (hIic a)
    apply NNReal.tendsto_coe.mp
    simpa only [id_eq, ProbabilityMeasure.measureReal_eq_coe_coeFn] using ht

/-- A generic probability lemma: convergence of CDFs to the continuous standard-normal CDF
gives weak convergence, allowing the domain of the random variable to vary with d. -/
theorem gaussian_weak_of_cdf {Ω : ℕ → Type*} [∀ d, MeasurableSpace (Ω d)]
    (P : ∀ d, Measure (Ω d)) [∀ d, IsProbabilityMeasure (P d)] (Z : ∀ d, Ω d → ℝ)
    (hZ : ∀ d, Measurable (Z d))
    (h : ∀ x : ℝ, Tendsto (fun d => (P d).real {v | Z d v ≤ x}) atTop (𝓝 (Phi x))) :
    TendstoInDistribution Z atTop id P (gaussianReal 0 1) := by
  let μ (d : ℕ) : ProbabilityMeasure ℝ := ⟨(P d).map (Z d), inferInstance⟩
  let ν : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1, inferInstance⟩
  have hIic (b : ℝ) :
      Tendsto (fun d => (μ d : Measure ℝ).real (Iic b)) atTop (𝓝 ((ν : Measure ℝ).real (Iic b))) := by
    change Tendsto (fun d => ((P d).map (Z d)).real (Iic b)) atTop (𝓝 ((gaussianReal 0 1).real (Iic b)))
    simpa only [map_measureReal_apply (hZ _) measurableSet_Iic, preimage, mem_Iic, Phi, cdf_eq_real] using h b
  refine ⟨fun d => (hZ d).aemeasurable, measurable_id.aemeasurable, ?_⟩
  change Tendsto μ atTop (𝓝 _)
  have hν : (⟨(gaussianReal 0 1).map id, inferInstance⟩ : ProbabilityMeasure ℝ) = ν :=
    Subtype.ext (by simp [ν])
  rw [hν]
  exact tendsto_probabilityMeasure_of_Iic hIic

/-- Historical hypothesis that the actual sample has the one-leg profile. -/
def ActualFitProfile : Prop := ∀ (m : ℕ → ℕ) (α : ℝ), CriticalScale m α →
  Tendsto (fun d => actualProb d (m d)) atTop (𝓝 (profile α))

theorem threshold_cdf_of_fitProfile (h : ActualFitProfile) (x : ℝ) :
    Tendsto (fun d => (gaussianSample d (symDim d)).real {v | standardizedThreshold d v ≤ x})
      atTop (𝓝 (Phi x)) := by
  have ht := h _ _ (crossingIndex_criticalScale x)
  have he : profile (-(sigma*x)) = Phi (-x) := by
    unfold profile
    congr 1
    field_simp [ne_of_gt sigma_pos]
  rw [he] at ht
  have hc := (tendsto_const_nhds (x := (1:ℝ))).sub ht
  rw [Phi_reflected] at hc
  exact hc.congr' ((threshold_cdf_eq x).mono fun _ he => he.symm)

theorem threshold_clt_of_fitProfile (h : ActualFitProfile) :
    TendstoInDistribution standardizedThreshold atTop id
      (fun d => gaussianSample d (symDim d)) (gaussianReal 0 1) :=
  gaussian_weak_of_cdf _ _ measurable_standardizedThreshold (threshold_cdf_of_fitProfile h)

theorem actualProb_antitone (d : ℕ) : Antitone (actualProb d) :=
  fun a _ h => ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (fitProb_le_one d a))
    (fitProb_antitone d h)

private theorem criticalScale_eventually_prob_le {m₁ m₂ : ℕ → ℕ} {a b : ℝ}
    (h₁ : CriticalScale m₁ a) (h₂ : CriticalScale m₂ b) (hab : a < b) :
    ∀ᶠ d in atTop, actualProb d (m₁ d) ≤ actualProb d (m₂ d) := by
  filter_upwards [h₁.eventually_lt h₂ hab, eventually_gt_atTop (0 : ℕ)] with d h hd
  have hp : (0 : ℝ) < d := by exact_mod_cast hd
  have hh := (div_lt_div_iff_of_pos_right hp).1 h
  exact actualProb_antitone d (by exact_mod_cast (show (m₂ d : ℝ) ≤ (m₁ d : ℝ) by linarith))

/-- Fixed-threshold CDF limits imply the fitting profile along every critical schedule. -/
theorem fitProfile_of_threshold_cdf
    (h : ∀ x : ℝ, Tendsto (fun d => (gaussianSample d (symDim d)).real
      {v | standardizedThreshold d v ≤ x}) atTop (𝓝 (Phi x))) : ActualFitProfile := by
  intro m α hm
  let cut (a : ℝ) := crossingIndex (-(a / sigma))
  have hscale (a : ℝ) : CriticalScale (cut a) a := by
    have he : -(sigma * (-(a / sigma))) = a := by field_simp [ne_of_gt sigma_pos]
    simpa only [cut, he] using crossingIndex_criticalScale (-(a / sigma))
  have hlim (a : ℝ) : Tendsto (fun d => actualProb d (cut a d)) atTop (𝓝 (profile a)) := by
    have ht := (tendsto_const_nhds (x := (1:ℝ))).sub (h (-(a / sigma)))
    rw [Phi_reflected] at ht
    exact ht.congr' ((threshold_cdf_eq (-(a / sigma))).mono fun d he => by
      rw [he]
      ring)
  have hcont : Continuous profile := continuous_Phi.comp (continuous_id.div_const sigma)
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro b hb
    have he : ∀ᶠ a in 𝓝[<] α, b < profile a :=
      (hcont.continuousAt.continuousWithinAt.tendsto.eventually_const_lt hb)
    have side : ∀ᶠ a in 𝓝[<] α, a < α := self_mem_nhdsWithin
    obtain ⟨a, hab, ha⟩ := (side.and he).exists
    exact ((hlim a).eventually_const_lt ha).and (criticalScale_eventually_prob_le (hscale a) hm hab)
      |>.mono fun _ hh => hh.1.trans_le hh.2
  · intro b hb
    have he : ∀ᶠ a in 𝓝[>] α, profile a < b :=
      (hcont.continuousAt.continuousWithinAt.tendsto.eventually_lt_const hb)
    have side : ∀ᶠ a in 𝓝[>] α, α < a := self_mem_nhdsWithin
    obtain ⟨a, hab, ha⟩ := (side.and he).exists
    exact ((hlim a).eventually_lt_const ha).and (criticalScale_eventually_prob_le hm (hscale a) hab)
      |>.mono fun _ hh => hh.2.trans_lt hh.1

/-- The fitting profile and the standardized threshold CLT imply one another. -/
theorem fitProfile_iff_threshold_clt :
    ActualFitProfile ↔ TendstoInDistribution standardizedThreshold atTop id
      (fun d => gaussianSample d (symDim d)) (gaussianReal 0 1) := by
  refine ⟨threshold_clt_of_fitProfile, ?_⟩
  intro h
  apply fitProfile_of_threshold_cdf
  intro x
  have : NullSingletonClass (gaussianReal 0 1) :=
    nullSingletonClass_gaussianReal (by norm_num : (1 : ℝ≥0) ≠ 0)
  have hb : ((gaussianReal 0 1).map id) (frontier (Iic x)) = 0 := by
    rw [Measure.map_id]
    exact measure_mono_null (frontier_Iic_subset x) (measure_singleton x)
  have hx := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h.tendsto hb
  have ht := (ENNReal.tendsto_toReal (measure_ne_top ((gaussianReal 0 1).map id) (Iic x))).comp hx
  change Tendsto (fun d => ((gaussianSample d (symDim d)).map (standardizedThreshold d)).real (Iic x))
    atTop (𝓝 (((gaussianReal 0 1).map id).real (Iic x))) at ht
  simpa only [map_measureReal_apply (measurable_standardizedThreshold _) measurableSet_Iic,
    Measure.map_id, preimage, mem_Iic, Phi, cdf_eq_real] using ht

end EllipsoidFitting.CriticalCLT

