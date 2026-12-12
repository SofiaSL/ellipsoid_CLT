import Ellipsoid.Library.model.monotone
import Ellipsoid.CLT.sections

/-! # The last fitting prefix and its central limit theorem -/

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

/-- The law of a prefix is the sample law at its own length.
Paper: From a sign to the last fitting prefix, page 43. -/
theorem tail_lastFit {d k : ℕ} (h : k ≤ symDim d) :
    (gaussianSample d (symDim d)).real {v : Cloud d | k ≤ lastFit v} = actualProb d k := by
  have he : {v : Cloud d | k ≤ lastFit v} =
      (fun v : Cloud d => v ∘ Fin.castLE h) ⁻¹' {u | HasEllipsoidFit u} := by
    ext v
    exact (le_lastFit_iff v).trans ⟨fun h' => h'.choose_spec, fun h' => ⟨h, h'⟩⟩
  unfold actualProb fitProb
  rw [Measure.real, he, (measurePreserving_comp_castLE (d := d) h).measure_preimage
    (measurableSet_hasEllipsoidFit d k).nullMeasurableSet]

/-- Threshold in standard-deviation units. The value at d = 0 is immaterial. -/
def sectionStandardizedThreshold (d : ℕ) (v : Cloud d) : ℝ :=
  ((lastFit v : ℝ) - sectionCenter d) / (sigma * d)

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

/-- Complement of the correct integer upper tail; exact at all sufficiently large dimensions. -/
theorem section_threshold_cdf_eq (x : ℝ) : ∀ᶠ d : ℕ in atTop,
    (gaussianSample d (symDim d)).real {v | sectionStandardizedThreshold d v ≤ x} =
      1 - actualProb d (crossingIndex (x + sectionShift / sigma) d) := by
  filter_upwards [crossingIndex_bounds (x + sectionShift / sigma), eventually_gt_atTop (0 : ℕ)] with d h hd
  have hp : 0 < (d : ℝ) := by exact_mod_cast hd
  have he : {v : Cloud d | sectionStandardizedThreshold d v ≤ x} =
      {v : Cloud d | crossingIndex (x + sectionShift / sigma) d ≤ lastFit v}ᶜ := by
    ext v
    change ((lastFit v : ℝ) - sectionCenter d) / (sigma * d) ≤ x ↔
      ¬ ⌊center d + sigma * (x + sectionShift / sigma) * d⌋₊ + 1 ≤ lastFit v
    rw [div_le_iff₀ (mul_pos sigma_pos hp), Nat.not_le, Nat.lt_succ_iff, Nat.le_floor_iff h.1]
    rw [sectionCenter_eq, mul_add, mul_div_cancel₀ _ sigma_pos.ne']
    constructor <;> intro hv <;> linarith
  rw [he, probReal_compl_eq_one_sub (measurableSet_le_lastFit d _), tail_lastFit h.2]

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

end EllipsoidFitting.CriticalCLT
