import Ellipsoid.Library.model.monotone
import Ellipsoid.CLT.sections

/-! # The fitting stopping index and its distribution -/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal

namespace EllipsoidFitting.CriticalCLT

def symDim (d : ℕ) : ℕ := d * (d+1) / 2

abbrev Cloud (d : ℕ) := Fin (symDim d) → Fin d → ℝ

/-- The first `k` points of a cloud admit a fit. -/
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
  exact ⟨fun hk => prefixFits_mono hk (Nat.findGreatest_spec (Nat.zero_le _) (prefixFits_zero v)),
    fun hk => Nat.le_findGreatest hk.choose hk⟩

/-- Both measurability and the tail probability use the same restriction of the cloud. -/
private theorem tail_event {d k : ℕ} (h : k ≤ symDim d) :
    {v : Cloud d | k ≤ lastFit v} =
      (fun v : Cloud d => v ∘ Fin.castLE h) ⁻¹' {u | HasEllipsoidFit u} := by
  ext v
  exact (le_lastFit_iff v).trans ⟨fun h' => h'.choose_spec, fun h' => ⟨h, h'⟩⟩

theorem measurableSet_le_lastFit (d k : ℕ) :
    MeasurableSet {v : Cloud d | k ≤ lastFit v} := by
  by_cases h : k ≤ symDim d
  · rw [tail_event h]
    exact (measurableSet_hasEllipsoidFit d k).preimage (measurePreserving_comp_castLE h).measurable
  · simp [le_lastFit_iff, prefixFits, h]

/-- Restricting a cloud to its first `k` points gives the sample law at size `k`.
Paper: Theorem 1.1. -/
theorem tail_lastFit {d k : ℕ} (h : k ≤ symDim d) :
    (gaussianSample d (symDim d)).real {v : Cloud d | k ≤ lastFit v} = actualProb d k := by
  rw [tail_event h]
  exact (measurePreserving_comp_castLE h).measureReal_preimage
    (measurableSet_hasEllipsoidFit d k).nullMeasurableSet

theorem measurable_lastFit (d : ℕ) : Measurable (@lastFit d) :=
  measurable_of_Ici (measurableSet_le_lastFit d)

/-- Rounding up after taking the floor converts the closed CDF into the
complement of the integer upper tail, including at integer cutoffs.
Paper: Theorem 1.1. -/
theorem threshold_le_iff (x : ℝ) : ∀ᶠ d : ℕ in atTop, ∀ n : ℕ,
    ((n : ℝ) - center d) / (sigma * d) ≤ x ↔ ¬ crossingIndex x d ≤ n := by
  filter_upwards [crossingIndex_bounds x, eventually_gt_atTop (0 : ℕ)] with d h hd n
  have hp : 0 < (d : ℝ) := by exact_mod_cast hd
  rw [crossingIndex, div_le_iff₀ (mul_pos sigma_pos hp), Nat.not_le,
    Nat.lt_succ_iff, Nat.le_floor_iff h.1, sub_le_iff_le_add']
  ring_nf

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
      (Ioc_subset_Ioo_right hcb).trans huz⟩
  · rintro s ⟨a, b, hab, rfl⟩
    change a < b at hab
    have hdiff (ρ : ProbabilityMeasure ℝ) :
        (ρ : Measure ℝ).real (Ioc a b) = (ρ : Measure ℝ).real (Iic b) - (ρ : Measure ℝ).real (Iic a) := by
      rw [← Iic_sdiff_Iic, measureReal_sdiff (Iic_subset_Iic.2 hab.le) measurableSet_Iic]
    apply NNReal.tendsto_coe.mp
    simpa only [id_eq, ← ProbabilityMeasure.measureReal_eq_coe_coeFn, hdiff] using
      (hIic b).sub (hIic a)

/-- Convergence to the standard normal CDF gives weak convergence even when the
probability spaces vary with the dimension. -/
theorem gaussian_weak_of_cdf {Ω : ℕ → Type*} [∀ d, MeasurableSpace (Ω d)]
    (P : ∀ d, Measure (Ω d)) [∀ d, IsProbabilityMeasure (P d)] (Z : ∀ d, Ω d → ℝ)
    (hZ : ∀ d, Measurable (Z d))
    (h : ∀ x : ℝ, Tendsto (fun d => (P d).real {v | Z d v ≤ x}) atTop (𝓝 (Phi x))) :
    TendstoInDistribution Z atTop id P (gaussianReal 0 1) := by
  refine ⟨fun d => (hZ d).aemeasurable, measurable_id.aemeasurable,
    tendsto_probabilityMeasure_of_Iic fun x => ?_⟩
  change Tendsto (fun d => ((P d).map (Z d)).real (Iic x)) atTop
    (𝓝 (((gaussianReal 0 1).map id).real (Iic x)))
  simpa only [Measure.map_id, map_measureReal_apply (hZ _) measurableSet_Iic,
    preimage, mem_Iic, Phi, cdf_eq_real] using h x

end EllipsoidFitting.CriticalCLT
