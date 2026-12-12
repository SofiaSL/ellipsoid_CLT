import Mathlib
import Ellipsoid.Library.model.invariance

/-! # Monotone -/

section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace EllipsoidFitting

end EllipsoidFitting

end

section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace EllipsoidFitting

variable {d m n : ℕ}

/-- A fitting ellipsoid for `v` fits every sub-tuple `v ∘ e`.

Paper: Monotonicity in m (never stated in the paper; paper-notes 2.4). -/
theorem HasEllipsoidFit.comp {v : Fin m → Fin d → ℝ} (h : HasEllipsoidFit v) (e : Fin n → Fin m) :
    HasEllipsoidFit (v ∘ e) := by
  obtain ⟨Λ, hΛ, hv⟩ := h
  exact ⟨Λ, hΛ, fun i => hv (e i)⟩

/-- Pushforward of an i.i.d. product measure along precomposition with an injection of index
types is again the i.i.d. product measure. -/
private theorem pi_map_comp_injective {ι ι' E : Type*} [Fintype ι] [Fintype ι']
    [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
    (e : ι' → ι) (he : Function.Injective e) :
    (Measure.pi (fun _ : ι => μ)).map (fun v => v ∘ e) = Measure.pi (fun _ : ι' => μ) := by
  have hmeas : Measurable (fun v : ι → E => v ∘ e) :=
    Measurable.of_eval fun i => measurable_pi_apply (e i)
  refine (Measure.pi_eq (μ := fun _ : ι' => μ) fun s hs => ?_).symm
  classical
  set t : ι → Set E := Function.extend e s (fun _ => Set.univ) with ht
  have hpre : (fun v : ι → E => v ∘ e) ⁻¹' Set.univ.pi s = Set.univ.pi t := by
    ext v
    simp only [Set.mem_preimage, Set.mem_univ_pi, Function.comp_apply]
    constructor
    · intro hv j
      by_cases hj : ∃ i, e i = j
      · obtain ⟨i, rfl⟩ := hj
        rw [ht, he.extend_apply]; exact hv i
      · rw [ht, Function.extend_apply' _ _ _ hj]; trivial
    · intro hv i
      have := hv (e i)
      rwa [ht, he.extend_apply] at this
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs), hpre, Measure.pi_pi]
  symm
  refine Fintype.prod_of_injective e he _ _ (fun j hj => ?_) (fun i => ?_)
  · rw [ht, Function.extend_apply' _ _ _ (by simpa using hj)]; exact measure_univ
  · rw [ht, he.extend_apply]

/-- Marginals of the i.i.d. sample along an injection of indices.

Paper: Monotonicity in m (never stated in the paper; paper-notes 2.4). -/
theorem gaussianSample_map_comp_injective (e : Fin n → Fin m) (he : Function.Injective e) :
    (gaussianSample d m).map (fun v => v ∘ e) = gaussianSample d n :=
  pi_map_comp_injective (gaussianPoint d) e he

/-- Restricting an i.i.d. sample of size `m` to its first `n ≤ m` points is measure preserving.

Paper: Monotonicity in m (never stated in the paper; paper-notes 2.4). -/
theorem measurePreserving_comp_castLE (h : n ≤ m) :
    MeasurePreserving (fun v : Fin m → Fin d → ℝ => v ∘ Fin.castLE h)
      (gaussianSample d m) (gaussianSample d n) :=
  ⟨Measurable.of_eval fun _ => measurable_pi_apply _,
    gaussianSample_map_comp_injective _ (Fin.castLE_injective h)⟩

end EllipsoidFitting

end
