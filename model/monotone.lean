import Mathlib
import model.invariance

/-!
# Monotone

This module collects the following parts, each in its own section:

- `asymptotics`: Asymptotic glue
- `monotone`: Monotonicity of the fitting probability in `m`
-/

/-! ## `asymptotics` -/

section

/-!
# Asymptotic glue

Generic lemmas (no matrices) used to pass from one calibrated sample size to the threshold
statements:

* `tendsto_one_of_antitone_single` / `tendsto_one_of_monotone_single`: a statement at a single
  calibrated sequence `m₀(d)` extends, by monotonicity in `m`, to every admissible sequence.
* `tendsto_zero_of_subset_iUnion`: the union bound for failure probabilities (no measurability).
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace EllipsoidFitting

/-- If `P d` is antitone in `n`, bounded by `1`, and `P d (m₀ d) → 1` for a sequence
`m₀(d) ≥ (1 - ε(d)) d²/4`, then `P d (m d) → 1` for every `m(d) ≤ (1 - ε(d)) d²/4`.

Paper: Monotonicity in m (never stated in the paper; paper-notes 2.4). -/
theorem tendsto_one_of_antitone_single (P : ℕ → ℕ → ℝ≥0∞) (hP1 : ∀ d n, P d n ≤ 1)
    (hanti : ∀ d, Antitone (P d)) (ε : ℕ → ℝ) (m₀ : ℕ → ℕ)
    (hm₀ : ∀ᶠ d in atTop, (1 - ε d) * (d : ℝ) ^ 2 / 4 ≤ m₀ d)
    (h : Tendsto (fun d => P d (m₀ d)) atTop (𝓝 1)) :
    ∀ m : ℕ → ℕ, (∀ᶠ d in atTop, (m d : ℝ) ≤ (1 - ε d) * (d : ℝ) ^ 2 / 4) →
      Tendsto (fun d => P d (m d)) atTop (𝓝 1) := by
  intro m hm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_
    (Eventually.of_forall fun d => hP1 d (m d))
  filter_upwards [hm, hm₀] with d h1 h2
  exact hanti d (by exact_mod_cast h1.trans h2)

/-- Dual of `tendsto_one_of_antitone_single`: monotone `P d`, sequence `m₊(d) ≤ (1 + ε(d)) d²/4`.

Paper: Monotonicity in m (never stated in the paper; paper-notes 2.4). -/
theorem tendsto_one_of_monotone_single (P : ℕ → ℕ → ℝ≥0∞) (hP1 : ∀ d n, P d n ≤ 1)
    (hmono : ∀ d, Monotone (P d)) (ε : ℕ → ℝ) (mPlus : ℕ → ℕ)
    (hm : ∀ᶠ d in atTop, (mPlus d : ℝ) ≤ (1 + ε d) * (d : ℝ) ^ 2 / 4)
    (h : Tendsto (fun d => P d (mPlus d)) atTop (𝓝 1)) :
    ∀ m : ℕ → ℕ, (∀ᶠ d in atTop, (1 + ε d) * (d : ℝ) ^ 2 / 4 ≤ m d) →
      Tendsto (fun d => P d (m d)) atTop (𝓝 1) := by
  intro m hm'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_
    (Eventually.of_forall fun d => hP1 d (m d))
  filter_upwards [hm, hm'] with d h1 h2
  exact hmono d (by exact_mod_cast h1.trans h2)

/-- Union bound for failure probabilities: if eventually the bad event `(good d)ᶜ` is
covered by finitely many events each of probability `→ 0`, then `P (good d)ᶜ → 0`.
No measurability is needed (measures are outer measures). -/
theorem tendsto_zero_of_subset_iUnion {Ω : ℕ → Type*} [∀ d, MeasurableSpace (Ω d)]
    (P : ∀ d, Measure (Ω d)) (good : ∀ d, Set (Ω d)) {k : ℕ} (bad : Fin k → ∀ d, Set (Ω d))
    (hsub : ∀ᶠ d in atTop, (good d)ᶜ ⊆ ⋃ j, bad j d)
    (hbad : ∀ j, Tendsto (fun d => P d (bad j d)) atTop (𝓝 0)) :
    Tendsto (fun d => P d (good d)ᶜ) atTop (𝓝 0) := by
  have hsum : Tendsto (fun d => ∑ j, P d (bad j d)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun j _ => hbad j)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun d => zero_le) ?_
  filter_upwards [hsub] with d hd
  exact (measure_mono hd).trans (measure_iUnion_fintype_le _ _)

end EllipsoidFitting

end

/-! ## `monotone` -/

section

/-!
# Monotonicity of the fitting probability in `m`

Fitting is inherited by sub-tuples (`HasEllipsoidFit.comp`), and the first `n` points of an
i.i.d. sample of size `m ≥ n` form an i.i.d. sample of size `n`. Hence `m ↦ fitProb d m` is
antitone and `m ↦ noFitProb d m` is monotone. The paper uses this monotone
coupling implicitly but never states it. Both `sharpened_threshold_positive` and
`sharpened_threshold_negative` build their witnesses at a single calibrated sample size and
reach all other `m` through it; on the refutation side it is indispensable (for
`m > d(d+1)/2` the Gram matrix `M` is singular and the dual witness is undefined).
-/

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

/-- `m ↦ fitProb d m` is antitone.

Paper: Monotonicity in m (never stated in the paper; paper-notes 2.4). -/
theorem fitProb_antitone (d : ℕ) : Antitone (fitProb d) := by
  intro n m h
  unfold fitProb
  rw [← (measurePreserving_comp_castLE (d := d) h).measure_preimage
    (measurableSet_hasEllipsoidFit d n).nullMeasurableSet]
  exact measure_mono fun v hv => HasEllipsoidFit.comp hv (Fin.castLE h)

/-- `m ↦ noFitProb d m` is monotone.

Paper: Monotonicity in m (never stated in the paper; paper-notes 2.4). -/
theorem noFitProb_monotone (d : ℕ) : Monotone (noFitProb d) := by
  intro n m h
  rw [noFitProb_eq, noFitProb_eq]
  exact tsub_le_tsub_left (fitProb_antitone d h) 1

end EllipsoidFitting

end
