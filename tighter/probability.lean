import Mathlib
import model.monotone
import tighter.model_bridge

/-!
# Event-to-probability transfer for the actual model

* `tendsto_fitProb_one_of_subset`: if eventually `E d ⊆ {fit}` and `P((E d)ᶜ) → 0`, then
  `fitProb → 1`; `tendsto_fitProb_one_of_subset'` uses `P(E d) → 1` instead. No measurability of
  `E d` is required (outer measure monotonicity).
* `tendsto_fitProb_zero_of_subset`: if eventually `E d ⊆ {no fit}` and `P((E d)ᶜ) → 0`, then
  `fitProb → 0`; the primed version uses `P(E d) → 1` (measurability of the fit event is used, via
  `noFitProb_eq`, but not of `E d`).
* The same four statements for i.i.d. standard Gaussian points (`std*`), transported by
  `fitProb_eq_stdFitProb`.
* `gaussianSample_exists_zero_eq_zero`, `stdGaussianSample_exists_zero_eq_zero`: for `d > 0` the
  event that some point is exactly zero is null; `gaussianSampleGood_ne_zero` packages this.
* Monotone extension: `tendsto_fitProb_one_of_eventually_le`,
  `tendsto_fitProb_zero_of_eventually_ge`.
* `RelativeWindowSpec f` (the handoff's `RelativeWindow` predicate, with `μ_d = d(d+1)/4`) and
  `relativeWindowSpec_of_endpoints`: it suffices to prove the two limits at
  `⌊(1 − f) μ_d⌋₊` and `⌈(1 + f) μ_d⌉₊`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace EllipsoidFitting.TighterWindow

open EllipsoidFitting

/-! ### SAT side -/

/-- If eventually `E d` forces a fit and `P((E d)ᶜ) → 0`, then `fitProb → 1`. -/
theorem tendsto_fitProb_one_of_subset {m : ℕ → ℕ} (E : (d : ℕ) → Set (Fin (m d) → Fin d → ℝ))
    (hsub : ∀ᶠ d in atTop, E d ⊆ {v | HasEllipsoidFit v})
    (hE : Tendsto (fun d => gaussianSample d (m d) (E d)ᶜ) atTop (𝓝 0)) :
    Tendsto (fun d => fitProb d (m d)) atTop (𝓝 1) := by
  rw [tendsto_fitProb_one_iff]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hE
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hsub] with d hd
  exact measure_mono fun v hv hvE => hv (hd hvE)

/-- If eventually `E d` forces a fit and `P(E d) → 1`, then `fitProb → 1`. -/
theorem tendsto_fitProb_one_of_subset' {m : ℕ → ℕ} (E : (d : ℕ) → Set (Fin (m d) → Fin d → ℝ))
    (hsub : ∀ᶠ d in atTop, E d ⊆ {v | HasEllipsoidFit v})
    (hE : Tendsto (fun d => gaussianSample d (m d) (E d)) atTop (𝓝 1)) :
    Tendsto (fun d => fitProb d (m d)) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hE tendsto_const_nhds ?_
    (Eventually.of_forall fun d => fitProb_le_one d (m d))
  filter_upwards [hsub] with d hd
  exact measure_mono hd

/-- Version with the existing `GaussianSampleGood` predicate. -/
theorem tendsto_fitProb_one_of_good {m : ℕ → ℕ} {e : (d : ℕ) → (Fin (m d) → Fin d → ℝ) → Prop}
    (he : GaussianSampleGood e) (h : ∀ᶠ d in atTop, ∀ v, e d v → HasEllipsoidFit v) :
    Tendsto (fun d => fitProb d (m d)) atTop (𝓝 1) :=
  tendsto_fitProb_one_of_subset (fun d => {v | e d v}) (h.mono fun _ hd v hv => hd v hv) he

/-! ### UNSAT side -/

/-- If eventually `E d` excludes fits and `P((E d)ᶜ) → 0`, then `fitProb → 0`. -/
theorem tendsto_fitProb_zero_of_subset {m : ℕ → ℕ} (E : (d : ℕ) → Set (Fin (m d) → Fin d → ℝ))
    (hsub : ∀ᶠ d in atTop, E d ⊆ {v | ¬ HasEllipsoidFit v})
    (hE : Tendsto (fun d => gaussianSample d (m d) (E d)ᶜ) atTop (𝓝 0)) :
    Tendsto (fun d => fitProb d (m d)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hE
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hsub] with d hd
  exact measure_mono fun v hv hvE => hd hvE hv

/-- If eventually `E d` excludes fits and `P(E d) → 1`, then `fitProb → 0`. -/
theorem tendsto_fitProb_zero_of_subset' {m : ℕ → ℕ} (E : (d : ℕ) → Set (Fin (m d) → Fin d → ℝ))
    (hsub : ∀ᶠ d in atTop, E d ⊆ {v | ¬ HasEllipsoidFit v})
    (hE : Tendsto (fun d => gaussianSample d (m d) (E d)) atTop (𝓝 1)) :
    Tendsto (fun d => fitProb d (m d)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun d => 1 - gaussianSample d (m d) (E d)) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.sub tendsto_const_nhds hE (Or.inl ENNReal.one_ne_top)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hsub] with d hd
  have hfit : fitProb d (m d) = 1 - noFitProb d (m d) := by
    rw [noFitProb_eq, ENNReal.sub_sub_cancel ENNReal.one_ne_top (fitProb_le_one d (m d))]
  rw [hfit]
  exact tsub_le_tsub_left (measure_mono hd) 1

/-! ### Standard Gaussian (KS) versions -/

theorem tendsto_stdFitProb_iff (m : ℕ → ℕ) (x : ℝ≥0∞) :
    Tendsto (fun d => stdFitProb d (m d)) atTop (𝓝 x) ↔
      Tendsto (fun d => fitProb d (m d)) atTop (𝓝 x) :=
  (tendsto_fitProb_iff_std m x).symm

theorem stdFitProb_le_one (d m : ℕ) : stdFitProb d m ≤ 1 := prob_le_one

/-- SAT transfer for standard points: `E d ⊆ {fit}` eventually, `P_std((E d)ᶜ) → 0`. -/
theorem tendsto_fitProb_one_of_std_subset {m : ℕ → ℕ}
    (E : (d : ℕ) → Set (Fin (m d) → Fin d → ℝ))
    (hsub : ∀ᶠ d in atTop, E d ⊆ {v | HasEllipsoidFit v})
    (hE : Tendsto (fun d => stdGaussianSample d (m d) (E d)ᶜ) atTop (𝓝 0)) :
    Tendsto (fun d => fitProb d (m d)) atTop (𝓝 1) := by
  rw [tendsto_fitProb_one_iff]
  simp_rw [noFitProb_eq_stdNoFitProb]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hE
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hsub] with d hd
  exact measure_mono fun v hv hvE => hv (hd hvE)

/-- SAT transfer for standard points, `P_std(E d) → 1` form. -/
theorem tendsto_fitProb_one_of_std_subset' {m : ℕ → ℕ}
    (E : (d : ℕ) → Set (Fin (m d) → Fin d → ℝ))
    (hsub : ∀ᶠ d in atTop, E d ⊆ {v | HasEllipsoidFit v})
    (hE : Tendsto (fun d => stdGaussianSample d (m d) (E d)) atTop (𝓝 1)) :
    Tendsto (fun d => fitProb d (m d)) atTop (𝓝 1) := by
  rw [tendsto_fitProb_iff_std]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hE tendsto_const_nhds ?_
    (Eventually.of_forall fun d => stdFitProb_le_one d (m d))
  filter_upwards [hsub] with d hd
  exact measure_mono hd

/-- UNSAT transfer for standard points: `E d ⊆ {no fit}` eventually, `P_std((E d)ᶜ) → 0`. -/
theorem tendsto_fitProb_zero_of_std_subset {m : ℕ → ℕ}
    (E : (d : ℕ) → Set (Fin (m d) → Fin d → ℝ))
    (hsub : ∀ᶠ d in atTop, E d ⊆ {v | ¬ HasEllipsoidFit v})
    (hE : Tendsto (fun d => stdGaussianSample d (m d) (E d)ᶜ) atTop (𝓝 0)) :
    Tendsto (fun d => fitProb d (m d)) atTop (𝓝 0) := by
  rw [tendsto_fitProb_iff_std]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hE
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hsub] with d hd
  exact measure_mono fun v hv hvE => hd hvE hv

/-- UNSAT transfer for standard points, `P_std(E d) → 1` form. -/
theorem tendsto_fitProb_zero_of_std_subset' {m : ℕ → ℕ}
    (E : (d : ℕ) → Set (Fin (m d) → Fin d → ℝ))
    (hsub : ∀ᶠ d in atTop, E d ⊆ {v | ¬ HasEllipsoidFit v})
    (hE : Tendsto (fun d => stdGaussianSample d (m d) (E d)) atTop (𝓝 1)) :
    Tendsto (fun d => fitProb d (m d)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun d => 1 - stdGaussianSample d (m d) (E d)) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.sub tendsto_const_nhds hE (Or.inl ENNReal.one_ne_top)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hsub] with d hd
  have hfit : fitProb d (m d) = 1 - stdNoFitProb d (m d) := by
    rw [← noFitProb_eq_stdNoFitProb, noFitProb_eq,
      ENNReal.sub_sub_cancel ENNReal.one_ne_top (fitProb_le_one d (m d))]
  rw [hfit]
  exact tsub_le_tsub_left (measure_mono hd) 1

/-! ### Zero points are null -/

private theorem pi_exists_eq_zero_null {d : ℕ} (hd : 0 < d) (m : ℕ) (μ : Measure (Fin d → ℝ))
    (hμ : μ {x | x ⟨0, hd⟩ = 0} = 0) [SigmaFinite μ] :
    Measure.pi (fun _ : Fin m => μ) {v | ∃ i, v i = 0} = 0 := by
  have hsub : {v : Fin m → Fin d → ℝ | ∃ i, v i = 0} ⊆
      ⋃ i, Function.eval i ⁻¹' {x : Fin d → ℝ | x ⟨0, hd⟩ = 0} := by
    rintro v ⟨i, hi⟩
    exact Set.mem_iUnion.mpr ⟨i, by simp [hi]⟩
  refine measure_mono_null hsub (measure_iUnion_null fun i => ?_)
  exact Measure.pi_eval_preimage_null _ hμ

private theorem gaussianPi_coord_null {d : ℕ} {σ : ℝ≥0} (hσ : σ ≠ 0) (j : Fin d) :
    Measure.pi (fun _ : Fin d => gaussianReal 0 σ) {x | x j = 0} = 0 := by
  have := nullSingletonClass_gaussianReal (μ := 0) hσ
  exact Measure.pi_hyperplane _ j 0

/-- For `d > 0`, the event that some standard Gaussian point is exactly `0` is null. -/
theorem stdGaussianSample_exists_zero_eq_zero {d : ℕ} (hd : 0 < d) (m : ℕ) :
    stdGaussianSample d m {v | ∃ i, v i = 0} = 0 :=
  pi_exists_eq_zero_null hd m _ (gaussianPi_coord_null one_ne_zero _)

/-- For `d > 0`, the event that some repository Gaussian point is exactly `0` is null. -/
theorem gaussianSample_exists_zero_eq_zero {d : ℕ} (hd : 0 < d) (m : ℕ) :
    gaussianSample d m {v | ∃ i, v i = 0} = 0 :=
  pi_exists_eq_zero_null hd m _
    (gaussianPi_coord_null (inv_ne_zero (by exact_mod_cast hd.ne')) _)

/-- "All points nonzero" is a good event (failure probability eventually `0`). -/
theorem gaussianSampleGood_ne_zero (m : ℕ → ℕ) :
    GaussianSampleGood (m := m) (fun _ v => ∀ i, v i ≠ 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with d hd
  have : {v : Fin (m d) → Fin d → ℝ | ¬ ∀ i, v i ≠ 0} = {v | ∃ i, v i = 0} := by
    ext v; simp
  rw [this, gaussianSample_exists_zero_eq_zero hd]

/-- The standard-model analogue: the complement of "all points nonzero" has probability `0`
for `d > 0`. -/
theorem stdGaussianSample_not_ne_zero {d : ℕ} (hd : 0 < d) (m : ℕ) :
    stdGaussianSample d m {v | ∀ i, v i ≠ 0}ᶜ = 0 := by
  have : {v : Fin m → Fin d → ℝ | ∀ i, v i ≠ 0}ᶜ = {v | ∃ i, v i = 0} := by
    ext v; simp
  rw [this, stdGaussianSample_exists_zero_eq_zero hd]

/-! ### Monotone extension beyond the endpoints -/

/-- From a calibrated sequence `m₀` with `fitProb → 1` to every `m ≤ m₀` eventually. -/
theorem tendsto_fitProb_one_of_eventually_le {m m₀ : ℕ → ℕ}
    (h₀ : Tendsto (fun d => fitProb d (m₀ d)) atTop (𝓝 1)) (hle : ∀ᶠ d in atTop, m d ≤ m₀ d) :
    Tendsto (fun d => fitProb d (m d)) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₀ tendsto_const_nhds ?_
    (Eventually.of_forall fun d => fitProb_le_one d (m d))
  filter_upwards [hle] with d hd
  exact fitProb_antitone d hd

/-- From a calibrated sequence `m₀` with `fitProb → 0` to every `m ≥ m₀` eventually. -/
theorem tendsto_fitProb_zero_of_eventually_ge {m m₀ : ℕ → ℕ}
    (h₀ : Tendsto (fun d => fitProb d (m₀ d)) atTop (𝓝 0)) (hge : ∀ᶠ d in atTop, m₀ d ≤ m d) :
    Tendsto (fun d => fitProb d (m d)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₀
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hge] with d hd
  exact fitProb_antitone d hd

/-! ### The relative window predicate -/

/-- `μ_d = D/2 = d(d+1)/4`. -/
noncomputable def muDim (d : ℕ) : ℝ := (d : ℝ) * ((d : ℝ) + 1) / 4

/-- The handoff's `RelativeWindow(f)`: for every deterministic `n : ℕ → ℕ`, eventually
`n(d) ≤ (1 − f(d)) μ_d` implies `fitProb → 1`, and eventually `(1 + f(d)) μ_d ≤ n(d)` implies
`fitProb → 0`. (Named `RelativeWindowSpec` so as not to clash with the coordinator's final
predicate; it is intended to be definitionally the same statement.) -/
def RelativeWindowSpec (f : ℕ → ℝ) : Prop :=
  ∀ n : ℕ → ℕ,
    ((∀ᶠ d in atTop, (n d : ℝ) ≤ (1 - f d) * muDim d) →
      Tendsto (fun d => fitProb d (n d)) atTop (𝓝 1)) ∧
    ((∀ᶠ d in atTop, (1 + f d) * muDim d ≤ n d) →
      Tendsto (fun d => fitProb d (n d)) atTop (𝓝 0))

/-- It suffices to prove the limits at the two rounded endpoints `⌊(1 − f) μ_d⌋₊` and
`⌈(1 + f) μ_d⌉₊`. -/
theorem relativeWindowSpec_of_endpoints {f : ℕ → ℝ}
    (hlow : Tendsto (fun d => fitProb d ⌊(1 - f d) * muDim d⌋₊) atTop (𝓝 1))
    (hhigh : Tendsto (fun d => fitProb d ⌈(1 + f d) * muDim d⌉₊) atTop (𝓝 0)) :
    RelativeWindowSpec f := by
  intro n
  refine ⟨fun hn => tendsto_fitProb_one_of_eventually_le hlow ?_,
    fun hn => tendsto_fitProb_zero_of_eventually_ge hhigh ?_⟩
  · filter_upwards [hn] with d hd
    exact Nat.le_floor hd
  · filter_upwards [hn] with d hd
    exact Nat.ceil_le.mpr hd

/-- Conversely, `RelativeWindowSpec f` gives the two endpoint limits, provided the lower endpoint
argument is nonnegative eventually (so that the floor is attained). -/
theorem endpoints_of_relativeWindowSpec {f : ℕ → ℝ} (h : RelativeWindowSpec f)
    (hpos : ∀ᶠ d in atTop, 0 ≤ (1 - f d) * muDim d) :
    Tendsto (fun d => fitProb d ⌊(1 - f d) * muDim d⌋₊) atTop (𝓝 1) ∧
      Tendsto (fun d => fitProb d ⌈(1 + f d) * muDim d⌉₊) atTop (𝓝 0) := by
  refine ⟨(h _).1 ?_, (h _).2 (Eventually.of_forall fun d => Nat.le_ceil _)⟩
  filter_upwards [hpos] with d hd
  exact Nat.floor_le hd

end EllipsoidFitting.TighterWindow
