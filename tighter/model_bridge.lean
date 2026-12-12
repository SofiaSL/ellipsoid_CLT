import Mathlib
import model.monotone

/-!
# Model bridge: standard Gaussian points versus the repository model

The repository samples `vᵢ ∼ 𝒩(0, I_d / d)` (`gaussianPoint`, coordinates of variance `1 / d`).
The KS papers and the tighter-window prose use standard points `gᵢ ∼ 𝒩(0, I_d)`. Since
`vᵢ = gᵢ / √d` in law and the fitting event is invariant under a common nonzero rescaling of all
points (`Λ ↦ c⁻² Λ`), the two fitting probabilities coincide for every `d` and `m`.

## Main statements

* `hasEllipsoidFit_smul_iff`: `HasEllipsoidFit (c • v) ↔ HasEllipsoidFit v` for `c ≠ 0`.
* `gaussianSample_eq_map_smul`: `gaussianSample d m` is the pushforward of `stdGaussianSample d m`
  under `v ↦ (√d)⁻¹ • v`.
* `fitProb_eq_stdFitProb`, `noFitProb_eq_stdNoFitProb`: equality of the probabilities, all `d, m`.
-/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace EllipsoidFitting.TighterWindow

open EllipsoidFitting

variable {d m : ℕ}

/-- The standard Gaussian law `𝒩(0, I_d)` on `ℝᵈ` (coordinates i.i.d. `𝒩(0, 1)`). -/
noncomputable def stdGaussianPoint (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ : Fin d => gaussianReal 0 1

/-- The law of `m` i.i.d. standard Gaussian points in `ℝᵈ`. -/
noncomputable def stdGaussianSample (d m : ℕ) : Measure (Fin m → Fin d → ℝ) :=
  Measure.pi fun _ : Fin m => stdGaussianPoint d

/-- Fit probability for `m` i.i.d. `𝒩(0, I_d)` points (the KS normalization). -/
noncomputable def stdFitProb (d m : ℕ) : ℝ≥0∞ :=
  stdGaussianSample d m {v | HasEllipsoidFit v}

/-- No-fit probability for `m` i.i.d. `𝒩(0, I_d)` points. -/
noncomputable def stdNoFitProb (d m : ℕ) : ℝ≥0∞ :=
  stdGaussianSample d m {v | ¬ HasEllipsoidFit v}

instance (d : ℕ) : IsProbabilityMeasure (stdGaussianPoint d) := by
  unfold stdGaussianPoint; infer_instance

instance (d m : ℕ) : IsProbabilityMeasure (stdGaussianSample d m) := by
  unfold stdGaussianSample; infer_instance

/-- Quadratic form of a rescaled vector. -/
theorem dotProduct_smul_mulVec_smul (c : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    (c • x) ⬝ᵥ (A *ᵥ (c • x)) = c ^ 2 * (x ⬝ᵥ (A *ᵥ x)) := by
  rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  ring

/-- If `Λ` fits `v`, then `c⁻² Λ` fits `c • v` (for `c ≠ 0`). -/
theorem isFittingEllipsoid_smul {Λ : Matrix (Fin d) (Fin d) ℝ} {v : Fin m → Fin d → ℝ}
    (h : IsFittingEllipsoid Λ v) {c : ℝ} (hc : c ≠ 0) :
    IsFittingEllipsoid ((c ^ 2)⁻¹ • Λ) (fun i => c • v i) := by
  refine ⟨h.1.smul (inv_nonneg.mpr (sq_nonneg c)), fun i => ?_⟩
  rw [dotProduct_smul_mulVec_smul, smul_mulVec, dotProduct_smul, smul_eq_mul, h.2 i]
  field_simp

/-- Fitting is invariant under a common nonzero rescaling of all points. -/
theorem hasEllipsoidFit_smul_iff {v : Fin m → Fin d → ℝ} {c : ℝ} (hc : c ≠ 0) :
    HasEllipsoidFit (fun i => c • v i) ↔ HasEllipsoidFit v := by
  constructor
  · rintro ⟨Λ, hΛ⟩
    have := isFittingEllipsoid_smul hΛ (inv_ne_zero hc)
    exact ⟨_, by simpa [smul_smul, inv_mul_cancel₀ hc] using this⟩
  · rintro ⟨Λ, hΛ⟩
    exact ⟨_, isFittingEllipsoid_smul hΛ hc⟩

/-- The rescaling `v ↦ c • v` of a whole sample. -/
def sampleSmul (c : ℝ) (v : Fin m → Fin d → ℝ) : Fin m → Fin d → ℝ := fun i => c • v i

theorem measurable_sampleSmul (c : ℝ) : Measurable (sampleSmul (d := d) (m := m) c) := by
  unfold sampleSmul
  fun_prop

/-- For `d = 0` every sample is the zero sample, so rescaling by `(√0)⁻¹ = 0` changes nothing;
for `d > 0` the factor `(√d)⁻¹` is nonzero. Hence the preimage of the fitting event under the
rescaling is the fitting event itself, for every `d`. -/
theorem sampleSmul_preimage_fit (d m : ℕ) :
    sampleSmul (d := d) (m := m) (Real.sqrt d)⁻¹ ⁻¹' {v | HasEllipsoidFit v} =
      {v | HasEllipsoidFit v} := by
  ext v
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have : sampleSmul (Real.sqrt ((0 : ℕ) : ℝ))⁻¹ v = v := by
      funext i j; exact j.elim0
    rw [this]
  · exact hasEllipsoidFit_smul_iff
      (inv_ne_zero (Real.sqrt_ne_zero'.mpr (by exact_mod_cast hd)))

/-- `gaussianSample d m` is the image of the standard Gaussian sample under `v ↦ (√d)⁻¹ • v`. -/
theorem gaussianSample_eq_map_smul (d m : ℕ) :
    gaussianSample d m = (stdGaussianSample d m).map (sampleSmul (Real.sqrt d)⁻¹) := by
  have hf : sampleSmul (d := d) (m := m) (Real.sqrt d)⁻¹ =
      fun v i => (fun x : Fin d → ℝ => (Real.sqrt d)⁻¹ • x) (v i) := rfl
  rw [hf, stdGaussianSample, Measure.pi_map_pi (fun _ => by fun_prop)]
  unfold gaussianSample
  congr 1
  funext i
  rw [gaussianPoint_eq_map_smul]
  rfl

/-- The repository fit probability equals the standard-Gaussian (KS) fit probability, for all
`d` and `m`. -/
theorem fitProb_eq_stdFitProb (d m : ℕ) : fitProb d m = stdFitProb d m := by
  unfold fitProb stdFitProb
  rw [gaussianSample_eq_map_smul, Measure.map_apply (measurable_sampleSmul _)
    (measurableSet_hasEllipsoidFit d m), sampleSmul_preimage_fit]

/-- The same for the no-fit probability. -/
theorem noFitProb_eq_stdNoFitProb (d m : ℕ) : noFitProb d m = stdNoFitProb d m := by
  unfold noFitProb stdNoFitProb
  have hpre : sampleSmul (d := d) (m := m) (Real.sqrt d)⁻¹ ⁻¹' {v | ¬ HasEllipsoidFit v} =
      {v | ¬ HasEllipsoidFit v} := by
    have := congrArg (fun s => sᶜ) (sampleSmul_preimage_fit d m)
    simp only [← Set.preimage_compl] at this
    exact this
  have hmeas : MeasurableSet {v : Fin m → Fin d → ℝ | ¬ HasEllipsoidFit v} :=
    (measurableSet_hasEllipsoidFit d m).compl
  rw [gaussianSample_eq_map_smul, Measure.map_apply (measurable_sampleSmul _) hmeas, hpre]

/-- Event-level transfer: for any event `E` of standard samples, the repository probability of
its rescaled preimage equals the standard probability of `E`. Measurability of `E` is required. -/
theorem gaussianSample_preimage (d m : ℕ) {E : Set (Fin m → Fin d → ℝ)} (hE : MeasurableSet E) :
    gaussianSample d m (sampleSmul (Real.sqrt d) ⁻¹' E) =
      stdGaussianSample d m (sampleSmul (Real.sqrt d) ∘ sampleSmul (Real.sqrt d)⁻¹ ⁻¹' E) := by
  rw [gaussianSample_eq_map_smul, Measure.map_apply (measurable_sampleSmul _)
    ((measurable_sampleSmul _) hE), Set.preimage_comp]

/-- For `d > 0`, `√d • ((√d)⁻¹ • v) = v`, so the composite in `gaussianSample_preimage` is the
identity: the repository probability of `{v | √d • v ∈ E}` is the standard probability of `E`. -/
theorem gaussianSample_preimage_of_pos {d : ℕ} (hd : 0 < d) (m : ℕ)
    {E : Set (Fin m → Fin d → ℝ)} (hE : MeasurableSet E) :
    gaussianSample d m (sampleSmul (Real.sqrt d) ⁻¹' E) = stdGaussianSample d m E := by
  rw [gaussianSample_preimage d m hE]
  congr 1
  have hs : Real.sqrt d ≠ 0 := Real.sqrt_ne_zero'.mpr (by exact_mod_cast hd)
  ext v
  have : sampleSmul (Real.sqrt d) (sampleSmul (Real.sqrt d)⁻¹ v) = v := by
    funext i; simp [sampleSmul, smul_smul, mul_inv_cancel₀ hs]
  simp [this]

/-- The standard fit probability is antitone in `m`. -/
theorem stdFitProb_antitone (d : ℕ) : Antitone (stdFitProb d) := by
  intro n m h
  rw [← fitProb_eq_stdFitProb, ← fitProb_eq_stdFitProb]
  exact fitProb_antitone d h

/-- Limits transfer verbatim between the two models. -/
theorem tendsto_fitProb_iff_std (m : ℕ → ℕ) (x : ℝ≥0∞) :
    Tendsto (fun d => fitProb d (m d)) atTop (𝓝 x) ↔
      Tendsto (fun d => stdFitProb d (m d)) atTop (𝓝 x) := by
  simp_rw [fitProb_eq_stdFitProb]

end EllipsoidFitting.TighterWindow
