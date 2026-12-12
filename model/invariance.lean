import definitions

/-!
# Invariance

This module collects the following parts, each in its own section:

- `gaussian_sample_event`: Events holding with high probability for Gaussian sample-size sequences
- `basic`: Basic facts about the random model
- `measurable`: Measurability of the fitting event
- `invariance`: Invariances of the fitting property and equivalent random models
-/

/-! ## `gaussian_sample_event` -/

section

/-! # Events holding with high probability for Gaussian sample-size sequences -/

open Filter Topology MeasureTheory
namespace EllipsoidFitting

/-- The probability of failure of a dimension-dependent Gaussian sample event tends to zero. -/
def GaussianSampleGood {m : ℕ → ℕ} (e : (d : ℕ) → (Fin (m d) → Fin d → ℝ) → Prop) : Prop :=
  Tendsto (fun d => gaussianSample d (m d) {v | ¬ e d v}) atTop (𝓝 0)

theorem GaussianSampleGood.and {m : ℕ → ℕ} {e f : (d : ℕ) → (Fin (m d) → Fin d → ℝ) → Prop}
    (he : GaussianSampleGood e) (hf : GaussianSampleGood f) : GaussianSampleGood (fun d v => e d v ∧ f d v) := by
  have h := he.add hf
  rw [zero_add] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h (Eventually.of_forall fun _ => zero_le)
  apply Eventually.of_forall
  intro d
  apply le_trans (measure_mono ?_) (measure_union_le {v | ¬e d v} {v | ¬f d v})
  intro v hv
  by_cases he : e d v
  · exact Or.inr fun hf => hv ⟨he,hf⟩
  · exact Or.inl he

theorem GaussianSampleGood.mono {m : ℕ → ℕ} {e f : (d : ℕ) → (Fin (m d) → Fin d → ℝ) → Prop}
    (he : GaussianSampleGood e) (h : ∀ᶠ d in atTop, ∀ v, e d v → f d v) : GaussianSampleGood f := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he (Eventually.of_forall fun _ => zero_le)
  exact h.mono (fun d hd => measure_mono fun v hv => fun hgood => hv (hd v hgood))

end EllipsoidFitting

end

/-! ## `basic` -/

section

/-!
# Basic facts about the random model

The Gaussian laws of `definitions.lean` are probability measures, and `noFitProb` is the
probability of the complementary event (no fitting ellipsoid).
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace EllipsoidFitting

instance (d : ℕ) : IsProbabilityMeasure (gaussianPoint d) := by
  unfold gaussianPoint; infer_instance

instance (d m : ℕ) : IsProbabilityMeasure (gaussianSample d m) := by
  unfold gaussianSample; infer_instance

/-- The probability that `m` i.i.d. `𝒩(0, I_d / d)` points in `ℝᵈ` do **not** lie on any
common centered ellipsoid. -/
noncomputable def noFitProb (d m : ℕ) : ℝ≥0∞ :=
  gaussianSample d m {v | ¬ HasEllipsoidFit v}

end EllipsoidFitting

end

/-! ## `measurable` -/

section

/-!
# Measurability of the fitting event

The event `{v | HasEllipsoidFit v}` is the projection of the closed set
`{(v, Λ) | Λ ⪰ 0, ∀ i, vᵢᵀ Λ vᵢ = 1}`; the ambient space is σ-compact, so the projection is
σ-compact, hence Borel. Consequently `noFitProb = 1 − fitProb`.

## Main statements

* `measurableSet_hasEllipsoidFit`, `measurableSet_not_hasEllipsoidFit`
* `noFitProb_eq : noFitProb d m = 1 - fitProb d m`
* `tendsto_noFitProb_one_iff`
-/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace EllipsoidFitting

variable {d m : ℕ}

/-- `Mat d` (with the product topology) is σ-compact. -/
instance instSigmaCompactSpaceMat : SigmaCompactSpace (Mat d) :=
  inferInstanceAs (SigmaCompactSpace (Fin d → Fin d → ℝ))

/-- σ-compact sets in a Hausdorff space with opens-measurable σ-algebra are measurable. -/
private theorem isSigmaCompact_measurableSet {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [T2Space X] {s : Set X}
    (hs : IsSigmaCompact s) : MeasurableSet s := by
  obtain ⟨K, hK, rfl⟩ := hs
  exact MeasurableSet.iUnion fun n => (hK n).measurableSet

/-- The fitting event is (Borel) measurable.

Paper: Measurability of the fit event, implicit in Theorems 1.1/1.2. -/
theorem measurableSet_hasEllipsoidFit (d m : ℕ) :
    MeasurableSet {v : Fin m → Fin d → ℝ | HasEllipsoidFit v} := by
  set C : Set ((Fin m → Fin d → ℝ) × Mat d) :=
    {p | p.2.PosSemidef} ∩ ⋂ i, {p | p.1 i ⬝ᵥ (p.2 *ᵥ p.1 i) = 1} with hC
  have hCc : IsClosed C := by
    refine IsClosed.inter (Matrix.posSemidef_is_closed.preimage continuous_snd)
      (isClosed_iInter fun i => isClosed_eq ?_ continuous_const)
    have h1 : Continuous fun p : (Fin m → Fin d → ℝ) × Mat d => p.1 i :=
      (continuous_apply i).comp continuous_fst
    exact h1.dotProduct (continuous_snd.matrix_mulVec h1)
  have hS : {v : Fin m → Fin d → ℝ | HasEllipsoidFit v} = Prod.fst '' C := by
    ext v
    simp [HasEllipsoidFit, IsFittingEllipsoid, hC]
  rw [hS]
  exact isSigmaCompact_measurableSet
    ((isSigmaCompact_univ.of_isClosed_subset hCc (Set.subset_univ _)).image continuous_fst)

/-- The non-fitting event is measurable. -/
theorem measurableSet_not_hasEllipsoidFit (d m : ℕ) :
    MeasurableSet {v : Fin m → Fin d → ℝ | ¬ HasEllipsoidFit v} :=
  (measurableSet_hasEllipsoidFit d m).compl

/-- `noFitProb = 1 − fitProb`. -/
theorem noFitProb_eq (d m : ℕ) : noFitProb d m = 1 - fitProb d m :=
  prob_compl_eq_one_sub (measurableSet_hasEllipsoidFit d m)

/-- `fitProb ≤ 1`. -/
theorem fitProb_le_one (d m : ℕ) : fitProb d m ≤ 1 := prob_le_one

/-- `noFitProb ≤ 1`. -/
theorem noFitProb_le_one (d m : ℕ) : noFitProb d m ≤ 1 := prob_le_one

/-- For a sequence `x` in `[0, 1] ⊆ ℝ≥0∞`, `1 - x → 1` iff `x → 0`. -/
private theorem tendsto_one_sub_iff_of_le_one {α : Type*} {l : Filter α} {x : α → ℝ≥0∞}
    (hx : ∀ a, x a ≤ 1) :
    Tendsto (fun a => 1 - x a) l (𝓝 1) ↔ Tendsto x l (𝓝 0) := by
  constructor
  · intro h
    have h' := ENNReal.Tendsto.sub tendsto_const_nhds h (Or.inl ENNReal.one_ne_top)
    simp only [tsub_self] at h'
    refine h'.congr fun a => ?_
    exact ENNReal.sub_sub_cancel ENNReal.one_ne_top (hx a)
  · intro h
    have h' := ENNReal.Tendsto.sub tendsto_const_nhds h (Or.inl ENNReal.one_ne_top)
    simpa only [tsub_zero] using h'

/-- The no-fit probability tends to `1` iff the fit probability tends to `0`. -/
theorem tendsto_noFitProb_one_iff (m : ℕ → ℕ) :
    Tendsto (fun d => noFitProb d (m d)) atTop (𝓝 1) ↔
      Tendsto (fun d => fitProb d (m d)) atTop (𝓝 0) := by
  simp_rw [noFitProb_eq]
  exact tendsto_one_sub_iff_of_le_one fun d => fitProb_le_one d (m d)

/-- The fit probability tends to `1` iff the no-fit probability tends to `0`. -/
theorem tendsto_fitProb_one_iff (m : ℕ → ℕ) :
    Tendsto (fun d => fitProb d (m d)) atTop (𝓝 1) ↔
      Tendsto (fun d => noFitProb d (m d)) atTop (𝓝 0) := by
  have h : ∀ d, fitProb d (m d) = 1 - noFitProb d (m d) := fun d => by
    rw [noFitProb_eq, ENNReal.sub_sub_cancel ENNReal.one_ne_top (fitProb_le_one d (m d))]
  simp_rw [h]
  exact tendsto_one_sub_iff_of_le_one fun d => noFitProb_le_one d (m d)

end EllipsoidFitting

end

/-! ## `invariance` -/

section

/-!
# Invariances of the fitting property and equivalent random models

* Fitting is invariant under nonzero scaling, and the symmetry requirement in `PosSemidef`
  costs nothing.
* Hence `fitProb` can be computed with i.i.d. *standard* Gaussian points (intro.tex:5 says
  "standard normal", while intro.tex:155 uses `𝒩(0, I_d/d)`), or in the literal multivariate
  model `gaussianSampleE` on `EuclideanSpace` (intro.tex:155, 164).
-/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace EllipsoidFitting

variable {d m : ℕ}

/-! ### Invariances of the fitting property -/

/-- Transport along a linear map, valid for *any* `B`: if the points `B vᵢ` lie on the
ellipsoid `Λ`, then the points `vᵢ` lie on `Bᵀ Λ B`. -/
private theorem hasEllipsoidFit_of_mulVec (B : Mat d) {v : Fin m → Fin d → ℝ}
    (h : HasEllipsoidFit (fun i => B *ᵥ v i)) : HasEllipsoidFit v := by
  obtain ⟨Λ, hΛ, hfit⟩ := h
  refine ⟨Bᵀ * Λ * B, ?_, fun i => ?_⟩
  · simpa only [conjTranspose_eq_transpose_of_trivial] using hΛ.conjTranspose_mul_mul_same B
  · have h1 := hfit i
    rwa [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-- Scale invariance: `HasEllipsoidFit (c • v) ↔ HasEllipsoidFit v` for `c ≠ 0`
(`Λ ↦ Λ / c²`). -/
theorem hasEllipsoidFit_smul_iff {c : ℝ} (hc : c ≠ 0) (v : Fin m → Fin d → ℝ) :
    HasEllipsoidFit (c • v) ↔ HasEllipsoidFit v := by
  have hv : ∀ (a : ℝ) (w : Fin m → Fin d → ℝ), a • w = fun i => (a • (1 : Mat d)) *ᵥ w i := by
    intro a w
    funext i
    rw [smul_mulVec, one_mulVec, Pi.smul_apply]
  refine ⟨fun h => hasEllipsoidFit_of_mulVec (c • (1 : Mat d)) (by rwa [← hv]),
    fun h => hasEllipsoidFit_of_mulVec (c⁻¹ • (1 : Mat d)) ?_⟩
  rwa [← hv, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- Symmetrization: requiring `Λ` to be symmetric costs nothing, since `(Λ + Λᵀ)/2` has the same
quadratic form.

Paper: Faithfulness check: symmetric Λ ⪰ 0 is the same notion as xᵀΛx ≥ 0. -/
theorem hasEllipsoidFit_iff_nonsymm (v : Fin m → Fin d → ℝ) :
    HasEllipsoidFit v ↔ ∃ Λ : Mat d, (∀ x : Fin d → ℝ, 0 ≤ x ⬝ᵥ (Λ *ᵥ x)) ∧
      ∀ i, v i ⬝ᵥ (Λ *ᵥ v i) = 1 := by
  constructor
  · rintro ⟨Λ, hΛ, hfit⟩
    exact ⟨Λ, fun x => by simpa only [star_trivial] using hΛ.dotProduct_mulVec_nonneg x, hfit⟩
  · rintro ⟨Λ, hΛ, hfit⟩
    have key : ∀ x : Fin d → ℝ,
        x ⬝ᵥ (((2 : ℝ)⁻¹ • (Λ + Λᵀ)) *ᵥ x) = x ⬝ᵥ (Λ *ᵥ x) := by
      intro x
      rw [smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add, dotProduct_mulVec x Λᵀ,
        vecMul_transpose, dotProduct_comm (Λ *ᵥ x) x, smul_eq_mul]
      ring
    refine ⟨(2 : ℝ)⁻¹ • (Λ + Λᵀ), PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_,
      fun i => by rw [key]; exact hfit i⟩
    · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_smul, transpose_add,
        transpose_transpose, add_comm]
    · intro x
      rw [star_trivial, key]
      exact hΛ x

/-- `𝒩(0, I_d / d)` is the image of `𝒩(0, I_d)` under `x ↦ x / √d` (for every `d`; at `d = 0`
both sides are the Dirac mass at `0`). -/
theorem gaussianPoint_eq_map_smul :
    gaussianPoint d = (Measure.pi fun _ : Fin d => gaussianReal 0 1).map
      (fun x => (Real.sqrt d)⁻¹ • x) := by
  have hf : (fun x : Fin d → ℝ => (Real.sqrt d)⁻¹ • x) =
      fun x i => (fun y : ℝ => (Real.sqrt d)⁻¹ * y) (x i) := by
    funext x i
    rfl
  rw [hf, Measure.pi_map_pi (fun _ => by fun_prop)]
  unfold gaussianPoint
  congr 1
  funext i
  rw [gaussianReal_map_const_mul]
  congr 1
  · simp
  · ext
    simp [inv_pow, Real.sq_sqrt (Nat.cast_nonneg d)]

/-- The fitting probability under i.i.d. *standard* Gaussian points equals `fitProb`
(intro.tex:5).

Paper: Faithfulness check: "standard normal" (intro.tex:5) and 𝒩(0, I_d/d) (intro.tex:155) give the same theorem. -/
theorem fitProb_eq_std (hd : 0 < d) (m : ℕ) :
    fitProb d m = (Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin d => gaussianReal 0 1)
      {v | HasEllipsoidFit v} := by
  have hc : (Real.sqrt d)⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_ne_zero'.mpr (by exact_mod_cast hd))
  have hpt : (fun _ : Fin m => gaussianPoint d) = fun _ : Fin m =>
      (Measure.pi fun _ : Fin d => gaussianReal 0 1).map (fun x => (Real.sqrt d)⁻¹ • x) := by
    funext _
    exact gaussianPoint_eq_map_smul
  unfold fitProb gaussianSample
  rw [hpt, ← Measure.pi_map_pi (fun _ => by fun_prop),
    Measure.map_apply (by fun_prop) (measurableSet_hasEllipsoidFit d m)]
  congr 1
  ext v
  exact hasEllipsoidFit_smul_iff hc v

/-! ### The literal multivariate model on `EuclideanSpace` -/

/-- The literal model: the law of `m` i.i.d. multivariate normal vectors `𝒩(0, I_d / d)` on
`EuclideanSpace ℝ (Fin d)`, using Mathlib's `multivariateGaussian` (intro.tex:155,164). It agrees
with `gaussianSample` (see `fitProb_eq_euclidean`).

Paper: Literal form of the sample law (intro.tex:155,164) on EuclideanSpace. -/
noncomputable def gaussianSampleE (d m : ℕ) : Measure (Fin m → EuclideanSpace ℝ (Fin d)) :=
  Measure.pi fun _ : Fin m =>
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) ((d : ℝ)⁻¹ • (1 : Mat d))

section euclidean

open WithLp
open scoped MatrixOrder

/-- `√(c • 1) = √c • 1` for real matrices and `c ≥ 0`. -/
private theorem cfc_sqrt_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ℝ) (hc : 0 ≤ c) :
    CFC.sqrt (c • (1 : Matrix ι ι ℝ)) = Real.sqrt c • (1 : Matrix ι ι ℝ) := by
  refine CFC.sqrt_unique ?_ ?_
  · rw [smul_mul_smul, one_mul, ← Real.sqrt_mul hc, Real.sqrt_mul_self hc]
  · exact (PosSemidef.one.smul (Real.sqrt_nonneg c)).nonneg

/-- `𝒩(0, c I)` is the law of `√c • Z` for `Z ∼ 𝒩(0, I)`. -/
private theorem multivariateGaussian_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) (hc : 0 ≤ c) :
    multivariateGaussian (0 : EuclideanSpace ℝ ι) (c • 1) =
      (stdGaussian (EuclideanSpace ℝ ι)).map (fun x => Real.sqrt c • x) := by
  rw [multivariateGaussian, cfc_sqrt_smul_one c hc]
  congr 1
  funext x
  simp only [zero_add, map_smul, map_one]
  rfl

/-- i.i.d. `𝒩(0, v)` coordinates, transported to `EuclideanSpace`, give `𝒩(0, v I)`. -/
private theorem map_pi_gaussianReal_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ℝ≥0) :
    (Measure.pi (fun _ : ι => gaussianReal 0 v)).map (toLp 2) =
      multivariateGaussian (0 : EuclideanSpace ℝ ι) ((v : ℝ) • 1) := by
  rw [multivariateGaussian_smul_one (ι := ι) (v : ℝ) v.2, ← map_pi_eq_stdGaussian,
    Measure.map_map (by fun_prop) (by fun_prop)]
  have : (fun x : EuclideanSpace ℝ ι => Real.sqrt v • x) ∘ (toLp 2 : (ι → ℝ) → _) =
      (toLp 2) ∘ (fun x : ι → ℝ => fun i => Real.sqrt v * x i) := by
    funext x; rfl
  rw [this, ← Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  rw [Measure.pi_map_pi (fun i => by fun_prop)]
  congr 1
  funext i
  rw [gaussianReal_map_const_mul]
  congr 1
  · simp
  · ext; simp

/-- `gaussianSampleE d m` is the image of `gaussianSample d m` under the coordinatewise
identification `(Fin d → ℝ) ≃ EuclideanSpace ℝ (Fin d)`. -/
private theorem gaussianSampleE_eq_map (d m : ℕ) :
    gaussianSampleE d m = (gaussianSample d m).map (fun v i => toLp 2 (v i)) := by
  unfold gaussianSampleE gaussianSample
  rw [Measure.pi_map_pi (fun _ => by fun_prop)]
  congr 1
  funext i
  unfold gaussianPoint
  rw [map_pi_gaussianReal_eq]
  simp

/-- Transfer of measurable events from `gaussianSample` to `gaussianSampleE`. -/
private theorem gaussianSampleE_preimage (d m : ℕ) {S : Set (Fin m → Fin d → ℝ)}
    (hS : MeasurableSet S) :
    gaussianSampleE d m {v | (fun i => (v i).ofLp) ∈ S} = gaussianSample d m S := by
  rw [gaussianSampleE_eq_map, Measure.map_apply (by fun_prop)]
  · rfl
  · exact hS.preimage (by fun_prop)

/-- The literal model: the fitting probability for `m` i.i.d. `multivariateGaussian 0 (I_d/d)`
vectors in `EuclideanSpace ℝ (Fin d)` equals `fitProb d m` (intro.tex:155, 164).

Paper: Faithfulness check for the sample law (intro.tex:155,164). -/
theorem fitProb_eq_euclidean (d m : ℕ) :
    gaussianSampleE d m {v | HasEllipsoidFit (fun i => (v i).ofLp)} = fitProb d m :=
  gaussianSampleE_preimage d m (measurableSet_hasEllipsoidFit d m)

/-- The literal model, complementary event.

Paper: Faithfulness check for the sample law (intro.tex:155,164). -/
theorem noFitProb_eq_euclidean (d m : ℕ) :
    gaussianSampleE d m {v | ¬ HasEllipsoidFit (fun i => (v i).ofLp)} = noFitProb d m :=
  gaussianSampleE_preimage d m (measurableSet_not_hasEllipsoidFit d m)

end euclidean

end EllipsoidFitting

end
