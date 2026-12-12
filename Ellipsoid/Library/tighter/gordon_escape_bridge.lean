import Mathlib
import Ellipsoid.Library.tighter.gaussian_design
import Ellipsoid.Library.tighter.gordon_escape_compact

/-! # Bridge between `designMeasure E k` and coordinates -/

namespace EllipsoidFitting.TighterWindow

open MeasureTheory ProbabilityTheory Real WithLp
open scoped RealInnerProductSpace

lemma map_curry_symm_pi (ι κ : Type*) [Fintype ι] [Fintype κ] :
    Measure.map (MeasurableEquiv.curry ι κ ℝ).symm (Measure.pi fun _ : ι => stdGaussianOn κ) =
      stdGaussianOn (ι × κ) := by
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [MeasurableEquiv.map_apply]
  have e : (MeasurableEquiv.curry ι κ ℝ).symm ⁻¹' Set.univ.pi s =
      Set.univ.pi fun i => Set.univ.pi fun a => s (i, a) := by
    ext x
    simp [MeasurableEquiv.curry, Equiv.curry]
  rw [e, Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  rw [← Fintype.prod_prod_type']

lemma map_curry_stdGaussianOn (ι κ : Type*) [Fintype ι] [Fintype κ] :
    Measure.map (MeasurableEquiv.curry ι κ ℝ) (stdGaussianOn (ι × κ)) =
      Measure.pi fun _ : ι => stdGaussianOn κ := by
  rw [← map_curry_symm_pi, Measure.map_map (MeasurableEquiv.measurable _)
    (MeasurableEquiv.measurable _)]
  simp

section Bridge

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Coordinates in the standard orthonormal basis, as a measurable equivalence. -/
noncomputable def coordEquiv : (Fin (Module.finrank ℝ E) → ℝ) ≃ᵐ E :=
  ((EuclideanSpace.equiv (Fin (Module.finrank ℝ E)) ℝ).symm.trans
    (stdOrthonormalBasis ℝ E).repr.symm.toContinuousLinearEquiv).toHomeomorph.toMeasurableEquiv

variable {E}

lemma coordEquiv_apply (x : Fin (Module.finrank ℝ E) → ℝ) :
    coordEquiv E x = ∑ a, x a • stdOrthonormalBasis ℝ E a := by
  change (stdOrthonormalBasis ℝ E).repr.symm ((EuclideanSpace.equiv _ ℝ).symm x) = _
  rw [← OrthonormalBasis.sum_repr_symm]
  rfl

lemma stdGaussian_eq_map_coord :
    stdGaussian E = Measure.map (coordEquiv E) (stdGaussianOn (Fin (Module.finrank ℝ E))) := by
  rw [stdGaussian_eq_map_pi_orthonormalBasis (stdOrthonormalBasis ℝ E)]
  congr 1
  funext x
  rw [coordEquiv_apply]

variable (E) in
/-- Coordinates of a design, as a measurable equivalence. -/
noncomputable def designEquiv (k : ℕ) : (Fin k × Fin (Module.finrank ℝ E) → ℝ) ≃ᵐ (Fin k → E) :=
  (MeasurableEquiv.curry _ _ ℝ).trans (MeasurableEquiv.piCongrRight fun _ => coordEquiv E)

lemma designEquiv_apply {k : ℕ} (y : Fin k × Fin (Module.finrank ℝ E) → ℝ) (i : Fin k) :
    designEquiv E k y i = ∑ a, y (i, a) • stdOrthonormalBasis ℝ E a := by
  simp [designEquiv, MeasurableEquiv.piCongrRight, coordEquiv_apply]

/-- **The design in coordinates.** -/
theorem designMeasure_eq_map (k : ℕ) :
    designMeasure E k =
      Measure.map (designEquiv E k) (stdGaussianOn (Fin k × Fin (Module.finrank ℝ E))) := by
  have h1 : ⇑(designEquiv E k) =
      ⇑(MeasurableEquiv.piCongrRight fun _ : Fin k => coordEquiv E) ∘
        ⇑(MeasurableEquiv.curry (Fin k) (Fin (Module.finrank ℝ E)) ℝ) := rfl
  rw [h1, ← Measure.map_map (MeasurableEquiv.measurable _) (MeasurableEquiv.measurable _),
    map_curry_stdGaussianOn]
  have h2 := Measure.pi_map_pi (μ := fun _ : Fin k => stdGaussianOn (Fin (Module.finrank ℝ E)))
    (f := fun _ => coordEquiv E) (fun _ => (MeasurableEquiv.measurable _).aemeasurable)
  simp only [← stdGaussian_eq_map_coord] at h2
  unfold designMeasure
  rw [← h2]
  rfl

variable (E) in
/-- Coordinates of a set of vectors. -/
noncomputable def coordSet (T : Set E) : Set (Fin (Module.finrank ℝ E) → ℝ) :=
  (fun v a => ⟪stdOrthonormalBasis ℝ E a, v⟫) '' T

lemma coordSet_subset_unitSphere {T : Set E} (hT : ∀ v ∈ T, ‖v‖ = 1) :
    coordSet E T ⊆ unitSphere (Module.finrank ℝ E) := by
  rintro _ ⟨v, hv, rfl⟩
  show ∑ a, ⟪stdOrthonormalBasis ℝ E a, v⟫ ^ 2 = 1
  have h := (stdOrthonormalBasis ℝ E).repr.norm_map v
  rw [EuclideanSpace.norm_eq, hT v hv] at h
  simp only [OrthonormalBasis.repr_apply_apply, Real.norm_eq_abs, sq_abs] at h
  have := congrArg (· ^ 2) h
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), one_pow] at this
  exact this

lemma isCompact_coordSet {T : Set E} (hT : IsCompact T) : IsCompact (coordSet E T) :=
  hT.image (by fun_prop)

lemma inner_coordEquiv (x : Fin (Module.finrank ℝ E) → ℝ) (v : E) :
    ⟪coordEquiv E x, v⟫ = ∑ a, x a * ⟪stdOrthonormalBasis ℝ E a, v⟫ := by
  rw [coordEquiv_apply, sum_inner]
  simp [real_inner_smul_left]

theorem gaussWidth_eq (T : Set E) :
    gaussWidth T = ∫ g, supOn (coordSet E T) g ∂stdGaussianOn (Fin (Module.finrank ℝ E)) := by
  unfold gaussWidth
  rw [stdGaussian_eq_map_coord, integral_map_equiv]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [supOn, coordSet, Set.image_image, inner_coordEquiv]

end Bridge

end EllipsoidFitting.TighterWindow
