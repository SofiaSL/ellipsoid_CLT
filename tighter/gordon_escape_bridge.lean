import tighter.gordon_escape_compact
import tighter.gaussian_design

/-!
# Bridge between `designMeasure E k` and coordinates

With `b = stdOrthonormalBasis ℝ E` and `q = finrank ℝ E`:

* `coordEquiv E : (Fin q → ℝ) ≃ᵐ E`, `x ↦ ∑ a, x a • b a`, and
  `stdGaussian E = (stdGaussianOn (Fin q)).map (coordEquiv E)` (`stdGaussian_eq_map_coord`);
* `designEquiv E k : (Fin k × Fin q → ℝ) ≃ᵐ (Fin k → E)`, `y ↦ fun i => ∑ a, y (i, a) • b a`, and
  `designMeasure E k = (stdGaussianOn (Fin k × Fin q)).map (designEquiv E k)`
  (`designMeasure_eq_map`, and `designMeasure_eq_map'` with the explicit function);
* `gaussNormMean_eq : gaussNormMean k = ∫ g, supOn (unitSphere k) g ∂stdGaussianOn (Fin k)`;
* `gaussWidth_eq : gaussWidth T = ∫ g, supOn (coordSet T) g ∂stdGaussianOn (Fin q)` with
  `coordSet T = (fun v a => ⟪b a, v⟫) '' T`.
-/

namespace EllipsoidFitting.TighterWindow

open MeasureTheory ProbabilityTheory Real WithLp
open scoped RealInnerProductSpace

/-! ### Products of standard Gaussians -/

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

lemma coe_designEquiv (k : ℕ) :
    ⇑(designEquiv E k) = fun y i => ∑ a, y (i, a) • stdOrthonormalBasis ℝ E a :=
  funext fun y => funext fun i => designEquiv_apply y i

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

theorem designMeasure_eq_map' (k : ℕ) :
    designMeasure E k = (stdGaussianOn (Fin k × Fin (Module.finrank ℝ E))).map
      (fun y i => ∑ a, y (i, a) • stdOrthonormalBasis ℝ E a) := by
  rw [designMeasure_eq_map, coe_designEquiv]

theorem designMeasure_apply (k : ℕ) (S : Set (Fin k → E)) :
    designMeasure E k S =
      stdGaussianOn (Fin k × Fin (Module.finrank ℝ E)) {y | designEquiv E k y ∈ S} := by
  rw [designMeasure_eq_map, MeasurableEquiv.map_apply]
  rfl

/-! ### The norm mean and the Gaussian width in coordinates -/

lemma single_mem_unitSphere {k : ℕ} (i : Fin k) : (Pi.single i 1 : Fin k → ℝ) ∈ unitSphere k := by
  show ∑ a, (Pi.single i (1 : ℝ) : Fin k → ℝ) a ^ 2 = 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb; simp [Pi.single_apply, hb]
  · intro h; exact absurd (Finset.mem_univ i) h

lemma supOn_unitSphere {k : ℕ} (g : Fin k → ℝ) :
    supOn (unitSphere k) g = Real.sqrt (∑ a, g a ^ 2) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have : unitSphere 0 = ∅ := by
      ext u; simp [unitSphere]
    simp [supOn, this]
  set N := Real.sqrt (∑ a, g a ^ 2)
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  have hle : ∀ v ∈ unitSphere k, ∑ b, g b * v b ≤ N := fun v hv => by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ g v
    rw [show ∑ i, v i ^ 2 = 1 from hv, mul_one] at h
    exact (le_abs_self _).trans (Real.abs_le_sqrt h)
  have hbdd : BddAbove ((fun v => ∑ b, g b * v b) '' unitSphere k) :=
    ⟨N, by rintro _ ⟨v, hv, rfl⟩; exact hle v hv⟩
  have hsq : N ^ 2 = ∑ a, g a ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  apply le_antisymm
  · exact csSup_le ⟨_, ⟨Pi.single ⟨0, hk⟩ 1, single_mem_unitSphere _, rfl⟩⟩
      (by rintro _ ⟨v, hv, rfl⟩; exact hle v hv)
  · rcases hN.eq_or_lt with h0 | hpos
    · rw [← h0]
      refine le_trans ?_ (le_csSup hbdd ⟨Pi.single ⟨0, hk⟩ 1, single_mem_unitSphere _, rfl⟩)
      have : ∀ a, g a = 0 := by
        intro a
        have h1 : ∑ a, g a ^ 2 = 0 := by rw [← hsq, ← h0]; ring
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => sq_nonneg (g a))).1 h1 a
          (Finset.mem_univ a)
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
      simp [this]
    · refine le_trans (le_of_eq ?_) (le_csSup hbdd ⟨fun a => g a / N, ?_, rfl⟩)
      · simp only [mul_div_assoc']
        rw [← Finset.sum_div]
        simp_rw [← sq]
        rw [← hsq]; field_simp
      · show ∑ a, (g a / N) ^ 2 = 1
        simp_rw [div_pow]
        rw [← Finset.sum_div, ← hsq, div_self (by positivity)]

theorem gaussNormMean_eq (k : ℕ) :
    gaussNormMean k = ∫ g, supOn (unitSphere k) g ∂stdGaussianOn (Fin k) := by
  unfold gaussNormMean
  rw [← map_pi_eq_stdGaussian, integral_map (by fun_prop) (by fun_prop)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  show ‖toLp 2 g‖ = _
  rw [supOn_unitSphere, EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs, sq_abs, ofLp_toLp]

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
