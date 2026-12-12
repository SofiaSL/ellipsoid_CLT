import roadmap.ellipsoid_clt_rotation_models

/-!
# Mean comparison with exceptional spectra

The comparison costs the second moment of the Gaussian test divided by
a free truncation threshold, plus the threshold times the exceptional
probability. The sample law only needs an integrable nonnegative test.
-/

noncomputable section
open MeasureTheory Matrix Real ProbabilityTheory Set
namespace EllipsoidFitting.CriticalCLT.Spectral
open TighterWindow
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}

/-- The spectral conditions only compare the two inward edges, and need
a box and energy lower bound on the first matrix alone. -/
def EdgeBounds (X Y : Mat d) (c δ : ℝ) : Prop :=
  ∃ (hx : X.IsHermitian) (hy : Y.IsHermitian) (B : ℝ), X.trace = 0 ∧ Y.trace = 0 ∧
    0 < B ∧ (∀ i, |hx.eigenvalues i| ≤ B) ∧ 2*B*c*d ≤ frobInner X X ∧
    (∀ i : Fin d, i.val < d/2 → descending hx i - descending hy i ≤ δ) ∧
    (∀ i : Fin d, d/2 ≤ i.val → descending hy i - descending hx i ≤ δ)

private theorem exceptional_cost {x y q : Ω → ℝ} (hx : Integrable x μ)
    (hy : Integrable y μ) (hq : Integrable q μ) {s t : ℝ} (ht : 0 < t) (hs : s ≤ 1)
    (h₀ : ∀ z, 0 ≤ x z ∧ 0 ≤ y z ∧ 0 ≤ q z) {E : Set Ω}
    (h₁ : ∀ z ∉ E, s*x z ≤ y z) (h₂ : ∀ z, x z ≤ t + q z/t) :
    s*(∫ z, x z ∂μ) ≤ (∫ z, y z ∂μ) + t*μ.real E + (∫ z, q z ∂μ)/t := by
  let B := toMeasurable μ E
  have hb : MeasurableSet B := measurableSet_toMeasurable _ _
  have hi : Integrable (B.indicator (1 : Ω → ℝ)) μ := (integrable_const _).indicator hb

  have he : μ.real B = μ.real E := by rw [Measure.real_def,Measure.real_def,measure_toMeasurable]
  rw [← he,← integral_indicator_one hb, ← integral_const_mul,
    ← integral_const_mul, ← integral_div, ← integral_add hy (hi.const_mul _),
    ← integral_add (hy.fun_add (hi.const_mul _)) (hq.div_const _)]
  apply integral_mono (hx.const_mul _) ((hy.fun_add (hi.const_mul _)).fun_add (hq.div_const _))
  intro z
  obtain ⟨hx',hy',hq'⟩ := h₀ z
  by_cases h : z ∈ B
  · simp only [Set.indicator_of_mem h,Pi.one_apply,mul_one]
    linarith only [mul_le_of_le_one_left hx' hs,hy',h₂ z]
  · simp only [Set.indicator_of_notMem h, mul_zero, add_zero]
    exact (h₁ z (fun hz => h (subset_toMeasurable μ E hz))).trans
      (le_add_of_nonneg_right (div_nonneg hq' ht.le))

private theorem orbit_bound {F : Mat d → ℝ} (hf : Continuous F) (A : Mat d)
    {t : ℝ} (ht : 0 < t) : orbit F A ≤ t + orbit (fun X => F X ^ 2) A / t := by
  have hi := conjugate_integrable (F := fun X => F X^2) (hf.pow 2) A
  have h : (∫ _U : Rot d, t ∂rotations d) = t := by simp
  unfold orbit
  rw [← integral_div]
  nth_rw 1 [← h]
  rw [← integral_add (integrable_const _) (hi.div_const _)]
  apply integral_mono (conjugate_integrable hf _) ((integrable_const _).fun_add (hi.div_const _))
  intro U
  have hb (x : ℝ) : x ≤ t + x^2/t := by
    field_simp
    nlinarith [sq_nonneg (x-t)]
  exact hb _

/-- Expected comparison for invariant matrices on an arbitrary coupling.
Paper: Completing a narrow pilot cone, Section 3, equation (7). -/
theorem expected_comparison {F : Mat d → ℝ} (hf : Continuous F) (hn : ∀ A, 0 ≤ F A)
    (hc : ConvexOn ℝ Set.univ F) (ha : ∀ (s : ℝ), 0 ≤ s → ∀ A, F (s • A) = s * F A)
    {X Y : Ω → Mat d} (hx : Invariant μ X) (hy : Invariant μ Y)
    (hmx : Measurable X) (hmy : Measurable Y) (hix : Integrable (fun z => F (X z)) μ)
    (hiy : Integrable (fun z => F (Y z)) μ) (hiq : Integrable (fun z => F (X z)^2) μ)
    {c δ t : ℝ} (hpos : 0 < c) (hδ : 0 ≤ δ) (he : δ ≤ c) (ht : 0 < t)
    {E : Set Ω} (hgood : ∀ z ∉ E, EdgeBounds (X z) (Y z) c δ) :
    (1-δ/c)*(∫ z, F (X z) ∂μ) ≤ (∫ z, F (Y z) ∂μ) + t*μ.real E +
      (∫ z, F (X z)^2 ∂μ)/t := by
  obtain ⟨xi,xe⟩ := hx.orbit_mean hmx hf hix
  obtain ⟨yi,ye⟩ := hy.orbit_mean hmy hf hiy
  obtain ⟨qi,qe⟩ := hx.orbit_mean hmx (F := fun A => F A^2) (hf.pow 2) hiq
  rw [← xe, ← ye, ← qe]
  refine exceptional_cost xi yi qi ht (sub_le_self _ (div_nonneg hδ hpos.le)) (fun z =>
    ⟨integral_nonneg (fun _ => hn _),integral_nonneg (fun _ => hn _),
      integral_nonneg (fun _ => sq_nonneg _)⟩) ?_ (fun z => orbit_bound hf _ ht)
  intro z hz
  obtain ⟨hX,hY,B,xt,yt,hb,hu,hv,ht',hl⟩ := hgood z hz
  exact orbit_comparison hf hc ha hX hY xt yt hb hu hv hpos hδ he ht' hl

theorem Invariant.first {Ω' : Type*} [MeasurableSpace Ω'] (ν : Measure Ω') [IsProbabilityMeasure ν]
    {X : Ω → Mat d} (hx : Invariant μ X) :
    Invariant (μ.prod ν) (fun z => X z.1) := by
  intro U
  obtain ⟨T,hT,h⟩ := hx U
  exact ⟨Prod.map T id,hT.prod (MeasurePreserving.id _), fun z => h z.1⟩

theorem Invariant.second {Ω' : Type*} [MeasurableSpace Ω'] (ν : Measure Ω') [IsProbabilityMeasure ν]
    {X : Ω → Mat d} (hx : Invariant μ X) :
    Invariant (ν.prod μ) (fun z => X z.2) := by
  intro U
  obtain ⟨T,hT,h⟩ := hx U
  exact ⟨Prod.map id T,(MeasurePreserving.id _).prod hT, fun z => h z.2⟩

lemma corrected_meas (d : ℕ) (q p : ℝ) :
    Measurable (fun g : MatE d => centerSpectrum (corrected q p (symPart (toMat g)))) := by
  apply Continuous.measurable
  have h := continuous_toMat (d := d)
  unfold centerSpectrum corrected symPart
  fun_prop

lemma sample_meas (d : ℕ) {m : ℕ} (w : Fin m → ℝ) (b : ℝ) :
    Measurable (fun v : Fin m → Fin d → ℝ => centerSpectrum (sampleMatrix w b v)) := by
  apply Continuous.measurable
  unfold centerSpectrum sampleMatrix
  fun_prop

abbrev correctedGOE (q p : ℝ) (X : MatE d) := centerSpectrum (corrected q p (symPart (toMat X)))
abbrev blockMatrix {m : ℕ} (w : Fin m → ℝ) (b : ℝ) (v : Fin m → Fin d → ℝ) :=
  centerSpectrum (sampleMatrix w b v)

/-- The empirical comparison for a weighted Gaussian sample and an independent
polynomial correction of the GOE. The exceptional set may be nonmeasurable.
Paper: Completing a narrow pilot cone, Section 3, equation (7). -/
theorem block_comparison {m : ℕ} (w : Fin m → ℝ) (b q p : ℝ)
    {F : Mat d → ℝ} (hf : Continuous F) (hn : ∀ A, 0 ≤ F A)
    (hc : ConvexOn ℝ Set.univ F) (ha : ∀ (s : ℝ), 0 ≤ s → ∀ A, F (s • A) = s * F A)
    (hx : Integrable (fun g => F (correctedGOE q p g)^2) (stdGaussian (MatE d)))
    (hy : Integrable (fun v => F (blockMatrix w b v)) (pilotLawMeasure d m))
    {c δ t : ℝ} (hpos : 0 < c) (hδ : 0 ≤ δ) (he : δ ≤ c) (ht : 0 < t)
    {E : Set (MatE d × (Fin m → Fin d → ℝ))}
    (hgood : ∀ z ∉ E, EdgeBounds (correctedGOE q p z.1) (blockMatrix w b z.2) c δ) :
    (1-δ/c)*(∫ g, F (correctedGOE q p g) ∂stdGaussian (MatE d)) ≤
      (∫ v, F (blockMatrix w b v) ∂pilotLawMeasure d m) +
      t*((stdGaussian (MatE d)).prod (pilotLawMeasure d m)).real E +
      (∫ g, F (correctedGOE q p g)^2 ∂stdGaussian (MatE d))/t := by
  let μ := stdGaussian (MatE d)
  let ν := pilotLawMeasure d m
  have hx' := ((memLp_two_iff_integrable_sq
    (hf.measurable.comp (corrected_meas d q p)).aestronglyMeasurable).mpr hx).integrable
      (by norm_num)
  have h := expected_comparison hf hn hc ha ((corrected_invariant d q p).first ν)
    ((shifted_invariant d w b).second μ) ((corrected_meas _ _ _).comp measurable_fst)
    ((sample_meas _ _ _).comp measurable_snd)
    (hx'.comp_fst ν) (hy.comp_snd μ) (hx.comp_fst ν) hpos hδ he ht hgood
  erw [integral_prod _ (hx'.comp_fst ν),integral_prod _ (hy.comp_snd μ),integral_prod _ (hx.comp_fst ν)] at h
  simpa only [Function.comp_def,correctedGOE,integral_const,probReal_univ,one_smul] using h

end EllipsoidFitting.CriticalCLT.Spectral
