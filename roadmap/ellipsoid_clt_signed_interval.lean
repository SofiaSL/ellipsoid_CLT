import roadmap.ellipsoid_clt_transfer
import graph.offdiag.lift

/-!
# Linear tests for the signed cavity interval mass

For a fixed positive test level the nonlinear one-leg root lies below the level
exactly when a linear measurement of the witness lies below it. The same strict
and weak comparisons give a half-open straddling event for each model. Its
probability is the interval mass used in the angular and ghost fluxes. True background rows
exclude symmetric products from witness differences. The spectral chord criteria certify
row insertion using perturbations supported on pairs of eigendirections.
-/

noncomputable section

open MeasureTheory Matrix Filter Topology
open scoped BigOperators

namespace EllipsoidFitting.CriticalCLT

/-- The one-leg measurement after fixing the inverse squared radius to `y`. -/
def oneLegTest {d : ℕ} (z : RowNoise d) (y : ℝ) (X : Mat d) : ℝ :=
  X.trace / d + (Real.sqrt (2 * radiusSq z.2.1) / d *
    frobInner (tracelessGaussian z.2.2) X) * Real.sqrt y

private theorem root_lt_level_iff {y c b : ℝ} (hy : 0 < y) (hc : 0 ≤ c) :
    ((b + Real.sqrt (b ^ 2 + 4 * c)) / 2) ^ 2 < y ↔ c + b * Real.sqrt y < y := by
  let r := (b + Real.sqrt (b ^ 2 + 4 * c)) / 2
  have hs := Real.sq_sqrt (show 0 ≤ b ^ 2 + 4 * c by positivity)
  have habs : |b| ≤ Real.sqrt (b ^ 2 + 4 * c) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  have hr : 0 ≤ r := by dsimp [r]; linarith [neg_abs_le b]
  have hrb : b ≤ r := by dsimp [r]; linarith [le_abs_self b]
  have he : r ^ 2 - b * r = c := by dsimp [r]; nlinarith
  have hpos : 0 < Real.sqrt y + r - b := by linarith [Real.sqrt_pos.2 hy]
  have hfactor : y - (c + b * Real.sqrt y) =
      (Real.sqrt y - r) * (Real.sqrt y + r - b) := by
    nlinarith [Real.sq_sqrt hy.le]
  change r ^ 2 < y ↔ _
  calc
    r ^ 2 < y ↔ r < Real.sqrt y := by
      rw [← Real.sq_sqrt hy.le]
      rw [Real.sqrt_sq (Real.sqrt_nonneg _)]
      exact sq_lt_sq₀ hr (Real.sqrt_nonneg _)
    _ ↔ 0 < (Real.sqrt y - r) * (Real.sqrt y + r - b) := by
      rw [mul_pos_iff_of_pos_right hpos, sub_pos]
    _ ↔ c + b * Real.sqrt y < y := by rw [← hfactor, sub_pos]

/-- For a positive test level the nonlinear inverse level can be compared through
one linear functional on `X`, including singular and zero PSD witnesses. -/
theorem oneLegInverseLevel_lt_iff {d : ℕ} {z : RowNoise d} {X : Mat d}
    (hX : X.PosSemidef) {y : ℝ} (hy : 0 < y) :
    oneLegInverseLevel z X < y ↔ oneLegTest z y X < y :=
  root_lt_level_iff hy (div_nonneg hX.trace_nonneg (Nat.cast_nonneg d))

/-- A level belongs to the half-open interval from the smallest through the
largest measurement when some witness is strictly below it and some is at or above. -/
def straddles {d : ℕ} (C : Set (Mat d)) (f : Mat d → ℝ) (y : ℝ) : Prop :=
  (∃ X ∈ C, f X < y) ∧ (∃ X ∈ C, y ≤ f X)

/-- Comparison at the two witnesses uses the same test level and the same one-leg row. -/
theorem oneLeg_straddles_iff {d : ℕ} {z : RowNoise d} {C : Set (Mat d)}
    (hC : ∀ X ∈ C, X.PosSemidef) {y : ℝ} (hy : 0 < y) :
    straddles C (oneLegInverseLevel z) y ↔ straddles C (oneLegTest z y) y := by
  have h (X) (hX : X ∈ C) := oneLegInverseLevel_lt_iff (z := z) (hC X hX) hy
  have h' (X) (hX : X ∈ C) : y ≤ oneLegInverseLevel z X ↔ y ≤ oneLegTest z y X :=
    le_iff_le_iff_lt_iff_lt.mpr (h X hX)
  simp only [straddles]
  constructor <;> rintro ⟨⟨A, hA, ha⟩, B, hB, hb⟩
  · exact ⟨⟨A, hA, (h A hA).mp ha⟩, B, hB, (h' B hB).mp hb⟩
  · exact ⟨⟨A, hA, (h A hA).mpr ha⟩, B, hB, (h' B hB).mpr hb⟩

/-- A CDF increment is exactly the mass of a half-open interval. -/
private theorem invRadiusCDF_sub {d : ℕ} {a b : ℝ} (hab : a ≤ b) :
    invRadiusCDF d b - invRadiusCDF d a = (standardPointLaw d).real
      {g | a < (radiusSq g)⁻¹ ∧ (radiusSq g)⁻¹ ≤ b} := by
  have he : {g : Fin d → ℝ | a < (radiusSq g)⁻¹ ∧ (radiusSq g)⁻¹ ≤ b} =
      {g | (radiusSq g)⁻¹ ≤ b} \ {g | (radiusSq g)⁻¹ ≤ a} := by
    ext g
    simp [and_comm]
  have hm : Measurable (fun g : Fin d → ℝ => (radiusSq g)⁻¹) := by
    unfold radiusSq
    fun_prop
  rw [he, measureReal_sdiff (fun _ hx => le_trans hx hab) (measurableSet_le hm measurable_const)]
  rfl

/-- This identity also handles the empty cavity and degenerate intervals. It
requires neither convexity of the cavity nor atomlessness of the radius. -/
theorem intervalMass_eq_straddling_probability {d : ℕ} {C : Set (Mat d)}
    (hC : IsCompact C) {f : Mat d → ℝ} (hf : ContinuousOn f C) :
    intervalMass C f = (standardPointLaw d).real
      {g | straddles C f (radiusSq g)⁻¹} := by
  classical
  by_cases hn : C.Nonempty
  · have hI := hC.image_of_continuousOn hf
    have hN := hn.image f
    have hlo := hI.sInf_mem hN
    have hhi := hI.sSup_mem hN
    obtain ⟨A, hA, eA⟩ := hlo
    obtain ⟨B, hB, eB⟩ := hhi
    have hab := csInf_le hI.bddBelow (show f B ∈ f '' C from ⟨B, hB, rfl⟩)
    rw [intervalMass, ite_eq_left hn, invRadiusCDF_sub (eB ▸ hab)]
    congr 1
    ext g
    constructor
    · rintro ⟨ha, hb⟩
      exact ⟨⟨A, hA, eA ▸ ha⟩, B, hB, eB ▸ hb⟩
    · rintro ⟨⟨P, hP, hp⟩, Q, hQ, hq⟩
      exact ⟨lt_of_le_of_lt (csInf_le hI.bddBelow ⟨P, hP, rfl⟩) hp,
        le_trans hq (le_csSup hI.bddAbove ⟨Q, hQ, rfl⟩)⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hn]
    simp [intervalMass, straddles]

private abbrev TestData (d m : ℕ) := (Fin m → RowNoise d) × ℝ × ℝ

/-- The extra real coordinates let the universal witness test depend continuously
on a radius inverse even though inversion is discontinuous at zero. -/
private theorem measurable_cavity_sublevel {d m k : ℕ}
    (F : TestData d m × Mat d → ℝ) (hF : Continuous F) (t : ℝ) :
    MeasurableSet {s : TestData d m | ∃ X ∈ cavityWitnesses s.1 k, F (s, X) ≤ t} := by
  let _ : SecondCountableTopology (Mat d) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  let C : Set (TestData d m × Mat d) :=
    {s | s.2.PosSemidef} ∩ (⋂ i : Fin m, ⋂ (_ : i.val ≠ k),
      {s | frobInner (affineMeasurement (hybridRows s.1.1 k i)) s.2 = 1}) ∩ {s | F s ≤ t}
  have hrow (i : Fin m) : Continuous fun s : TestData d m × Mat d =>
      affineMeasurement (hybridRows s.1.1 k i) := by
    unfold hybridRows
    split_ifs <;> fun_prop [affineMeasurement, rankOneRow, oneLegRow, traceAxis, oneLegScale,
      traceCoordinate, tracelessGaussian, canonicalGaussian, radiusSq, Matrix.vecMulVec]
  have hmeas (i : Fin m) : Continuous fun s : TestData d m × Mat d =>
      frobInner (affineMeasurement (hybridRows s.1.1 k i)) s.2 := by
    simp only [frobInner_eq_sum]
    fun_prop (disch := exact hrow i)
  have hc : IsClosed C := ((isClosed_setOfPred_posSemidef.preimage continuous_snd).inter
    (isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq (hmeas i) continuous_const)).inter
      (isClosed_le hF continuous_const)
  have he : {s : TestData d m | ∃ X ∈ cavityWitnesses s.1 k, F (s, X) ≤ t} = Prod.fst '' C := by
    ext s
    simp only [C, Set.mem_ofPred_eq, Set.mem_image, Set.mem_inter_iff, Set.mem_iInter, cavityWitnesses]
    constructor
    · rintro ⟨X, hX, hf⟩
      exact ⟨(s, X), ⟨hX, hf⟩, rfl⟩
    · rintro ⟨⟨_, X⟩, ⟨hX, hf⟩, rfl⟩
      exact ⟨X, hX, hf⟩
  rw [he]
  obtain ⟨K, hK, e⟩ := (isSigmaCompact_univ.of_isClosed_subset hc (Set.subset_univ C)).image
    continuous_fst
  rw [← e]
  exact MeasurableSet.iUnion fun n => (hK n).measurableSet

private theorem measurable_cavity_straddles {d m k : ℕ}
    (F : TestData d m × Mat d → ℝ) (hF : Continuous F) :
    MeasurableSet {s : TestData d m | straddles (cavityWitnesses s.1 k) (fun X => F (s, X)) 0} := by
  have hlo : {s : TestData d m | ∃ X ∈ cavityWitnesses s.1 k, F (s, X) < 0} =
      ⋃ q : ℚ, ⋃ (_ : (q : ℝ) < 0), {s | ∃ X ∈ cavityWitnesses s.1 k, F (s, X) ≤ q} := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨X, hX, hf⟩
      obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hf
      exact ⟨q, hq', X, hX, hq.le⟩
    · rintro ⟨q, hq, X, hX, hf⟩
      exact ⟨X, hX, hf.trans_lt hq⟩
  have hhi := measurable_cavity_sublevel (k := k) (-F) hF.neg 0
  change MeasurableSet ({s : TestData d m | ∃ X ∈ cavityWitnesses s.1 k, F (s, X) < 0} ∩
    {s | ∃ X ∈ cavityWitnesses s.1 k, 0 ≤ F (s, X)})
  refine MeasurableSet.inter ?_ (by simpa using hhi)
  rw [hlo]
  exact MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ => measurable_cavity_sublevel F hF q

/-- A joint event for a hybrid row tuple and an independent radius sample. -/
def cavityCrossing {d m : ℕ} (i : Fin m) (f : RowNoise d → ℝ → Mat d → ℝ) :
    Set ((Fin m → RowNoise d) × (Fin d → ℝ)) :=
  {s | goodCavity s.1 i.val ∧ straddles (cavityWitnesses s.1 i.val)
    (f (s.1 i) (radiusSq s.2)⁻¹) (radiusSq s.2)⁻¹}

private def testData {d m : ℕ} (i : Fin m) (s : (Fin m → RowNoise d) × (Fin d → ℝ)) : TestData d m :=
  (s.1, (radiusSq (s.1 i).1)⁻¹, (radiusSq s.2)⁻¹)

private theorem measurable_testData {d m : ℕ} (i : Fin m) : Measurable (testData (d := d) i) := by
  unfold testData radiusSq
  fun_prop

private theorem measurable_cavityCrossing {d m : ℕ} (i : Fin m) (f : RowNoise d → ℝ → Mat d → ℝ)
    (F : TestData d m × Mat d → ℝ) (hF : Continuous F)
    (he : ∀ s X, F (testData i s, X) = f (s.1 i) (radiusSq s.2)⁻¹ X - (radiusSq s.2)⁻¹) :
    MeasurableSet (cavityCrossing i f) := by
  have hs := (measurable_testData i) (measurable_cavity_straddles (k := i.val) F hF)
  change MeasurableSet ((Prod.fst ⁻¹' {z | goodCavity z i.val}) ∩
    {s | straddles (cavityWitnesses s.1 i.val) (f (s.1 i) (radiusSq s.2)⁻¹) (radiusSq s.2)⁻¹})
  apply ((measurableSet_goodCavity d m i.val).preimage measurable_fst).inter
  convert hs using 1
  ext s
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, straddles, he, sub_lt_zero, sub_nonneg]
  rfl

private theorem trueCrossing_measurable {d m : ℕ} (i : Fin m) :
    MeasurableSet (cavityCrossing (d := d) i fun z _ => trueInverseLevel z) := by
  let F (p : TestData d m × Mat d) :=
    p.1.2.1 * ((p.1.1 i).1 ⬝ᵥ (p.2 *ᵥ (p.1.1 i).1)) - p.1.2.2
  apply measurable_cavityCrossing i _ F _ (fun _ _ => rfl)
  unfold F Matrix.mulVec dotProduct
  fun_prop

private theorem oneLegCrossing_measurable {d m : ℕ} (i : Fin m) :
    MeasurableSet (cavityCrossing (d := d) i oneLegTest) := by
  let F (p : TestData d m × Mat d) := oneLegTest (p.1.1 i) p.1.2.2 p.2 - p.1.2.2
  apply measurable_cavityCrossing i _ F _ (fun _ _ => rfl)
  unfold F oneLegTest
  simp only [frobInner_eq_sum]
  unfold tracelessGaussian canonicalGaussian radiusSq
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
    Matrix.of_apply, smul_eq_mul, Matrix.trace]
  fun_prop

private theorem oneLeg_straddles_all {d : ℕ} {z : RowNoise d} {C : Set (Mat d)}
    (hC : ∀ X ∈ C, X.PosSemidef) (y : ℝ) :
    straddles C (oneLegInverseLevel z) y ↔ straddles C (oneLegTest z y) y := by
  by_cases hy : 0 < y
  · exact oneLeg_straddles_iff hC hy
  have hy' := le_of_not_gt hy
  constructor
  · rintro ⟨⟨X, _, h⟩, _⟩
    exact False.elim ((not_lt_of_ge (hy'.trans (sq_nonneg _))) h)
  · rintro ⟨⟨X, hX, h⟩, _⟩
    simp only [oneLegTest, Real.sqrt_eq_zero_of_nonpos hy', mul_zero, add_zero] at h
    exact False.elim ((not_lt_of_ge (hy'.trans (div_nonneg (hC X hX).trace_nonneg
      (Nat.cast_nonneg d)))) h)

private theorem insertionFlux_eq_crossing {d m : ℕ} (hd : 0 < d) (hm : 2 ≤ m) (i : Fin m)
    (f : RowNoise d → Mat d → ℝ) (l : RowNoise d → ℝ → Mat d → ℝ)
    (hf : ∀ z, Continuous (f z)) (hl : MeasurableSet (cavityCrossing i l))
    (he : ∀ (z : Fin m → RowNoise d) y,
      straddles (cavityWitnesses z i.val) (f (z i)) y ↔
      straddles (cavityWitnesses z i.val) (l (z i) y) y) :
    insertionFlux f m i.val = ((noiseLaw d m).prod (standardPointLaw d)).real (cavityCrossing i l) := by
  classical
  rw [measureReal_def, Measure.prod_apply hl, ← integral_toReal
    (measurable_measure_prodMk_left hl).aemeasurable (ae_of_all _ fun _ => measure_lt_top _ _)]
  unfold insertionFlux
  apply integral_congr_ae
  filter_upwards with z
  simp only [dite_eq_left i.isLt, Fin.eta]
  by_cases h : goodCavity z i.val
  · rw [ite_eq_left h, intervalMass_eq_straddling_probability
      (cavity_compact hd hm i.isLt h).1 (hf (z i)).continuousOn]
    apply congrArg (standardPointLaw d).real
    ext g
    exact (he z _).trans (and_iff_right h).symm
  · rw [ite_eq_right_iff.mpr (fun h' => False.elim (h h'))]
    have he' : Prod.mk z ⁻¹' cavityCrossing i l = ∅ := by ext g; simp [cavityCrossing, h]
    simp [he']

/-- The signed one-row discrepancy equals the difference of *disjoint* crossing
probabilities. Both tests use the same cavity, the same inverse radius, and linear
functionals of the witnesses. This is an unconditional equality in every dimension
`d > 0`, with at least two rows. -/
theorem signed_flux_eq_crossing_difference {d m : ℕ} (hd : 0 < d) (hm : 2 ≤ m) (i : Fin m) :
    angularFlux d m i.val - ghostFlux d m i.val =
      ((noiseLaw d m).prod (standardPointLaw d)).real
        (cavityCrossing i (fun z _ => trueInverseLevel z) \ cavityCrossing i oneLegTest) -
      ((noiseLaw d m).prod (standardPointLaw d)).real
        (cavityCrossing i oneLegTest \ cavityCrossing i (fun z _ => trueInverseLevel z)) := by
  let A := cavityCrossing i (fun z _ => trueInverseLevel (d := d) z)
  let B := cavityCrossing i (oneLegTest (d := d))
  let μ := (noiseLaw d m).prod (standardPointLaw d)
  have hA : insertionFlux (d := d) trueInverseLevel m i.val = μ.real A := by
    apply insertionFlux_eq_crossing hd hm i _ _ _ (trueCrossing_measurable i) (fun _ _ => Iff.rfl)
    intro z
    unfold trueInverseLevel Matrix.mulVec dotProduct
    fun_prop
  have hB : insertionFlux (d := d) oneLegInverseLevel m i.val = μ.real B := by
    apply insertionFlux_eq_crossing hd hm i _ _ _ (oneLegCrossing_measurable i)
      (fun z y => oneLeg_straddles_all (C := cavityWitnesses z i.val) (fun _ h => h.1) y)
    intro z
    unfold oneLegInverseLevel
    simp only [frobInner_eq_sum]
    fun_prop
  simp only [angularFlux, ghostFlux, sub_sub_sub_cancel_right, hA, hB]
  have hab := measureReal_inter_add_sdiff (μ := μ) (s := A) (show MeasurableSet B from oneLegCrossing_measurable i)
  have hba := measureReal_inter_add_sdiff (μ := μ) (s := B) (show MeasurableSet A from trueCrossing_measurable i)
  rw [Set.inter_comm B A] at hba
  change μ.real A - μ.real B = μ.real (A \ B) - μ.real (B \ A)
  linarith

/-- At critical scale the historical zero-balance conjecture is equivalent to cancellation
of the two exclusive crossing probabilities summed over insertion indices. -/
theorem signed_balance_iff_exclusive_crossings {m : ℕ → ℕ} {α : ℝ} (hm : CriticalScale m α) :
    Tendsto (fun d => ∑ k ∈ Finset.range (m d),
        (angularFlux d (m d) k - ghostFlux d (m d) k)) atTop (𝓝 0) ↔
      Tendsto (fun d => ∑ i : Fin (m d),
        let μ := (noiseLaw d (m d)).prod (standardPointLaw d)
        let A := cavityCrossing i (fun z _ => trueInverseLevel (d := d) z)
        let B := cavityCrossing i (oneLegTest (d := d))
        μ.real (A \ B) - μ.real (B \ A)) atTop (𝓝 0) := by
  apply tendsto_congr'
  filter_upwards [hm.eventually_interior] with d hd
  rw [← Fin.sum_univ_eq_sum_range (fun k => angularFlux d (m d) k - ghostFlux d (m d) k)]
  exact Finset.sum_congr rfl fun i _ => signed_flux_eq_crossing_difference hd.1 hd.2.1 i

/-! ## Radial bounds for a cavity extremum near the insertion level -/

/-- The affine measurement at squared radius `r`, conditional on its direction.
For a true insertion `c` is the directional quadratic form and `q = 0`.
For a one-leg insertion `c` is the normalized trace and `q` is the angular term
including the square root of the ghost radius. -/
def radialMeasurement {W : Type*} (c q : W → ℝ) (r : ℝ) (x : W) : ℝ :=
  r * c x + Real.sqrt r * q x

/-- Multiplying the radius by `L` scales the angular term linearly and the
nonnegative quadratic contribution by `L ^ 2`. -/
theorem radialMeasurement_dilate {W : Type*} {c q : W → ℝ} {x : W} {L r : ℝ}
    (hc : 0 ≤ c x) (hL : 1 ≤ L) (hr : 0 ≤ r) :
    L * radialMeasurement c q r x ≤ radialMeasurement c q (L ^ 2 * r) x := by
  have hL₀ : 0 ≤ L := by linarith
  simp only [radialMeasurement, Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL₀]
  nlinarith [mul_nonneg (mul_nonneg hL₀ (sub_nonneg.mpr hL)) (mul_nonneg hr hc)]

private theorem radius_ratio_of_common_witness {W : Type*} {c q : W → ℝ}
    {x : W} {r₁ r₂ δ : ℝ} (hc : 0 ≤ c x) (hδ : δ < 1) (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂)
    (hlo : 1 - δ ≤ radialMeasurement c q r₁ x)
    (hhi : radialMeasurement c q r₂ x ≤ 1 + δ) :
    r₂ ≤ ((1 + δ) / (1 - δ)) ^ 2 * r₁ := by
  have h₁ : 0 < r₁ := by
    rcases hr₁.eq_or_lt with h | h
    · simp [← h, radialMeasurement] at hlo
      linarith
    · exact h
  have hs₁ := Real.sqrt_pos.mpr h₁
  let L := Real.sqrt r₂ / Real.sqrt r₁
  have hL : 1 ≤ L := by
    dsimp [L]
    exact (one_le_div hs₁).mpr (Real.sqrt_le_sqrt hr)
  have hrad : L ^ 2 * r₁ = r₂ := by
    dsimp [L]
    rw [div_pow, Real.sq_sqrt h₁.le, Real.sq_sqrt (hr₁.trans hr),
      div_mul_cancel₀ _ h₁.ne']
  have hscale := radialMeasurement_dilate (q := q) hc hL hr₁
  rw [hrad] at hscale
  have hL₀ : 0 ≤ L := by linarith
  have hband := (mul_le_mul_of_nonneg_left hlo hL₀).trans (hscale.trans hhi)
  have hratio := (le_div_iff₀ (sub_pos.mpr hδ)).mpr hband
  rw [← hrad]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hL₀ hratio 2) hr₁

/-- If the minimum at the smaller squared radius is at least `1 - δ` and the
minimum at the larger one is at most `1 + δ`, the two radii lie in this
multiplicative band. Compactness supplies the minimizer at the larger radius. -/
theorem radial_minimum_band {W : Type*} [TopologicalSpace W] {C : Set W} {c q : W → ℝ}
    (hC : IsCompact C) (hn : C.Nonempty) (hc : ContinuousOn c C) (hq : ContinuousOn q C)
    (hpos : ∀ x ∈ C, 0 ≤ c x) {r₁ r₂ δ : ℝ} (hδ : δ < 1) (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂)
    (hlo : 1 - δ ≤ sInf (radialMeasurement c q r₁ '' C))
    (hhi : sInf (radialMeasurement c q r₂ '' C) ≤ 1 + δ) :
    r₂ ≤ ((1 + δ) / (1 - δ)) ^ 2 * r₁ := by
  have hcomp (r : ℝ) : IsCompact (radialMeasurement c q r '' C) :=
    hC.image_of_continuousOn ((continuousOn_const.mul hc).add (continuousOn_const.mul hq))
  obtain ⟨x, hx, he⟩ := (hcomp r₂).sInf_mem (hn.image _)
  apply radius_ratio_of_common_witness (hpos x hx) hδ hr₁ hr
  · exact hlo.trans (csInf_le (hcomp r₁).bddBelow ⟨x, hx, rfl⟩)
  · exact he.trans_le hhi

/-- The same multiplicative band holds for maxima. This time compactness
supplies a maximizing witness at the smaller squared radius. -/
theorem radial_maximum_band {W : Type*} [TopologicalSpace W] {C : Set W} {c q : W → ℝ}
    (hC : IsCompact C) (hn : C.Nonempty) (hc : ContinuousOn c C) (hq : ContinuousOn q C)
    (hpos : ∀ x ∈ C, 0 ≤ c x) {r₁ r₂ δ : ℝ} (hδ : δ < 1) (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂)
    (hlo : 1 - δ ≤ sSup (radialMeasurement c q r₁ '' C))
    (hhi : sSup (radialMeasurement c q r₂ '' C) ≤ 1 + δ) :
    r₂ ≤ ((1 + δ) / (1 - δ)) ^ 2 * r₁ := by
  have hcomp (r : ℝ) : IsCompact (radialMeasurement c q r '' C) :=
    hC.image_of_continuousOn ((continuousOn_const.mul hc).add (continuousOn_const.mul hq))
  obtain ⟨x, hx, he⟩ := (hcomp r₁).sSup_mem (hn.image _)
  apply radius_ratio_of_common_witness (hpos x hx) hδ hr₁ hr
  · exact hlo.trans_eq he.symm
  · exact (le_csSup (hcomp r₂).bddAbove ⟨x, hx, rfl⟩).trans hhi

/-! ## Witness differences tested by the true rows -/

/-- Almost surely, every choice of `d` distinct first Gaussian vectors spans. -/
theorem ae_noise_spans_subfamily {d m : ℕ} (hd : 0 < d) :
    ∀ᵐ z ∂noiseLaw d m, ∀ e : Fin d ↪ Fin m,
      Submodule.span ℝ (Set.range (fun i => (z (e i)).1)) = ⊤ := by
  classical
  apply ae_all_iff.mpr
  intro e
  have hp : MeasurePreserving (fun (z : Fin m → RowNoise d) i => z (e i))
      (noiseLaw d m) (noiseLaw d d) := by
    refine ⟨by fun_prop, ?_⟩
    simpa only [noiseLaw, Measure.infinitePi_eq_pi] using
      (Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : Fin m => rowNoiseLaw d) e.injective)
  exact hp.quasiMeasurePreserving.ae (ae_noise_spans hd (le_refl d))

private theorem complement_property {d k : ℕ} (hn : 2 * d ≤ k + 1) (g : Fin k → Fin d → ℝ)
    (hspan : ∀ e : Fin d ↪ Fin k, Submodule.span ℝ (Set.range (fun i => g (e i))) = ⊤)
    {a b : Fin d → ℝ} (hprod : ∀ i, (a ⬝ᵥ g i) * (b ⬝ᵥ g i) = 0) :
    a = 0 ∨ b = 0 := by
  classical
  have hzero (v : Fin d → ℝ) (s : Finset (Fin k)) (hn : d ≤ s.card)
      (hs : ∀ i ∈ s, v ⬝ᵥ g i = 0) : v = 0 := by
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin d) ≤ Fintype.card s by simpa using hn)
    let j := e.trans (Function.Embedding.subtype _)
    have hker : Submodule.span ℝ (Set.range (fun i => g (j i))) ≤
        LinearMap.ker (dotProductBilin ℝ ℝ v) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact hs _ (e i).property
    rw [hspan j] at hker
    apply dotProduct_eq_zero
    exact fun w => hker (Submodule.mem_top (R := ℝ) (x := w))
  let p (i : Fin k) := a ⬝ᵥ g i = 0
  have hc := Finset.card_filter_add_card_filter_not (s := Finset.univ) p
  simp only [Finset.card_univ, Fintype.card_fin] at hc
  by_cases h : d ≤ (Finset.univ.filter p).card
  · exact Or.inl (hzero a _ h fun _ hi => (Finset.mem_filter.mp hi).2)
  · apply Or.inr (hzero b (Finset.univ.filter fun i => ¬p i) (by omega) ?_)
    intro i hi
    exact (mul_eq_zero.mp (hprod i)).resolve_left (Finset.mem_filter.mp hi).2

private theorem cavity_quad_on_true {d m k : ℕ} {z : Fin m → RowNoise d}
    {X : Mat d} (hX : X ∈ cavityWitnesses z k) (i : Fin m) (hi : i.val < k) :
    (z i).1 ⬝ᵥ (X *ᵥ (z i).1) = 1 := by
  have h := hX.2 i hi.ne
  simp only [hybridRows, ite_eq_left hi, affineMeasurement, frobInner_add_left,
    frobInner_one_left, frobInner_smul_left, rankOne_evaluation] at h
  rwa [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, add_sub_cancel] at h

/-- Once the true background contains at least `2d - 1` rows, almost surely
no two distinct witnesses differ by a symmetric product `abᵀ + baᵀ`. The
vectors and witnesses may be chosen after observing the entire cavity. -/
theorem ae_cavity_excludes_symmetric_product {d m : ℕ} (hd : 0 < d) :
    ∀ᵐ z ∂noiseLaw d m, ∀ k < m, 2 * d ≤ k + 1 →
      ∀ X ∈ cavityWitnesses z k, ∀ Y ∈ cavityWitnesses z k, ∀ a b : Fin d → ℝ,
        X - Y = vecMulVec a b + vecMulVec b a → X = Y := by
  filter_upwards [ae_noise_spans_subfamily (m := m) hd] with z hspan
  intro k hk hn X hX Y hY a b hXY
  let inc : Fin k ↪ Fin m := ⟨Fin.castLE hk.le, Fin.castLE_injective hk.le⟩
  let g := fun i : Fin k => (z (inc i)).1
  have hquad (i : Fin k) : g i ⬝ᵥ ((X - Y) *ᵥ g i) = 0 := by
    rw [sub_mulVec, dotProduct_sub, cavity_quad_on_true hX (inc i) i.isLt,
      cavity_quad_on_true hY (inc i) i.isLt, sub_self]
  have hprod (i : Fin k) : (a ⬝ᵥ g i) * (b ⬝ᵥ g i) = 0 := by
    have h := hquad i
    rw [hXY, add_mulVec, dotProduct_add] at h
    simp only [vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul,
      dotProduct_comm (g i) a, dotProduct_comm (g i) b] at h
    linarith [mul_comm (a ⬝ᵥ g i) (b ⬝ᵥ g i)]
  apply sub_eq_zero.mp
  rw [hXY]
  rcases complement_property hn g (fun e => hspan (e.trans inc)) hprod with ha | hb
  · ext i j
    simp [ha]
  · ext i j
    simp [hb]

/-- In particular, adding the same background matrix to two rank-one matrices
cannot produce distinct feasible witnesses once there are `2d - 1` true rows. -/
theorem ae_cavity_rankOne_difference {d m : ℕ} (hd : 0 < d) :
    ∀ᵐ z ∂noiseLaw d m, ∀ k < m, 2 * d ≤ k + 1 →
      ∀ X ∈ cavityWitnesses z k, ∀ Y ∈ cavityWitnesses z k, ∀ v w : Fin d → ℝ,
        X - Y = vecMulVec v v - vecMulVec w w → X = Y := by
  filter_upwards [ae_cavity_excludes_symmetric_product (m := m) hd] with z hz
  intro k hk hn X hX Y hY v w hvw
  apply hz k hk hn X hX Y hY ((2 : ℝ)⁻¹ • (v - w)) (v + w)
  rw [hvw]
  ext i j
  simp [vecMulVec_apply]
  ring

/-! ## Feasible spectral margins and insertion chords -/

/-- Removing a spectral floor anchored at `J` and rescaling the remaining witness
dilates the vector of measurements about the measurements of `J`. -/
theorem exists_psd_floor_iff_dilated_rhs {d : ℕ} {ι : Type*} (D : ι → Mat d)
    (b : ι → ℝ) (J : Mat d) {h : ℝ} (hh : h < 1) :
    (∃ X : Mat d, (X - h • J).PosSemidef ∧ ∀ i, frobInner (D i) X = b i) ↔
    ∃ Y : Mat d, Y.PosSemidef ∧ ∀ i,
      frobInner (D i) Y = (b i - h * frobInner (D i) J) / (1 - h) := by
  have hh' : 0 < 1 - h := sub_pos.mpr hh
  have smul_right (A B : Mat d) (c : ℝ) : frobInner A (c • B) = c * frobInner A B := by
    rw [frobInner_comm, frobInner_smul_left, frobInner_comm B A]
  constructor
  · rintro ⟨X, hX, hx⟩
    refine ⟨(1-h)⁻¹ • (X - h • J), hX.smul (inv_nonneg.mpr hh'.le), fun i => ?_⟩
    rw [smul_right, frobInner_sub_right, smul_right, hx i]
    ring
  · rintro ⟨Y, hY, hy⟩
    refine ⟨(1-h) • Y + h • J, ?_, fun i => ?_⟩
    · rw [add_sub_cancel_right]
      exact hY.smul hh'.le
    · rw [frobInner_add_right, smul_right, smul_right, hy i]
      field_simp [hh'.ne']
      ring

private theorem chord_floor_psd {d : ℕ} {W : Mat d} {r : ℝ}
    (hr : 0 ≤ r) (hb : QFBound W r) :
    ((r • (1 : Mat d)) + W).PosSemidef ∧ ((r • (1 : Mat d)) - W).PosSemidef := by
  have hH : W.IsHermitian := isHermitian_iff_isSymm.mpr hb.1
  have hI : (r • (1 : Mat d)).IsHermitian := ((PosSemidef.one (n := Fin d) (R := ℝ)).smul hr).isHermitian
  constructor
  · apply posSemidef_iff_dotProduct_mulVec.mpr
    refine ⟨hI.add hH, fun x => ?_⟩
    simp only [star_trivial, add_mulVec, Matrix.smul_mulVec, one_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
    linarith [(abs_le.mp (hb.2 x)).1]
  · apply posSemidef_iff_dotProduct_mulVec.mpr
    refine ⟨hI.sub hH, fun x => ?_⟩
    simp only [star_trivial, sub_mulVec, Matrix.smul_mulVec, one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]
    linarith [(abs_le.mp (hb.2 x)).2]

/-- A spectral floor accommodates any supported perturbation whose quadratic forms
are bounded in absolute value by the floor times the squared vector norm. -/
theorem psd_chord_on_subspace_of_qfBound {d : ℕ} {X P W : Mat d} {r : ℝ}
    (hr : 0 ≤ r) (hX : (X - r • P).PosSemidef) (hP : P.IsSymm) (hPP : P * P = P)
    (hPW : P * W * P = W) (hW : QFBound W r) :
    (X + W).PosSemidef ∧ (X - W).PosSemidef := by
  obtain ⟨hplus, hminus⟩ := chord_floor_psd hr hW
  have hP' : Pᴴ = P := (isHermitian_iff_isSymm.mpr hP).eq
  have ha := hplus.conjTranspose_mul_mul_same P
  have hb := hminus.conjTranspose_mul_mul_same P
  rw [hP', Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    hPP, hPW] at ha
  rw [hP', Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    hPP, hPW] at hb
  constructor
  · convert hX.add ha using 1; abel
  · convert hX.add hb using 1; abel

/-- If the center dominates `rP` on a spectral subspace, every symmetric perturbation
supported on that subspace of Frobenius norm at most `r` keeps both endpoints PSD. -/
theorem psd_chord_on_subspace {d : ℕ} {X P W : Mat d} {r : ℝ}
    (hr : 0 ≤ r) (hX : (X - r • P).PosSemidef) (hP : P.IsSymm) (hPP : P * P = P)
    (hW : W.IsSymm) (hPW : P * W * P = W) (hF : frobInner W W ≤ r ^ 2) :
    (X + W).PosSemidef ∧ (X - W).PosSemidef :=
  psd_chord_on_subspace_of_qfBound hr hX hP hPP hPW
    (Graph.CompressedLiftGram.QFBound_of_frobInner_self_le hW hr hF)

/-- In eigenvector coordinates the entries of a symmetric perturbation may use any
pair whose two spectral square roots have product at least `a`. The two endpoints
remain positive semidefinite after a change of basis by `B`. A zero spectral
coordinate is allowed, since the support condition forces its row and column to vanish. -/
theorem psd_chord_of_spectral_products {d : ℕ} {X W : Mat d} (B : Mat d)
    (s : Fin d → ℝ) {a : ℝ} (ha : 0 < a)
    (hX : (X - Bᵀ * diagonal (fun i => s i ^ 2) * B).PosSemidef)
    (hW : W.IsSymm) (hsupport : ∀ i j, W i j ≠ 0 → a ≤ s i * s j)
    (hF : frobInner W W ≤ a ^ 2) :
    (X + Bᵀ * W * B).PosSemidef ∧ (X - Bᵀ * W * B).PosSemidef := by
  let S := diagonal s
  let U : Mat d := of fun i j => W i j / (s i * s j)
  have he (i j : Fin d) : (s i * s j) * U i j = W i j := by
    by_cases h : W i j = 0
    · simp [U, h]
    · change (s i * s j) * (W i j / (s i * s j)) = W i j
      rw [div_eq_mul_inv, mul_left_comm, mul_inv_cancel₀ (ha.trans_le (hsupport i j h)).ne', mul_one]
  have hU : U.IsSymm := by
    ext i j
    simp only [U, transpose_apply, of_apply, hW.apply j i, mul_comm (s j) (s i)]
  have hentry (i j : Fin d) : a ^ 2 * (U i j * U i j) ≤ W i j * W i j := by
    by_cases h : W i j = 0
    · simp [U, h]
    · calc
        _ ≤ (s i * s j) ^ 2 * (U i j * U i j) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le (hsupport i j h) 2) (mul_self_nonneg _)
        _ = _ := by rw [← he i j]; ring
  have hUF : frobInner U U ≤ 1 ^ 2 := by
    have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      Finset.sum_le_sum (s := Finset.univ) fun j _ => hentry i j
    simp only [← Finset.mul_sum, ← frobInner_eq_sum] at h
    rw [one_pow]
    exact (le_of_mul_le_mul_left (h.trans (by simpa using hF)) (sq_pos_of_pos ha))
  obtain ⟨hp, hn⟩ := chord_floor_psd zero_le_one
    (Graph.CompressedLiftGram.QFBound_of_frobInner_self_le hU zero_le_one hUF)
  simp only [one_smul] at hp hn
  have hS : Sᴴ = S := by simp [S]
  have hSS : S * S = diagonal (fun i => s i ^ 2) := by simp [S, sq, diagonal_mul_diagonal]
  have hSU : S * U * S = W := by
    ext i j
    simpa only [S, mul_diagonal, diagonal_mul, mul_right_comm (s i) (U i j) (s j)] using he i j
  have hp' := hp.conjTranspose_mul_mul_same S
  have hn' := hn.conjTranspose_mul_mul_same S
  rw [hS, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hSS, hSU] at hp'
  rw [hS, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hSS, hSU] at hn'
  have hp'' := hp'.conjTranspose_mul_mul_same B
  have hn'' := hn'.conjTranspose_mul_mul_same B
  rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_add, Matrix.add_mul] at hp''
  rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul] at hn''
  constructor
  · convert hX.add hp'' using 1; abel
  · convert hX.add hn'' using 1; abel

/-- A background-null two-sided chord gives strict crossing whenever its measurement
half-width exceeds the center's residual. -/
theorem cavity_straddles_of_chord {d m : ℕ} {z : Fin m → RowNoise d} {k : ℕ} {X W A : Mat d}
    (hX : X ∈ cavityWitnesses z k)
    (hW : ∀ i : Fin m, i.val ≠ k → frobInner (affineMeasurement (hybridRows z k i)) W = 0)
    (hp : (X + W).PosSemidef) (hn : (X - W).PosSemidef)
    (hwidth : |1 - frobInner A X| < frobInner A W) :
    straddles (cavityWitnesses z k) (frobInner A) 1 := by
  obtain ⟨hl, hu⟩ := abs_lt.mp hwidth
  refine ⟨⟨X - W, ⟨hn, fun i hi => ?_⟩, ?_⟩, ⟨X + W, ⟨hp, fun i hi => ?_⟩, ?_⟩⟩
  · rw [frobInner_sub_right, hX.2 i hi, hW i hi, sub_zero]
  · rw [frobInner_sub_right]
    linarith
  · rw [frobInner_add_right, hX.2 i hi, hW i hi, add_zero]
  · rw [frobInner_add_right]
    linarith

private theorem commonLevel_of_psd_chord {d m : ℕ} {z : Fin m → RowNoise d} {i : Fin m}
    (hd : 0 < d) (hm : 2 ≤ m) (hg : goodCavity z i.val) (A : Mat d)
    {X W : Mat d} (hX : X ∈ cavityWitnesses z i.val)
    (hp : (X + W).PosSemidef) (hn : (X - W).PosSemidef)
    (hnull : ∀ j : Fin m, j.val ≠ i.val → frobInner (affineMeasurement (hybridRows z i.val j)) W = 0)
    (hwidth : |1 - frobInner (affineMeasurement A) X| < frobInner (affineMeasurement A) W) :
    commonLevel (fun j => if j.val = i.val then A else hybridRows z i.val j) := by
  obtain ⟨⟨Y, hY, hlo⟩, Z, hZ, hhi⟩ := cavity_straddles_of_chord hX hnull hp hn hwidth
  apply (commonLevel_iff_affine_insertion hm i A hg).2
  let f := frobInner (affineMeasurement A)
  have hf : Continuous f := by
    change Continuous (fun Y : Mat d => frobInner (affineMeasurement A) Y)
    simp only [frobInner_eq_sum]
    fun_prop
  have hconn := (cavity_compact hd hm i.isLt hg).2.isPreconnected.image f hf.continuousOn
  exact hconn.Icc_subset ⟨Y, hY, rfl⟩ ⟨Z, hZ, rfl⟩ ⟨hlo.le, hhi⟩

/-- A two-sided chord on a supported spectral subspace certifies feasibility after
insertion of a centered row. Its contribution can therefore be discarded when
bounding insertion failures on this cavity. -/
theorem commonLevel_of_spectral_chord {d m : ℕ} {z : Fin m → RowNoise d} {i : Fin m}
    (hd : 0 < d) (hm : 2 ≤ m) (hg : goodCavity z i.val) (A : Mat d)
    {X P W : Mat d} {r : ℝ} (hX : X ∈ cavityWitnesses z i.val)
    (hr : 0 ≤ r) (hfloor : (X - r • P).PosSemidef) (hP : P.IsSymm) (hPP : P * P = P)
    (hs : W.IsSymm) (hPW : P * W * P = W) (hF : frobInner W W ≤ r ^ 2)
    (hnull : ∀ j : Fin m, j.val ≠ i.val → frobInner (affineMeasurement (hybridRows z i.val j)) W = 0)
    (hwidth : |1 - frobInner (affineMeasurement A) X| < frobInner (affineMeasurement A) W) :
    commonLevel (fun j => if j.val = i.val then A else hybridRows z i.val j) := by
  obtain ⟨hp, hn⟩ := psd_chord_on_subspace hr hfloor hP hPP hs hPW hF
  exact commonLevel_of_psd_chord hd hm hg A hX hp hn hnull hwidth

/-- Scaling a supported background-null direction with quadratic-form bound `b`
by `r / b` uses the spectral floor `r` and gives two feasible endpoints.
The insertion succeeds if their measurement half-width exceeds the residual. -/
theorem commonLevel_of_scaled_qf_chord {d m : ℕ} {z : Fin m → RowNoise d} {i : Fin m}
    (hd : 0 < d) (hm : 2 ≤ m) (hg : goodCavity z i.val) (A : Mat d)
    {X P B : Mat d} {r b : ℝ} (hX : X ∈ cavityWitnesses z i.val) (hr : 0 ≤ r)
    (hfloor : (X - r • P).PosSemidef) (hP : P.IsSymm) (hPP : P * P = P)
    (hPB : P * B * P = B) (hq : QFBound B b) (hb : 0 < b)
    (hnull : ∀ j : Fin m, j.val ≠ i.val → frobInner (affineMeasurement (hybridRows z i.val j)) B = 0)
    (hwidth : |1 - frobInner (affineMeasurement A) X| < (r / b) * frobInner (affineMeasurement A) B) :
    commonLevel (fun j => if j.val = i.val then A else hybridRows z i.val j) := by
  let c := r / b
  have hc : 0 ≤ c := div_nonneg hr hb.le
  have hscaled : QFBound (c • B) r := by
    simpa only [abs_of_nonneg hc, c, div_mul_cancel₀ _ hb.ne'] using hq.smul c
  have hsupport : P * (c • B) * P = c • B := by
    rw [Matrix.mul_smul, Matrix.smul_mul, hPB]
  obtain ⟨hp, hn⟩ := psd_chord_on_subspace_of_qfBound hr hfloor hP hPP hsupport hscaled
  have hpair (D : Mat d) : frobInner D (c • B) = c * frobInner D B := by
    rw [frobInner_comm, frobInner_smul_left, frobInner_comm B D]
  apply commonLevel_of_psd_chord hd hm hg A hX hp hn
  · intro j hj
    rw [hpair, hnull j hj, mul_zero]
  · rwa [hpair]

open scoped Matrix.Norms.L2Operator in
/-- For a supported background-null direction `B` orthogonal to the residual
of the inserted affine measurement, the perturbations `±(r / ‖B‖) • B` yield
measurement half-width `r * frobInner B B / ‖B‖`. Here the denominator is
the Euclidean operator norm. Orthogonal projection onto any subspace of
supported background-null directions supplies the residual orthogonality. -/
theorem commonLevel_of_projected_operator_chord {d m : ℕ} {z : Fin m → RowNoise d} {i : Fin m}
    (hd : 0 < d) (hm : 2 ≤ m) (hg : goodCavity z i.val) (A : Mat d)
    {X P B : Mat d} {r : ℝ} (hX : X ∈ cavityWitnesses z i.val) (hr : 0 ≤ r)
    (hfloor : (X - r • P).PosSemidef) (hP : P.IsSymm) (hPP : P * P = P)
    (hs : B.IsSymm) (hPB : P * B * P = B) (hB : B ≠ 0)
    (hnull : ∀ j : Fin m, j.val ≠ i.val → frobInner (affineMeasurement (hybridRows z i.val j)) B = 0)
    (horth : frobInner (affineMeasurement A - B) B = 0)
    (hwidth : |1 - frobInner (affineMeasurement A) X| < r * frobInner B B / ‖B‖) :
    commonLevel (fun j => if j.val = i.val then A else hybridRows z i.val j) := by
  have hnorm := norm_pos_iff.mpr hB
  let : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have hsa : IsSelfAdjoint B := (isHermitian_iff_isSymm.mpr hs).isSelfAdjoint
  have hq : QFBound B ‖B‖ := by
    simpa only [cfc_id ℝ B hsa] using QFBound_cfc hs (f := id) (r := ‖B‖)
      (fun x hx => by simpa only [id_eq, Real.norm_eq_abs] using spectrum.norm_le_norm_of_mem hx)
  apply commonLevel_of_scaled_qf_chord hd hm hg A hX hr hfloor hP hPP hPB hq hnorm hnull
  rw [frobInner_comm, frobInner_sub_right, frobInner_comm B (affineMeasurement A),
    sub_eq_zero] at horth
  rwa [horth, div_mul_eq_mul_div]

/-- A perturbation in the span of eligible spectral pairs can certify an insertion
even when some of its entries join directions on opposite sides of a spectral cutoff. -/
theorem commonLevel_of_spectral_product_chord {d m : ℕ} {z : Fin m → RowNoise d} {i : Fin m}
    (hd : 0 < d) (hm : 2 ≤ m) (hg : goodCavity z i.val) (A B : Mat d)
    (s : Fin d → ℝ) {X W : Mat d} {a : ℝ} (hX : X ∈ cavityWitnesses z i.val) (ha : 0 < a)
    (hfloor : (X - Bᵀ * diagonal (fun j => s j ^ 2) * B).PosSemidef)
    (hW : W.IsSymm) (hsupport : ∀ j k, W j k ≠ 0 → a ≤ s j * s k)
    (hF : frobInner W W ≤ a ^ 2)
    (hnull : ∀ j : Fin m, j.val ≠ i.val →
      frobInner (affineMeasurement (hybridRows z i.val j)) (Bᵀ * W * B) = 0)
    (hwidth : |1 - frobInner (affineMeasurement A) X| <
      frobInner (affineMeasurement A) (Bᵀ * W * B)) :
    commonLevel (fun j => if j.val = i.val then A else hybridRows z i.val j) := by
  obtain ⟨hp, hn⟩ := psd_chord_of_spectral_products B s ha hfloor hW hsupport hF
  exact commonLevel_of_psd_chord hd hm hg A hX hp hn hnull hwidth

end EllipsoidFitting.CriticalCLT

