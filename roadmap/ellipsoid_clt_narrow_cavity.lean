import roadmap.ellipsoid_clt_true_insertion
import roadmap.ellipsoid_clt_joint_interval

/-!
# Probability of insertion into a narrow cavity

An independent inverse squared radius must fall in the interval of measurements
of the normalized row on the cavity. Bounding that interval by its Frobenius
radius gives a uniform bound on the probability that either row fits.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Filter Topology EllipsoidFitting.Graph.RemainingScaffold
open scoped BigOperators
namespace EllipsoidFitting.CriticalCLT

/-- An integrable bound on the Frobenius size of a one-leg measurement after
normalizing the two Gaussian vectors by their joint length. -/
def angularNormMajorant {d : ℕ} (a : Fin d → Fin d → ℝ) : ℝ :=
  2 + (∑ i, radiusSq (a i)) / (d:ℝ)^2

theorem angularNormMajorant_nonneg {d : ℕ} (a : Fin d → Fin d → ℝ) :
    0 ≤ angularNormMajorant a := by
  have : 0 ≤ ∑ i, radiusSq (a i) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold angularNormMajorant
  positivity

private theorem rawMatrix_energy_le {d : ℕ} (a : Fin d → Fin d → ℝ) :
    frobInner (tracelessGaussian a) (tracelessGaussian a) ≤ ∑ i, radiusSq (a i) := by
  apply (Graph.ProjectedIdentityRotation.frobInner_remove_trace_le _).trans
  simp only [frobInner_eq_sum, canonicalGaussian, Matrix.smul_apply, Matrix.add_apply,
    Matrix.transpose_apply, Matrix.of_apply, smul_eq_mul, radiusSq]
  calc
    _ ≤ ∑ i, ∑ j, ((a i j)^2 + (a j i)^2)/2 := by
      gcongr with i hi j hj
      nlinarith [sq_nonneg (a i j - a j i)]
    _ = _ := by
      simp only [← Finset.sum_div, Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun i j => a j i ^2)]
      ring

private theorem frob_test_le {d : ℕ} (A Y : Mat d) {η : ℝ} (hη : 0 ≤ η)
    (hY : frobInner Y Y ≤ η^2) :
    |frobInner A Y| ≤ Real.sqrt (frobInner A A) * η := by
  have hcs := Graph.CompressedLiftGram.frobInner_sq_le_self_mul_self A Y
  apply abs_le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hη)
  rw [mul_pow, Real.sq_sqrt (frobInner_self_nonneg A)]
  exact hcs.trans (mul_le_mul_of_nonneg_left hY (frobInner_self_nonneg _))

theorem true_angular_test_le {d : ℕ} {g : Fin d → ℝ} (hR : radiusSq g ≤ 1)
    (Y : Mat d) {η : ℝ} (hη : 0 ≤ η) (hY : frobInner Y Y ≤ η^2) :
    |frobInner (affineMeasurement (rankOneRow g)) Y| ≤ η := by
  rw [affine_rankOneRow_matrix]
  have hnorm : frobInner (vecMulVec g g) (vecMulVec g g) = (radiusSq g)^2 := by
    simp only [frobInner_eq_sum, vecMulVec_apply, radiusSq, pow_two, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hR0 : 0 ≤ radiusSq g := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h := frob_test_le (vecMulVec g g) Y hη hY
  rw [hnorm, Real.sqrt_sq hR0] at h
  exact h.trans (mul_le_of_le_one_left hη hR)

theorem oneLeg_angular_test_le {d : ℕ} (hd : 0 < d) (w : RowNoise d)
    (hR : radiusSq w.1 ≤ 1) (hS : radiusSq w.2.1 ≤ 1) (Y : Mat d) {η : ℝ}
    (hη : 0 ≤ η) (hY : frobInner Y Y ≤ η^2) :
    |frobInner (affineMeasurement (oneLegRow w)) Y| ≤ angularNormMajorant w.2.2 * η := by
  let a := w.2.2
  let H := tracelessGaussian a
  let R := radiusSq w.1
  let S := radiusSq w.2.1
  let U := ∑ i, radiusSq (a i)
  have hdpos : 0 < (d:ℝ) := by exact_mod_cast hd
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hU : 0 ≤ U := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have htr := frob_test_le (1 : Mat d) Y hη hY
  rw [frobInner_one_left, frobInner_one_one] at htr
  have htr' : R / d * |Y.trace| ≤ η := by
    calc
      _ ≤ (1 / d) * (Real.sqrt d * η) := by gcongr
      _ ≤ 1 * η := by
        rw [← mul_assoc, one_div, inv_mul_eq_div]
        gcongr
        exact (div_le_one hdpos).2 (Real.sqrt_le_iff.mpr ⟨hdpos.le, by nlinarith [sq_nonneg ((d:ℝ)-1)]⟩)
      _ = _ := one_mul _
  have hsc : oneLegScale d R S ≤ 1 / d := by
    apply div_le_div_of_nonneg_right _ hdpos.le
    apply Real.sqrt_le_one.mpr
    exact (mul_le_mul_of_nonneg_right hR hS0).trans (by simpa using hS)
  have hprobe := (frob_test_le H Y hη hY).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (rawMatrix_energy_le a)) hη)
  have hquad : 2/d * Real.sqrt U ≤ 1 + U/(d:ℝ)^2 := by
    apply (le_div_iff₀ (a := 2/d * Real.sqrt U) (b := (1:ℝ)*d^2 + U) (by positivity : 0 < (d:ℝ)^2)).mpr ?_ |>.trans_eq
      (by field_simp)
    field_simp
    nlinarith [sq_nonneg ((d:ℝ)-Real.sqrt U), Real.sq_sqrt hU]
  rw [affine_oneLegRow_matrix hd, frobInner_add_left, frobInner_smul_left,
    frobInner_one_left, frobInner_smul_left]
  apply (abs_add_le ..).trans
  change |R / d * Y.trace| + |(Real.sqrt 2 * oneLegScale d R S) * frobInner H Y| ≤ _
  rw [abs_mul, abs_of_nonneg (div_nonneg hR0 hdpos.le), abs_mul, abs_of_nonneg (by
    unfold oneLegScale; positivity : 0 ≤ Real.sqrt 2 * oneLegScale d R S)]
  calc
    _ ≤ η + (2 * (1/d)) * (Real.sqrt U * η) := by
      have hsqrt : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      exact add_le_add htr' (mul_le_mul (mul_le_mul hsqrt hsc (div_nonneg (Real.sqrt_nonneg _) hdpos.le)
        (by norm_num)) hprobe (abs_nonneg _) (by positivity))
    _ = η + (2/d * Real.sqrt U) * η := by ring
    _ ≤ η + (1 + U/(d:ℝ)^2) * η := by gcongr
    _ = _ := by unfold angularNormMajorant; dsimp [U, a]; ring

/-- The majorant has dimension-independent expectation under the Gaussian array law. -/
theorem angularNormMajorant_mean {d : ℕ} (hd : 0 < d) :
    Integrable (@angularNormMajorant d) (Measure.pi fun _ : Fin d => standardPointLaw d) ∧
    (∫ a, angularNormMajorant a ∂(Measure.pi fun _ : Fin d => standardPointLaw d)) = 3 := by
  let μ := Measure.pi fun _ : Fin d => standardPointLaw d
  have hR : Integrable (@radiusSq d) (standardPointLaw d) := by
    simpa only [pow_one] using integrable_standardPoint_radius_pow hd 1
  have he (i : Fin d) : Integrable (fun a : Fin d → Fin d → ℝ => radiusSq (a i)) μ :=
    integrable_comp_eval (μ := fun _ : Fin d => standardPointLaw d) hR
  have hi : Integrable (fun a : Fin d → Fin d → ℝ => ∑ i, radiusSq (a i)) μ :=
    integrable_finsetSum _ fun i _ => he i
  have hmean : (∫ x, radiusSq x ∂standardPointLaw d) = d := by
    simpa using standardPoint_radius_pow hd 1
  refine ⟨(integrable_const 2).add (hi.div_const _), ?_⟩
  change (∫ a, 2 + (∑ i, radiusSq (a i)) / (d:ℝ)^2 ∂μ) = 3
  rw [integral_add (integrable_const _) (hi.div_const _), integral_const, integral_div,
    integral_finsetSum _ (fun i _ => he i)]
  have hm (i : Fin d) : (∫ a, radiusSq (a i) ∂μ) = d := by
    rw [← hmean]
    exact integral_comp_eval (μ := fun _ : Fin d => standardPointLaw d)
      hR.aestronglyMeasurable
  simp only [hm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    probReal_univ, one_smul]
  field_simp [Nat.cast_ne_zero.mpr hd.ne']
  norm_num


private theorem fit_sdiff_le_of_approximation {d : ℕ} (hd : 0 < d) {C K : Set (Mat d)}
    (hC : IsCompact C) (hK : IsCompact K) (hKn : K.Nonempty) (hKv : Convex ℝ K)
    {η : ℝ} (hη : 0 ≤ η)
    (hnear : ∀ X ∈ C, ∃ Y ∈ K, frobInner (X-Y) (X-Y) ≤ η^2)
    (F : RowNoise d → Mat d) (hF : Continuous F)
    (hscale : ∀ (t : ℝ) (u : Fin (d+d) → ℝ) a,
      affineMeasurement (F (jointRow (t • u) a)) = t^2 • affineMeasurement (F (jointRow u a)))
    (D : (Fin d → Fin d → ℝ) → ℝ) (hD0 : ∀ a, 0 ≤ D a)
    (hDi : Integrable D (Measure.pi fun _ : Fin d => standardPointLaw d))
    (hbound : ∀ u a (Y : Mat d), frobInner Y Y ≤ η^2 →
      |frobInner (affineMeasurement (F (jointRow (unitDir u) a))) Y| ≤ D a * η) :
    (rowNoiseLaw d).real (cavityFitEvent F C \ cavityFitEvent F K) ≤
      (2*(2*(d:ℝ)*Real.sqrt ((d:ℝ)+1))) * ((∫ a, D a ∂(Measure.pi fun _ : Fin d => standardPointLaw d)) * η) := by
  let Ω := (Fin (d+d) → ℝ) × (Fin d → Fin d → ℝ)
  let γ := standardPointLaw (d+d)
  let H := Measure.pi fun _ : Fin d => standardPointLaw d
  let T (p : Ω × (Fin (d+d) → ℝ)) :=
    jointRow (Real.sqrt (radiusSq p.2) • unitDir p.1.1) p.1.2
  have hp := measurePreserving_polarJointRow hd
  let E := T ⁻¹' (cavityFitEvent F C \ cavityFitEvent F K)
  have hm := (measurableSet_cavityFitEvent hF hC).diff (measurableSet_cavityFitEvent hF hK)
  have hE : MeasurableSet E := hm.preimage hp.measurable
  rw [← hp.measureReal_preimage hm.nullMeasurableSet]
  change ((γ.prod H).prod γ).real E ≤ _
  rw [measureReal_def, Measure.prod_apply hE, ← integral_toReal
    (measurable_measure_prodMk_left hE).aemeasurable (ae_of_all _ fun _ => measure_lt_top _ _)]
  calc
    _ ≤ ∫ p : Ω, (2*(2*(d:ℝ)*Real.sqrt ((d:ℝ)+1))) * (D p.2 * η) ∂(γ.prod H) := by
      apply integral_mono_of_nonneg (ae_of_all _ fun _ => ENNReal.toReal_nonneg)
        (((hDi.comp_snd γ).mul_const η).const_mul _)
      filter_upwards with p
      let shape := affineMeasurement (F (jointRow (unitDir p.1) p.2))
      let f := fun X : Mat d => frobInner shape X
      let L := sInf (f '' K)
      let U := sSup (f '' K)
      let r := D p.2 * η
      have hr : 0 ≤ r := mul_nonneg (hD0 _) hη
      have hf : Continuous f := by simp only [f, frobInner_eq_sum]; fun_prop
      have hint : f '' K = Set.Icc L U := eq_Icc_of_connected_compact
        ((show IsConnected K from ⟨hKn,hKv.isPreconnected⟩).image f hf.continuousOn) (hK.image hf)
      let lower := {g : Fin (d+d) → ℝ | L-r ≤ (radiusSq g)⁻¹ ∧ (radiusSq g)⁻¹ ≤ L}
      let upper := {g : Fin (d+d) → ℝ | U ≤ (radiusSq g)⁻¹ ∧ (radiusSq g)⁻¹ ≤ U+r}
      change γ.real (Prod.mk p ⁻¹' E) ≤ _
      refine le_trans (b := γ.real (lower ∪ upper)) ?_ ((measureReal_union_le ..).trans ?_)
      · apply ENNReal.toReal_mono (measure_ne_top _ _)
        apply measure_mono_ae
        filter_upwards [ae_standardPoint_radius_pos (by omega : 0 < d+d)] with g hg
        rintro ⟨hfit,hmiss⟩
        have hfg (S : Set (Mat d)) := polarJointRow_mem_fit_iff F hscale S p.1 g p.2 hg
        obtain ⟨X,hX,he⟩ := (hfg C).mp hfit
        have hn : (radiusSq g)⁻¹ ∉ Set.Icc L U := by rwa [← hint, ← hfg K]
        obtain ⟨Y,hY,hy⟩ := hnear X hX
        have hb : |f X-f Y| ≤ r := by
          change |frobInner shape X - frobInner shape Y| ≤ _
          rw [← frobInner_sub_right]
          exact hbound _ _ _ hy
        have hYI := hint ▸ (Set.mem_image_of_mem f hY)
        change L ≤ f Y ∧ f Y ≤ U at hYI
        by_cases hL : L ≤ (radiusSq g)⁻¹
        · apply Or.inr
          change U ≤ (radiusSq g)⁻¹ ∧ (radiusSq g)⁻¹ ≤ U+r
          exact ⟨le_of_lt (lt_of_not_ge fun q => hn ⟨hL,q⟩), by linarith [(abs_le.mp hb).2]⟩
        · apply Or.inl
          change L-r ≤ (radiusSq g)⁻¹ ∧ (radiusSq g)⁻¹ ≤ L
          exact ⟨by linarith [(abs_le.mp hb).1], (lt_of_not_ge hL).le⟩
      · exact (add_le_add (joint_invRadius_band (d := d) hd (a := L-r) (b := L) (by linarith))
          (joint_invRadius_band (d := d) hd (a := U) (b := U+r) (by linarith))).trans_eq (by ring)
    _ = _ := by rw [integral_const_mul, integral_mul_const, integral_fun_snd]; simp [H, γ]

/-- One-sided approximation controls the probability that the original set fits
while its convex approximation fails, for each of the two coupled row laws. -/
theorem cavityFit_exclusive_stability {d : ℕ} (hd : 0 < d) {C K : Set (Mat d)}
    (hC : IsCompact C) (hK : IsCompact K) (hKn : K.Nonempty) (hKv : Convex ℝ K)
    {η : ℝ} (hη : 0 ≤ η)
    (hCK : ∀ X ∈ C, ∃ Y ∈ K, frobInner (X-Y) (X-Y) ≤ η^2) :
    (rowNoiseLaw d).real (cavityFitEvent (fun w => rankOneRow w.1) C \
      cavityFitEvent (fun w => rankOneRow w.1) K) ≤ 4*(d:ℝ)*Real.sqrt ((d:ℝ)+1)*η ∧
    (rowNoiseLaw d).real (cavityFitEvent oneLegRow C \ cavityFitEvent oneLegRow K) ≤
      12*(d:ℝ)*Real.sqrt ((d:ℝ)+1)*η := by
  constructor
  · refine (fit_sdiff_le_of_approximation hd hC hK hKn hKv hη hCK (fun w => rankOneRow w.1)
      (by fun_prop [rankOneRow, Matrix.vecMulVec]) affine_jointRow_scale_true
      (fun _ => 1) (fun _ => zero_le_one) (integrable_const 1) ?_).trans_eq ?_
    · intro u a Y hY
      simpa only [one_mul] using true_angular_test_le (jointRow_unitDir_radii_le_one u a).1 Y hη hY
    · rw [integral_const, probReal_univ, one_smul, one_mul]
      ring
  · have hmean := angularNormMajorant_mean hd
    have hf : Continuous (@oneLegRow d) := by
      fun_prop [oneLegRow, oneLegScale, traceCoordinate, traceAxis, tracelessGaussian, canonicalGaussian, radiusSq]
    refine (fit_sdiff_le_of_approximation hd hC hK hKn hKv hη hCK oneLegRow hf
      (affine_jointRow_scale_oneLeg hd) angularNormMajorant
      angularNormMajorant_nonneg hmean.1 ?_).trans_eq ?_
    · intro u a Y hY
      obtain ⟨hR, hS⟩ := jointRow_unitDir_radii_le_one u a
      exact oneLeg_angular_test_le hd _ hR hS Y hη hY
    · rw [hmean.2]
      ring

/-- The fitting probability is Lipschitz for the Frobenius Hausdorff distance on
nonempty compact convex witness sets. -/
theorem cavityFit_probability_stability {d : ℕ} (hd : 0 < d) {C K : Set (Mat d)}
    (hC : IsCompact C) (hCn : C.Nonempty) (hCv : Convex ℝ C)
    (hK : IsCompact K) (hKn : K.Nonempty) (hKv : Convex ℝ K) {η : ℝ} (hη : 0 ≤ η)
    (hCK : ∀ X ∈ C, ∃ Y ∈ K, frobInner (X-Y) (X-Y) ≤ η^2)
    (hKC : ∀ X ∈ K, ∃ Y ∈ C, frobInner (X-Y) (X-Y) ≤ η^2) :
    |(rowNoiseLaw d).real (cavityFitEvent (fun w => rankOneRow w.1) C) -
      (rowNoiseLaw d).real (cavityFitEvent (fun w => rankOneRow w.1) K)| ≤
        4*(d:ℝ)*Real.sqrt ((d:ℝ)+1)*η ∧
    |(rowNoiseLaw d).real (cavityFitEvent oneLegRow C) -
      (rowNoiseLaw d).real (cavityFitEvent oneLegRow K)| ≤ 12*(d:ℝ)*Real.sqrt ((d:ℝ)+1)*η := by
  have hforward := cavityFit_exclusive_stability hd hC hK hKn hKv hη hCK
  have hback := cavityFit_exclusive_stability hd hK hC hCn hCv hη hKC
  let μ := rowNoiseLaw d
  have hsub (A B : Set (RowNoise d)) (hB : MeasurableSet B) :
      μ.real A - μ.real B ≤ μ.real (A \ B) := by
    have h := measureReal_inter_add_sdiff (μ := μ) (s := A) hB
    linarith [measureReal_mono (μ := μ) (Set.inter_subset_right : A ∩ B ⊆ B)]
  have habs (F : RowNoise d → Mat d) (hF : Continuous F) {q : ℝ}
      (hf : μ.real (cavityFitEvent F C \ cavityFitEvent F K) ≤ q)
      (hb : μ.real (cavityFitEvent F K \ cavityFitEvent F C) ≤ q) :
      |μ.real (cavityFitEvent F C) - μ.real (cavityFitEvent F K)| ≤ q := by
    apply abs_le.mpr
    constructor
    · linarith only [(hsub _ _ (measurableSet_cavityFitEvent hF hC)).trans hb]
    · exact (hsub _ _ (measurableSet_cavityFitEvent hF hK)).trans hf
  exact ⟨habs _ (by fun_prop [rankOneRow, Matrix.vecMulVec]) hforward.1 hback.1,
    habs _ (by fun_prop [oneLegRow, oneLegScale, traceCoordinate, traceAxis, tracelessGaussian,
      canonicalGaussian, radiusSq]) hforward.2 hback.2⟩

/-- All the witnesses in this good cavity lie in one Frobenius ball of radius
`η`. The center can be chosen after the background has been observed. -/
def NarrowCavity {d m : ℕ} (z : Fin m → RowNoise d) (i : Fin m) (η : ℝ) : Prop :=
  goodCavity z i.val ∧ ∃ X : Mat d, ∀ Y ∈ cavityWitnesses z i.val,
    frobInner (Y-X) (Y-X) ≤ η^2

/-- The two independent insertions each have small fitting probability in a
narrow cavity. Their constants differ by the mean size of the Gaussian angle. -/
theorem narrowCavity_frozen_fit_le {d m : ℕ} {z : Fin m → RowNoise d} {i : Fin m}
    (hd : 0 < d) (hm : 2 ≤ m) {η : ℝ} (hη : 0 ≤ η) (hn : NarrowCavity z i η) :
    (rowNoiseLaw d).real {w | commonLevel
      (fun l => if l.val = i.val then rankOneRow w.1 else hybridRows z i.val l)} ≤
        4 * (d:ℝ) * Real.sqrt ((d:ℝ)+1) * η ∧
    (rowNoiseLaw d).real {w | commonLevel
      (fun l => if l.val = i.val then oneLegRow w else hybridRows z i.val l)} ≤
        12 * (d:ℝ) * Real.sqrt ((d:ℝ)+1) * η := by
  obtain ⟨hg,X,hX⟩ := hn
  have hnear := cavityFit_exclusive_stability hd (cavity_compact hd hm i.isLt hg).1
    (isCompact_singleton (x := X)) (Set.singleton_nonempty X) (convex_singleton X)
    hη (fun Y hY => ⟨X, Set.mem_singleton X, hX Y hY⟩)
  have hsingle (F : RowNoise d → Mat d) (hF : Continuous F)
      (hs : ∀ (t : ℝ) (u : Fin (d+d) → ℝ) a,
        affineMeasurement (F (jointRow (t • u) a)) = t^2 • affineMeasurement (F (jointRow u a))) :
      (rowNoiseLaw d).real (cavityFitEvent F {X}) = 0 := by
    rw [compact_fit_eq_joint_interval hd F hF hs isCompact_singleton (convex_singleton X)]
    simp
  have he (F : RowNoise d → Mat d) : {w | commonLevel
      (fun l => if l.val = i.val then F w else hybridRows z i.val l)} =
      cavityFitEvent F (cavityWitnesses z i.val) := by
    ext w
    exact commonLevel_iff_affine_insertion hm i (F w) hg
  rw [he,he]
  have ht := hnear.1
  have hj := hnear.2
  rw [measureReal_sdiff_null (hsingle _ (by fun_prop [rankOneRow, Matrix.vecMulVec])
    affine_jointRow_scale_true)] at ht
  rw [measureReal_sdiff_null (hsingle _ (by fun_prop [oneLegRow, oneLegScale, traceCoordinate,
    traceAxis, tracelessGaussian, canonicalGaussian, radiusSq]) (affine_jointRow_scale_oneLeg hd))] at hj
  exact ⟨ht,hj⟩

/-- The probability of a disagreement on a narrow background in the original
coupling is bounded uniformly over the replaced row and its background. -/
theorem narrowCavity_disagreement_le {d m : ℕ} (hd : 0 < d) (hm : 2 ≤ m) (i : Fin m)
    {η : ℝ} (hη : 0 ≤ η) :
    (noiseLaw d m).real {z | NarrowCavity z i η ∧
      ¬(commonLevel (hybridRows z (i.val+1)) ↔ commonLevel (hybridRows z i.val))} ≤
      16 * (d:ℝ) * Real.sqrt ((d:ℝ)+1) * η := by
  let T := {z : Fin m → RowNoise d | commonLevel (hybridRows z (i.val+1))}
  let J := {z : Fin m → RowNoise d | commonLevel (hybridRows z i.val)}
  let N := {z : Fin m → RowNoise d | NarrowCavity z i η}
  refine (measureReal_mono (s₂ := N ∩ (T ∪ J)) ?_).trans ?_
  · rintro z ⟨hn, hne⟩
    exact ⟨hn, by_contra fun hu => hne ⟨fun ht => (hu (Or.inl ht)).elim, fun hj => (hu (Or.inr hj)).elim⟩⟩
  apply row_event_le_of_frozen_bound i ((measurableSet_hybridCommonLevel d m _).union
    (measurableSet_hybridCommonLevel d m _)) (by positivity)
  intro z hz
  have heq (w : RowNoise d) :
      hybridRows (Function.update z i w) (i.val+1) =
        (fun l => if l.val = i.val then rankOneRow w.1 else hybridRows z i.val l) ∧
      hybridRows (Function.update z i w) i.val =
        (fun l => if l.val = i.val then oneLegRow w else hybridRows z i.val l) := by
    constructor <;> funext l <;> by_cases e : l = i
    all_goals try { subst l; simp [hybridRows] }
    all_goals
      have hne : l.val ≠ i.val := fun h => e (Fin.ext h)
      have hlt : l.val < i.val+1 ↔ l.val < i.val := by omega
      simp [hybridRows, hne, Function.update_of_ne e, hlt]
  obtain ⟨ht,hj⟩ := narrowCavity_frozen_fit_le hd hm hη hz
  apply le_trans _ ((measureReal_union_le ..).trans ((add_le_add ht hj).trans_eq (by ring)))
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro w (hw | hw)
  · exact Or.inl ((heq w).1 ▸ hw : commonLevel _)
  · exact Or.inr ((heq w).2 ▸ hw : commonLevel _)

/-- Signed crossings restricted to the common backgrounds without a spectral
margin whose cavity extends beyond the given Frobenius radius. -/
def offMarginWideInsertionDifference (d m : ℕ) (i : Fin m) (η : ℝ) : ℝ :=
  let T := {z : Fin m → RowNoise d | commonLevel (hybridRows z (i.val+1))}
  let J := {z : Fin m → RowNoise d | commonLevel (hybridRows z i.val)}
  let M := {z : Fin m → RowNoise d | HasTrueInsertionMargin z i}
  let N := {z : Fin m → RowNoise d | NarrowCavity z i η}
  (noiseLaw d m).real (((T \ J) \ M) \ N) - (noiseLaw d m).real (((J \ T) \ M) \ N)

private theorem offMarginWideInsertionDifference_error {d m : ℕ} (hd : 0 < d) (hm : 2 ≤ m)
    (i : Fin m) {η : ℝ} (hη : 0 ≤ η) :
    |commonOffMarginInsertionDifference d m i - offMarginWideInsertionDifference d m i η| ≤
      16 * (d:ℝ) * Real.sqrt ((d:ℝ)+1) * η := by
  let T := {z : Fin m → RowNoise d | commonLevel (hybridRows z (i.val+1))}
  let J := {z : Fin m → RowNoise d | commonLevel (hybridRows z i.val)}
  let M := {z : Fin m → RowNoise d | HasTrueInsertionMargin z i}
  let N := {z : Fin m → RowNoise d | NarrowCavity z i η}
  let μ := noiseLaw d m
  let D := {z : Fin m → RowNoise d | NarrowCavity z i η ∧ ¬(z ∈ T ↔ z ∈ J)}
  have herr (A : Set (Fin m → RowNoise d)) (hA : A ∩ N ⊆ D) :
      0 ≤ μ.real A - μ.real (A \ N) ∧ μ.real A - μ.real (A \ N) ≤ μ.real D := by
    refine ⟨sub_nonneg.mpr (measureReal_mono Set.sdiff_subset), ?_⟩
    have hu := measureReal_union_le (μ := μ) (A \ N) (A ∩ N)
    rw [Set.sdiff_union_inter] at hu
    linarith [measureReal_mono (μ := μ) hA]
  have ht := herr ((T \ J) \ M) fun _ h => ⟨h.2, fun e => h.1.1.2 (e.mp h.1.1.1)⟩
  have hj := herr ((J \ T) \ M) fun _ h => ⟨h.2, fun e => h.1.1.2 (e.mpr h.1.1.1)⟩
  have hbound : μ.real D ≤ _ := narrowCavity_disagreement_le hd hm i hη
  apply le_trans (b := μ.real D) ?_ hbound
  change |(μ.real ((T \ J) \ M) - μ.real ((J \ T) \ M)) -
      (μ.real (((T \ J) \ M) \ N) - μ.real (((J \ T) \ M) \ N))| ≤ _
  exact abs_le.mpr ⟨by linarith only [ht.1, hj.2], by linarith only [ht.2, hj.1]⟩

/-- Discarding narrow cavities costs a vanishing total when the Frobenius
radius times the cubic dimension factor and the radial density bound tends to zero. -/
theorem offMarginWideInsertionDifference_remainder_tendsto_zero {m : ℕ → ℕ} {α : ℝ}
    (hm : CriticalScale m α) {η : ℕ → ℝ} (hη : ∀ d, 0 ≤ η d)
    (hrate : Tendsto (fun d : ℕ => (d:ℝ)^3 * Real.sqrt ((d:ℝ)+1) * η d) atTop (𝓝 0)) :
    Tendsto (fun d => (∑ i : Fin (m d), commonOffMarginInsertionDifference d (m d) i) -
      ∑ i : Fin (m d), offMarginWideInsertionDifference d (m d) i (η d)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun d : ℕ => 16 * ((d:ℝ)^3 * Real.sqrt ((d:ℝ)+1) * η d))
      atTop (𝓝 0) := by simpa using hrate.const_mul 16
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  apply squeeze_zero' (.of_forall fun _ => abs_nonneg _) _ hlim
  filter_upwards [hm.eventually_interior, hm.eventually_quadratic_bounds, eventually_ge_atTop (1:ℕ)]
    with d hd hquad hd1
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun i _ =>
    offMarginWideInsertionDifference_error (by omega : 0 < d) hd.2.1 i (hη d))).trans ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn := hη d
  apply (mul_le_mul_of_nonneg_right hquad.2 (by positivity)).trans_eq
  ring

/-- At each critical offset the two crossing probabilities may be restricted
to backgrounds that fail the true-row margin and exceed the given cavity radius. -/
theorem signed_balance_iff_off_margin_wide_insertions {m : ℕ → ℕ} {α : ℝ}
    (hm : CriticalScale m α) {η : ℕ → ℝ} (hη : ∀ d, 0 ≤ η d)
    (hrate : Tendsto (fun d : ℕ => (d:ℝ)^3 * Real.sqrt ((d:ℝ)+1) * η d) atTop (𝓝 0)) :
    Tendsto (fun d => ∑ k ∈ Finset.range (m d), (angularFlux d (m d) k - ghostFlux d (m d) k))
      atTop (𝓝 0) ↔ Tendsto (fun d => ∑ i : Fin (m d),
        offMarginWideInsertionDifference d (m d) i (η d)) atTop (𝓝 0) := by
  rw [signed_balance_iff_off_true_insertion_margin hm]
  have he := offMarginWideInsertionDifference_remainder_tendsto_zero hm hη hrate
  constructor
  · intro h
    simpa using h.sub he
  · intro h
    simpa using he.add h

/-- The inverse fourth power radius gives an unconditional localization for every critical schedule. -/
theorem signed_balance_iff_off_margin_inverse_fourth_radius {m : ℕ → ℕ} {α : ℝ}
    (hm : CriticalScale m α) :
    Tendsto (fun d => ∑ k ∈ Finset.range (m d), (angularFlux d (m d) k - ghostFlux d (m d) k))
      atTop (𝓝 0) ↔ Tendsto (fun d => ∑ i : Fin (m d),
        offMarginWideInsertionDifference d (m d) i (1/(d:ℝ)^4)) atTop (𝓝 0) := by
  apply signed_balance_iff_off_margin_wide_insertions hm (fun d => by positivity)
  have hs : Tendsto (fun d : ℕ => Real.sqrt (d:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht : Tendsto (fun d : ℕ => 2 / Real.sqrt (d:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hs
  apply squeeze_zero' (.of_forall fun d => by positivity) _ ht
  filter_upwards [eventually_ge_atTop (1:ℕ)] with d hd
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hd0 : 0 < (d:ℝ) := by linarith
  have hs0 := Real.sqrt_pos.mpr hd0
  have hroot : Real.sqrt ((d:ℝ)+1) ≤ 2 * Real.sqrt d := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt hd0.le]
    linarith
  calc
    _ = Real.sqrt ((d:ℝ)+1) / d := by field_simp
    _ ≤ (2 * Real.sqrt d) / d := div_le_div_of_nonneg_right hroot hd0.le
    _ = _ := by field_simp; nlinarith [Real.sq_sqrt hd0.le]

/-! ## Shared trace of the two row laws -/

/-- Orthogonal projection onto scalar matrices in Frobenius inner product. -/
def scalarTraceProjection (d : ℕ) : Mat d →ₗ[ℝ] Mat d :=
  (Matrix.traceLinearMap (Fin d) ℝ ℝ).smulRight ((d : ℝ)⁻¹ • (1 : Mat d))

theorem scalarTraceProjection_apply {d : ℕ} (X : Mat d) :
    scalarTraceProjection d X = (X.trace / d) • (1 : Mat d) := by
  simp [scalarTraceProjection, smul_smul, div_eq_mul_inv]

/-- The trace of each affine row is the same squared Gaussian radius on every
sample. All scalar matrices consequently give the same level-one fit event. -/
theorem cavityFitEvent_scalarTraceProjection {d : ℕ} (hd : 0 < d) (C : Set (Mat d)) :
    cavityFitEvent (fun w : RowNoise d => rankOneRow w.1) (scalarTraceProjection d '' C) =
      cavityFitEvent oneLegRow (scalarTraceProjection d '' C) := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have ht (w : RowNoise d) :
      (affineMeasurement (rankOneRow w.1)).trace = (affineMeasurement (oneLegRow w)).trace := by
    have htr : (tracelessGaussian w.2.2).trace = 0 := by
      simp [tracelessGaussian, Matrix.trace_sub, Matrix.trace_smul, hd0]
    rw [affine_rankOneRow_matrix, Matrix.trace_vecMulVec, affine_oneLegRow_matrix hd,
      Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, htr]
    simp [radiusSq, dotProduct, sq, hd0]
  have he (w : RowNoise d) (X : Mat d) :
      frobInner (affineMeasurement (rankOneRow w.1)) (scalarTraceProjection d X) =
        frobInner (affineMeasurement (oneLegRow w)) (scalarTraceProjection d X) := by
    rw [frobInner_comm _ (scalarTraceProjection d X), frobInner_comm _ (scalarTraceProjection d X),
      scalarTraceProjection_apply, frobInner_smul_left, frobInner_smul_left, frobInner_one_left,
      frobInner_one_left, ht]
  ext w
  constructor
  · rintro ⟨_, ⟨X, hX, rfl⟩, h⟩
    exact ⟨_, ⟨X, hX, rfl⟩, (he w X).symm.trans h⟩
  · rintro ⟨_, ⟨X, hX, rfl⟩, h⟩
    exact ⟨_, ⟨X, hX, rfl⟩, (he w X).trans h⟩

/-- Both directions of the Frobenius approximation by projected witnesses use the
same point of the original cavity. -/
private theorem scalarTraceProjection_approximation {d : ℕ} {C : Set (Mat d)} {η : ℝ}
    (hη : ∀ X ∈ C, frobInner (X - scalarTraceProjection d X) (X - scalarTraceProjection d X) ≤ η^2) :
    (∀ X ∈ C, ∃ Y ∈ scalarTraceProjection d '' C, frobInner (X - Y) (X - Y) ≤ η^2) ∧
    (∀ Y ∈ scalarTraceProjection d '' C, ∃ X ∈ C, frobInner (Y - X) (Y - X) ≤ η^2) := by
  constructor
  · exact fun X hX => ⟨_, Set.mem_image_of_mem _ hX, hη X hX⟩
  · rintro _ ⟨X, hX, rfl⟩
    refine ⟨X, hX,?_⟩
    rw [← neg_sub (X) (scalarTraceProjection d X)]
    simpa only [frobInner_eq_sum, Matrix.neg_apply, neg_mul_neg] using hη X hX

/-- On a compact convex cavity whose traceless parts have norm at most `η`, each
exclusive crossing has probability at most `16 d √(d+1) η`. -/
theorem scalarTrace_exclusive_comparison {d : ℕ} (hd : 0 < d) {C : Set (Mat d)} (hC : IsCompact C)
    (hn : C.Nonempty) (hc : Convex ℝ C) {η : ℝ} (hη : 0 ≤ η)
    (htr : ∀ X ∈ C,
      frobInner (X - scalarTraceProjection d X) (X - scalarTraceProjection d X) ≤ η^2) :
    (rowNoiseLaw d).real (cavityFitEvent (fun w => rankOneRow w.1) C \
      cavityFitEvent oneLegRow C) ≤ 16*(d : ℝ)*Real.sqrt ((d : ℝ)+1)*η ∧
    (rowNoiseLaw d).real (cavityFitEvent oneLegRow C \
      cavityFitEvent (fun w => rankOneRow w.1) C) ≤ 16*(d : ℝ)*Real.sqrt ((d : ℝ)+1)*η := by
  let K := scalarTraceProjection d '' C
  let T (S : Set (Mat d)) := cavityFitEvent (fun w => rankOneRow w.1) S
  let J (S : Set (Mat d)) := cavityFitEvent oneLegRow S
  have hK : IsCompact K := hC.image (scalarTraceProjection d).continuous_of_finiteDimensional
  have hKn : K.Nonempty := hn.image _
  have hKc : Convex ℝ K := hc.linear_image (scalarTraceProjection d)
  have hs : T K = J K := cavityFitEvent_scalarTraceProjection hd C
  obtain ⟨hf, hr⟩ := scalarTraceProjection_approximation htr
  obtain ⟨hT, hJ⟩ := cavityFit_exclusive_stability hd hC hK hKn hKc hη hf
  obtain ⟨hT',hJ'⟩ := cavityFit_exclusive_stability hd hK hC hn hc hη hr
  change (rowNoiseLaw d).real (T C \ J C) ≤ _ ∧ (rowNoiseLaw d).real (J C \ T C) ≤ _
  constructor
  · have hsub : T C \ J C ⊆ (T C \ T K) ∪ (J K \ J C) := by
      rintro w ⟨ht, hj⟩
      by_cases hw : w ∈ T K
      · exact Or.inr ⟨hs ▸ hw, hj⟩
      · exact Or.inl ⟨ht, hw⟩
    exact (measureReal_mono hsub).trans ((measureReal_union_le ..).trans
      ((add_le_add hT hJ').trans_eq (by ring)))
  · have hsub : J C \ T C ⊆ (J C \ J K) ∪ (T K \ T C) := by
      rintro w ⟨hj, ht⟩
      by_cases hw : w ∈ J K
      · exact Or.inr ⟨hs.symm ▸ hw, ht⟩
      · exact Or.inl ⟨hj, hw⟩
    exact (measureReal_mono hsub).trans ((measureReal_union_le ..).trans
      ((add_le_add hJ hT').trans_eq (by ring)))
/-- The true and one-leg fit probabilities differ by at most the cost of their
traceless parts, uniformly over the range of traces in the cavity. -/
theorem scalarTrace_signed_comparison {d : ℕ} (hd : 0 < d) {C : Set (Mat d)} (hC : IsCompact C)
    (hn : C.Nonempty) (hc : Convex ℝ C) {η : ℝ} (hη : 0 ≤ η)
    (htr : ∀ X ∈ C,
      frobInner (X - scalarTraceProjection d X) (X - scalarTraceProjection d X) ≤ η^2) :
    |(rowNoiseLaw d).real (cavityFitEvent (fun w => rankOneRow w.1) C) -
      (rowNoiseLaw d).real (cavityFitEvent oneLegRow C)| ≤ 16*(d : ℝ)*Real.sqrt ((d : ℝ)+1)*η := by
  let T := cavityFitEvent (fun w : RowNoise d => rankOneRow w.1) C
  let J := cavityFitEvent oneLegRow C
  let μ := rowNoiseLaw d
  have hT : MeasurableSet T := measurableSet_cavityFitEvent (by fun_prop [rankOneRow, Matrix.vecMulVec]) hC
  have hJ : MeasurableSet J := measurableSet_cavityFitEvent (by
    fun_prop [oneLegRow, oneLegScale, traceCoordinate, traceAxis, tracelessGaussian,
      canonicalGaussian, radiusSq]) hC
  have h₁ := measureReal_inter_add_sdiff (μ := μ) (s := T) hJ
  have h₂ := measureReal_inter_add_sdiff (μ := μ) (s := J) hT
  rw [Set.inter_comm J T] at h₂
  obtain ⟨hf, hb⟩ := scalarTrace_exclusive_comparison hd hC hn hc hη htr
  change μ.real (T \ J) ≤ _ at hf
  change μ.real (J \ T) ≤ _ at hb
  change |μ.real T - μ.real J| ≤ _
  exact abs_le.mpr ⟨by linarith only [hf, hb, h₁, h₂, (measureReal_nonneg : 0 ≤ μ.real (T \ J))],
    by linarith only [hf, h₁, h₂, (measureReal_nonneg : 0 ≤ μ.real (J \ T))]⟩

end EllipsoidFitting.CriticalCLT
