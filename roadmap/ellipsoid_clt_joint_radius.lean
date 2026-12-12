import proof.ridge.diagonal_moment
import roadmap.ellipsoid_clt_cavity_concentration
import roadmap.ellipsoid_clt_resampling
import roadmap.ellipsoid_clt_radial

/-!
# The shared Gaussian radius of the two insertions

Combining the true and ghost Gaussian points exposes one independent squared radius.
Both affine row measurements are linear in it after the joint direction is fixed.
A level band for either affine measurement also controls the endpoints over a compact
cavity. Perturbing both endpoints by at most the inverse cube of the dimension
produces a vanishing total crossing error at critical scale.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Set Filter Topology EllipsoidFitting.Graph.RemainingScaffold
open scoped BigOperators

namespace EllipsoidFitting.CriticalCLT

/-- Split a joint Gaussian vector into the primary and ghost points of an inserted row. -/
def jointRow {d : ℕ} (u : Fin (d+d) → ℝ) (a : Fin d → Fin d → ℝ) : RowNoise d :=
  (fun i => u (i.castAdd d), fun i => u (i.natAdd d), a)

/-- The concatenated vector and independent matrix generate the specified row noise law. -/
theorem measurePreserving_jointRow (d : ℕ) :
    MeasurePreserving (fun p : (Fin (d+d) → ℝ) × (Fin d → Fin d → ℝ) => jointRow p.1 p.2)
      ((standardPointLaw (d+d)).prod (Measure.pi fun _ : Fin d => standardPointLaw d))
      (rowNoiseLaw d) := by
  let H := Measure.pi fun _ : Fin d => standardPointLaw d
  let e : Fin (d+d) ≃ Fin d ⊕ Fin d := finSumFinEquiv.symm
  let γ := gaussianReal 0 1
  have h := (measurePreserving_sumPiEquivProdPi (fun _ : Fin d ⊕ Fin d => γ)).comp
    (measurePreserving_piCongrLeft (fun _ : Fin d ⊕ Fin d => γ) e)
  have hsplit : MeasurePreserving (fun u : Fin (d+d) → ℝ =>
      ((fun i : Fin d => u (i.castAdd d)), fun i : Fin d => u (i.natAdd d)))
      (standardPointLaw (d+d)) ((standardPointLaw d).prod (standardPointLaw d)) := by
    convert h using 1
    · funext u
      apply Prod.ext <;> funext i
      · change u (i.castAdd d) = MeasurableEquiv.piCongrLeft (fun _ => ℝ) e u (.inl i)
        simpa only [e, finSumFinEquiv_symm_apply_castAdd] using
          (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) e u (i.castAdd d)).symm
      · change u (i.natAdd d) = MeasurableEquiv.piCongrLeft (fun _ => ℝ) e u (.inr i)
        simpa only [e, finSumFinEquiv_symm_apply_natAdd] using
          (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) e u (i.natAdd d)).symm
    · rfl
    · rfl
  exact (measurePreserving_prodAssoc (standardPointLaw d) (standardPointLaw d) H).comp
    (hsplit.prod (MeasurePreserving.id H))

/-- Draw the joint direction and a fresh independent joint radius before inserting either row. -/
theorem measurePreserving_polarJointRow {d : ℕ} (hd : 0 < d) :
    MeasurePreserving (fun p : ((Fin (d+d) → ℝ) × (Fin d → Fin d → ℝ)) × (Fin (d+d) → ℝ) =>
      jointRow (Real.sqrt (radiusSq p.2) • unitDir p.1.1) p.1.2)
      (((standardPointLaw (d+d)).prod (Measure.pi fun _ : Fin d => standardPointLaw d)).prod
        (standardPointLaw (d+d))) (rowNoiseLaw d) := by
  let γ := standardPointLaw (d+d)
  let H := Measure.pi fun _ : Fin d => standardPointLaw d
  have h := resamplePoint_measurePreserving (d := d+d) (by omega)
  exact (measurePreserving_jointRow d).comp ((h.prod (.id H)).comp
    (((measurePreserving_prodAssoc γ γ H).symm MeasurableEquiv.prodAssoc).comp
      (((MeasurePreserving.id γ).prod Measure.measurePreserving_swap).comp
        (measurePreserving_prodAssoc γ H γ))))

/-- Both input radii make up the squared length of the joint Gaussian vector. -/
theorem jointRow_radiusSq_add {d : ℕ} (u : Fin (d+d) → ℝ) (a : Fin d → Fin d → ℝ) :
    radiusSq (jointRow u a).1 + radiusSq (jointRow u a).2.1 = radiusSq u := by
  exact (Fin.sum_univ_add (fun i => u i ^ 2)).symm

/-- Each half of the normalized joint vector has squared length at most one. -/
theorem jointRow_unitDir_radii_le_one {d : ℕ} (u : Fin (d+d) → ℝ) (a : Fin d → Fin d → ℝ) :
    radiusSq (jointRow (unitDir u) a).1 ≤ 1 ∧ radiusSq (jointRow (unitDir u) a).2.1 ≤ 1 := by
  have hu : radiusSq (unitDir u) ≤ 1 := by
    by_cases hz : u = 0
    · simp [hz, unitDir, radiusSq]
    · simpa only [radiusSq, dotProduct, sq] using (unitDir_dot_self_of_ne_zero hz).le
  have hR (x : Fin d → ℝ) : 0 ≤ radiusSq x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h := jointRow_radiusSq_add (unitDir u) a
  constructor <;> linarith [hR (jointRow (unitDir u) a).1, hR (jointRow (unitDir u) a).2.1]

/-- Simultaneous scaling of the two point inputs scales a genuine affine row quadratically. -/
theorem affine_jointRow_scale_true {d : ℕ} (t : ℝ) (u : Fin (d+d) → ℝ) (a : Fin d → Fin d → ℝ) :
    affineMeasurement (rankOneRow (jointRow (t • u) a).1) =
      t^2 • affineMeasurement (rankOneRow (jointRow u a).1) := by
  rw [affine_rankOneRow_matrix, affine_rankOneRow_matrix]
  change vecMulVec (t • (jointRow u a).1) (t • (jointRow u a).1) = _
  rw [smul_vecMulVec, vecMulVec_smul, smul_smul, sq]

private theorem joint_smul_radius {n : ℕ} (t : ℝ) (u : Fin n → ℝ) :
    radiusSq (t • u) = t^2 * radiusSq u := by
  simp only [radiusSq, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

/-- Simultaneous scaling of the two point inputs scales a one-leg affine row quadratically. -/
theorem affine_jointRow_scale_oneLeg {d : ℕ} (hd : 0 < d) (t : ℝ)
    (u : Fin (d+d) → ℝ) (a : Fin d → Fin d → ℝ) :
    affineMeasurement (oneLegRow (jointRow (t • u) a)) =
      t^2 • affineMeasurement (oneLegRow (jointRow u a)) := by
  rw [affine_oneLegRow_matrix hd, affine_oneLegRow_matrix hd, smul_add, smul_smul, smul_smul]
  let R := radiusSq (jointRow u a).1
  let S := radiusSq (jointRow u a).2.1
  have hR : radiusSq (jointRow (t • u) a).1 = t^2 * R := joint_smul_radius t _
  have hS : radiusSq (jointRow (t • u) a).2.1 = t^2 * S := joint_smul_radius t _
  rw [hR, hS]
  change ((t^2*R)/(d:ℝ)) • _ + (Real.sqrt 2 * (Real.sqrt ((t^2*R)*(t^2*S)) / d)) •
    tracelessGaussian a = (t^2*(R/d)) • _ + (t^2*(Real.sqrt 2*(Real.sqrt (R*S)/d))) • _
  rw [show (t^2*R)*(t^2*S) = (t^2)^2*(R*S) by ring, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (sq_nonneg _)]
  congr 2 <;> ring

/-- For an independent variable whose interval masses have density bound `C`,
random intervals cost at most their mean length times `C`. -/
theorem independent_interval_probability_le {Ω G : Type*}
    [MeasurableSpace Ω] [MeasurableSpace G] (μ : Measure Ω) (ν : Measure G)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {Y : G → ℝ} (hY : Measurable Y)
    {C : ℝ} (hband : ∀ a b : ℝ, a ≤ b → ν.real {g | a ≤ Y g ∧ Y g ≤ b} ≤ C*(b-a))
    (c D : Ω → ℝ) (hc : Measurable c) (hD : Measurable D) (hDn : ∀ u, 0 ≤ D u)
    (hDi : Integrable D μ) :
    (μ.prod ν).real {p | |Y p.2 - c p.1| ≤ D p.1} ≤ (2*C) * ∫ u, D u ∂μ := by
  have hm : MeasurableSet {p : Ω × G | |Y p.2 - c p.1| ≤ D p.1} :=
    measurableSet_le ((hY.comp measurable_snd).sub (hc.comp measurable_fst)).abs
      (hD.comp measurable_fst)
  rw [measureReal_def, Measure.prod_apply hm, ← integral_toReal
    (measurable_measure_prodMk_left hm).aemeasurable (ae_of_all _ fun _ => measure_lt_top _ _),
    ← integral_const_mul]
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => ENNReal.toReal_nonneg) (hDi.const_mul (2*C))
  filter_upwards with x
  change ν.real {g | |Y g - c x| ≤ D x} ≤ _
  have hs : {g | |Y g - c x| ≤ D x} ⊆ {g | c x - D x ≤ Y g ∧ Y g ≤ c x + D x} := by
    intro g hg
    obtain ⟨hl,hu⟩ := abs_le.mp (show |Y g - c x| ≤ D x from hg)
    exact ⟨by linarith, by linarith⟩
  calc
    _ ≤ _ := measureReal_mono hs
    _ ≤ _ := hband _ _ (by linarith [hDn x])
    _ = _ := by ring

/-- A fixed real multiple of the squared Gaussian radius has a uniformly small
probability of landing in a band around level one. -/
theorem scaled_radius_level_band {d : ℕ} (hd : 0 < d) (c : ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ < 1) :
    (standardPointLaw d).real {g | |radiusSq g * c - 1| ≤ δ} ≤
      Real.sqrt (2*(d:ℝ))/2 * Real.log ((1+δ)/(1-δ)) := by
  have hlo : 0 < 1-δ := sub_pos.mpr hδ1
  by_cases hc : 0 < c
  · let a := (1-δ)/c
    let b := (1+δ)/c
    have ha : 0 < a := div_pos hlo hc
    have hab : a ≤ b := div_le_div_of_nonneg_right (by linarith) hc.le
    refine (measureReal_mono (s₂ := {g | a ≤ radiusSq g ∧ radiusSq g ≤ b}) ?_).trans
      ((standardPoint_radiusSq_band hd ha hab).trans_eq ?_)
    · intro g hg
      change |radiusSq g * c - 1| ≤ δ at hg
      obtain ⟨hl, hu⟩ := abs_le.mp hg
      exact ⟨(div_le_iff₀ hc).mpr (by linarith), (le_div_iff₀ hc).mpr (by linarith)⟩
    · congr 2
      dsimp [b,a]
      field_simp
  · have hs : {g : Fin d → ℝ | |radiusSq g * c - 1| ≤ δ} = ∅ := by
      ext g
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hg
      have hR : 0 ≤ radiusSq g := Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith [mul_nonpos_of_nonneg_of_nonpos hR (le_of_not_gt hc), (abs_le.mp hg).1]
    rw [hs, measureReal_empty]
    exact mul_nonneg (by positivity) (Real.log_nonneg ((one_le_div hlo).mpr (by linarith)))

/-- The same level band applies after averaging over an independent real coefficient. -/
theorem independent_radius_level_band {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {d : ℕ} (hd : 0 < d)
    (c : Ω → ℝ) (hc : Measurable c) {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ < 1) :
    (μ.prod (standardPointLaw d)).real {p | |radiusSq p.2 * c p.1 - 1| ≤ δ} ≤
      Real.sqrt (2*(d:ℝ))/2 * Real.log ((1+δ)/(1-δ)) := by
  have hm : MeasurableSet {p : Ω × (Fin d → ℝ) | |radiusSq p.2 * c p.1 - 1| ≤ δ} := by
    apply measurableSet_le _ measurable_const
    unfold radiusSq
    fun_prop
  rw [measureReal_def, Measure.prod_apply hm, ← integral_toReal
    (measurable_measure_prodMk_left hm).aemeasurable (ae_of_all _ fun _ => measure_lt_top _ _)]
  calc
    _ ≤ ∫ _ : Ω, Real.sqrt (2*(d:ℝ))/2 * Real.log ((1+δ)/(1-δ)) ∂μ := by
      apply integral_mono_of_nonneg (ae_of_all _ fun _ => ENNReal.toReal_nonneg) (integrable_const _)
      exact ae_of_all _ fun x => scaled_radius_level_band hd (c x) hδ hδ1
    _ = _ := by simp

/-- A quadratically homogeneous measurement of the true and ghost inputs cannot
concentrate near level one, uniformly in its angular coefficient. -/
theorem homogeneous_row_level_band {d : ℕ} (hd : 0 < d) (f : RowNoise d → ℝ)
    (hf : Measurable f)
    (hscale : ∀ (t : ℝ) (u : Fin (d+d) → ℝ) a,
      f (jointRow (t • u) a) = t^2 * f (jointRow u a))
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ < 1) :
    (rowNoiseLaw d).real {w | |f w - 1| ≤ δ} ≤
      Real.sqrt d * Real.log ((1+δ)/(1-δ)) := by
  let Ω := (Fin (d+d) → ℝ) × (Fin d → Fin d → ℝ)
  let μ := (standardPointLaw (d+d)).prod (Measure.pi fun _ : Fin d => standardPointLaw d)
  let c := fun p : Ω => f (jointRow (unitDir p.1) p.2)
  have hc : Measurable c := hf.comp ((measurePreserving_jointRow d).measurable.comp
    ((measurable_unitDir.comp measurable_fst).prodMk measurable_snd))
  have hs : MeasurableSet {w | |f w - 1| ≤ δ} :=
    measurableSet_le (hf.sub measurable_const).abs measurable_const
  rw [← (measurePreserving_polarJointRow hd).measureReal_preimage hs.nullMeasurableSet]
  have he : (fun p : Ω × (Fin (d+d) → ℝ) =>
      jointRow (Real.sqrt (radiusSq p.2) • unitDir p.1.1) p.1.2) ⁻¹' {w | |f w - 1| ≤ δ} =
      {p | |radiusSq p.2 * c p.1 - 1| ≤ δ} := by
    ext p
    change (|f (jointRow ((Real.sqrt (radiusSq p.2)) • unitDir p.1.1) p.1.2) - 1| ≤ δ) ↔ _
    rw [hscale, Real.sq_sqrt (show 0 ≤ radiusSq p.2 from Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    rfl
  rw [he]
  apply (independent_radius_level_band μ (by omega : 0 < d+d) c hc hδ hδ1).trans_eq
  congr 1
  push_cast
  rw [show 2 * ((d:ℝ)+d) = 4*(d:ℝ) by ring, Real.sqrt_mul (by norm_num)]
  norm_num

/-- Every measurable positively homogeneous scalar function of the affine
measurement inherits the joint radial level-band bound. -/
theorem affine_row_functional_level_band {d : ℕ} (hd : 0 < d) (F : Mat d → ℝ)
    (hF : Measurable F) (hscale : ∀ (s : ℝ), 0 ≤ s → ∀ A, F (s • A) = s * F A)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ < 1) :
    (rowNoiseLaw d).real {w | |F (affineMeasurement (rankOneRow w.1)) - 1| ≤ δ} ≤
        Real.sqrt d * Real.log ((1+δ)/(1-δ)) ∧
    (rowNoiseLaw d).real {w | |F (affineMeasurement (oneLegRow w)) - 1| ≤ δ} ≤
        Real.sqrt d * Real.log ((1+δ)/(1-δ)) := by
  constructor
  · apply homogeneous_row_level_band hd _ (hF.comp ?_) _ hδ hδ1
    · apply Measurable.of_eval
      intro i
      apply Measurable.of_eval
      intro j
      simp only [affine_rankOneRow_matrix, Matrix.vecMulVec_apply]
      fun_prop
    · intro t u a
      dsimp only [Function.comp_apply]
      rw [affine_jointRow_scale_true, hscale _ (sq_nonneg t)]
  · apply homogeneous_row_level_band hd _ (hF.comp ?_) _ hδ hδ1
    · have hA (i j : Fin d) : Measurable (fun w : RowNoise d => canonicalGaussian w.2.2 i j) := by
        simp only [canonicalGaussian, Matrix.add_apply, Matrix.transpose_apply, Matrix.smul_apply,
          Matrix.of_apply, smul_eq_mul]
        fun_prop
      have hT : Measurable (fun w : RowNoise d => (canonicalGaussian w.2.2).trace) :=
        Finset.measurable_fun_sum _ (fun i _ => hA i i)
      have hE (i j : Fin d) : Measurable (fun w : RowNoise d => tracelessGaussian w.2.2 i j) :=
        (hA i j).sub ((hT.div_const _).mul_const _)
      apply Measurable.of_eval
      intro i
      apply Measurable.of_eval
      intro j
      simp only [affine_oneLegRow_matrix hd, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      unfold oneLegScale radiusSq
      fun_prop
    · intro t u a
      dsimp only [Function.comp_apply]
      rw [affine_jointRow_scale_oneLeg hd, hscale _ (sq_nonneg t)]

/-- The genuine and surrogate affine probes satisfy the same level-band bound
for every fixed matrix, including indefinite and singular witnesses. -/
theorem affine_row_level_band {d : ℕ} (hd : 0 < d) (X : Mat d)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ < 1) :
    (rowNoiseLaw d).real {w | |frobInner (affineMeasurement (rankOneRow w.1)) X - 1| ≤ δ} ≤
        Real.sqrt d * Real.log ((1+δ)/(1-δ)) ∧
    (rowNoiseLaw d).real {w | |frobInner (affineMeasurement (oneLegRow w)) X - 1| ≤ δ} ≤
        Real.sqrt d * Real.log ((1+δ)/(1-δ)) := by
  apply affine_row_functional_level_band hd (fun A => frobInner A X) _ _ hδ hδ1
  · simp only [frobInner_eq_sum]
    fun_prop
  · exact fun s _ A => frobInner_smul_left s A X

private theorem compact_extrema_scale {K : Set ℝ} (hK : IsCompact K) (hn : K.Nonempty)
    (s : ℝ) (hs : 0 ≤ s) :
    sInf ((fun x => s*x) '' K) = s*sInf K ∧ sSup ((fun x => s*x) '' K) = s*sSup K := by
  let f := fun x : ℝ => s*x
  have hc : IsCompact (f '' K) := hK.image (continuous_const.mul continuous_id)
  constructor
  · apply le_antisymm
    · exact csInf_le hc.bddBelow (mem_image_of_mem f (hK.sInf_mem hn))
    · apply le_csInf (hn.image _)
      rintro y ⟨x, hx, rfl⟩
      exact mul_le_mul_of_nonneg_left (csInf_le hK.bddBelow hx) hs
  · apply le_antisymm
    · apply csSup_le (hn.image _)
      rintro y ⟨x, hx, rfl⟩
      exact mul_le_mul_of_nonneg_left (le_csSup hK.bddAbove hx) hs
    · exact le_csSup hc.bddAbove (mem_image_of_mem f (hK.sSup_mem hn))

/-- Either endpoint of the affine measurement interval over a compact nonempty
cavity satisfies the same anti-concentration bound as a fixed witness. -/
theorem compact_cavity_endpoint_level_band {d : ℕ} (hd : 0 < d) {K : Set (Mat d)}
    (hK : IsCompact K) (hn : K.Nonempty) (e : Set ℝ → ℝ) (he : e = sInf ∨ e = sSup)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ < 1) :
    (rowNoiseLaw d).real {w | |e (frobInner (affineMeasurement (rankOneRow w.1)) '' K) - 1| ≤ δ} ≤
        Real.sqrt d * Real.log ((1+δ)/(1-δ)) ∧
    (rowNoiseLaw d).real {w | |e (frobInner (affineMeasurement (oneLegRow w)) '' K) - 1| ≤ δ} ≤
        Real.sqrt d * Real.log ((1+δ)/(1-δ)) := by
  have hpair : Continuous (fun p : Mat d × Mat d => frobInner p.1 p.2) := by
    simp only [frobInner_eq_sum]
    fun_prop
  apply affine_row_functional_level_band hd (fun A => e (frobInner A '' K)) _ _ hδ hδ1
  · rcases he with rfl | rfl
    · exact (hK.continuous_sInf hpair).measurable
    · exact (hK.continuous_sSup hpair).measurable
  · intro s hs A
    have hi : frobInner (s • A) '' K = (fun x : ℝ => s * x) '' (frobInner A '' K) := by
      rw [image_image]
      simp only [frobInner_smul_left]
    rw [hi]
    have h := compact_extrema_scale (hK.image (hpair.comp (Continuous.prodMk_right A)))
      (hn.image _) s hs
    rcases he with rfl | rfl
    · exact h.1
    · exact h.2

/-- Moving both extrema by at most `δ` changes the level-one crossing only inside
the union of the two endpoint bands. The perturbations may depend on the row. -/
theorem compact_cavity_crossing_perturbation_le {d : ℕ} (hd : 0 < d) {K : Set (Mat d)}
    (hK : IsCompact K) (hn : K.Nonempty) (A : RowNoise d → Mat d)
    (hA : A = (fun w => affineMeasurement (rankOneRow w.1)) ∨
      A = (fun w => affineMeasurement (oneLegRow w)))
    (lo hi : RowNoise d → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ < 1)
    (hlo : ∀ w, |lo w - sInf (frobInner (A w) '' K)| ≤ δ)
    (hhi : ∀ w, |hi w - sSup (frobInner (A w) '' K)| ≤ δ) :
    (rowNoiseLaw d).real {w | ¬ ((sInf (frobInner (A w) '' K) ≤ 1 ∧
      1 ≤ sSup (frobInner (A w) '' K)) ↔ (lo w ≤ 1 ∧ 1 ≤ hi w))} ≤
      2 * (Real.sqrt d * Real.log ((1+δ)/(1-δ))) := by
  let B (e : Set ℝ → ℝ) := {w | |e (frobInner (A w) '' K) - 1| ≤ δ}
  have hb (e : Set ℝ → ℝ) (he : e = sInf ∨ e = sSup) :
      (rowNoiseLaw d).real (B e) ≤ Real.sqrt d * Real.log ((1+δ)/(1-δ)) := by
    have h := compact_cavity_endpoint_level_band hd hK hn e he hδ hδ1
    rcases hA with rfl | rfl
    · exact h.1
    · exact h.2
  have hsub : {w | ¬ ((sInf (frobInner (A w) '' K) ≤ 1 ∧
      1 ≤ sSup (frobInner (A w) '' K)) ↔ (lo w ≤ 1 ∧ 1 ≤ hi w))} ⊆ B sInf ∪ B sSup := by
    intro w hw
    by_contra h
    have hL : ¬ (|sInf (frobInner (A w) '' K) - 1| ≤ δ) := fun h' => h (Or.inl h')
    have hU : ¬ (|sSup (frobInner (A w) '' K) - 1| ≤ δ) := fun h' => h (Or.inr h')
    have h1 := abs_le.mp (hlo w)
    have h2 := abs_le.mp (hhi w)
    apply hw
    constructor
    · rintro ⟨hL',hU'⟩
      constructor
      · by_contra hm
        exact hL (abs_le.mpr ⟨by linarith [h1.2], by linarith⟩)
      · by_contra hm
        exact hU (abs_le.mpr ⟨by linarith, by linarith [h2.1]⟩)
    · rintro ⟨hL',hU'⟩
      constructor
      · by_contra hm
        exact hL (abs_le.mpr ⟨by linarith, by linarith [h1.1]⟩)
      · by_contra hm
        exact hU (abs_le.mpr ⟨by linarith [h2.2], by linarith⟩)
  exact (measureReal_mono hsub).trans ((measureReal_union_le ..).trans
    ((add_le_add (hb _ (Or.inl rfl)) (hb _ (Or.inr rfl))).trans_eq (by ring)))

/-- For a critical schedule, the sum of the two endpoint-band estimates with
width `1/d³` tends to zero. -/
theorem CriticalScale.endpoint_band_budget_tendsto_zero {m : ℕ → ℕ} {α : ℝ}
    (hm : CriticalScale m α) :
    Tendsto (fun d : ℕ => (m d : ℝ) *
      (2 * (Real.sqrt d * Real.log ((1+1/(d:ℝ)^3)/(1-1/(d:ℝ)^3))))) atTop (𝓝 0) := by
  have ht : Tendsto (fun d : ℕ => 8 / Real.sqrt (d:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  apply squeeze_zero' _ _ ht
  all_goals
    filter_upwards [hm.eventually_quadratic_bounds, eventually_ge_atTop (2 : ℕ)] with d hdim hd
    have hd' : 2 ≤ (d:ℝ) := by exact_mod_cast hd
    have hd0 : 0 < (d:ℝ) := by linarith
    let δ := 1/(d:ℝ)^3
    have hδ : 0 ≤ δ := by dsimp [δ]; positivity
    have hδ' : δ ≤ 1/2 := by
      dsimp [δ]
      apply (div_le_iff₀ (by positivity)).mpr
      have hcube := pow_le_pow_left₀ (by norm_num : 0 ≤ (2:ℝ)) hd' 3
      linarith
    have hm0 : 0 < 1-δ := by linarith
    have hnon := Real.log_nonneg ((one_le_div hm0).mpr (by linarith : 1-δ ≤ 1+δ))
  · exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (mul_nonneg (Real.sqrt_nonneg _) hnon))
  · have hl : Real.log ((1+δ)/(1-δ)) ≤ 4*δ := by
      apply (Real.log_le_sub_one_of_pos (div_pos (by linarith) hm0)).trans
      apply (sub_le_iff_le_add).mpr
      apply (div_le_iff₀ hm0).mpr
      nlinarith [mul_nonneg hδ (sub_nonneg.mpr hδ')]
    calc
      _ ≤ (d:ℝ)^2 * (2 * (Real.sqrt d * (4*δ))) := by gcongr; exact hdim.2
      _ = _ := by
        dsimp [δ]
        field_simp [(Real.sqrt_pos.mpr hd0).ne']
        nlinarith only [Real.sq_sqrt hd0.le]

end EllipsoidFitting.CriticalCLT
