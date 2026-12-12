import roadmap.ellipsoid_clt_models
import proof.seed.trace_bound

/-!
# Resampling one Gaussian radius

The direction of a standard Gaussian vector is independent of its squared radius.
Replacing that radius with the radius of an independent vector preserves the standard
Gaussian law. The pointwise normalization identities include the zero vector.
-/

open MeasureTheory Matrix ProbabilityTheory
open EllipsoidFitting.Graph.RemainingScaffold
namespace EllipsoidFitting.CriticalCLT

private lemma radiusSq_eq_dot {d : ℕ} (g : Fin d → ℝ) : radiusSq g = g ⬝ᵥ g := by
  simp only [radiusSq, dotProduct, sq]

/-- Multiplication by a positive scalar preserves a vector's direction. -/
lemma unitDir_pos_smul {d : ℕ} (g : Fin d → ℝ) {c : ℝ} (hc : 0 < c) :
    unitDir (c • g) = unitDir g := by
  unfold unitDir
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le,
    _root_.mul_inv_rev, smul_smul, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

/-- Polar independence for the standard Gaussian point law used by the CLT roadmap. -/
theorem indep_unitDir_radiusSq {d : ℕ} (hd : 0 < d) :
    IndepFun (@unitDir d) (@radiusSq d) (standardPointLaw d) := by
  let c := Real.sqrt (d : ℝ)
  have hc : 0 < c := by dsimp [c]; positivity
  let scale := fun g : Fin d → ℝ => c • g
  have hm : Measurable scale := by dsimp [scale]; fun_prop
  have hmap : (gaussianPoint d).map scale = standardPointLaw d := by
    rw [gaussianPoint_eq_map_smul, Measure.map_map hm (by fun_prop)]
    have h : scale ∘ (fun x : Fin d → ℝ => (Real.sqrt d)⁻¹ • x) = id := by
      funext x
      simp [scale, ← smul_assoc, smul_eq_mul, c, hc.ne']
    rw [h, Measure.map_id]
    rfl
  have hI := (indepFun_unitDir_sqNorm hd).comp (φ := id) (ψ := fun x : ℝ => c ^ 2 * x)
    measurable_id (by fun_prop)
  have hdir (g : Fin d → ℝ) : unitDir (scale g) = unitDir g := unitDir_pos_smul _ hc
  have hrad (g : Fin d → ℝ) : radiusSq (scale g) = c ^ 2 * (g ⬝ᵥ g) := by
    simp only [radiusSq_eq_dot, scale, smul_dotProduct, dotProduct_smul, smul_eq_mul, sq, mul_assoc]
  have hR : Measurable (@radiusSq d) := by unfold radiusSq; fun_prop
  rw [← hmap, indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  rw [Measure.map_apply hm ((measurable_unitDir hs).inter (hR ht)),
    Measure.map_apply hm (measurable_unitDir hs), Measure.map_apply hm (hR ht)]
  simpa only [Set.preimage_inter, ← Set.preimage_comp, Function.comp_def, hdir, hrad, id_eq] using
    hI.measure_inter_preimage_eq_mul s t hs ht

/-- The radius and direction reconstruct the original vector even at zero. -/
lemma sqrt_radiusSq_smul_unitDir {d : ℕ} (g : Fin d → ℝ) :
    Real.sqrt (radiusSq g) • unitDir g = g := by
  rw [radiusSq_eq_dot]
  by_cases h : g = 0
  · simp [h, unitDir]
  · have hp : 0 < g ⬝ᵥ g := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
      (fun he => h (dotProduct_self_eq_zero.mp he.symm))
    rw [unitDir, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hp).ne', one_smul]

/-- Combine the direction of the first vector and the radius of the second. -/
theorem resamplePoint_measurePreserving {d : ℕ} (hd : 0 < d) :
    MeasurePreserving (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
      Real.sqrt (radiusSq p.2) • unitDir p.1)
      ((standardPointLaw d).prod (standardPointLaw d)) (standardPointLaw d) := by
  let μ := standardPointLaw d
  let join := fun p : (Fin d → ℝ) × ℝ => Real.sqrt p.2 • p.1
  have hjoin : Measurable join := by dsimp [join]; fun_prop
  have hR : Measurable (@radiusSq d) := by unfold radiusSq; fun_prop
  have hF : Measurable (Prod.map (@unitDir d) (@radiusSq d)) :=
    measurable_unitDir.prodMap hR
  refine ⟨hjoin.comp hF, ?_⟩
  change (μ.prod μ).map (join ∘ Prod.map (@unitDir d) (@radiusSq d)) = μ
  rw [← Measure.map_map hjoin hF, ← Measure.map_prod_map μ μ measurable_unitDir hR,
    ← (indep_unitDir_radiusSq hd).map_prod_eq_prod_map_map measurable_unitDir.aemeasurable hR.aemeasurable,
    Measure.map_map hjoin (measurable_unitDir.prodMk hR)]
  have hcomp : join ∘ (fun x : Fin d → ℝ => (unitDir x, radiusSq x)) = id :=
    funext sqrt_radiusSq_smul_unitDir
  rw [hcomp, Measure.map_id]

private theorem resample_keep_right {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) (ν : Measure β) (ρ : Measure γ)
    [SFinite μ] [SFinite ν] [SFinite ρ] {f : α × γ → α}
    (hf : MeasurePreserving f (μ.prod ρ) μ) :
    MeasurePreserving (fun p : (α × β) × γ => (f (p.1.1, p.2), p.1.2))
      ((μ.prod ν).prod ρ) (μ.prod ν) := by
  exact (hf.prod (.id ν)).comp
    (((measurePreserving_prodAssoc μ ρ ν).symm MeasurableEquiv.prodAssoc).comp
      (((MeasurePreserving.id μ).prod Measure.measurePreserving_swap).comp
        (measurePreserving_prodAssoc μ ν ρ)))

/-- Replace only the first vector of row `i`, using the independent test radius. -/
noncomputable def resampleRowRadius {d m : ℕ} (i : Fin m)
    (p : (Fin m → RowNoise d) × (Fin d → ℝ)) : Fin m → RowNoise d :=
  Function.update p.1 i (Real.sqrt (radiusSq p.2) • unitDir (p.1 i).1, (p.1 i).2)

/-- Independently resampling a single row radius preserves the whole noise law. -/
theorem measurePreserving_resampleRowRadius {d m : ℕ} (hd : 0 < d) (i : Fin m) :
    MeasurePreserving (resampleRowRadius i)
      ((noiseLaw d m).prod (standardPointLaw d)) (noiseLaw d m) := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ n =>
    let γ := standardPointLaw d
    let η := γ.prod (Measure.pi fun _ : Fin d => γ)
    let f (s : RowNoise d × (Fin d → ℝ)) :=
      (Real.sqrt (radiusSq s.2) • unitDir s.1.1, s.1.2)
    have hr : MeasurePreserving f ((rowNoiseLaw d).prod γ) (rowNoiseLaw d) :=
      resample_keep_right γ η γ (resamplePoint_measurePreserving hd)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => RowNoise d) i
    have he : MeasurePreserving e (noiseLaw d (n + 1)) ((rowNoiseLaw d).prod (noiseLaw d n)) :=
      measurePreserving_piFinSuccAbove (fun _ => rowNoiseLaw d) i
    have h := (he.symm e).comp ((resample_keep_right (rowNoiseLaw d) (noiseLaw d n) γ hr).comp
      (he.prod (MeasurePreserving.id γ)))
    convert h using 1
    funext z
    exact (Fin.insertNth_removeNth i _ _).symm

end EllipsoidFitting.CriticalCLT
