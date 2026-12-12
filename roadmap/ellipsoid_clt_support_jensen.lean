import roadmap.ellipsoid_clt_support_bins

/-!
# Symmetric averaging for the expectation at an arbitrary fixed offset
-/
noncomputable section
open Matrix MeasureTheory ProbabilityTheory Real Finset
namespace EllipsoidFitting.CriticalCLT.Spectral
open TighterWindow
open private block_majorant from roadmap.ellipsoid_clt_spectral_moment
open private BlockSampling.perm_preserving from roadmap.ellipsoid_clt_sampling
variable {d m : ℕ}

theorem sample_norm (w : Fin m → ℝ) (c : ℝ) (v : Fin m → Fin d → ℝ) :
    ‖ofMat (sampleMatrix w c v)‖ ≤ ∑ i, |w i / √2| * (radiusSq (v i) + ‖ofMat (c • (1 : Mat d))‖) := by
  apply (norm_total (fun i => (w i / √2) • (vecMulVec (v i) (v i) - c • (1 : Mat d)))).trans
  refine sum_le_sum fun i _ => ?_
  rw [norm_scalar]
  exact mul_le_mul_of_nonneg_left ((norm_sub (vecMulVec (v i) (v i)) (c • (1 : Mat d))).trans
    (add_le_add (rank_norm (v i)).le le_rfl)) (abs_nonneg _)

theorem offset_integrable {T : Set (MatE d)} (hT : ∀ B ∈ T, ‖B‖ ≤ 1) (hz : 0 ∈ T)
    (w : Fin m → ℝ) (c : ℝ) (X : Mat d) :
    Integrable (fun v => support T (X + sampleMatrix w c v)) (pilotLawMeasure d m) := by
  have hi := (integrable_const ‖ofMat X‖).add (block_majorant w c d)
  have hc : Continuous (fun v => support T (X + sampleMatrix w c v)) := by
    apply (support_continuous hT hz).comp
    unfold sampleMatrix
    fun_prop
  refine hi.mono' hc.aestronglyMeasurable (ae_of_all _ fun v => ?_)
  rw [Real.norm_of_nonneg (support_bounds hT hz _).1]
  exact (support_bounds hT hz _).2.trans
    ((norm_add X _).trans (add_le_add le_rfl (sample_norm w c v)))

theorem sample_reindex (w : Fin m → ℝ) (c : ℝ) (v : Fin m → Fin d → ℝ) (σ : Equiv.Perm (Fin m)) :
    sampleMatrix (w ∘ σ) c v = sampleMatrix w c (v ∘ σ.symm) := by
  unfold sampleMatrix
  conv_rhs => rw [← Equiv.sum_comp σ]
  simp only [Function.comp_apply,Equiv.symm_apply_apply]

theorem offset_reindex {T : Set (MatE d)} (hT : ∀ B ∈ T, ‖B‖ ≤ 1) (hz : 0 ∈ T)
    (w : Fin m → ℝ) (c : ℝ) (X : Mat d) (σ : Equiv.Perm (Fin m)) :
    (∫ v, support T (X + sampleMatrix (w ∘ σ) c v) ∂pilotLawMeasure d m) =
      ∫ v, support T (X + sampleMatrix w c v) ∂pilotLawMeasure d m := by
  have hp := BlockSampling.perm_preserving d σ.symm
  have hi := offset_integrable hT hz w c X
  have hi' := hi.aestronglyMeasurable
  rw [← hp.map_eq] at hi'
  simp_rw [sample_reindex]
  exact (integral_map hp.measurable.aemeasurable hi').symm.trans (by rw [hp.map_eq])

theorem sample_linear (w y : Fin m → ℝ) (c a b : ℝ) (v : Fin m → Fin d → ℝ) :
    sampleMatrix (a • w + b • y) c v = a • sampleMatrix w c v + b • sampleMatrix y c v := by
  unfold sampleMatrix
  rw [Finset.smul_sum,Finset.smul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,add_div,
    mul_div_assoc,mul_div_assoc,add_smul,mul_smul,mul_smul]

theorem offset_convex {T : Set (MatE d)} (hT : ∀ B ∈ T, ‖B‖ ≤ 1) (hz : 0 ∈ T)
    (c : ℝ) (X : Mat d) : ConvexOn ℝ Set.univ
    (fun w : Fin m → ℝ => ∫ v, support T (X + sampleMatrix w c v) ∂pilotLawMeasure d m) := by
  refine ⟨convex_univ,fun w _ y _ a b ha hb hab => ?_⟩
  rw [smul_eq_mul,smul_eq_mul,← integral_const_mul,← integral_const_mul,
    ← integral_add ((offset_integrable hT hz w c X).const_mul a)
      ((offset_integrable hT hz y c X).const_mul b)]
  apply integral_mono (offset_integrable hT hz _ _ _)
    (((offset_integrable hT hz w c X).const_mul a).add ((offset_integrable hT hz y c X).const_mul b))
  intro v
  have he : X + sampleMatrix (a • w + b • y) c v =
      a • (X + sampleMatrix w c v) + b • (X + sampleMatrix y c v) := by
    rw [sample_linear,smul_add,smul_add,add_add_add_comm,← add_smul,hab,one_smul]
  simp only [Pi.add_apply,he]
  exact (support_convex hT hz).2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

theorem binMean_le {b w : Fin m → ℝ} {T : Set (MatE d)} (hT : ∀ B ∈ T, ‖B‖ ≤ 1) (hz : 0 ∈ T)
    (c : ℝ) (X : Mat d) :
    (∫ v, support T (X + sampleMatrix (binMean b w) c v) ∂pilotLawMeasure d m) ≤
      ∫ v, support T (X + sampleMatrix w c v) ∂pilotLawMeasure d m :=
  binMean_jensen (offset_convex hT hz c X) b w (fun σ _ => (offset_reindex hT hz w c X σ).le)
end EllipsoidFitting.CriticalCLT.Spectral
