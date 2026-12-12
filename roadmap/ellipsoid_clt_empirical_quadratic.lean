import roadmap.ellipsoid_clt_empirical_rank
import tighter.quadratic_form_matrix

/-!
# The Gaussian quadratic form of an independent minor

Diagonalization is only applied after fixing the minor, so no measurable
choice of eigenbasis is required.
-/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Finset Matrix
namespace EllipsoidFitting.CriticalCLT.Spectral.Green
open TighterWindow
variable {d : ℕ} {A : Mat d} {z : ℂ} {t η : ℝ}

private theorem rotated_chi (hd : 0 < d) (hA : A.IsHermitian) (hη : 0 < η)
    (ht : 0 ≤ t) {f : Fin d → ℝ} (hf : ∀ i, |f i| ≤ 1/η) :
    (stdGaussianPi d).real {x | 2 * (√d/η) * √t + 2*(1/η)*t ≤
      |weightedChiSq f ((eigU hA)ᵀ *ᵥ x)|} ≤ 2 * exp (-t) := by
  have h : MeasurePreserving (fun x => (eigU hA)ᵀ *ᵥ x) (stdGaussianPi d) (stdGaussianPi d) :=
    ⟨(Continuous.matrix_mulVec continuous_const continuous_id).measurable,
      stdGaussianPi_map_mulVec _ (by rw [transpose_transpose,eigU_mul_transpose])⟩
  have hf' : ∑ i, f i^2 ≤ (√d/η)^2 := by
    refine le_trans (sum_le_sum (fun i _ => sq_le_sq.mpr ((hf i).trans (le_abs_self _)))) ?_
    rw [Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,div_pow,div_pow,
      sq_sqrt (by positivity),one_pow,mul_one_div]
  exact (h.measureReal_preimage
    (measurableSet_le measurable_const (measurable_weightedChiSq f).abs).nullMeasurableSet).le.trans
      (weightedChiSq_two_sided f (by positivity) (by positivity) hf' hf ht)

def error (d : ℕ) (η t : ℝ) := 2 * (2 * (√d/η) * √t + 2*(1/η)*t)

theorem quadratic_tail (hd : 0 < d) (hA : A.IsHermitian) (hη : 0 < η)
    (hz : η ≤ z.im) (ht : 0 ≤ t) :
    (stdGaussianPi d).real {x | error d η t <
      ‖quad (col x) (resolve A z) - (resolve A z).trace‖} ≤ 4 * exp (-t) := by
  have hz' := hη.trans_le hz
  let f (i) : ℂ := (z - hA.eigenvalues i)⁻¹
  have hf (i) : ‖f i‖ ≤ 1/η := (kernel_norm hz' _).trans (one_div_le_one_div_of_le hη hz)
  have h₁ := rotated_chi hd hA hη ht fun i => (Complex.abs_re_le_norm _).trans (hf i)
  have h₂ := rotated_chi hd hA hη ht fun i => (Complex.abs_im_le_norm _).trans (hf i)
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) ((measureReal_union_le _ _).trans
    ((add_le_add h₁ h₂).trans_eq (by ring)))
  intro x h
  change error d η t < ‖quad (col x) (resolve A z) - (resolve A z).trace‖ at h
  have h' := h.trans_le (Complex.norm_le_abs_re_add_abs_im _)
  rw [resolve_spec hA hz',spec_quad,spec_trace] at h'
  simp only [← Complex.ofReal_pow,Complex.sub_re,Complex.sub_im,Complex.re_sum,Complex.im_sum,
    Complex.re_mul_ofReal,Complex.im_mul_ofReal,← sum_sub_distrib] at h'
  have he (g : Fin d → ℝ) (v : Fin d → ℝ) :
      (∑ i, (g i * v i ^ 2 - g i)) = weightedChiSq g v := by
    simp only [weightedChiSq,mul_sub,mul_one]
  rw [he,he] at h'
  unfold error at h'
  exact or_iff_not_imp_left.mpr fun hn => by
    simp only [Set.mem_ofPred_eq,f] at hn ⊢
    have hn' := lt_of_not_ge hn
    exact le_of_not_gt fun h₀ => by linarith only [hn',h₀,h']

private theorem continuous_quad (d : ℕ) :
    Continuous (fun p : CVec d × CMat d => quad p.1 p.2 - p.2.trace) := by
  have hq : Continuous (fun p : CVec d × CMat d => quad p.1 p.2) := by
    unfold quad dotProduct mulVec
    fun_prop
  exact hq.sub continuous_snd.matrix_trace

theorem quadratic_meas {Ω : Type*} [MeasurableSpace Ω] {M : Ω → Mat d} {X : Ω → Fin d → ℝ}
    (hM : Measurable M) (hX : Measurable X) (z : ℂ) :
    Measurable (fun v => quad (col (X v)) (resolve (M v) z) - (resolve (M v) z).trace) := by
  let F (p : CVec d × CMat d) := quad p.1 p.2 - p.2.trace
  let G (v : Ω) := (col (X v),resolve (M v) z)
  change Measurable (F ∘ G)
  apply Measurable.comp (show Measurable F from (continuous_quad d).measurable)
  apply Measurable.prodMk
  · exact (show Continuous (col (d:=d)) by unfold col; fun_prop).measurable.comp hX
  · exact (resolve_meas _ z).comp hM

theorem independent_quad {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : Ω → Mat d} {X : Ω → Fin d → ℝ}
    (hM : Measurable M) (hX : Measurable X) (hA : ∀ v, (M v).IsHermitian)
    {τ : Ω × (Fin d → ℝ) → Ω} (hτ : MeasurePreserving τ (μ.prod (stdGaussianPi d)) μ)
    (hm : ∀ v x, M (τ (v,x)) = M v) (hx : ∀ v x, X (τ (v,x)) = x)
    (hd : 0 < d) (hη : 0 < η) (hz : η ≤ z.im) (ht : 0 ≤ t) :
    μ.real {v | error d η t <
      ‖quad (col (X v)) (resolve (M v) z) - (resolve (M v) z).trace‖} ≤ 4 * exp (-t) := by
  have hs := measurableSet_lt (measurable_const (a:=error d η t)) (quadratic_meas hM hX z).norm
  have he := hs.preimage hτ.measurable
  rw [measureReal_def,← hτ.measure_preimage hs.nullMeasurableSet,Measure.prod_apply he,
    ← integral_toReal (measurable_measure_prodMk_left he).aemeasurable
      (ae_of_all _ fun _ => measure_lt_top _ _)]
  calc
    _ ≤ ∫ _ : Ω, 4 * exp (-t) ∂μ := by
      apply integral_mono_of_nonneg (ae_of_all _ fun _ => ENNReal.toReal_nonneg) (integrable_const _)
      filter_upwards with v
      refine le_trans (measureReal_mono (μ:=stdGaussianPi d) ?_ (measure_ne_top _ _))
        (quadratic_tail hd (hA v) hη hz ht)
      intro x h
      simpa only [Set.mem_preimage,Set.mem_ofPred_eq,hm,hx] using h
    _ = _ := by simp
end EllipsoidFitting.CriticalCLT.Spectral.Green
