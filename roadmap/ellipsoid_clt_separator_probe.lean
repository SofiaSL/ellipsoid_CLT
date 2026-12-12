import roadmap.ellipsoid_clt_separator_primal
import tighter.quadratic_form_matrix

/-!
# Probability of successful sparse corrections

For a fixed good matrix probe, a quadratic-form tail estimate suffices
simultaneously for the full cloud. Fubini and Markov then control the
conditional probability of failure over the matrix probe.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Real Matrix
open scoped Topology ENNReal
namespace EllipsoidFitting.CriticalCLT.Separator
open TighterWindow
open private initial_probe_small from roadmap.ellipsoid_clt_initial_uncap
open private qf_trace from roadmap.ellipsoid_clt_separator_correction

variable {d m : ℕ}

private theorem measurable_good (d : ℕ) : MeasurableSet {g : MatE d | GoodProbe g} :=
  (isClosed_opBound _).measurableSet.inter
    (measurableSet_le measurable_const continuous_coneSup.measurable)

theorem measurable_probe (d m : ℕ) (t B : ℝ) :
    MeasurableSet {p : (Fin m → Fin d → ℝ) × MatE d | ¬ ProbeSuccess p.1 t B p.2} := by
  have ht : Measurable (trial (d:=d) t) := by
    have hu : Measurable (@unitProbe d) :=
      continuous_coneSup.measurable.inv.smul (goePositive_lipschitz d).continuous.measurable
    exact (continuous_toMat.measurable.comp hu).add_const _
  change MeasurableSet {p : (Fin m → Fin d → ℝ) × MatE d | ProbeSuccess p.1 t B p.2}ᶜ
  apply MeasurableSet.compl
  unfold ProbeSuccess
  rw [Set.ofPred_and]
  refine ((measurable_good d).preimage measurable_snd).inter ?_
  simp only [Set.ofPred_forall]
  refine MeasurableSet.iInter fun i => measurableSet_le ?_ measurable_const
  simp only [dotProduct,mulVec,trace,diag_apply]
  fun_prop

private theorem good_probe_tail (hd : 50 ≤ d) :
    (stdGaussian (MatE d)).real {g | ¬ GoodProbe g} ≤ 8 * exp (-(d / 12500 : ℝ)) := by
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans
    ((add_le_add (initial_probe_op_tail d) (initial_probe_small hd)).trans ?_))
  · exact fun g hg => or_iff_not_imp_left.mpr fun hop =>
      lt_of_not_ge fun hl => hg ⟨not_not.mp hop,hl⟩
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)

private lemma shifted_probe_tail (hd : 0 < d) (hp : 1 ≤ log d) {X : Mat d}
    (hX : QFBound X 2) (hf : frobInner X X ≤ 2^2) :
    standardPointLaw d {u | 100 * log d <
      |u ⬝ᵥ (X *ᵥ u) - (1-4/(d:ℝ)) * X.trace|} ≤ ENNReal.ofReal (2/(d:ℝ)^8) := by
  have hD : (0:ℝ) < d := by positivity
  have h8 : 1 ≤ 8 * log d := by linarith
  have hs : 0 ≤ 8 * log d := by linarith
  have ht := stdGaussianPoint_quadForm_two_sided X hX (by norm_num) hs
  refine le_trans (measure_mono ?_) (ht.trans (ENNReal.ofReal_le_ofReal ?_))
  · intro u hu
    change 100 * log d < |u ⬝ᵥ (X *ᵥ u) - (1-4/(d:ℝ)) * X.trace| at hu
    have hshift : |(4/(d:ℝ))*X.trace| ≤ 8 := by
      rw [abs_mul,abs_of_pos (by positivity : 0 < 4/(d:ℝ))]
      exact (mul_le_mul_of_nonneg_left (qf_trace hX) (by positivity : 0 ≤ 4/(d:ℝ))).trans_eq
        (by field_simp; ring)
    have he := abs_add_le (u ⬝ᵥ (X *ᵥ u) - X.trace) ((4/(d:ℝ))*X.trace)
    rw [show u ⬝ᵥ (X *ᵥ u) - X.trace + 4/(d:ℝ)*X.trace =
       u ⬝ᵥ (X *ᵥ u) - (1-4/(d:ℝ))*X.trace by ring] at he
    have hf' := Real.sqrt_le_iff.mpr ⟨(by norm_num : (0:ℝ) ≤ 2),hf⟩
    have hs' := Real.sqrt_le_iff.mpr ⟨hs,le_self_pow₀ h8 (by decide : (2:ℕ) ≠ 0)⟩
    have hm := mul_le_mul (mul_le_mul_of_nonneg_left hf' (by norm_num : (0:ℝ) ≤ 2))
      hs' (by positivity) (by norm_num)
    change 2 * √(frobInner X X)*√(8*log d) + 2*2*(8*log d) < |u ⬝ᵥ (X *ᵥ u) - X.trace|
    linarith only [he,hshift,hu,hp,hm]
  · rw [exp_neg, show 8 * log d = (↑(8:ℕ):ℝ) * log d by norm_num,
      exp_nat_mul, exp_log hD, div_eq_mul_inv]

private theorem probe_given_good (hd : 0 < d) (hp : 1 ≤ log d) {t : ℝ}
    (ht : 0 < t) (ht' : t * √d ≤ 1/2) {g : MatE d} (hg : GoodProbe g) :
    (pilotLawMeasure d m).real {v | ¬ ProbeSuccess v t (100*log d) g} ≤
      (m:ℝ) * (2/(d:ℝ)^8) := by
  let X := trial t g
  let A := {u : Fin d → ℝ | 100 * log d < |u ⬝ᵥ (X *ᵥ u) - (1-4/(d:ℝ))*X.trace|}
  have hA : MeasurableSet A := by
    apply measurableSet_lt measurable_const
    simp only [dotProduct,mulVec]; fun_prop
  have hsub : {v : Fin m → Fin d → ℝ | ¬ ProbeSuccess v t (100*log d) g} ⊆
      ⋃ i, (fun v : Fin m → Fin d → ℝ => v i) ⁻¹' A := by
    intro v hv
    obtain ⟨i,hi⟩ := not_forall.mp (show ¬ ∀ i, |v i ⬝ᵥ (X *ᵥ v i) -
      (1-4/(d:ℝ)) * X.trace| ≤ 100*log d from fun h => hv ⟨hg,h⟩)
    exact Set.mem_iUnion.mpr ⟨i,not_le.mp hi⟩
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  have he (i : Fin m) : pilotLawMeasure d m ((fun v => v i) ⁻¹' A) = standardPointLaw d A :=
    (measurePreserving_eval (fun _ : Fin m => standardPointLaw d) i).measure_preimage
      hA.nullMeasurableSet
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  obtain ⟨hX,hf⟩ := hg.trial_bound hd ht ht'
  refine (mul_le_mul_right (shifted_probe_tail hd hp hX hf) (m:ℝ≥0∞)).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast]

private lemma conditional_markov {V G : Type*} [MeasurableSpace V] [MeasurableSpace G]
    (μ : Measure V) (ν : Measure G) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {E : Set (V × G)} (hE : MeasurableSet E) {A : Set G} (hA : MeasurableSet A)
    {p : ℝ} (hp : 0 ≤ p) (h : ∀ g ∈ A, μ.real ((fun v => (v,g)) ⁻¹' E) ≤ p) (b : ℝ) :
    b * μ.real {v | b ≤ ν.real (Prod.mk v ⁻¹' E)} ≤ ν.real Aᶜ + p := by
  have hi : Integrable (fun v => ν.real (Prod.mk v ⁻¹' E)) μ := Integrable.of_bound
    (measurable_measure_prodMk_left hE).ennreal_toReal.aestronglyMeasurable 1
    (.of_forall fun _ => by rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  refine (mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ => measureReal_nonneg) hi b).trans ?_
  have he : (∫ v, ν.real (Prod.mk v ⁻¹' E) ∂μ) = (μ.prod ν).real E := by
    rw [measureReal_def, Measure.prod_apply hE, ← integral_toReal
      (measurable_measure_prodMk_left hE).aemeasurable (ae_of_all _ fun _ => measure_lt_top _ _)]
    rfl
  rw [he,measureReal_def,Measure.prod_apply_symm hE,← integral_toReal
    (measurable_measure_prodMk_right hE).aemeasurable (ae_of_all _ fun _ => measure_lt_top _ _)]
  have h1 := (integrable_const (μ:=ν) (1:ℝ)).indicator hA.compl
  refine (integral_mono_of_nonneg (.of_forall fun _ => ENNReal.toReal_nonneg)
    (h1.add (integrable_const p)) ?_).trans_eq ?_
  · filter_upwards with g
    change μ.real _ ≤ Aᶜ.indicator (fun _ => (1:ℝ)) g + p
    by_cases hg : g ∈ A
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hg),zero_add]
      exact h g hg
    · rw [Set.indicator_of_mem (Set.mem_compl hg)]
      exact measureReal_le_one.trans (le_add_of_nonneg_right hp)
  · simp only [Pi.add_apply]
    rw [integral_add h1 (integrable_const p),integral_indicator_const _ hA.compl,
      smul_eq_mul,mul_one,integral_const,probReal_univ,one_smul]

theorem measurable_bad_probe (v : Fin m → Fin d → ℝ) (t B : ℝ) :
    MeasurableSet {g : MatE d | ¬ ProbeSuccess v t B g} := by
  change MeasurableSet ((Prod.mk v) ⁻¹' {p : (Fin m → Fin d → ℝ) × MatE d | ¬ ProbeSuccess p.1 t B p.2})
  exact (measurable_probe d m t B).preimage (by fun_prop)

private lemma failure_scalar {D M x : ℝ} (hD : 1 ≤ D) (hM : M ≤ D^2)
    (hx : 1/D^2*x ≤ 8*(D^8)⁻¹ + M*(2/D^8)) : x ≤ 10/D^4 := by
  have hd : 0 < D := by linarith
  refine le_of_mul_le_mul_left (hx.trans ?_) (by positivity)
  have hu : 1 ≤ D^2 := one_le_pow₀ hD
  field_simp
  linarith only [hu,hM]

/-- The failure probability over probes is less than d⁻², except on a set of
samples of probability at most 10d⁻⁴. -/
theorem probe_failure_bound (hd : 50 ≤ d) (hp : 1 ≤ log d)
    (hlog : 100000 * log d ≤ d) (hm : (m:ℝ) ≤ (d:ℝ)^2)
    {t : ℝ} (ht : 0 < t) (ht' : t * √d ≤ 1/2) :
    (pilotLawMeasure d m).real {v | 1/(d:ℝ)^2 ≤ (stdGaussian (MatE d)).real
      {g | ¬ ProbeSuccess v t (100 * log d) g}} ≤ 10/(d:ℝ)^4 := by
  have hd' : 0 < d := by omega
  have hD : (0:ℝ) < d := by positivity
  have h := conditional_markov (pilotLawMeasure d m) (stdGaussian (MatE d))
    (measurable_probe d m t (100 * log d)) (measurable_good d)
    (show 0 ≤ (m:ℝ)*(2/(d:ℝ)^8) by positivity)
    (fun _ hg => probe_given_good hd' hp ht ht' hg) (1/(d:ℝ)^2)
  have he : exp (-(d / 12500 : ℝ)) ≤ ((d:ℝ)^8)⁻¹ := by
    refine (exp_le_exp.mpr (show -(d / 12500 : ℝ) ≤ -(8 * log d) by linarith only [hlog])).trans_eq ?_
    rw [exp_neg, show 8 * log d = (↑(8:ℕ):ℝ) * log d by norm_num,
      exp_nat_mul, exp_log hD]
  exact failure_scalar (by exact_mod_cast hd') hm (h.trans (add_le_add
    ((good_probe_tail hd).trans (mul_le_mul_of_nonneg_left he (by norm_num))) le_rfl))

theorem eventually_probe_parameters :
    ∀ᶠ d : ℕ in atTop, 50 ≤ d ∧ 100 ≤ log d ∧ 100000 * log d ≤ d ∧
      100 * log d ^ 2500 ≤ d ∧ 1/(√d * log d ^ 2600) * √d ≤ 1/2 := by
  filter_upwards [eventually_ge_atTop 50,
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 100,
    eventually_log_gap 100000 1 0,eventually_log_gap 100 2500 0] with d hd hp h1 h2
  change 100 ≤ log d at hp
  have hD : (1:ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hD' : (0:ℝ) < d := by linarith
  have hs : √d ≤ d := Real.sqrt_le_iff.mpr ⟨hD'.le,le_self_pow₀ hD (by decide)⟩
  have hl : 0 < log d := by linarith only [hp]
  rw [pow_zero,div_one,pow_one,div_le_iff₀ (by positivity),one_mul] at h1
  rw [pow_zero,div_one,div_le_iff₀ (by positivity),one_mul] at h2
  refine ⟨hd,hp,h1.trans hs,h2.trans hs,?_⟩
  field_simp
  exact (le_trans (by norm_num) hp).trans
    (le_self_pow₀ (le_trans (by norm_num) hp) (by decide))

theorem probe_failure_high_probability {n : ℕ → ℕ} {α : ℝ} (hn : CriticalScale n α) :
    Tendsto (fun d => (pilotLawMeasure d (n d)).real {v | 1/(d:ℝ)^2 ≤
      (stdGaussian (MatE d)).real {g | ¬ ProbeSuccess v
        (1/(√d * log d ^ 2600)) (100 * log d) g}}) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x := (10:ℝ))).div_atTop
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_pow₀ (by decide : (4:ℕ) ≠ 0))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [eventually_probe_parameters,eventually_size hn] with d hd hm
  have hd' := hd.1
  have hp : 0 < log d := by linarith only [hd.2.1]
  exact probe_failure_bound hd' (by linarith only [hd.2.1]) hd.2.2.1
    (by nlinarith only [hm,sq_nonneg (d:ℝ)]) (by positivity) hd.2.2.2.2

end EllipsoidFitting.CriticalCLT.Separator
