import roadmap.ellipsoid_clt_empirical_wishart
import roadmap.ellipsoid_clt_separator_heads

/-!
# A quantitative Stieltjes equation for signed Wishart samples
-/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Finset Matrix
namespace EllipsoidFitting.CriticalCLT.Spectral
namespace Green
open TighterWindow Separator
open private redraw_preserving from roadmap.ellipsoid_clt_separator_heads
variable {d m : ℕ} {w : Fin m → ℝ} {s : Finset (Fin m)} {η t : ℝ}

theorem resample (d : ℕ) (i : Fin m) :
    MeasurePreserving (fun p => Function.update p.1 i p.2)
      ((pilotLawMeasure d m).prod (stdGaussianPi d)) (pilotLawMeasure d m) := by
  let H := univ.erase i
  let μ := pilotLawMeasure d m
  let f (p : (Fin m → Fin d → ℝ) × (Fin d → ℝ)) := Function.update p.1 i p.2
  have hf : Measurable f := by
    apply Measurable.of_eval
    intro j
    by_cases hj : j = i
    · simp only [f,hj,Function.update_self]; exact measurable_snd
    · simp only [f,Function.update_of_ne hj]; exact (measurable_pi_apply j).comp measurable_fst
  let g (p : (Fin m → Fin d → ℝ) × (Fin m → Fin d → ℝ)) := (p.1,p.2 i)
  have hg : MeasurePreserving g (μ.prod μ) (μ.prod (stdGaussianPi d)) :=
    (MeasurePreserving.id _).prod (measurePreserving_eval (fun _ => standardPointLaw d) i)
  refine ⟨hf,?_⟩
  change Measure.map f (μ.prod (stdGaussianPi d)) = μ
  rw [← hg.map_eq,Measure.map_map hf hg.measurable]
  have he : f ∘ g = fun p => redraw H p.1 p.2 := by
    funext p j
    by_cases hj : j = i <;> simp [Function.comp_apply,f,g,redraw,H,hj]
  rw [he]
  exact (redraw_preserving H (d:=d)).map_eq

private theorem l1_bound (h : Rates d η t) (hs : s.card = lastBlockSize d)
    (hsw : ∀ i ∉ s, w i = 0) (hw : ∑ i, w i^2 = 1) :
    ∑ i, |coeff d w i| ≤ log d ^ 500 := by
  have hd := h.hd
  have he : ∑ i ∈ s, w i^2 = 1 := by
    rw [← hw]
    exact sum_subset (subset_univ _) fun i _ hi => by simp [hsw i hi]
  have hu := sum_mul_le_sqrt_mul_sqrt s (fun _ => (1:ℝ)) (fun i => |w i|)
  simp only [one_mul,one_pow,sq_abs,sum_const,nsmul_eq_mul,mul_one,he,sqrt_one] at hu
  rw [← sum_subset (subset_univ s) (show ∀ i ∈ univ, i ∉ s → |coeff d w i| = 0 from
    fun i _ hi => by simp [coeff,hsw i hi])]
  simp only [coeff,abs_div,abs_of_nonneg (sqrt_nonneg _),← sum_div]
  rw [div_le_iff₀ (by positivity)]
  refine hu.trans (sqrt_le_iff.mpr ⟨by positivity,?_⟩)
  rw [mul_pow,sq_sqrt (by positivity),← pow_mul,mul_comm,hs]
  exact Nat.floor_le (by positivity)

private theorem sample_fixed (h : Rates d η t) (hm : m ≤ d^2)
    (ha : ∀ i, |√d*w i| ≤ 1/8) (hl : ∑ i, |coeff d w i| ≤ log d ^ 500)
    (z : ℂ) (hz : η ≤ z.im) :
    (pilotLawMeasure d m).real {v | ¬ Residual (sampleSpectrum w v) (bulk d w) η z} ≤
      100*d^2*exp (-t) := by
  let E (i) := {v : Fin m → Fin d → ℝ | error d η t <
    ‖quad (col (v i)) (resolve (minor w i v) z) - (resolve (minor w i v) z).trace‖}
  have he (i) : (pilotLawMeasure d m).real (E i) ≤ 4 * exp (-t) := by
    have hm : Measurable (minor (d:=d) w i) := by
      apply Continuous.measurable
      unfold minor W sampleMatrix
      fun_prop
    exact independent_quad hm (measurable_pi_apply i) (minor_sym _ _) (resample d i)
      (fun _ _ => minor_unchanged _ _ fun _ hj => Function.update_of_ne hj _ _)
      (fun _ _ => Function.update_self _ _ _) h.hd h.pos hz h.ht
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) ((measureReal_iUnion_fintype_le E).trans
    ((sum_le_sum (fun i _ => he i)).trans ?_))
  · intro v hv
    by_contra hn
    apply hv
    exact sample_residual h hz ha hl fun i => le_of_not_gt fun hi => hn (Set.mem_iUnion.mpr ⟨i,hi⟩)
  · rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    linarith only [show (m:ℝ) ≤ (d:ℝ)^2 by exact_mod_cast hm,Nat.cast_nonneg (α:=ℝ) m]

private theorem trace_sample (_hd : 0 < d) (w : Fin m → ℝ) (v : Fin m → Fin d → ℝ) :
    (∑ i, sampleSpectrum w v i) = ∑ i, coeff d w i *
      weightedChiSq (fun _ => (1:ℝ)) (v i) := by
  have h : (∑ i, sampleSpectrum w v i) = (W w v).trace := by
    unfold sampleSpectrum scaledEigen
    rw [← mul_sum,W,trace_smul,smul_eq_mul]
    exact congrArg (fun t => √2/√d*t) ((trace_specMat (sample_sym w 1 v) _).symm.trans
      (congrArg Matrix.trace (eq_specMat_eigenvalues _).symm))
  rw [h,W_eq,trace_sum]
  refine sum_congr rfl fun i _ => ?_
  simp [weightedChiSq,trace_vecMulVec,dotProduct,sq,sum_sub_distrib]

private theorem sample_trace_tail (h : Rates d η t) (hm : m ≤ d^2)
    (hl : ∑ i, |coeff d w i| ≤ log d ^ 500) :
    (pilotLawMeasure d m).real {v | η < |(∑ i, sampleSpectrum w v i)/d|} ≤ 1/(d:ℝ)^14 := by
  let f (_ : Fin d) := (1:ℝ)
  let E (i : Fin m) := {v : Fin m → Fin d → ℝ | 2*(√d/η)*√t + 2*(1/η)*t ≤ |weightedChiSq f (v i)|}
  have hd := h.hd
  have hη := h.pos
  have hu : 1 ≤ 1/η := (one_le_div hη).mpr h.small
  have he (i) : (pilotLawMeasure d m).real (E i) ≤ 2*exp (-t) := by
    have hf : ∑ j, f j ^2 ≤ (√d/η)^2 := by
      rw [div_pow,sq_sqrt (by positivity)]
      simp only [f,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
      exact le_div_self (by positivity) (by positivity) (pow_le_one₀ hη.le h.small)
    exact ((measurePreserving_eval (fun _ : Fin m => standardPointLaw d) i).measureReal_preimage
      (measurableSet_le measurable_const (measurable_weightedChiSq f).abs).nullMeasurableSet).le.trans
      (weightedChiSq_two_sided f (by positivity) (by positivity) hf (fun _ => by simpa [f] using hu)
        h.ht)
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) ((measureReal_iUnion_fintype_le E).trans
    ((sum_le_sum (fun i _ => he i)).trans (le_trans ?_ h.tiny)))
  · intro v hv
    by_contra hn
    change η < |(∑ i, sampleSpectrum w v i)/d| at hv
    apply not_le_of_gt hv
    rw [trace_sample hd,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) d)]
    have ht := h.ht
    have herr : 0 ≤ error d η t := by unfold error; positivity
    have hx (i) : |weightedChiSq f (v i)| ≤ error d η t := by
      have hi : |weightedChiSq f (v i)| < 2*(√d/η)*√t + 2*(1/η)*t :=
        lt_of_not_ge fun hi => hn (Set.mem_iUnion.mpr ⟨i,hi⟩)
      unfold error at *
      linarith only [hi,herr]
    have hb : error d η t / d ≤ budget d η t :=
      le_trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity))
        (by positivity)) (le_add_of_nonneg_right (by positivity))
    have hp : 0 ≤ log d := by linarith only [h.loglarge]
    have hb' := mul_le_mul_of_nonneg_left hb (show 0 ≤ log d ^ 500 by positivity)
    refine le_trans (div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
      (sum_le_sum (g:=fun i => |coeff d w i| * error d η t) (fun i _ => ?_))) (Nat.cast_nonneg d)) ?_
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hx i) (abs_nonneg _)
    · rw [← sum_mul,mul_div_assoc]
      refine (mul_le_mul_of_nonneg_right hl (by positivity)).trans (hb'.trans ?_)
      have hs := (div_le_iff₀ h.pos).mp h.step
      linarith only [hs,mul_le_mul_of_nonneg_right (pow_le_one₀ (n:=4) h.pos.le h.small) h.pos.le,h.pos]
  · rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc]
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by
      linarith only [Nat.cast_nonneg (α:=ℝ) d])))
    exact mul_le_mul_of_nonneg_right (by
      linarith only [show (m:ℝ) ≤ (d:ℝ)^2 by exact_mod_cast hm,Nat.cast_nonneg (α:=ℝ) m])
      (exp_pos _).le

theorem two_rates {D : ℝ} (hd : 1000 ≤ D) :
    1/D^14 + 1/D^14 ≤ 1/D^12 := by
  have hd' : 0 < D := by linarith
  field_simp
  nlinarith only [hd]

end Green

theorem sampleLaw : sampleLawEstimate := by
  intro k
  filter_upwards [Green.rates k] with d h
  intro m hm s hs w hsw hw ha
  have hl := Green.l1_bound h hs hsw hw
  exact (measureReal_union_le _ _).trans ((add_le_add
    (Green.mesh_tail h (Green.stable_bulk hw ha) (Green.sample_fixed h hm ha hl))
    (Green.sample_trace_tail h hm hl)).trans (Green.two_rates h.large))
end EllipsoidFitting.CriticalCLT.Spectral
