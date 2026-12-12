import roadmap.ellipsoid_clt_empirical_rotate
import roadmap.ellipsoid_clt_empirical_sample

/-!
# Error in the diagonal resolvent equation for a Gaussian matrix

Here the imaginary part bound in the Schur complement costs one inverse
spectral height. Truncation only concerns a single scalar entry.
-/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Finset Matrix
namespace EllipsoidFitting.CriticalCLT.Spectral.Green
open TighterWindow
variable {d : ℕ} {η t : ℝ} {z : ℂ} {A B : Mat d}

theorem Rates.final (h : Rates d η t) : budget d η t / η ≤ η^4/1000 := by
  refine le_trans (div_le_div_of_nonneg_right ?_ h.pos.le) h.step
  exact le_mul_of_one_le_left h.budget_nonneg (by
    linarith only [one_le_pow₀ (n:=500) h.loglarge])

private theorem schur_error (h : Rates d η t) {a u s v : ℂ}
    (ha : η ≤ (z-a-u).im)
    (he : (z-a-u)*v = 1) (hu : ‖u-s‖ ≤ (error d η t + 100*t/η)/d)
    (hb : ‖a‖ ≤ 100*t/√d) :
    ‖(z-s)*v-1‖ ≤ η^4/1000 := by
  have h1 : η ≤ ‖z-a-u‖ := ha.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
  have hv : η * ‖v‖ ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right h1 (norm_nonneg v)).trans_eq ?_
    rw [← norm_mul,he,norm_one]
  have h2 : ‖v‖ ≤ 1/η := (le_div_iff₀ h.pos).mpr ((mul_comm _ _).le.trans hv)
  rw [← he,← sub_mul,show z-s-(z-a-u) = (u-s)+a by ring,norm_mul]
  exact (mul_le_mul ((norm_add_le _ _).trans (add_le_add hu hb)) h2
    (norm_nonneg v) h.budget_nonneg).trans ((mul_one_div _ _).le.trans h.final)

private theorem off_error (h : Rates d η t) (hz : η ≤ z.im)
    {x : Fin d → ℝ} {i : Fin d} (hx : x i ^ 2 ≤ 10*t)
    (hQ : ‖quad (col x) (resolve B z) - (resolve B z).trace‖ ≤ error d η t)
    (hB : B.IsHermitian) (hb : ∀ j, B j i = 0)
    (hT : ‖(resolve A z).trace - (resolve B z).trace‖ ≤ 2/z.im) :
    ‖quad (col (off x i)) (resolve B z) - (resolve A z).trace/d‖ ≤
      (error d η t + 100*t/η)/d := by
  let D := resolve B z
  let R := resolve A z
  have hη := h.pos
  have h1 : η ≤ ‖z‖ := hz.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
  have h2 : ‖(x i:ℂ)^2*z⁻¹‖ ≤ 10*t/η := by
    rw [norm_mul,norm_pow,norm_inv,Complex.norm_real,Real.norm_eq_abs,sq_abs,← div_eq_mul_inv]
    exact div_le_div₀ (by linarith only [h.ht]) hx hη h1
  have h3 := hT.trans (div_le_div_of_nonneg_left (by norm_num) hη hz)
  rw [off_quad hB (hη.trans_le hz) hb,← sub_div,norm_div,Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg d)
  change ‖quad (col x) D - (x i:ℂ)^2*z⁻¹ - R.trace‖ ≤ _
  rw [show quad (col x) D - (x i:ℂ)^2*z⁻¹ - R.trace =
    (quad (col x) D - D.trace) - ((x i:ℂ)^2*z⁻¹ + (R.trace-D.trace)) by abel]
  refine (norm_sub_le _ _).trans (add_le_add hQ ((norm_add_le _ _).trans
      ((add_le_add h2 h3).trans ?_)))
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith only [h.tail]) hη.le

def diagError (z : ℂ) (i : Fin d) (g : MatE d) : ℝ :=
  let R := resolve (GOE.normalized g) z
  ‖(z-R.trace/d)*R i i - 1‖

private theorem rotated_error (h : Rates d η t) (hz : η ≤ z.im)
    (i : Fin d) (v : Fin d → Fin d → ℝ) (hx : v i i ^ 2 ≤ 10*t)
    (hQ : ‖quad (col (v i)) (resolve (cut i v) z) - (resolve (cut i v) z).trace‖ ≤ error d η t) :
    diagError z i (rotated i v) ≤ η^4/1000 := by
  have hz' := h.pos.trans_le hz
  let a := √2/√d * v i i
  have hA := normalized_sym (rotated i v)
  have hB := cut_sym i v
  have hh := schur hA hB hz' (cut_zero i v) (u := off (v i) i)
    (by simp [off]) a (rotated_cut i v)
  have ht := row_trace_distance hA hB hz' a (rotated_cut i v)
  refine schur_error h ?_ hh (off_error h hz hx hQ hB (cut_zero i v) ht) ?_
  · rw [Complex.sub_im,Complex.sub_im,Complex.ofReal_im]
    have hu := ward hB hz' (off (v i) i)
    linarith only [hz,hu,mul_nonneg (norm_nonneg (quad (col (off (v i) i))
      (resolve (cut i v) z * resolve (cut i v) z))) hz'.le]
  · rw [Complex.norm_real,Real.norm_eq_abs]
    unfold a
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ √2/√d),div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
    have hs : |v i i| ≤ 10*t := by
      apply le_of_sq_le_sq _ (by linarith only [h.ht])
      rw [sq_abs]
      exact hx.trans (le_self_pow₀ (by linarith only [h.tail]) (by decide))
    have hs' : √(2:ℝ) ≤ 2 := sqrt_le_iff.mpr (by norm_num)
    linarith only [mul_le_mul hs' hs (abs_nonneg _) (by norm_num),h.ht]

private theorem scalar_tail (h : Rates d η t) (i : Fin d) :
    (pilotLawMeasure d d).real {v | 10*t < v i i ^ 2} ≤ 2*exp (-t) := by
  let f : Fin d → ℝ := Pi.single i 1
  have hs : (∑ j, f j^2) ≤ 1^2 := by simp [f,Pi.single_apply]
  have hu (j) : |f j| ≤ 1 := by by_cases h : j=i <;> simp [h,f]
  have he := weightedChiSq_two_sided f (by norm_num) (by norm_num) hs hu h.ht
  have hm := measurePreserving_eval (fun _ : Fin d => standardPointLaw d) i
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    ((hm.measureReal_preimage (measurableSet_le measurable_const
      (measurable_weightedChiSq f).abs).nullMeasurableSet).le.trans he)
  intro v hv
  change 10*t < v i i ^2 at hv
  change 2*1*√t + 2*1*t ≤ |weightedChiSq f (v i)|
  refine le_trans ?_ (le_abs_self _)
  simp [weightedChiSq,f,Pi.single_apply]
  have hx : √t ≤ t := sqrt_le_iff.mpr ⟨h.ht,le_self_pow₀ h.tail (by decide)⟩
  linarith only [hx,hv,h.tail]

theorem diag_tail (h : Rates d η t) (hz : η ≤ z.im) (i : Fin d) :
    (stdGaussian (MatE d)).real {g | η^4/1000 < diagError z i g} ≤ 6*exp (-t) := by
  have hm : Measurable (diagError z i) := by
    have hc : Continuous (fun R : CMat d => ‖(z-R.trace/d)*R i i - 1‖) := by
      have hh : Continuous (fun R : CMat d => R.trace) := continuous_id.matrix_trace
      fun_prop
    have ha : Continuous (GOE.normalized (d:=d)) := by
      have hh := continuous_toMat (d:=d)
      unfold GOE.normalized symPart
      fun_prop
    exact hc.measurable.comp ((resolve_meas _ _).comp ha.measurable)
  rw [← (rotated_law i).measureReal_preimage (measurableSet_lt measurable_const hm).nullMeasurableSet]
  have hq := independent_quad (cut_meas i) (measurable_pi_apply i) (cut_sym i) (resample d i)
    (cut_unchanged i) (fun _ _ => Function.update_self _ _ _) h.hd h.pos hz h.ht
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
    ((add_le_add (scalar_tail h i) hq).trans_eq (by ring)))
  intro v hv
  by_contra hn
  exact (rotated_error h hz i v (le_of_not_gt fun h => hn (.inl h))
    (le_of_not_gt fun h => hn (.inr h))).not_gt hv
end EllipsoidFitting.CriticalCLT.Spectral.Green
