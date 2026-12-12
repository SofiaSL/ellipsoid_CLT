import roadmap.ellipsoid_clt_spectral_trace
import roadmap.ellipsoid_clt_residual_sample

/-!
# Removing the trace shift in the sample law

Independence gives the exact variance of the weighted radial residual.
The sole systematic correction is proportional to the sum of the weights.
-/
noncomputable section
open Matrix MeasureTheory ProbabilityTheory Real Finset
namespace EllipsoidFitting.CriticalCLT.Spectral
open TighterWindow SupportAlignment Graph.GaussianQuadratic
variable {d m : ℕ}

private lemma radial_mean (d : ℕ) :
    ∫ g, residual 1 g ∂standardPointLaw d = 0 := by
  simp_rw [SupportAlignment.residual]
  erw [integral_div,(quadForm_centered_moments (S:=(1 : Mat d)) isHermitian_one).1,zero_div]

private lemma radial_second (d : ℕ) :
    ∫ g, residual 1 g ^ 2 ∂standardPointLaw d = (d:ℝ) := by
  simp_rw [SupportAlignment.residual,div_pow]
  erw [integral_div,(quadForm_centered_moments (S:=(1 : Mat d)) isHermitian_one).2,
    sq_sqrt (by norm_num)]
  simp [Matrix.one_apply,ite_pow]

private lemma eval_expectation {f : (Fin d → ℝ) → ℝ} (hf : Integrable f (standardPointLaw d))
    (i : Fin m) :
    (∫ v, f (v i) ∂pilotLawMeasure d m) = ∫ g, f g ∂standardPointLaw d := by
  have hp := measurePreserving_eval (fun _ : Fin m => standardPointLaw d) i
  rw [← hp.map_eq] at hf ⊢
  exact (integral_map hp.measurable.aemeasurable hf.aestronglyMeasurable).symm

def radialSum (w : Fin m → ℝ) (v : Fin m → Fin d → ℝ) :=
  ∑ i, w i * residual 1 (v i)

theorem radial_moment (d : ℕ) {w : Fin m → ℝ} (hw : ∑ i, w i^2 = 1) :
    MemLp (radialSum w) 2 (pilotLawMeasure d m) ∧
    (∫ v, radialSum w v ^ 2 ∂pilotLawMeasure d m) = (d:ℝ) := by
  let μ := pilotLawMeasure d m
  let X := fun (i : Fin m) (v : Fin m → Fin d → ℝ) => w i * residual 1 (v i)
  have hm := residual_meas (1 : Mat d)
  have hi := residual_int (1 : Mat d) 2
  have hl := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hi
  have hx (i : Fin m) : MemLp (X i) 2 μ :=
    (hl.comp_measurePreserving (measurePreserving_eval (fun _ : Fin m => standardPointLaw d)
      i)).const_mul (w i)
  have hind : iIndepFun X μ := iIndepFun_pi (μ := fun _ : Fin m => standardPointLaw d)
    (X := fun i g => w i * residual 1 g) (fun i => (hm.const_mul _).aemeasurable)
  have h0 (i : Fin m) : ∫ v, X i v ∂μ = 0 := by
    unfold X μ
    rw [integral_const_mul,eval_expectation (hl.integrable (by norm_num)),radial_mean,mul_zero]
  have hs : MemLp (∑ i, X i) 2 μ := memLp_finsetSum' _ (fun i _ => hx i)
  have hmean : (∫ v, (∑ i, X i) v ∂μ) = 0 := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ (fun i _ => (hx i).integrable (by norm_num))]
    exact sum_eq_zero (fun i _ => h0 i)
  have hv (i : Fin m) : variance (X i) μ = w i^2 * d := by
    rw [variance_eq_integral (hx i).aemeasurable,h0]
    simp only [sub_zero,X,mul_pow]
    rw [integral_const_mul,eval_expectation hi,radial_second]
  have he : variance (∑ i, X i) μ = (d:ℝ) := by
    rw [IndepFun.variance_sum (fun i _ => hx i) (fun _ _ _ _ hij => hind.indepFun hij)]
    simp_rw [hv]
    rw [← sum_mul,hw,one_mul]
  rw [variance_eq_integral hs.aemeasurable,hmean] at he
  have eq : radialSum (d:=d) w = ∑ i, X i := by funext v; simp only [Finset.sum_apply,X,radialSum]
  rw [eq]
  exact ⟨hs,by simpa only [sub_zero] using he⟩

theorem radial_abs (d : ℕ) {w : Fin m → ℝ} (hw : ∑ i, w i^2 = 1) :
    Integrable (fun v => |radialSum w v|) (pilotLawMeasure d m) ∧
    (∫ v, |radialSum w v| ∂pilotLawMeasure d m) ≤ √d := by
  obtain ⟨hs,he⟩ := radial_moment d hw
  have h := variance_nonneg (fun v => |radialSum w v|) (pilotLawMeasure d m)
  erw [variance_eq_sub hs.abs] at h
  simp only [Pi.pow_apply,Pi.abs_apply,sq_abs,he] at h
  exact ⟨hs.abs.integrable (by norm_num),Real.le_sqrt_of_sq_le (sub_nonneg.mp h)⟩

theorem trace_sample (w : Fin m → ℝ) (b : ℝ) (v : Fin m → Fin d → ℝ) :
    (sampleMatrix w b v).trace = radialSum w v + (∑ i, w i) * ((1-b)*d/√2) := by
  rw [sampleMatrix,trace_sum,radialSum,sum_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [trace_smul,trace_sub,trace_smul,trace_one,Fintype.card_fin,
    trace_vecMulVec,SupportAlignment.residual,one_mulVec,trace_one,Fintype.card_fin,
    smul_eq_mul,smul_eq_mul]
  ring

theorem cost_sample (hd : 0 < d) {w : Fin m → ℝ} (hw : ∑ i, w i^2 = 1) (b : ℝ) :
    Integrable (fun v => cost (sampleMatrix w b v)) (pilotLawMeasure d m) ∧
    (∫ v, cost (sampleMatrix w b v) ∂pilotLawMeasure d m) ≤
      1 + |(∑ i, w i) * ((1-b)*d/√2)| / √d := by
  let a := (∑ i, w i) * ((1-b)*d/√2)
  obtain ⟨hr,hr'⟩ := radial_abs d hw
  have hi : Integrable (fun v => (|radialSum w v|+|a|) / √d) (pilotLawMeasure d m) :=
    (hr.add (integrable_const _)).div_const _
  have hh (v : Fin m → Fin d → ℝ) : cost (sampleMatrix w b v) ≤
      (|radialSum w v|+|a|) / √d := by
    rw [cost,trace_sample]
    exact div_le_div_of_nonneg_right (abs_add_le _ _) (sqrt_nonneg _)
  have hc : Continuous (fun v : Fin m → Fin d → ℝ => cost (sampleMatrix w b v)) := by
    unfold cost sampleMatrix; fun_prop
  have h : Integrable (fun v => cost (sampleMatrix w b v)) (pilotLawMeasure d m) :=
    hi.mono' hc.aestronglyMeasurable (ae_of_all _ fun v => by
      rw [Real.norm_of_nonneg (by unfold cost; positivity)]; exact hh v)
  refine ⟨h,(integral_mono h hi hh).trans ?_⟩
  rw [integral_div,integral_add hr (integrable_const _),integral_const,probReal_univ,one_smul,add_div]
  exact add_le_add ((div_le_one (by positivity)).mpr hr') le_rfl

end EllipsoidFitting.CriticalCLT.Spectral
