import Ellipsoid.CLT.level_profile
import Ellipsoid.CLT.mixed_scalar
import Ellipsoid.CLT.row_inversion

/-!
# A single scalar mixed-trace test

Keep the difference of the two even polynomials inside both integrals.
The window is the same finite rectangle on which the transform expansion
holds. The Gaussian profile is integrated on the full line separately.
-/

noncomputable section
open Real Set MeasureTheory ProbabilityTheory Matrix
namespace EllipsoidFitting.CriticalCLT.Level
open TighterWindow
open RowVariation (line line_ne leading leading_norm)
open PilotWidth (probeRadius endpointMatrix cutoffTime)

variable {d : ℕ} (θ : ℝ)

def windowKernel (X G : Mat d) (T s u : ℝ) : ℂ :=
  leading s u * ((evenCorrection θ X G T (line u) - limitPoly θ s u) / d)

private theorem kernel_cont :
    Continuous (fun p : (Mat d × Mat d × ℝ × ℝ) × ℝ =>
      windowKernel θ p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2 / (line p.2)^2) := by
  have coe : Continuous (fun A : Mat d => Complex.ofRealHom.mapMatrix A) := by
    apply continuous_matrix
    intro i j
    change Continuous (fun A : Mat d => (A i j : ℂ))
    fun_prop
  have hl : Continuous line := by unfold RowVariation.line; fun_prop
  have ht : Continuous (@RowVariation.tau d) := by
    unfold RowVariation.tau Matrix.trace Matrix.diag
    fun_prop
  have hp : Continuous (fun p : RowVariation.CMat d × ℝ => angularP θ p.1 p.2) := by
    unfold angularP RowVariation.angularP linearTerm
    fun_prop
  have hr : Continuous (fun p : RowVariation.CMat d × ℝ => RowVariation.angularR p.1 p.2) := by
    unfold RowVariation.angularR
    fun_prop
  have ha : Continuous (fun p : (Mat d × Mat d × ℝ × ℝ) × ℝ =>
      (RowVariation.argument p.1.1 p.1.2.1 p.1.2.2.1 (line p.2), p.1.2.2.1)) := by
    unfold RowVariation.argument
    fun_prop
  apply Continuous.div _ (by fun_prop) (fun p => pow_ne_zero _ (line_ne _))
  have he := (hr.comp ha).add (((hp.comp ha).pow 2).div_const 2)
  simp only [Function.comp_def] at he
  unfold windowKernel
  apply Continuous.mul
  · unfold RowVariation.leading; fun_prop
  apply Continuous.div_const
  apply Continuous.sub he
  unfold limitPoly RowVariation.signedPolynomial
  fun_prop

def windowMean (X G : Mat d) (T s : ℝ) : ℂ :=
  (π:ℝ)⁻¹ • ∫ u in Icc (-(log d)) (log d), windowKernel θ X G T s u / (line u)^2

open scoped Matrix.Norms.L2Operator in
private theorem mean_cont :
    Continuous (fun p : Mat d × Mat d × ℝ × ℝ => windowMean θ p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let := FiniteDimensional.proper ℝ (Mat d)
  exact (continuous_const (y := (π:ℝ)⁻¹)).smul (continuous_parametric_integral_of_continuous (μ := volume) (s := Icc (-(log d)) (log d))
    (f := fun p : Mat d × Mat d × ℝ × ℝ => fun u =>
      windowKernel θ p.1 p.2.1 p.2.2.1 p.2.2.2 u / (line u)^2) (kernel_cont θ) isCompact_Icc)

theorem windowMean_int (X G : Mat d) (r b : ℝ) :
    IntegrableOn (fun s => windowMean θ X G (s/r) s) (Ioc 0 b) :=
  ((mean_cont θ).comp (show Continuous (fun s : ℝ => (X, G, s/r, s)) by fun_prop)).integrableOn_Ioc

/-- The excess over the model, after integrating over both variables.
Paper: A single scalar test for all mixed traces, page 12. -/
def scalarGap (K : SectionCone (MatE d)) (x : MatE d) : ℂ :=
  ∫ s in Ioc 0 (probeRadius K x * cutoffTime K),
    windowMean θ (endpointMatrix K x) (symPart (toMat x)) (s / probeRadius K x) s

private theorem moving_interval {α : Type*} [MeasurableSpace α] {b : α → ℝ}
    {f : α → ℝ → ℂ} (hb : Measurable b) (hf : Measurable (Function.uncurry f)) :
    Measurable (fun x => ∫ s in Ioc 0 (b x), f x s) := by
  have hset : MeasurableSet {p : α × ℝ | p.2 ∈ Ioc 0 (b p.1)} :=
    (measurableSet_lt (measurable_const (a := (0:ℝ))) measurable_snd).inter
      (measurableSet_le measurable_snd (hb.comp measurable_fst))
  have hj : Measurable (fun p : α × ℝ => (Ioc 0 (b p.1)).indicator (f p.1) p.2) := by
    simp only [indicator]
    exact Measurable.ite hset hf measurable_const
  have hj' : Measurable (fun x => ∫ s, (Ioc 0 (b x)).indicator (f x) s) :=
    (hj.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  simp_rw [integral_indicator measurableSet_Ioc] at hj'
  exact hj'

private theorem scalar_param_meas {α : Type*} [MeasurableSpace α]
    (X G : α → Mat d) (r : α → ℝ) (b : ℝ)
    (hx : Measurable X) (hg : Measurable G) (hr : Measurable r) :
    Measurable (fun x => ∫ s in Ioc 0 (r x * b), windowMean θ (X x) (G x) (s / r x) s) := by
  refine moving_interval (hr.mul_const b)
    (f := fun x s => windowMean θ (X x) (G x) (s/r x) s) ?_
  have hh : Measurable (fun p : α × ℝ => (X p.1, G p.1, p.2 / r p.1, p.2)) := by fun_prop
  have hi := (mean_cont θ).measurable.comp hh
  exact hi

theorem scalarGap_meas (K : SectionCone (MatE d)) : Measurable (scalarGap θ K) := by
  have hs : Continuous (@symPart d) := by unfold symPart; fun_prop
  have he : Measurable (endpointMatrix K) := by
    unfold endpointMatrix
    exact ((measurable_const (a := (d:ℝ))).div K.continuous_proj.norm.measurable).smul
      (continuous_toMat.comp K.continuous_proj).measurable
  have hr : Measurable (probeRadius K) := K.continuous_proj.norm.measurable.div_const (d:ℝ)
  exact scalar_param_meas θ (endpointMatrix K) (symPart ∘ toMat) (probeRadius K)
    (cutoffTime K) he (hs.comp continuous_toMat).measurable hr

def cutKernel (X G : Mat d) (T s u : ℝ) : ℂ :=
  if |u| ≤ log d then windowKernel θ X G T s u else 0

theorem cutKernel_integral (X G : Mat d) (T s : ℝ) :
    Integrable (fun u => cutKernel θ X G T s u / (line u)^2) ∧
    (π:ℝ)⁻¹ • (∫ u, cutKernel θ X G T s u / (line u)^2) = windowMean θ X G T s := by
  let f := fun u => windowKernel θ X G T s u / (line u)^2
  have hc : Continuous f := by
    have h := (kernel_cont θ).comp
      (show Continuous (fun u : ℝ => ((X,G,T,s),u)) by fun_prop)
    exact h
  have hh : (fun u => cutKernel θ X G T s u / (line u)^2) =
      (Icc (-(log d)) (log d)).indicator f := by
    ext u : 1
    simp [cutKernel, indicator, mem_Icc, ← abs_le, ite_div, f]
  rw [hh, integral_indicator measurableSet_Icc]
  exact ⟨(integrable_indicator_iff measurableSet_Icc).mpr hc.integrableOn_Icc,rfl⟩

theorem windowMean_bound {X G : Mat d} {T s B : ℝ} (hB : 0 ≤ B) (hs : 0 ≤ s)
    (hg : ∀ u : ℝ, |u| ≤ log d →
      ‖evenCorrection θ X G T (line u) - limitPoly θ s u‖ ≤ B) :
    ‖windowMean θ X G T s‖ ≤ Real.exp 2*(B/d) := by
  let C := Real.exp 2*(B/d)
  have hu (u : ℝ) : ‖cutKernel θ X G T s u / (line u)^2‖ ≤ C*(1+u^2)⁻¹ := by
    rw [norm_div,norm_pow,RowVariation.line_norm_sq,div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold cutKernel C
    split_ifs with hh
    · rw [windowKernel,norm_mul,norm_div,Complex.norm_natCast]
      apply mul_le_mul _ (div_le_div_of_nonneg_right (hg u hh) (by positivity))
        (by positivity) (Real.exp_pos 2).le
      rw [leading_norm,Real.exp_le_exp]; linarith [sq_nonneg u]
    rw [norm_zero]; positivity
  have h := norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul C) (.of_forall hu)
  rw [integral_const_mul, integral_univ_inv_one_add_sq] at h
  rw [← (cutKernel_integral θ X G T s).2,norm_smul,Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ π⁻¹)).trans_eq (by unfold C; field_simp)

end EllipsoidFitting.CriticalCLT.Level
