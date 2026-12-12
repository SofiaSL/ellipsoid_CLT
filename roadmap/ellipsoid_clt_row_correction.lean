import roadmap.ellipsoid_clt_row_quartic
import random_matrix.gaussian

/-!
# The scalar Gaussian correction in the transform

Factoring the base precision leaves a scalar multiple of its inverse in
the logarithmic series. Continuity fixes the sign of the Gaussian square
root. The first two trace terms then give an explicit mean and variance
term for the remaining one-dimensional normal integral.
-/

noncomputable section
open Matrix MeasureTheory ProbabilityTheory Set
open scoped Matrix Matrix.Norms.L2Operator
namespace EllipsoidFitting.CriticalCLT
namespace RowVariation

variable {d : ℕ}

/-! ## Factoring the Gaussian determinant -/

private theorem precision_shift (A B : Mat d) (w : ℝ) :
    precision A (B-w • (1:Mat d)) = precision A B - (Complex.I*w) • (1:CMat d) := by
  have he : Complex.ofRealHom.mapMatrix (w • (1:Mat d)) = (w:ℂ) • (1:CMat d) := by
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [precision,precision,map_sub,he,smul_sub,smul_smul,add_sub_assoc]

private theorem factor_det (A B : Mat d) (w t : ℝ) (S : CMat d)
    (hs : precision A B * S = 1) :
    (precision A (B-(t*w) • (1:Mat d))).det =
      (precision A B).det * (1 - (t:ℂ) • ((Complex.I*w) • S)).det := by
  rw [precision_shift,← det_mul, Matrix.mul_sub,Matrix.mul_one,Matrix.mul_smul,
    Matrix.mul_smul,hs,smul_smul,Complex.ofReal_mul,mul_left_comm Complex.I]

open private RowVariation.quadExp_norm from roadmap.ellipsoid_clt_row_scalar
open private RowVariation.trace_deriv from roadmap.ellipsoid_clt_row_logdet

private theorem cont_imag {A B : Mat d} (hA : A.PosDef) (hB : B.IsHermitian) (w : ℝ) :
    ContinuousOn (fun t : ℝ => gaussianTransform A (B-(t*w) • (1:Mat d))) (Icc 0 1) := by
  refine continuousOn_of_dominated
    (F := fun t : ℝ => quadExp A (B-(t*w) • (1:Mat d))) (fun t _ =>
      (quadExp_integrable hA
        (hB.sub (Matrix.isHermitian_one.smul (IsSelfAdjoint.all _)))).aestronglyMeasurable)
    (fun t _ => .of_forall (fun x => (RowVariation.quadExp_norm A _ x).le))
    (quadExp_integrable hA Matrix.isHermitian_zero).norm (.of_forall fun x => ?_)
  unfold quadExp dotProduct mulVec
  fun_prop

/-- The change of the Gaussian transform under a scalar imaginary shift
is the exponential of a convergent trace series in the covariance.
Paper: Successive sections, Section 3, conditional determinant in (6). -/
theorem gaussianTransform_shift {A B : Mat d} (hA : A.PosDef) (hB : B.IsHermitian)
    {S : CMat d} (hs : precision A B * S = 1) (w : ℝ) (hw : ‖(Complex.I*w) • S‖ < 1/2) :
    gaussianTransform A (B - w • (1:Mat d)) =
      gaussianTransform A B * Complex.exp (traceSeries ((Complex.I*w) • S) 1 / 2) := by
  let M := (Complex.I*w) • S
  let F := fun t : ℝ => gaussianTransform A (B - (t*w) • (1:Mat d))
  let G := fun t : ℝ => gaussianTransform A B * Complex.exp (traceSeries M t / 2)
  have hi {t : ℝ} (ht : t ∈ Icc 0 1) : t ∈ Ioo (-2) 2 :=
    ⟨(by norm_num : (-2:ℝ) < 0).trans_le ht.1, ht.2.trans_lt (by norm_num)⟩
  have hc : ContinuousOn (traceSeries M) (Icc 0 1) :=
    fun t ht => (RowVariation.trace_deriv M hw (hi ht)).continuousAt.continuousWithinAt
  have hg : ContinuousOn G (Icc 0 1) := by unfold G; fun_prop
  have h0 := gaussianTransform_sq_det hA hB
  have hn : gaussianTransform A B ≠ 0 := by intro e; simp [e] at h0
  have he : Set.EqOn (F^2) (G^2) (Icc 0 1) := by
    intro t ht
    have h1 := gaussianTransform_sq_det hA
      (hB.sub (Matrix.isHermitian_one.smul (IsSelfAdjoint.all (t*w))))
    have h2 := traceSeries_exp_det M hw (hi ht)
    have hne : det (precision A (B-(t*w) • (1:Mat d))) ≠ 0 := by
      intro e; rw [e,mul_zero] at h1; exact zero_ne_one h1
    apply mul_right_cancel₀ hne
    rw [Pi.pow_apply,Pi.pow_apply]
    refine h1.trans ?_
    unfold G
    rw [mul_pow,show Complex.exp (traceSeries M t / 2) ^ 2 =
      Complex.exp (traceSeries M t) by rw [sq,← Complex.exp_add,add_halves],
      factor_det A B w t S hs, mul_mul_mul_comm, h0, h2, one_mul]
  have hz : F 0 = G 0 := by simp [F,G,traceSeries]
  have hu := isPreconnected_Icc.eq_of_sq_eq (cont_imag hA hB w) hg he
    (fun _ => mul_ne_zero hn (Complex.exp_ne_zero _)) (left_mem_Icc.mpr zero_le_one) hz
    (right_mem_Icc.mpr zero_le_one)
  simpa [G,M] using hu

/-! ## The first two conditional cumulants -/

def scalarArg (S : CMat d) (q s : ℝ) := (Complex.I*(2*q*s : ℝ)) • S
def scalarFirst (S : CMat d) (q r : ℝ) := Complex.I*q*(S.trace-r)
def scalarSecond (S : CMat d) (q : ℝ) := -(q:ℂ)^2*(S^2).trace
def scalarLog (S : CMat d) (q r s : ℝ) :=
  -Complex.I*(q*r*s:ℝ) + traceSeries (scalarArg S q s) 1/2

theorem scalarLog_error (S : CMat d) (q r s : ℝ) (h : ‖scalarArg S q s‖ < 1/2) :
    ‖scalarLog S q r s - ((s:ℂ)*scalarFirst S q r + (s:ℂ)^2*scalarSecond S q)‖ ≤
      (d:ℝ)*‖scalarArg S q s‖^3 := by
  have h2 : -Complex.I*(q*r*s:ℝ) + tracePartial (scalarArg S q s) 2/2 =
      (s:ℂ)*scalarFirst S q r + (s:ℂ)^2*scalarSecond S q := by
    simp only [tracePartial,Finset.sum_range_succ,Finset.sum_range_zero,traceTerm,
      scalarArg,scalarFirst,scalarSecond,Nat.cast_zero,Nat.cast_succ,
      smul_pow,trace_smul,smul_eq_mul,zero_add,pow_one]
    push_cast
    rw [mul_pow,Complex.I_sq]
    ring
  let M := scalarArg S q s
  have he : scalarLog S q r s - ((s:ℂ)*scalarFirst S q r + (s:ℂ)^2*scalarSecond S q) =
      traceTail M 2/2 := by
    rw [← h2,scalarLog,add_sub_add_left_eq_sub,← sub_div]; rfl
  rw [he,norm_div,Complex.norm_ofNat,div_le_iff₀ (by norm_num)]
  have hn : (1-‖M‖)⁻¹ ≤ 2 := by
    change ‖M‖ < 1/2 at h
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    linarith
  exact (traceTail_bound (M := M) (by unfold M;linarith) 2).trans
    (mul_le_mul_of_nonneg_left hn (by positivity))

private theorem exp_cubic {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖Complex.exp z - (1+z+z^2/2)‖ ≤ ‖z‖^3 := by
  have h := Complex.exp_bound hz (by decide : 0 < 3)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  exact h.trans (mul_le_of_le_one_right (by positivity) (by norm_num))

/-- Exponentiating a second-order expansion. This estimate is also used
on the outer logarithm after the scalar correction has been averaged. -/
theorem exp_quadratic_error {z x y : ℂ} {e : ℝ} (he : e ≤ 1/3)
    (hx : ‖x‖ ≤ e) (hy : ‖y‖ ≤ e^2) (hz : ‖z-(x+y)‖ ≤ e^3) :
    ‖Complex.exp z - (1+x+y+x^2/2)‖ ≤ 32*e^3 := by
  have he0 := (norm_nonneg _).trans hx
  have h1 : e^2 ≤ e := by nlinarith
  have h2 : e^3 ≤ e^2 := by nlinarith [mul_le_mul_of_nonneg_right h1 he0]
  have hd : ‖z-x‖ ≤ 2*e^2 := by
    have h := norm_add_le (z-(x+y)) y
    rw [show z-(x+y)+y = z-x by ring] at h
    linarith
  have hs : ‖z‖ ≤ 3*e := by
    have h := norm_add_le (z-x) x
    rw [sub_add_cancel] at h
    linarith
  have ha : ‖z+x‖ ≤ 4*e := (norm_add_le _ _).trans (by linarith)
  have hc : ‖Complex.exp z - (1+z+z^2/2)‖ ≤ (3*e)^3 :=
    (exp_cubic (by linarith)).trans (pow_le_pow_left₀ (norm_nonneg _) hs 3)
  have hb : ‖(z-x)*(z+x)/2‖ ≤ (2*e^2)*(4*e)/2 := by
    rw [norm_div,norm_mul,Complex.norm_ofNat]
    gcongr
  rw [show Complex.exp z - (1+x+y+x^2/2) =
    (Complex.exp z - (1+z+z^2/2)) + (z-(x+y)) + (z-x)*(z+x)/2 by ring]
  exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add hc hz)) hb).trans_eq (by ring))

/-! ## Averaging the quadratic approximation -/

def normalPoly (u v : ℂ) (s : ℝ) := 1 + (s:ℂ)*u + (s:ℂ)^2*(v+u^2/2)

private theorem normalPoly_integral (u v : ℂ) :
    Integrable (normalPoly u v) (gaussianReal 0 1) ∧
      (∫ s, normalPoly u v s ∂gaussianReal 0 1) = 1 + (v + u^2/2) := by
  have h1 : Integrable (fun s : ℝ => (s:ℂ)) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal 1).integrable (by norm_num)).ofReal
  have h2 : Integrable (fun s : ℝ => (s:ℂ)^2) (gaussianReal 0 1) := by
    simp_rw [← Complex.ofReal_pow]
    exact (memLp_id_gaussianReal 2).integrable_sq.ofReal
  have h3 : (∫ s : ℝ, s^2 ∂gaussianReal 0 1) = 1 := by
    simpa using integral_gaussian_pow_add_two 1 0
  have hu := (integrable_const (1:ℂ)).fun_add (h1.mul_const u)
  have hv := h2.mul_const (v+u^2/2)
  refine ⟨hu.fun_add hv, ?_⟩
  unfold normalPoly
  rw [integral_add hu hv,integral_add (integrable_const _) (h1.mul_const u), integral_const,
    probReal_univ, one_smul,integral_mul_const,integral_mul_const,integral_complex_ofReal,
    integral_id_gaussianReal]
  simp_rw [← Complex.ofReal_pow,integral_complex_ofReal,h3]
  simp

private theorem normalPoly_tail {u v : ℂ} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    {R : ℝ} (hR : 0 ≤ R) :
    ‖∫ s in (Icc (-R) R)ᶜ, normalPoly u v s ∂gaussianReal 0 1‖ ≤
      21 * Real.exp (-R^2/4) := by
  let μ := gaussianReal 0 1
  let S := (Icc (-R) R)ᶜ
  let C := Real.exp (R^2/4)
  have hC : 0 < C := Real.exp_pos _
  have hc : 1 ≤ C := Real.one_le_exp_iff.mpr (by positivity)
  have h4 : Integrable (fun s : ℝ => s^4) μ := by
    simpa [μ,norm_pow,(by decide : Even 4).pow_abs] using (memLp_id_gaussianReal (μ := 0) (v := 1) 4).integrable_norm_pow'
  have hm : (∫ s : ℝ, s^4 ∂μ) = 3 := by
    have h := integral_gaussian_pow_add_two 1 2
    rw [show (∫ s : ℝ, s^2 ∂μ) = 1 by simpa [μ] using integral_gaussian_pow_add_two 1 0] at h
    norm_num [μ] at h
    exact h
  have he : μ.real S ≤ 2/C^2 := by
    rw [div_eq_mul_inv, show (C^2)⁻¹ = Real.exp (-R^2/2) by
      unfold C; rw [sq,← Real.exp_add,← Real.exp_neg]; congr 1; ring]
    exact normal_tail hR
  have hb (s : ℝ) : ‖normalPoly u v s‖ ≤ 3*(1+C) + s^4*(3/C) := by
    have ha : ‖v+u^2/2‖ ≤ 1 + 1^2/2 := by
      apply (norm_add_le _ _).trans
      rw [norm_div,norm_pow,Complex.norm_ofNat]
      gcongr
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    simp only [norm_one,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    have hs : s^2 ≤ C + s^4/C := by
      rw [← sub_le_iff_le_add',le_div_iff₀ hC]
      nlinarith [sq_nonneg (s^2-C),sq_nonneg (s^2)]
    have h := mul_le_mul_of_nonneg_left hu (abs_nonneg s)
    have h' := mul_le_mul_of_nonneg_left ha (sq_nonneg s)
    have h'' := sq_nonneg (|s|-1)
    rw [sub_sq,sq_abs] at h''
    rw [show s^4*(3/C) = 3*(s^4/C) by ring]
    linarith [sq_nonneg s]
  have hj := (h4.mul_const (3/C)).integrableOn (s := S)
  refine (norm_integral_le_of_norm_le ((integrable_const (3*(1+C))).fun_add hj)
    (.of_forall hb)).trans ?_
  rw [integral_add (integrable_const _) hj,setIntegral_const,smul_eq_mul,integral_mul_const]
  have hg : (∫ s : ℝ in S, s^4 ∂μ) ≤ 3 :=
    (setIntegral_le_integral h4 (.of_forall fun s => by positivity)).trans_eq hm
  refine (add_le_add (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ 3*(1+C)))
    (mul_le_mul_of_nonneg_right hg (by positivity : 0 ≤ 3/C))).trans ?_
  rw [show Real.exp (-R^2/4) = C⁻¹ by unfold C;rw [← Real.exp_neg];congr 1;ring]
  field_simp
  linarith

private theorem normal_integral_error {R : ℝ} (hR : 0 ≤ R)
    {u v C : ℂ} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    {f : ℝ → ℂ} (hf : Integrable f (gaussianReal 0 1))
    {D L : ℝ} (hD : 0 ≤ D)
    (hc : ∀ s ∈ Icc (-R) R, ‖f s - C * normalPoly u v s‖ ≤ ‖C‖ * D)
    (ht : ‖(∫ s, f s ∂gaussianReal 0 1) - ∫ s in Icc (-R) R, f s ∂gaussianReal 0 1‖ ≤ L) :
    ‖(∫ s, f s ∂gaussianReal 0 1) - C * (1 + (v + u^2/2))‖ ≤
      L + ‖C‖ * (D + 21*Real.exp (-R^2/4)) := by
  let S := Icc (-R) R
  let μ := gaussianReal 0 1
  obtain ⟨hi,he⟩ := normalPoly_integral u v
  have hm : ‖(∫ s in S, f s ∂μ) - C*(∫ s in S, normalPoly u v s ∂μ)‖ ≤ ‖C‖*D := by
    rw [← integral_const_mul,← integral_sub hf.integrableOn (hi.const_mul C).integrableOn]
    refine (norm_setIntegral_le_of_norm_le_const (f := fun s => f s - C * normalPoly u v s) (measure_lt_top _ _) hc).trans ?_
    exact mul_le_of_le_one_right (by positivity)
      ((measureReal_mono (subset_univ _)).trans_eq probReal_univ)
  have hp : ‖C*(∫ s in S, normalPoly u v s ∂μ) - C*(1+(v+u^2/2))‖ ≤
      ‖C‖*(21*Real.exp (-R^2/4)) := by
    rw [← mul_sub,norm_mul,norm_sub_rev,← he,← setIntegral_compl measurableSet_Icc hi]
    exact mul_le_mul_of_nonneg_left (normalPoly_tail hu hv hR) (norm_nonneg _)
  rw [mul_add ‖C‖ D]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (∫ s in S, f s ∂μ) _).trans (add_le_add ht
    ((norm_sub_le_norm_sub_add_norm_sub _ (C*(∫ s in S, normalPoly u v s ∂μ)) _).trans (add_le_add hm hp)))

/-- A quantitative criterion on the mean, variance and covariance norm
for the conditional scalar expansion. -/
structure ScalarBounds (S : CMat d) (q r R e : ℝ) : Prop where
  radius : 1 ≤ R
  small : e ≤ 1/3
  first : R*‖scalarFirst S q r‖ ≤ e
  second : R^2*‖scalarSecond S q‖ ≤ e^2
  precision : ∀ s ∈ Icc (-R) R, ‖scalarArg S q s‖ < 1/2
  third : ∀ s ∈ Icc (-R) R, (d:ℝ)*‖scalarArg S q s‖^3 ≤ e^3

theorem scalar_correction {A B : Mat d} (hA : A.PosDef) (hB : B.IsHermitian)
    {S : CMat d} (hs : precision A B * S = 1) {q r R e : ℝ} (h : ScalarBounds S q r R e) :
    ‖(∫ s : ℝ, Complex.exp (-Complex.I * (q*r*s:ℝ)) *
        gaussianTransform A (B-(2*q*s) • (1:Mat d)) ∂gaussianReal 0 1) -
      gaussianTransform A B * (1+(scalarSecond S q + scalarFirst S q r ^ 2/2))‖ ≤
        ‖gaussianTransform A 0‖*(2*Real.exp (-R^2/2)) +
          ‖gaussianTransform A B‖ * (32*e^3 + 21*Real.exp (-R^2/4)) := by
  have hR := h.radius
  have hu : ‖scalarFirst S q r‖ ≤ e :=
    (le_mul_of_one_le_left (norm_nonneg _) hR).trans h.first
  have h0 := (norm_nonneg _).trans hu
  have he := h.small
  have hv : ‖scalarSecond S q‖ ≤ e^2 :=
    (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hR)).trans h.second
  refine normal_integral_error (by linarith) (hu.trans (by linarith)) (hv.trans (by nlinarith))
    (scalar_transform_integrable hA B q r) (by positivity) ?_
    (scalar_transform_tail hA B q r (by linarith))
  intro s hsr
  have h1 : ‖(s:ℂ)*scalarFirst S q r‖ ≤ e := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (abs_le.mpr hsr) (norm_nonneg _)).trans h.first
  have h2 : ‖(s:ℂ)^2*scalarSecond S q‖ ≤ e^2 := by
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg s) (abs_le.mpr hsr) 2) (norm_nonneg _)).trans h.second
  have h3 := (scalarLog_error S q r s (h.precision s hsr)).trans (h.third s hsr)
  have ha := exp_quadratic_error he h1 h2 h3
  rw [gaussianTransform_shift hA hB hs (2*q*s) (h.precision s hsr),mul_left_comm,
    ← Complex.exp_add, ← mul_sub,norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [show normalPoly (scalarFirst S q r) (scalarSecond S q) s =
      1+(s:ℂ)*scalarFirst S q r+(s:ℂ)^2*scalarSecond S q+((s:ℂ)*scalarFirst S q r)^2/2 by
        unfold normalPoly;ring]
  exact ha

/-- Deterministic exponent before the scalar Gaussian correction. -/
def baseExponent (X G : Mat d) (T : ℝ) (z : ℂ) :=
  tiltConstant X G T z + traceSeries
    (1 - precision (realPrecision X G T z) (imagPrecision X z)) 1/2

/-- The centered radius contribution from integrating the second-order
Taylor polynomial of the conditional determinant. -/
def radialCoefficient (S : CMat d) (q r : ℝ) :=
  scalarSecond S q + scalarFirst S q r ^ 2/2

/-- Uniform scalar correction to the rank-one transform. Only the
exponentially small normal tail involves the real determinant in place
of the complex determinant.
Paper: Successive sections, Section 3, scalar integral in (6). -/
theorem rowTilt_corrected (hd : 0 < d) (X G : Mat d) (T : ℝ) (z : ℂ)
    (hX : X.IsHermitian) (hA : (realPrecision X G T z).PosDef)
    (hn : ‖1 - precision (realPrecision X G T z) (imagPrecision X z)‖ < 1/2)
    {S : CMat d} (hs : precision (realPrecision X G T z) (imagPrecision X z) * S = 1)
    {R e : ℝ} (h : ScalarBounds S (rowScale d*T) (radialCenter d) R e) :
    ‖rowTilt X G T z - Complex.exp (baseExponent X G T z) *
      (1 + radialCoefficient S (rowScale d*T) (radialCenter d))‖ ≤
      Real.exp (tiltConstant X G T z).re * ‖gaussianTransform (realPrecision X G T z) 0‖ *
        (2*Real.exp (-R^2/2)) + Real.exp (baseExponent X G T z).re *
          (32*e^3 + 21*Real.exp (-R^2/4)) := by
  have hB : (imagPrecision X z).IsHermitian := hX.smul (IsSelfAdjoint.all _)
  have he : Complex.exp (baseExponent X G T z) =
      Complex.exp (tiltConstant X G T z) *
        gaussianTransform (realPrecision X G T z) (imagPrecision X z) := by
    rw [baseExponent,Complex.exp_add,gaussianTransform_traceSeries hA hB hn]
  have hm := mul_le_mul_of_nonneg_left (scalar_correction hA hB hs h)
    (norm_nonneg (Complex.exp (tiltConstant X G T z)))
  rw [rowTilt_scalar hd X G T z hA, ← Complex.norm_exp, ← Complex.norm_exp,he,
    mul_assoc (Complex.exp _),← mul_sub,norm_mul,norm_mul,
    mul_assoc ‖Complex.exp _‖,mul_assoc ‖Complex.exp _‖ _ (32*e^3 + 21*Real.exp (-R^2/4)),
    ← mul_add]
  exact hm

end RowVariation
end EllipsoidFitting.CriticalCLT
