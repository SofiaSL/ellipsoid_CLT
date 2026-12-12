import roadmap.ellipsoid_clt_row_fourier
import roadmap.ellipsoid_clt_coefficient
import random_matrix.gaussian

/-!
# Gaussian evaluation of the even signed correction

Integration by parts along the vertical line gives the Hermite recursion
under the absolutely convergent Fourier integral. Evenness then turns the
half-line integral into a standard Gaussian moment.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Real Set AngularCoefficient

namespace EllipsoidFitting.CriticalCLT.RowVariation

private def kernel (n : ℕ) (s u : ℝ) := leading s u * (line u)^n

private lemma kernel_int_aux (n : ℕ) (s : ℝ) (j : ℕ) :
    Integrable (fun u : ℝ => kernel n s u * (u:ℂ)^j) := by
  induction n generalizing j with
  | zero =>
    have h := integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2)
      (show -1 < (j:ℝ) by linarith [Nat.cast_nonneg (α := ℝ) j])
    simp_rw [Real.rpow_natCast] at h
    refine (integrable_norm_iff (by unfold kernel leading line; fun_prop)).mp ?_
    refine (h.norm.const_mul (exp (-s+1/2))).congr (.of_forall fun u => ?_)
    simp only [kernel, pow_zero, mul_one, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (exp_pos _), leading_norm]
    rw [show -s + (1-u^2)/2 = (-s+1/2) + -(1/2)*u^2 by ring, exp_add (-s+1/2)]
    ring
  | succ n ih =>
    refine ((ih j).add ((ih (j+1)).mul_const Complex.I)).congr (.of_forall fun u => ?_)
    simp only [kernel, line, pow_succ, Pi.add_apply]
    ring

private lemma kernel_int (n : ℕ) (s : ℝ) : Integrable (kernel n s) := by
  simpa using kernel_int_aux n s 0

/-- The normalized Fourier integral with the double pole already cancelled. -/
def contour (n : ℕ) (s : ℝ) := (2*(π:ℂ))⁻¹ * ∫ u, kernel n s u

private lemma ibp {a b c : ℝ → ℂ} (ha : Integrable a) (hb : Integrable b)
    (hc : Integrable c) (s r : ℂ)
    (hd : ∀ u, HasDerivAt b (Complex.I * (a u - s * b u + r * c u)) u) :
    (∫ u, a u) - s * (∫ u, b u) + r * (∫ u, c u) = 0 := by
  have hab : Integrable (fun u => a u - s * b u) := ha.sub (hb.const_mul s)
  have hi : Integrable (fun u => Complex.I * (a u - s * b u + r * c u)) :=
    (hab.add (hc.const_mul r)).const_mul _
  have h := integral_eq_zero_of_hasDerivAt_of_integrable hd hi hb
  rw [integral_const_mul, mul_eq_zero, or_iff_right Complex.I_ne_zero,
    integral_add hab (hc.const_mul r), integral_sub ha (hb.const_mul s),
    integral_const_mul, integral_const_mul] at h
  exact h

theorem contour_rec (n : ℕ) (s : ℝ) :
    contour (n+1) s = s * contour n s - (n:ℂ) * contour (n-1) s := by
  let f := fun u => Complex.I *
    (kernel (n+1) s u - s * kernel n s u + (n:ℂ) * kernel (n-1) s u)
  have hd (u : ℝ) : HasDerivAt (kernel n s) (f u) u := by
    have hl : HasDerivAt line Complex.I u := by
      unfold line; simpa only [Complex.ofReal_one, one_mul] using (((hasDerivAt_id' u).ofReal_comp).mul_const Complex.I).const_add 1
    have he := ((hl.mul_const (↑(-s):ℂ)).add ((hl.pow 2).div_const 2)).cexp
    convert he.mul (hl.pow n) using 1
    · rfl
    simp only [f, kernel, leading, Pi.add_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_succ,
      Complex.ofReal_neg]
    ring
  have h := ibp (kernel_int (n+1) s) (kernel_int n s) (kernel_int (n-1) s) (s:ℂ) (n:ℂ) hd
  unfold contour
  linear_combination (2*(π:ℂ))⁻¹ * h

theorem contour_zero (s : ℝ) : contour 0 s = (gaussianPDFReal 0 1 s : ℂ) := by
  let a : ℝ := √(2*π)
  have ha : a^2 = 2*π := sq_sqrt (by positivity)
  have hp : a ≠ 0 := by unfold a; positivity
  have hap : (a:ℂ) ≠ 0 := by exact_mod_cast hp
  have h := charFun_gaussianReal (μ := 0) (v := 1) (1-s)
  rw [charFun_apply_real, integral_gaussianReal_eq_integral_smul one_ne_zero] at h
  have he (u : ℝ) : kernel 0 s u =
      (a:ℂ) * Complex.exp (1/2-s) * (gaussianPDFReal 0 1 u •
        Complex.exp (↑(1-s:ℝ) * u * Complex.I)) := by
    simp only [kernel, pow_zero, mul_one, leading, line, gaussianPDFReal,
      NNReal.coe_one, sub_zero, Complex.real_smul, Complex.ofReal_mul,
      Complex.ofReal_exp, Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_one]
    change _ = (a:ℂ) * _ * (((a:ℂ)⁻¹ * _) * _)
    rw [show ∀ x y z : ℂ, (a:ℂ) * x * (((a:ℂ)⁻¹ * y) * z) = x*y*z from
      fun x y z => by field_simp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring_nf
    simp [Complex.I_sq]
    ring
  unfold contour
  simp_rw [he]
  rw [integral_const_mul, h]
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, Complex.ofReal_mul,
    Complex.ofReal_inv, Complex.ofReal_exp, Complex.ofReal_zero, mul_zero,
    Complex.ofReal_one, one_mul, zero_mul, zero_sub]
  change _ = (a:ℂ)⁻¹ * _
  rw [mul_assoc (a:ℂ), ← Complex.exp_add]
  push_cast
  have hc : (a:ℂ)^2 = 2*(π:ℂ) := by exact_mod_cast ha
  rw [← hc, show (1/2-(s:ℂ)) + -((1-(s:ℂ))^2 / 2) = -(s:ℂ)^2/2 by ring]
  field_simp

private lemma pdf_moment (j : ℕ) :
    (∫ s : ℝ, gaussianPDFReal 0 1 s * s^j) = AngularCoefficient.moment j := by
  rw [← show (∫ s : ℝ, s^j ∂gaussianReal 0 1) =
      ∫ s : ℝ, gaussianPDFReal 0 1 s * s^j from
        integral_gaussianReal_eq_integral_smul one_ne_zero]
  induction j using Nat.twoStepInduction with
  | zero => simp [AngularCoefficient.moment]
  | one => simp [AngularCoefficient.moment, integral_id_gaussianReal]
  | more j h _ => rw [integral_gaussian_pow_add_two, h, AngularCoefficient.moment]; simp

private lemma pdf_int (j : ℕ) :
    Integrable (fun s : ℝ => gaussianPDFReal 0 1 s * s^j) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2)
    (show -1 < (j:ℝ) by linarith [Nat.cast_nonneg (α := ℝ) j])
  simp_rw [Real.rpow_natCast] at h
  refine (h.const_mul (√(2*π))⁻¹).congr (.of_forall fun s => ?_)
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  ring

private lemma half_moment (j : ℕ) (hj : Even j) :
    2 * (∫ s in Ioi (0:ℝ), gaussianPDFReal 0 1 s * s^j) = AngularCoefficient.moment j := by
  let f := fun s => gaussianPDFReal 0 1 s * s^j
  have he (s : ℝ) : f (-s) = f s := by simp [f, hj.neg_pow, gaussianPDFReal]
  have h := integral_comp_neg_Ioi 0 f
  simp_rw [he, neg_zero] at h
  have h' := integral_add_compl (measurableSet_Ioi (a := (0:ℝ))) (pdf_int j)
  rw [compl_Ioi, pdf_moment] at h'
  change (∫ s in Ioi (0:ℝ), f s) + (∫ s in Iic (0:ℝ), f s) = _ at h'
  rw [← h, ← two_mul] at h'
  exact h'

def mode (i j : ℕ) (s : ℝ) := contour i s * (s:ℂ)^j

private lemma mode_zero (j : ℕ) (s : ℝ) :
    mode 0 j s = ↑(gaussianPDFReal 0 1 s * s^j) := by
  simp [mode, contour_zero]

private lemma mode_one (j : ℕ) : mode 1 j = mode 0 (j+1) := by
  funext s
  unfold mode
  rw [contour_rec 0]
  push_cast
  ring

private lemma mode_rec (i j : ℕ) :
    mode (i+2) j = fun s => mode (i+1) (j+1) s - (↑i+1:ℂ) * mode i j s := by
  funext s
  unfold mode
  rw [contour_rec (i+1), Nat.add_sub_cancel]
  push_cast
  ring

theorem mode_int (i j : ℕ) : Integrable (mode i j) := by
  induction i using Nat.twoStepInduction generalizing j with
  | zero =>
    rw [funext (mode_zero j)]
    exact (pdf_int j).ofReal
  | one =>
    rw [mode_one, funext (mode_zero (j+1))]
    exact (pdf_int _).ofReal
  | more i hi hi' =>
    rw [mode_rec]
    exact (hi' _).sub ((hi _).const_mul _)

/-- Equation (8) after cancelling the double pole. -/
theorem mode_weight (i j : ℕ) (h : Even (i+j)) :
    2 * (∫ s in Ioi (0:ℝ), mode i j s) = (weight i j : ℂ) := by
  induction i using Nat.twoStepInduction generalizing j with
  | zero =>
    rw [funext (mode_zero j), integral_complex_ofReal, weight,
      ← half_moment j (by simpa using h)]
    push_cast; rfl
  | one =>
    rw [mode_one, funext (mode_zero (j+1)), integral_complex_ofReal, weight,
      ← half_moment (j+1) (by rwa [Nat.add_comm])]
    push_cast; rfl
  | more i hi hi' =>
    have h₀ : Even (i+j) := by rw [Nat.even_iff] at *; omega
    have h₁ : Even (i+1+(j+1)) := by rwa [show i+1+(j+1) = i+2+j by omega]
    rw [mode_rec, integral_sub (mode_int _ _).integrableOn
      ((mode_int i j).integrableOn.const_mul (↑i+1:ℂ)), integral_const_mul, weight]
    push_cast
    linear_combination hi' _ h₁ - (↑i+1:ℂ) * hi _ h₀

private abbrev Coeff := ℝ × ℕ × ℕ

private def series (L : List Coeff) (s : ℝ) :=
  (L.map fun t => (t.1:ℂ) * mode t.2.1 t.2.2 s).sum

private def poly (L : List Coeff) (z t : ℂ) :=
  (L.map fun c => (c.1:ℂ) * z^c.2.1 * t^c.2.2).sum

private lemma poly_int (L : List Coeff) (s : ℝ) :
    Integrable (fun u => leading s u * poly L (line u) s) ∧
    (2*(π:ℂ))⁻¹ * (∫ u, leading s u * poly L (line u) s) = series L s := by
  induction L with
  | nil => simp [poly, series]
  | cons x L ih =>
    let g := fun u => (x.1:ℂ) * (kernel x.2.1 s u * (s:ℂ)^x.2.2)
    have hg : Integrable g := ((kernel_int _ _).mul_const _).const_mul _
    have he (u : ℝ) : leading s u * poly (x :: L) (line u) s =
        g u + leading s u * poly L (line u) s := by
      simp only [poly, List.map_cons, List.sum_cons, g, kernel]
      ring
    simp_rw [he]
    refine ⟨hg.add ih.1, ?_⟩
    rw [integral_add hg ih.1, mul_add, ih.2]
    unfold g
    rw [integral_const_mul, integral_mul_const]
    simp only [series, List.map_cons, List.sum_cons, mode, contour]
    ring

private lemma series_int (L : List Coeff) (h : ∀ x ∈ L, Even (x.2.1 + x.2.2)) :
    Integrable (series L) ∧
    2 * (∫ s in Ioi (0:ℝ), series L s) =
      ↑(L.map fun t => t.1 * weight t.2.1 t.2.2).sum := by
  induction L with
  | nil => unfold series; simp
  | cons x L ih =>
    obtain ⟨hi, hv⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hg := (mode_int x.2.1 x.2.2).const_mul (x.1:ℂ)
    rw [show series (x::L) = fun s => (x.1:ℂ) * mode x.2.1 x.2.2 s + series L s by
      funext; simp [series]]
    refine ⟨hg.add hi, ?_⟩
    rw [integral_add hg.integrableOn hi.integrableOn, integral_const_mul, mul_add, hv,
      List.map_cons, List.sum_cons, Complex.ofReal_add, Complex.ofReal_mul,
      ← mode_weight _ _ (h x (by simp))]
    ring

/-- The fixed-level correction polynomial before Fourier inversion. -/
def signedPolynomial (b a : ℝ) (z t : ℂ) :=
  2*z^2*(z-2*t)^2 - 8*(b:ℂ)^2*z^2*t^2 +
    ((Real.sqrt 2:ℂ) * b * (a*z + 32/15*z^3 - 32/5*z^2*t + 12/5*z*t^2))^2/2

private lemma polynomial_eq (b a : ℝ) (z t : ℂ) (hz : z ≠ 0) :
    signedPolynomial b a z t / z^2 = poly (terms b a) z t := by
  rw [div_eq_iff (pow_ne_zero _ hz)]
  unfold signedPolynomial
  have hr : (↑(Real.sqrt 2):ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  rw [mul_pow ((Real.sqrt 2:ℂ) * b), mul_pow (Real.sqrt 2:ℂ), hr]
  simp only [poly, terms, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil]
  push_cast
  ring

/-- The actual integral in (8) at the limiting moments (15), including the
factor two from pairing the row signs. -/
theorem signedPolynomial_integral (b a : ℝ) :
    2 * (∫ s in Ioi (0:ℝ), (2*(π:ℂ))⁻¹ *
      ∫ u, leading s u * signedPolynomial b a (line u) s / (line u)^2) =
      ↑(drift b a) := by
  simp_rw [mul_div_assoc, fun u s => polynomial_eq b a (line u) s (line_ne u),
    fun s => (poly_int (terms b a) s).2]
  apply (series_int (terms b a) _).2
  simp only [terms, List.mem_cons, List.not_mem_nil, or_false]
  rintro x (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> dsimp only <;> decide

theorem angularDrift_integral :
    2 * (∫ s in Ioi (0:ℝ), (2*(π:ℂ))⁻¹ *
      ∫ u, leading s u * signedPolynomial (2 * √2 / (3 * π)) 4 (line u) s / (line u)^2) =
      ↑angularDrift :=
  signedPolynomial_integral _ _

end EllipsoidFitting.CriticalCLT.RowVariation
