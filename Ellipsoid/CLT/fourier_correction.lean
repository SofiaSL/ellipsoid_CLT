import Ellipsoid.CLT.row_fourier

/-! # Gaussian evaluation of the even signed correction -/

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

/-! ## Monomials including the two poles

Integrate in the ray variable first. A single integration by parts
peels one power off both variables, even when the pole has not been canceled.
-/

open Filter
open scoped Topology

private def integrand (j k : ℕ) (s u : ℝ) :=
  leading s u * (line u)^j * (s:ℂ)^k / (line u)^2

/-- Normalized vertical integral for the monomial `z^j s^k` before pairing signs. -/
def monomialMode (j k : ℕ) (s : ℝ) :=
  (2*(π:ℂ))⁻¹ * ∫ u, leading s u * (line u)^j * (s:ℂ)^k / (line u)^2

private lemma ray_int (k : ℕ) :
    IntegrableOn (fun s : ℝ => s^k * exp (-s)) (Ioi (0:ℝ)) := by
  simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (s := (k:ℝ)) (p := 1) (b := 1)
    (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by norm_num) (by norm_num)

private lemma integrand_norm (j k : ℕ) (s u : ℝ) :
    ‖integrand j k s u‖ = |s|^k * exp (-s) * (‖kernel j 0 u‖ / (1+u^2)) := by
  simp only [integrand, kernel, norm_div, norm_mul, norm_pow, leading_norm, Complex.norm_real,
    Real.norm_eq_abs, neg_zero, zero_add]
  rw [line_norm_sq,exp_add]
  ring

private lemma integrand_int (j k : ℕ) :
    Integrable (Function.uncurry (integrand j k)) ((volume.restrict (Ioi 0)).prod volume) := by
  have h := (ray_int k).norm.mul_prod (kernel_int j 0).norm
  refine h.mono' ?_ ?_
  · have hn : Continuous (fun p : ℝ × ℝ =>
        leading p.1 p.2 * (line p.2)^j * (p.1:ℂ)^k) := by unfold leading line; fun_prop
    have hd : Continuous (fun p : ℝ × ℝ => (line p.2)^2) := by unfold line; fun_prop
    exact (hn.div hd (fun p => pow_ne_zero _ (line_ne p.2))).aestronglyMeasurable
  refine ae_of_all _ fun ⟨s,u⟩ => ?_
  change ‖integrand j k s u‖ ≤ ‖s^k*exp (-s)‖ * ‖kernel j 0 u‖
  rw [integrand_norm,norm_mul,norm_pow,Real.norm_eq_abs,
    Real.norm_of_nonneg (exp_pos _).le]
  exact mul_le_mul_of_nonneg_left (div_le_self (norm_nonneg _) (by nlinarith)) (by positivity)

theorem monomialMode_int (j k : ℕ) : IntegrableOn (monomialMode j k) (Ioi 0) :=
  (integrand_int j k).integral_prod_left.const_mul _

private def rayValue (j k : ℕ) (u : ℝ) := ∫ s in Ioi (0:ℝ), integrand j k s u

private lemma monomial_fubini (j k : ℕ) :
    (∫ s in Ioi (0:ℝ), monomialMode j k s) = (2*(π:ℂ))⁻¹ * ∫ u, rayValue j k u := by
  rw [show monomialMode j k = fun s => (2*(π:ℂ))⁻¹ * ∫ u, integrand j k s u from rfl,
    integral_const_mul,integral_integral_swap (integrand_int j k)]
  rfl

private lemma rayValue_succ (j k : ℕ) (u : ℝ) :
    rayValue (j+1) (k+1) u = ((k:ℂ)+1) * rayValue j k u := by
  let f := fun j k (s : ℝ) => integrand j k s u
  have hi (j k : ℕ) : IntegrableOn (f j k) (Ioi 0) := by
    refine ((ray_int k).norm.mul_const (‖kernel j 0 u‖ / (1+u^2))).mono'
      (by unfold f integrand leading; fun_prop) (ae_of_all _ fun s => ?_)
    rw [show f j k s = _ from rfl, integrand_norm, norm_mul, norm_pow, Real.norm_eq_abs,
      Real.norm_of_nonneg (exp_pos _).le]
  have hlim : Tendsto (f j (k+1)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have ht := (tendsto_pow_mul_exp_neg_atTop_nhds_zero (k+1)).mul_const
      (‖kernel j 0 u‖ / (1+u^2))
    rw [zero_mul] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs
    simp only [f,integrand_norm,abs_of_nonneg hs]
  have hd (s : ℝ) (_ : s ∈ Ici (0:ℝ)) : HasDerivAt (f j (k+1))
      (((k:ℂ)+1)*f j k s - f (j+1) (k+1) s) s := by
    have hs := (hasDerivAt_id' s).ofReal_comp
    have he := (((hasDerivAt_id' s).neg.ofReal_comp.const_mul (line u)).add_const
      ((line u)^2 / 2)).cexp
    convert (((he.mul_const ((line u)^j)).mul (hs.pow (k+1))).div_const ((line u)^2)) using 1
    · rfl
    simp only [f,integrand,leading,Pi.pow_apply,Pi.neg_apply,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,Complex.ofReal_neg,
      Complex.ofReal_one,pow_succ]
    ring
  have hx := integral_Ioi_of_hasDerivAt_of_tendsto' hd
    (((hi j k).const_mul ((k:ℂ)+1)).sub (hi (j+1) (k+1))) hlim
  rw [integral_sub ((hi j k).const_mul _) (hi (j+1) (k+1)), integral_const_mul,
    show f j (k+1) 0 = 0 by simp [f,integrand], sub_zero, sub_eq_zero] at hx
  exact hx.symm

private lemma monomial_step (j k : ℕ) :
    2 * (∫ s in Ioi (0:ℝ), monomialMode (j+1) (k+1) s) =
      ((k:ℂ)+1) * (2 * ∫ s in Ioi (0:ℝ), monomialMode j k s) := by
  rw [monomial_fubini, monomial_fubini]
  simp_rw [rayValue_succ,integral_const_mul]
  ring

/-- Weight of `z^j s^k` on the vertical line, with the two powers from
the denominator included in the index. -/
def monomialWeight (j k : ℕ) : ℝ :=
  let q := (k+2-j)/2
  if j ≤ k+2 then k.factorial / ((2:ℝ)^q * q.factorial) else 0

private lemma weight_step (j k : ℕ) :
    monomialWeight (j+1) (k+1) = (k+1:ℝ)*monomialWeight j k := by
  simp only [monomialWeight, show k+1+2-(j+1) = k+2-j by omega,
    show j+1 ≤ k+1+2 ↔ j ≤ k+2 by omega, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_succ, mul_ite, mul_zero, mul_div_assoc]

private lemma moment_even (n : ℕ) :
    AngularCoefficient.moment (2*n) = ((2*n).factorial:ℝ)/(2^n*n.factorial) := by
  induction n with
  | zero => simp [AngularCoefficient.moment]
  | succ n ih =>
    rw [Nat.mul_succ, AngularCoefficient.moment, ih, Nat.factorial_succ,
      Nat.factorial_succ (2*n), Nat.factorial_succ n, pow_succ]
    push_cast
    have hf := Nat.factorial_pos n
    field_simp
    ring

private lemma weight_two (k : ℕ) (h : Even k) :
    monomialWeight 2 k = AngularCoefficient.moment k := by
  obtain ⟨q,hq⟩ := h
  rw [hq,← two_mul,moment_even]
  simp [monomialWeight]

/-- Above the two poles these are the usual Hermite modes. -/
theorem monomialMode_add_two (i k : ℕ) : monomialMode (i+2) k = mode i k := by
  funext s
  have he (u : ℝ) : leading s u * (line u)^(i+2) * (s:ℂ)^k / (line u)^2 =
      kernel i s u * (s:ℂ)^k := by
    rw [div_eq_iff (pow_ne_zero _ (line_ne _)),kernel,pow_add]
    ring
  unfold monomialMode mode contour
  simp_rw [he]
  rw [integral_mul_const,mul_assoc]

private lemma monomial_two (k : ℕ) (h : Even k) :
    2 * (∫ s in Ioi (0:ℝ), monomialMode 2 k s) = (monomialWeight 2 k : ℂ) := by
  rw [monomialMode_add_two 0,funext (mode_zero k),integral_complex_ofReal,weight_two k h,
    ← half_moment k h]
  push_cast
  rfl

private lemma contour_odd (n : ℕ) (h : Odd n) : contour n 0 = 0 := by
  obtain ⟨q,rfl⟩ := h
  induction q with
  | zero => simpa using contour_rec 0 0
  | succ q ih =>
    rw [Nat.mul_succ,contour_rec,show 2*q+2-1 = 2*q+1 by omega,ih]
    simp

private lemma monomial_boundary (j : ℕ) (h : Odd j) :
    (∫ s in Ioi (0:ℝ), monomialMode (j+3) 0 s) = 0 := by
  have he (u : ℝ) : rayValue (j+3) 0 u = kernel j 0 u := by
    have hx (s : ℝ) : integrand (j+3) 0 s =
        fun u => Complex.exp (-line u * s) * (kernel j 0 u * line u) := by
      funext v
      simp only [integrand,kernel,leading,Complex.ofReal_zero,neg_zero,mul_zero,zero_add,
        pow_zero,mul_one,Complex.ofReal_neg]
      rw [div_eq_iff (pow_ne_zero _ (line_ne _)),pow_add,
        show line v * -(s:ℂ) = -line v * s by ring, Complex.exp_add]
      ring
    unfold rayValue
    simp_rw [hx]
    rw [integral_mul_const,integral_exp_mul_complex_Ioi (by simp [line])]
    simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero,neg_div_neg_eq]
    field_simp [line_ne]
  rw [monomial_fubini]
  simp_rw [he]
  exact contour_odd _ h

private lemma monomial_zero (k : ℕ) (h : Even k) :
    2 * (∫ s in Ioi (0:ℝ), monomialMode 0 k s) = (monomialWeight 0 k : ℂ) := by
  have he := monomial_two (k+1+1) (by rw [Nat.even_iff] at *; omega)
  rw [monomial_step 1, monomial_step 0, weight_step 1, weight_step 0] at he
  simp only [Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_mul,Complex.ofReal_natCast] at he
  have hn (n : ℕ) : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  exact mul_left_cancel₀ (hn k) (mul_left_cancel₀ (hn (k+1)) he)

/-- The scalar test of `z^j s^k`, without assuming divisibility by `z²`.
Paper: A single scalar test for all mixed traces, equation (7). -/
theorem monomial_weight (j k : ℕ) (h : Even (j+k)) :
    2 * (∫ s in Ioi (0:ℝ), monomialMode j k s) = (monomialWeight j k : ℂ) := by
  induction j generalizing k with
  | zero => exact monomial_zero k (by simpa using h)
  | succ j ih =>
    cases k with
    | succ k =>
      have he : Even (j+k) := by rw [Nat.even_iff] at *; omega
      rw [monomial_step,ih _ he,weight_step]
      push_cast
      rfl
    | zero =>
      match j with
      | 0 => contradiction
      | 1 => exact monomial_two 0 (by decide)
      | i+2 =>
        have hi : Odd i := by rw [Nat.odd_iff, Nat.even_iff] at *; omega
        rw [monomial_boundary i hi,mul_zero]
        simp [monomialWeight]

/-! ## Scalar test on finite polynomials -/

/-- The scalar functional applied to the even signed correction. -/
def scalarTest (W : ℂ → ℂ → ℂ) : ℂ :=
  2 * (∫ s in Ioi (0:ℝ), (2*(π:ℂ))⁻¹ * ∫ u, leading s u * W (line u) s / (line u)^2)

/-- A triple `(c,j,k)` contributes `c z^j s^k`, before division by the pole. -/
def testPolynomial (L : List (ℂ × ℕ × ℕ)) (z s : ℂ) :=
  (L.map fun c => c.1 * z^c.2.1 * s^c.2.2).sum

/-- Scale the coefficients of a scalar test, keeping both degrees unchanged. -/
def withScale (c : ℂ) (L : List (ℂ × ℕ × ℕ)) :=
  L.map fun t => (c * t.1,t.2)

theorem scaled_eval (c z s : ℂ) (L : List (ℂ × ℕ × ℕ)) :
    testPolynomial (withScale c L) z s = c * testPolynomial L z s := by
  simp only [testPolynomial,withScale,List.map_map,Function.comp_def,mul_assoc,List.sum_map_mul_left]

theorem scaled_bound (c : ℂ) (L : List (ℂ × ℕ × ℕ)) :
    ((withScale c L).map fun t => ‖t.1‖).sum = ‖c‖ * (L.map fun t => ‖t.1‖).sum := by
  simp only [withScale,List.map_map,Function.comp_def,norm_mul,List.sum_map_mul_left]

theorem scalarTest_const_mul (c : ℂ) (W : ℂ → ℂ → ℂ) :
    scalarTest (fun z s => c * W z s) = c * scalarTest W := by
  unfold scalarTest
  simp_rw [mul_left_comm (leading _ _) c, mul_div_assoc c,
    integral_const_mul c, mul_left_comm (2*(π:ℂ))⁻¹ c, integral_const_mul c]
  ring

theorem monomialKernel_int (j k : ℕ) (s : ℝ) :
    Integrable (fun u => leading s u * (line u)^j * (s:ℂ)^k / (line u)^2) := by
  have h : Continuous (fun u => kernel j s u * (s:ℂ)^k) := by unfold kernel leading line; fun_prop
  have hd : Continuous (fun u => (line u)^2) := by unfold line; fun_prop
  refine ((kernel_int j s).mul_const ((s:ℂ)^k)).norm.mono'
    (h.div hd fun u => pow_ne_zero _ (line_ne u)).aestronglyMeasurable ?_
  refine ae_of_all _ fun u => ?_
  rw [norm_div,norm_pow,line_norm_sq]
  exact div_le_self (norm_nonneg _) (by nlinarith)

def testSeries (L : List (ℂ × ℕ × ℕ)) (s : ℝ) :=
  (L.map fun c => c.1 * monomialMode c.2.1 c.2.2 s).sum

theorem testPolynomial_integral (L : List (ℂ × ℕ × ℕ)) (s : ℝ) :
    Integrable (fun u => leading s u * testPolynomial L (line u) s / (line u)^2) ∧
    (2*(π:ℂ))⁻¹ * (∫ u, leading s u * testPolynomial L (line u) s / (line u)^2) =
      testSeries L s := by
  induction L with
  | nil => simp [testPolynomial,testSeries]
  | cons c L ih =>
    have he (u : ℝ) : leading s u * testPolynomial (c::L) (line u) s / (line u)^2 =
        c.1 * integrand c.2.1 c.2.2 s u + leading s u * testPolynomial L (line u) s / (line u)^2 := by
      simp only [testPolynomial,List.map_cons,List.sum_cons,integrand]
      ring
    have hi : Integrable (fun u => c.1 * integrand c.2.1 c.2.2 s u) :=
      (monomialKernel_int _ _ _).const_mul _
    simp_rw [he]
    refine ⟨hi.add ih.1,?_⟩
    rw [integral_add hi ih.1,mul_add,ih.2,integral_const_mul]
    simp only [testSeries,List.map_cons,List.sum_cons,monomialMode,integrand]
    ring

theorem testSeries_integrable (L : List (ℂ × ℕ × ℕ)) {μ : Measure ℝ}
    (h : ∀ t ∈ L, Integrable (monomialMode t.2.1 t.2.2) μ) : Integrable (testSeries L) μ := by
  induction L with
  | nil => unfold testSeries; simp
  | cons c L ih =>
    rw [show testSeries (c::L) =
      fun s => c.1 * monomialMode c.2.1 c.2.2 s + testSeries L s by funext; simp [testSeries]]
    exact ((h c (by simp)).const_mul _).add (ih fun t ht => h t (List.mem_cons_of_mem _ ht))

theorem testSeries_int (L : List (ℂ × ℕ × ℕ)) : IntegrableOn (testSeries L) (Ioi 0) :=
  testSeries_integrable L fun _ _ => monomialMode_int _ _

/-- Evaluate an even polynomial without requiring a common factor of `z²`.
Paper: A single scalar test for all mixed traces, equation (7). -/
theorem scalarTest_polynomial (L : List (ℂ × ℕ × ℕ)) (h : ∀ c ∈ L, Even (c.2.1 + c.2.2)) :
    scalarTest (testPolynomial L) =
      (L.map fun c => c.1 * (monomialWeight c.2.1 c.2.2 : ℂ)).sum := by
  unfold scalarTest
  simp_rw [fun s => (testPolynomial_integral L s).2]
  induction L with
  | nil => unfold testSeries; simp
  | cons c L ih =>
    rw [show testSeries (c::L) =
      fun s => c.1 * monomialMode c.2.1 c.2.2 s + testSeries L s by funext; simp [testSeries]]
    rw [integral_add ((monomialMode_int _ _).const_mul _) (testSeries_int L),
      integral_const_mul,mul_add,ih (fun x hx => h x (List.mem_cons_of_mem _ hx)),
      List.map_cons,List.sum_cons,mul_left_comm (2:ℂ) c.1,monomial_weight _ _ (h c (by simp))]

/-- The fixed-level correction polynomial before Fourier inversion. -/
def signedPolynomial (b a : ℝ) (z t : ℂ) :=
  2*z^2*(z-2*t)^2 - 8*(b:ℂ)^2*z^2*t^2 +
    ((Real.sqrt 2:ℂ) * b * (a*z + 32/15*z^3 - 32/5*z^2*t + 12/5*z*t^2))^2/2

/-- Restore the two powers omitted in the angular moment table. -/
def signedTerms (b a : ℝ) : List (ℂ × ℕ × ℕ) :=
  (terms b a).map fun t => ((t.1:ℂ),t.2.1+2,t.2.2)

theorem signedPolynomial_eq (b a : ℝ) :
    signedPolynomial b a = testPolynomial (signedTerms b a) := by
  funext z t
  unfold signedPolynomial
  have hr : (↑(Real.sqrt 2):ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  rw [mul_pow ((Real.sqrt 2:ℂ) * b), mul_pow (Real.sqrt 2:ℂ), hr]
  simp only [testPolynomial, signedTerms, terms, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil]
  push_cast
  ring

/-- The actual integral in (8) at the limiting moments (15), including the
factor two from pairing the row signs. -/
theorem signedPolynomial_integral (b a : ℝ) :
    2 * (∫ s in Ioi (0:ℝ), (2*(π:ℂ))⁻¹ *
      ∫ u, leading s u * signedPolynomial b a (line u) s / (line u)^2) =
      ↑(drift b a) := by
  rw [signedPolynomial_eq]
  change scalarTest (testPolynomial (signedTerms b a)) = _
  rw [scalarTest_polynomial]
  · norm_num [signedTerms,terms,monomialWeight,Nat.factorial,drift,weight,AngularCoefficient.moment]
  · norm_num [signedTerms,terms,List.forall_mem_cons,Nat.even_iff]

theorem angularDrift_integral :
    2 * (∫ s in Ioi (0:ℝ), (2*(π:ℂ))⁻¹ *
      ∫ u, leading s u * signedPolynomial (2 * √2 / (3 * π)) 4 (line u) s / (line u)^2) =
      ↑angularDrift :=
  signedPolynomial_integral _ _

end EllipsoidFitting.CriticalCLT.RowVariation
