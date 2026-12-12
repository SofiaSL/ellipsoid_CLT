import roadmap.ellipsoid_clt_row_correction

/-!
# Central transform bound for the incoming rank-one row

The exact scalar correction and the weighted fourth-order trace estimate
give an explicit bound for the central transform expansion. All inputs to
the bound are deterministic matrix, trace and scalar estimates.
-/

noncomputable section
open Matrix MeasureTheory ProbabilityTheory Set
open scoped Matrix Matrix.Norms.L2Operator
namespace EllipsoidFitting.CriticalCLT
namespace RowVariation

variable {d : ℕ}

/-! ## Converting between the normalized probe and the precision matrix -/

/-- The normalized matrix zV − TH for the two quadratic row tests. -/
def argument (X G : Mat d) (T : ℝ) (z : ℂ) :=
  (Real.sqrt d:ℂ)⁻¹ •
    (z • Complex.ofRealHom.mapMatrix X - (T:ℂ) • Complex.ofRealHom.mapMatrix G)

/-- The shift of the constant exponent from completing the square in
the radial variable. -/
def radialShift (d : ℕ) (T : ℝ) : ℂ :=
  radialConstant d T + ((d:ℂ)+1)*precisionShift d T/4 - (d:ℂ)*precisionShift d T/2

private theorem scale_eq (hd : 0 < d) :
    precisionScale d * (Real.sqrt d:ℂ)⁻¹ = 2*(rowScale d:ℂ) := by
  have hD : 0 < (d:ℝ) := by exact_mod_cast hd
  rw [precisionScale,rowScale,Complex.ofReal_inv,Complex.ofReal_mul,Complex.ofReal_natCast]
  have hb : (Real.sqrt 2:ℂ)^2 = 2 := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]; norm_num
  have hs : (Real.sqrt d:ℂ)^2 = d := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by positivity)]; norm_cast
  have h₁ : (Real.sqrt 2:ℂ) ≠ 0 := by exact_mod_cast (by positivity : Real.sqrt 2 ≠ 0)
  have h₂ : (Real.sqrt d:ℂ) ≠ 0 := by exact_mod_cast (by positivity : Real.sqrt d ≠ 0)
  have h₃ : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp
  rw [hb,hs]
  ring

theorem argument_precision (hd : 0 < d) (X G : Mat d) (T : ℝ) (z : ℂ) :
    1 - precision (realPrecision X G T z) (imagPrecision X z) =
      precisionScale d • argument X G T z - precisionShift d T • (1:CMat d) := by
  rw [argument,smul_smul,scale_eq hd]
  ext i j
  simp only [precision,realPrecision,imagPrecision,precisionShift,RingHom.mapMatrix_apply,
    Matrix.map_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
    show ∀ x : ℝ, Complex.ofRealHom x = x from fun _ => rfl]
  simp only [Matrix.one_apply]
  push_cast
  conv_rhs => rw [← Complex.re_add_im z]
  split_ifs <;> push_cast <;> ring

private theorem coe_trace (X : Mat d) :
    (Complex.ofRealHom.mapMatrix X).trace = (X.trace:ℂ) := by
  simp [trace,Complex.ofReal_sum]

theorem tiltConstant_eq (hd : 0 < d) (X G : Mat d) (T : ℝ) (z : ℂ) :
    tiltConstant X G T z = logBase (argument X G T z) T + radialShift d T := by
  simp only [tiltConstant, logBase, argument, radialShift,trace_smul,
    trace_sub,coe_trace,smul_eq_mul]
  rw [← mul_assoc _ (Real.sqrt d:ℂ)⁻¹,mul_assoc _ (precisionScale d),scale_eq hd]
  push_cast
  ring

/-- Inputs to the quartic approximation. The last two bounds are the
pure and directional Taylor-remainder tests from the typical-data event. -/
structure TraceBounds (A H Y : CMat d) (T r a b : ℝ) : Prop where
  argument_eq : precisionScale d • A = H+Y
  probe : ‖H‖ ≤ r
  test : ‖Y‖ ≤ r
  shift : ‖precisionShift d T‖ ≤ r^2
  shifted : ‖H-precisionShift d T • (1:CMat d)‖ ≤ r
  total : ‖H-precisionShift d T • (1:CMat d)+Y‖ ≤ r
  small : r < 1/2
  pure : ‖pureTail H (precisionShift d T)‖ ≤ a
  linear : ‖(Y*resolventRemainder H (precisionShift d T)).trace‖ ≤ b

theorem baseExponent_bound (hd : 0 < d) {X G : Mat d} {T : ℝ} {z : ℂ}
    {H Y : CMat d} {r a b : ℝ} (h : TraceBounds (argument X G T z) H Y T r a b) :
    ‖baseExponent X G T z - (quarticLog (argument X G T z) T + radialShift d T)‖ ≤
      (a+b+16*((d:ℝ)*r^3*‖Y‖^2))/2 := by
  rw [baseExponent,argument_precision hd,tiltConstant_eq hd,add_right_comm,add_sub_add_right_eq_sub]
  exact quarticLog_bound hd _ _ h.argument_eq h.probe h.test h.shift h.shifted h.total
    h.small.le h.pure h.linear

/-! ## Combining scalar integration with the quartic estimate -/

/-- The second-order approximation in (6), in complex scalars. -/
def centralApprox (A : CMat d) (T : ℝ) : ℂ :=
  Complex.exp (angularJ A T) * (1 + angularP A T / (Real.sqrt d:ℂ) +
    (angularR A T + (angularP A T)^2/2)/d)

/-- Error that remains in the radial coefficient after cancellation
of its leading mean and variance with the deterministic shift. -/
def radialError (A S : CMat d) (T : ℝ) : ℂ :=
  radialShift d T + radialCoefficient S (rowScale d*T) (radialCenter d) +
      (T:ℂ)^2*(tau A)^2/(2*d)

theorem radialCoefficient_bound {S : CMat d} {q r R e : ℝ} (h : ScalarBounds S q r R e) :
    ‖radialCoefficient S q r‖ ≤ 2*e^2 := by
  have hu : ‖scalarFirst S q r‖ ≤ e :=
    (le_mul_of_one_le_left (norm_nonneg _) h.radius).trans h.first
  have hv : ‖scalarSecond S q‖ ≤ e^2 :=
    (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ h.radius)).trans h.second
  unfold radialCoefficient
  refine (norm_add_le _ _).trans ?_
  rw [norm_div,norm_pow,Complex.norm_ofNat]
  linarith [pow_le_pow_left₀ (norm_nonneg _) hu 2,sq_nonneg e]

private theorem corrected_exp (w c : ℂ) {e : ℝ} (he : e ≤ 1/3) (he0 : 0 ≤ e)
    (hc : ‖c‖ ≤ 2*e^2) :
    ‖Complex.exp w * (1+c) - Complex.exp (w+c)‖ ≤ Real.exp w.re * (2*e^3) := by
  rw [Complex.exp_add, ← mul_sub, norm_mul,Complex.norm_exp,norm_sub_rev,← sub_sub]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  refine (Complex.norm_exp_sub_one_sub_id_le (by nlinarith : ‖c‖ ≤ 1)).trans
    ((pow_le_pow_left₀ (norm_nonneg _) hc 2).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_right he (show 0 ≤ e^3 by positivity),
    show 0 ≤ e^3 by positivity]

private theorem approximation_exp (A : CMat d) (T : ℝ) (w : ℂ) {e : ℝ}
    (he : e ≤ 1/3) (hp : ‖angularP A T / (Real.sqrt d:ℂ)‖ ≤ e)
    (hr : ‖angularR A T / (d:ℂ)‖ ≤ e^2)
    (hw : ‖w-angularJ A T - (angularP A T / (Real.sqrt d:ℂ) + angularR A T / d)‖ ≤ e^3) :
    ‖Complex.exp w - centralApprox A T‖ ≤ Real.exp (angularJ A T).re * (32*e^3) := by
  have h := exp_quadratic_error he hp hr hw
  have heq : Complex.exp w = Complex.exp (angularJ A T) * Complex.exp (w-angularJ A T) := by
    rw [← Complex.exp_add,add_sub_cancel]
  rw [heq,centralApprox,← mul_sub,norm_mul,Complex.norm_exp]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rw [div_pow,← Complex.ofReal_pow,Real.sq_sqrt (by positivity),Complex.ofReal_natCast,
    show 1 + angularP A T / (Real.sqrt d:ℂ) + angularR A T / d +
        (angularP A T)^2 / d / 2 =
      1 + angularP A T / (Real.sqrt d:ℂ) + (angularR A T + (angularP A T)^2/2) / d by ring] at h
  exact h

/-- A quantitative central estimate, with the determinant at the real
tilt appearing only in the exponentially small scalar tail.
Paper: Successive sections, Section 3, central transform expansion (6). -/
theorem rowTilt_expansion (hd : 0 < d) (X G : Mat d) (T : ℝ) (z : ℂ)
    (hX : X.IsHermitian) (hA : (realPrecision X G T z).PosDef)
    {S : CMat d} (hs : precision (realPrecision X G T z) (imagPrecision X z) * S = 1)
    {H Y : CMat d} {r a b R e : ℝ}
    (ht : TraceBounds (argument X G T z) H Y T r a b)
    (hc : ScalarBounds S (rowScale d*T) (radialCenter d) R e)
    (hp : ‖angularP (argument X G T z) T / (Real.sqrt d:ℂ)‖ ≤ e)
    (hr : ‖angularR (argument X G T z) T / (d:ℂ)‖ ≤ e^2)
    (he : (a+b+16*((d:ℝ)*r^3*‖Y‖^2))/2 + ‖radialError (argument X G T z) S T‖ ≤ e^3) :
    let A := argument X G T z
    ‖rowTilt X G T z - centralApprox A T‖ ≤
      Real.exp (tiltConstant X G T z).re * ‖gaussianTransform (realPrecision X G T z) 0‖ *
        (2*Real.exp (-R^2/2)) + Real.exp (baseExponent X G T z).re *
          (34*e^3 + 21*Real.exp (-R^2/4)) + Real.exp (angularJ A T).re * (32*e^3) := by
  intro A
  let w := baseExponent X G T z
  let c := radialCoefficient S (rowScale d*T) (radialCenter d)
  have hn : ‖1 - precision (realPrecision X G T z) (imagPrecision X z)‖ < 1/2 := by
    rw [argument_precision hd,ht.argument_eq,add_sub_right_comm]
    exact ht.total.trans_lt ht.small
  have hw : ‖w+c-angularJ A T - (angularP A T / (Real.sqrt d:ℂ) + angularR A T / d)‖ ≤ e^3 := by
    rw [show w+c-angularJ A T - (angularP A T / (Real.sqrt d:ℂ) + angularR A T / d) =
        (w-(quarticLog A T + radialShift d T)) + radialError A S T by
      unfold quarticLog radialError c; ring]
    exact (norm_add_le _ _).trans ((add_le_add (baseExponent_bound hd ht) le_rfl).trans he)
  have h1 := rowTilt_corrected hd X G T z hX hA hn hs hc
  have h2 := corrected_exp w c hc.small ((norm_nonneg _).trans hp) (radialCoefficient_bound hc)
  have h3 := approximation_exp A T (w+c) hc.small hp hr hw
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Complex.exp (w+c)) _).trans (add_le_add ?_ h3)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Complex.exp w*(1+c)) _).trans
    ((add_le_add h1 h2).trans_eq ?_)
  unfold w
  ring


/-! ## The radial cancellation in terms of covariance traces -/

/-- Mean of the normalized centered chi-square under the complex tilt. -/
def covarianceMean (S : CMat d) := (S.trace - d) / (Real.sqrt (2*d):ℂ)

private theorem radial_algebra (b k D c t a w y : ℂ) (hb : b^2 = 2) (hk : k^2 = 2*D)
    (hn : D ≠ 0) :
    let m := (w-D)/k
    let q := (b*D)⁻¹*t
    q^2*((D+c)^2-D*c^2)/2 + (D+1)*(t^2/D)/4-D*(t^2/D)/2 +
      (-q^2*y + (Complex.I*q*(w-(D+c)))^2/2) + t^2*a^2/(2*D) =
      t^2/(2*D) * (1-y/D + (a-m)*(a+m) + 2*c*m/k - (c-1)^2/2) := by
  have hb' : b ≠ 0 := by intro e; simp [e] at hb
  have hk' : k ≠ 0 := by intro e; simp [e,hn] at hk
  dsimp only
  rw [mul_pow (Complex.I * _), mul_pow Complex.I,Complex.I_sq]
  field_simp
  ring_nf
  simp only [hb,hk]
  ring

/-- The leading conditional mean cancels the last term in R. The only
remaining matrix estimates concern the first two traces of the covariance.
Paper: Successive sections, Section 3, factor remaining after B in (6). -/
theorem radialError_eq (hd : 0 < d) (A S : CMat d) (T : ℝ) :
    let c := (1-4/(d:ℂ))
    let m := covarianceMean S
    radialError A S T = (T:ℂ)^2/(2*d) *
      (1-tau (S^2) + (tau A-m)*(tau A+m) + 2*c*m/(Real.sqrt (2*d):ℂ) - (c-1)^2/2) := by
  have hb : (Real.sqrt 2:ℂ)^2 = 2 := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]; norm_num
  have hk : (Real.sqrt (2*d):ℂ)^2 = 2*d := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by positivity)]; push_cast; rfl
  have hn : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  dsimp only
  unfold radialError radialShift radialConstant radialCoefficient precisionShift
    scalarFirst scalarSecond rowScale radialCenter covarianceMean tau
  push_cast
  exact radial_algebra _ _ _ _ _ _ _ _ hb hk hn

theorem radialError_bound (hd : 0 < d) (A S : CMat d) (T : ℝ)
    {a b c : ℝ} (hm : ‖tau A - covarianceMean S‖ ≤ a)
    (hv : ‖1 - tau (S^2)‖ ≤ b) (hu : ‖covarianceMean S‖ ≤ c) :
    ‖radialError A S T‖ ≤ T^2/(2*d) *
      (b + a*(‖tau A‖+c) + 2*‖1-4/(d:ℂ)‖*c / Real.sqrt (2*d) + (4/(d:ℝ))^2/2) := by
  rw [radialError_eq hd,norm_mul]
  simp only [norm_div,norm_pow,norm_mul,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Complex.norm_ofNat,Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (norm_sub_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hv ?_)) ?_)) ?_)
  · rw [norm_mul]
    exact mul_le_mul hm ((norm_add_le _ _).trans (add_le_add le_rfl hu)) (norm_nonneg _)
      ((norm_nonneg _).trans hm)
  · simp only [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_ofNat,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    gcongr
  · rw [sub_right_comm,sub_self,zero_sub,norm_div,norm_pow,norm_neg,norm_div,
      Complex.norm_ofNat,Complex.norm_natCast,Complex.norm_ofNat]
end RowVariation
end EllipsoidFitting.CriticalCLT
