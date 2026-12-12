import roadmap.ellipsoid_clt_row_determinant

/-!
# One-dimensional Gaussian representation of the tilted row

Completing the square in the radius and inserting a scalar normal
characteristic function changes the remaining quartic correction into
an imaginary multiple of the identity in the precision matrix.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Real
open scoped Matrix
namespace EllipsoidFitting.CriticalCLT
namespace RowVariation

open TighterWindow

variable {d : ℕ}

/-! ## A radial damping factor as a mixture over complex precisions -/

/-- Gaussian transform with precision A + i B. -/
def gaussianTransform (A B : Mat d) :=
  ∫ g, quadExp A B g ∂standardPointLaw d

private theorem quadExp_norm (A B : Mat d) (x : Fin d → ℝ) :
    ‖quadExp A B x‖ = ‖quadExp A 0 x‖ := by
  simp [quadExp, Complex.norm_exp]

theorem gaussianTransform_sq_det {A B : Mat d} (hA : A.PosDef) (hB : B.IsHermitian) :
    gaussianTransform A B ^ 2 * (precision A B).det = 1 := quadExp_sq_det hA hB

theorem gaussianTransform_norm {A B : Mat d} (hA : A.PosDef) (hB : B.IsHermitian) :
    ‖gaussianTransform A B‖^2 * ‖(precision A B).det‖ = 1 := by
  simpa only [norm_mul,norm_pow,norm_one] using congrArg norm (gaussianTransform_sq_det hA hB)

private def kernel (A B : Mat d) (q r s : ℝ) (x : Fin d → ℝ) :=
  Complex.exp (Complex.I * (q*(x ⬝ᵥ x-r) : ℝ) * s) * quadExp A B x

private theorem kernel_integrable {A : Mat d} (hA : A.PosDef) (B : Mat d) (q r : ℝ) :
    Integrable (fun p : ℝ × (Fin d → ℝ) => kernel A B q r p.1 p.2)
      ((gaussianReal 0 1).prod (standardPointLaw d)) := by
  have hm : Continuous (fun p : ℝ × (Fin d → ℝ) => kernel A B q r p.1 p.2) := by
    unfold kernel quadExp dotProduct mulVec
    fun_prop
  have h0 := quadExp_integrable hA (show (0:Mat d).IsHermitian from Matrix.isHermitian_zero)
  refine (h0.comp_snd (μ := gaussianReal 0 1)).mono hm.aestronglyMeasurable (.of_forall ?_)
  intro p
  simp [kernel,Complex.norm_exp, quadExp_norm]

private theorem scalar_average (A B : Mat d) (q r : ℝ) (x : Fin d → ℝ) :
    (∫ s, kernel A B q r s x ∂gaussianReal 0 1) =
      Complex.exp (-(↑(q*(x ⬝ᵥ x-r) : ℝ) : ℂ)^2/2) * quadExp A B x := by
  unfold kernel
  rw [integral_mul_const]
  have h := complexMGF_id_gaussianReal (μ := 0) (v := 1) (Complex.I * (q*(x ⬝ᵥ x-r) : ℝ))
  simpa only [complexMGF, id_eq,Complex.ofReal_zero,mul_zero,zero_mul,zero_add,NNReal.coe_one,
    Complex.ofReal_one,mul_one,one_mul,mul_pow,Complex.I_sq,neg_one_mul] using
    congrArg (fun y => y * quadExp A B x) h

private theorem kernel_eq (A B : Mat d) (q r s : ℝ) (x : Fin d → ℝ) :
    kernel A B q r s x =
      Complex.exp (-Complex.I * (q*r*s : ℝ)) * quadExp A (B - (2*q*s) • (1:Mat d)) x := by
  unfold kernel quadExp
  rw [← Complex.exp_add,← Complex.exp_add,sub_mulVec, smul_mulVec,one_mulVec,
    dotProduct_sub, dotProduct_smul]
  simp only [smul_eq_mul]
  push_cast
  congr 1
  ring

/-- Integrability of the scalar Gaussian mixture needs only a positive
real precision. -/
theorem scalar_transform_integrable {A : Mat d} (hA : A.PosDef) (B : Mat d) (q r : ℝ) :
    Integrable (fun s : ℝ => Complex.exp (-Complex.I * (q*r*s : ℝ)) *
      gaussianTransform A (B - (2*q*s) • (1:Mat d))) (gaussianReal 0 1) := by
  have h := (kernel_integrable hA B q r).integral_prod_left
  simp_rw [kernel_eq,integral_const_mul] at h
  exact h

theorem scalar_representation {A : Mat d} (hA : A.PosDef) (B : Mat d) (q r : ℝ) :
    (∫ x, Complex.exp (-(↑(q*(x ⬝ᵥ x-r) : ℝ) : ℂ)^2/2) * quadExp A B x ∂standardPointLaw d) =
    ∫ s : ℝ, Complex.exp (-Complex.I * (q*r*s : ℝ)) *
      gaussianTransform A (B - (2*q*s) • (1:Mat d)) ∂gaussianReal 0 1 := by
  simp_rw [← scalar_average]
  rw [← integral_integral_swap (f := kernel A B q r) (kernel_integrable hA B q r)]
  simp_rw [kernel_eq, integral_const_mul]
  rfl

/-! ## Applying the scalar mixture to the rank-one row -/

/-- Scale in the quadratic form of the incoming row divided by d. -/
def rowScale (d : ℕ) := (Real.sqrt 2 * d)⁻¹

/-- Center of the square in the radial correction after absorbing
the leading quadratic tilt into the real precision. -/
def radialCenter (d : ℕ) := (d:ℝ) + (1 - 4 / (d:ℝ))

def radialConstant (d : ℕ) (T : ℝ) :=
  (rowScale d*T)^2 * (radialCenter d ^ 2 - d*(1 - 4 / (d:ℝ))^2)/2

/-- Real precision after absorbing the quadratic part of the radial tilt. -/
def realPrecision (X G : Mat d) (T : ℝ) (z : ℂ) : Mat d :=
  (1+T^2/(d:ℝ)) • (1:Mat d) - (2*rowScale d) • (z.re • X - T • G)

/-- Imaginary precision before the scalar shift. -/
def imagPrecision (X : Mat d) (z : ℂ) : Mat d := (-2*rowScale d*z.im) • X

def tiltConstant (X G : Mat d) (T : ℝ) (z : ℂ) : ℂ :=
  radialConstant d T - (rowScale d*(1-4/(d:ℝ)):ℝ) * (z*X.trace - (T * G.trace:ℝ))

private theorem radial_completed (hd : 0 < d) (T : ℝ) (g : Fin d → ℝ) :
    -T^2 * frobInner (pilotRowDirection g) (pilotRowDirection g) / 2 =
      radialConstant d T - T^2/(d:ℝ)*radiusSq g/2 -
        (rowScale d*T*(radiusSq g-radialCenter d))^2/2 := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hs : rowScale d ^ 2 = (2*(d:ℝ)^2)⁻¹ := by
    rw [rowScale,inv_pow,mul_pow,Real.sq_sqrt (by norm_num)]
  rw [pilotRowDirection_sq,radialConstant,mul_pow,hs,mul_pow,mul_pow,hs]
  unfold radialCenter
  field_simp
  ring

private theorem quadExp_precision (X G : Mat d) (T : ℝ) (z : ℂ) (g : Fin d → ℝ) :
    quadExp (realPrecision X G T z) (imagPrecision X z) g =
      Complex.exp (rowScale d * (z*(g ⬝ᵥ X *ᵥ g : ℝ) - (T*(g ⬝ᵥ G *ᵥ g):ℝ)) -
        (T^2/(d:ℝ)*radiusSq g/2 : ℝ)) := by
  unfold quadExp realPrecision imagPrecision
  simp only [sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul]
  rw [show g ⬝ᵥ g = radiusSq g by simp only [dotProduct,radiusSq,sq]]
  push_cast
  conv_rhs => rw [← Complex.re_add_im z]
  congr 1
  ring

private theorem tilt_integrand (hd : 0 < d) (X G : Mat d) (T : ℝ) (z : ℂ) (g : Fin d → ℝ) :
    Complex.exp (z * rowPair X g + rowWeight G T g) = Complex.exp (tiltConstant X G T z) *
      (Complex.exp (-(↑(rowScale d*T*(g ⬝ᵥ g-radialCenter d):ℝ) : ℂ)^2/2) *
        quadExp (realPrecision X G T z) (imagPrecision X z) g) := by
  have hw : rowWeight G T g = -(T*rowPair G g) +
      (radialConstant d T - T^2/(d:ℝ)*radiusSq g/2 -
        (rowScale d*T*(radiusSq g-radialCenter d))^2/2) := by
    rw [← radial_completed hd, rowWeight]
    ring
  rw [hw,quadExp_precision,← Complex.exp_add,← Complex.exp_add,
    show g ⬝ᵥ g = radiusSq g by simp only [dotProduct,radiusSq,sq]]
  unfold rowPair tiltConstant
  rw [pilotRowDirection_inner,pilotRowDirection_inner,← rowScale]
  push_cast
  congr 1
  ring

/-- Exact formula for the left side of the tilted transform expansion.
The integral is over one independent standard normal, and its integrand
is determined by the complex Gaussian determinant formula.
Paper: Successive sections, Section 3, scalar-normal representation in (6). -/
theorem rowTilt_scalar (hd : 0 < d) (X G : Mat d) (T : ℝ) (z : ℂ)
    (h : (realPrecision X G T z).PosDef) :
    let q := rowScale d * T
    rowTilt X G T z = Complex.exp (tiltConstant X G T z) *
      ∫ s : ℝ, Complex.exp (-Complex.I * (q*radialCenter d*s:ℝ)) *
        gaussianTransform (realPrecision X G T z)
          (imagPrecision X z - (2*q*s) • (1:Mat d)) ∂gaussianReal 0 1 := by
  intro q
  unfold rowTilt tilt
  simp_rw [tilt_integrand hd]
  rw [integral_const_mul,scalar_representation h]

/-! ## Determinant damping along imaginary directions -/

open private RowVariation.precision_congr RowVariation.diagonal_det from
  roadmap.ellipsoid_clt_row_determinant

private theorem precision_factor (A B L : Mat d) (b : Fin d → ℝ)
    (hL : L.det ≠ 0) (hr : Lᵀ * A * L = 1) (hi : Lᵀ * B * L = diagonal b) :
    (precision A B).det = (precision A 0).det * ∏ i, (1 + Complex.I*b i) := by
  have h0 := RowVariation.precision_congr A 0 L
  have h := RowVariation.precision_congr A B L
  simp only [hr,hi,RowVariation.diagonal_det] at h
  simp only [hr,mul_zero,zero_mul,show (precision (1:Mat d) 0).det = 1 by simp [precision]] at h0
  apply mul_left_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hL))
  rw [← mul_assoc, ← h, ← h0,one_mul]

/-- The loss in absolute value is the inverse fourth root of a real
product. This form also applies when the imaginary part is arbitrarily
large in the Fourier inversion integral.
Paper: Successive sections, Section 3, determinant factor for the Fourier tail. -/
theorem gaussianTransform_damping {A B : Mat d} (hA : A.PosDef) (hB : B.IsHermitian) :
    ∃ (L : Mat d) (b : Fin d → ℝ), L.det ≠ 0 ∧ Lᵀ * A * L = 1 ∧
      Lᵀ * B * L = diagonal b ∧
      ‖gaussianTransform A B‖^4 * (∏ i, (1 + b i ^ 2)) = ‖gaussianTransform A 0‖^4 := by
  obtain ⟨L,b,hL,hr,hi⟩ := complex_diagonalization hA hB
  refine ⟨L,b,hL,hr,hi,?_⟩
  have h0 := gaussianTransform_norm hA (show (0:Mat d).IsHermitian from Matrix.isHermitian_zero)
  have h := gaussianTransform_norm hA hB
  rw [precision_factor A B L b hL hr hi, norm_mul, mul_comm ‖(precision A 0).det‖,
    ← mul_assoc] at h
  have hn : ‖(precision A 0).det‖ ≠ 0 := by intro e; simp [e] at h0
  have he := congrArg (fun x : ℝ => x^2) (mul_right_cancel₀ hn (h.trans h0.symm))
  have hh (i : Fin d) : ‖1+Complex.I*(b i:ℂ)‖^2 = 1+b i^2 := by
    rw [Complex.sq_norm]
    simp [Complex.normSq_apply, sq]
  simpa only [mul_pow,norm_prod,← Finset.prod_pow,hh,← pow_mul] using he

theorem gaussianTransform_bound (A B : Mat d) :
    ‖gaussianTransform A B‖ ≤ ‖gaussianTransform A 0‖ := by
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp_rw [quadExp_norm]
  have he (x : Fin d → ℝ) : quadExp A 0 x =
      (Real.exp ((x ⬝ᵥ x)/2):ℂ) * (Real.exp (-(x ⬝ᵥ A *ᵥ x)/2):ℂ) := by
    rw [← Complex.ofReal_mul,← Real.exp_add,Complex.ofReal_exp]
    simp only [quadExp,zero_mulVec,dotProduct_zero,Complex.ofReal_zero,mul_zero,sub_zero]
    push_cast
    congr 1
    ring
  unfold gaussianTransform
  simp_rw [he,← Complex.ofReal_mul,Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
  rw [integral_complex_ofReal, Complex.norm_real,
    Real.norm_of_nonneg (integral_nonneg (fun _ => by positivity))]

theorem shifted_imaginary_hermitian {X : Mat d} (hX : X.IsHermitian) (z : ℂ) (w : ℝ) :
    (imagPrecision X z - w • (1:Mat d)).IsHermitian :=
  (hX.smul (by exact IsSelfAdjoint.all _)).sub
    (Matrix.isHermitian_one.smul (by exact IsSelfAdjoint.all _))

/-! ## Truncation in the auxiliary normal variable -/

open Set

theorem normal_tail {R : ℝ} (hR : 0 ≤ R) :
    (gaussianReal 0 1).real (Icc (-R) R)ᶜ ≤ 2 * Real.exp (-R^2/2) := by
  let μ := gaussianReal 0 1
  have hu := measure_ge_le_exp_mul_mgf (μ := μ) (X := id) R hR
    (integrable_exp_mul_gaussianReal _)
  have hl := measure_le_le_exp_mul_mgf (μ := μ) (X := id) (-R) (neg_nonpos.mpr hR)
    (integrable_exp_mul_gaussianReal _)
  have he : (Icc (-R) R)ᶜ ⊆ {s | R ≤ id s} ∪ {s | id s ≤ -R} := by
    intro s hs
    simp only [Set.mem_compl_iff,Set.mem_Icc,Set.mem_union,Set.mem_ofPred_eq,id_eq] at *
    grind
  refine (measureReal_mono he).trans ((measureReal_union_le _ _).trans
    ((add_le_add hu hl).trans_eq ?_))
  unfold μ
  rw [mgf_id_gaussianReal]
  simp only [NNReal.coe_one,zero_mul,zero_add,one_mul,neg_neg,← Real.exp_add]
  ring_nf

theorem scalar_transform_tail {A : Mat d} (hA : A.PosDef) (B : Mat d) (q r : ℝ)
    {R : ℝ} (hR : 0 ≤ R) :
    let f := fun s : ℝ => Complex.exp (-Complex.I * (q*r*s:ℝ)) *
        gaussianTransform A (B - (2*q*s) • (1:Mat d))
    ‖(∫ s, f s ∂gaussianReal 0 1) - ∫ s in Icc (-R) R, f s ∂gaussianReal 0 1‖ ≤
      ‖gaussianTransform A 0‖ * (2 * Real.exp (-R^2/2)) := by
  intro f
  rw [← setIntegral_compl measurableSet_Icc (scalar_transform_integrable hA B q r)]
  refine (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) ?_).trans
    (mul_le_mul_of_nonneg_left (normal_tail hR) (norm_nonneg (gaussianTransform A 0)))
  intro s _
  simp only [norm_mul,Complex.norm_exp,Complex.mul_re,Complex.neg_re,Complex.I_re,
    neg_zero,zero_mul,Complex.ofReal_im,mul_zero,sub_zero,Real.exp_zero,one_mul]
  exact gaussianTransform_bound _ _

/-- The scalar integral can be truncated with a uniform error depending
only on the determinant of the real precision, for all imaginary directions.
Paper: Successive sections, Section 3, omitted scalar Gaussian tail. -/
theorem rowTilt_scalar_tail (hd : 0 < d) (X G : Mat d) (T : ℝ) (z : ℂ)
    (h : (realPrecision X G T z).PosDef) {R : ℝ} (hR : 0 ≤ R) :
    let q := rowScale d * T
    ‖rowTilt X G T z - Complex.exp (tiltConstant X G T z) *
      ∫ s in Icc (-R) R, Complex.exp (-Complex.I * (q*radialCenter d*s:ℝ)) *
        gaussianTransform (realPrecision X G T z)
          (imagPrecision X z - (2*q*s) • (1:Mat d)) ∂gaussianReal 0 1‖ ≤
      Real.exp (tiltConstant X G T z).re *
        (‖gaussianTransform (realPrecision X G T z) 0‖ * (2 * Real.exp (-R^2/2))) := by
  intro q
  rw [rowTilt_scalar hd X G T z h, ← mul_sub, norm_mul,Complex.norm_exp]
  exact mul_le_mul_of_nonneg_left (scalar_transform_tail h _ _ _ hR) (Real.exp_pos _).le

end RowVariation
end EllipsoidFitting.CriticalCLT
