import roadmap.ellipsoid_clt_row_fourier

/-!
# Gaussian integration at a complex symmetric precision

A real congruence simultaneously turns the positive definite real part into
the identity and diagonalizes the imaginary part. A product of scalar
Gaussian integrals then gives the determinant identity without making
a choice of square root of the determinant.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Real
open scoped Matrix
namespace EllipsoidFitting.CriticalCLT
namespace RowVariation

variable {d : ℕ}

/-! ## Simultaneous diagonalization by congruence -/

private theorem diagonalize {A : Mat d} (h : A.IsHermitian) :
    let U : Mat d := h.eigenvectorUnitary
    Uᵀ * U = 1 ∧ Uᵀ * A * U = diagonal h.eigenvalues := by
  intro U
  constructor
  · simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using Unitary.coe_star_mul_self h.eigenvectorUnitary
  · simpa only [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def, RCLike.ofReal_real_eq_id,
      id_eq] using h.conjStarAlgAut_star_eigenvectorUnitary

private theorem whiten {A : Mat d} (hA : A.PosDef) :
    ∃ L : Mat d, Lᵀ * A * L = 1 := by
  let h := hA.isHermitian
  let U : Mat d := h.eigenvectorUnitary
  let D : Mat d := diagonal (fun i => (√(h.eigenvalues i))⁻¹)
  refine ⟨U * D, ?_⟩
  have hdiag : Uᵀ * A * U = diagonal h.eigenvalues := (diagonalize h).2
  rw [transpose_mul, Matrix.mul_assoc Dᵀ, ← Matrix.mul_assoc _ _ D,
    Matrix.mul_assoc Dᵀ, hdiag]
  unfold D
  rw [diagonal_transpose,diagonal_mul_diagonal,diagonal_mul_diagonal]
  change diagonal _ = diagonal (fun _ => (1:ℝ))
  congr 1
  ext i
  have hi : 0 < h.eigenvalues i := hA.eigenvalues_pos i
  field_simp
  nlinarith [Real.sq_sqrt hi.le]

theorem complex_diagonalization {A B : Mat d} (hA : A.PosDef) (hB : B.IsHermitian) :
    ∃ (L : Mat d) (b : Fin d → ℝ),
      L.det ≠ 0 ∧ Lᵀ * A * L = 1 ∧ Lᵀ * B * L = diagonal b := by
  obtain ⟨W,hW⟩ := whiten hA
  have h : (Wᵀ * B * W).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [conjTranspose_mul,conjTranspose_mul,hB.eq,
      conjTranspose_eq_transpose_of_trivial, conjTranspose_eq_transpose_of_trivial,
      transpose_transpose, Matrix.mul_assoc]
  let U : Mat d := h.eigenvectorUnitary
  have hn : (W*U)ᵀ * A * (W*U) = 1 := by
    rw [transpose_mul, Matrix.mul_assoc Uᵀ, ← Matrix.mul_assoc _ _ U,
      Matrix.mul_assoc Uᵀ, hW, Matrix.mul_one]
    exact (diagonalize h).1
  refine ⟨W*U,h.eigenvalues,?_,hn,?_⟩
  · intro he
    apply_fun Matrix.det at hn
    simp [Matrix.det_mul,he] at hn
  · rw [transpose_mul, Matrix.mul_assoc Uᵀ, ← Matrix.mul_assoc _ _ U, Matrix.mul_assoc Uᵀ]
    exact (diagonalize h).2

/-! ## Gaussian integral and its congruence invariance -/

/-- The complex precision matrix with real and imaginary parts A and B. -/
def precision (A B : Mat d) : Matrix (Fin d) (Fin d) ℂ :=
  Complex.ofRealHom.mapMatrix A + Complex.I • Complex.ofRealHom.mapMatrix B

/-- Unnormalized Gaussian integral for the complex precision A + i B. -/
def gaussianIntegral (A B : Mat d) : ℂ :=
  ∫ x : Fin d → ℝ, Complex.exp
    (-((x ⬝ᵥ A *ᵥ x : ℝ) + Complex.I*(x ⬝ᵥ B *ᵥ x : ℝ))/2)

private theorem precision_congr (A B L : Mat d) :
    (precision (Lᵀ * A * L) (Lᵀ * B * L)).det =
      (L.det:ℂ)^2 * (precision A B).det := by
  have he : precision (Lᵀ * A * L) (Lᵀ * B * L) =
      Complex.ofRealHom.mapMatrix Lᵀ * precision A B * Complex.ofRealHom.mapMatrix L := by
    simp only [precision,map_mul,mul_add,add_mul,Matrix.mul_smul,Matrix.smul_mul]
  rw [he,det_mul,det_mul,← RingHom.map_det,← RingHom.map_det,det_transpose]
  change (L.det:ℂ) * _ * (L.det:ℂ) = _
  ring

private theorem quadratic_congr (A L : Mat d) (x : Fin d → ℝ) :
    x ⬝ᵥ (Lᵀ * A * L) *ᵥ x = (L *ᵥ x) ⬝ᵥ A *ᵥ (L *ᵥ x) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,vecMul_transpose]

private theorem integral_congr (A B L : Mat d) (hL : L.det ≠ 0) :
    gaussianIntegral (Lᵀ * A * L) (Lᵀ * B * L) =
       (|L.det⁻¹|:ℝ) • gaussianIntegral A B := by
  let f := fun x : Fin d → ℝ => Complex.exp
    (-((x ⬝ᵥ A *ᵥ x : ℝ) + Complex.I*(x ⬝ᵥ B *ᵥ x : ℝ))/2)
  have hf : Continuous f := by unfold f dotProduct mulVec; fun_prop
  unfold gaussianIntegral
  simp_rw [quadratic_congr]
  change (∫ x : Fin d → ℝ, f (Matrix.toLin' L x)) = _ • ∫ x, f x
  rw [← integral_map (Matrix.toLin' L).continuous_of_finiteDimensional.measurable.aemeasurable
    hf.aestronglyMeasurable, Real.map_matrix_volume_pi_eq_smul_volume_pi hL,
    integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _)]

private theorem diagonal_integrand (b x : Fin d → ℝ) :
    Complex.exp (-((x ⬝ᵥ (1:Mat d) *ᵥ x : ℝ) +
      Complex.I*(x ⬝ᵥ (diagonal b) *ᵥ x : ℝ))/2) =
    ∏ i, Complex.exp (-((1+Complex.I*b i)/2)*(x i:ℂ)^2) := by
  rw [← Complex.exp_sum,one_mulVec]
  simp only [dotProduct,mulVec_diagonal,Complex.ofReal_sum,Complex.ofReal_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, Finset.sum_div]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem diagonal_det (b : Fin d → ℝ) :
    (precision 1 (diagonal b)).det = ∏ i, (1 + Complex.I * b i) := by
  rw [precision, map_one, RingHom.mapMatrix_apply, Matrix.diagonal_map (map_zero _)]
  rw [← Matrix.diagonal_smul]
  change (diagonal (fun _ => (1:ℂ)) + diagonal _).det = _
  rw [diagonal_add, det_diagonal]
  rfl

private theorem diagonal_gaussian (b : Fin d → ℝ) :
    gaussianIntegral 1 (diagonal b) ^ 2 * (precision 1 (diagonal b)).det =
      (2*(π:ℂ))^d := by
  unfold gaussianIntegral
  simp_rw [diagonal_integrand]
  rw [integral_fintype_prod_volume_eq_prod (E := fun _ => ℝ)
    (fun i x => Complex.exp (-((1+Complex.I*b i)/2)*(x:ℂ)^2)),
    diagonal_det, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  suffices h : ∀ i, (∫ x : ℝ, Complex.exp (-((1+Complex.I*b i)/2)*(x:ℂ)^2)) ^ 2 *
      (1 + Complex.I*b i) = 2*(π:ℂ) by
    simp_rw [h,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  intro i
  have h : (0:ℝ) < ((1+Complex.I*b i)/2).re := by simp
  rw [integral_gaussian_sq_complex h]
  have hn : 1+Complex.I*b i ≠ 0 := by
    intro he
    rw [he,zero_div,Complex.zero_re] at h
    exact lt_irrefl _ h
  field_simp

/-- Squaring the Gaussian integral resolves the potential sign ambiguity
of a square root of the complex determinant.
Paper: Successive sections, Section 3, Gaussian determinant identity for (6). -/
theorem gaussianIntegral_sq_det {A B : Mat d} (hA : A.PosDef) (hB : B.IsHermitian) :
    gaussianIntegral A B ^ 2 * (precision A B).det = (2*(π:ℂ))^d := by
  obtain ⟨L,b,hL,hr,hi⟩ := complex_diagonalization hA hB
  have h := diagonal_gaussian b
  rw [← hr, ← hi, precision_congr, integral_congr _ _ _ hL,Complex.real_smul,mul_pow,
    ← Complex.ofReal_pow,sq_abs,Complex.ofReal_pow,Complex.ofReal_inv] at h
  rw [← h]
  have hn : (L.det:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL
  field_simp

theorem gaussianIntegral_integrable {A B : Mat d} (hA : A.PosDef) (hB : B.IsHermitian) :
    Integrable (fun x : Fin d → ℝ => Complex.exp
      (-((x ⬝ᵥ A *ᵥ x : ℝ) + Complex.I*(x ⬝ᵥ B *ᵥ x : ℝ))/2)) volume := by
  apply Integrable.of_integral_ne_zero
  change gaussianIntegral A B ≠ 0
  intro he
  have h := gaussianIntegral_sq_det hA hB
  rw [he,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul] at h
  exact (pow_ne_zero d (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
    h.symm

/-! ## Normalization under the incoming vector law -/

open TighterWindow

theorem standardPoint_density (d : ℕ) :
    standardPointLaw d = volume.withDensity
      (fun x : Fin d → ℝ => ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i))) := by
  change Measure.pi (fun _ : Fin d => gaussianReal 0 1) =
    (Measure.pi (fun _ : Fin d => (volume : Measure ℝ))).withDensity _
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi]
  have hi : Integrable (fun x : Fin d → ℝ => ∏ i, gaussianPDFReal 0 1 (x i))
      (Measure.pi fun i => volume.restrict (s i)) :=
    Integrable.fintype_prod (f := fun _ => gaussianPDFReal 0 1)
      (fun _ => (integrable_gaussianPDFReal _ _).integrableOn)
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (.of_forall fun x => Finset.prod_nonneg (fun _ _ => gaussianPDFReal_nonneg _ _ _)),
    integral_fintype_prod_eq_prod (fun _ => gaussianPDFReal 0 1)]
  simp_rw [gaussianReal_apply_eq_integral _ one_ne_zero]
  exact ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg (gaussianPDFReal_nonneg _ _)

/-- Relative to a standard normal vector, Q(x) changes the precision matrix
from the identity to A + i B. -/
def quadExp (A B : Mat d) (x : Fin d → ℝ) : ℂ :=
  Complex.exp (((x ⬝ᵥ x - x ⬝ᵥ A *ᵥ x : ℝ) - Complex.I*(x ⬝ᵥ B *ᵥ x : ℝ))/2)

private theorem density_value (x : Fin d → ℝ) :
    ∏ i, gaussianPDFReal 0 1 (x i) = (√(2*π))⁻¹ ^ d * Real.exp (-(x ⬝ᵥ x)/2) := by
  simp only [gaussianPDFReal_def, NNReal.coe_one,mul_one,sub_zero,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,← Real.exp_sum]
  simp only [dotProduct,sq,← Finset.sum_div,Finset.sum_neg_distrib]

theorem integral_quadExp (A B : Mat d) :
    (∫ x, quadExp A B x ∂standardPointLaw d) =
      ((√(2*π))⁻¹:ℂ)^d * gaussianIntegral A B := by
  rw [standardPoint_density, integral_withDensity_eq_integral_toReal_smul
    (by simp_rw [density_value]; unfold dotProduct; fun_prop) (.of_forall fun _ =>
      ENNReal.ofReal_lt_top), gaussianIntegral, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [density_value, ENNReal.toReal_ofReal (by positivity),Complex.real_smul,
    Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_pow,Complex.ofReal_inv,
    mul_assoc,quadExp,← Complex.exp_add]
  push_cast
  congr 2
  ring

/-- Exact determinant formula for a complex Gaussian tilt of the original
vector, with positive definite real precision.
Paper: Successive sections, Section 3, Gaussian determinant identity for (6). -/
theorem quadExp_sq_det {A B : Mat d} (hA : A.PosDef) (hB : B.IsHermitian) :
    (∫ x, quadExp A B x ∂standardPointLaw d) ^ 2 * (precision A B).det = 1 := by
  rw [integral_quadExp,mul_pow,mul_assoc, gaussianIntegral_sq_det hA hB,
    ← pow_mul,mul_comm d 2,pow_mul,← mul_pow,inv_pow,← Complex.ofReal_pow,
    Real.sq_sqrt (by positivity),Complex.ofReal_mul,Complex.ofReal_ofNat,
    inv_mul_cancel₀ (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)),
    one_pow]

theorem quadExp_integrable {A B : Mat d} (hA : A.PosDef) (hB : B.IsHermitian) :
    Integrable (quadExp A B) (standardPointLaw d) := by
  apply Integrable.of_integral_ne_zero
  intro he
  have h := quadExp_sq_det hA hB
  simp [he] at h

end RowVariation
end EllipsoidFitting.CriticalCLT
