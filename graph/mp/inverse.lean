import quantitative.variance_chebyshev
import quantitative.scalars
import Mathlib.Analysis.SpecificLimits.Normed
import linalg.psd

/-!
# Inverse

This module collects the following parts, each in its own section:

- `inverse_polynomial`: Exact MP inverse polynomials and their finite spectral residuals
- `inverse_spectral_window`: A uniform positive MP spectral window and geometric inverse error
- `inverse_logarithmic_cutoff`: Logarithmic MP inverse truncation is uniformly dimension-small
- `inverse_matrix_transfer`: Matrix transfer of the explicit MP inverse polynomial
-/

/-! ## `inverse_polynomial` -/

section

/-! # Exact MP inverse polynomials and their finite spectral residuals

The polynomial is evaluated at the actual centered Gram matrix later.
The bounds here retain the cancellation of the shifted MP recurrence;
no random spectral confinement or graph comparison is assumed or asserted.
-/

open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MPInverse
open Quantitative

noncomputable def mpOrthogonal (γ : ℝ) (n : ℕ) : ℝ[X] :=
  (varianceChebyshev γ n).comp (X-C (1+γ))

@[simp] theorem mpOrthogonal_zero (γ : ℝ) : mpOrthogonal γ 0=1 := by
  simp [mpOrthogonal]
@[simp] theorem mpOrthogonal_one (γ : ℝ) : mpOrthogonal γ 1=X-C (1+γ) := by
  simp [mpOrthogonal]

theorem mpOrthogonal_add_two (γ : ℝ) (n : ℕ) :
    mpOrthogonal γ (n+2)=(X-C (1+γ))*mpOrthogonal γ (n+1)-C γ*mpOrthogonal γ n := by
  simp only [mpOrthogonal,varianceChebyshev_add_two,sub_comp,mul_comp,X_comp,C_comp]

noncomputable def mpInversePolynomial (γ : ℝ) (L : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (L+1),(-1 : ℝ[X])^k*mpOrthogonal γ k

noncomputable def mpInverseResidual (γ : ℝ) (L : ℕ) : ℝ[X] :=
  1-X*mpInversePolynomial γ L

@[simp] theorem mpInversePolynomial_zero (γ : ℝ) : mpInversePolynomial γ 0=1 := by
  simp [mpInversePolynomial]

theorem mpInversePolynomial_succ (γ : ℝ) (L : ℕ) :
    mpInversePolynomial γ (L+1)=mpInversePolynomial γ L+(-1 : ℝ[X])^(L+1)*mpOrthogonal γ (L+1) := by
  exact Finset.sum_range_succ _ _

/-- The finite inverse defect consists of precisely two consecutive MP
polynomials, with their joint original sign. -/
theorem X_mul_mpInversePolynomial (γ : ℝ) (L : ℕ) :
    X*mpInversePolynomial γ L=1+(-1 : ℝ[X])^L*(mpOrthogonal γ (L+1)+C γ*mpOrthogonal γ L) := by
  induction L with
  | zero => simp; ring
  | succ L ih =>
    rw [mpInversePolynomial_succ,mul_add,ih]
    rw [show L+1+1=L+2 by omega,mpOrthogonal_add_two,pow_succ]
    simp only [map_add,map_one]
    ring

theorem mpInverseResidual_eq (γ : ℝ) (L : ℕ) :
    mpInverseResidual γ L=(-1 : ℝ[X])^(L+1)*(mpOrthogonal γ (L+1)+C γ*mpOrthogonal γ L) := by
  rw [mpInverseResidual,X_mul_mpInversePolynomial,pow_succ]
  ring

theorem mpOrthogonal_eval_bound {γ R x : ℝ} (hγ : 0 < γ) (hR : 1 ≤ R)
    (hx : |x-(1+γ)| ≤ 2*Real.sqrt γ*R) (n : ℕ) :
    |(mpOrthogonal γ n).eval x| ≤ (n+1 : ℕ)*(Real.sqrt γ*chebRatio R)^n := by
  simpa only [mpOrthogonal,eval_comp,eval_sub,eval_X,eval_C,Nat.cast_add,Nat.cast_one] using
    abs_varianceChebyshev_eval_le γ hγ n hR hx

/-- The residual has geometric rate sqrt(γ)*chebRatio R and only a linear
factor in the cutoff. This is a deterministic spectral-interval estimate. -/
theorem mpInverseResidual_eval_bound {γ R x : ℝ} (hγ : 0 < γ) (hR : 1 ≤ R)
    (hx : |x-(1+γ)| ≤ 2*Real.sqrt γ*R) (L : ℕ) :
    |(mpInverseResidual γ L).eval x| ≤
      (((L+2 : ℕ) : ℝ)*(Real.sqrt γ*chebRatio R)+γ*((L+1 : ℕ) : ℝ))*
        (Real.sqrt γ*chebRatio R)^L := by
  rw [mpInverseResidual_eq]
  simp only [eval_mul,eval_pow,eval_neg,eval_one,eval_add,eval_C,
    abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  calc
    |(mpOrthogonal γ (L+1)).eval x+γ*(mpOrthogonal γ L).eval x| ≤
        |(mpOrthogonal γ (L+1)).eval x|+γ*|(mpOrthogonal γ L).eval x| := by
      simpa only [abs_mul,abs_of_pos hγ] using abs_add_le
        ((mpOrthogonal γ (L+1)).eval x) (γ*(mpOrthogonal γ L).eval x)
    _ ≤ ((L+1+1 : ℕ) : ℝ)*(Real.sqrt γ*chebRatio R)^(L+1)+
        γ*(((L+1 : ℕ) : ℝ)*(Real.sqrt γ*chebRatio R)^L) :=
      add_le_add (mpOrthogonal_eval_bound hγ hR hx (L+1))
        (mul_le_mul_of_nonneg_left (mpOrthogonal_eval_bound hγ hR hx L) hγ.le)
    _ = _ := by rw [pow_succ]; push_cast; ring

/-- Divide the actual finite residual by the spectral variable, rather
than bounding the inverse polynomial's coefficients. -/
theorem mpInversePolynomial_eval_sub_inv {γ x : ℝ} (hx : x ≠ 0) (L : ℕ) :
    (mpInversePolynomial γ L).eval x-x⁻¹=-(mpInverseResidual γ L).eval x/x := by
  simp only [mpInverseResidual,eval_sub,eval_one,eval_mul,eval_X]
  field_simp
  ring

theorem mpInversePolynomial_eval_error_bound {γ R x : ℝ} (hγ : 0 < γ) (hR : 1 ≤ R)
    (hx : |x-(1+γ)| ≤ 2*Real.sqrt γ*R) (hx0 : x ≠ 0) (L : ℕ) :
    |(mpInversePolynomial γ L).eval x-x⁻¹| ≤
      ((((L+2 : ℕ) : ℝ)*(Real.sqrt γ*chebRatio R)+γ*((L+1 : ℕ) : ℝ))*
        (Real.sqrt γ*chebRatio R)^L)/|x| := by
  rw [mpInversePolynomial_eval_sub_inv hx0,abs_div,abs_neg]
  exact div_le_div_of_nonneg_right (mpInverseResidual_eval_bound hγ hR hx L) (abs_nonneg x)

end EllipsoidFitting.Graph.MPInverse

end

/-! ## `inverse_spectral_window` -/

section

/-! # A uniform positive MP spectral window and geometric inverse error -/

open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MPInverse
open Quantitative

 theorem sqrt_aspect_le_seven_eighths {γ : ℝ} (hγ : γ ≤ 3/4) :
    Real.sqrt γ ≤ 7/8 := by
  apply Real.sqrt_le_iff.mpr
  constructor <;> nlinarith

 theorem mp_window_chebRatio_le : chebRatio (1001/1000 : ℝ) ≤ 17/16 := by
  have h : Real.sqrt ((1001/1000 : ℝ)^2-1) ≤ 1/20 := by
    apply Real.sqrt_le_iff.mpr
    constructor <;> norm_num
  unfold chebRatio
  linarith

 theorem mp_window_geometric_ratio {γ : ℝ} (hγ : γ ≤ 3/4) :
    0 ≤ Real.sqrt γ*chebRatio (1001/1000 : ℝ) ∧
      Real.sqrt γ*chebRatio (1001/1000 : ℝ) ≤ 15/16 := by
  have hc := one_le_chebRatio (by norm_num : (1 : ℝ) ≤ 1001/1000)
  refine ⟨mul_nonneg (Real.sqrt_nonneg _) (by linarith),?_⟩
  exact (mul_le_mul (sqrt_aspect_le_seven_eighths hγ) mp_window_chebRatio_le
    (by linarith) (by norm_num)).trans (by norm_num)

/-- The slightly enlarged MP support stays uniformly away from zero
throughout the calibrated aspect window. -/
theorem mp_window_lower_bound {γ x : ℝ} (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hx : |x-(1+γ)| ≤ 2*Real.sqrt γ*(1001/1000 : ℝ)) : (1/100 : ℝ) ≤ x := by
  have hs0 := Real.sqrt_nonneg γ
  have hs := sqrt_aspect_le_seven_eighths hγ1
  have hs2 := Real.sq_sqrt (show 0 ≤ γ by linarith)
  have hgap : (1/8 : ℝ)^2 ≤ (1-Real.sqrt γ)^2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have hl := (abs_le.mp hx).1
  nlinarith

 theorem mpInverseResidual_uniform_eval_bound {γ x : ℝ} (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hx : |x-(1+γ)| ≤ 2*Real.sqrt γ*(1001/1000 : ℝ)) (L : ℕ) :
    |(mpInverseResidual γ L).eval x| ≤ 2*((L+2 : ℕ) : ℝ)*(15/16 : ℝ)^L := by
  have hγ0 : 0 < γ := by linarith
  have hρ := mp_window_geometric_ratio hγ1
  have hcoef : ((L+2 : ℕ) : ℝ)*(Real.sqrt γ*chebRatio (1001/1000 : ℝ))+
      γ*((L+1 : ℕ) : ℝ) ≤ 2*((L+2 : ℕ) : ℝ) := by
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    have hρ1 : Real.sqrt γ*chebRatio (1001/1000 : ℝ) ≤ 1 := by linarith [hρ.2]
    have hmul := mul_le_mul_of_nonneg_left hρ1 (Nat.cast_nonneg (L+2) : (0 : ℝ) ≤ (L+2 : ℕ))
    push_cast at hmul ⊢
    nlinarith
  exact (mpInverseResidual_eval_bound hγ0 (by norm_num) hx L).trans
    (mul_le_mul hcoef (pow_le_pow_left₀ hρ.1 hρ.2 L)
      (pow_nonneg hρ.1 L) (by positivity))

/-- A fully numerical deterministic inverse-polynomial estimate. Random
spectral confinement is a separate obligation; it is not built into this lemma.

Paper: Quantitative-sharpening note §7.1, Lemma 7.1 (uniform MP inverse tails). -/
theorem mpInversePolynomial_uniform_eval_error {γ x : ℝ} (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hx : |x-(1+γ)| ≤ 2*Real.sqrt γ*(1001/1000 : ℝ)) (L : ℕ) :
    |(mpInversePolynomial γ L).eval x-x⁻¹| ≤ 200*((L+2 : ℕ) : ℝ)*(15/16 : ℝ)^L := by
  have hx1 := mp_window_lower_bound hγ hγ1 hx
  have hx0 : 0 < x := by linarith
  have hi : 1/|x| ≤ (100 : ℝ) := by
    rw [abs_of_pos hx0]
    apply (div_le_iff₀ hx0).mpr
    linarith
  rw [mpInversePolynomial_eval_sub_inv hx0.ne',abs_div,abs_neg]
  calc
    _ ≤ (2*((L+2 : ℕ) : ℝ)*(15/16 : ℝ)^L)/|x| :=
      div_le_div_of_nonneg_right (mpInverseResidual_uniform_eval_bound hγ hγ1 hx L) (abs_nonneg x)
    _ = (2*((L+2 : ℕ) : ℝ)*(15/16 : ℝ)^L)*(1/|x|) := by ring
    _ ≤ (2*((L+2 : ℕ) : ℝ)*(15/16 : ℝ)^L)*100 :=
      mul_le_mul_of_nonneg_left hi (by positivity)
    _ = _ := by ring

end EllipsoidFitting.Graph.MPInverse

end

/-! ## `inverse_logarithmic_cutoff` -/

section

/-! # Logarithmic MP inverse truncation is uniformly dimension-small

The bound holds for every later cutoff, so taking max with the target
cutoff retains the same inverse accuracy without an upper cutoff bound.
-/

open Filter Topology
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MPInverse
open Quantitative

/-- A concrete universal logarithmic multiplier makes the inverse error
smaller than d^-10, uniformly over every cutoff past that logarithmic cap.

Paper: Quantitative-sharpening note §7.1, Lemma 7.1 (uniform MP inverse tails). -/
theorem eventually_mp_inverse_tail_le_dimension_tenth (κ : ℝ) (hκ : 640 ≤ κ) :
    ∀ᶠ d : ℕ in atTop, ∀ L : ℕ, κ*Real.log (d : ℝ) ≤ L →
      200*((L+2 : ℕ) : ℝ)*(15/16 : ℝ)^L ≤ (d : ℝ)^(-10 : ℝ) := by
  let s : ℝ := Real.sqrt (15/16 : ℝ)
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs63 : s ≤ 63/64 := by
    dsimp only [s]
    apply Real.sqrt_le_iff.mpr
    constructor <;> norm_num
  have hs1 : s < 1 := by linarith
  have hs2 : s^2=(15/16 : ℝ) := Real.sq_sqrt (by norm_num)
  have hlogs : Real.log s ≤ -1/64 := by
    have h := Real.log_le_sub_one_of_pos hs0
    linarith
  have ht0 := tendsto_self_mul_const_pow_of_lt_one hs0.le hs1
  have ht1 := tendsto_pow_atTop_nhds_zero_of_lt_one hs0.le hs1
  have ht : Tendsto (fun L : ℕ => 200*((L+2 : ℕ) : ℝ)*s^L) atTop (𝓝 0) := by
    convert (ht0.add (ht1.const_mul 2)).const_mul 200 using 1
    · funext L
      push_cast
      ring
    · norm_num
  obtain ⟨L0,hL0⟩ := eventually_atTop.mp (ht.eventually_le_const (by norm_num : (0 : ℝ) < 1))
  filter_upwards [tendsto_log_dimension.eventually_ge_atTop ((L0 : ℝ)/640),
    eventually_ge_atTop (1 : ℕ)] with d hlog hd L hL
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := zero_lt_one.trans_le hdR
  have hlog0 : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg hdR
  have hκ0 : 0 ≤ κ := by linarith
  have hL0R : (L0 : ℝ) ≤ L := by
    have hk := mul_nonneg (sub_nonneg.mpr hκ) hlog0
    nlinarith
  have hnat : L0 ≤ L := by exact_mod_cast hL0R
  have hsmall := hL0 L hnat
  have hk : Real.log s*κ ≤ -10 := by
    have hm := mul_le_mul_of_nonneg_right hlogs hκ0
    have hn := mul_le_mul_of_nonpos_left hκ (by norm_num : (-1/64 : ℝ) ≤ 0)
    nlinarith
  have hpower : s^L ≤ (d : ℝ)^(-10 : ℝ) := by
    rw [←Real.rpow_natCast,Real.rpow_def_of_pos hs0,Real.rpow_def_of_pos hdpos]
    apply Real.exp_le_exp.mpr
    have hmul := mul_le_mul_of_nonpos_left hL (show Real.log s ≤ 0 by linarith)
    have hlast := mul_le_mul_of_nonneg_right hk hlog0
    nlinarith
  calc
    _ = (200*((L+2 : ℕ) : ℝ)*s^L)*s^L := by rw [←hs2,pow_two,mul_pow]; ring
    _ ≤ 1*s^L := mul_le_mul_of_nonneg_right hsmall (pow_nonneg hs0.le L)
    _ = s^L := one_mul _
    _ ≤ _ := hpower

/-- This is the literal max/ceiling cutoff used by vertical_long_cap_comparison. -/
theorem eventually_mp_inverse_tail_at_long_cap (κ : ℝ) (hκ : 640 ≤ κ) :
    ∀ᶠ d : ℕ in atTop, ∀ N : ℕ,
      200*((max N (Nat.ceil (κ*Real.log (d : ℝ)))+2 : ℕ) : ℝ)*
        (15/16 : ℝ)^(max N (Nat.ceil (κ*Real.log (d : ℝ)))) ≤ (d : ℝ)^(-10 : ℝ) := by
  filter_upwards [eventually_mp_inverse_tail_le_dimension_tenth κ hκ] with d hd N
  apply hd
  exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right N (Nat.ceil (κ*Real.log (d : ℝ))))

end EllipsoidFitting.Graph.MPInverse

end

/-! ## `inverse_matrix_transfer` -/

section

/-! # Matrix transfer of the explicit MP inverse polynomial

The hypotheses below are deterministic spectral confinement of the actual
matrix. They do not assert that any random matrix satisfies that confinement.
-/

open Matrix Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.MPInverse

variable {n : ℕ}

/-- A quadratic-form bound around a scalar identity retains symmetry of the
unshifted actual matrix. -/
theorem isSymm_of_shifted_qfBound {A : Mat n} {c r : ℝ}
    (hA : QFBound (A-c • (1 : Mat n)) r) : A.IsSymm := by
  simpa only [sub_add_cancel] using hA.1.add (Matrix.isSymm_one.smul c)

/-- Real spectral confinement can be read directly from the shifted bound. -/
theorem spectrum_abs_sub_le_of_shifted_qfBound {A : Mat n} {c r : ℝ}
    (hA : QFBound (A-c • (1 : Mat n)) r) {x : ℝ} (hx : x ∈ spectrum ℝ A) :
    |x-c|≤ r := by
  have he : algebraMap ℝ (Mat n) (x-c)-(A-c • (1 : Mat n))=
      algebraMap ℝ (Mat n) x-A := by
    simp only [Algebra.algebraMap_eq_smul_one,sub_smul]
    abel
  have hx' : x-c ∈ spectrum ℝ (A-c • (1 : Mat n)) := by
    simpa only [spectrum.mem_iff,he] using hx
  exact abs_le.mpr (spectrum_subset_Icc_of_QFBound hA hx')

/-- A positive lower endpoint of the real spectrum excludes a singular
matrix, including the empty matrix convention. -/
theorem isUnit_det_of_spectrum_lower_bound {A : Mat n} {κ : ℝ} (hκ : 0 < κ)
    (hA : ∀ x ∈ spectrum ℝ A,κ≤ x) : IsUnit A.det := by
  rw [← Matrix.isUnit_iff_isUnit_det]
  apply spectrum.isUnit_of_zero_notMem (R := ℝ)
  intro hz
  have hh := hA 0 hz
  linarith

/-- Scalar approximation to the reciprocal on the actual spectrum gives
its true Euclidean matrix inverse-error norm. -/
theorem norm_polynomial_sub_inverse_le {A : Mat n} (hA : A.IsSymm)
    (hunit : IsUnit A.det) (p : ℝ[X]) {η : ℝ} (hη : 0 ≤ η)
    (hp : ∀ x ∈ spectrum ℝ A,|p.eval x-x⁻¹|≤η) :
    ‖aeval A p-A⁻¹‖≤η := by
  have hself : IsSelfAdjoint A := (Matrix.isHermitian_iff_isSymm.mpr hA).isSelfAdjoint
  have hu : IsUnit A := by rwa [Matrix.isUnit_iff_isUnit_det]
  have hi : cfc (fun x : ℝ => x⁻¹) A=A⁻¹ := by
    simpa only [Matrix.nonsing_inv_eq_ringInverse] using cfc_ringInverse_id (R := ℝ) A hu hself
  rw [← cfc_polynomial p A hself,← hi,
    ← cfc_sub (fun x : ℝ => p.eval x) (fun x : ℝ => x⁻¹) A
      ((Matrix.finite_spectrum A).continuousOn _) ((Matrix.finite_spectrum A).continuousOn _)]
  exact norm_cfc_le hη (fun x hx => by simpa only [Real.norm_eq_abs] using hp x hx)

/-- The concrete MP spectral window has a uniform positive lower edge. -/
theorem isUnit_det_of_mp_window {A : Mat n} {γ : ℝ}
    (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (hA : QFBound (A-(1+γ) • (1 : Mat n)) (2*Real.sqrt γ*(1001/1000 : ℝ))) :
    IsUnit A.det := by
  apply isUnit_det_of_spectrum_lower_bound (κ := (1/100 : ℝ)) (by norm_num)
  intro x hx
  exact mp_window_lower_bound hγ hγ1 (spectrum_abs_sub_le_of_shifted_qfBound hA hx)

/-- The same concrete spectral event uniformly bounds the actual inverse,
which is useful when transferring its finite-rank Woodbury correction. -/
theorem norm_inverse_le_of_mp_window {A : Mat n} {γ : ℝ}
    (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (hA : QFBound (A-(1+γ) • (1 : Mat n)) (2*Real.sqrt γ*(1001/1000 : ℝ))) :
    ‖A⁻¹‖≤100 := by
  have hself : IsSelfAdjoint A :=
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_of_shifted_qfBound hA)).isSelfAdjoint
  have hu : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_det_of_mp_window hγ hγ1 hA
  have hi : cfc (fun x : ℝ => x⁻¹) A=A⁻¹ := by
    simpa only [Matrix.nonsing_inv_eq_ringInverse] using cfc_ringInverse_id (R := ℝ) A hu hself
  rw [← hi]
  apply norm_cfc_le (by norm_num : (0 : ℝ)≤100)
  intro x hx
  have hl := mp_window_lower_bound hγ hγ1 (spectrum_abs_sub_le_of_shifted_qfBound hA hx)
  have hxpos : 0< x := by linarith
  rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hxpos)]
  have hh : (1 : ℝ)/x≤100 := (div_le_iff₀ hxpos).mpr (by linarith)
  simpa only [one_div] using hh

/-- The explicit actual polynomial approximates the inverse uniformly in
matrix size, at the same numerical rate as its scalar reciprocal estimate.

Paper: Quantitative-sharpening note §7.1, Lemma 7.1 (uniform MP inverse tails). -/
theorem mpInversePolynomial_matrix_error {A : Mat n} {γ : ℝ}
    (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (hA : QFBound (A-(1+γ) • (1 : Mat n)) (2*Real.sqrt γ*(1001/1000 : ℝ))) (L : ℕ) :
    IsUnit A.det ∧ ‖aeval A (mpInversePolynomial γ L)-A⁻¹‖≤
      200*((L+2 : ℕ) : ℝ)*(15/16 : ℝ)^L := by
  have hu := isUnit_det_of_mp_window hγ hγ1 hA
  refine ⟨hu,norm_polynomial_sub_inverse_le (isSymm_of_shifted_qfBound hA) hu _ (by positivity) ?_⟩
  intro x hx
  exact mpInversePolynomial_uniform_eval_error hγ hγ1
    (spectrum_abs_sub_le_of_shifted_qfBound hA hx) L

end EllipsoidFitting.Graph.MPInverse

end
