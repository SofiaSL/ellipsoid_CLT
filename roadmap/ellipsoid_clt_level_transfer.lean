import roadmap.ellipsoid_clt_level_scalar
import roadmap.ellipsoid_clt_row_refined

/-!
# Scalar comparison of the tilted transforms at two levels

After completion of the radial square the auxiliary normal variable
is tested at a slightly different frequency. The Lipschitz estimate
for its characteristic phase is uniform over the entire Fourier line.
Only a deterministic linear term survives in the exponent.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Real Set
open scoped Matrix
namespace EllipsoidFitting.CriticalCLT.Level
open TighterWindow
open RowVariation (rowScale realPrecision imagPrecision gaussianTransform rowNormalizer
  CMat tau argument line signedPolynomial)
open Spectral (PurePowers DirectionalPowers)
open PilotWidth (endpointMatrix cutoffTime probeRadius)

variable {d : ℕ}

/-! ## The signed polynomial for a general level -/

def linearTerm (a : ℝ) (A : CMat d) := ((a:ℂ)-4)*(√2:ℂ)*tau A/2

def angularP (a : ℝ) (A : CMat d) (T : ℝ) := RowVariation.angularP A T + linearTerm a A

def evenCorrection (a : ℝ) (X G : Mat d) (T : ℝ) (z : ℂ) :=
  let A := argument X G T z
  RowVariation.angularR A T + (angularP a A T)^2/2

def limitPoly (a s u : ℝ) := signedPolynomial (2*√2/(3*π)) a (line u) s

def polynomialGap (a : ℝ) (K : SectionCone (MatE d)) (g : MatE d) (t u : ℝ) :=
  ‖evenCorrection a (endpointMatrix K g) (symPart (toMat g)) t (line u) -
    limitPoly a (t*probeRadius K g) u‖

def GapBound (a : ℝ) (K : SectionCone (MatE d)) (g : MatE d) (B : ℝ) : Prop :=
  ∀ t ∈ Ioc (0:ℝ) (cutoffTime K), ∀ u : ℝ, |u| ≤ log d → polynomialGap a K g t u ≤ B

def TypicalGap (a : ℝ) (K : SectionCone (MatE d)) (B : ℝ) : Prop :=
  ∃ D : Set (MatE d), MeasurableSet D ∧ (stdGaussian (MatE d)).real Dᶜ ≤ 1/(d:ℝ)^18 ∧
    ∀ g ∈ D, |‖K.proj g‖-√K.dimension| ≤ log d+10 → PurePowers g → DirectionalPowers K g →
      GapBound a K g B

def logCorrection (a : ℝ) (X G : Mat d) (T : ℝ) (z : ℂ) :=
  linearTerm a (argument X G T z)/(√d:ℂ)

def radialDiff (a : ℝ) (d : ℕ) (T : ℝ) :=
  radialConstant a d T - radialConstant 4 d T

open private RowVariation.coe_trace RowVariation.scale_eq from roadmap.ellipsoid_clt_row_expansion

theorem logCorrection_eq (a : ℝ) (hd : 0 < d) (X G : Mat d) (T : ℝ) (z : ℂ) :
    logCorrection a X G T z =
      ((a:ℂ)-4)/d*rowScale d * (z*X.trace - (T * G.trace:ℝ)) := by
  have hs := RowVariation.scale_eq hd
  unfold RowVariation.precisionScale at hs
  simp only [logCorrection,linearTerm,RowVariation.tau,RowVariation.argument,trace_smul,
    trace_sub,RowVariation.coe_trace,smul_eq_mul,Complex.ofReal_mul]
  linear_combination ((a:ℂ)-4)/d * (z*X.trace - (T:ℂ)*G.trace)/2 * hs

theorem logCorrection_re (a : ℝ) (hd : 0 < d) (X G : Mat d) (T : ℝ) (z : ℂ) :
    (logCorrection a X G T z).re = (logCorrection a X G T z.re).re := by
  rw [logCorrection_eq a hd,logCorrection_eq a hd]
  simp [Complex.mul_re,Complex.mul_im,Complex.div_im]

theorem tiltConstant_eq (a : ℝ) (hd : 0 < d) (X G : Mat d) (T : ℝ) (z : ℂ) :
    tiltConstant a X G T z = logCorrection a X G T z + RowVariation.tiltConstant X G T z +
      (radialDiff a d T:ℂ) := by
  rw [logCorrection_eq a hd]
  change _ = _ + tiltConstant 4 X G T z + _
  unfold tiltConstant radialDiff
  push_cast
  ring

/-! ## Bounds uniform in the imaginary precision -/

private def mixture (A B : Mat d) (q r : ℝ) :=
  ∫ s : ℝ, Complex.exp (-Complex.I * (q*r*s : ℝ)) *
    gaussianTransform A (B - (2*q*s) • (1:Mat d)) ∂gaussianReal 0 1

private theorem phase_diff (x y : ℝ) :
    ‖Complex.exp (-Complex.I*x) - Complex.exp (-Complex.I*y)‖ ≤ |x-y| := by
  have hx : Complex.exp (-Complex.I*x) - Complex.exp (-Complex.I*y) =
      (Complex.exp (Complex.I * ↑(y-x)) - 1) * Complex.exp (-Complex.I*y) := by
    rw [sub_mul,one_mul,← Complex.exp_add,Complex.ofReal_sub]
    ring_nf
  rw [hx,norm_mul,show ‖Complex.exp (-Complex.I*y)‖ = 1 by simp [Complex.norm_exp],
    mul_one,abs_sub_comm,← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

private theorem mixture_norm (A B : Mat d) (q r : ℝ) :
    ‖mixture A B q r‖ ≤ ‖gaussianTransform A 0‖ := by
  refine (norm_integral_le_of_norm_le (integrable_const ‖gaussianTransform A 0‖)
    (.of_forall fun s => ?_)).trans_eq (by simp)
  rw [norm_mul,show ‖Complex.exp (-Complex.I * (q*r*s : ℝ))‖ = 1 by simp [Complex.norm_exp],
    one_mul]
  exact RowVariation.gaussianTransform_bound _ _

private theorem mixture_diff {A : Mat d} (hA : A.PosDef) (B : Mat d) (q r t : ℝ) :
    ‖mixture A B q r - mixture A B q t‖ ≤
      2*(|q| * |r-t|)*‖gaussianTransform A 0‖ := by
  let C := |q| * |r-t| * ‖gaussianTransform A 0‖
  have h0 : 0 ≤ C := by unfold C;positivity
  have hi : Integrable (fun s : ℝ => s^2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have hm : (∫ s : ℝ, s^2 ∂gaussianReal 0 1) = 1 := by
    simpa using integral_gaussian_pow_add_two 1 0
  have hj := ((integrable_const (1:ℝ)).fun_add hi).mul_const C
  rw [mixture,mixture,← integral_sub (RowVariation.scalar_transform_integrable hA B q r)
    (RowVariation.scalar_transform_integrable hA B q t)]
  refine (norm_integral_le_of_norm_le hj (.of_forall fun s => ?_)).trans_eq ?_
  · rw [← sub_mul,norm_mul]
    refine (mul_le_mul (phase_diff _ _) (RowVariation.gaussianTransform_bound _ _)
      (norm_nonneg _) (abs_nonneg _)).trans ?_
    rw [show q*r*s-q*t*s = q*(r-t)*s by ring,abs_mul,abs_mul]
    have hs : |s| ≤ 1+s^2 := by nlinarith [sq_abs s,sq_nonneg (|s|-1)]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs
      (show 0 ≤ |q| * |r-t| by positivity)) (norm_nonneg _)).trans_eq (by unfold C;ring)
  rw [integral_mul_const,integral_add (integrable_const _) hi,hm,integral_const,
    probReal_univ,one_smul]
  unfold C
  ring

private theorem exp_linear {r : ℝ} (hr : |r| ≤ 1) :
    ‖Complex.exp (r:ℂ)-1‖ ≤ 2*|r| := by
  have h := Complex.norm_exp_sub_one_sub_id_le (x:=(r:ℂ)) (by simpa using hr)
  have hi := (norm_sub_le_norm_sub_add_norm_sub (Complex.exp (r:ℂ)-1) (r:ℂ) 0)
  rw [sub_zero,sub_zero] at hi
  refine (hi.trans (add_le_add_left h _)).trans ?_
  rw [Complex.norm_real,Real.norm_eq_abs]
  nlinarith [abs_nonneg r]

/-- Uniform comparison for every Fourier frequency. The change in
center of the scalar mixture contributes at most twice the absolute
frequency change. Paper: Coupling the pilot dimensions, Section 2. -/
theorem rowTilt_transfer (a : ℝ) (hd : 0 < d) (X G : Mat d) (T : ℝ) (z : ℂ)
    (hA : (realPrecision X G T z).PosDef) (hr : |radialDiff a d T| ≤ 1) :
    ‖rowTilt a X G T z - Complex.exp (logCorrection a X G T z)*RowVariation.rowTilt X G T z‖ ≤
      Real.exp (logCorrection a X G T z).re * rowNormalizer X G T z.re *
        (2*|radialDiff a d T| + 2*(|rowScale d*T| * |radialCenter a d-radialCenter 4 d|)) := by
  let A := realPrecision X G T z
  let B := imagPrecision X z
  let q := rowScale d*T
  let r := radialCenter a d
  let t := radialCenter 4 d
  let v := logCorrection a X G T z
  let c := RowVariation.tiltConstant X G T z
  let b := radialDiff a d T
  have hi : ‖Complex.exp (b:ℂ)*mixture A B q r - mixture A B q t‖ ≤
      ‖gaussianTransform A 0‖ * (2*|b| + 2*(|q| * |r-t|)) := by
    rw [show Complex.exp (b:ℂ)*mixture A B q r - mixture A B q t =
      (Complex.exp (b:ℂ)-1)*mixture A B q r + (mixture A B q r-mixture A B q t) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    exact (add_le_add (mul_le_mul (exp_linear hr) (mixture_norm A B q r)
      (norm_nonneg _) (by positivity)) (mixture_diff hA B q r t)).trans_eq (by ring)
  rw [rowTilt_scalar a hd X G T z hA,RowVariation.rowTilt_scalar hd X G T z hA,
    tiltConstant_eq a hd,RowVariation.rowNormalizer_eq]
  change ‖Complex.exp (v+c+b)*mixture A B q r - Complex.exp v*(Complex.exp c*mixture A B q t)‖ ≤ _
  rw [Complex.exp_add,Complex.exp_add,mul_assoc,mul_assoc,← mul_sub,← mul_sub,norm_mul,
    norm_mul,Complex.norm_exp,Complex.norm_exp]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi (Real.exp_pos c.re).le)
    (Real.exp_pos v.re).le).trans_eq (by ring)

end EllipsoidFitting.CriticalCLT.Level
