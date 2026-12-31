import Ellipsoid.CLT.covariance_quadratic

/-! # Joint fourth moments from linear combinations

Operator norm and mean bounds relative to each test control the fourth
moment error of any bounded linear combination. The bound uses the sum
of the two Frobenius norms, so it remains valid when the tests cancel.
-/

noncomputable section
open MeasureTheory Real
open scoped Matrix.Norms.L2Operator
namespace EllipsoidFitting.CriticalCLT.CovarianceCut
open TighterWindow

variable {d : ℕ}

private lemma error_bound {x y m r u : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hx' : x ≤ u) (hy' : y ≤ r*u) (hm : |m| ≤ r*u) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    12 * y^2 * x^2 + 8*√2 * |m| * y * x^2 + 6*m^2*x^2 + m^4 ≤ 35*r^2*u^4 := by
  have hu := hx.trans hx'
  have hs : √2 ≤ 2 := by norm_num [Real.sqrt_le_iff]
  calc
    _ ≤ 12 * (r*u)^2 * u^2 + 8*2*(r*u)*(r*u)*u^2 + 6*(r*u)^2*u^2 + (r*u)^4 := by
      rw [← sq_abs m, ← Even.pow_abs (by decide : Even 4) m]
      gcongr
    _ ≤ 35*r^2*u^4 := by
      have h := pow_le_pow_of_le_one hr hr' (by decide : 2 ≤ (4:ℕ))
      linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ u^4 by positivity)]

private lemma sum_fourth_bound (x y : ℝ) :
    35 * (2*x + 2*y)^4 ≤ 10000 * ((x^2)^2 + (y^2)^2) := by
  have h : (2*x+2*y)^2 ≤ 8*(x^2+y^2) := by linarith only [sq_nonneg (x-y)]
  have h₂ := pow_le_pow_left₀ (sq_nonneg _) h 2
  linarith only [h₂, sq_nonneg (x^2-y^2), sq_nonneg (x^2), sq_nonneg (y^2)]

/-- Every bounded linear combination has the Gaussian fourth moment up to
a uniform error of order r² times the two fourth powers.
Paper: Companion Proposition 8.3, equation (8.4). -/
theorem quadratic_combination (X Y : MatE d) (m n s t r : ℝ)
    (hx : (toMat X).IsHermitian) (hy : (toMat Y).IsHermitian)
    (hX : ‖toMat X‖ ≤ r*‖X‖) (hY : ‖toMat Y‖ ≤ r*‖Y‖)
    (hm : |m| ≤ r*‖X‖) (hn : |n| ≤ r*‖Y‖) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : |s| ≤ 2) (ht : |t| ≤ 2) :
    |(∫ g, (s * quadratic X m g + t * quadratic Y n g)^4 ∂standardPointLaw d) -
        3 * (‖s • X + t • Y‖^2)^2| ≤ 10000 * r^2 * ((‖X‖^2)^2 + (‖Y‖^2)^2) := by
  let P := s • X + t • Y
  let u := 2*‖X‖ + 2*‖Y‖
  have hp : (toMat P).IsHermitian :=
    (hx.smul (IsSelfAdjoint.all s)).add (hy.smul (IsSelfAdjoint.all t))
  have hu : ‖P‖ ≤ u := by
    refine (norm_add_le _ _).trans ?_
    simp only [u, norm_smul, Real.norm_eq_abs]
    gcongr
  have hb : r*u = 2*(r*‖X‖) + 2*(r*‖Y‖) := by unfold u; ring
  have ho : ‖toMat P‖ ≤ r*u := by
    change ‖s • toMat X + t • toMat Y‖ ≤ _
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hb]
    gcongr
  have hμ : |s*m + t*n| ≤ r*u := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, hb]
    gcongr
  simp_rw [← quadratic_smul, ← quadratic_add]
  refine (quadratic_fourth P (s*m + t*n) hp).trans ((error_bound (norm_nonneg _)
    (norm_nonneg _) hu ho hμ hr hr').trans ?_)
  have h := mul_le_mul_of_nonneg_left (sum_fourth_bound ‖X‖ ‖Y‖) (sq_nonneg r)
  unfold u
  linarith only [h]

end EllipsoidFitting.CriticalCLT.CovarianceCut
