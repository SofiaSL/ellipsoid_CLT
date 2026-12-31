import Ellipsoid.CLT.level_scalar
import Ellipsoid.CLT.spectral_moment
import Ellipsoid.Library.tighter.features_moments

/-! # Uniform sixth moment of a scaled rank-one row

The Frobenius norm is bounded by the average of the squared Gaussian
coordinates plus two. Convexity reduces the sixth moment of that average
to the twelfth moment of one coordinate.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Real Finset Matrix
namespace EllipsoidFitting.CriticalCLT.CovarianceCut
open TighterWindow

variable {d : ℕ} {a : ℝ}

private lemma row_norm_le (hd : 0 < d) (ha : |a| / √d ≤ 1) (g : Fin d → ℝ) :
    ‖Level.rowVector a g‖ ≤ radiusSq g / d + 2 := by
  have hD : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hs : √d ≤ (d:ℝ) := by
    rw [sqrt_le_iff]
    exact ⟨by positivity, by nlinarith⟩
  have hc : |1 - a/(d:ℝ)| ≤ 2 := by
    have ht := (div_le_iff₀ (by positivity : 0 < √d)).mp ha
    rw [one_mul] at ht
    refine (abs_sub _ _).trans ?_
    rw [abs_one, abs_div, abs_of_nonneg (Nat.cast_nonneg d : 0 ≤ (d:ℝ))]
    linarith only [(div_le_one (by positivity : (0:ℝ) < d)).mpr (ht.trans hs)]
  rw [Level.rowVector, Level.row, Spectral.norm_scalar,
    abs_of_pos (by positivity : 0 < (√2 * (d:ℝ))⁻¹)]
  refine (mul_le_mul_of_nonneg_left (Spectral.norm_sub _ _) (by positivity)).trans ?_
  rw [Spectral.rank_norm, Spectral.norm_scalar, Spectral.identity_norm, ← div_eq_inv_mul]
  have hr : 0 ≤ radiusSq g := sum_nonneg fun _ _ => sq_nonneg _
  calc
    _ ≤ (radiusSq g + 2 * (d:ℝ)) / (d:ℝ) := by
      exact div_le_div₀ (by positivity)
        (add_le_add_right (mul_le_mul hc hs (by positivity) (by norm_num)) _)
        (by positivity) (le_mul_of_one_le_left (by positivity) (one_le_sqrt.mpr (by norm_num)))
    _ = _ := by field_simp

private lemma radius_sixth_pointwise (hd : 0 < d) (g : Fin d → ℝ) :
    (radiusSq g / d)^6 ≤ (∑ i, (g i ^ 2)^6) / d := by
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg univ
    (f := fun i => g i ^ 2) (by norm_num : (1:ℝ) ≤ 6) (fun i _ => sq_nonneg _)
  norm_num [Real.rpow_ofNat] at h
  rw [div_pow]
  unfold radiusSq
  field_simp
  simpa only [← pow_mul, show 2*6 = (12:ℕ) by decide] using h

private lemma row_sixth_pointwise (hd : 0 < d) (ha : |a| / √d ≤ 1) (g : Fin d → ℝ) :
    ‖Level.rowVector a g‖^6 ≤ 64 * ((∑ i, (g i ^ 2)^6) / d + 2^6) := by
  let x := radiusSq g / d
  have he : ‖Level.rowVector a g‖ ≤ 2 * max x 2 := by
    rw [two_mul]
    exact (row_norm_le hd ha g).trans (add_le_add (le_max_left _ _) (le_max_right _ _))
  refine (pow_le_pow_left₀ (norm_nonneg _) he 6).trans ?_
  rw [mul_pow, show (2:ℝ)^6 = 64 by norm_num]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rcases le_total x 2 with h|h
  · rw [max_eq_right h, show (2:ℝ)^6 = 64 by norm_num]
    exact le_add_of_nonneg_left (by positivity : 0 ≤ (∑ i, (g i ^ 2)^6) / d)
  rw [max_eq_left h]
  exact (radius_sixth_pointwise hd g).trans (le_add_of_nonneg_right (by positivity))

private lemma coordinate_twelfth (i : Fin d) :
    (∫ g, (g i ^ 2)^6 ∂standardPointLaw d) = 10395 := by
  have hi : MeasurePreserving (Function.eval i) (standardPointLaw d) (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ => gaussianReal 0 1) i
  have he : (∫ g, (g i ^ 2)^6 ∂standardPointLaw d) =
      ∫ z, (z^2)^6 ∂gaussianReal 0 1 := by
    rw [← hi.map_eq, integral_map hi.measurable.aemeasurable (by fun_prop)]
  rw [he, integral_sq_pow_gaussian]
  norm_num [prod_range_succ]

/-- The scaled rank-one direction has bounded sixth moment at every
level satisfying the small shift hypothesis.
Paper: Companion Lemma 8.2, equation (8.5). -/
theorem row_six {d : ℕ} {a : ℝ} (hd : 0 < d) (ha : |a| / Real.sqrt d ≤ 1) :
    (∫ g, ‖Level.rowVector a g‖^6 ∂standardPointLaw d) ≤ 1000000000 := by
  have hi (i : Fin d) : Integrable (fun g : Fin d → ℝ => (g i ^ 2)^6) (standardPointLaw d) := by
    have he : MeasurePreserving (Function.eval i) (standardPointLaw d) (gaussianReal 0 1) :=
      measurePreserving_eval (fun _ => gaussianReal 0 1) i
    have hh := he.integrable_comp_of_integrable (integrable_sq_pow_gaussian 6)
    exact hh
  have hj := (integrable_finsetSum univ (fun i _ => hi i)).div_const (d:ℝ)
  refine (integral_mono_of_nonneg (.of_forall fun _ => by positivity)
    ((hj.fun_add (integrable_const ((2:ℝ)^6))).const_mul 64)
    (.of_forall (row_sixth_pointwise hd ha))).trans ?_
  rw [integral_const_mul, integral_add hj (integrable_const _), integral_const,
    probReal_univ, one_smul, integral_div, integral_finsetSum _ (fun i _ => hi i)]
  simp only [coordinate_twelfth, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_div_cancel_left₀ _ (by positivity : (d:ℝ) ≠ 0)]
  norm_num

end EllipsoidFitting.CriticalCLT.CovarianceCut
