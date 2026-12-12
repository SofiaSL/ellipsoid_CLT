import roadmap.ellipsoid_clt_initial_uncap
import roadmap.ellipsoid_clt_stein

/-!
# Derivative and Gaussian normalization of the ordinary PSD projection

The positive part of the symmetric probe is the gradient of half the
squared projection norm. Its variational inequality implies a quadratic
error estimate even at eigenvalue zero. The resulting gradient has a
dimension-independent Gaussian second moment after normalization.
-/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Matrix
open scoped Topology RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT
open EllipsoidFitting.TighterWindow

/-! ## The spectral projection and the supporting inequality -/

/-- Positive part of the symmetric projection of a matrix of coordinates. -/
def goePositive (d : ℕ) (x : MatE d) : MatE d :=
  ofMat (TighterWindow.posPart (symPart_isHermitian (toMat x)))

/-- Gradient of the centered energy divided by the dimension. -/
def goeGradient (d : ℕ) (x : MatE d) : MatE d :=
  (2/(d:ℝ)) • goePositive d x

variable {d : ℕ}

theorem goePositive_psd (x : MatE d) : (toMat (goePositive d x)).PosSemidef := by
  rw [goePositive, toMat_ofMat]
  exact posSemidef_iff_loewnerLB_zero.mpr
    (loewnerLB_specMat (symPart_isHermitian (toMat x)) fun i => le_max_right _ _)

theorem goePositive_norm (x : MatE d) : ‖goePositive d x‖ = coneSup x := by
  rw [coneSup_eq_posPart, ← Real.sqrt_sq (norm_nonneg (goePositive d x)),
    ← real_inner_self_eq_norm_sq, goePositive, inner_ofMat, toMat_ofMat]

private theorem goePositive_residual (x : MatE d) :
    ⟪x - goePositive d x, goePositive d x⟫ = 0 ∧
    ∀ y : MatE d, (toMat y).PosSemidef → ⟪x - goePositive d x, y⟫ ≤ 0 := by
  let hS := symPart_isHermitian (toMat x)
  let p := fun i => max (hS.eigenvalues i) 0
  let q := fun i => max (-hS.eigenvalues i) 0
  let P := specMat hS p
  let Q := specMat hS q
  have he : symPart (toMat x) = P - Q := by
    have heq : (fun i => p i - q i) = hS.eigenvalues := by
      funext i
      unfold p q
      rcases le_total 0 (hS.eigenvalues i) with hi | hi
      · rw [max_eq_left hi, max_eq_right (neg_nonpos.mpr hi), sub_zero]
      · rw [max_eq_right hi, max_eq_left (neg_nonneg.mpr hi), zero_sub, neg_neg]
    unfold P Q
    rw [← specMat_sub, heq]
    exact eq_specMat_eigenvalues hS
  have h (y : MatE d) (hy : (toMat y).PosSemidef) :
      ⟪x - goePositive d x,y⟫ = -frobInner Q (toMat y) := by
    have hs : (toMat y).IsSymm := isHermitian_iff_isSymm.mp hy.isHermitian
    conv_lhs => rw [← ofMat_toMat y]
    rw [inner_sub_left, inner_ofMat, inner_ofMat, ← frobInner_symPart _ hs, he,
      frobInner_sub_left, goePositive, toMat_ofMat]
    change frobInner P _ - _ - frobInner P _ = _
    ring
  constructor
  · rw [h _ (goePositive_psd x), goePositive, toMat_ofMat, neg_eq_zero,
      TighterWindow.posPart, frobInner_specMat]
    apply Finset.sum_eq_zero
    intro i _
    rcases le_total 0 (hS.eigenvalues i) with hi | hi
    · simp [q, neg_nonpos.mpr hi]
    · change q i * p i = _
      simp [p, hi]
  · intro y hy
    rw [h y hy]
    exact neg_nonpos.mpr (frobInner_specMat_nonneg hS (fun _ => le_max_right _ _) hy)

theorem goePositive_orthogonal (x : MatE d) :
    ⟪x,goePositive d x⟫ = ‖goePositive d x‖ ^ 2 := by
  have h := (goePositive_residual x).1
  rwa [inner_sub_left, real_inner_self_eq_norm_sq, sub_eq_zero] at h

theorem goePositive_lipschitz (d : ℕ) : LipschitzWith 1 (goePositive d) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  have h : ‖goePositive d x - goePositive d y‖ ^ 2 ≤
      ⟪x-y,goePositive d x - goePositive d y⟫ := by
    have hx := (goePositive_residual x).2 _ (goePositive_psd y)
    have hy := (goePositive_residual y).2 _ (goePositive_psd x)
    rw [inner_sub_left, real_inner_comm (goePositive d y) (goePositive d x)] at hx
    rw [inner_sub_left] at hy
    rw [norm_sub_sq_real, inner_sub_left, inner_sub_right, inner_sub_right,
      goePositive_orthogonal, goePositive_orthogonal]
    rw [real_inner_comm (goePositive d y) (goePositive d x)]
    linarith
  have h' := h.trans ((le_abs_self _).trans (abs_real_inner_le_norm _ _))
  nlinarith [norm_nonneg (x-y), norm_nonneg (goePositive d x - goePositive d y)]

/-! ## Quadratic error bound and derivative -/

private theorem goePositive_gap (x y : MatE d) :
    2 * ⟪x,goePositive d y⟫ - ‖goePositive d y‖ ^ 2 +
      ‖goePositive d y - goePositive d x‖ ^ 2 ≤ ‖goePositive d x‖ ^ 2 := by
  have h := (goePositive_residual x).2 _ (goePositive_psd y)
  rw [inner_sub_left] at h
  rw [norm_sub_sq_real, real_inner_comm (goePositive d x) (goePositive d y)]
  linarith

theorem goePositive_error (x h : MatE d) :
    ‖coneSup (x+h)^2 - coneSup x^2 - 2 * ⟪goePositive d x,h⟫‖ ≤ ‖h‖ ^ 2 := by
  have hlo := goePositive_gap (x+h) x
  rw [inner_add_left, goePositive_orthogonal, real_inner_comm (goePositive d x) h] at hlo
  have hhi := goePositive_gap x (x+h)
  have he := goePositive_orthogonal (x+h)
  rw [inner_add_left, real_inner_comm (goePositive d (x+h)) h] at he
  have hs := sq_nonneg ‖goePositive d (x+h) - goePositive d x - h‖
  rw [norm_sub_sq_real _ h, inner_sub_left] at hs
  rw [← goePositive_norm, ← goePositive_norm, Real.norm_eq_abs, abs_of_nonneg]
  · linarith
  · linarith [sq_nonneg ‖goePositive d x - goePositive d (x+h)‖]

theorem coneSup_sq_hasFDeriv (x : MatE d) :
    HasFDerivAt (fun y => coneSup y ^ 2) ((2:ℝ) • innerSL ℝ (goePositive d x)) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  refine Metric.eventually_nhds_iff.mpr ⟨ε, hε, fun h hh => ?_⟩
  rw [dist_zero_right] at hh
  exact (goePositive_error x h).trans
    (by rw [sq]; exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg _))

theorem goeGradient_chain {γ : ℝ → MatE d} {w : MatE d} {s : ℝ} (h : HasDerivAt γ w s) :
    HasDerivAt (fun t => goeProjectionFluctuation d (γ t)) ⟪goeGradient d (γ s), w⟫ s := by
  have he := (coneSup_sq_hasFDeriv (γ s)).comp_hasDerivAt s h
  have h' := (he.sub_const (haarCenter d)).div_const (d:ℝ)
  rw [goeGradient, real_inner_smul_left]
  convert h' using 1
  · rfl
  change 2/(d:ℝ) * ⟪goePositive d (γ s), w⟫ = 2 * ⟪goePositive d (γ s), w⟫ / (d:ℝ)
  ring

/-! ## Growth and Gaussian moments -/

theorem goeGradient_norm (x : MatE d) :
    ‖goeGradient d x‖ = (2/(d:ℝ))*coneSup x := by
  rw [goeGradient, norm_smul, Real.norm_of_nonneg (by positivity), goePositive_norm]

theorem goeGradient_growth (d : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ x, ‖goeGradient d x‖ ≤ B*(1+‖x‖)) ∧
      ∀ x, |goeProjectionFluctuation d x| ≤ B*(1+‖x‖)^2 := by
  let B := 2/(d:ℝ) + (1 + |haarCenter d|)/(d:ℝ)
  refine ⟨B, by unfold B; positivity, fun x => ?_, fun x => ?_⟩
  · rw [goeGradient_norm]
    exact mul_le_mul (le_add_of_nonneg_right (by positivity))
      ((coneSup_le_norm x).trans (le_add_of_nonneg_left zero_le_one))
      (coneSup_nonneg x) (by unfold B; positivity)
  · rw [goeProjectionFluctuation, abs_div, abs_of_nonneg (Nat.cast_nonneg d : (0:ℝ) ≤ d)]
    have h1 : coneSup x ^ 2 ≤ (1+‖x‖)^2 :=
      pow_le_pow_left₀ (coneSup_nonneg x)
        ((coneSup_le_norm x).trans (le_add_of_nonneg_left zero_le_one)) 2
    have h2 : 1 ≤ (1+‖x‖)^2 := by nlinarith [norm_nonneg x]
    calc
      _ ≤ ((1+|haarCenter d|)*(1+‖x‖)^2)/(d:ℝ) := by
        refine div_le_div_of_nonneg_right ((abs_sub _ _).trans ?_) (by positivity)
        rw [abs_of_nonneg (sq_nonneg _), add_mul, one_mul]
        exact add_le_add h1 (le_mul_of_one_le_right (abs_nonneg _) h2)
      _ = (1+|haarCenter d|)/(d:ℝ) * (1+‖x‖)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (sq_nonneg _)

theorem goeGradient_second (d : ℕ) :
    (∫ x, ‖goeGradient d x‖ ^ 2 ∂stdGaussian (MatE d)) =
      (2/(d:ℝ))^2 * haarCenter d := by
  simp_rw [goeGradient_norm, mul_pow]
  rw [integral_const_mul, integral_coneSup_sq]
  rfl

/-- All differential and Gaussian integrability hypotheses for the
rotation argument, with the exact centering and a uniform L² bound.
Paper: Successive sections, Section 5, ordinary PSD energy at the start. -/
theorem goeProjection_energy {d : ℕ} (hd : 0 < d) :
    GaussianPath.Energy (goeProjectionFluctuation d) (goeGradient d) := by
  refine ⟨((continuous_coneSup.pow 2).sub continuous_const).div_const _,
    (continuous_const (y := 2/(d:ℝ))).smul (goePositive_lipschitz d).continuous, fun h => goeGradient_chain h,
    goeGradient_growth d, ?_, ?_, ?_, ?_⟩
  · exact (integrable_coneSup_sq.sub (integrable_const (haarCenter d))).div_const _
  · unfold goeProjectionFluctuation
    rw [integral_div, integral_sub integrable_coneSup_sq (integrable_const _),
      integral_coneSup_sq, integral_const, probReal_univ, one_smul]
    change (haarCenter d - haarCenter d) / (d:ℝ) = 0
    simp
  · simp_rw [goeGradient_norm, mul_pow]
    exact integrable_coneSup_sq.const_mul _
  · rw [goeGradient_second, haarCenter]
    have h : (1:ℝ) ≤ d := by exact_mod_cast hd
    have h' : 0 < (d:ℝ) := by linarith
    field_simp
    linarith

end EllipsoidFitting.CriticalCLT
