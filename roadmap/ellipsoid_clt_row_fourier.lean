import roadmap.ellipsoid_clt_row_gaussian
import Mathlib.Analysis.Fourier.Convolution

/-!
# Positive-part inversion for the incoming row

The damped positive part is the convolution of two one-sided exponentials.
Fourier inversion recovers the original function with an absolutely
integrable kernel. The same kernel acts on the tilted row transform.
-/

noncomputable section

open MeasureTheory Matrix Set Filter Real
open scoped Convolution FourierTransform

namespace EllipsoidFitting.CriticalCLT.RowVariation

/-! ## Inverting the damped positive part -/

private def halfExp : ℝ → ℂ :=
  (Ioi 0).indicator fun t : ℝ => Complex.exp (-t)

private theorem halfExp_int : Integrable halfExp := by
  rw [halfExp, integrable_indicator_iff measurableSet_Ioi]
  simpa using integrableOn_exp_mul_complex_Ioi (a := -1) (by simp) 0

private def damped (t : ℝ) : ℂ := ↑(max t 0) * Complex.exp (-t)

private theorem damped_eq :
    damped = halfExp ⋆[ContinuousLinearMap.mul ℂ ℂ] halfExp := by
  funext y
  have he (t : ℝ) : halfExp t * halfExp (y-t) =
      (Ioo 0 y).indicator (fun _ => Complex.exp (-y)) t := by
    by_cases h : 0 < t
    · by_cases k : t < y
      · simp [halfExp, h, sub_pos.mpr k, k, ← Complex.exp_add]
        congr 1; ring
      · simp [halfExp, k, not_lt.mpr (sub_nonpos.mpr (le_of_not_gt k))]
    · simp [halfExp, h]
  change _ = ∫ t, halfExp t * halfExp (y-t)
  simp_rw [he]
  rw [integral_indicator measurableSet_Ioo, setIntegral_const, volume_real_Ioo, sub_zero,
    Complex.real_smul]
  rfl

/-- Vertical line of integration for the exponential tilt. -/
def line (u : ℝ) : ℂ := 1 + u * Complex.I

theorem line_ne (u : ℝ) : line u ≠ 0 := by
  intro h
  simpa [line] using congrArg Complex.re h

theorem line_norm_sq (u : ℝ) : ‖line u‖ ^ 2 = 1 + u^2 := by
  rw [Complex.sq_norm]; simp [line, Complex.normSq_apply, sq]

private theorem halfExp_fourier (w : ℝ) :
    𝓕 halfExp w = (line (2*π*w))⁻¹ := by
  have he (t : ℝ) :
      Complex.exp (↑(-2 * π * t * w) * Complex.I) • halfExp t =
      (Ioi 0).indicator (fun s : ℝ => Complex.exp (-line (2*π*w) * s)) t := by
    by_cases h : 0 < t
    · simp only [halfExp, indicator_of_mem (mem_Ioi.mpr h), smul_eq_mul,
        ← Complex.exp_add, line]
      push_cast
      congr 1
      ring
    · simp [halfExp, h]
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp_rw [he]
  rw [integral_indicator measurableSet_Ioi, integral_exp_mul_complex_Ioi (by simp [line])]
  simp

private theorem damped_fourier (w : ℝ) : 𝓕 damped w = ((line (2*π*w))^2)⁻¹ := by
  rw [damped_eq, Real.fourier_mul_convolution_eq halfExp_int halfExp_int, halfExp_fourier,
    ← sq, inv_pow]

private theorem damped_fourier_int : Integrable (𝓕 damped) := by
  rw [show 𝓕 damped = _ from funext damped_fourier]
  refine (integrable_norm_iff ?_).mp ?_
  · exact (show Continuous (fun w : ℝ => ((line (2*π*w))^2)⁻¹) from
      (show Continuous (fun w : ℝ => (line (2*π*w))^2) by unfold line; fun_prop).inv₀
        (fun w => pow_ne_zero _ (line_ne _))).aestronglyMeasurable
  simp only [norm_inv, norm_pow, line_norm_sq]
  exact integrable_inv_one_add_mul_sq (by positivity)

private theorem damped_inversion (y : ℝ) :
    (∫ w : ℝ, Complex.exp (line (2*π*w)*y) / (line (2*π*w))^2) = ↑(max y 0) := by
  have hi : Integrable damped := by
    rw [damped_eq]
    exact halfExp_int.integrable_convolution _ halfExp_int
  have hc : Continuous damped := by unfold damped; fun_prop
  have h := hi.fourierInv_fourier_eq damped_fourier_int (hc.continuousAt (x := y))
  rw [Real.fourierInv_eq'] at h
  have he (w : ℝ) : Complex.exp (line (2*π*w)*y) / (line (2*π*w))^2 =
      Complex.exp y * (Complex.exp (↑(2 * π * inner ℝ w y) * Complex.I) • 𝓕 damped w) := by
    rw [damped_fourier, smul_eq_mul, ← mul_assoc, ← Complex.exp_add, div_eq_mul_inv]
    simp only [Real.inner_apply, line]
    push_cast
    congr 2
    ring
  simp_rw [he]
  rw [integral_const_mul, h, damped, mul_left_comm, ← Complex.exp_add, add_neg_cancel,
    Complex.exp_zero, mul_one]

/-- Absolute Fourier inversion on the line with real part one.
Paper: Successive sections, Section 4, inversion before (7). -/
theorem positivePart_eq_integral (y : ℝ) :
    (↑(max y 0) : ℂ) = (2*π : ℝ)⁻¹ •
      ∫ u, Complex.exp (line u*y) / (line u)^2 := by
  rw [← damped_inversion]
  simpa only [abs_of_pos (by positivity : 0 < (2*π : ℝ)⁻¹)] using
    Measure.integral_comp_mul_left (fun u => Complex.exp (line u*y) / (line u)^2) (2*π)

/-! ## Inversion after expectation -/

section Expectation

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {Y W : Ω → ℝ}

/-- Moment transform of a real variable Y under a log weight W. -/
def tilt (μ : Measure Ω) (Y W : Ω → ℝ) (z : ℂ) : ℂ :=
  ∫ g, Complex.exp (z*Y g + W g) ∂μ

/-- Expectation of the weighted positive part, in the complex scalars
used by the characteristic function. -/
def weightedPart (μ : Measure Ω) (Y W : Ω → ℝ) : ℂ :=
  ∫ g, Complex.exp (W g) * ↑(max (Y g) 0) ∂μ

private theorem kernel_norm (y w u : ℝ) :
    ‖Complex.exp (line u*y + w) / (line u)^2‖ =
      Real.exp (y+w) * (1+u^2)⁻¹ := by
  rw [norm_div, norm_pow, line_norm_sq, Complex.norm_exp, div_eq_mul_inv]
  simp [line]

private theorem kernel_int (hy : Measurable Y) (hw : Measurable W)
    (hi : Integrable (fun g => Real.exp (Y g + W g)) μ) :
    Integrable (fun p : Ω × ℝ =>
      Complex.exp (line p.2*Y p.1 + W p.1) / (line p.2)^2) (μ.prod volume) := by
  refine (integrable_norm_iff ?_).mp ?_
  · unfold line
    exact (show Measurable _ by fun_prop).aestronglyMeasurable
  simp_rw [kernel_norm]
  exact hi.mul_prod integrable_inv_one_add_sq

private theorem kernel_swap (Y W : Ω → ℝ) (u : ℝ) :
    (∫ g, Complex.exp (line u*Y g + W g) / (line u)^2 ∂μ) =
      tilt μ Y W (line u) / (line u)^2 := integral_div _ _

variable [SFinite μ]

theorem tilt_int (hy : Measurable Y) (hw : Measurable W)
    (hi : Integrable (fun g => Real.exp (Y g + W g)) μ) :
    Integrable (fun u => tilt μ Y W (line u) / (line u)^2) := by
  simpa only [kernel_swap] using (kernel_int hy hw hi).integral_prod_right

/-- Fourier inversion can be applied to the tilted transform itself,
with no density assumption on the row law.
Paper: Successive sections, Section 4, inversion before (7). -/
theorem weightedPart_eq (hy : Measurable Y) (hw : Measurable W)
    (hi : Integrable (fun g => Real.exp (Y g + W g)) μ) :
    weightedPart μ Y W = (2*π : ℝ)⁻¹ • ∫ u, tilt μ Y W (line u) / (line u)^2 := by
  simp_rw [← kernel_swap]
  rw [← integral_integral_swap (f := fun g (u : ℝ) =>
      Complex.exp (line u*Y g + W g) / (line u)^2) (kernel_int hy hw hi),
    ← integral_smul]
  apply integral_congr_ae
  filter_upwards with g
  rw [positivePart_eq_integral, mul_smul_comm, ← integral_const_mul]
  refine congrArg (fun z : ℂ => (2*π : ℝ)⁻¹ • z) ?_
  apply integral_congr_ae
  filter_upwards with u
  rw [← mul_div_assoc, ← Complex.exp_add, add_comm (↑(W g) : ℂ)]

end Expectation

/-! ## The tilted rank-one law -/

variable {d : ℕ}

/-- Pairing with the row a/d. For the normalized V in (6), take X = √d V. -/
def rowPair (X : Mat d) (g : Fin d → ℝ) := frobInner (pilotRowDirection g) X

/-- Logarithm of the change of Gaussian density for the probe G in (3). -/
def rowWeight (G : Mat d) (T : ℝ) (g : Fin d → ℝ) :=
  -(T * rowPair G g) - T^2 * frobInner (pilotRowDirection g) (pilotRowDirection g) / 2

/-- The exponential transform for the incoming Gaussian vector, before inversion.
Paper: Successive sections, Section 3, left hand side of (6). -/
def rowTilt (X G : Mat d) (T : ℝ) :=
  tilt (standardPointLaw d) (rowPair X) (rowWeight G T)

/-- The weighted positive part averaged over a single fresh row. -/
def rowPart (X G : Mat d) (T : ℝ) :=
  weightedPart (standardPointLaw d) (rowPair X) (rowWeight G T)

private theorem pair_meas (X : Mat d) : Measurable (rowPair X) := by
  unfold rowPair
  simp_rw [pilotRowDirection_inner]
  fun_prop

private theorem weight_meas (G : Mat d) (T : ℝ) : Measurable (rowWeight G T) := by
  have h := pair_meas G
  unfold rowWeight
  simp_rw [pilotRowDirection_sq]
  unfold radiusSq
  fun_prop

private theorem direction_bound (X G A : Mat d) {T : ℝ} (ht : T ≠ 0) :
    frobInner A X + (-(T * frobInner A G) - T^2 * frobInner A A / 2) ≤
    frobInner (T⁻¹ • X - G) (T⁻¹ • X - G) / 2 := by
  let B := T⁻¹ • X - G
  have h := frobInner_self_nonneg (B - T • A)
  have hab : frobInner A B = T⁻¹ * frobInner A X - frobInner A G := by
    unfold B
    rw [frobInner_sub_right, frobInner_comm A (T⁻¹ • X),
      frobInner_smul_left, frobInner_comm X A]
  rw [frobInner_sub_right, frobInner_comm _ B, frobInner_comm _ (T • A),
    frobInner_sub_right B, frobInner_sub_right (T • A), frobInner_comm B (T • A),
    frobInner_smul_left, frobInner_smul_left, frobInner_comm A (T • A),
    frobInner_smul_left, hab] at h
  change _ ≤ frobInner B B / 2
  simp only [mul_sub, ← mul_assoc, mul_inv_cancel₀ ht, one_mul] at h
  nlinarith

/-- For each nonzero shift, the negative quartic term guarantees
integrability for *every* linear test, without spectral restrictions. -/
theorem row_exp_int (X G : Mat d) {T : ℝ} (ht : T ≠ 0) :
    Integrable (fun g => Real.exp (rowPair X g + rowWeight G T g)) (standardPointLaw d) := by
  refine (integrable_const (Real.exp (frobInner (T⁻¹ • X - G) (T⁻¹ • X - G) / 2))).mono'
    ((pair_meas X).add (weight_meas G T)).exp.aestronglyMeasurable ?_
  filter_upwards with g
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  exact direction_bound X G _ ht

theorem rowTilt_int (X G : Mat d) {T : ℝ} (ht : T ≠ 0) :
    Integrable (fun u => rowTilt X G T (line u) / (line u)^2) :=
  tilt_int (pair_meas _) (weight_meas _ _) (row_exp_int X G ht)

/-- Inversion for the actual rank-one transform, at any nonzero time. -/
theorem rowPart_eq (X G : Mat d) {T : ℝ} (ht : T ≠ 0) :
    rowPart X G T = (2*π : ℝ)⁻¹ • ∫ u, rowTilt X G T (line u) / (line u)^2 :=
  weightedPart_eq (pair_meas _) (weight_meas _ _) (row_exp_int X G ht)

theorem rowTilt_neg (X G : Mat d) (T : ℝ) (z : ℂ) :
    rowTilt (-X) G (-T) z = rowTilt X G (-T) (-z) := by
  have he (g : Fin d → ℝ) : rowPair (-X) g = -rowPair X g := by
    rw [rowPair, rowPair, frobInner_comm, ← neg_one_smul ℝ X, frobInner_smul_left,
      neg_one_mul, frobInner_comm]
  simp_rw [rowTilt, tilt, he, Complex.ofReal_neg, mul_neg, neg_mul]

/-! ## Cancellation of odd terms before integrating -/

/-- Invert an approximation to the two transforms at once. The common
term D contributes twice and the odd correction P drops out exactly.
The bound is independent of P, even if P is much larger than ε.
Paper: Successive sections, Section 4, cancellation before (7) and (9). -/
theorem signed_estimate (X G : Mat d) {T : ℝ} (ht : T ≠ 0)
    (D P : ℝ → ℂ) (hD : Integrable (fun u => D u / (line u)^2))
    {ε : ℝ}
    (hpos : ∀ u, ‖rowTilt X G T (line u) - (D u + P u)‖ ≤ ε)
    (hneg : ∀ u, ‖rowTilt X G (-T) (-line u) - (D u - P u)‖ ≤ ε) :
    ‖rowPart X G T + rowPart (-X) G (-T) -
       (π : ℝ)⁻¹ • ∫ u, D u / (line u)^2‖ ≤ ε := by
  let f := fun u => rowTilt X G T (line u) / (line u)^2
  let g := fun u => rowTilt (-X) G (-T) (line u) / (line u)^2
  let h := fun u => D u / (line u)^2
  let r := fun u => f u + g u - (h u + h u)
  have hf : Integrable f := rowTilt_int X G ht
  have hg : Integrable g := rowTilt_int (-X) G (neg_ne_zero.mpr ht)
  have hh : Integrable h := hD
  have hr : Integrable r := (hf.add hg).sub (hh.add hh)
  have hrb (u : ℝ) : ‖r u‖ ≤ (ε + ε) * (1 + u^2)⁻¹ := by
    have he : r u = ((rowTilt X G T (line u) - (D u + P u)) +
        (rowTilt X G (-T) (-line u) - (D u - P u))) / (line u)^2 := by
      unfold r f g h
      rw [rowTilt_neg]
      ring
    rw [he, norm_div, norm_pow, line_norm_sq, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right
      ((norm_add_le _ _).trans (add_le_add (hpos u) (hneg u))) (by positivity)
  have hri : ‖∫ u, r u‖ ≤ (ε+ε) * π := by
    refine (norm_integral_le_integral_norm _).trans ?_
    have b := integral_mono hr.norm (integrable_inv_one_add_sq.const_mul (ε+ε)) hrb
    rwa [integral_const_mul, integral_univ_inv_one_add_sq] at b
  have he : (π : ℝ)⁻¹ = (2*π : ℝ)⁻¹ + (2*π : ℝ)⁻¹ := by ring
  rw [rowPart_eq X G ht, rowPart_eq (-X) G (neg_ne_zero.mpr ht), he,
    add_smul, ← smul_add, ← smul_add, ← smul_sub,
    ← integral_add hf hg, ← integral_add hh hh, ← integral_sub (hf.fun_add hg) (hh.fun_add hh),
    norm_smul, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left hri (by positivity : 0 ≤ (2*π)⁻¹)).trans ?_
  exact le_of_eq (by field_simp; ring)

open ProbabilityTheory

/-- The mean positive part of a normal variable with variance one. -/
def normalPart (w : ℝ) : ℝ := ∫ y, max y 0 ∂gaussianReal w 1

private theorem normal_int (w : ℝ) :
    Integrable (fun g => Real.exp (id g + (fun _ => (0:ℝ)) g)) (gaussianReal w 1) := by
  simpa using integrable_exp_mul_gaussianReal (μ := w) (v := 1) 1

private theorem normal_tilt (w : ℝ) (z : ℂ) :
    tilt (gaussianReal w 1) id (fun _ => 0) z = Complex.exp (z*w + z^2/2) := by
  simpa [tilt, complexMGF] using complexMGF_id_gaussianReal (μ := w) (v := 1) z

theorem normalPart_integral (w : ℝ) :
    (normalPart w : ℂ) = (2*π : ℝ)⁻¹ •
      ∫ u, Complex.exp (line u*w + (line u)^2/2) / (line u)^2 := by
  have h := weightedPart_eq measurable_id measurable_const (normal_int w)
  simp_rw [normal_tilt] at h
  simpa [weightedPart, normalPart, integral_complex_ofReal] using h

/-- An ε-accurate two-sign transform approximation gives the same ε
accuracy for the leading positive-part term; no loss of a cutoff factor.
Paper: Successive sections, Section 4, leading term of (7). -/
theorem signed_normal_estimate (X G : Mat d) {T : ℝ} (ht : T ≠ 0)
    (w : ℝ) (P : ℝ → ℂ) {ε : ℝ}
    (hp : ∀ u, ‖rowTilt X G T (line u) -
      (Complex.exp (line u*w + (line u)^2/2) + P u)‖ ≤ ε)
    (hn : ∀ u, ‖rowTilt X G (-T) (-line u) -
      (Complex.exp (line u*w + (line u)^2/2) - P u)‖ ≤ ε) :
    ‖rowPart X G T + rowPart (-X) G (-T) - 2 * ↑(normalPart w)‖ ≤ ε := by
  have hi := tilt_int measurable_id measurable_const (normal_int w)
  simp_rw [normal_tilt] at hi
  rw [normalPart_integral, two_mul, ← add_smul,
    show (2*π : ℝ)⁻¹ + (2*π : ℝ)⁻¹ = π⁻¹ by ring]
  exact signed_estimate X G ht _ P hi hp hn

/-! ## The leading constant in the one-row drift -/

private theorem triangle (y : ℝ) :
    IntegrableOn (fun s => max (y - s) 0) (Ioi (0:ℝ)) ∧
    (∫ s in Ioi (0:ℝ), max (y - s) 0) = (max y 0)^2/2 := by
  let r := max y 0
  have hr : 0 ≤ r := le_max_right _ _
  have he : (Ioi (0:ℝ)).indicator (fun s => max (y - s) 0) =
      (Ioc 0 r).indicator (fun s => r - s) := by
    funext s
    by_cases h : 0 < s
    · rw [indicator_of_mem (mem_Ioi.mpr h)]
      by_cases h' : s ≤ r
      · have hy : 0 ≤ y := by unfold r at h'; grind
        rw [indicator_of_mem (show s ∈ Ioc 0 r from ⟨h,h'⟩)]
        rw [show r = y from max_eq_left hy] at h' ⊢
        exact max_eq_left (sub_nonneg.mpr h')
      · rw [indicator_of_notMem (show s ∉ Ioc 0 r from fun k => h' k.2)]
        exact max_eq_right (sub_nonpos.mpr ((le_max_left y 0).trans (le_of_not_ge h')))
    · simp [h]
  constructor
  · rw [← integrable_indicator_iff measurableSet_Ioi, he,
      integrable_indicator_iff measurableSet_Ioc]
    exact (show Continuous (fun s : ℝ => r - s) by fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · rw [← integral_indicator measurableSet_Ioi, he, integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le hr, intervalIntegral.integral_sub (g := fun x : ℝ => x)
        (intervalIntegrable_const) (continuous_id.intervalIntegrable _ _),
      intervalIntegral.integral_const, integral_id]
    simp only [smul_eq_mul, r]
    ring

private theorem half_sq_int : Integrable (fun y => (max y 0)^2) (gaussianReal 0 1) := by
  have h : Integrable (fun y : ℝ => y ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' 2 (by simp)).integrable_sq
  refine h.mono' (by fun_prop) (.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  rcases le_total 0 y with e|e
  · rw [max_eq_left e]
  · rw [max_eq_right e]
    simpa using sq_nonneg y

private theorem half_sq_mean :
    (∫ y, (max y 0)^2 ∂gaussianReal 0 1) = 1/2 := by
  let μ := gaussianReal 0 1
  have hn : Measure.map (fun y : ℝ => -y) μ = μ := by simp [μ, gaussianReal_map_neg]
  have hi : Integrable (fun y => (max (-y) 0)^2) μ :=
    (integrable_map_measure (by fun_prop : AEStronglyMeasurable (fun y : ℝ => (max y 0)^2)
      (Measure.map (fun y : ℝ => -y) μ)) (by fun_prop)).mp (by rw [hn]; exact half_sq_int)
  have he : (∫ y, (max (-y) 0)^2 ∂μ) = ∫ y, (max y 0)^2 ∂μ := by
    rw [← integral_map (φ := fun y : ℝ => -y) (f := fun y : ℝ => (max y 0)^2)
      (by fun_prop) (by fun_prop), hn]
  have hv : (∫ y : ℝ, y^2 ∂μ) = 1 := by
    have h := variance_eq_integral (μ := μ) (X := id) measurable_id.aemeasurable
    simpa [μ] using h.symm
  have hs (y : ℝ) : y^2 = (max y 0)^2 + (max (-y) 0)^2 := by
    cases le_total 0 y with
    | inl h => simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    | inr h => simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
  conv_lhs at hv => arg 2; ext y; rw [hs]
  rw [integral_add half_sq_int hi, he] at hv
  change (∫ y, (max y 0)^2 ∂μ) = 1/2
  linarith

private theorem normalPart_shift (s : ℝ) :
    normalPart (-s) = ∫ y, max (y-s) 0 ∂gaussianReal 0 1 := by
  have h := gaussianReal_map_sub_const (μ := 0) (v := 1) s
  rw [zero_sub] at h
  rw [normalPart, ← h, integral_map (by fun_prop) (by fun_prop)]

private theorem triangle_int :
    Integrable (fun p : ℝ × ℝ => max (p.1-p.2) 0)
      ((gaussianReal 0 1).prod (volume.restrict (Ioi 0))) := by
  refine (integrable_prod_iff (by fun_prop)).mpr
    ⟨.of_forall fun y => (triangle y).1, ?_⟩
  simp_rw [Real.norm_of_nonneg (le_max_right _ _), fun y => (triangle y).2]
  exact half_sq_int.div_const _

theorem normalPart_int : IntegrableOn (fun s => normalPart (-s)) (Ioi 0) := by
  simp_rw [normalPart_shift]
  exact triangle_int.integral_prod_right

theorem normalPart_mean : (∫ s in Ioi (0:ℝ), normalPart (-s)) = 1/4 := by
  simp_rw [normalPart_shift]
  rw [← integral_integral_swap (f := fun y s => max (y-s) 0) triangle_int]
  simp_rw [fun y => (triangle y).2]
  rw [integral_div, half_sq_mean]
  norm_num

/-- The two orientations of the leading term integrate to one half at
every positive projection length. The normalization here is for F, half
the squared projection length.
Paper: Successive sections, Section 4, leading constant in (7). -/
theorem normal_drift {r : ℝ} (hr : 0 < r) :
    (∫ T in Ioi (0:ℝ), 2*r*normalPart (-(r*T))) = 1/2 := by
  rw [integral_const_mul, integral_comp_mul_left_Ioi (fun s => normalPart (-s)) 0 hr,
    mul_zero, normalPart_mean, smul_eq_mul]
  field_simp
  ring

/-! ## Quantitative truncation at scaled time p -/

theorem normalPart_upper (s : ℝ) {p : ℝ} (hp : 0 < p) :
    normalPart (-s) ≤ Real.exp (p^2/2) / p * Real.exp (-p*s) := by
  have he := (integrable_exp_mul_gaussianReal (μ := -s) (v := 1) p).div_const p
  have hm := integral_mono_of_nonneg (μ := gaussianReal (-s) 1)
    (f := fun y => max y 0) (.of_forall fun y => le_max_right _ _) he
    (.of_forall fun y => show max y 0 ≤ Real.exp (p*y)/p by
      rw [le_div_iff₀ hp, mul_comm, mul_max_of_nonneg _ _ hp.le, mul_zero]
      exact max_le (by linarith [Real.add_one_le_exp (p*y)]) (Real.exp_pos _).le)
  refine hm.trans_eq ?_
  rw [integral_div]
  change mgf id (gaussianReal (-s) 1) p / p = _
  rw [mgf_id_gaussianReal, div_mul_eq_mul_div, ← Real.exp_add]
  simp only [NNReal.coe_one]
  congr 2
  ring

/-- Exponential bound for the discarded tail of the leading term,
including the correct polynomial prefactor. -/
theorem normalPart_tail {p : ℝ} (hp : 0 < p) :
    (∫ s in Ioi p, normalPart (-s)) ≤ Real.exp (-(p^2)/2) / p^2 := by
  have h := integral_mono (normalPart_int.mono_set (Ioi_subset_Ioi hp.le))
    ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hp) p).const_mul (Real.exp (p^2/2)/p))
    (fun s => normalPart_upper s hp)
  refine h.trans_eq ?_
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hp), neg_div_neg_eq,
    div_mul_div_comm, ← Real.exp_add, ← sq]
  ring_nf

theorem normalPart_cutoff {p : ℝ} (hp : 0 < p) :
    ‖(∫ s in Ioc 0 p, 2 * (normalPart (-s) : ℂ)) - 1/2‖ ≤
      2 * Real.exp (-(p^2)/2) / p^2 := by
  have hi : IntegrableOn (fun s => normalPart (-s)) (Ioc 0 p) := normalPart_int.mono_set Ioc_subset_Ioi_self
  have hj := normalPart_int.mono_set (Ioi_subset_Ioi hp.le)
  have h := setIntegral_union (Ioc_disjoint_Ioi (le_refl p)) measurableSet_Ioi hi hj
  rw [Ioc_union_Ioi_eq_Ioi hp.le, normalPart_mean] at h
  have he : (∫ s in Ioc 0 p, 2 * (normalPart (-s) : ℂ)) - 1/2 =
      - (↑(2 * ∫ s in Ioi p, normalPart (-s)) : ℂ) := by
    rw [integral_const_mul, integral_complex_ofReal, eq_sub_of_add_eq' h.symm]
    push_cast
    ring
  have hn : 0 ≤ ∫ s in Ioi p, normalPart (-s) :=
    integral_nonneg (fun _ => integral_nonneg (fun _ => le_max_right _ _))
  rw [he, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (normalPart_tail hp) (by norm_num)

theorem rowPart_meas (X G : Mat d) : Measurable (rowPart X G) := by
  have h₁ : Measurable (fun p : ℝ × (Fin d → ℝ) => rowPair X p.2) := (pair_meas X).comp measurable_snd
  have h₂ : Measurable (fun p : ℝ × (Fin d → ℝ) => rowPair G p.2) := (pair_meas G).comp measurable_snd
  have h : Measurable (fun p : ℝ × (Fin d → ℝ) =>
      Complex.exp (rowWeight G p.1 p.2) * ↑(max (rowPair X p.2) 0)) := by
    simp_rw [rowWeight, pilotRowDirection_sq]
    unfold radiusSq
    fun_prop
  exact (h.stronglyMeasurable.integral_prod_right' (ν := standardPointLaw d)).measurable

/-- A uniform signed transform approximation at times through p/r
implies an explicit one-row drift estimate on the same truncated interval.
The integration variable here is s = r T.
Paper: Successive sections, Section 4, truncated part of (7). -/
theorem truncated_drift (X G : Mat d) {p r ε : ℝ} (hp : 0 < p) (hr : 0 < r)
    (P : ℝ → ℝ → ℂ)
    (hpos : ∀ s ∈ Ioc (0:ℝ) p, ∀ u,
      ‖rowTilt X G (s/r) (line u) -
        (Complex.exp (line u*↑(-s) + (line u)^2/2) + P s u)‖ ≤ ε)
    (hneg : ∀ s ∈ Ioc (0:ℝ) p, ∀ u,
      ‖rowTilt X G (-(s/r)) (-line u) -
        (Complex.exp (line u*↑(-s) + (line u)^2/2) - P s u)‖ ≤ ε) :
    ‖(∫ s in Ioc 0 p, rowPart X G (s/r) + rowPart (-X) G (-(s/r))) - 1/2‖ ≤
      ε*p + 2*Real.exp (-(p^2)/2) / p^2 := by
  let f := fun s => rowPart X G (s/r) + rowPart (-X) G (-(s/r))
  let g := fun s => 2 * (normalPart (-s) : ℂ)
  have hb : ∀ s ∈ Ioc (0:ℝ) p, ‖f s - g s‖ ≤ ε := fun s hs =>
    signed_normal_estimate X G (div_pos hs.1 hr).ne' (-s) (P s) (hpos s hs) (hneg s hs)
  have hg : IntegrableOn g (Ioc 0 p) := by
    have h : IntegrableOn (fun s => normalPart (-s)) (Ioc 0 p) :=
      normalPart_int.mono_set Ioc_subset_Ioi_self
    exact h.ofReal.const_mul _
  have hm : Measurable f := ((rowPart_meas X G).comp (by fun_prop :
    Measurable (fun s : ℝ => s/r))).add ((rowPart_meas (-X) G).comp
      (by fun_prop : Measurable (fun s : ℝ => -(s/r))))
  have hi : IntegrableOn (fun s => f s - g s) (Ioc 0 p) :=
    IntegrableOn.of_bound (measure_Ioc_lt_top)
      (hm.aestronglyMeasurable.sub hg.aestronglyMeasurable) ε
      ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall hb))
  have hf : IntegrableOn f (Ioc 0 p) := by
    simpa only [sub_add_cancel] using hi.fun_add hg
  have ht := norm_setIntegral_le_of_norm_le_const (μ := volume) (measure_Ioc_lt_top) hb
  rw [integral_sub hf hg, volume_real_Ioc, sub_zero, max_eq_left hp.le] at ht
  exact (norm_sub_le_norm_sub_add_norm_sub _ (∫ s in Ioc 0 p, g s) _).trans
    (add_le_add ht (normalPart_cutoff hp))

/-! ## Application to the translated characteristic integrand -/

variable {m : ℕ}

/-- Gaussian density ratio times the descending Fourier derivative.
The original probe is kept fixed to allow averaging over the new row. -/
def weightedFourier (v : Fin m → Fin d → ℝ) (l : ℕ) (u : ℝ) (A G : Mat d) (T : ℝ) : ℂ :=
  Real.exp (T * frobInner A G - T^2 * frobInner A A / 2) • fourier v l u A G

theorem translated_eq_weightedFourier (v : Fin m → Fin d → ℝ) (l : ℕ) (u : ℝ)
    (A : Mat d) (T : ℝ) :
    translated v l u A T = ∫ z : RowNoise d, weightedFourier v l u A
      (canonicalGaussian z.2.2) T ∂rowNoiseLaw d := rfl

/-- Both orientations of the integrand in (3) after fresh-row averaging. -/
def freshFourier (v : Fin m → Fin d → ℝ) (l : ℕ) (u : ℝ) (G : Mat d) (T : ℝ) : ℂ :=
  (∫ g, weightedFourier v l u (-(pilotRowDirection g)) G T ∂standardPointLaw d) +
  (∫ g, weightedFourier v l u (pilotRowDirection g) G T ∂standardPointLaw d)

private theorem pair_neg_left (A G : Mat d) : frobInner (-A) G = -frobInner A G := by
  rw [← neg_one_smul ℝ A, frobInner_smul_left, neg_one_mul]

private theorem pair_neg_right (A G : Mat d) : frobInner A (-G) = -frobInner A G := by
  rw [frobInner_comm, pair_neg_left, frobInner_comm]

private theorem weightedFourier_neg (v : Fin m → Fin d → ℝ) (l : ℕ) (u : ℝ)
    {X G : Mat d} {r : ℝ} (hr : 0 < r) (hx : prefixProjection v l G = r • X)
    (T : ℝ) (g : Fin d → ℝ) :
    weightedFourier v l u (-(pilotRowDirection g)) G T =
      Complex.exp (rowWeight G T g) * ↑(max (rowPair X g) 0) *
        (↑(2*r) * phaseDeriv (u/d) (prefixEnergy v l G)) := by
  have h (A : Mat d) : frobInner A (r • X) = r * frobInner A X := by
    rw [frobInner_comm, frobInner_smul_left, frobInner_comm]
  have he (a : ℝ) : 2 * (r * a) = (2*r) * a := by ring
  have hm (a : ℝ) : max ((2*r)*a) 0 = (2*r) * max a 0 := by
    rw [mul_max_of_nonneg _ _ (by positivity), mul_zero]
  simp only [weightedFourier, fourier, falling, hx, pair_neg_left, pair_neg_right, neg_neg,
    h, he, hm, mul_neg, rowWeight, rowPair, Complex.real_smul, Complex.ofReal_mul,
    Complex.ofReal_exp]
  ring

private theorem weightedFourier_pos (v : Fin m → Fin d → ℝ) (l : ℕ) (u : ℝ)
    {X G : Mat d} {r : ℝ} (hr : 0 < r) (hx : prefixProjection v l G = r • X)
    (T : ℝ) (g : Fin d → ℝ) :
    weightedFourier v l u (pilotRowDirection g) G T =
      Complex.exp (rowWeight G (-T) g) * ↑(max (rowPair (-X) g) 0) *
        (↑(2*r) * phaseDeriv (u/d) (prefixEnergy v l G)) := by
  have h (A : Mat d) : frobInner A (r • X) = r * frobInner A X := by
    rw [frobInner_comm, frobInner_smul_left, frobInner_comm]
  have he (a : ℝ) : -(2 * (r * a)) = (2*r) * (-a) := by ring
  have hm (a : ℝ) : max ((2*r)*a) 0 = (2*r) * max a 0 := by
    rw [mul_max_of_nonneg _ _ (by positivity), mul_zero]
  simp only [weightedFourier, fourier, falling, hx, rowPair, pair_neg_right,
    h, he, hm, rowWeight, neg_mul, neg_neg, neg_sq, Complex.real_smul, Complex.ofReal_mul,
    Complex.ofReal_exp]
  ring

/-- Scale out the projection length before applying the tilt. This
calculation fixes the signs of T and z simultaneously.
Paper: Successive sections, Sections 1 and 4, equations (3) and (7). -/
theorem freshFourier_eq (v : Fin m → Fin d → ℝ) (l : ℕ) (u : ℝ)
    {X G : Mat d} {r : ℝ} (hr : 0 < r) (hx : prefixProjection v l G = r • X) (T : ℝ) :
    freshFourier v l u G T =
      (rowPart X G T + rowPart (-X) G (-T)) *
        (↑(2*r) * phaseDeriv (u/d) (prefixEnergy v l G)) := by
  simp_rw [freshFourier, weightedFourier_neg v l u hr hx, weightedFourier_pos v l u hr hx,
    integral_mul_const, ← add_mul]
  rfl

/-- Quantitative drift for the actual Fourier test in the scaled time
variable. The derivative acts on the squared projection length, so the
one-row leading coefficient is one.
Paper: Successive sections, Section 4, Fourier version of (7). -/
theorem freshFourier_drift (v : Fin m → Fin d → ℝ) (l : ℕ) (u : ℝ)
    {X G : Mat d} {p r ε : ℝ} (hp : 0 < p) (hr : 0 < r)
    (hx : prefixProjection v l G = r • X) (P : ℝ → ℝ → ℂ)
    (hpos : ∀ s ∈ Ioc (0:ℝ) p, ∀ a,
      ‖rowTilt X G (s/r) (line a) -
        (Complex.exp (line a*↑(-s) + (line a)^2/2) + P s a)‖ ≤ ε)
    (hneg : ∀ s ∈ Ioc (0:ℝ) p, ∀ a,
      ‖rowTilt X G (-(s/r)) (-line a) -
        (Complex.exp (line a*↑(-s) + (line a)^2/2) - P s a)‖ ≤ ε) :
    ‖(∫ s in Ioc 0 p, r⁻¹ • freshFourier v l u G (s/r)) -
      phaseDeriv (u/d) (prefixEnergy v l G)‖ ≤
      (ε*p + 2*Real.exp (-(p^2)/2) / p^2) * (2 * |u / (d:ℝ)|) := by
  let D := phaseDeriv (u/d) (prefixEnergy v l G)
  have hD : ‖D‖ = |u / (d:ℝ)| := by
    simp only [D, phaseDeriv, phase, norm_mul, Complex.norm_exp_ofReal_mul_I,
      Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, mul_one, one_mul]
  have he (z : ℂ) : r⁻¹ • (z * (↑(2*r) * D)) - D = (z - 1/2) * (2 * D) := by
    have h : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    rw [Complex.real_smul]
    push_cast
    field_simp
  simp_rw [freshFourier_eq v l u hr hx, integral_smul, integral_mul_const]
  rw [he, norm_mul, norm_mul, hD, Complex.norm_ofNat]
  exact mul_le_mul_of_nonneg_right (truncated_drift X G hp hr P hpos hneg) (by positivity)


/-! ## Restricting the approximation to the central frequencies -/

/-- Gaussian part of the transform after the substitution s = r T. -/
def leading (s a : ℝ) : ℂ := Complex.exp (line a*↑(-s) + (line a)^2/2)

theorem leading_norm (s a : ℝ) : ‖leading s a‖ = Real.exp (-s + (1-a^2)/2) := by
  rw [leading, Complex.norm_exp]
  congr 1
  simp [line, sq, div_eq_mul_inv]

private theorem central_error (A Z B C : ℂ) {ε δ : ℝ}
    (ha : ‖A - Z * B * (1+C)‖ ≤ ε) (hb : ‖B-1‖ ≤ δ)
    (hz : ‖Z‖ ≤ Real.exp (1/2)) :
    ‖A - (Z + Z * B * C)‖ ≤ ε + Real.exp (1/2) * δ := by
  rw [show A - (Z + Z*B*C) = (A - Z*B*(1+C)) + Z*(B-1) by ring]
  refine (norm_add_le _ _).trans (add_le_add ha ?_)
  rw [norm_mul]
  exact mul_le_mul hz hb (norm_nonneg _) (Real.exp_pos _).le

private theorem outer_error (A : ℂ) {ε p s a : ℝ} (hs : 0 < s)
    (hpa : p < |a|) (hp : 0 < p) (ha : ‖A‖ ≤ ε) :
    ‖A - leading s a‖ ≤ ε + Real.exp ((1-p^2)/2) := by
  refine (norm_sub_le _ _).trans (add_le_add ha ?_)
  rw [leading_norm, Real.exp_le_exp]
  have h : p^2 ≤ a^2 := by
    simpa using pow_le_pow_left₀ hp.le hpa.le 2
  linarith

/-- Separate errors for the central approximation, the scalar multiplier,
and the tails. The odd correction C is *only* needed for |a| ≤ p. The
multiplier B in (6) is exp((T²/2)(τ H² − n/d²)), and the central error
may include all the second-order terms when estimating (7).
Paper: Successive sections, Sections 3–4, equations (6) and (7). -/
theorem freshFourier_drift_cutoff (v : Fin m → Fin d → ℝ) (l : ℕ) (u : ℝ)
    {X G : Mat d} {p r ε δ η : ℝ} (hp : 0 < p) (hr : 0 < r)
    (hx : prefixProjection v l G = r • X) (B : ℝ → ℂ) (C : ℝ → ℝ → ℂ)
    (hB : ∀ s ∈ Ioc (0:ℝ) p, ‖B s - 1‖ ≤ δ)
    (hc : ∀ s ∈ Ioc (0:ℝ) p, ∀ a : ℝ, |a| ≤ p →
      ‖rowTilt X G (s/r) (line a) - leading s a * B s * (1 + C s a)‖ ≤ ε ∧
      ‖rowTilt X G (-(s/r)) (-line a) - leading s a * B s * (1 - C s a)‖ ≤ ε)
    (ht : ∀ s ∈ Ioc (0:ℝ) p, ∀ a : ℝ, p < |a| →
      ‖rowTilt X G (s/r) (line a)‖ ≤ η ∧
      ‖rowTilt X G (-(s/r)) (-line a)‖ ≤ η) :
    let e := max (ε + Real.exp (1/2)*δ) (η + Real.exp ((1-p^2)/2))
    ‖(∫ s in Ioc 0 p, r⁻¹ • freshFourier v l u G (s/r)) -
      phaseDeriv (u/d) (prefixEnergy v l G)‖ ≤
      (e*p + 2*Real.exp (-(p^2)/2) / p^2) * (2 * |u / (d:ℝ)|) := by
  let P := fun s a => if |a| ≤ p then leading s a * B s * C s a else 0
  have hz (s a : ℝ) (hs : 0 < s) : ‖leading s a‖ ≤ Real.exp (1/2) := by
    rw [leading_norm, Real.exp_le_exp]
    nlinarith [sq_nonneg a]
  refine freshFourier_drift v l u hp hr hx P ?_ ?_
  · intro s hs a
    unfold P
    by_cases h : |a| ≤ p
    · rw [ite_eq_left h]
      exact le_max_of_le_left (central_error _ _ _ _ (hc s hs a h).1 (hB s hs) (hz s a hs.1))
    · rw [ite_eq_right h, add_zero]
      exact le_max_of_le_right (outer_error _ hs.1 (not_le.mp h) hp (ht s hs a (not_le.mp h)).1)
  · intro s hs a
    unfold P
    by_cases h : |a| ≤ p
    · rw [ite_eq_left h]
      have e := central_error (rowTilt X G (-(s/r)) (-line a)) (leading s a) (B s)
        (-(C s a)) (ε := ε) (by rw [← sub_eq_add_neg]; exact (hc s hs a h).2)
        (hB s hs) (hz s a hs.1)
      rw [mul_neg, ← sub_eq_add_neg] at e
      exact le_max_of_le_left e
    · rw [ite_eq_right h, sub_zero]
      exact le_max_of_le_right (outer_error _ hs.1 (not_le.mp h) hp (ht s hs a (not_le.mp h)).2)

end EllipsoidFitting.CriticalCLT.RowVariation
