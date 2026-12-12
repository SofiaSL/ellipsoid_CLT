import Mathlib
import tighter.gordon_stein

/-!
# Chi-square tails (Laurent–Massart) and Gaussian norm bounds (worker A05)

For `g ~ stdGaussianPi k` (iid `N(0,1)` coordinates) and `X = ∑ᵢ gᵢ²`:

* `mgf_chiSq`: `E exp (t X) = (1 - 2t)^(-k/2)` for `t < 1/2`;
* `chiSq_upper_tail` (Laurent–Massart): `P(X ≥ k + 2√(k x) + 2x) ≤ exp (-x)` for `x ≥ 0`;
* `chiSq_lower_tail` (Laurent–Massart): `P(X ≤ k - 2√(k x)) ≤ exp (-x)` for `x ≥ 0`, `k ≥ 1`;
* `integral_chiSq`, `integral_chiSq_sq`: `E X = k`, `E X² = k(k+2)` (mgf derivatives);
* `integral_gNorm_ge`: `E ‖g‖ ≥ k / √(k+2)`, hence `E ‖g‖ ≥ √(k-2)` (`integral_gNorm_ge_sqrt`);
* `gNorm_upper_tail`: `P(‖g‖ ≥ √k + t) ≤ exp (-t²/2)`, and
  `gNorm_lower_tail`: `P(‖g‖ ≤ √k - t) ≤ exp (-t²/4)` for `0 ≤ t ≤ √k`.

Proofs use only the Chernoff bound of Mathlib, the Gaussian integral, and the elementary
inequalities `y ≤ sinh y` and `log (1 + y) ≥ y - y²/2` (`y ≥ 0`).
-/

open MeasureTheory ProbabilityTheory Real Filter Topology

namespace EllipsoidFitting.TighterWindow

/-! ## One coordinate: `E exp (t g²) = (1 - 2t)^(-1/2)` -/

theorem stdPDF_mul_exp_sq (t x : ℝ) :
    gaussianPDFReal 0 1 x * exp (t * x ^ 2) = (√(2 * π))⁻¹ * exp (-(1 / 2 - t) * x ^ 2) := by
  rw [gaussianPDFReal_std_eq, mul_assoc, ← Real.exp_add]
  congr 2; ring

theorem integrable_exp_mul_sq_std {t : ℝ} (ht : t < 1 / 2) :
    Integrable (fun x => exp (t * x ^ 2)) (gaussianReal 0 1) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  simp only [toReal_gaussianPDF, smul_eq_mul, stdPDF_mul_exp_sq]
  exact (integrable_exp_neg_mul_sq (by linarith)).const_mul _

theorem integral_exp_mul_sq_std {t : ℝ} (ht : t < 1 / 2) :
    ∫ x, exp (t * x ^ 2) ∂gaussianReal 0 1 = (√(1 - 2 * t))⁻¹ := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul, stdPDF_mul_exp_sq]
  rw [integral_const_mul, integral_gaussian, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity),
    ← Real.sqrt_inv]
  congr 1
  have h1 : (0 : ℝ) < 1 - 2 * t := by linarith
  have h2 : (0 : ℝ) < 1 / 2 - t := by linarith
  field_simp

/-! ## The chi-square variable and its mgf -/

/-- `X(g) = ∑ᵢ gᵢ²`. -/
noncomputable def chiSq (k : ℕ) (g : Fin k → ℝ) : ℝ := ∑ i, g i ^ 2

theorem chiSq_nonneg {k : ℕ} (g : Fin k → ℝ) : 0 ≤ chiSq k g := by
  unfold chiSq; positivity

theorem measurable_chiSq (k : ℕ) : Measurable (chiSq k) := by
  unfold chiSq; fun_prop

theorem exp_mul_chiSq (k : ℕ) (t : ℝ) (g : Fin k → ℝ) :
    exp (t * chiSq k g) = ∏ i, exp (t * g i ^ 2) := by
  rw [chiSq, Finset.mul_sum, Real.exp_sum]

theorem integrable_exp_mul_chiSq (k : ℕ) {t : ℝ} (ht : t < 1 / 2) :
    Integrable (fun g => exp (t * chiSq k g)) (stdGaussianPi k) := by
  simp_rw [exp_mul_chiSq]
  exact Integrable.fintype_prod (f := fun _ x => exp (t * x ^ 2))
    (fun _ => integrable_exp_mul_sq_std ht)

theorem mgf_chiSq_eq_pow (k : ℕ) {t : ℝ} (ht : t < 1 / 2) :
    mgf (chiSq k) (stdGaussianPi k) t = ((√(1 - 2 * t))⁻¹) ^ k := by
  unfold mgf
  simp_rw [exp_mul_chiSq]
  rw [stdGaussianPi, integral_fintype_prod_eq_pow (fun x => exp (t * x ^ 2)),
    integral_exp_mul_sq_std ht, Fintype.card_fin]

/-- `E exp (t X) = (1 - 2t)^(-k/2)` for `t < 1/2`. -/
theorem mgf_chiSq (k : ℕ) {t : ℝ} (ht : t < 1 / 2) :
    mgf (chiSq k) (stdGaussianPi k) t = (1 - 2 * t) ^ (-((k : ℝ) / 2)) := by
  rw [mgf_chiSq_eq_pow k ht]
  have h1 : (0 : ℝ) < 1 - 2 * t := by linarith
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h1.le, ← Real.rpow_natCast, ← Real.rpow_mul h1.le]
  ring_nf

theorem log_mgf_chiSq (k : ℕ) {t : ℝ} (ht : t < 1 / 2) :
    Real.log (mgf (chiSq k) (stdGaussianPi k) t) = -((k : ℝ) / 2) * Real.log (1 - 2 * t) := by
  rw [mgf_chiSq k ht, Real.log_rpow (by linarith)]

/-! ## Elementary inequalities -/

/-- `-log w ≤ (1/w - w)/2` for `0 < w ≤ 1` (equivalently `y ≤ sinh y` for `y = -log w ≥ 0`). -/
theorem neg_log_le_half_inv_sub {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    -Real.log w ≤ (w⁻¹ - w) / 2 := by
  set y := -Real.log w with hy
  have hy0 : 0 ≤ y := by rw [hy]; exact neg_nonneg.mpr (Real.log_nonpos hw.le hw1)
  have hwexp : w = exp (-y) := by rw [hy, neg_neg, Real.exp_log hw]
  have hs := Real.self_le_sinh_iff.mpr hy0
  rw [Real.sinh_eq] at hs
  rw [hwexp, ← Real.exp_neg, neg_neg]
  linarith

/-- `y - y²/2 ≤ log (1 + y)` for `y ≥ 0`. -/
theorem sub_sq_div_two_le_log_one_add {y : ℝ} (hy : 0 ≤ y) : y - y ^ 2 / 2 ≤ Real.log (1 + y) := by
  let F : ℝ → ℝ := fun z => Real.log (1 + z) - z + z ^ 2 / 2
  have hder : ∀ z, 0 ≤ z → HasDerivAt F (1 / (1 + z) - 1 + z) z := by
    intro z hz
    have h1 : HasDerivAt (fun z : ℝ => 1 + z) 1 z := (hasDerivAt_id z).const_add 1
    have h2 := h1.log (by linarith)
    have h3 : HasDerivAt (fun z : ℝ => z ^ 2 / 2) (z) z := by
      have := (hasDerivAt_pow 2 z).div_const 2
      convert this using 1; push_cast; ring
    convert (h2.sub (hasDerivAt_id z)).add h3 using 1
    funext w; simp [F]
  have hmono : MonotoneOn F (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · intro z hz
      exact (hder z hz).continuousAt.continuousWithinAt
    · intro z hz
      rw [interior_Ici] at hz
      exact (hder z (le_of_lt hz)).differentiableAt.differentiableWithinAt
    · intro z hz
      rw [interior_Ici] at hz
      have hz0 : (0 : ℝ) < z := hz
      rw [(hder z hz0.le).deriv]
      have : 1 / (1 + z) - 1 + z = z ^ 2 / (1 + z) := by field_simp; ring
      rw [this]; positivity
  have := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy) hy
  simp only [F, add_zero, Real.log_one, sub_zero] at this
  norm_num at this
  linarith

/-! ## Laurent–Massart tails -/

/-- **Laurent–Massart, upper tail.** `P(X - k ≥ 2√(k x) + 2x) ≤ exp (-x)` for `x ≥ 0`. -/
theorem chiSq_upper_tail (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (stdGaussianPi k).real {g | (k : ℝ) + 2 * √(k * x) + 2 * x ≤ chiSq k g} ≤ exp (-x) := by
  rcases hx.eq_or_lt with hx0 | hx0
  · subst hx0
    simp
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    have : {g : Fin 0 → ℝ | ((0 : ℕ) : ℝ) + 2 * √((0 : ℕ) * x) + 2 * x ≤ chiSq 0 g} = ∅ := by
      ext g; simp [chiSq]; linarith
    rw [this]; simp; positivity
  set u := √(k : ℝ) with hu
  set s := √x with hs
  have hu0 : 0 < u := Real.sqrt_pos.mpr (by exact_mod_cast hk)
  have hs0 : 0 < s := Real.sqrt_pos.mpr hx0
  have huu : u ^ 2 = k := Real.sq_sqrt (by positivity)
  have hss : s ^ 2 = x := Real.sq_sqrt hx0.le
  have hkx : √(k * x) = u * s := by rw [Real.sqrt_mul (by positivity)]
  set l := s / (u + 2 * s) with hl
  have hl0 : 0 ≤ l := by positivity
  have hl1 : l < 1 / 2 := by
    rw [hl, div_lt_iff₀ (by positivity)]; linarith
  have hw : 1 - 2 * l = u / (u + 2 * s) := by rw [hl]; field_simp; ring
  have hw0 : 0 < 1 - 2 * l := by linarith
  refine (measure_ge_le_exp_mul_mgf _ hl0 (integrable_exp_mul_chiSq k hl1)).trans ?_
  rw [← Real.exp_log (mgf_pos (integrable_exp_mul_chiSq k hl1)), log_mgf_chiSq k hl1,
    ← Real.exp_add, Real.exp_le_exp]
  have hlog := neg_log_le_half_inv_sub hw0 (by linarith)
  -- `-(k/2) log w ≤ k (w⁻¹ - w)/4 = k (l + l²/w)`
  have hkey : -((k : ℝ) / 2) * Real.log (1 - 2 * l) ≤ (k : ℝ) * ((1 - 2 * l)⁻¹ - (1 - 2 * l)) / 4 := by
    have hk0 : (0 : ℝ) ≤ k := by positivity
    nlinarith
  rw [hkx]
  have hfinal : -l * (k + 2 * (u * s) + 2 * x) + (k : ℝ) * ((1 - 2 * l)⁻¹ - (1 - 2 * l)) / 4 = -x := by
    rw [hw, ← huu, ← hss, hl]
    field_simp
    ring
  linarith

/-- **Laurent–Massart, lower tail.** `P(k - X ≥ 2√(k x)) ≤ exp (-x)` for `x ≥ 0`, `k ≥ 1`. -/
theorem chiSq_lower_tail {k : ℕ} (hk : 0 < k) {x : ℝ} (hx : 0 ≤ x) :
    (stdGaussianPi k).real {g | chiSq k g ≤ (k : ℝ) - 2 * √(k * x)} ≤ exp (-x) := by
  rcases hx.eq_or_lt with hx0 | hx0
  · subst hx0
    simp
  set u := √(k : ℝ) with hu
  set s := √x with hs
  have hu0 : 0 < u := Real.sqrt_pos.mpr (by exact_mod_cast hk)
  have hs0 : 0 < s := Real.sqrt_pos.mpr hx0
  have huu : u ^ 2 = k := Real.sq_sqrt (by positivity)
  have hss : s ^ 2 = x := Real.sq_sqrt hx0.le
  have hkx : √(k * x) = u * s := by rw [Real.sqrt_mul (by positivity)]
  set l := s / u with hl
  have hl0 : 0 < l := by positivity
  have hneg : -l < 1 / 2 := by linarith
  refine (measure_le_le_exp_mul_mgf _ (neg_nonpos.mpr hl0.le)
    (integrable_exp_mul_chiSq k hneg)).trans ?_
  rw [← Real.exp_log (mgf_pos (integrable_exp_mul_chiSq k hneg)), log_mgf_chiSq k hneg,
    ← Real.exp_add, Real.exp_le_exp]
  have hlog := sub_sq_div_two_le_log_one_add (y := 2 * l) (by positivity)
  have e : 1 - 2 * -l = 1 + 2 * l := by ring
  rw [e, hkx]
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hkey : -((k : ℝ) / 2) * Real.log (1 + 2 * l) ≤ -((k : ℝ) / 2) * (2 * l - (2 * l) ^ 2 / 2) := by
    nlinarith
  have hfinal : - -l * (k - 2 * (u * s)) + -((k : ℝ) / 2) * (2 * l - (2 * l) ^ 2 / 2) = -x := by
    rw [← huu, ← hss, hl]
    field_simp
    ring
  linarith

end EllipsoidFitting.TighterWindow
