import quantitative.activation
import random_matrix.poly_null
import quantitative.localized_activation
import quantitative.derivative_mass
import quantitative.decorations
import quantitative.size_recursion

/-!
# Localized positive

This module collects the following parts, each in its own section:

- `spectral_edge`: Positivity beyond the semicircle support
- `localized_positive`: Explicit positive activation and its actual truncated offspring law
-/

/-! ## `spectral_edge` -/

section

/-!
# Positivity beyond the semicircle support

A finite Chebyshev expansion gives a polynomial-loss alternative to the
Bernstein--Walsh estimate in §7.2 of the quantitative note. The larger loss is
harmless when the spectral edge tolerance is chosen smaller by two powers of
the activation degree.
-/

open MeasureTheory Polynomial Real Filter Topology Asymptotics

namespace EllipsoidFitting.Quantitative

/-- An interval sup bound controls every semicircle coefficient. -/
theorem abs_chebCoeff_le_of_bound {f : ℝ → ℝ} (hf : Continuous f) {B : ℝ}
    (hB : 0 ≤ B) (hbound : ∀ x ∈ Set.Icc (-2 : ℝ) 2, |f x| ≤ B) (j : ℕ) :
    |chebCoeff f j| ≤ B := by
  have hb := sum_chebCoeff_sq_le_integral_sq hf {j}
  simp only [Finset.sum_singleton] at hb
  have hint := integral_sq_mul_semicircleDensity_le_of_abs_le hf hB hbound
  nlinarith [sq_abs (chebCoeff f j)]

/-- Chebyshev growth extends a polynomial sup bound to a thickened interval. -/
theorem polynomial_bound_thick (p : ℝ[X]) (N : ℕ) (hdegree : p.natDegree ≤ N)
    {B R x : ℝ} (hB : 0 ≤ B) (hR : 1 ≤ R)
    (hbound : ∀ y ∈ Set.Icc (-2 : ℝ) 2, |p.eval y| ≤ B) (hx : |x| ≤ 2 * R) :
    |p.eval x| ≤ B * (N + 1) ^ 2 * chebRatio R ^ N := by
  rw [congrFun (polynomial_eq_chebProjection p N hdegree) x]
  unfold chebProjection
  calc
    |∑ j ∈ Finset.range (N + 1), chebCoeff (fun y => p.eval y) j *
        (Chebyshev.U ℝ j).eval (x / 2)|
      ≤ ∑ j ∈ Finset.range (N + 1), |chebCoeff (fun y => p.eval y) j *
        (Chebyshev.U ℝ j).eval (x / 2)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range (N + 1), B * (N + 1) * chebRatio R ^ N := by
      apply Finset.sum_le_sum
      intro j hj
      have hjN : j ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have hcoeff := abs_chebCoeff_le_of_bound (by fun_prop) hB hbound j
      have hU := abs_chebyshevU_eval_le_chebRatio j hR
        (show |x / 2| ≤ R by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith)
      rw [abs_mul]
      calc
        _ ≤ B * ((j + 1) * chebRatio R ^ j) := mul_le_mul hcoeff hU (abs_nonneg _) hB
        _ ≤ B * ((N + 1) * chebRatio R ^ N) := by
          apply mul_le_mul_of_nonneg_left _ hB
          exact mul_le_mul (by exact_mod_cast Nat.add_le_add_right hjN 1)
            (pow_le_pow_right₀ (one_le_chebRatio hR) hjN)
            (pow_nonneg (zero_le_one.trans (one_le_chebRatio hR)) _) (by positivity)
        _ = _ := by ring
    _ = _ := by simp; ring

/-- An elementary estimate for the Chebyshev growth ratio near the edge. -/
theorem chebRatio_edge_le_exp {τ : ℝ} (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    chebRatio (1 + τ / 2) ≤ Real.exp (2 * Real.sqrt τ) := by
  have hs : 0 ≤ Real.sqrt τ := Real.sqrt_nonneg _
  have hsq : Real.sqrt τ ^ 2 = τ := Real.sq_sqrt hτ
  have hτs : τ ≤ Real.sqrt τ := by
    have hs1 : Real.sqrt τ ≤ 1 := by
      exact Real.sqrt_le_one.mpr hτ1
    nlinarith
  have hrad : 0 ≤ (1 + τ / 2) ^ 2 - 1 := by nlinarith
  have hradSq := Real.sq_sqrt hrad
  have hroot : Real.sqrt ((1 + τ / 2) ^ 2 - 1) ≤ (3 / 2) * Real.sqrt τ := by
    have hτsq : τ ^ 2 ≤ τ := by nlinarith
    nlinarith [Real.sqrt_nonneg ((1 + τ / 2) ^ 2 - 1)]
  calc
    chebRatio (1 + τ / 2) ≤ 2 * Real.sqrt τ + 1 := by unfold chebRatio; linarith
    _ ≤ Real.exp (2 * Real.sqrt τ) := Real.add_one_le_exp _

theorem chebRatio_edge_pow_le_exp {τ : ℝ} (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) (N : ℕ) :
    chebRatio (1 + τ / 2) ^ N ≤ Real.exp (2 * N * Real.sqrt τ) := by
  calc
    _ ≤ Real.exp (2 * Real.sqrt τ) ^ N := pow_le_pow_left₀
      (zero_le_one.trans (one_le_chebRatio (by linarith))) (chebRatio_edge_le_exp hτ hτ1) _
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

/-- A lower bound on the support loses at most the edge width times the
enlarged derivative bound. This is a fully scalar outer-positivity theorem.

Paper: Quantitative-sharpening note §7.2: positivity beyond the semicircle support. -/
theorem polynomial_floor_thick (p : ℝ[X]) (N : ℕ)
    (hdegree : p.derivative.natDegree ≤ N) {B κ τ x : ℝ}
    (hB : 0 ≤ B) (hτ : 0 ≤ τ)
    (hderiv : ∀ y ∈ Set.Icc (-2 : ℝ) 2, |p.derivative.eval y| ≤ B)
    (hfloor : ∀ y ∈ Set.Icc (-2 : ℝ) 2, κ ≤ p.eval y)
    (hx : x ∈ Set.Icc (-(2 + τ)) (2 + τ)) :
    κ - τ * (B * (N + 1) ^ 2 * chebRatio (1 + τ / 2) ^ N) ≤ p.eval x := by
  let C := B * (N + 1) ^ 2 * chebRatio (1 + τ / 2) ^ N
  have hR : 1 ≤ 1 + τ / 2 := by linarith
  have hC : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg (mul_nonneg hB (sq_nonneg _))
      (pow_nonneg (zero_le_one.trans (one_le_chebRatio hR)) _)
  have hd : ∀ y ∈ Set.Icc (-(2 + τ)) (2 + τ), ‖p.derivative.eval y‖ ≤ C := by
    intro y hy
    rw [Real.norm_eq_abs]
    exact polynomial_bound_thick p.derivative N hdegree hB hR hderiv
      ((abs_le.mpr hy).trans_eq (by ring))
  have hm {y : ℝ} (hy : y ∈ Set.Icc (-(2 + τ)) (2 + τ)) :
      |p.eval x - p.eval y| ≤ C * |x - y| := by
    simpa only [Real.norm_eq_abs] using
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun z _ => (p.hasDerivAt z).hasDerivWithinAt) hd (convex_Icc _ _) hy hx
  by_cases hlo : x < -2
  · have hy : (-2 : ℝ) ∈ Set.Icc (-(2 + τ)) (2 + τ) := by constructor <;> linarith
    have hh := hm hy
    have hf := hfloor (-2) (by constructor <;> norm_num)
    have hdist : |x - -2| ≤ τ := by rw [abs_of_neg (by linarith)]; linarith [hx.1]
    have hdiff := (le_abs_self (p.eval (-2) - p.eval x)).trans
      ((abs_sub_comm _ _).trans_le hh)
    have hsize := mul_le_mul_of_nonneg_left hdist hC
    dsimp [C] at *
    nlinarith
  · by_cases hhi : 2 < x
    · have hy : (2 : ℝ) ∈ Set.Icc (-(2 + τ)) (2 + τ) := by constructor <;> linarith
      have hh := hm hy
      have hf := hfloor 2 (by constructor <;> norm_num)
      have hdist : |x - 2| ≤ τ := by rw [abs_of_pos (by linarith)]; linarith [hx.2]
      have hdiff := (le_abs_self (p.eval 2 - p.eval x)).trans
        ((abs_sub_comm _ _).trans_le hh)
      have hsize := mul_le_mul_of_nonneg_left hdist hC
      dsimp [C] at *
      nlinarith
    · have hf := hfloor x ⟨le_of_not_gt hlo, le_of_not_gt hhi⟩
      have hprod := mul_nonneg hτ hC
      dsimp [C] at *
      linarith

/-- The explicit loss appearing in the enlarged-support positivity theorem. -/
noncomputable def spectralFloorLoss (B : ℝ) (N : ℕ → ℕ) (τ : ℕ → ℝ) (d : ℕ) : ℝ :=
  τ d * (B * (N d + 1) ^ 2 * chebRatio (1 + τ d / 2) ^ N d)

/-- Polynomial losses in the derivative bound are absorbed by a smaller edge
tolerance. No unproved Bernstein--Walsh estimate is used here.

Paper: Quantitative-sharpening note §7.2: positivity beyond the semicircle support. -/
theorem spectralFloorLoss_isLittleO {B : ℝ} (hB : 0 ≤ B) {N : ℕ → ℕ} {τ ε : ℕ → ℝ}
    (hτ : ∀ᶠ d in atTop, 0 ≤ τ d) (hτzero : Tendsto τ atTop (𝓝 0))
    (hroot : Tendsto (fun d => (N d : ℝ) * Real.sqrt (τ d)) atTop (𝓝 0))
    (hsmall : (fun d => τ d * (N d + 1) ^ 2) =o[atTop] ε) :
    spectralFloorLoss B N τ =o[atTop] ε := by
  have he : Tendsto (fun d => Real.exp (2 * (N d : ℝ) * Real.sqrt (τ d)))
      atTop (𝓝 1) := by
    simpa only [Function.comp_def, mul_assoc, mul_zero, Real.exp_zero] using
      (Real.continuous_exp.tendsto (0 : ℝ)).comp (by simpa using hroot.const_mul 2)
  have hbound : spectralFloorLoss B N τ =O[atTop] (fun d => τ d * (N d + 1) ^ 2) := by
    apply IsBigO.of_bound (2 * B)
    filter_upwards [hτ, hτzero.eventually_lt_const (by norm_num : (0 : ℝ) < 1),
      he.eventually_lt_const (by norm_num : (1 : ℝ) < 2)] with d hd hd1 he2
    have hp := (chebRatio_edge_pow_le_exp hd hd1.le (N d)).trans he2.le
    have hr : 0 ≤ chebRatio (1 + τ d / 2) ^ N d :=
      pow_nonneg (zero_le_one.trans (one_le_chebRatio (by linarith))) _
    have hloss : 0 ≤ spectralFloorLoss B N τ d := by
      unfold spectralFloorLoss
      exact mul_nonneg hd (mul_nonneg (mul_nonneg hB (sq_nonneg _)) hr)
    rw [Real.norm_of_nonneg hloss, Real.norm_of_nonneg (mul_nonneg hd (sq_nonneg _))]
    unfold spectralFloorLoss
    nlinarith [mul_le_mul_of_nonneg_left hp (mul_nonneg hd (mul_nonneg hB (sq_nonneg ((N d : ℝ) + 1))))]
  exact hbound.trans_isLittleO hsmall

end EllipsoidFitting.Quantitative

end

/-! ## `localized_positive` -/

section

/-!
# Explicit positive activation and its actual truncated offspring law

Adding the explicit floor `(2K+1)⁻³` to the localized activation preserves its
linear coefficient and derivative bound. Its nonlinear mass gap remains of order
`K⁻³`. The finite coefficient law of this strictly positive polynomial is uniformly
subcritical, with second moment at most `32`. The file also fixes the linear
hereditary size cutoff `⌈CK⌉` used for these laws.
-/

open scoped BigOperators Topology
open Filter MeasureTheory Polynomial Real

namespace EllipsoidFitting.Quantitative

/-- The strict positivity floor has the same order as the activation gap.

Paper: Quantitative-sharpening note §4.1–4.2: explicit positive activation. -/
noncomputable def localizedFloor (K : ℕ) : ℝ := 1 / (2 * (K : ℝ) + 1) ^ 3

/-- The polynomial used for a strict spectral floor.

Paper: Quantitative-sharpening note §4.1–4.2: explicit positive activation. -/
noncomputable def positiveLocalizedActivation (K : ℕ) : ℝ[X] :=
  localizedActivation K + C (localizedFloor K)

theorem localizedFloor_pos (K : ℕ) : 0 < localizedFloor K := by
  unfold localizedFloor
  positivity

theorem localizedFloor_le_one (K : ℕ) : localizedFloor K ≤ 1 := by
  have hn : (1 : ℝ) ≤ 2 * (K : ℝ) + 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) K]
  unfold localizedFloor
  exact (div_le_one (by positivity)).mpr (one_le_pow₀ hn)

@[simp] theorem positiveLocalizedActivation_eval (K : ℕ) (x : ℝ) :
    (positiveLocalizedActivation K).eval x =
      (localizedActivation K).eval x + localizedFloor K := by
  simp [positiveLocalizedActivation]

/-- Paper: Quantitative-sharpening note §4.1–4.2: explicit positive activation. -/
theorem positiveLocalizedActivation_natDegree_le (K : ℕ) :
    (positiveLocalizedActivation K).natDegree ≤ 12 * K + 2 := by
  apply (Polynomial.natDegree_add_le _ _).trans
  exact max_le (localizedActivation_natDegree_le K) (by simp)

/-- The claimed floor is a proved bound for the actual polynomial.

Paper: Quantitative-sharpening note §4.1–4.2: explicit positive activation. -/
theorem positiveLocalizedActivation_floor (K : ℕ) {x : ℝ} (hx : -2 ≤ x) :
    localizedFloor K ≤ (positiveLocalizedActivation K).eval x := by
  rw [positiveLocalizedActivation_eval]
  linarith [localizedActivation_nonneg K hx]

theorem positiveLocalizedActivation_pos (K : ℕ) {x : ℝ} (hx : -2 ≤ x) :
    0 < (positiveLocalizedActivation K).eval x :=
  (localizedFloor_pos K).trans_le (positiveLocalizedActivation_floor K hx)

theorem positiveLocalizedActivation_chebCoeff_one (K : ℕ) :
    chebCoeff (fun x => (positiveLocalizedActivation K).eval x) 1 = 1 := by
  simp only [positiveLocalizedActivation_eval]
  rw [chebCoeff_add_const_one (by fun_prop), localizedActivation_chebCoeff_one]

/-- Paper: Quantitative-sharpening note §4.1–4.2: explicit positive activation. -/
theorem positiveLocalizedActivation_derivative_bound (K : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (-2 : ℝ) 2) :
    |(positiveLocalizedActivation K).derivative.eval x| ≤ 2 := by
  have he := ((localizedActivation K).hasDerivAt x).unique (localizedActivation_hasDerivAt K x)
  simp only [positiveLocalizedActivation, derivative_add, derivative_C, add_zero]
  rw [he, abs_of_nonneg (localizedSlope_nonneg K hx.1)]
  exact localizedSlope_le_two K hx.2

/-- The localized activation is at most `4` on the semicircle support. -/
theorem localizedActivation_le_four (K : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (-2 : ℝ) 2) : (localizedActivation K).eval x ≤ 4 := by
  have he := localizedActivation_odd_part K 2
  rw [localizedActivation_left_endpoint] at he
  have hm := localizedActivation_mono K hx.1 hx.2
  linarith

/-- The positive floor changes only the absolute constant in the inverse-cube gap bound.

Paper: Quantitative-sharpening note §4.1–4.2: explicit positive activation. -/
theorem positiveLocalizedActivation_gap_le (K : ℕ) :
    activationMass (fun x => (positiveLocalizedActivation K).eval x) - 1 ≤
      (4 * 16386 ^ 2 + 8 * 16386 + 9) / (2 * (K : ℝ) + 1) ^ 3 := by
  simp only [positiveLocalizedActivation_eval]
  rw [activationMass_add_const (by fun_prop)]
  have hmean := integral_mul_semicircleDensity_le_of_le
    (f := fun x => (localizedActivation K).eval x) (by fun_prop)
    fun _ hx => localizedActivation_le_four K hx
  have hfloor := localizedFloor_pos K
  have hfloor1 := localizedFloor_le_one K
  have hsq : localizedFloor K ^ 2 ≤ localizedFloor K := by
    simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hfloor1 hfloor.le
  have hlin : 2 * localizedFloor K *
      (∫ x, (localizedActivation K).eval x * semicircleDensity x) ≤ 8 * localizedFloor K := by
    calc
      _ ≤ 2 * localizedFloor K * 4 := mul_le_mul_of_nonneg_left hmean (by positivity)
      _ = _ := by ring
  have hgap := localizedActivation_gap_le K
  calc
    _ ≤ (4 * 16386 ^ 2 + 8 * 16386) / (2 * (K : ℝ) + 1) ^ 3 + 9 * localizedFloor K := by
      linarith
    _ = _ := by unfold localizedFloor; ring

theorem positiveLocalizedActivation_gap_nonneg (K : ℕ) :
    0 ≤ activationMass (fun x => (positiveLocalizedActivation K).eval x) - 1 := by
  exact sub_nonneg.mpr (one_le_activationMass (by fun_prop)
    (fun x hx => (positiveLocalizedActivation_pos K hx.1).le)
    (positiveLocalizedActivation_chebCoeff_one K))

theorem positiveLocalizedActivation_squaredError_le (K : ℕ) :
    activationSquaredError (fun x => (positiveLocalizedActivation K).eval x) ≤
      (4 * 16386 ^ 2 + 8 * 16386 + 9) / (2 * (K : ℝ) + 1) ^ 3 :=
  (activationSquaredError_le_gap (by fun_prop)
    (fun x hx => (positiveLocalizedActivation_pos K hx.1).le)
    (positiveLocalizedActivation_chebCoeff_one K)).trans (positiveLocalizedActivation_gap_le K)

private theorem positiveLocalized_inv_cube_tendsto (C : ℝ) :
    Tendsto (fun K : ℕ => C / (2 * (K : ℝ) + 1) ^ 3) atTop (𝓝 0) := by
  have ht : Tendsto (fun K : ℕ => 2 * (K : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (f := fun K : ℕ => (K : ℝ))
      (fun K => by nlinarith [Nat.cast_nonneg (α := ℝ) K])
      tendsto_natCast_atTop_atTop
  exact tendsto_const_nhds.div_atTop
    ((tendsto_pow_atTop (by norm_num : (3 : ℕ) ≠ 0)).comp ht)

theorem positiveLocalizedActivation_squaredError_tendsto :
    Tendsto (fun K => activationSquaredError (fun x => (positiveLocalizedActivation K).eval x))
      atTop (𝓝 0) :=
  squeeze_zero (fun _K => activationSquaredError_nonneg _)
    positiveLocalizedActivation_squaredError_le (positiveLocalized_inv_cube_tendsto _)

theorem positiveLocalizedActivation_mass_tendsto :
    Tendsto (fun K => activationMass (fun x => (positiveLocalizedActivation K).eval x))
      atTop (𝓝 1) := by
  have hgap := squeeze_zero positiveLocalizedActivation_gap_nonneg
    positiveLocalizedActivation_gap_le (positiveLocalized_inv_cube_tendsto _)
  simpa only [sub_add_cancel, zero_add] using hgap.add_const 1

theorem positiveLocalizedActivation_coefficient_tendsto (j : ℕ) :
    Tendsto (fun K => chebCoeff (fun x => (positiveLocalizedActivation K).eval x) j)
      atTop (𝓝 (chebCoeff outerF j)) :=
  chebCoeff_tendsto_of_squaredError (fun _ => by fun_prop)
    positiveLocalizedActivation_squaredError_tendsto j

/-- Actual nonlinear coefficients of the positive localized activation: its Chebyshev
coefficients with exactly the linear mode removed, extended to every natural degree
(coefficients above its degree vanish). -/
noncomputable def activationCoefficients (K j : ℕ) : ℝ :=
  if j = 1 then 0 else chebCoeff (fun x => (positiveLocalizedActivation K).eval x) j

@[simp] theorem activationCoefficients_one (K : ℕ) : activationCoefficients K 1 = 0 := by
  simp [activationCoefficients]

/-- The finite offspring vector: `activationCoefficients K` on the degrees up to `12 K + 2`. -/
noncomputable def positiveLocalizedOffspringCoefficients (K : ℕ) : Fin ((12 * K + 1) + 2) → ℝ :=
  fun j => activationCoefficients K j

/-- Extending the finite nonlinear vector by zero gives all the actual nonlinear coefficients. -/
theorem positiveLocalizedOffspringCoefficients_nonlinear (K j : ℕ) :
    nonlinearCoefficients (positiveLocalizedOffspringCoefficients K) j =
      chebCoeff (fun x => (positiveLocalizedActivation K).eval x) (j + 2) := by
  unfold nonlinearCoefficients
  split_ifs with hj
  · have hne : j + 2 ≠ 1 := by omega
    simp [positiveLocalizedOffspringCoefficients, activationCoefficients, hne]
  · symm
    apply chebCoeff_polynomial_eq_zero_of_degree_lt
    have hp := (Polynomial.degree_le_natDegree (p := positiveLocalizedActivation K)).trans
      (show ((positiveLocalizedActivation K).natDegree : WithBot ℕ) ≤ (12 * K + 2 : ℕ) by
        exact_mod_cast positiveLocalizedActivation_natDegree_le K)
    exact hp.trans_lt (by exact_mod_cast (by omega : 12 * K + 2 < j + 2))

/-- Parseval is finite and exact for the constructed polynomial. -/
private theorem positiveLocalizedActivation_sum_coeff_sq (K : ℕ) :
    (∑ j : Fin ((12 * K + 1) + 2),
      chebCoeff (fun x => (positiveLocalizedActivation K).eval x) j ^ 2) =
      ∫ x, (positiveLocalizedActivation K).eval x ^ 2 * semicircleDensity x := by
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ =>
    chebCoeff (fun x => (positiveLocalizedActivation K).eval x) j ^ 2)]
  have h := integral_mul_chebProjection (f := fun x => (positiveLocalizedActivation K).eval x)
    (by fun_prop) (Finset.range (12 * K + 2 + 1))
  rw [← polynomial_eq_chebProjection (positiveLocalizedActivation K) (12 * K + 2)
    (positiveLocalizedActivation_natDegree_le K)] at h
  simpa only [pow_two] using h.symm

/-- Its normalizer is exactly the nonlinear activation mass; there is no limiting normalization. -/
theorem positiveLocalizedOffspringCoefficients_mass (K : ℕ) :
    (∑ j, positiveLocalizedOffspringCoefficients K j ^ 2) =
      activationMass (fun x => (positiveLocalizedActivation K).eval x) := by
  have hp (j : Fin ((12 * K + 1) + 2)) :
      chebCoeff (fun x => (positiveLocalizedActivation K).eval x) j ^ 2 =
        positiveLocalizedOffspringCoefficients K j ^ 2 + if j = 1 then 1 else 0 := by
    by_cases hj : j = 1
    · subst j
      change chebCoeff (fun x => (positiveLocalizedActivation K).eval x) 1 ^ 2 = 0 ^ 2 + 1
      rw [positiveLocalizedActivation_chebCoeff_one]
      norm_num
    · have hj' : (j : ℕ) ≠ 1 := fun h => hj (Fin.ext (by simp [h]))
      simp [positiveLocalizedOffspringCoefficients, activationCoefficients, hj, hj']
  have hs := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun j _ => hp j)
  rw [Finset.sum_add_distrib, positiveLocalizedActivation_sum_coeff_sq] at hs
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hs
  unfold activationMass
  linarith

theorem positiveLocalizedOffspringCoefficients_mass_pos (K : ℕ) :
    0 < ∑ j, positiveLocalizedOffspringCoefficients K j ^ 2 := by
  rw [positiveLocalizedOffspringCoefficients_mass]
  linarith [positiveLocalizedActivation_gap_nonneg K]

/-- An absolute quadratic coefficient bound, independent of cutoff.

Paper: Quantitative-sharpening note §5.1–5.2: scalar branching, size tail, decorations. -/
theorem positiveLocalizedOffspringCoefficients_quadratic_bound (K : ℕ) :
    QuadraticCoefficientBound (nonlinearCoefficients (positiveLocalizedOffspringCoefficients K)) 16 := by
  have h := quadraticCoefficientBound_of_derivative_bound (positiveLocalizedActivation K)
    (D := 2) (by norm_num) (fun x hx => positiveLocalizedActivation_derivative_bound K hx)
  have he : nonlinearCoefficients (positiveLocalizedOffspringCoefficients K) =
      (fun j => chebCoeff (fun x => (positiveLocalizedActivation K).eval x) (j + 2)) :=
    funext (positiveLocalizedOffspringCoefficients_nonlinear K)
  rw [he]
  simpa only [show (4 : ℝ) * 2 ^ 2 = 16 by norm_num] using h

/-- The finite offspring law is explicitly determined by the constructed polynomial. -/
noncomputable def positiveLocalizedOffspringLaw (K : ℕ) : OffspringLaw (12 * K + 2) :=
  OffspringLaw.ofSquaredCoefficients (positiveLocalizedOffspringCoefficients K)
    (positiveLocalizedOffspringCoefficients_mass_pos K)

/-- The limiting ReLU mean is at most 8/π², so 8/9 works uniformly for sufficiently
large activation degrees. -/
theorem positiveLocalizedOffspringLaw_moment_bounds :
    ∀ᶠ K in atTop,
      (positiveLocalizedOffspringLaw K).mean ≤ 8/9 ∧ (positiveLocalizedOffspringLaw K).secondMoment ≤ 32 := by
  have hcoeff (j : ℕ) : Tendsto
      (fun K => nonlinearCoefficients (positiveLocalizedOffspringCoefficients K) j) atTop
      (𝓝 (chebCoeff outerF (j + 2))) := by
    simp only [positiveLocalizedOffspringCoefficients_nonlinear]
    exact positiveLocalizedActivation_coefficient_tendsto (j + 2)
  have hmass : Tendsto (fun K => ∑ j, positiveLocalizedOffspringCoefficients K j ^ 2) atTop (𝓝 1) := by
    simp only [positiveLocalizedOffspringCoefficients_mass]
    exact positiveLocalizedActivation_mass_tendsto
  have hρ : reluBranchingMean < 8/9 := by
    apply reluBranchingMean_le.trans_lt
    rw [div_lt_div_iff₀ (sq_pos_of_pos pi_pos) (by norm_num : (0 : ℝ) < 9)]
    nlinarith [pi_gt_three]
  simpa only [positiveLocalizedOffspringLaw, show (2 : ℝ) * 16 = 32 by norm_num] using
    eventually_moment_bounds_squaredLaws positiveLocalizedOffspringCoefficients
      positiveLocalizedOffspringCoefficients_mass_pos activationCoefficients_one hcoeff
      positiveLocalizedOffspringCoefficients_quadratic_bound hmass hρ

/-- Uniform contraction and a uniform second moment for the actual polynomial laws.

Paper: Quantitative-sharpening note §5.1–5.2: scalar branching, size tail, decorations. -/
theorem positiveLocalizedOffspringLaw_uniformly_subcritical :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ᶠ K in atTop,
      (positiveLocalizedOffspringLaw K).mean ≤ ρ ∧ (positiveLocalizedOffspringLaw K).secondMoment ≤ 32 := by
  exact ⟨8/9, by norm_num, by norm_num, positiveLocalizedOffspringLaw_moment_bounds⟩

/-- An explicit linear hereditary cutoff, rounded upwards. -/
noncomputable def localizedSizeCutoff (C : ℝ) (K : ℕ) : ℕ := Nat.ceil (C * (K : ℝ))

theorem localizedSizeCutoff_bounds {C : ℝ} (hC : 0 ≤ C) (K : ℕ) :
    C * (K : ℝ) ≤ (localizedSizeCutoff C K : ℝ) ∧
      (localizedSizeCutoff C K : ℝ) ≤ C * (K : ℝ) + 1 := by
  exact ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (mul_nonneg hC (Nat.cast_nonneg K))).le⟩

end EllipsoidFitting.Quantitative

end
