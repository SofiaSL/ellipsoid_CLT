import proof.ridge.high_moment
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A radial Stein identity and the moment recursion for radial sums

For a Gaussian row `v ~ N(0, I/d)` write `t = |v|²`. Gaussian integration by parts applied to the
radial vector field `v ↦ v H(|v|²) G(|v|²)`, with `H(t) = χ(t)/t` and `χ` a smooth cutoff vanishing
for `t ≤ 1/4`, gives

  `E[ψ_d(t) G(t)] = (2/d) E[χ(t) G'(t)]`,   `ψ_d(t) = χ(t)(1 - (1 - 2/d)/t) - (2/d) χ'(t)`

(`integral_radialCoeff_mul`). On the row-norm gate `t ≥ 1/2` the coefficient is
`ψ_d(t) = 1 - (1 - 2/d)/t`, an affine function of the radial deviation `ε = 1 - 1/t`. The kernel
`(2/d) χ` is bounded, and `χ ψ_d'` is bounded uniformly in `d`.

For fixed symmetric matrices `C_a` this gives a clean moment recursion for the radial sum
`F = Σ_a ψ_d(|v_a|²) C_a`. Stein in row `a`, then the sandwich inequality, give
`E Tr F^(2q) ≤ (2q-1)(K/d)‖Σ_a C_a²‖ E Tr F^(2q-2)`. Hence
`E Tr F^(2q) ≤ (Kqν/d)^(q-1) (K T/d)` when `Σ_a C_a² ≤ ν` and has trace at most `T`
(`integral_trace_radialSum_pow_le`).
-/

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators Classical Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold
open ProductVariance GramRankOne CompressedLiftGram ProjectedIdentityRotation MPInverse

/-- The smooth cutoff `χ(t)`: zero for `t ≤ 1/4`, one for `t ≥ 1/2`. -/
noncomputable def radialCutoff (t : ℝ) : ℝ := Real.smoothTransition (4 * t - 1)

/-- The radial coefficient `ψ_d(t) = χ(t)(1 - (1 - 2/d)/t) - (2/d) χ'(t)`. -/
noncomputable def radialCoeff (d : ℕ) (t : ℝ) : ℝ :=
  radialCutoff t * (1 - (1 - 2 / (d : ℝ)) / t) - (2 / (d : ℝ)) * deriv radialCutoff t

private theorem u6_radialCutoff_le_one (t : ℝ) : radialCutoff t ≤ 1 :=
  Real.smoothTransition.le_one _

private theorem u6_radialCutoff_nonneg (t : ℝ) : 0 ≤ radialCutoff t :=
  Real.smoothTransition.nonneg _

private theorem u6_radialCutoff_of_half_le {t : ℝ} (ht : 1 / 2 ≤ t) : radialCutoff t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private theorem u6_radialCutoff_of_le_quarter {t : ℝ} (ht : t ≤ 1 / 4) : radialCutoff t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- For `t ≥ 1/2` the cutoff attains its maximum `1`, so its derivative vanishes. -/
private theorem u6_deriv_radialCutoff_of_half_le {t : ℝ} (ht : 1 / 2 ≤ t) :
    deriv radialCutoff t = 0 := by
  apply IsLocalMax.deriv_eq_zero
  refine Filter.Eventually.of_forall fun y => ?_
  show radialCutoff y ≤ radialCutoff t
  rw [u6_radialCutoff_of_half_le ht]
  exact u6_radialCutoff_le_one y

/-- For `t ≤ 1/4` the cutoff attains its minimum `0`, so its derivative vanishes. -/
private theorem u6_deriv_radialCutoff_of_le_quarter {t : ℝ} (ht : t ≤ 1 / 4) :
    deriv radialCutoff t = 0 := by
  apply IsLocalMin.deriv_eq_zero
  refine Filter.Eventually.of_forall fun y => ?_
  show radialCutoff t ≤ radialCutoff y
  rw [u6_radialCutoff_of_le_quarter ht]
  exact u6_radialCutoff_nonneg y

theorem radialCoeff_of_half_le (d : ℕ) {t : ℝ} (ht : 1 / 2 ≤ t) :
    radialCoeff d t = 1 - (1 - 2 / (d : ℝ)) / t := by
  rw [radialCoeff, u6_radialCutoff_of_half_le ht, u6_deriv_radialCutoff_of_half_le ht]
  ring

private theorem u6_radialCoeff_of_le_quarter (d : ℕ) {t : ℝ} (ht : t ≤ 1 / 4) :
    radialCoeff d t = 0 := by
  rw [radialCoeff, u6_radialCutoff_of_le_quarter ht, u6_deriv_radialCutoff_of_le_quarter ht]
  ring

private theorem u6_contDiff_radialCutoff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) radialCutoff := by
  have h : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t : ℝ => 4 * t - 1) := by fun_prop
  exact Real.smoothTransition.contDiff.comp h

private theorem u6_contDiff_deriv_radialCutoff :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (deriv radialCutoff) :=
  (contDiff_infty_iff_deriv.mp u6_contDiff_radialCutoff).2

private theorem u6_contDiff_deriv2_radialCutoff :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (deriv (deriv radialCutoff)) :=
  (contDiff_infty_iff_deriv.mp u6_contDiff_deriv_radialCutoff).2

private theorem u6_differentiable_radialCutoff : Differentiable ℝ radialCutoff :=
  (contDiff_infty_iff_deriv.mp u6_contDiff_radialCutoff).1

private theorem u6_differentiable_deriv_radialCutoff : Differentiable ℝ (deriv radialCutoff) :=
  (contDiff_infty_iff_deriv.mp u6_contDiff_deriv_radialCutoff).1

/-- The radial coefficient is `C^∞`. (It is not analytic: it vanishes on `(-∞, 1/4)`.) -/
theorem contDiff_radialCoeff (d : ℕ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (radialCoeff d) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  rcases lt_or_ge t (1 / 4) with ht | ht
  · have hev : radialCoeff d =ᶠ[nhds t] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      exact u6_radialCoeff_of_le_quarter d (le_of_lt (Set.mem_Iio.mp hs))
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have ht0 : t ≠ 0 := by
      intro h
      rw [h] at ht
      norm_num at ht
    have h3 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun s : ℝ => (1 - 2 / (d : ℝ)) / s) t :=
      contDiffAt_const.div contDiffAt_id ht0
    show ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun s => radialCutoff s * (1 - (1 - 2 / (d : ℝ)) / s) -
        (2 / (d : ℝ)) * deriv radialCutoff s) t
    exact (u6_contDiff_radialCutoff.contDiffAt.mul (contDiffAt_const.sub h3)).sub
      (contDiffAt_const.mul u6_contDiff_deriv_radialCutoff.contDiffAt)

private theorem u6_deriv2_radialCutoff_of_lt_quarter {t : ℝ} (ht : t < 1 / 4) :
    deriv (deriv radialCutoff) t = 0 := by
  have hev : deriv radialCutoff =ᶠ[nhds t] fun _ => (0 : ℝ) := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact u6_deriv_radialCutoff_of_le_quarter (le_of_lt (Set.mem_Iio.mp hs))
  rw [hev.deriv_eq, deriv_const]

private theorem u6_deriv2_radialCutoff_of_half_lt {t : ℝ} (ht : 1 / 2 < t) :
    deriv (deriv radialCutoff) t = 0 := by
  have hev : deriv radialCutoff =ᶠ[nhds t] fun _ => (0 : ℝ) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact u6_deriv_radialCutoff_of_half_le (le_of_lt (Set.mem_Ioi.mp hs))
  rw [hev.deriv_eq, deriv_const]

/-- A continuous function vanishing outside `[0, 1]` is bounded. -/
private theorem u6_exists_abs_bound (f : ℝ → ℝ) (hf : Continuous f)
    (h0 : ∀ t : ℝ, t < 0 → f t = 0) (h1 : ∀ t : ℝ, 1 < t → f t = 0) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t, |f t| ≤ A := by
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun t => ?_⟩
  rcases lt_or_ge t 0 with ht0 | ht0
  · rw [h0 t ht0, abs_zero]
    exact le_max_right _ _
  rcases lt_or_ge 1 t with ht1 | ht1
  · rw [h1 t ht1, abs_zero]
    exact le_max_right _ _
  have h := hC t ⟨ht0, ht1⟩
  rw [Real.norm_eq_abs] at h
  exact h.trans (le_max_left _ _)

private theorem u6_hasDerivAt_radialCoeff (d : ℕ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (radialCoeff d)
      (deriv radialCutoff t * (1 - (1 - 2 / (d : ℝ)) / t) +
        radialCutoff t * ((1 - 2 / (d : ℝ)) / t ^ 2) -
        (2 / (d : ℝ)) * deriv (deriv radialCutoff) t) t := by
  have h1 : HasDerivAt radialCutoff (deriv radialCutoff t) t :=
    (u6_differentiable_radialCutoff t).hasDerivAt
  have h2 : HasDerivAt (deriv radialCutoff) (deriv (deriv radialCutoff) t) t :=
    (u6_differentiable_deriv_radialCutoff t).hasDerivAt
  have h3 : HasDerivAt (fun s : ℝ => 1 - (1 - 2 / (d : ℝ)) / s)
      ((1 - 2 / (d : ℝ)) / t ^ 2) t := by
    have h := ((hasDerivAt_inv ht).const_mul (1 - 2 / (d : ℝ))).const_sub 1
    convert h using 1
    · funext s
      rw [div_eq_mul_inv]
    · ring
  exact (h1.mul h3).sub (h2.const_mul (2 / (d : ℝ)))

/-- The elementary estimates behind `radialCoeff_bounds`, for `t ≥ 1/4`. -/
private theorem u6_bound_arith {χ χ' χ'' c e t A B : ℝ} (hχ0 : 0 ≤ χ) (hχ1 : χ ≤ 1)
    (hA : |χ'| ≤ A) (hB : |χ''| ≤ B) (he0 : 0 ≤ e) (he1 : e ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (ht : 1 / 4 ≤ t) :
    |χ * (1 - c / t) - e * χ'| ≤ 3 + A ∧
      |χ * (χ' * (1 - c / t) + χ * (c / t ^ 2) - e * χ'')| ≤ 3 * A + 16 + B := by
  have ht0 : 0 < t := by linarith
  have hct0 : 0 ≤ c / t := div_nonneg hc0 ht0.le
  have hct : c / t ≤ 4 := by
    rw [div_le_iff₀ ht0]
    linarith
  have habs1 : |1 - c / t| ≤ 3 := by
    rw [abs_le]
    constructor <;> linarith
  have ht2 : 0 < t ^ 2 := by positivity
  have hct2_0 : 0 ≤ c / t ^ 2 := div_nonneg hc0 ht2.le
  have hct2 : c / t ^ 2 ≤ 16 := by
    rw [div_le_iff₀ ht2]
    nlinarith
  have hA0 : 0 ≤ A := (abs_nonneg _).trans hA
  have hB0 : 0 ≤ B := (abs_nonneg _).trans hB
  constructor
  · calc |χ * (1 - c / t) - e * χ'| ≤ |χ * (1 - c / t)| + |e * χ'| := abs_sub _ _
      _ = χ * |1 - c / t| + e * |χ'| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hχ0, abs_of_nonneg he0]
      _ ≤ 1 * 3 + 1 * A := by gcongr
      _ = 3 + A := by ring
  · have hX : |χ' * (1 - c / t) + χ * (c / t ^ 2) - e * χ''| ≤ 3 * A + 16 + B := by
      calc |χ' * (1 - c / t) + χ * (c / t ^ 2) - e * χ''|
          ≤ |χ' * (1 - c / t) + χ * (c / t ^ 2)| + |e * χ''| := abs_sub _ _
        _ ≤ (|χ' * (1 - c / t)| + |χ * (c / t ^ 2)|) + |e * χ''| := by
            gcongr
            exact abs_add_le _ _
        _ = |χ'| * |1 - c / t| + χ * (c / t ^ 2) + e * |χ''| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hχ0, abs_of_nonneg hct2_0,
              abs_of_nonneg he0]
        _ ≤ A * 3 + 1 * 16 + 1 * B := by gcongr
        _ = 3 * A + 16 + B := by ring
    calc |χ * (χ' * (1 - c / t) + χ * (c / t ^ 2) - e * χ'')|
        = χ * |χ' * (1 - c / t) + χ * (c / t ^ 2) - e * χ''| := by
          rw [abs_mul, abs_of_nonneg hχ0]
      _ ≤ 1 * (3 * A + 16 + B) := by gcongr
      _ = 3 * A + 16 + B := by ring

/-- The coefficient is bounded, and so is the cutoff times its derivative, uniformly in `d`. -/
theorem radialCoeff_bounds :
    ∃ K : ℝ, 0 < K ∧ ∀ d : ℕ, 3 ≤ d → ∀ t : ℝ,
      |radialCoeff d t| ≤ K ∧ |radialCutoff t * deriv (radialCoeff d) t| ≤ K := by
  obtain ⟨A, hA0, hA⟩ := u6_exists_abs_bound (deriv radialCutoff)
    u6_contDiff_deriv_radialCutoff.continuous
    (fun t ht => u6_deriv_radialCutoff_of_le_quarter (by linarith))
    (fun t ht => u6_deriv_radialCutoff_of_half_le (by linarith))
  obtain ⟨B, hB0, hB⟩ := u6_exists_abs_bound (deriv (deriv radialCutoff))
    u6_contDiff_deriv2_radialCutoff.continuous
    (fun t ht => u6_deriv2_radialCutoff_of_lt_quarter (by linarith))
    (fun t ht => u6_deriv2_radialCutoff_of_half_lt (by linarith))
  have hK : 0 < 20 + 4 * A + B := by linarith
  refine ⟨20 + 4 * A + B, hK, fun d hd t => ?_⟩
  rcases lt_or_ge t (1 / 4) with ht | ht
  · rw [u6_radialCoeff_of_le_quarter d (le_of_lt ht), u6_radialCutoff_of_le_quarter (le_of_lt ht),
      abs_zero, zero_mul, abs_zero]
    exact ⟨hK.le, hK.le⟩
  · have ht0 : 0 < t := by linarith
    have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd
    have hd0 : (0 : ℝ) < d := by linarith
    have h2d0 : 0 ≤ 2 / (d : ℝ) := by positivity
    have h2d1 : 2 / (d : ℝ) ≤ 1 := by
      rw [div_le_one hd0]
      linarith
    obtain ⟨h1, h2⟩ := u6_bound_arith (u6_radialCutoff_nonneg t) (u6_radialCutoff_le_one t)
      (hA t) (hB t) h2d0 h2d1 (by linarith : (0 : ℝ) ≤ 1 - 2 / (d : ℝ))
      (by linarith : 1 - 2 / (d : ℝ) ≤ 1) ht
    refine ⟨?_, ?_⟩
    · rw [radialCoeff]
      exact h1.trans (by linarith)
    · rw [(u6_hasDerivAt_radialCoeff d ht0.ne').deriv]
      exact h2.trans (by linarith)

/-! ### Helpers (u7): Gaussian integration by parts for radial test functions -/

/-- The Lebesgue density of `gaussianPoint d`. -/
private noncomputable def u7_density (d : ℕ) (x : Fin d → ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * (d : ℝ)⁻¹))⁻¹ ^ d * Real.exp (-(d : ℝ) / 2 * (x ⬝ᵥ x))

private theorem u7_continuous_density (d : ℕ) : Continuous (u7_density d) := by
  unfold u7_density
  exact continuous_const.mul
    (Real.continuous_exp.comp (continuous_const.mul (continuous_id.dotProduct continuous_id)))

private theorem u7_density_nonneg (d : ℕ) (x : Fin d → ℝ) : 0 ≤ u7_density d x := by
  unfold u7_density; positivity

private theorem u7_lintegral_pi_prod {n : ℕ} (μ : Fin n → Measure ℝ) [∀ i, SigmaFinite (μ i)]
    (f : Fin n → ℝ → ENNReal) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x, ∏ i, f i (x i) ∂Measure.pi μ = ∏ i, ∫⁻ x, f i x ∂μ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = ∫⁻ p : ℝ × (Fin n → ℝ), f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i)
          ∂((μ 0).prod (Measure.pi fun i : Fin n => μ i.succ)) := by
        rw [← ((measurePreserving_piFinSuccAbove μ 0).symm).lintegral_comp_emb
          (MeasurableEquiv.measurableEmbedding _)]
        congr 1
        ext p
        simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.prod_univ_succ]
      _ = (∫⁻ x, f 0 x ∂μ 0) *
          ∫⁻ y, ∏ i : Fin n, f i.succ (y i) ∂Measure.pi (fun i : Fin n => μ i.succ) := by
        exact lintegral_prod_mul (hf 0).aemeasurable
          (Finset.measurable_prod _
            (fun (i : Fin n) _ => (hf i.succ).comp (measurable_pi_apply i))).aemeasurable
      _ = _ := by
        rw [ih (fun i => μ i.succ) (fun i => f i.succ) (fun i => hf i.succ), Fin.prod_univ_succ]

private theorem u7_gaussianPoint_eq {d : ℕ} (hd : 0 < d) :
    gaussianPoint d = volume.withDensity (fun x => ENNReal.ofReal (u7_density d x)) := by
  have hv : ((d : NNReal)⁻¹) ≠ 0 := inv_ne_zero (by exact_mod_cast hd.ne')
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have he : gaussianPoint d = volume.withDensity
      (fun x => ∏ i : Fin d, gaussianPDF 0 (d : NNReal)⁻¹ (x i)) := by
    unfold gaussianPoint
    refine Measure.pi_eq fun s hs => ?_
    rw [withDensity_apply _ (MeasurableSet.univ_pi hs), volume_pi, Measure.restrict_pi_pi,
      u7_lintegral_pi_prod _ _ (fun _ => measurable_gaussianPDF _ _)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [gaussianReal_apply _ hv]
  rw [he]
  congr 1
  funext x
  simp only [gaussianPDF]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal, sub_zero, NNReal.coe_inv, NNReal.coe_natCast, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum, u7_density]
  congr 2
  rw [dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp

private theorem u7_integral_eq {d : ℕ} (hd : 0 < d) (f : (Fin d → ℝ) → ℝ) :
    ∫ x, f x ∂gaussianPoint d = ∫ x, u7_density d x * f x := by
  rw [u7_gaussianPoint_eq hd, integral_withDensity_eq_integral_toReal_smul
    ((u7_continuous_density d).measurable.ennreal_ofReal)
    (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (u7_density_nonneg _ _), smul_eq_mul]

private theorem u7_integrable_iff {d : ℕ} (hd : 0 < d) {f : (Fin d → ℝ) → ℝ} :
    Integrable f (gaussianPoint d) ↔ Integrable (fun x => u7_density d x * f x) := by
  rw [u7_gaussianPoint_eq hd, integrable_withDensity_iff_integrable_smul'
    ((u7_continuous_density d).measurable.ennreal_ofReal)
    (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (u7_density_nonneg _ _), smul_eq_mul]

private theorem u7_dot_self_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ x ⬝ᵥ x := by
  simp only [dotProduct]
  exact Finset.sum_nonneg fun j _ => mul_self_nonneg (x j)

private theorem u7_coord_sq_le {d : ℕ} (x : Fin d → ℝ) (i : Fin d) : (x i) ^ 2 ≤ x ⬝ᵥ x := by
  simp only [dotProduct, sq]
  exact Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg (x j))
    (Finset.mem_univ i)

private theorem u7_abs_coord_le {d : ℕ} (x : Fin d → ℝ) (i : Fin d) : |x i| ≤ 1 + x ⬝ᵥ x := by
  have h1 := u7_coord_sq_le x i
  have h2 : |x i| ^ 2 = (x i) ^ 2 := sq_abs _
  nlinarith [abs_nonneg (x i), sq_nonneg (|x i| - 1), sq_nonneg (x i), h1, h2]

private theorem u7_abs_coord_sq_le {d : ℕ} (x : Fin d → ℝ) (i : Fin d) :
    |(x i) ^ 2| ≤ 1 + x ⬝ᵥ x := by
  rw [abs_of_nonneg (sq_nonneg _)]
  linarith [u7_coord_sq_le x i]

private theorem u7_abs_dot_le {d : ℕ} (x : Fin d → ℝ) : |x ⬝ᵥ x| ≤ 1 + x ⬝ᵥ x := by
  rw [abs_of_nonneg (u7_dot_self_nonneg x)]; linarith

private theorem u7_abs_dot_sub_le {d : ℕ} (x : Fin d → ℝ) : |x ⬝ᵥ x - 1| ≤ 1 + x ⬝ᵥ x := by
  rw [abs_le]; constructor <;> linarith [u7_dot_self_nonneg x]

/-- A bounded continuous function times a weight of size at most `1 + |x|²` is integrable. -/
private theorem u7_integrable_weight {d : ℕ} {w ψ : (Fin d → ℝ) → ℝ} {C : ℝ}
    (hw : Continuous w) (hψ : Continuous ψ) (hψb : ∀ x, |ψ x| ≤ C)
    (hwb : ∀ x, |w x| ≤ 1 + x ⬝ᵥ x) :
    Integrable (fun x => w x * ψ x) (gaussianPoint d) := by
  have h1 := GaussianRidgeMoments.integrable_gaussianPoint_squaredNorm_pow (d := d) 1
  simp only [pow_one] at h1
  have hint : Integrable (fun x : Fin d → ℝ => C * (1 + x ⬝ᵥ x)) (gaussianPoint d) :=
    ((integrable_const 1).add h1).const_mul C
  refine hint.mono' (hw.mul hψ).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  show ‖w x * ψ x‖ ≤ C * (1 + x ⬝ᵥ x)
  rw [Real.norm_eq_abs, abs_mul]
  calc |w x| * |ψ x| ≤ (1 + x ⬝ᵥ x) * C :=
        mul_le_mul (hwb x) (hψb x) (abs_nonneg _) (by linarith [abs_nonneg (w x), hwb x])
    _ = C * (1 + x ⬝ᵥ x) := mul_comm _ _

private theorem u7_integrable_bdd {d : ℕ} {ψ : (Fin d → ℝ) → ℝ} {C : ℝ}
    (hψ : Continuous ψ) (hψb : ∀ x, |ψ x| ≤ C) : Integrable ψ (gaussianPoint d) :=
  Integrable.of_bound hψ.aestronglyMeasurable C (Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]; exact hψb x)

private theorem u7_hasLineDerivAt_sq {d : ℕ} (x : Fin d → ℝ) (i : Fin d) :
    HasLineDerivAt ℝ (fun y : Fin d → ℝ => y ⬝ᵥ y) (2 * x i) x (Pi.single i 1) := by
  unfold HasLineDerivAt
  have hh (j : Fin d) : HasDerivAt
      (fun t : ℝ => (x j + t * (Pi.single i (1 : ℝ) : Fin d → ℝ) j) *
        (x j + t * (Pi.single i (1 : ℝ) : Fin d → ℝ) j))
      (2 * x j * (Pi.single i (1 : ℝ) : Fin d → ℝ) j) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => x j + t * (Pi.single i (1 : ℝ) : Fin d → ℝ) j)
        ((Pi.single i (1 : ℝ) : Fin d → ℝ) j) 0 :=
      (hasDerivAt_mul_const ((Pi.single i (1 : ℝ) : Fin d → ℝ) j)).const_add (x j)
    convert h1.mul h1 using 1
    ring
  convert HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hh j) using 1
  · funext t
    simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · simp [Pi.single_apply]

private theorem u7_hasLineDerivAt_density {d : ℕ} (x : Fin d → ℝ) (i : Fin d) :
    HasLineDerivAt ℝ (u7_density d) (-(d : ℝ) * x i * u7_density d x) x (Pi.single i 1) := by
  have hq := u7_hasLineDerivAt_sq x i
  unfold HasLineDerivAt at hq ⊢
  have hh := ((hq.const_mul (-(d : ℝ) / 2)).exp).const_mul
    ((Real.sqrt (2 * Real.pi * (d : ℝ)⁻¹))⁻¹ ^ d)
  convert hh using 1
  · funext t
    simp only [u7_density]
  · simp only [u7_density, zero_smul, add_zero]
    ring

private theorem u7_hasLineDerivAt_flux {d : ℕ} (h : ℝ → ℝ) (hh : ContDiff ℝ 1 h)
    (x : Fin d → ℝ) (i : Fin d) :
    HasLineDerivAt ℝ (fun y : Fin d → ℝ => y i * h (y ⬝ᵥ y))
      (h (x ⬝ᵥ x) + 2 * ((x i) ^ 2 * deriv h (x ⬝ᵥ x))) x (Pi.single i 1) := by
  have hq := u7_hasLineDerivAt_sq x i
  unfold HasLineDerivAt at hq ⊢
  have hc := ((hh.differentiable (by norm_num)).differentiableAt.hasDerivAt).comp (0 : ℝ) hq
  have hx : HasDerivAt (fun t : ℝ => (x + t • (Pi.single i 1 : Fin d → ℝ)) i) 1 0 := by
    have := (hasDerivAt_id' (x := (0 : ℝ))).const_add (x i)
    convert this using 1
    funext t
    simp
  convert hx.mul hc using 1
  · funext t
    rfl
  · simp only [Function.comp_apply, zero_smul, add_zero, one_mul]
    ring

/-- One coordinate of Gaussian integration by parts for `x ↦ x_i h(|x|²)`. -/
private theorem u7_coord_identity {d : ℕ} (hd : 0 < d) (h : ℝ → ℝ) (hh : ContDiff ℝ 1 h)
    {C : ℝ} (hb : ∀ t, |h t| ≤ C) (hb' : ∀ t, |deriv h t| ≤ C) (i : Fin d) :
    ∫ x, (h (x ⬝ᵥ x) + 2 * ((x i) ^ 2 * deriv h (x ⬝ᵥ x))) ∂gaussianPoint d =
      (d : ℝ) * ∫ x, (x i) ^ 2 * h (x ⬝ᵥ x) ∂gaussianPoint d := by
  have hcs : Continuous (fun x : Fin d → ℝ => x ⬝ᵥ x) := continuous_id.dotProduct continuous_id
  have hhc : Continuous (fun x : Fin d → ℝ => h (x ⬝ᵥ x)) := hh.continuous.comp hcs
  have hhc' : Continuous (fun x : Fin d → ℝ => deriv h (x ⬝ᵥ x)) :=
    (hh.continuous_deriv le_rfl).comp hcs
  have hci : Continuous (fun x : Fin d → ℝ => x i) := continuous_apply i
  have P1 : Integrable (fun x : Fin d → ℝ => x i * h (x ⬝ᵥ x)) (gaussianPoint d) :=
    u7_integrable_weight hci hhc (fun x => hb _) (fun x => u7_abs_coord_le x i)
  have P2 : Integrable (fun x : Fin d → ℝ => (x i) ^ 2 * h (x ⬝ᵥ x)) (gaussianPoint d) :=
    u7_integrable_weight (hci.pow 2) hhc (fun x => hb _) (fun x => u7_abs_coord_sq_le x i)
  have P3 : Integrable (fun x : Fin d → ℝ => h (x ⬝ᵥ x)) (gaussianPoint d) :=
    u7_integrable_bdd hhc (fun x => hb _)
  have P4 : Integrable (fun x : Fin d → ℝ => (x i) ^ 2 * deriv h (x ⬝ᵥ x)) (gaussianPoint d) :=
    u7_integrable_weight (hci.pow 2) hhc' (fun x => hb' _) (fun x => u7_abs_coord_sq_le x i)
  have hi₀ : Integrable (fun x => u7_density d x * (x i * h (x ⬝ᵥ x))) :=
    (u7_integrable_iff hd).mp P1
  have hi₂ : Integrable
      (fun x => u7_density d x * (h (x ⬝ᵥ x) + 2 * ((x i) ^ 2 * deriv h (x ⬝ᵥ x)))) :=
    (u7_integrable_iff hd).mp (P3.add (P4.const_mul 2))
  have hi₁ : Integrable
      (fun x => (-(d : ℝ) * x i * u7_density d x) * (x i * h (x ⬝ᵥ x))) := by
    have h0 := (u7_integrable_iff hd).mp (P2.const_mul (-(d : ℝ)))
    have e : (fun x => u7_density d x * (-(d : ℝ) * ((x i) ^ 2 * h (x ⬝ᵥ x)))) =
        (fun x => (-(d : ℝ) * x i * u7_density d x) * (x i * h (x ⬝ᵥ x))) := by
      funext x; ring
    rwa [e] at h0
  have hi₁' : Integrable (fun x => ContinuousLinearMap.mul ℝ ℝ
      (-(d : ℝ) * x i * u7_density d x) (x i * h (x ⬝ᵥ x))) := by
    simpa only [ContinuousLinearMap.mul_apply'] using hi₁
  have hi₂' : Integrable (fun x => ContinuousLinearMap.mul ℝ ℝ
      (u7_density d x) (h (x ⬝ᵥ x) + 2 * ((x i) ^ 2 * deriv h (x ⬝ᵥ x)))) := by
    simpa only [ContinuousLinearMap.mul_apply'] using hi₂
  have hi₀' : Integrable (fun x => ContinuousLinearMap.mul ℝ ℝ
      (u7_density d x) (x i * h (x ⬝ᵥ x))) := by
    simpa only [ContinuousLinearMap.mul_apply'] using hi₀
  have hibp := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := volume) (B := ContinuousLinearMap.mul ℝ ℝ)
    (f := u7_density d) (f' := fun x => -(d : ℝ) * x i * u7_density d x)
    (g := fun x => x i * h (x ⬝ᵥ x))
    (g' := fun x => h (x ⬝ᵥ x) + 2 * ((x i) ^ 2 * deriv h (x ⬝ᵥ x)))
    (v := Pi.single i 1) hi₁' hi₂' hi₀'
    (fun x _ => u7_hasLineDerivAt_density x i) (fun x _ => u7_hasLineDerivAt_flux h hh x i)
  simp only [ContinuousLinearMap.mul_apply'] at hibp
  rw [u7_integral_eq hd, u7_integral_eq hd, hibp, ← integral_neg, ← integral_const_mul]
  congr 1
  funext x
  ring

/-- **Radial Stein identity** for a `C¹` profile `h` with `h, h'` bounded:
`E[(|x|² - 1) h(|x|²)] = (2/d) E[|x|² h'(|x|²)]`. -/
private theorem u7_radial_stein {d : ℕ} (hd : 0 < d) (h : ℝ → ℝ) (hh : ContDiff ℝ 1 h) {C : ℝ}
    (hb : ∀ t, |h t| ≤ C) (hb' : ∀ t, |deriv h t| ≤ C) :
    ∫ x, (x ⬝ᵥ x - 1) * h (x ⬝ᵥ x) ∂gaussianPoint d =
      (2 / (d : ℝ)) * ∫ x, (x ⬝ᵥ x) * deriv h (x ⬝ᵥ x) ∂gaussianPoint d := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hcs : Continuous (fun x : Fin d → ℝ => x ⬝ᵥ x) := continuous_id.dotProduct continuous_id
  have hhc : Continuous (fun x : Fin d → ℝ => h (x ⬝ᵥ x)) := hh.continuous.comp hcs
  have hhc' : Continuous (fun x : Fin d → ℝ => deriv h (x ⬝ᵥ x)) :=
    (hh.continuous_deriv le_rfl).comp hcs
  have iA : Integrable (fun x : Fin d → ℝ => h (x ⬝ᵥ x)) (gaussianPoint d) :=
    u7_integrable_bdd hhc (fun x => hb _)
  have iB : Integrable (fun x : Fin d → ℝ => (x ⬝ᵥ x) * deriv h (x ⬝ᵥ x)) (gaussianPoint d) :=
    u7_integrable_weight hcs hhc' (fun x => hb' _) u7_abs_dot_le
  have iC : Integrable (fun x : Fin d → ℝ => (x ⬝ᵥ x) * h (x ⬝ᵥ x)) (gaussianPoint d) :=
    u7_integrable_weight hcs hhc (fun x => hb _) u7_abs_dot_le
  have iD : ∀ i : Fin d,
      Integrable (fun x : Fin d → ℝ => (x i) ^ 2 * h (x ⬝ᵥ x)) (gaussianPoint d) :=
    fun i => u7_integrable_weight ((continuous_apply i).pow 2) hhc (fun x => hb _)
      (fun x => u7_abs_coord_sq_le x i)
  have iE : ∀ i : Fin d, Integrable
      (fun x : Fin d → ℝ => h (x ⬝ᵥ x) + 2 * ((x i) ^ 2 * deriv h (x ⬝ᵥ x))) (gaussianPoint d) :=
    fun i => iA.add ((u7_integrable_weight ((continuous_apply i).pow 2) hhc' (fun x => hb' _)
      (fun x => u7_abs_coord_sq_le x i)).const_mul 2)
  have hsq : ∀ x : Fin d → ℝ, ∑ i, (x i) ^ 2 = x ⬝ᵥ x := fun x => by
    simp only [dotProduct, sq]
  have e1 : ∀ x : Fin d → ℝ, ∑ i, (h (x ⬝ᵥ x) + 2 * ((x i) ^ 2 * deriv h (x ⬝ᵥ x))) =
      (d : ℝ) * h (x ⬝ᵥ x) + 2 * ((x ⬝ᵥ x) * deriv h (x ⬝ᵥ x)) := fun x => by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hsq x]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have e2 : ∀ x : Fin d → ℝ, ∑ i, (x i) ^ 2 * h (x ⬝ᵥ x) = (x ⬝ᵥ x) * h (x ⬝ᵥ x) := fun x => by
    rw [← Finset.sum_mul, hsq x]
  have hA : ∫ x, ∑ i, (h (x ⬝ᵥ x) + 2 * ((x i) ^ 2 * deriv h (x ⬝ᵥ x))) ∂gaussianPoint d =
      ∑ i, ∫ x, (h (x ⬝ᵥ x) + 2 * ((x i) ^ 2 * deriv h (x ⬝ᵥ x))) ∂gaussianPoint d :=
    integral_finsetSum Finset.univ (fun i _ => iE i)
  have hB : ∫ x, ∑ i, (h (x ⬝ᵥ x) + 2 * ((x i) ^ 2 * deriv h (x ⬝ᵥ x))) ∂gaussianPoint d =
      ∫ x, ((d : ℝ) * h (x ⬝ᵥ x) + 2 * ((x ⬝ᵥ x) * deriv h (x ⬝ᵥ x))) ∂gaussianPoint d := by
    congr 1; funext x; exact e1 x
  have hC : ∫ x, ((d : ℝ) * h (x ⬝ᵥ x) + 2 * ((x ⬝ᵥ x) * deriv h (x ⬝ᵥ x))) ∂gaussianPoint d =
      (d : ℝ) * (∫ x, h (x ⬝ᵥ x) ∂gaussianPoint d) +
        2 * ∫ x, (x ⬝ᵥ x) * deriv h (x ⬝ᵥ x) ∂gaussianPoint d := by
    rw [integral_add (iA.const_mul _) (iB.const_mul _), integral_const_mul, integral_const_mul]
  have hD : ∫ x, ∑ i, (x i) ^ 2 * h (x ⬝ᵥ x) ∂gaussianPoint d =
      ∑ i, ∫ x, (x i) ^ 2 * h (x ⬝ᵥ x) ∂gaussianPoint d :=
    integral_finsetSum Finset.univ (fun i _ => iD i)
  have hE : ∫ x, ∑ i, (x i) ^ 2 * h (x ⬝ᵥ x) ∂gaussianPoint d =
      ∫ x, (x ⬝ᵥ x) * h (x ⬝ᵥ x) ∂gaussianPoint d := by
    congr 1; funext x; exact e2 x
  have hF : ∑ i, ∫ x, (h (x ⬝ᵥ x) + 2 * ((x i) ^ 2 * deriv h (x ⬝ᵥ x))) ∂gaussianPoint d =
      (d : ℝ) * ∑ i, ∫ x, (x i) ^ 2 * h (x ⬝ᵥ x) ∂gaussianPoint d := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => u7_coord_identity hd h hh hb hb' i
  have hG : ∫ x, (x ⬝ᵥ x - 1) * h (x ⬝ᵥ x) ∂gaussianPoint d =
      ∫ x, (x ⬝ᵥ x) * h (x ⬝ᵥ x) ∂gaussianPoint d - ∫ x, h (x ⬝ᵥ x) ∂gaussianPoint d := by
    rw [← integral_sub iC iA]
    congr 1; funext x; ring
  have key : (d : ℝ) * (∫ x, h (x ⬝ᵥ x) ∂gaussianPoint d) +
      2 * ∫ x, (x ⬝ᵥ x) * deriv h (x ⬝ᵥ x) ∂gaussianPoint d =
      (d : ℝ) * ∫ x, (x ⬝ᵥ x) * h (x ⬝ᵥ x) ∂gaussianPoint d := by
    rw [← hC, ← hB, hA, hF, ← hD, hE]
  rw [hG, div_mul_eq_mul_div, eq_div_iff hd']
  linear_combination (-1 : ℝ) * key

/-! ### Helpers (u7): the cutoff and the profile `H(t) = χ(t)/t` -/

/-- The profile `H(t) = χ(t)/t`; it vanishes for `t ≤ 1/4`. -/
private noncomputable def u7_H (t : ℝ) : ℝ := radialCutoff t / t

private theorem u7_H_eq_zero {t : ℝ} (ht : t ≤ 1 / 4) : u7_H t = 0 := by
  rw [u7_H, u6_radialCutoff_of_le_quarter ht, zero_div]

private theorem u7_contDiff_H : ContDiff ℝ 1 u7_H := by
  rw [contDiff_iff_contDiffAt]
  intro t
  rcases lt_or_ge t (1 / 4) with ht | ht
  · have h : u7_H =ᶠ[nhds t] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      exact u7_H_eq_zero hs.le
    exact contDiffAt_const.congr_of_eventuallyEq h
  · have ht0 : t ≠ 0 := (show (0 : ℝ) < t by linarith).ne'
    have hχ : ContDiffAt ℝ 1 radialCutoff t := u6_contDiff_radialCutoff.contDiffAt.of_le (by simp)
    exact hχ.div contDiffAt_id ht0

private theorem u7_H_bound (t : ℝ) : |u7_H t| ≤ 4 := by
  rcases le_or_gt t (1 / 4) with ht | ht
  · rw [u7_H_eq_zero ht, abs_zero]; norm_num
  · have ht0 : 0 < t := by linarith
    rw [u7_H, abs_of_nonneg (div_nonneg (u6_radialCutoff_nonneg t) ht0.le), div_le_iff₀ ht0]
    linarith [u6_radialCutoff_le_one t]

private theorem u7_deriv_H {t : ℝ} (ht : 0 < t) :
    deriv u7_H t = deriv radialCutoff t / t - radialCutoff t / t ^ 2 := by
  have ht' : t ≠ 0 := ht.ne'
  have h1 : HasDerivAt radialCutoff (deriv radialCutoff t) t :=
    (u6_differentiable_radialCutoff t).hasDerivAt
  have h2 := h1.div (hasDerivAt_id' (x := t)) ht'
  have h3 : deriv u7_H t = (deriv radialCutoff t * t - radialCutoff t * 1) / t ^ 2 := h2.deriv
  rw [h3]
  field_simp

private theorem u7_deriv_H_zero {t : ℝ} (ht : t < 1 / 4) : deriv u7_H t = 0 := by
  have h : u7_H =ᶠ[nhds t] fun _ => (0 : ℝ) := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact u7_H_eq_zero hs.le
  rw [h.deriv_eq, deriv_const]

private theorem u7_deriv_H_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ t, |deriv u7_H t| ≤ K := by
  obtain ⟨K₁, hK₁, hK⟩ := u6_exists_abs_bound (deriv radialCutoff)
    u6_contDiff_deriv_radialCutoff.continuous
    (fun t ht => u6_deriv_radialCutoff_of_le_quarter (by linarith))
    (fun t ht => u6_deriv_radialCutoff_of_half_le (by linarith))
  refine ⟨4 * K₁ + 16, by positivity, fun t => ?_⟩
  rcases lt_or_ge t (1 / 4) with ht | ht
  · rw [u7_deriv_H_zero ht, abs_zero]; positivity
  · have ht0 : 0 < t := by linarith
    rw [u7_deriv_H ht0]
    have h1 : |deriv radialCutoff t / t| ≤ 4 * K₁ := by
      rw [abs_div, abs_of_pos ht0, div_le_iff₀ ht0]
      nlinarith [hK t, mul_nonneg hK₁ (by linarith : (0 : ℝ) ≤ 4 * t - 1)]
    have h2 : |radialCutoff t / t ^ 2| ≤ 16 := by
      have ht2 : (1 : ℝ) / 16 ≤ t ^ 2 := by nlinarith
      rw [abs_of_nonneg (div_nonneg (u6_radialCutoff_nonneg t) (by positivity)),
        div_le_iff₀ (by positivity)]
      nlinarith [u6_radialCutoff_le_one t]
    calc _ ≤ |deriv radialCutoff t / t| + |radialCutoff t / t ^ 2| := abs_sub _ _
      _ ≤ 4 * K₁ + 16 := add_le_add h1 h2

private theorem u7_mul_H (t : ℝ) : t * u7_H t = radialCutoff t := by
  rcases eq_or_ne t 0 with ht | ht
  · subst ht
    rw [zero_mul, u6_radialCutoff_of_le_quarter (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  · rw [u7_H]; field_simp

/-- The pointwise identity behind the Stein identity: `ψ_d G = (t-1) H G - (2/d) t H' G`. -/
private theorem u7_claimA (d : ℕ) (G : ℝ → ℝ) (t : ℝ) :
    radialCoeff d t * G t =
      (t - 1) * (u7_H t * G t) - (2 / (d : ℝ)) * (t * (deriv u7_H t * G t)) := by
  rcases lt_or_ge t (1 / 4) with ht | ht
  · have h0 : radialCutoff t = 0 := u6_radialCutoff_of_le_quarter ht.le
    have h1 : deriv radialCutoff t = 0 := u6_deriv_radialCutoff_of_le_quarter ht.le
    have h2 : u7_H t = 0 := u7_H_eq_zero ht.le
    have h3 : deriv u7_H t = 0 := u7_deriv_H_zero ht
    simp [radialCoeff, h0, h1, h2, h3]
  · have ht0 : 0 < t := by linarith
    have ht' : t ≠ 0 := ht0.ne'
    rw [u7_deriv_H ht0]
    simp only [u7_H, radialCoeff]
    field_simp
    ring

/-- **The radial Stein identity.** -/
theorem integral_radialCoeff_mul {d : ℕ} (hd : 3 ≤ d) (G : ℝ → ℝ) (hG : ContDiff ℝ 1 G)
    {B : ℝ} (hGb : ∀ t, |G t| ≤ B) (hG'b : ∀ t, |deriv G t| ≤ B) :
    ∫ x, radialCoeff d (x ⬝ᵥ x) * G (x ⬝ᵥ x) ∂gaussianPoint d =
      (2 / (d : ℝ)) * ∫ x, radialCutoff (x ⬝ᵥ x) * deriv G (x ⬝ᵥ x) ∂gaussianPoint d := by
  have hd0 : 0 < d := by omega
  have hB : 0 ≤ B := (abs_nonneg _).trans (hGb 0)
  obtain ⟨K, hK0, hK⟩ := u7_deriv_H_bound
  have hHd : Differentiable ℝ u7_H := u7_contDiff_H.differentiable (by norm_num)
  have hGd : Differentiable ℝ G := hG.differentiable (by norm_num)
  have hderiv : ∀ t, deriv (fun s => u7_H s * G s) t = deriv u7_H t * G t + u7_H t * deriv G t :=
    fun t => deriv_mul (hHd t) (hGd t)
  have hb : ∀ t, |u7_H t * G t| ≤ (K + 4) * B := fun t => by
    rw [abs_mul]
    calc |u7_H t| * |G t| ≤ 4 * B :=
          mul_le_mul (u7_H_bound t) (hGb t) (abs_nonneg _) (by norm_num)
      _ ≤ (K + 4) * B := by nlinarith
  have hb' : ∀ t, |deriv (fun s => u7_H s * G s) t| ≤ (K + 4) * B := fun t => by
    rw [hderiv t]
    calc |deriv u7_H t * G t + u7_H t * deriv G t|
        ≤ |deriv u7_H t * G t| + |u7_H t * deriv G t| := abs_add_le _ _
      _ = |deriv u7_H t| * |G t| + |u7_H t| * |deriv G t| := by rw [abs_mul, abs_mul]
      _ ≤ K * B + 4 * B := add_le_add (mul_le_mul (hK t) (hGb t) (abs_nonneg _) hK0)
          (mul_le_mul (u7_H_bound t) (hG'b t) (abs_nonneg _) (by norm_num))
      _ = (K + 4) * B := by ring
  have hstein : ∫ x, (x ⬝ᵥ x - 1) * (u7_H (x ⬝ᵥ x) * G (x ⬝ᵥ x)) ∂gaussianPoint d =
      (2 / (d : ℝ)) *
        ∫ x, (x ⬝ᵥ x) * deriv (fun s => u7_H s * G s) (x ⬝ᵥ x) ∂gaussianPoint d :=
    u7_radial_stein hd0 (fun s => u7_H s * G s) (u7_contDiff_H.mul hG) hb hb'
  have hcs : Continuous (fun x : Fin d → ℝ => x ⬝ᵥ x) := continuous_id.dotProduct continuous_id
  have hHc : Continuous u7_H := u7_contDiff_H.continuous
  have hH'c : Continuous (deriv u7_H) := u7_contDiff_H.continuous_deriv le_rfl
  have hGc : Continuous G := hG.continuous
  have hG'c : Continuous (deriv G) := hG.continuous_deriv le_rfl
  have hχc : Continuous radialCutoff := u6_contDiff_radialCutoff.continuous
  have i1 : Integrable (fun x : Fin d → ℝ => (x ⬝ᵥ x - 1) * (u7_H (x ⬝ᵥ x) * G (x ⬝ᵥ x)))
      (gaussianPoint d) :=
    u7_integrable_weight (hcs.sub continuous_const) ((hHc.comp hcs).mul (hGc.comp hcs))
      (fun x => hb _) u7_abs_dot_sub_le
  have i2 : Integrable (fun x : Fin d → ℝ => (x ⬝ᵥ x) * (deriv u7_H (x ⬝ᵥ x) * G (x ⬝ᵥ x)))
      (gaussianPoint d) :=
    u7_integrable_weight hcs ((hH'c.comp hcs).mul (hGc.comp hcs))
      (fun x => by
        rw [abs_mul]
        exact mul_le_mul (hK _) (hGb _) (abs_nonneg _) hK0) u7_abs_dot_le
  have i3 : Integrable (fun x : Fin d → ℝ => radialCutoff (x ⬝ᵥ x) * deriv G (x ⬝ᵥ x))
      (gaussianPoint d) :=
    u7_integrable_bdd ((hχc.comp hcs).mul (hG'c.comp hcs)) (C := B) (fun x => by
      rw [abs_mul, abs_of_nonneg (u6_radialCutoff_nonneg _)]
      calc radialCutoff (x ⬝ᵥ x) * |deriv G (x ⬝ᵥ x)| ≤ 1 * B :=
            mul_le_mul (u6_radialCutoff_le_one _) (hG'b _) (abs_nonneg _) (by norm_num)
        _ = B := one_mul B)
  have hA : ∫ x, radialCoeff d (x ⬝ᵥ x) * G (x ⬝ᵥ x) ∂gaussianPoint d =
      ∫ x, (x ⬝ᵥ x - 1) * (u7_H (x ⬝ᵥ x) * G (x ⬝ᵥ x)) ∂gaussianPoint d -
        (2 / (d : ℝ)) *
          ∫ x, (x ⬝ᵥ x) * (deriv u7_H (x ⬝ᵥ x) * G (x ⬝ᵥ x)) ∂gaussianPoint d := by
    rw [← integral_const_mul, ← integral_sub i1 (i2.const_mul _)]
    congr 1
    funext x
    exact u7_claimA d G (x ⬝ᵥ x)
  have hC : ∫ x, (x ⬝ᵥ x) * deriv (fun s => u7_H s * G s) (x ⬝ᵥ x) ∂gaussianPoint d =
      ∫ x, (x ⬝ᵥ x) * (deriv u7_H (x ⬝ᵥ x) * G (x ⬝ᵥ x)) ∂gaussianPoint d +
        ∫ x, radialCutoff (x ⬝ᵥ x) * deriv G (x ⬝ᵥ x) ∂gaussianPoint d := by
    rw [← integral_add i2 i3]
    congr 1
    funext x
    rw [hderiv, mul_add, ← mul_assoc (x ⬝ᵥ x) (u7_H (x ⬝ᵥ x)), u7_mul_H]
  rw [hA, hstein, hC]
  ring

/-- The radial coefficient has mean zero. -/
theorem integral_radialCoeff {d : ℕ} (hd : 3 ≤ d) :
    ∫ x, radialCoeff d (x ⬝ᵥ x) ∂gaussianPoint d = 0 := by
  have h := integral_radialCoeff_mul hd (fun _ => (1 : ℝ)) contDiff_const (B := 1)
    (fun t => by simp) (fun t => by simp)
  simpa using h

/-! ### Helpers for the moment recursion (`integral_trace_radialSum_pow_le`) -/

/-! #### Matrix calculus -/

private theorem u8_hasDerivAt_matrix_trace {d : ℕ} {F : ℝ → Mat d} {D : Mat d} {t : ℝ}
    (hF : HasDerivAt F D t) :
    HasDerivAt (fun s => (F s).trace) D.trace t := by
  let L : Mat d →L[ℝ] ℝ := (Matrix.traceLinearMap (Fin d) ℝ ℝ).toContinuousLinearMap
  exact L.hasFDerivAt.comp_hasDerivAt t hF

@[fun_prop] private theorem u8_contDiff_matrix_trace {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : WithTop ℕ∞} {F : E → Mat d} (hF : ContDiff ℝ n F) :
    ContDiff ℝ n (fun x => (F x).trace) := by
  let L : Mat d →L[ℝ] ℝ := (Matrix.traceLinearMap (Fin d) ℝ ℝ).toContinuousLinearMap
  exact L.contDiff.comp hF

/-- Derivative of `s ↦ Tr(A (B + g(s) A)ⁿ)`, keeping every ordered insertion position. -/
private theorem u8_hasDerivAt_trace_power {d : ℕ} (A B : Mat d) {g : ℝ → ℝ} {g' t : ℝ}
    (hg : HasDerivAt g g' t) (n : ℕ) :
    HasDerivAt (fun s => (A * (B + g s • A) ^ n).trace)
      (g' * ∑ j ∈ Finset.range n,
        (A * (B + g t • A) ^ (n - 1 - j) * A * (B + g t • A) ^ j).trace) t := by
  have hf := (hasDerivAt_const t B).add (hg.smul_const A)
  have hp := u8_hasDerivAt_matrix_trace ((hasDerivAt_const t A).mul (hf.fun_pow' n))
  convert hp using 1
  simp only [zero_add, zero_mul, Matrix.trace_sum, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.trace_smul, Finset.mul_sum, Nat.pred_eq_sub_one, Matrix.mul_assoc, Pi.add_apply,
    smul_eq_mul]

/-! #### Sandwich inequalities -/

private theorem u8_frobInner_symmetric_sandwich {d : ℕ} {S A : Mat d}
    (hS : S.IsSymm) (hA : A.IsSymm) (a b c e : ℕ) :
    frobInner (S ^ a * A * S ^ b) (S ^ c * A * S ^ e) =
      (S ^ (a + c) * A * S ^ (b + e) * A).trace := by
  have ht (k : ℕ) : (S ^ k)ᵀ = S ^ k := by rw [Matrix.transpose_pow, hS.eq]
  calc
    _ = (S ^ b * (A * S ^ a * S ^ c * A * S ^ e)).trace := by
      rw [frobInner, Matrix.transpose_mul, Matrix.transpose_mul, ht, ht, hA.eq]
      simp only [Matrix.mul_assoc]
    _ = (A * S ^ a * S ^ c * A * S ^ e * S ^ b).trace := Matrix.trace_mul_comm _ _
    _ = (A * (S ^ (a + c) * A * S ^ (b + e))).trace := by
      rw [pow_add S a c, add_comm b e, pow_add S e b]
      simp only [Matrix.mul_assoc]
    _ = _ := Matrix.trace_mul_comm _ _

private theorem u8_trace_square_mul_even_nonneg {d : ℕ} {S A : Mat d}
    (hS : S.IsSymm) (hA : A.IsSymm) (p : ℕ) :
    0 ≤ (A ^ 2 * S ^ (2 * p)).trace := by
  have he : frobInner (S ^ p * A) (S ^ p * A) = (A ^ 2 * S ^ (2 * p)).trace := by
    have hh := u8_frobInner_symmetric_sandwich hS hA p 0 p 0
    simp only [pow_zero, Matrix.mul_one, zero_add, show p + p = 2 * p by omega] at hh
    apply hh.trans
    rw [pow_two, Matrix.trace_mul_comm (A * A) (S ^ (2 * p))]
    simp only [Matrix.mul_assoc]
  rw [← he]
  exact frobInner_self_nonneg _

private theorem u8_even_sandwich_frob_le {d : ℕ} {S A : Mat d} (hS : S.IsSymm) (hA : A.IsSymm)
    {a p : ℕ} (ha : a ≤ p) :
    frobInner (S ^ (p - a) * A * S ^ a) (S ^ (p - a) * A * S ^ a) ≤
      (A ^ 2 * S ^ (2 * p)).trace := by
  rw [u8_frobInner_symmetric_sandwich hS hA,
    show p - a + (p - a) = 2 * (p - a) by omega, show a + a = 2 * a by omega]
  exact (trace_sandwich_le hS hA ha).trans_eq (Matrix.trace_mul_comm _ _)

/-- Every ordered sandwich `Tr(A S^j A S^(2p-j))`, odd `j` included, is bounded by
`Tr(A² S^(2p))`. -/
private theorem u8_abs_trace_sandwich_le {d : ℕ} {S A : Mat d} (hS : S.IsSymm)
    (hA : A.IsSymm) {j p : ℕ} (hj : j ≤ 2 * p) :
    |(A * S ^ j * A * S ^ (2 * p - j)).trace| ≤ (A ^ 2 * S ^ (2 * p)).trace := by
  let a := j / 2
  have ha : a ≤ p := by dsimp [a]; omega
  have hT := u8_trace_square_mul_even_nonneg hS hA p
  have hcyc : (A * S ^ j * A * S ^ (2 * p - j)).trace = (S ^ (2 * p - j) * A * S ^ j * A).trace := by
    rw [Matrix.trace_mul_comm (A * S ^ j * A) (S ^ (2 * p - j))]
    simp only [Matrix.mul_assoc]
  rw [hcyc]
  rcases Nat.mod_two_eq_zero_or_one j with heven | hodd
  · have hj' : j = 2 * a := by dsimp [a]; omega
    have he : (S ^ (2 * p - j) * A * S ^ j * A).trace =
        frobInner (S ^ (p - a) * A * S ^ a) (S ^ (p - a) * A * S ^ a) := by
      rw [u8_frobInner_symmetric_sandwich hS hA,
        show 2 * p - j = (p - a) + (p - a) by omega, show j = a + a by omega]
    rw [he, abs_of_nonneg (frobInner_self_nonneg _)]
    exact u8_even_sandwich_frob_le hS hA ha
  · have hj' : j = 2 * a + 1 := by dsimp [a]; omega
    have ha' : a + 1 ≤ p := by omega
    let X := S ^ (p - a) * A * S ^ a
    let Y := S ^ (p - (a + 1)) * A * S ^ (a + 1)
    have he : (S ^ (2 * p - j) * A * S ^ j * A).trace = frobInner X Y := by
      dsimp only [X, Y]
      rw [u8_frobInner_symmetric_sandwich hS hA,
        show 2 * p - j = (p - a) + (p - (a + 1)) by omega, show j = a + (a + 1) by omega]
    have hX : frobInner X X ≤ (A ^ 2 * S ^ (2 * p)).trace := u8_even_sandwich_frob_le hS hA ha
    have hY : frobInner Y Y ≤ (A ^ 2 * S ^ (2 * p)).trace := u8_even_sandwich_frob_le hS hA ha'
    rw [he]
    apply (sq_le_sq₀ (abs_nonneg _) hT).mp
    rw [sq_abs]
    exact (frobInner_sq_le_self_mul_self X Y).trans
      (by simpa only [pow_two] using mul_le_mul hX hY (frobInner_self_nonneg Y) hT)

private theorem u8_trace_transpose_sandwich_eq_sum {d : ℕ} (X B : Mat d) :
    (Xᵀ * B * X).trace = ∑ i : Fin d, (fun j => X j i) ⬝ᵥ (B *ᵥ fun j => X j i) := by
  have he : (Xᵀ * B * X).trace = frobInner X (B * X) := by
    simp only [frobInner, Matrix.mul_assoc]
  rw [he, frobInner_eq_sum, Finset.sum_comm]
  rfl

/-- A quadratic-form bound contracts against every even power: `Tr(B S^(2p)) ≤ ν Tr S^(2p)`. -/
private theorem u8_trace_mul_even_le_of_qfBound {d : ℕ} {S B : Mat d} (hS : S.IsSymm)
    {ν : ℝ} (hB : QFBound B ν) (p : ℕ) :
    (B * S ^ (2 * p)).trace ≤ ν * (S ^ (2 * p)).trace := by
  have ht : (S ^ p)ᵀ = S ^ p := by rw [Matrix.transpose_pow, hS.eq]
  have he : (B * S ^ (2 * p)).trace = ((S ^ p)ᵀ * B * S ^ p).trace := by
    rw [ht, show 2 * p = p + p by omega, pow_add, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
  have hi : (S ^ (2 * p)).trace =
      ∑ i : Fin d, (fun j => (S ^ p) j i) ⬝ᵥ (fun j => (S ^ p) j i) := by
    have hh := u8_trace_transpose_sandwich_eq_sum (S ^ p) (1 : Mat d)
    simpa only [ht, Matrix.mul_one, Matrix.one_mulVec, ← pow_add,
      show p + p = 2 * p by omega] using hh
  rw [he, u8_trace_transpose_sandwich_eq_sum, hi, Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => (le_abs_self _).trans (hB.2 (fun j => (S ^ p) j i)))

private theorem u8_trace_sq_nonneg {d : ℕ} {A : Mat d} (hA : A.IsSymm) : 0 ≤ (A ^ 2).trace := by
  have h : (A ^ 2).trace = frobInner A A := by
    rw [frobInner, hA.eq, pow_two]
  rw [h]
  exact frobInner_self_nonneg A

/-! #### Linear combinations `Σᵢ uᵢ Aᵢ` -/

private theorem u8_sum_update_smul {d m : ℕ} (A : Fin m → Mat d) (u : Fin m → ℝ) (i : Fin m)
    (t : ℝ) :
    ∑ j, Function.update u i t j • A j = (∑ j, Function.update u i 0 j • A j) + t • A i := by
  have he : Function.update u i t =
      fun j => Function.update u i 0 j + if j = i then t else 0 := by
    funext j
    by_cases hj : j = i <;> simp [hj]
  rw [he]
  simp [add_smul, Finset.sum_add_distrib, ite_smul]

private theorem u8_sum_smul_isSymm {d m : ℕ} (A : Fin m → Mat d) (hA : ∀ i, (A i).IsSymm)
    (u : Fin m → ℝ) : (∑ i, u i • A i).IsSymm := by
  change (∑ i, u i • A i)ᵀ = ∑ i, u i • A i
  simp only [Matrix.transpose_sum, Matrix.transpose_smul, (hA _).eq]

private theorem u8_trace_pow_succ {d m : ℕ} (A : Fin m → Mat d) (u : Fin m → ℝ) (n : ℕ) :
    ((∑ i, u i • A i) ^ (n + 1)).trace = ∑ i, u i * (A i * (∑ j, u j • A j) ^ n).trace := by
  rw [pow_succ', Matrix.sum_mul, Matrix.trace_sum]
  simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

/-- The pointwise derivative bound:
`Σᵢ wᵢ Σⱼ Tr(Aᵢ S^(2p-j) Aᵢ S^j) ≤ κ (2p+1) Tr((Σᵢ Aᵢ²) S^(2p))` when `|wᵢ| ≤ κ`. -/
private theorem u8_weighted_trace_derivative_le {d m : ℕ} (A : Fin m → Mat d)
    (hA : ∀ i, (A i).IsSymm) {S : Mat d} (hS : S.IsSymm) {κ : ℝ} (hκ : 0 ≤ κ)
    (w : Fin m → ℝ) (hw : ∀ i, |w i| ≤ κ) (p : ℕ) :
    (∑ i, w i * ∑ j ∈ Finset.range (2 * p + 1), (A i * S ^ (2 * p - j) * A i * S ^ j).trace) ≤
      κ * ((2 * p + 1 : ℕ) : ℝ) * ((∑ i, A i ^ 2) * S ^ (2 * p)).trace := by
  have hpoint (i : Fin m) (j : ℕ) (hj : j ∈ Finset.range (2 * p + 1)) :
      w i * (A i * S ^ (2 * p - j) * A i * S ^ j).trace ≤ κ * ((A i) ^ 2 * S ^ (2 * p)).trace := by
    have hj' : j ≤ 2 * p := by have := Finset.mem_range.mp hj; omega
    have hb := u8_abs_trace_sandwich_le hS (hA i) (show 2 * p - j ≤ 2 * p by omega)
    rw [show 2 * p - (2 * p - j) = j by omega] at hb
    calc
      _ ≤ |w i * (A i * S ^ (2 * p - j) * A i * S ^ j).trace| := le_abs_self _
      _ = |w i| * |(A i * S ^ (2 * p - j) * A i * S ^ j).trace| := abs_mul _ _
      _ ≤ κ * ((A i) ^ 2 * S ^ (2 * p)).trace := mul_le_mul (hw i) hb (abs_nonneg _) hκ
  calc
    _ = ∑ j ∈ Finset.range (2 * p + 1), ∑ i, w i * (A i * S ^ (2 * p - j) * A i * S ^ j).trace := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ ∑ _j ∈ Finset.range (2 * p + 1), κ * ((∑ i, A i ^ 2) * S ^ (2 * p)).trace := by
      apply Finset.sum_le_sum
      intro j hj
      calc
        _ ≤ ∑ i, κ * ((A i) ^ 2 * S ^ (2 * p)).trace := Finset.sum_le_sum (fun i _ => hpoint i j hj)
        _ = κ * ((∑ i, A i ^ 2) * S ^ (2 * p)).trace := by
          rw [Matrix.sum_mul, Matrix.trace_sum, Finset.mul_sum]
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-! #### Bounded functions of finitely many scalar coordinates -/

private theorem u8_bounded_scalar_comp_exists_bound {Ω : Type*} {m : ℕ} (ζ : Ω → ℝ) {B : ℝ}
    (hζ : ∀ x, |ζ x| ≤ B) (F : (Fin m → ℝ) → ℝ) (hF : Continuous F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Fin m → Ω, |F (fun i => ζ (x i))| ≤ C := by
  let K : Set (Fin m → ℝ) := Set.Icc (fun _ => -B) (fun _ => B)
  have hK : IsCompact K := isCompact_Icc
  obtain ⟨C, hC⟩ := hK.bddAbove_image hF.abs.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  apply le_trans _ (le_max_left _ _)
  apply hC
  refine ⟨fun i => ζ (x i), ?_, rfl⟩
  exact ⟨fun i => (abs_le.mp (hζ (x i))).1, fun i => (abs_le.mp (hζ (x i))).2⟩

private theorem u8_measurable_scalar_comp {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} {ζ : Ω → ℝ}
    (hζ : Measurable ζ) {F : (Fin m → ℝ) → ℝ} (hF : Continuous F) :
    Measurable (fun x : Fin m → Ω => F (fun i => ζ (x i))) :=
  hF.measurable.comp (measurable_pi_iff.mpr (fun i => hζ.comp (measurable_pi_apply i)))

private theorem u8_integrable_bounded_scalar_comp {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {ζ : Ω → ℝ} (hζ : Measurable ζ) {B : ℝ} (hB : ∀ x, |ζ x| ≤ B) {F : (Fin m → ℝ) → ℝ}
    (hF : Continuous F) (ν : Measure (Fin m → Ω)) [IsFiniteMeasure ν] :
    Integrable (fun x : Fin m → Ω => F (fun i => ζ (x i))) ν := by
  obtain ⟨C, -, hC⟩ := u8_bounded_scalar_comp_exists_bound ζ hB F hF
  exact Integrable.of_bound (u8_measurable_scalar_comp hζ hF).aestronglyMeasurable C
    (Filter.Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs] using hC x))

private theorem u8_integrable_bounded_weight_scalar_comp {Ω : Type*} [MeasurableSpace Ω]
    {m : ℕ} {ζ : Ω → ℝ} (hζ : Measurable ζ) {B : ℝ} (hB : ∀ x, |ζ x| ≤ B)
    {F : (Fin m → ℝ) → ℝ} (hF : Continuous F)
    {η : (Fin m → Ω) → ℝ} (hη : Measurable η) {D : ℝ} (hD : ∀ x, |η x| ≤ D)
    (ν : Measure (Fin m → Ω)) [IsFiniteMeasure ν] :
    Integrable (fun x : Fin m → Ω => η x * F (fun i => ζ (x i))) ν := by
  obtain ⟨C, -, hC⟩ := u8_bounded_scalar_comp_exists_bound ζ hB F hF
  refine Integrable.of_bound (hη.mul (u8_measurable_scalar_comp hζ hF)).aestronglyMeasurable
    (|D| * C) (Filter.Eventually.of_forall (fun x => ?_))
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul ((hD x).trans (le_abs_self _)) (hC x) (abs_nonneg _) (abs_nonneg _)

private theorem u8_scalar_comp_update {Ω : Type*} {m : ℕ} (ζ : Ω → ℝ) (x : Fin m → Ω)
    (i : Fin m) (z : Ω) :
    (fun j => ζ (Function.update x i z j)) = Function.update (fun j => ζ (x j)) i (ζ z) := by
  funext j
  by_cases hji : j = i
  · subst j
    simp only [Function.update_self]
  · simp only [Function.update_of_ne hji]

/-- Integrating out one coordinate of a product measure, for a bounded weight in that
coordinate times a continuous function of all scalar coordinates. -/
private theorem u8_integral_weight_refresh {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : ℕ} {ζ η : Ω → ℝ} (hζ : Measurable ζ) (hη : Measurable η)
    {B D : ℝ} (hB : ∀ x, |ζ x| ≤ B) (hD : ∀ x, |η x| ≤ D)
    {F : (Fin m → ℝ) → ℝ} (hF : Continuous F) (i : Fin m) :
    (∫ x : Fin m → Ω, η (x i) * F (fun j => ζ (x j)) ∂Measure.pi (fun _ : Fin m => μ)) =
      ∫ x : Fin m → Ω, ∫ z : Ω, η z * F (Function.update (fun j => ζ (x j)) i (ζ z))
        ∂μ ∂Measure.pi (fun _ : Fin m => μ) := by
  obtain ⟨C, -, hC⟩ := u8_bounded_scalar_comp_exists_bound ζ hB F hF
  have hC' : ∀ x : Fin m → Ω, |η (x i) * F (fun j => ζ (x j))| ≤ |D| * C := fun x => by
    rw [abs_mul]
    exact mul_le_mul ((hD (x i)).trans (le_abs_self _)) (hC x) (abs_nonneg _) (abs_nonneg _)
  have hm := (hη.comp (measurable_pi_apply i)).mul (u8_measurable_scalar_comp hζ hF)
  have hh := integral_pi_refresh (μ := μ)
    (fun x : Fin m → Ω => η (x i) * F (fun j => ζ (x j))) hm hC' i
  simpa only [u8_scalar_comp_update, Function.update_self] using hh

/-! #### The moment recursion for an abstract bounded Stein pair `(ζ, η)` -/

/-- Stein in one coordinate of `Tr(Aᵢ Sⁿ)`, `S = Σⱼ ζ(xⱼ) Aⱼ`. -/
private theorem u8_integral_stein_coord {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d m : ℕ} {ζ η : Ω → ℝ} (hζ : Measurable ζ) (hη : Measurable η)
    {B D : ℝ} (hB : ∀ x, |ζ x| ≤ B) (hD : ∀ x, |η x| ≤ D)
    (hid : ∀ f : ℝ → ℝ, ContDiff ℝ 1 f →
      ∫ x, ζ x * f (ζ x) ∂μ = ∫ x, η x * deriv f (ζ x) ∂μ)
    (A : Fin m → Mat d) (i : Fin m) (n : ℕ) :
    ∫ x : Fin m → Ω, ζ (x i) * (A i * (∑ j, ζ (x j) • A j) ^ n).trace
        ∂Measure.pi (fun _ => μ) =
      ∫ x : Fin m → Ω, η (x i) * ∑ k ∈ Finset.range n,
        (A i * (∑ j, ζ (x j) • A j) ^ (n - 1 - k) * A i * (∑ j, ζ (x j) • A j) ^ k).trace
        ∂Measure.pi (fun _ => μ) := by
  have h1 := u8_integral_weight_refresh (μ := μ) hζ hζ hB hB
    (F := fun u : Fin m → ℝ => (A i * (∑ j, u j • A j) ^ n).trace) (by fun_prop) i
  have h2 := u8_integral_weight_refresh (μ := μ) hζ hη hB hD
    (F := fun u : Fin m → ℝ => ∑ k ∈ Finset.range n,
      (A i * (∑ j, u j • A j) ^ (n - 1 - k) * A i * (∑ j, u j • A j) ^ k).trace)
    (by fun_prop) i
  beta_reduce at h1 h2
  rw [h1, h2]
  apply integral_congr_ae
  filter_upwards [] with x
  let B0 := ∑ j, Function.update (fun j => ζ (x j)) i 0 j • A j
  let f : ℝ → ℝ := fun t => (A i * (B0 + t • A i) ^ n).trace
  have hf : ContDiff ℝ 1 f := by dsimp only [f]; fun_prop
  have hd (t : ℝ) : deriv f t = ∑ k ∈ Finset.range n,
      (A i * (B0 + t • A i) ^ (n - 1 - k) * A i * (B0 + t • A i) ^ k).trace := by
    simpa only [one_mul, id_eq, f] using
      (u8_hasDerivAt_trace_power (A i) B0 (hasDerivAt_id t) n).deriv
  convert hid f hf using 1
  · apply integral_congr_ae
    filter_upwards [] with z
    rw [u8_sum_update_smul A (fun j => ζ (x j)) i (ζ z)]
  · apply integral_congr_ae
    filter_upwards [] with z
    rw [hd, u8_sum_update_smul A (fun j => ζ (x j)) i (ζ z)]

private theorem u8_integral_trace_succ_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d m : ℕ} {ζ η : Ω → ℝ} (hζ : Measurable ζ) (hη : Measurable η)
    {B D : ℝ} (hB : ∀ x, |ζ x| ≤ B) (hD : ∀ x, |η x| ≤ D)
    (hid : ∀ f : ℝ → ℝ, ContDiff ℝ 1 f →
      ∫ x, ζ x * f (ζ x) ∂μ = ∫ x, η x * deriv f (ζ x) ∂μ)
    (A : Fin m → Mat d) (n : ℕ) :
    ∫ x : Fin m → Ω, ((∑ j, ζ (x j) • A j) ^ (n + 1)).trace ∂Measure.pi (fun _ => μ) =
      ∫ x : Fin m → Ω, ∑ i, η (x i) * ∑ k ∈ Finset.range n,
        (A i * (∑ j, ζ (x j) • A j) ^ (n - 1 - k) * A i * (∑ j, ζ (x j) • A j) ^ k).trace
        ∂Measure.pi (fun _ => μ) := by
  have hi (i : Fin m) : Integrable
      (fun x : Fin m → Ω => ζ (x i) * (A i * (∑ j, ζ (x j) • A j) ^ n).trace)
      (Measure.pi (fun _ => μ)) := by
    have h := u8_integrable_bounded_weight_scalar_comp hζ hB
      (F := fun u : Fin m → ℝ => (A i * (∑ j, u j • A j) ^ n).trace) (by fun_prop)
      (hζ.comp (measurable_pi_apply i)) (fun x => hB (x i)) (Measure.pi (fun _ => μ))
    beta_reduce at h
    exact h
  have hj (i : Fin m) : Integrable
      (fun x : Fin m → Ω => η (x i) * ∑ k ∈ Finset.range n,
        (A i * (∑ j, ζ (x j) • A j) ^ (n - 1 - k) * A i * (∑ j, ζ (x j) • A j) ^ k).trace)
      (Measure.pi (fun _ => μ)) := by
    have h := u8_integrable_bounded_weight_scalar_comp hζ hB
      (F := fun u : Fin m → ℝ => ∑ k ∈ Finset.range n,
        (A i * (∑ j, u j • A j) ^ (n - 1 - k) * A i * (∑ j, u j • A j) ^ k).trace)
      (by fun_prop) (hη.comp (measurable_pi_apply i)) (fun x => hD (x i))
      (Measure.pi (fun _ => μ))
    beta_reduce at h
    exact h
  simp_rw [u8_trace_pow_succ]
  rw [integral_finsetSum _ (fun i _ => hi i), integral_finsetSum _ (fun i _ => hj i)]
  exact Finset.sum_congr rfl (fun i _ => u8_integral_stein_coord hζ hη hB hD hid A i n)

/-- One step of the recursion: `E Tr S^(2p+2) ≤ κ (2p+1) E Tr((Σᵢ Aᵢ²) S^(2p))`. -/
private theorem u8_integral_trace_even_succ_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d m : ℕ} {ζ η : Ω → ℝ} (hζ : Measurable ζ)
    (hη : Measurable η) {B κ : ℝ} (hB : ∀ x, |ζ x| ≤ B) (hκ : 0 ≤ κ) (hD : ∀ x, |η x| ≤ κ)
    (hid : ∀ f : ℝ → ℝ, ContDiff ℝ 1 f →
      ∫ x, ζ x * f (ζ x) ∂μ = ∫ x, η x * deriv f (ζ x) ∂μ)
    (A : Fin m → Mat d) (hA : ∀ i, (A i).IsSymm) (p : ℕ) :
    ∫ x : Fin m → Ω, ((∑ j, ζ (x j) • A j) ^ (2 * (p + 1))).trace ∂Measure.pi (fun _ => μ) ≤
      κ * ((2 * p + 1 : ℕ) : ℝ) *
        ∫ x : Fin m → Ω, ((∑ i, A i ^ 2) * (∑ j, ζ (x j) • A j) ^ (2 * p)).trace
          ∂Measure.pi (fun _ => μ) := by
  rw [show 2 * (p + 1) = (2 * p + 1) + 1 by ring, u8_integral_trace_succ_eq hζ hη hB hD hid A]
  have hi (i : Fin m) : Integrable
      (fun x : Fin m → Ω => η (x i) * ∑ k ∈ Finset.range (2 * p + 1),
        (A i * (∑ j, ζ (x j) • A j) ^ (2 * p + 1 - 1 - k) * A i *
          (∑ j, ζ (x j) • A j) ^ k).trace)
      (Measure.pi (fun _ => μ)) := by
    have h := u8_integrable_bounded_weight_scalar_comp hζ hB
      (F := fun u : Fin m → ℝ => ∑ k ∈ Finset.range (2 * p + 1),
        (A i * (∑ j, u j • A j) ^ (2 * p + 1 - 1 - k) * A i * (∑ j, u j • A j) ^ k).trace)
      (by fun_prop) (hη.comp (measurable_pi_apply i)) (fun x => hD (x i))
      (Measure.pi (fun _ => μ))
    beta_reduce at h
    exact h
  have hint : Integrable
      (fun x : Fin m → Ω => ((∑ i, A i ^ 2) * (∑ j, ζ (x j) • A j) ^ (2 * p)).trace)
      (Measure.pi (fun _ => μ)) := by
    have h := u8_integrable_bounded_scalar_comp hζ hB
      (F := fun u : Fin m → ℝ => ((∑ i, A i ^ 2) * (∑ j, u j • A j) ^ (2 * p)).trace)
      (by fun_prop) (Measure.pi (fun _ => μ))
    beta_reduce at h
    exact h
  calc
    _ ≤ ∫ x : Fin m → Ω, κ * ((2 * p + 1 : ℕ) : ℝ) *
          ((∑ i, A i ^ 2) * (∑ j, ζ (x j) • A j) ^ (2 * p)).trace
          ∂Measure.pi (fun _ => μ) := by
      apply integral_mono (integrable_finsetSum _ (fun i _ => hi i)) (hint.const_mul _)
      intro x
      simpa only [Nat.add_sub_cancel] using
        u8_weighted_trace_derivative_le A hA (u8_sum_smul_isSymm A hA _) hκ
          (fun i => η (x i)) (fun i => hD (x i)) p
    _ = _ := integral_const_mul _ _

/-- The closed recursion: `E Tr S^(2p+2) ≤ (κ (2p+1) ν)^p (κ T)`. -/
private theorem u8_integral_trace_even_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d m : ℕ} {ζ η : Ω → ℝ} (hζ : Measurable ζ)
    (hη : Measurable η) {B κ : ℝ} (hB : ∀ x, |ζ x| ≤ B) (hκ : 0 ≤ κ) (hD : ∀ x, |η x| ≤ κ)
    (hid : ∀ f : ℝ → ℝ, ContDiff ℝ 1 f →
      ∫ x, ζ x * f (ζ x) ∂μ = ∫ x, η x * deriv f (ζ x) ∂μ)
    (A : Fin m → Mat d) (hA : ∀ i, (A i).IsSymm) {ν T : ℝ} (hν : 0 ≤ ν)
    (hV : QFBound (∑ i, A i ^ 2) ν) (hT : (∑ i, A i ^ 2).trace ≤ T) (p : ℕ) :
    ∫ x : Fin m → Ω, ((∑ j, ζ (x j) • A j) ^ (2 * (p + 1))).trace ∂Measure.pi (fun _ => μ) ≤
      (κ * ((2 * p + 1 : ℕ) : ℝ) * ν) ^ p * (κ * T) := by
  have hT0 : 0 ≤ T := le_trans (by
    rw [Matrix.trace_sum]
    exact Finset.sum_nonneg (fun i _ => u8_trace_sq_nonneg (hA i))) hT
  induction p with
  | zero =>
    calc
      _ ≤ κ * ((2 * 0 + 1 : ℕ) : ℝ) *
          ∫ x : Fin m → Ω, ((∑ i, A i ^ 2) * (∑ j, ζ (x j) • A j) ^ (2 * 0)).trace
            ∂Measure.pi (fun _ => μ) :=
        u8_integral_trace_even_succ_le hζ hη hB hκ hD hid A hA 0
      _ = κ * (∑ i, A i ^ 2).trace := by simp
      _ ≤ κ * T := mul_le_mul_of_nonneg_left hT hκ
      _ = _ := by rw [pow_zero, one_mul]
  | succ p ih =>
    have hS (x : Fin m → Ω) := u8_sum_smul_isSymm A hA (fun j => ζ (x j))
    have hint1 : Integrable
        (fun x : Fin m → Ω => ((∑ i, A i ^ 2) * (∑ j, ζ (x j) • A j) ^ (2 * (p + 1))).trace)
        (Measure.pi (fun _ => μ)) := by
      have h := u8_integrable_bounded_scalar_comp hζ hB
        (F := fun u : Fin m → ℝ => ((∑ i, A i ^ 2) * (∑ j, u j • A j) ^ (2 * (p + 1))).trace)
        (by fun_prop) (Measure.pi (fun _ => μ))
      beta_reduce at h
      exact h
    have hint2 : Integrable
        (fun x : Fin m → Ω => ((∑ j, ζ (x j) • A j) ^ (2 * (p + 1))).trace)
        (Measure.pi (fun _ => μ)) := by
      have h := u8_integrable_bounded_scalar_comp hζ hB
        (F := fun u : Fin m → ℝ => ((∑ j, u j • A j) ^ (2 * (p + 1))).trace)
        (by fun_prop) (Measure.pi (fun _ => μ))
      beta_reduce at h
      exact h
    have hJ : ∫ x : Fin m → Ω, ((∑ i, A i ^ 2) * (∑ j, ζ (x j) • A j) ^ (2 * (p + 1))).trace
          ∂Measure.pi (fun _ => μ) ≤
        ν * ∫ x : Fin m → Ω, ((∑ j, ζ (x j) • A j) ^ (2 * (p + 1))).trace
          ∂Measure.pi (fun _ => μ) := by
      calc
        _ ≤ ∫ x : Fin m → Ω, ν * ((∑ j, ζ (x j) • A j) ^ (2 * (p + 1))).trace
              ∂Measure.pi (fun _ => μ) := by
          apply integral_mono hint1 (hint2.const_mul _)
          intro x
          exact u8_trace_mul_even_le_of_qfBound (hS x) hV (p + 1)
        _ = _ := integral_const_mul _ _
    have hc : 0 ≤ κ * ((2 * (p + 1) + 1 : ℕ) : ℝ) := by positivity
    have hpow : (κ * ((2 * p + 1 : ℕ) : ℝ) * ν) ^ p ≤
        (κ * ((2 * (p + 1) + 1 : ℕ) : ℝ) * ν) ^ p := by
      apply pow_le_pow_left₀ (by positivity)
      apply mul_le_mul_of_nonneg_right _ hν
      apply mul_le_mul_of_nonneg_left _ hκ
      exact_mod_cast (by omega : 2 * p + 1 ≤ 2 * (p + 1) + 1)
    have hκT : 0 ≤ κ * T := mul_nonneg hκ hT0
    calc
      _ ≤ κ * ((2 * (p + 1) + 1 : ℕ) : ℝ) *
          ∫ x : Fin m → Ω, ((∑ i, A i ^ 2) * (∑ j, ζ (x j) • A j) ^ (2 * (p + 1))).trace
            ∂Measure.pi (fun _ => μ) :=
        u8_integral_trace_even_succ_le hζ hη hB hκ hD hid A hA (p + 1)
      _ ≤ κ * ((2 * (p + 1) + 1 : ℕ) : ℝ) *
          (ν * ((κ * ((2 * p + 1 : ℕ) : ℝ) * ν) ^ p * (κ * T))) :=
        mul_le_mul_of_nonneg_left (hJ.trans (mul_le_mul_of_nonneg_left ih hν)) hc
      _ = (κ * ((2 * (p + 1) + 1 : ℕ) : ℝ) * ν) * (κ * ((2 * p + 1 : ℕ) : ℝ) * ν) ^ p *
          (κ * T) := by ring
      _ ≤ (κ * ((2 * (p + 1) + 1 : ℕ) : ℝ) * ν) *
          (κ * ((2 * (p + 1) + 1 : ℕ) : ℝ) * ν) ^ p * (κ * T) := by
        apply mul_le_mul_of_nonneg_right _ hκT
        exact mul_le_mul_of_nonneg_left hpow (mul_nonneg hc hν)
      _ = _ := by ring

/-! #### The radial coefficient -/

private theorem u8_deriv_radialCoeff_eq_zero (d : ℕ) {t : ℝ} (ht : t < 1 / 4) :
    deriv (radialCoeff d) t = 0 := by
  have hev : radialCoeff d =ᶠ[nhds t] fun _ => (0 : ℝ) := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact u6_radialCoeff_of_le_quarter d (le_of_lt hs)
  rw [hev.deriv_eq, deriv_const]

/-- The derivative of the radial coefficient is bounded. -/
private theorem u8_deriv_radialCoeff_bound {d : ℕ} (hd : 3 ≤ d) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t, |deriv (radialCoeff d) t| ≤ M := by
  obtain ⟨K0, hK0, hK⟩ := radialCoeff_bounds
  have hcont : Continuous (deriv (radialCoeff d)) :=
    (contDiff_radialCoeff d).continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (1 / 4 : ℝ)) (b := 1 / 2)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max C K0, le_max_of_le_right hK0.le, fun t => ?_⟩
  by_cases h1 : t < 1 / 4
  · rw [u8_deriv_radialCoeff_eq_zero d h1, abs_zero]
    exact le_max_of_le_right hK0.le
  by_cases h2 : t ≤ 1 / 2
  · have h := hC t ⟨not_lt.mp h1, h2⟩
    rw [Real.norm_eq_abs] at h
    exact le_max_of_le_left h
  · have h := (hK d hd t).2
    rw [u6_radialCutoff_of_half_le (by linarith), one_mul] at h
    exact le_max_of_le_right h

/-- The radial Stein identity for a test function of the radial coefficient:
`E[ψ f(ψ)] = E[(2/d) χ ψ' f'(ψ)]`. -/
private theorem u8_radial_stein_comp {d : ℕ} (hd : 3 ≤ d) (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) :
    ∫ x, radialCoeff d (x ⬝ᵥ x) * f (radialCoeff d (x ⬝ᵥ x)) ∂gaussianPoint d =
      ∫ x, (2 / (d : ℝ)) * (radialCutoff (x ⬝ᵥ x) * deriv (radialCoeff d) (x ⬝ᵥ x)) *
        deriv f (radialCoeff d (x ⬝ᵥ x)) ∂gaussianPoint d := by
  obtain ⟨K0, hK0, hK⟩ := radialCoeff_bounds
  have hψ : ContDiff ℝ 1 (radialCoeff d) := (contDiff_radialCoeff d).of_le (by simp)
  obtain ⟨M, hM0, hM⟩ := u8_deriv_radialCoeff_bound hd
  obtain ⟨B1, hB1⟩ := (isCompact_Icc (a := -K0) (b := K0)).exists_bound_of_continuousOn
    hf.continuous.continuousOn
  obtain ⟨B2, hB2⟩ := (isCompact_Icc (a := -K0) (b := K0)).exists_bound_of_continuousOn
    (hf.continuous_deriv le_rfl).continuousOn
  have hmem : ∀ t, radialCoeff d t ∈ Set.Icc (-K0) K0 := fun t => abs_le.mp (hK d hd t).1
  have hB2' : ∀ t, |deriv f (radialCoeff d t)| ≤ B2 := fun t => by
    simpa only [Real.norm_eq_abs] using hB2 _ (hmem t)
  have hB20 : 0 ≤ B2 := (abs_nonneg _).trans (hB2' 0)
  have hderiv : ∀ t, deriv (f ∘ radialCoeff d) t =
      deriv f (radialCoeff d t) * deriv (radialCoeff d) t := fun t =>
    deriv_comp (x := t) ((hf.differentiable one_ne_zero) _) ((hψ.differentiable one_ne_zero) _)
  have hGb : ∀ t, |(f ∘ radialCoeff d) t| ≤ max B1 (B2 * M) := fun t =>
    le_max_of_le_left (by simpa only [Real.norm_eq_abs, Function.comp_apply] using hB1 _ (hmem t))
  have hG'b : ∀ t, |deriv (f ∘ radialCoeff d) t| ≤ max B1 (B2 * M) := fun t => by
    rw [hderiv, abs_mul]
    exact le_max_of_le_right (mul_le_mul (hB2' t) (hM t) (abs_nonneg _) hB20)
  have h := integral_radialCoeff_mul hd (f ∘ radialCoeff d) (hf.comp hψ) hGb hG'b
  simp only [hderiv, Function.comp_apply] at h
  rw [h, ← integral_const_mul]
  congr 1
  funext x
  ring

/-- **The moment recursion for radial sums.** For fixed symmetric `C_a` with
`Σ_a C_a² ≤ ν` (as a quadratic form) and trace at most `T`,
`E Tr (Σ_a ψ_d(|v_a|²) C_a)^(2q) ≤ (K q ν/d)^(q-1) (K T/d)`. -/
theorem integral_trace_radialSum_pow_le :
    ∃ K : ℝ, 0 < K ∧ ∀ {d s : ℕ}, 3 ≤ d → ∀ (C : Fin s → Mat d), (∀ a, (C a).IsSymm) →
      ∀ {ν T : ℝ}, 0 ≤ ν → QFBound (∑ a, C a ^ 2) ν → (∑ a, C a ^ 2).trace ≤ T →
        ∀ q : ℕ, 1 ≤ q →
          ∫ v, ((∑ a, radialCoeff d (v a ⬝ᵥ v a) • C a) ^ (2 * q)).trace ∂gaussianSample d s ≤
            (K * q * ν / d) ^ (q - 1) * (K * T / d) := by
  obtain ⟨K0, hK0, hK⟩ := radialCoeff_bounds
  refine ⟨4 * K0, by positivity, ?_⟩
  intro d s hd C hC ν T hν hV hT q hq
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hψ : ContDiff ℝ 1 (radialCoeff d) := (contDiff_radialCoeff d).of_le (by simp)
  have hdot : Continuous (fun x : Fin d → ℝ => x ⬝ᵥ x) := continuous_id.dotProduct continuous_id
  have hζm : Measurable (fun x : Fin d → ℝ => radialCoeff d (x ⬝ᵥ x)) :=
    (hψ.continuous.comp hdot).measurable
  have hηm : Measurable (fun x : Fin d → ℝ =>
      (2 / (d : ℝ)) * (radialCutoff (x ⬝ᵥ x) * deriv (radialCoeff d) (x ⬝ᵥ x))) := by
    have h1 : Continuous radialCutoff := u6_contDiff_radialCutoff.continuous
    have h2 : Continuous (deriv (radialCoeff d)) := hψ.continuous_deriv le_rfl
    exact (continuous_const.mul ((h1.comp hdot).mul (h2.comp hdot))).measurable
  have hζb : ∀ x : Fin d → ℝ, |radialCoeff d (x ⬝ᵥ x)| ≤ K0 := fun x => (hK d hd _).1
  have hκ : 0 ≤ 2 / (d : ℝ) * K0 := by positivity
  have hηb : ∀ x : Fin d → ℝ,
      |(2 / (d : ℝ)) * (radialCutoff (x ⬝ᵥ x) * deriv (radialCoeff d) (x ⬝ᵥ x))| ≤
        2 / (d : ℝ) * K0 := fun x => by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / d)]
    exact mul_le_mul_of_nonneg_left (hK d hd _).2 (by positivity)
  have hT0 : 0 ≤ T := le_trans (by
    rw [Matrix.trace_sum]
    exact Finset.sum_nonneg (fun i _ => u8_trace_sq_nonneg (hC i))) hT
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
  have h := u8_integral_trace_even_le hζm hηm hζb hκ hηb
    (fun f hf => u8_radial_stein_comp hd f hf) C hC hν hV hT p
  refine le_trans h ?_
  rw [Nat.add_sub_cancel]
  have hbase : 2 / (d : ℝ) * K0 * ((2 * p + 1 : ℕ) : ℝ) * ν ≤
      4 * K0 * ((p + 1 : ℕ) : ℝ) * ν / d := by
    have e1 : 2 / (d : ℝ) * K0 * ((2 * p + 1 : ℕ) : ℝ) * ν =
        (2 * K0 * (2 * p + 1) * ν) * (1 / d) := by push_cast; ring
    have e2 : 4 * K0 * ((p + 1 : ℕ) : ℝ) * ν / d = (4 * K0 * (p + 1) * ν) * (1 / d) := by
      push_cast; ring
    rw [e1, e2]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith [mul_nonneg hK0.le hν]
  have hlast : 2 / (d : ℝ) * K0 * T ≤ 4 * K0 * T / d := by
    have e1 : 2 / (d : ℝ) * K0 * T = (2 * K0 * T) * (1 / d) := by ring
    have e2 : 4 * K0 * T / d = (4 * K0 * T) * (1 / d) := by ring
    rw [e1, e2]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith [mul_nonneg hK0.le hT0]
  apply mul_le_mul (pow_le_pow_left₀ (by positivity) hbase p) hlast
    (mul_nonneg hκ hT0) (by positivity)

end EllipsoidFitting.Graph.RemainingScaffold
