import Mathlib
import tighter.gaussian_concentration_rotation

/-!
# Gaussian concentration for `C¹` functions with bounded Euclidean gradient (Maurey–Pisier)

Let `γₙ = stdGaussianPi n` (i.i.d. `𝒩(0,1)` coordinates on `Fin n → ℝ`). For `f` of class `C¹`
with `‖∇f‖₂ ≤ L` everywhere (`GradBound f L`: `|Df(x) v| ≤ L ‖v‖₂` for all `x, v`; the Euclidean
norm is written out, since the norm of `Fin n → ℝ` is the sup norm) and `L > 0`, `t ≥ 0`:

`γₙ {x | t ≤ |f x − ∫ f dγₙ|} ≤ 2 exp(−2 t² / (π² L²))`   (`gaussian_concentration`).

The proof is the Maurey–Pisier rotation argument: with `(X_θ, X'_θ) = pairRot θ (X, Y)`,
`f X − f Y = ∫₀^{π/2} Df(X_θ) X'_θ dθ` (`sub_eq_integral_pairRot`), Jensen in `θ`
(`exp_mul_integral_le`), Tonelli, the rotation invariance `measurePreserving_pairRot`, and the
Gaussian MGF of the linear form `w ↦ Df(u) w`. Jensen in `Y` removes the independent copy.
-/

open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal

namespace EllipsoidFitting.TighterWindow.Concentration

open EllipsoidFitting.TighterWindow

variable {n : ℕ}

/-- `‖∇f(x)‖₂ ≤ L` for every `x`, in the form `|Df(x) v| ≤ L ‖v‖₂`. -/
def GradBound (f : (Fin n → ℝ) → ℝ) (L : ℝ) : Prop :=
  ∀ x v : Fin n → ℝ, |fderiv ℝ f x v| ≤ L * Real.sqrt (∑ i, v i ^ 2)

/-- The gradient vector `(∂ᵢ f(x))ᵢ`. -/
noncomputable def gradVec (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => fderiv ℝ f x (fun j => if i = j then 1 else 0)

theorem fderiv_apply_eq_sum (f : (Fin n → ℝ) → ℝ) (x v : Fin n → ℝ) :
    fderiv ℝ f x v = ∑ i, v i * gradVec f x i := by
  conv_lhs => rw [pi_eq_sum_univ v]
  simp [map_sum, gradVec]

theorem sum_sq_gradVec_le {f : (Fin n → ℝ) → ℝ} {L : ℝ} (h : GradBound f L)
    (x : Fin n → ℝ) : ∑ i, gradVec f x i ^ 2 ≤ L ^ 2 := by
  set S := ∑ i, gradVec f x i ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : fderiv ℝ f x (gradVec f x) = S := by
    rw [fderiv_apply_eq_sum]; simp [S, sq]
  have h2 := h x (gradVec f x)
  rw [h1, abs_of_nonneg hS] at h2
  have hr := Real.sq_sqrt hS
  have hr0 := Real.sqrt_nonneg S
  nlinarith [sq_nonneg (Real.sqrt S - L)]

/-- The Gaussian MGF of `w ↦ Df(u) w`. -/
theorem lintegral_exp_fderiv_le {f : (Fin n → ℝ) → ℝ} {L : ℝ} (h : GradBound f L)
    (u : Fin n → ℝ) (c : ℝ) :
    ∫⁻ w, ENNReal.ofReal (exp (c * fderiv ℝ f u w)) ∂stdGaussianPi n ≤
      ENNReal.ofReal (exp (c ^ 2 * L ^ 2 / 2)) := by
  have heq : ∀ w : Fin n → ℝ, c * fderiv ℝ f u w = ∑ i, (c * gradVec f u i) * w i := by
    intro w; rw [fderiv_apply_eq_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [heq]
  rw [lintegral_exp_sum_mul]
  apply ENNReal.ofReal_le_ofReal
  apply exp_le_exp.mpr
  have := sum_sq_gradVec_le h u
  have hc := sq_nonneg c
  calc ∑ i, (c * gradVec f u i) ^ 2 / 2 = c ^ 2 * (∑ i, gradVec f u i ^ 2) / 2 := by
        rw [Finset.mul_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ c ^ 2 * L ^ 2 / 2 := by gcongr

/-! ### The interpolation identity -/

/-- `G(u, w) = Df(u) w`. -/
noncomputable def dirDeriv (f : (Fin n → ℝ) → ℝ) (q : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
  fderiv ℝ f q.1 q.2

theorem continuous_dirDeriv {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (dirDeriv f) :=
  hf.continuous_fderiv_apply one_ne_zero

theorem continuous_pairRot_uncurry :
    Continuous fun q : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) => pairRot q.1 q.2 := by
  unfold pairRot
  refine Continuous.prodMk ?_ ?_
  · exact ((continuous_sin.comp continuous_fst).smul (continuous_fst.comp continuous_snd)).add
      ((continuous_cos.comp continuous_fst).smul (continuous_snd.comp continuous_snd))
  · exact ((continuous_cos.comp continuous_fst).smul (continuous_fst.comp continuous_snd)).sub
      ((continuous_sin.comp continuous_fst).smul (continuous_snd.comp continuous_snd))

theorem continuous_pairRot_left (p : (Fin n → ℝ) × (Fin n → ℝ)) :
    Continuous fun θ : ℝ => pairRot θ p := by
  unfold pairRot
  exact ((continuous_sin.smul continuous_const).add (continuous_cos.smul continuous_const)).prodMk
    ((continuous_cos.smul continuous_const).sub (continuous_sin.smul continuous_const))

theorem continuous_pairRot_swap :
    Continuous fun q : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ => pairRot q.2 q.1 := by
  unfold pairRot
  refine Continuous.prodMk ?_ ?_
  · exact ((continuous_sin.comp continuous_snd).smul (continuous_fst.comp continuous_fst)).add
      ((continuous_cos.comp continuous_snd).smul (continuous_snd.comp continuous_fst))
  · exact ((continuous_cos.comp continuous_snd).smul (continuous_fst.comp continuous_fst)).sub
      ((continuous_sin.comp continuous_snd).smul (continuous_snd.comp continuous_fst))

theorem continuous_dirDeriv_pairRot {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    (p : (Fin n → ℝ) × (Fin n → ℝ)) : Continuous fun θ : ℝ => dirDeriv f (pairRot θ p) :=
  Continuous.comp (g := dirDeriv f) (f := fun θ : ℝ => pairRot θ p) (continuous_dirDeriv hf)
    (continuous_pairRot_left p)

/-- `f x − f y = ∫₀^{π/2} Df(sin θ x + cos θ y)(cos θ x − sin θ y) dθ`. -/
theorem sub_eq_integral_pairRot {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    (p : (Fin n → ℝ) × (Fin n → ℝ)) :
    f p.1 - f p.2 = ∫ θ in (0 : ℝ)..(π / 2), dirDeriv f (pairRot θ p) := by
  have hd : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hpath : ∀ θ : ℝ, HasDerivAt (fun t : ℝ => (pairRot t p).1) (pairRot θ p).2 θ := by
    intro θ
    have h1 := (hasDerivAt_sin θ).smul_const p.1
    have h2 := (hasDerivAt_cos θ).smul_const p.2
    have h3 := h1.add h2
    have e1 : (fun t : ℝ => (pairRot t p).1) = fun t => sin t • p.1 + cos t • p.2 := rfl
    have e2 : (pairRot θ p).2 = cos θ • p.1 + (-sin θ) • p.2 := by
      show cos θ • p.1 - sin θ • p.2 = _
      rw [neg_smul, sub_eq_add_neg]
    rw [e1, e2]
    exact h3
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (π / 2),
      HasDerivAt (fun t => f (pairRot t p).1) (dirDeriv f (pairRot θ p)) θ := by
    intro θ _
    exact (hd (pairRot θ p).1).hasFDerivAt.comp_hasDerivAt θ (hpath θ)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_dirDeriv_pairRot hf p).intervalIntegrable _ _)]
  have e3 : (pairRot (π / 2) p).1 = p.1 := by
    show sin (π / 2) • p.1 + cos (π / 2) • p.2 = p.1
    rw [sin_pi_div_two, cos_pi_div_two, one_smul, zero_smul, add_zero]
  have e4 : (pairRot 0 p).1 = p.2 := by
    show sin 0 • p.1 + cos 0 • p.2 = p.2
    rw [sin_zero, cos_zero, one_smul, zero_smul, zero_add]
  rw [e3, e4]

/-! ### Jensen in `θ` -/

/-- `exp(c ∫₀^{π/2} D) ≤ (2/π) ∫₀^{π/2} exp(c (π/2) D θ) dθ` for continuous `D`. -/
theorem exp_mul_integral_le {D : ℝ → ℝ} (hD : Continuous D) (c : ℝ) :
    exp (c * ∫ θ in (0 : ℝ)..(π / 2), D θ) ≤
      (2 / π) * ∫ θ in (0 : ℝ)..(π / 2), exp (c * (π / 2) * D θ) := by
  set M := c * ∫ θ in (0 : ℝ)..(π / 2), D θ with hM
  have hpt : ∀ θ, exp M * (1 - M) + exp M * (c * (π / 2)) * D θ ≤ exp (c * (π / 2) * D θ) := by
    intro θ
    have h := add_one_le_exp (c * (π / 2) * D θ - M)
    have he : exp (c * (π / 2) * D θ) = exp M * exp (c * (π / 2) * D θ - M) := by
      rw [← exp_add]; ring_nf
    rw [he]
    have hM0 := exp_pos M
    nlinarith
  have hpi : 0 ≤ π / 2 := by positivity
  have hint1 : IntervalIntegrable (fun θ => exp M * (1 - M) + exp M * (c * (π / 2)) * D θ)
      volume 0 (π / 2) := (continuous_const.add (continuous_const.mul hD)).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun θ => exp (c * (π / 2) * D θ)) volume 0 (π / 2) :=
    ((continuous_const.mul hD).rexp).intervalIntegrable _ _
  have hmono := intervalIntegral.integral_mono_on hpi hint1 hint2 fun θ _ => hpt θ
  have hcalc : ∫ θ in (0 : ℝ)..(π / 2), (exp M * (1 - M) + exp M * (c * (π / 2)) * D θ) =
      exp M * (π / 2) := by
    rw [intervalIntegral.integral_add (f := fun _ => exp M * (1 - M))
      (g := fun θ => exp M * (c * (π / 2)) * D θ) intervalIntegrable_const
      ((continuous_const.mul hD).intervalIntegrable _ _), intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, smul_eq_mul]
    rw [hM]
    ring
  rw [hcalc] at hmono
  have hπ : 0 < π := pi_pos
  calc exp M = (2 / π) * (exp M * (π / 2)) := by field_simp
    _ ≤ _ := by gcongr

/-! ### The decoupled exponential moment -/

theorem continuous_rotIntegrand {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (c : ℝ) :
    Continuous fun q : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ =>
      ENNReal.ofReal (exp (c * dirDeriv f (pairRot q.2 q.1))) := by
  have h1 : Continuous fun q : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ => dirDeriv f (pairRot q.2 q.1) :=
    Continuous.comp (g := dirDeriv f) (f := fun q : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ =>
      pairRot q.2 q.1) (continuous_dirDeriv hf) continuous_pairRot_swap
  exact ENNReal.continuous_ofReal.comp (Continuous.rexp (continuous_const.mul h1))

/-- `E exp(λ (f X − f Y)) ≤ exp(λ² π² L² / 8)` for independent standard Gaussian `X, Y`. -/
theorem lintegral_exp_sub_le {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) {L : ℝ}
    (h : GradBound f L) (l : ℝ) :
    ∫⁻ p, ENNReal.ofReal (exp (l * (f p.1 - f p.2))) ∂(stdGaussianPi n).prod (stdGaussianPi n) ≤
      ENNReal.ofReal (exp (l ^ 2 * π ^ 2 * L ^ 2 / 8)) := by
  set c := l * (π / 2)
  set S : Set ℝ := Set.Ioc 0 (π / 2)
  have hπ : 0 < π := pi_pos
  set F : ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ → ℝ≥0∞ := fun p θ =>
    ENNReal.ofReal (exp (c * dirDeriv f (pairRot θ p))) with hF
  -- pointwise Jensen
  have hpt : ∀ p, ENNReal.ofReal (exp (l * (f p.1 - f p.2))) ≤
      ENNReal.ofReal (2 / π) * ∫⁻ θ in S, F p θ := by
    intro p
    have hcont := continuous_dirDeriv_pairRot hf p
    have hJ := exp_mul_integral_le hcont l
    rw [← sub_eq_integral_pairRot hf p] at hJ
    have hcont2 : Continuous fun θ : ℝ => exp (c * dirDeriv f (pairRot θ p)) :=
      (continuous_const.mul hcont).rexp
    have hlin : ∫⁻ θ in S, F p θ =
        ENNReal.ofReal (∫ θ in (0 : ℝ)..(π / 2), exp (c * dirDeriv f (pairRot θ p))) := by
      rw [intervalIntegral.integral_of_le (by positivity), ofReal_integral_eq_lintegral_ofReal
        (hcont2.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        (Eventually.of_forall fun _ => (exp_pos _).le)]
    rw [hlin, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    simpa [c, mul_assoc] using hJ
  have hmeasF : Measurable (Function.uncurry F) := (continuous_rotIntegrand hf c).measurable
  -- inner integral after rotation
  have hrot : ∀ θ, ∫⁻ p, F p θ ∂((stdGaussianPi n).prod (stdGaussianPi n)) = ∫⁻ q, ENNReal.ofReal (exp (c * dirDeriv f q)) ∂((stdGaussianPi n).prod (stdGaussianPi n)) := by
    intro θ
    have hg : Measurable fun q => ENNReal.ofReal (exp (c * dirDeriv f q)) :=
      (ENNReal.continuous_ofReal.comp
        (continuous_const.mul (continuous_dirDeriv hf)).rexp).measurable
    exact (measurePreserving_pairRot θ).lintegral_comp hg
  have hK : ∫⁻ q, ENNReal.ofReal (exp (c * dirDeriv f q)) ∂((stdGaussianPi n).prod (stdGaussianPi n)) ≤
      ENNReal.ofReal (exp (c ^ 2 * L ^ 2 / 2)) := by
    rw [lintegral_prod (f := fun q => ENNReal.ofReal (exp (c * dirDeriv f q)))
      ((ENNReal.continuous_ofReal.comp
        (continuous_const.mul (continuous_dirDeriv hf)).rexp).measurable.aemeasurable)]
    calc ∫⁻ u, ∫⁻ w, ENNReal.ofReal (exp (c * dirDeriv f (u, w))) ∂stdGaussianPi n
          ∂stdGaussianPi n ≤ ∫⁻ _u, ENNReal.ofReal (exp (c ^ 2 * L ^ 2 / 2)) ∂stdGaussianPi n :=
          lintegral_mono fun u => lintegral_exp_fderiv_le h u c
      _ = _ := by simp
  calc ∫⁻ p, ENNReal.ofReal (exp (l * (f p.1 - f p.2))) ∂((stdGaussianPi n).prod (stdGaussianPi n))
      ≤ ∫⁻ p, ENNReal.ofReal (2 / π) * (∫⁻ θ in S, F p θ)
          ∂((stdGaussianPi n).prod (stdGaussianPi n)) := lintegral_mono hpt
    _ = ENNReal.ofReal (2 / π) * ∫⁻ p, (∫⁻ θ in S, F p θ)
          ∂((stdGaussianPi n).prod (stdGaussianPi n)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (2 / π) * ∫⁻ θ in S, ∫⁻ p, F p θ ∂((stdGaussianPi n).prod (stdGaussianPi n)) := by
        rw [lintegral_lintegral_swap hmeasF.aemeasurable]
    _ = ENNReal.ofReal (2 / π) *
        ((∫⁻ q, ENNReal.ofReal (exp (c * dirDeriv f q)) ∂((stdGaussianPi n).prod (stdGaussianPi n))) * ENNReal.ofReal (π / 2)) := by
        simp_rw [hrot]
        rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
    _ = ∫⁻ q, ENNReal.ofReal (exp (c * dirDeriv f q)) ∂((stdGaussianPi n).prod (stdGaussianPi n)) := by
        rw [mul_comm, mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        have : π / 2 * (2 / π) = 1 := by field_simp
        rw [this, ENNReal.ofReal_one, mul_one]
    _ ≤ ENNReal.ofReal (exp (c ^ 2 * L ^ 2 / 2)) := hK
    _ = ENNReal.ofReal (exp (l ^ 2 * π ^ 2 * L ^ 2 / 8)) := by
        congr 2; simp only [c]; ring

/-! ### Integrability of `f` -/

theorem sqrt_sum_sq_le (v : Fin n → ℝ) : Real.sqrt (∑ i, v i ^ 2) ≤ Real.sqrt n * ‖v‖ := by
  have h : ∑ i, v i ^ 2 ≤ n * ‖v‖ ^ 2 := by
    calc ∑ i, v i ^ 2 ≤ ∑ _i : Fin n, ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ => by
          have := norm_le_pi_norm v i
          rw [Real.norm_eq_abs] at this
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) this 2
      _ = n * ‖v‖ ^ 2 := by simp
  calc Real.sqrt (∑ i, v i ^ 2) ≤ Real.sqrt (n * ‖v‖ ^ 2) := Real.sqrt_le_sqrt h
    _ = Real.sqrt n * ‖v‖ := by
        rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (norm_nonneg v)]

theorem norm_fderiv_le {f : (Fin n → ℝ) → ℝ} {L : ℝ} (hL : 0 ≤ L) (h : GradBound f L)
    (x : Fin n → ℝ) : ‖fderiv ℝ f x‖ ≤ L * Real.sqrt n := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [Real.norm_eq_abs]
  calc |fderiv ℝ f x v| ≤ L * Real.sqrt (∑ i, v i ^ 2) := h x v
    _ ≤ L * (Real.sqrt n * ‖v‖) := by gcongr; exact sqrt_sum_sq_le v
    _ = L * Real.sqrt n * ‖v‖ := by ring

/-- `f` is integrable under `γₙ`. -/
theorem integrable_of_gradBound {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) {L : ℝ}
    (hL : 0 ≤ L) (h : GradBound f L) : Integrable f (stdGaussianPi n) := by
  have hd : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hbound : ∀ y, ‖f y‖ ≤ ‖f 0‖ + L * Real.sqrt n * ∑ i, |y i| := by
    intro y
    have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (s := Set.univ) (x := 0) (y := y)
      (fun x _ => hd x) (fun x _ => norm_fderiv_le hL h x) convex_univ trivial trivial
    rw [sub_zero] at hmv
    have hy : ‖y‖ ≤ ∑ i, |y i| := by
      refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)).mpr
        fun i => ?_
      rw [Real.norm_eq_abs]
      exact Finset.single_le_sum (f := fun i => |y i|) (fun i _ => abs_nonneg _)
        (Finset.mem_univ i)
    calc ‖f y‖ ≤ ‖f 0‖ + ‖f y - f 0‖ := by
          have := norm_sub_norm_le (f y) (f 0); linarith
      _ ≤ ‖f 0‖ + L * Real.sqrt n * ‖y‖ := by linarith
      _ ≤ ‖f 0‖ + L * Real.sqrt n * ∑ i, |y i| := by gcongr
  have hcoord : ∀ i : Fin n, Integrable (fun y : Fin n → ℝ => |y i|) (stdGaussianPi n) :=
    fun i => integrable_comp_eval (μ := fun _ : Fin n => gaussianReal 0 1)
      (integrable_id_gaussianReal_std).abs
  have hint : Integrable (fun y : Fin n → ℝ => ‖f 0‖ + L * Real.sqrt n * ∑ i, |y i|)
      (stdGaussianPi n) :=
    (integrable_const _).add ((integrable_finsetSum Finset.univ fun i _ => hcoord i).const_mul _)
  exact hint.mono' hf.continuous.aestronglyMeasurable (Eventually.of_forall hbound)

/-! ### Removing the independent copy (Jensen in `Y`) -/

theorem ofReal_exp_neg_mean_le {f : (Fin n → ℝ) → ℝ} (hfi : Integrable f (stdGaussianPi n))
    (hfc : Continuous f) (l : ℝ) :
    ENNReal.ofReal (exp (-(l * ∫ y, f y ∂stdGaussianPi n))) ≤
      ∫⁻ y, ENNReal.ofReal (exp (-(l * f y))) ∂stdGaussianPi n := by
  set m := ∫ y, f y ∂stdGaussianPi n
  have hmeas : AEStronglyMeasurable (fun y => exp (-(l * f y))) (stdGaussianPi n) :=
    (continuous_const.mul hfc).neg.rexp.aestronglyMeasurable
  by_cases hI : Integrable (fun y => exp (-(l * f y))) (stdGaussianPi n)
  · rw [← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _ => (exp_pos _).le)]
    apply ENNReal.ofReal_le_ofReal
    have hg : Integrable (fun y => exp (-(l * m)) * (1 + (-(l * f y) + l * m)))
        (stdGaussianPi n) :=
      (((integrable_const 1).add ((hfi.const_mul l).neg.add (integrable_const _)))).const_mul _
    have hgi : ∫ y, exp (-(l * m)) * (1 + (-(l * f y) + l * m)) ∂stdGaussianPi n =
        exp (-(l * m)) := by
      rw [integral_const_mul, integral_add (f := fun _ => (1 : ℝ))
        (g := fun y => -(l * f y) + l * m) (integrable_const 1)
        ((hfi.const_mul l).neg.add (integrable_const _)),
        integral_add (f := fun y => -(l * f y)) (g := fun _ => l * m)
        (hfi.const_mul l).neg (integrable_const _), integral_neg, integral_const_mul]
      simp [m]
    rw [← hgi]
    refine integral_mono hg hI fun y => ?_
    have h := add_one_le_exp (-(l * f y) + l * m)
    have he : exp (-(l * f y)) = exp (-(l * m)) * exp (-(l * f y) + l * m) := by
      rw [← exp_add]; ring_nf
    rw [he]
    have := exp_pos (-(l * m))
    nlinarith
  · have : ∫⁻ y, ENNReal.ofReal (exp (-(l * f y))) ∂stdGaussianPi n = ∞ := by
      by_contra hne
      exact hI ((lintegral_ofReal_ne_top_iff_integrable hmeas
        (Eventually.of_forall fun _ => (exp_pos _).le)).mp hne)
    rw [this]; exact le_top

/-- `E exp(λ (f − E f)) ≤ exp(λ² π² L² / 8)`. -/
theorem lintegral_exp_centered_le {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) {L : ℝ}
    (hL : 0 ≤ L) (h : GradBound f L) (l : ℝ) :
    ∫⁻ x, ENNReal.ofReal (exp (l * (f x - ∫ y, f y ∂stdGaussianPi n))) ∂stdGaussianPi n ≤
      ENNReal.ofReal (exp (l ^ 2 * π ^ 2 * L ^ 2 / 8)) := by
  set m := ∫ y, f y ∂stdGaussianPi n
  have hfc := hf.continuous
  have hA : Measurable fun x => ENNReal.ofReal (exp (l * f x)) :=
    (ENNReal.continuous_ofReal.comp (continuous_const.mul hfc).rexp).measurable
  have hB : Measurable fun y => ENNReal.ofReal (exp (-(l * f y))) :=
    (ENNReal.continuous_ofReal.comp (continuous_const.mul hfc).neg.rexp).measurable
  have hsplit : ∀ x, ENNReal.ofReal (exp (l * (f x - m))) =
      ENNReal.ofReal (exp (l * f x)) * ENNReal.ofReal (exp (-(l * m))) := by
    intro x
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]; ring_nf
  have hsplit2 : ∀ p : (Fin n → ℝ) × (Fin n → ℝ), ENNReal.ofReal (exp (l * (f p.1 - f p.2))) =
      ENNReal.ofReal (exp (l * f p.1)) * ENNReal.ofReal (exp (-(l * f p.2))) := by
    intro p
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]; ring_nf
  calc ∫⁻ x, ENNReal.ofReal (exp (l * (f x - m))) ∂stdGaussianPi n
      = (∫⁻ x, ENNReal.ofReal (exp (l * f x)) ∂stdGaussianPi n) *
          ENNReal.ofReal (exp (-(l * m))) := by
        simp_rw [hsplit]; exact lintegral_mul_const _ hA
    _ ≤ (∫⁻ x, ENNReal.ofReal (exp (l * f x)) ∂stdGaussianPi n) *
          ∫⁻ y, ENNReal.ofReal (exp (-(l * f y))) ∂stdGaussianPi n := by
        gcongr
        exact ofReal_exp_neg_mean_le (integrable_of_gradBound hf hL h) hfc l
    _ = ∫⁻ p, ENNReal.ofReal (exp (l * (f p.1 - f p.2)))
          ∂(stdGaussianPi n).prod (stdGaussianPi n) := by
        simp_rw [hsplit2]
        exact (lintegral_prod_mul hA.aemeasurable hB.aemeasurable).symm
    _ ≤ _ := lintegral_exp_sub_le hf h l

/-! ### Tail bounds -/

/-- One-sided tail: `γₙ {t ≤ f − E f} ≤ exp(−2 t² / (π² L²))`. -/
theorem gaussian_concentration_upper {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) {L : ℝ}
    (hL : 0 < L) (h : GradBound f L) {t : ℝ} (ht : 0 ≤ t) :
    stdGaussianPi n {x | t ≤ f x - ∫ y, f y ∂stdGaussianPi n} ≤
      ENNReal.ofReal (exp (-(2 * t ^ 2 / (π ^ 2 * L ^ 2)))) := by
  set m := ∫ y, f y ∂stdGaussianPi n
  have hπ : 0 < π := pi_pos
  set l := 4 * t / (π ^ 2 * L ^ 2) with hl
  have hl0 : 0 ≤ l := by positivity
  set g : (Fin n → ℝ) → ℝ≥0∞ := fun x => ENNReal.ofReal (exp (l * (f x - m)))
  have hg : AEMeasurable g (stdGaussianPi n) :=
    (ENNReal.continuous_ofReal.comp
      (continuous_const.mul (hf.continuous.sub continuous_const)).rexp).measurable.aemeasurable
  have hsub : {x | t ≤ f x - m} ⊆ {x | ENNReal.ofReal (exp (l * t)) ≤ g x} := by
    intro x hx
    exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx hl0))
  have hmk := mul_meas_ge_le_lintegral₀ hg (ENNReal.ofReal (exp (l * t)))
  have hmom := lintegral_exp_centered_le hf hL.le h l
  have h1 : ENNReal.ofReal (exp (-(l * t))) * ENNReal.ofReal (exp (l * t)) = 1 := by
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, neg_add_cancel, exp_zero,
      ENNReal.ofReal_one]
  calc stdGaussianPi n {x | t ≤ f x - m}
      ≤ stdGaussianPi n {x | ENNReal.ofReal (exp (l * t)) ≤ g x} := measure_mono hsub
    _ = ENNReal.ofReal (exp (-(l * t))) *
        (ENNReal.ofReal (exp (l * t)) * stdGaussianPi n {x | ENNReal.ofReal (exp (l * t)) ≤ g x}) := by
        rw [← mul_assoc, h1, one_mul]
    _ ≤ ENNReal.ofReal (exp (-(l * t))) * ENNReal.ofReal (exp (l ^ 2 * π ^ 2 * L ^ 2 / 8)) := by
        gcongr; exact hmk.trans hmom
    _ = ENNReal.ofReal (exp (-(2 * t ^ 2 / (π ^ 2 * L ^ 2)))) := by
        rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
        congr 2
        rw [hl]
        field_simp
        ring

theorem gradBound_neg {f : (Fin n → ℝ) → ℝ} {L : ℝ} (h : GradBound f L) :
    GradBound (fun x => -f x) L := by
  intro x v
  rw [fderiv_fun_neg, neg_apply, abs_neg]
  exact h x v

/-- **Gaussian concentration** (Maurey–Pisier, constant `2/π²`): for `f ∈ C¹` with
`‖∇f‖₂ ≤ L`, `L > 0`, `t ≥ 0`: `γₙ {|f − E f| ≥ t} ≤ 2 exp(−2 t² / (π² L²))`. -/
theorem gaussian_concentration {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) {L : ℝ}
    (hL : 0 < L) (h : GradBound f L) {t : ℝ} (ht : 0 ≤ t) :
    stdGaussianPi n {x | t ≤ |f x - ∫ y, f y ∂stdGaussianPi n|} ≤
      ENNReal.ofReal (2 * exp (-(2 * t ^ 2 / (π ^ 2 * L ^ 2)))) := by
  set m := ∫ y, f y ∂stdGaussianPi n
  have hup := gaussian_concentration_upper hf hL h ht
  have hlo := gaussian_concentration_upper (f := fun x => -f x) hf.neg hL (gradBound_neg h) ht
  have hm : ∫ y, -f y ∂stdGaussianPi n = -m := integral_neg _
  rw [hm] at hlo
  have hsub : {x | t ≤ |f x - m|} ⊆ {x | t ≤ f x - m} ∪ {x | t ≤ -f x - -m} := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    rcases le_abs'.mp hx with h1 | h1
    · right; simp only [Set.mem_ofPred_eq]; linarith
    · left; exact h1
  calc stdGaussianPi n {x | t ≤ |f x - m|}
      ≤ stdGaussianPi n ({x | t ≤ f x - m} ∪ {x | t ≤ -f x - -m}) := measure_mono hsub
    _ ≤ stdGaussianPi n {x | t ≤ f x - m} + stdGaussianPi n {x | t ≤ -f x - -m} :=
        measure_union_le _ _
    _ ≤ ENNReal.ofReal (exp (-(2 * t ^ 2 / (π ^ 2 * L ^ 2)))) +
        ENNReal.ofReal (exp (-(2 * t ^ 2 / (π ^ 2 * L ^ 2)))) := add_le_add hup hlo
    _ = ENNReal.ofReal (2 * exp (-(2 * t ^ 2 / (π ^ 2 * L ^ 2)))) := by
        rw [← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le]
        congr 1
        ring

end EllipsoidFitting.TighterWindow.Concentration
