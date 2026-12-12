import Mathlib
import tighter.gaussian_concentration

/-!
# A Gaussian Poincaré inequality (rotation method, constant `π²/8`)

For `f ∈ C¹` with bounded Euclidean gradient (`GradBound f L`):

`Var_{γₙ} f ≤ (π²/8) ∫ ‖∇f‖₂² dγₙ`   (`gaussian_poincare_pi_sq_div_eight`).

The proof uses the Maurey–Pisier interpolation `f X − f Y = ∫₀^{π/2} Df(X_θ) X'_θ dθ`, then
Cauchy–Schwarz in `θ`, Tonelli, rotation invariance and `E (Df(u) w)² = ‖∇f(u)‖₂²`. This is
weaker than the sharp Gaussian Poincaré inequality (constant `1`) by the factor `π²/8 ≈ 1.234`.
-/

open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal

namespace EllipsoidFitting.TighterWindow.Concentration

open EllipsoidFitting.TighterWindow

variable {n : ℕ}

/-! ### Second moments of the standard Gaussian -/

theorem integral_sq_gaussianReal_std : ∫ x, x ^ 2 ∂gaussianReal 0 1 = 1 := by
  have h := variance_eq_integral (X := id) (μ := gaussianReal 0 1) measurable_id.aemeasurable
  rw [variance_id_gaussianReal] at h
  simp only [id, integral_id_gaussianReal, sub_zero] at h
  exact_mod_cast h.symm

theorem memLp_coord (i : Fin n) : MemLp (fun w : Fin n → ℝ => w i) 2 (stdGaussianPi n) :=
  (memLp_id_gaussianReal (μ := 0) (v := 1) 2).comp_measurePreserving
    (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i)

theorem integrable_coord_mul (i j : Fin n) :
    Integrable (fun w : Fin n → ℝ => w i * w j) (stdGaussianPi n) :=
  (memLp_coord i).integrable_mul (memLp_coord j)

theorem integral_coord_mul (i j : Fin n) :
    ∫ w, w i * w j ∂stdGaussianPi n = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij
    simp only [ite_true]
    have := integral_comp_eval (μ := fun _ : Fin n => gaussianReal 0 1) (i := i)
      (f := fun x : ℝ => x ^ 2) (by fun_prop)
    unfold stdGaussianPi
    simp_rw [← sq]
    rw [this, integral_sq_gaussianReal_std]
  · simp only [hij, ite_false]
    have hind := (iIndepFun_pi (μ := fun _ : Fin n => gaussianReal 0 1)
      (X := fun _ (x : ℝ) => x) (fun _ => measurable_id.aemeasurable)).indepFun hij
    have h := hind.integral_mul_eq_mul_integral (measurable_pi_apply i).aestronglyMeasurable
      (measurable_pi_apply j).aestronglyMeasurable
    have h0 : ∫ w : Fin n → ℝ, w i ∂Measure.pi (fun _ : Fin n => gaussianReal 0 1) = 0 := by
      rw [integral_comp_eval (μ := fun _ : Fin n => gaussianReal 0 1) (i := i)
        (f := fun x : ℝ => x) (by fun_prop), integral_id_gaussianReal]
    unfold stdGaussianPi
    simpa [h0] using h

/-- `E (∑ aᵢ wᵢ)² = ∑ aᵢ²`. -/
theorem integral_sq_linear (a : Fin n → ℝ) :
    ∫ w, (∑ i, a i * w i) ^ 2 ∂stdGaussianPi n = ∑ i, a i ^ 2 := by
  have hexp : ∀ w : Fin n → ℝ, (∑ i, a i * w i) ^ 2 =
      ∑ i, ∑ j, (a i * a j) * (w i * w j) := by
    intro w
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hexp]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (integrable_coord_mul i j).const_mul _]
  have hin : ∀ i, ∫ w, ∑ j, a i * a j * (w i * w j) ∂stdGaussianPi n = a i ^ 2 := by
    intro i
    rw [integral_finsetSum _ fun j _ => (integrable_coord_mul i j).const_mul _]
    simp_rw [integral_const_mul, integral_coord_mul]
    simp [sq]
  exact Finset.sum_congr rfl fun i _ => hin i

theorem integrable_sq_linear (a : Fin n → ℝ) :
    Integrable (fun w : Fin n → ℝ => (∑ i, a i * w i) ^ 2) (stdGaussianPi n) := by
  have hexp : (fun w : Fin n → ℝ => (∑ i, a i * w i) ^ 2) =
      fun w => ∑ i, ∑ j, (a i * a j) * (w i * w j) := by
    funext w
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hexp]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (integrable_coord_mul i j).const_mul _

/-- `∫⁻ ofReal((Df(u) w)²) dγ(w) = ofReal(‖∇f(u)‖₂²)`. -/
theorem lintegral_sq_fderiv (f : (Fin n → ℝ) → ℝ) (u : Fin n → ℝ) :
    ∫⁻ w, ENNReal.ofReal (fderiv ℝ f u w ^ 2) ∂stdGaussianPi n =
      ENNReal.ofReal (∑ i, gradVec f u i ^ 2) := by
  have heq : ∀ w : Fin n → ℝ, fderiv ℝ f u w = ∑ i, gradVec f u i * w i := by
    intro w; rw [fderiv_apply_eq_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [heq]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_sq_linear _)
    (Eventually.of_forall fun _ => sq_nonneg _), integral_sq_linear]

/-! ### Cauchy–Schwarz in `θ` -/

theorem sq_integral_le {D : ℝ → ℝ} (hD : Continuous D) :
    (∫ θ in (0 : ℝ)..(π / 2), D θ) ^ 2 ≤ (π / 2) * ∫ θ in (0 : ℝ)..(π / 2), D θ ^ 2 := by
  set A := ∫ θ in (0 : ℝ)..(π / 2), D θ with hA
  have hπ : 0 < π := pi_pos
  set k := A / (π / 2)
  have hpt : ∀ θ, 2 * k * D θ - k ^ 2 ≤ D θ ^ 2 := fun θ => by nlinarith [sq_nonneg (D θ - k)]
  have hint1 : IntervalIntegrable (fun θ => 2 * k * D θ - k ^ 2) volume 0 (π / 2) :=
    ((continuous_const.mul hD).sub continuous_const).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun θ => D θ ^ 2) volume 0 (π / 2) :=
    (hD.pow 2).intervalIntegrable _ _
  have hmono := intervalIntegral.integral_mono_on (by positivity) hint1 hint2 fun θ _ => hpt θ
  rw [intervalIntegral.integral_sub (f := fun θ => 2 * k * D θ) (g := fun _ => k ^ 2)
    ((continuous_const.mul hD).intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
    ← hA] at hmono
  have hk : A = k * (π / 2) := by simp only [k]; field_simp
  have : (π / 2) * (2 * k * A - (π / 2 - 0) * k ^ 2) = A ^ 2 := by rw [hk]; ring
  nlinarith

/-- `(f x − f y)² ≤ (π/2) ∫₀^{π/2} (Df(X_θ) X'_θ)² dθ`. -/
theorem sq_sub_le_integral {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    (p : (Fin n → ℝ) × (Fin n → ℝ)) :
    (f p.1 - f p.2) ^ 2 ≤ (π / 2) * ∫ θ in (0 : ℝ)..(π / 2), dirDeriv f (pairRot θ p) ^ 2 := by
  rw [sub_eq_integral_pairRot hf p]
  exact sq_integral_le (continuous_dirDeriv_pairRot hf p)

/-! ### The decoupled variance bound -/

theorem continuous_gradNormSq {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous fun u => ∑ i, gradVec f u i ^ 2 := by
  refine continuous_finsetSum _ fun i _ => ?_
  exact ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).pow 2

theorem lintegral_sq_sub_le {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) :
    ∫⁻ p, ENNReal.ofReal ((f p.1 - f p.2) ^ 2) ∂(stdGaussianPi n).prod (stdGaussianPi n) ≤
      ENNReal.ofReal (π ^ 2 / 4) *
        ∫⁻ u, ENNReal.ofReal (∑ i, gradVec f u i ^ 2) ∂stdGaussianPi n := by
  set S : Set ℝ := Set.Ioc 0 (π / 2)
  have hπ : 0 < π := pi_pos
  set F : ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ → ℝ≥0∞ := fun p θ =>
    ENNReal.ofReal (dirDeriv f (pairRot θ p) ^ 2) with hF
  have hpt : ∀ p, ENNReal.ofReal ((f p.1 - f p.2) ^ 2) ≤
      ENNReal.ofReal (π / 2) * ∫⁻ θ in S, F p θ := by
    intro p
    have hcont := continuous_dirDeriv_pairRot hf p
    have hc2 : Continuous fun θ => dirDeriv f (pairRot θ p) ^ 2 := hcont.pow 2
    have hlin : ∫⁻ θ in S, F p θ =
        ENNReal.ofReal (∫ θ in (0 : ℝ)..(π / 2), dirDeriv f (pairRot θ p) ^ 2) := by
      rw [intervalIntegral.integral_of_le (by positivity), ofReal_integral_eq_lintegral_ofReal
        (f := fun θ => dirDeriv f (pairRot θ p) ^ 2)
        (hc2.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        (Eventually.of_forall fun _ => sq_nonneg _)]
    rw [hlin, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (sq_sub_le_integral hf p)
  have hcF : Continuous (Function.uncurry F) := by
    have h1 : Continuous fun q : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ =>
        dirDeriv f (pairRot q.2 q.1) :=
      Continuous.comp (g := dirDeriv f) (f := fun q : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ =>
        pairRot q.2 q.1) (continuous_dirDeriv hf) continuous_pairRot_swap
    exact ENNReal.continuous_ofReal.comp (h1.pow 2)
  have hg : Measurable fun q => ENNReal.ofReal (dirDeriv f q ^ 2) :=
    (ENNReal.continuous_ofReal.comp ((continuous_dirDeriv hf).pow 2)).measurable
  have hrot : ∀ θ, ∫⁻ p, F p θ ∂((stdGaussianPi n).prod (stdGaussianPi n)) =
      ∫⁻ q, ENNReal.ofReal (dirDeriv f q ^ 2) ∂((stdGaussianPi n).prod (stdGaussianPi n)) :=
    fun θ => (measurePreserving_pairRot θ).lintegral_comp hg
  have hK : ∫⁻ q, ENNReal.ofReal (dirDeriv f q ^ 2) ∂((stdGaussianPi n).prod (stdGaussianPi n)) =
      ∫⁻ u, ENNReal.ofReal (∑ i, gradVec f u i ^ 2) ∂stdGaussianPi n := by
    rw [lintegral_prod (f := fun q => ENNReal.ofReal (dirDeriv f q ^ 2)) hg.aemeasurable]
    exact lintegral_congr fun u => lintegral_sq_fderiv f u
  calc ∫⁻ p, ENNReal.ofReal ((f p.1 - f p.2) ^ 2) ∂((stdGaussianPi n).prod (stdGaussianPi n))
      ≤ ∫⁻ p, ENNReal.ofReal (π / 2) * (∫⁻ θ in S, F p θ)
          ∂((stdGaussianPi n).prod (stdGaussianPi n)) := lintegral_mono hpt
    _ = ENNReal.ofReal (π / 2) * ∫⁻ p, (∫⁻ θ in S, F p θ)
          ∂((stdGaussianPi n).prod (stdGaussianPi n)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (π / 2) *
        ∫⁻ θ in S, ∫⁻ p, F p θ ∂((stdGaussianPi n).prod (stdGaussianPi n)) := by
        rw [lintegral_lintegral_swap hcF.measurable.aemeasurable]
    _ = ENNReal.ofReal (π / 2) * ((∫⁻ u, ENNReal.ofReal (∑ i, gradVec f u i ^ 2)
          ∂stdGaussianPi n) * ENNReal.ofReal (π / 2)) := by
        simp_rw [hrot, hK]
        rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
    _ = ENNReal.ofReal (π ^ 2 / 4) *
        ∫⁻ u, ENNReal.ofReal (∑ i, gradVec f u i ^ 2) ∂stdGaussianPi n := by
        rw [mul_comm _ (ENNReal.ofReal (π / 2)), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        ring

/-! ### Square integrability and the variance identity -/

theorem memLp_two_of_gradBound {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) {L : ℝ}
    (hL : 0 ≤ L) (h : GradBound f L) : MemLp f 2 (stdGaussianPi n) := by
  have hd : Differentiable ℝ f := hf.differentiable one_ne_zero
  obtain ⟨C, hCdef⟩ : ∃ C, C = L * Real.sqrt n := ⟨_, rfl⟩
  have hC : 0 ≤ C := by rw [hCdef]; positivity
  have hbound : ∀ y, ‖f y‖ ≤ ‖f 0‖ + C * ∑ i, |y i| := by
    intro y
    have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (s := Set.univ) (x := 0) (y := y)
      (fun x _ => hd x) (fun x _ => hCdef ▸ norm_fderiv_le hL h x) convex_univ trivial trivial
    rw [sub_zero] at hmv
    have hy : ‖y‖ ≤ ∑ i, |y i| := by
      refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)).mpr
        fun i => ?_
      rw [Real.norm_eq_abs]
      exact Finset.single_le_sum (f := fun i => |y i|) (fun i _ => abs_nonneg _)
        (Finset.mem_univ i)
    calc ‖f y‖ ≤ ‖f 0‖ + ‖f y - f 0‖ := by
          have := norm_sub_norm_le (f y) (f 0); linarith
      _ ≤ ‖f 0‖ + C * ‖y‖ := by linarith
      _ ≤ ‖f 0‖ + C * ∑ i, |y i| := by gcongr
  have h1 : MemLp (fun y : Fin n → ℝ => ∑ i, |y i|) 2 (stdGaussianPi n) :=
    memLp_finsetSum _ fun i _ => (memLp_coord i).abs
  have hg : MemLp (fun y : Fin n → ℝ => ‖f 0‖ + C * ∑ i, |y i|) 2 (stdGaussianPi n) :=
    (memLp_const (‖f 0‖)).add (h1.const_mul C)
  refine hg.of_le hf.continuous.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  have h0 : 0 ≤ ‖f 0‖ + C * ∑ i, |y i| :=
    add_nonneg (norm_nonneg _) (mul_nonneg hC (Finset.sum_nonneg fun i _ => abs_nonneg _))
  rw [Real.norm_of_nonneg h0]
  exact hbound y

/-- `∫∫ (f x − f y)² = 2 Var f` for `f ∈ L²`. -/
theorem integral_sq_sub_eq {f : (Fin n → ℝ) → ℝ} (hf2 : MemLp f 2 (stdGaussianPi n)) :
    ∫ p, (f p.1 - f p.2) ^ 2 ∂(stdGaussianPi n).prod (stdGaussianPi n) =
      2 * ∫ x, (f x - ∫ y, f y ∂stdGaussianPi n) ^ 2 ∂stdGaussianPi n := by
  set μ := stdGaussianPi n
  set m := ∫ y, f y ∂μ
  have hf1 : Integrable f μ := hf2.integrable one_le_two
  have hsq : Integrable (fun x => f x ^ 2) μ := hf2.integrable_sq
  have hexp : ∀ p : (Fin n → ℝ) × (Fin n → ℝ),
      (f p.1 - f p.2) ^ 2 = f p.1 ^ 2 + f p.2 ^ 2 - 2 * (f p.1 * f p.2) := fun p => by ring
  simp_rw [hexp]
  have i1 : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => f p.1 ^ 2) (μ.prod μ) :=
    hsq.comp_fst μ
  have i2 : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => f p.2 ^ 2) (μ.prod μ) :=
    hsq.comp_snd μ
  have i3 : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => f p.1 * f p.2) (μ.prod μ) :=
    hf1.mul_prod hf1
  rw [integral_sub (f := fun p : (Fin n → ℝ) × (Fin n → ℝ) => f p.1 ^ 2 + f p.2 ^ 2)
    (g := fun p => 2 * (f p.1 * f p.2)) (i1.add i2) (i3.const_mul 2),
    integral_add (f := fun p : (Fin n → ℝ) × (Fin n → ℝ) => f p.1 ^ 2)
    (g := fun p => f p.2 ^ 2) i1 i2, integral_const_mul,
    integral_fun_fst (f := fun x => f x ^ 2), integral_fun_snd (f := fun x => f x ^ 2),
    integral_prod_mul (f := f) (g := f)]
  simp only [probReal_univ, one_smul]
  have hexp2 : ∀ x, (f x - m) ^ 2 = f x ^ 2 - 2 * m * f x + m ^ 2 := fun x => by ring
  simp_rw [hexp2]
  rw [integral_add (f := fun x => f x ^ 2 - 2 * m * f x) (g := fun _ => m ^ 2)
    (hsq.sub (hf1.const_mul _)) (integrable_const _),
    integral_sub (f := fun x => f x ^ 2) (g := fun x => 2 * m * f x) hsq (hf1.const_mul _),
    integral_const_mul, integral_const]
  simp [m]
  ring

/-- **Gaussian Poincaré inequality, rotation constant.** For `f ∈ C¹` with `‖∇f‖₂ ≤ L`:
`Var_{γₙ} f ≤ (π²/8) E ‖∇f‖₂²`. -/
theorem gaussian_poincare_pi_sq_div_eight {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) {L : ℝ}
    (hL : 0 ≤ L) (h : GradBound f L) :
    ∫ x, (f x - ∫ y, f y ∂stdGaussianPi n) ^ 2 ∂stdGaussianPi n ≤
      (π ^ 2 / 8) * ∫ u, ∑ i, gradVec f u i ^ 2 ∂stdGaussianPi n := by
  have hf2 := memLp_two_of_gradBound hf hL h
  have hfc := hf.continuous
  have hπ : 0 < π := pi_pos
  -- integrability of the two sides
  have hG : Integrable (fun u => ∑ i, gradVec f u i ^ 2) (stdGaussianPi n) := by
    refine (integrable_const (L ^ 2)).mono' (continuous_gradNormSq hf).aestronglyMeasurable
      (Eventually.of_forall fun u => ?_)
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact sum_sq_gradVec_le h u
  have hP : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => (f p.1 - f p.2) ^ 2)
      ((stdGaussianPi n).prod (stdGaussianPi n)) := by
    have hsq : Integrable (fun x => f x ^ 2) (stdGaussianPi n) := hf2.integrable_sq
    have hf1 : Integrable f (stdGaussianPi n) := hf2.integrable one_le_two
    have : (fun p : (Fin n → ℝ) × (Fin n → ℝ) => (f p.1 - f p.2) ^ 2) =
        fun p => f p.1 ^ 2 + f p.2 ^ 2 - 2 * (f p.1 * f p.2) := by funext p; ring
    rw [this]
    exact ((hsq.comp_fst _).add (hsq.comp_snd _)).sub ((hf1.mul_prod hf1).const_mul 2)
  have hmain := lintegral_sq_sub_le hf (n := n)
  rw [← ofReal_integral_eq_lintegral_ofReal hP (Eventually.of_forall fun _ => sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hG
      (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
    ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
      (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)),
    integral_sq_sub_eq hf2] at hmain
  linarith

end EllipsoidFitting.TighterWindow.Concentration
