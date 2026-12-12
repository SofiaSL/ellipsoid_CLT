import tighter.gordon_kahane
import tighter.gaussian_concentration_lipschitz

/-!
# Sharp Gaussian concentration (Tsirelson–Ibragimov–Sudakov, one-sided)

* `cov_identity`: the Gaussian covariance identity
  `E f g - E f E g = ∫_0^{π/2} cos θ E⟨∇f(X), ∇g(sin θ X + cos θ Y)⟩ dθ`
  for bounded `C¹` functions with bounded continuous partial derivatives.
* `herbst`, `mgf_le_of_bounded`: for bounded `C¹` `f` with `‖∇f‖₂ ≤ L`,
  `E exp(λ(f - E f)) ≤ exp(λ² L² / 2)` (`λ ≥ 0`).
* `tis_upper_bounded`, `tis_upper`: `P(f - E f ≥ t) ≤ exp(-t² / (2 L²))`, first for bounded `C¹`
  functions, then for Euclidean-Lipschitz functions (`Concentration.EuclidLip`).
-/

namespace EllipsoidFitting.TighterWindow

open MeasureTheory ProbabilityTheory Real Filter Topology
open Concentration (pairRot measurePreserving_pairRot)

variable {n : ℕ}

lemma sin_add_cos_pairRot (θ : ℝ) (p : (Fin n → ℝ) × (Fin n → ℝ)) :
    sin θ • (pairRot θ p).1 + cos θ • (pairRot θ p).2 = p.1 := by
  ext i
  simp only [pairRot, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  linear_combination (p.1 i) * sin_sq_add_cos_sq θ

lemma integral_pairRot (θ : ℝ) {Φ : (Fin n → ℝ) × (Fin n → ℝ) → ℝ} (hΦ : Continuous Φ) :
    ∫ p, Φ (pairRot θ p) ∂gaussPair n n = ∫ q, Φ q ∂gaussPair n n := by
  have h := measurePreserving_pairRot (n := n) θ
  rw [← integral_map h.measurable.aemeasurable (by rw [h.map_eq]; exact hΦ.aestronglyMeasurable),
    h.map_eq]

lemma abs_sum_coeff_le {D w : Fin n → ℝ} {K : ℝ} (hD : ∀ c, |D c| ≤ K) :
    |∑ c, D c * w c| ≤ ∑ c, K * |w c| :=
  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hD c) (abs_nonneg _))

section Cov

variable {f g : (Fin n → ℝ) → ℝ} {Df Dg : Fin n → (Fin n → ℝ) → ℝ}

/-- **Gaussian covariance identity.** -/
theorem cov_identity
    (hf : ∀ x, HasFDerivAt f (∑ c, Df c x • (ContinuousLinearMap.proj c : (Fin n → ℝ) →L[ℝ] ℝ)) x)
    (hg : ∀ x, HasFDerivAt g (∑ c, Dg c x • (ContinuousLinearMap.proj c : (Fin n → ℝ) →L[ℝ] ℝ)) x)
    (hDfc : ∀ c, Continuous (Df c)) (hDgc : ∀ c, Continuous (Dg c)) {K R : ℝ} (hK : 0 ≤ K)
    (hR : 0 ≤ R) (hDfb : ∀ c x, |Df c x| ≤ K) (hDgb : ∀ c x, |Dg c x| ≤ K)
    (hfb : ∀ x, |f x| ≤ R) (hgb : ∀ x, |g x| ≤ R) :
    ∫ x, f x * g x ∂stdGaussianPi n - (∫ x, f x ∂stdGaussianPi n) * ∫ x, g x ∂stdGaussianPi n =
      ∫ θ in Set.Ioc 0 (π / 2), cos θ *
        ∫ p, ∑ c, Df c p.1 * Dg c (sin θ • p.1 + cos θ • p.2) ∂gaussPair n n := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun x => (hg x).continuousAt
  -- endpoints
  have e1 : ∫ x, f x * g x ∂stdGaussianPi n =
      ∫ p, f p.1 * g (sin (π / 2) • p.1 + cos (π / 2) • p.2) ∂gaussPair n n := by
    simp only [sin_pi_div_two, cos_pi_div_two, one_smul, zero_smul, add_zero]
    have := integral_prod_mul (μ := stdGaussianPi n) (ν := stdGaussianPi n)
      (fun x => f x * g x) (fun _ => (1 : ℝ))
    simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at this
    exact this.symm
  have e0 : (∫ x, f x ∂stdGaussianPi n) * ∫ x, g x ∂stdGaussianPi n =
      ∫ p, f p.1 * g (sin 0 • p.1 + cos 0 • p.2) ∂gaussPair n n := by
    simp only [sin_zero, cos_zero, one_smul, zero_smul, zero_add]
    exact (integral_prod_mul f g).symm
  have hint0 : ∀ θ, Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      f p.1 * g (sin θ • p.1 + cos θ • p.2)) (gaussPair n n) := fun θ =>
    integrable_of_continuous_bdd ((hfc.comp continuous_fst).mul (hgc.comp (by fun_prop)))
      (C := R * R) (fun p => by
        rw [abs_mul]; exact mul_le_mul (hfb _) (hgb _) (abs_nonneg _) hR)
  -- pointwise fundamental theorem of calculus
  have ftc : ∀ p : (Fin n → ℝ) × (Fin n → ℝ),
      f p.1 * g (sin (π / 2) • p.1 + cos (π / 2) • p.2) - f p.1 * g (sin 0 • p.1 + cos 0 • p.2) =
        ∫ θ in Set.Ioc 0 (π / 2), f p.1 *
          ∑ c, Dg c (sin θ • p.1 + cos θ • p.2) * (cos θ • p.1 - sin θ • p.2) c := by
    intro p
    rw [← mul_sub, integral_const_mul, ← intervalIntegral.integral_of_le (by positivity)]
    congr 1
    symm
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun θ => g (sin θ • p.1 + cos θ • p.2))
    · intro θ _
      have hz : HasDerivAt (fun θ => sin θ • p.1 + cos θ • p.2) (cos θ • p.1 - sin θ • p.2) θ := by
        have := ((hasDerivAt_sin θ).smul_const p.1).add ((hasDerivAt_cos θ).smul_const p.2)
        convert this using 1
        rw [neg_smul, sub_eq_add_neg]
      have := (hg _).comp_hasDerivAt θ hz
      rw [clm_sum_proj_apply] at this
      exact this
    · refine Continuous.intervalIntegrable ?_ _ _
      exact continuous_finsetSum _ fun c _ =>
        ((hDgc c).comp (by fun_prop : Continuous fun θ : ℝ => sin θ • p.1 + cos θ • p.2)).mul
          (by fun_prop : Continuous fun θ : ℝ => (cos θ • p.1 - sin θ • p.2) c)
  -- joint integrability
  have hβ : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      R * ∑ c, K * (|p.1 c| + |p.2 c|)) (gaussPair n n) :=
    (integrable_finsetSum _ fun c _ =>
      (((integrable_fst_coord c).abs.add (integrable_snd_coord c).abs)).const_mul K).const_mul R
  have hjc : Continuous fun q : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ =>
      f q.1.1 * ∑ c, Dg c (sin q.2 • q.1.1 + cos q.2 • q.1.2) * (cos q.2 • q.1.1 - sin q.2 • q.1.2) c := by
    refine (hfc.comp (continuous_fst.comp continuous_fst)).mul (continuous_finsetSum _ fun c _ => ?_)
    have h1 : Continuous fun q : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ =>
        sin q.2 • q.1.1 + cos q.2 • q.1.2 := by fun_prop
    have h2 : Continuous fun q : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ =>
        (cos q.2 • q.1.1 - sin q.2 • q.1.2) c := by fun_prop
    exact ((hDgc c).comp h1).mul h2
  have hint : Integrable (Function.uncurry fun (p : (Fin n → ℝ) × (Fin n → ℝ)) (θ : ℝ) =>
      f p.1 * ∑ c, Dg c (sin θ • p.1 + cos θ • p.2) * (cos θ • p.1 - sin θ • p.2) c)
      ((gaussPair n n).prod (volume.restrict (Set.Ioc 0 (π / 2)))) := by
    refine (hβ.comp_fst _).mono' hjc.aestronglyMeasurable (Filter.Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, Function.uncurry_apply_pair, abs_mul]
    refine mul_le_mul (hfb _) ((abs_sum_coeff_le fun c => hDgb c _).trans
      (Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_ hK)) (abs_nonneg _) hR
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)
    · rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)
  have hdiff : ∫ x, f x * g x ∂stdGaussianPi n -
      (∫ x, f x ∂stdGaussianPi n) * ∫ x, g x ∂stdGaussianPi n =
      ∫ θ in Set.Ioc 0 (π / 2), ∫ p, f p.1 *
        ∑ c, Dg c (sin θ • p.1 + cos θ • p.2) * (cos θ • p.1 - sin θ • p.2) c ∂gaussPair n n := by
    rw [e1, e0, ← integral_sub (hint0 _) (hint0 _), ← integral_integral_swap hint]
    exact integral_congr_ae (Filter.Eventually.of_forall ftc)
  rw [hdiff]
  refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
  -- rotate, integrate by parts in the second variable, rotate back
  set Φ : (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun q =>
    f (sin θ • q.1 + cos θ • q.2) * ∑ c, Dg c q.1 * q.2 c with hΦ
  set Ψ : (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun q =>
    ∑ c, Df c (sin θ • q.1 + cos θ • q.2) * Dg c q.1 with hΨ
  have hin : Continuous fun q : (Fin n → ℝ) × (Fin n → ℝ) => sin θ • q.1 + cos θ • q.2 := by
    fun_prop
  have hΦc : Continuous Φ := (hfc.comp hin).mul (continuous_finsetSum _ fun c _ =>
    ((hDgc c).comp continuous_fst).mul ((continuous_apply c).comp continuous_snd))
  have hΨc : Continuous Ψ := continuous_finsetSum _ fun c _ =>
    ((hDfc c).comp hin).mul ((hDgc c).comp continuous_fst)
  have e1 : (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      f p.1 * ∑ c, Dg c (sin θ • p.1 + cos θ • p.2) * (cos θ • p.1 - sin θ • p.2) c) =
      fun p => Φ (pairRot θ p) := by
    funext p; simp only [hΦ, sin_add_cos_pairRot]; rfl
  have e2 : (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      ∑ c, Df c p.1 * Dg c (sin θ • p.1 + cos θ • p.2)) = fun p => Ψ (pairRot θ p) := by
    funext p; simp only [hΨ, sin_add_cos_pairRot]; rfl
  rw [e1, e2, integral_pairRot θ hΦc, integral_pairRot θ hΨc]
  have intΦ : Integrable Φ (gaussPair n n) := by
    have hb : Integrable (fun q : (Fin n → ℝ) × (Fin n → ℝ) => R * ∑ c, K * |q.2 c|)
        (gaussPair n n) :=
      (integrable_finsetSum _ fun c _ => (integrable_snd_coord c).abs.const_mul K).const_mul R
    refine hb.mono' hΦc.aestronglyMeasurable (Filter.Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, hΦ, abs_mul]
    exact mul_le_mul (hfb _) (abs_sum_coeff_le fun c => hDgb c _) (abs_nonneg _) hR
  have hΨb : ∀ q, |Ψ q| ≤ ∑ _c : Fin n, K * K := fun q =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => by
      rw [abs_mul]; exact mul_le_mul (hDfb _ _) (hDgb _ _) (abs_nonneg _) hK)
  have intΨ : Integrable Ψ (gaussPair n n) := integrable_of_continuous_bdd hΨc hΨb
  rw [integral_prod _ intΦ, integral_prod _ intΨ, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  have hinz : Continuous fun w : Fin n → ℝ => sin θ • z + cos θ • w := by fun_prop
  have eΦ : (fun w => Φ (z, w)) = fun w => ∑ c, w c * (f (sin θ • z + cos θ • w) * Dg c z) := by
    funext w; simp only [hΦ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  have eΨ : (fun w => Ψ (z, w)) = fun w => ∑ c, Df c (sin θ • z + cos θ • w) * Dg c z := rfl
  simp only at eΦ eΨ ⊢
  rw [eΦ, eΨ]
  rw [integral_finsetSum Finset.univ
      (f := fun c w => w c * (f (sin θ • z + cos θ • w) * Dg c z)) fun c _ =>
      (integrable_coord c).mul_bdd
      ((hfc.comp hinz).mul continuous_const).aestronglyMeasurable (c := R * K)
      (Filter.Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (hfb _) (hDgb _ _) (abs_nonneg _) hR),
    integral_finsetSum Finset.univ
      (f := fun c w => Df c (sin θ • z + cos θ • w) * Dg c z) fun c _ => integrable_of_continuous_bdd
      (((hDfc c).comp hinz).mul continuous_const) (C := K * K) (fun w => by
        rw [abs_mul]; exact mul_le_mul (hDfb _ _) (hDgb _ _) (abs_nonneg _) hK),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← integral_const_mul]
  refine (stein_pi c (G := fun w => f (sin θ • z + cos θ • w) * Dg c z)
    (G' := fun w => cos θ * (Df c (sin θ • z + cos θ • w) * Dg c z)) (fun x t0 => ?_)
    ((hfc.comp hinz).mul continuous_const)
    (continuous_const.mul (((hDfc c).comp hinz).mul continuous_const)) (M := R * K)
    (M' := K * K) (fun w => ?_) (fun w => ?_))
  · have hz : HasDerivAt (fun t => sin θ • z + cos θ • Function.update x c t)
        (cos θ • Pi.single c (1 : ℝ)) t0 :=
      ((hasDerivAt_update x c t0).const_smul (cos θ)).const_add (sin θ • z)
    have := ((hf _).comp_hasDerivAt t0 hz).mul_const (Dg c z)
    rw [clm_sum_proj_apply] at this
    have hsum : ∀ y : Fin n → ℝ, ∑ a, Df a y * (cos θ • Pi.single c (1 : ℝ)) a =
        cos θ * Df c y := by
      intro y
      rw [Finset.sum_eq_single c]
      · simp; ring
      · intro b _ hb; simp [Pi.single_apply, hb]
      · intro h; exact absurd (Finset.mem_univ c) h
    rw [hsum] at this
    exact this.congr_deriv (by ring)
  · rw [abs_mul]; exact mul_le_mul (hfb _) (hDgb _ _) (abs_nonneg _) hR
  · rw [abs_mul, abs_mul]
    calc |cos θ| * (|Df c (sin θ • z + cos θ • w)| * |Dg c z|) ≤ 1 * (K * K) :=
          mul_le_mul (abs_cos_le_one _) (mul_le_mul (hDfb _ _) (hDgb _ _) (abs_nonneg _) hK)
            (by positivity) zero_le_one
      _ = K * K := one_mul _

end Cov

lemma sum_mul_le_sq {a b : Fin n → ℝ} {L : ℝ} (hL : 0 ≤ L) (ha : ∑ c, a c ^ 2 ≤ L ^ 2)
    (hb : ∑ c, b c ^ 2 ≤ L ^ 2) : ∑ c, a c * b c ≤ L ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  have h2 : (∑ c, a c * b c) ^ 2 ≤ (L ^ 2) ^ 2 := h.trans (by
    rw [sq (L ^ 2)]
    exact mul_le_mul ha hb (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  have := abs_le_of_sq_le_sq' h2 (by positivity)
  linarith [this.2]

section Herbst

variable {f : (Fin n → ℝ) → ℝ} {Df : Fin n → (Fin n → ℝ) → ℝ}

lemma hasFDerivAt_exp_coeff
    (hf : ∀ x, HasFDerivAt f (∑ c, Df c x • (ContinuousLinearMap.proj c : (Fin n → ℝ) →L[ℝ] ℝ)) x)
    (l : ℝ) (x : Fin n → ℝ) :
    HasFDerivAt (fun y => exp (l * f y))
      (∑ c, (l * exp (l * f x) * Df c x) •
        (ContinuousLinearMap.proj c : (Fin n → ℝ) →L[ℝ] ℝ)) x := by
  refine (((hf x).const_mul l).exp).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp only [ContinuousLinearMap.coe_smul', Pi.smul_apply, ContinuousLinearMap.coe_sum',
    Finset.sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => by ring

/-- **Herbst's inequality** from the covariance identity. -/
theorem herbst
    (hf : ∀ x, HasFDerivAt f (∑ c, Df c x • (ContinuousLinearMap.proj c : (Fin n → ℝ) →L[ℝ] ℝ)) x)
    (hDfc : ∀ c, Continuous (Df c)) {K R L : ℝ} (hK : 0 ≤ K) (hR : 0 ≤ R) (hL0 : 0 ≤ L)
    (hDfb : ∀ c x, |Df c x| ≤ K) (hfb : ∀ x, |f x| ≤ R) (hL : ∀ x, ∑ c, Df c x ^ 2 ≤ L ^ 2)
    {l : ℝ} (hl : 0 ≤ l) :
    ∫ x, f x * exp (l * f x) ∂stdGaussianPi n -
        (∫ x, f x ∂stdGaussianPi n) * ∫ x, exp (l * f x) ∂stdGaussianPi n ≤
      l * L ^ 2 * ∫ x, exp (l * f x) ∂stdGaussianPi n := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  set E := exp (l * R)
  have hE : ∀ x, |exp (l * f x)| ≤ E := fun x => by
    rw [abs_of_pos (exp_pos _)]
    exact exp_le_exp.2 (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hfb x)) hl)
  set K' := max K (l * E * K)
  set R' := max R E
  have hK' : 0 ≤ K' := le_max_of_le_left hK
  have hR' : 0 ≤ R' := le_max_of_le_left hR
  have hDgb : ∀ c x, |l * exp (l * f x) * Df c x| ≤ K' := fun c x => by
    rw [abs_mul, abs_mul, abs_of_nonneg hl]
    exact le_max_of_le_right (mul_le_mul (mul_le_mul_of_nonneg_left (hE x) hl) (hDfb c x)
      (abs_nonneg _) (by positivity))
  have hcov := cov_identity (g := fun x => exp (l * f x))
    (Dg := fun c x => l * exp (l * f x) * Df c x) hf (hasFDerivAt_exp_coeff hf l) hDfc
    (fun c => (continuous_const.mul (continuous_exp.comp (continuous_const.mul hfc))).mul (hDfc c))
    hK' hR' (fun c x => (hDfb c x).trans (le_max_left _ _)) hDgb
    (fun x => (hfb x).trans (le_max_left _ _)) (fun x => (hE x).trans (le_max_right _ _))
  rw [hcov]
  set H := ∫ x, exp (l * f x) ∂stdGaussianPi n
  have hinner : ∀ θ, ∫ p, ∑ c, Df c p.1 * (l * exp (l * f (sin θ • p.1 + cos θ • p.2)) *
      Df c (sin θ • p.1 + cos θ • p.2)) ∂gaussPair n n ≤ l * L ^ 2 * H := by
    intro θ
    have hin : Continuous fun p : (Fin n → ℝ) × (Fin n → ℝ) => sin θ • p.1 + cos θ • p.2 := by
      fun_prop
    have hmarg : ∫ p, exp (l * f (sin θ • p.1 + cos θ • p.2)) ∂gaussPair n n = H := by
      have := integral_pairRot θ (n := n)
        (Φ := fun q => exp (l * f q.1)) ((continuous_exp.comp (continuous_const.mul
          (hfc.comp continuous_fst))))
      simp only [pairRot] at this
      rw [this]
      have h2 := integral_prod_mul (μ := stdGaussianPi n) (ν := stdGaussianPi n)
        (fun x => exp (l * f x)) (fun _ => (1 : ℝ))
      simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at h2
      exact h2
    rw [← hmarg, ← integral_const_mul]
    have hcz : Continuous fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
        exp (l * f (sin θ • p.1 + cos θ • p.2)) :=
      continuous_exp.comp (continuous_const.mul (hfc.comp hin))
    refine integral_mono ?_ ?_ (fun p => ?_)
    · refine integrable_of_continuous_bdd (C := ∑ _c : Fin n, K * K') ?_ (fun p =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => by
          rw [abs_mul]; exact mul_le_mul (hDfb _ _) (hDgb _ _) (abs_nonneg _) hK))
      exact continuous_finsetSum _ fun c _ => ((hDfc c).comp continuous_fst).mul
        ((continuous_const.mul hcz).mul ((hDfc c).comp hin))
    · exact (integrable_of_continuous_bdd hcz (C := E) (fun p => hE _)).const_mul _
    · simp only
      have e : ∑ c, Df c p.1 * (l * exp (l * f (sin θ • p.1 + cos θ • p.2)) *
          Df c (sin θ • p.1 + cos θ • p.2)) = l * exp (l * f (sin θ • p.1 + cos θ • p.2)) *
          ∑ c, Df c p.1 * Df c (sin θ • p.1 + cos θ • p.2) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
      rw [e]
      have := sum_mul_le_sq hL0 (hL p.1) (hL (sin θ • p.1 + cos θ • p.2))
      have h0 : 0 ≤ l * exp (l * f (sin θ • p.1 + cos θ • p.2)) := mul_nonneg hl (exp_pos _).le
      calc l * exp (l * f (sin θ • p.1 + cos θ • p.2)) *
            ∑ c, Df c p.1 * Df c (sin θ • p.1 + cos θ • p.2)
          ≤ l * exp (l * f (sin θ • p.1 + cos θ • p.2)) * L ^ 2 :=
            mul_le_mul_of_nonneg_left this h0
        _ = l * L ^ 2 * exp (l * f (sin θ • p.1 + cos θ • p.2)) := by ring
  -- integrate in θ against cos θ
  have hcos : ∫ θ in Set.Ioc 0 (π / 2), cos θ = 1 := by
    rw [← intervalIntegral.integral_of_le (by positivity), integral_cos]; simp
  have hHnn : 0 ≤ H := integral_nonneg fun x => (exp_pos _).le
  by_cases hint : IntegrableOn (fun θ => cos θ * ∫ p, ∑ c, Df c p.1 *
      (l * exp (l * f (sin θ • p.1 + cos θ • p.2)) * Df c (sin θ • p.1 + cos θ • p.2))
        ∂gaussPair n n) (Set.Ioc 0 (π / 2))
  · calc _ ≤ ∫ θ in Set.Ioc 0 (π / 2), cos θ * (l * L ^ 2 * H) := by
          refine setIntegral_mono_on hint ?_ measurableSet_Ioc fun θ hθ => ?_
          · exact (continuous_cos.mul continuous_const).integrableOn_Ioc
          · have hc : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos, hθ.1], hθ.2⟩
            exact mul_le_mul_of_nonneg_left (hinner θ) hc
      _ = l * L ^ 2 * H := by rw [integral_mul_const, hcos, one_mul]
  · rw [integral_undef hint]
    exact mul_nonneg (mul_nonneg hl (sq_nonneg _)) hHnn

/-- Sharp one-sided Gaussian concentration for bounded `C¹` functions. -/
theorem tis_upper_bounded
    (hf : ∀ x, HasFDerivAt f (∑ c, Df c x • (ContinuousLinearMap.proj c : (Fin n → ℝ) →L[ℝ] ℝ)) x)
    (hDfc : ∀ c, Continuous (Df c)) {K R L : ℝ} (hK : 0 ≤ K) (hR : 0 ≤ R) (hL0 : 0 < L)
    (hDfb : ∀ c x, |Df c x| ≤ K) (hfb : ∀ x, |f x| ≤ R) (hL : ∀ x, ∑ c, Df c x ^ 2 ≤ L ^ 2)
    (s : ℝ) :
    stdGaussianPi n {x | s ≤ f x - ∫ y, f y ∂stdGaussianPi n} ≤
      ENNReal.ofReal (exp (-(max s 0) ^ 2 / (2 * L ^ 2))) := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  set m := ∫ y, f y ∂stdGaussianPi n
  have hm : |m| ≤ R := by
    have := norm_integral_le_of_norm_le_const (μ := stdGaussianPi n) (f := f) (C := R)
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hfb x)
    rwa [probReal_univ, mul_one, Real.norm_eq_abs] at this
  set f₀ := fun x => f x - m with hf₀
  have hf₀b : ∀ x, |f₀ x| ≤ 2 * R := fun x => by
    simp only [hf₀]; exact (abs_sub _ _).trans (by linarith [hfb x])
  have hf₀d : ∀ x, HasFDerivAt f₀
      (∑ c, Df c x • (ContinuousLinearMap.proj c : (Fin n → ℝ) →L[ℝ] ℝ)) x :=
    fun x => (hf x).sub_const m
  have hf₀c : Continuous f₀ := hfc.sub continuous_const
  have hint0 : Integrable f (stdGaussianPi n) := integrable_of_continuous_bdd hfc hfb
  have hmean0 : ∫ x, f₀ x ∂stdGaussianPi n = 0 := by
    simp only [hf₀]
    rw [integral_sub hint0 (integrable_const m), integral_const, probReal_univ, one_smul,
      sub_self]
  set H : ℝ → ℝ := fun l => ∫ x, exp (l * f₀ x) ∂stdGaussianPi n with hH
  have hexpb : ∀ l x, |exp (l * f₀ x)| ≤ exp (|l| * (2 * R)) := fun l x => by
    rw [abs_of_pos (exp_pos _)]
    refine exp_le_exp.2 ((le_abs_self _).trans ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hf₀b x) (abs_nonneg _)
  -- derivative of the moment generating function
  have hHd : ∀ l, HasDerivAt H (∫ x, f₀ x * exp (l * f₀ x) ∂stdGaussianPi n) l := by
    intro l
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := stdGaussianPi n)
      (F := fun l x => exp (l * f₀ x)) (F' := fun l x => f₀ x * exp (l * f₀ x))
      (bound := fun _ => 2 * R * exp ((|l| + 1) * (2 * R))) (x₀ := l)
      (Metric.ball_mem_nhds l one_pos)
      (Filter.Eventually.of_forall fun l' =>
        (continuous_exp.comp (continuous_const.mul hf₀c)).aestronglyMeasurable)
      (integrable_of_continuous_bdd (continuous_exp.comp (continuous_const.mul hf₀c))
        (hexpb l))
      ((hf₀c.mul (continuous_exp.comp (continuous_const.mul hf₀c))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x l' hl' => by
        rw [Real.norm_eq_abs, abs_mul]
        refine mul_le_mul (hf₀b x) ((hexpb l' x).trans (exp_le_exp.2 ?_)) (abs_nonneg _)
          (by positivity)
        have : |l'| ≤ |l| + 1 := by
          have := Metric.mem_ball.1 hl'
          rw [Real.dist_eq] at this
          linarith [abs_sub_abs_le_abs_sub l' l]
        exact mul_le_mul_of_nonneg_right this (by positivity))
      (integrable_const _)
      (Filter.Eventually.of_forall fun x l' _ => by
        have := ((hasDerivAt_id l').mul_const (f₀ x)).exp
        simpa [mul_comm] using this)
    exact h.2
  -- Herbst: H' ≤ l L² H
  have hHerb : ∀ l, 0 ≤ l → ∫ x, f₀ x * exp (l * f₀ x) ∂stdGaussianPi n ≤ l * L ^ 2 * H l := by
    intro l hl
    have := herbst hf₀d hDfc hK (by positivity : (0 : ℝ) ≤ 2 * R) hL0.le hDfb hf₀b hL hl
    rw [hmean0, zero_mul, sub_zero] at this
    exact this
  -- the ODE comparison
  set u : ℝ → ℝ := fun l => H l * exp (-(l ^ 2 * L ^ 2) / 2) with hu
  have hud : ∀ l, HasDerivAt u ((∫ x, f₀ x * exp (l * f₀ x) ∂stdGaussianPi n) *
      exp (-(l ^ 2 * L ^ 2) / 2) + H l * (exp (-(l ^ 2 * L ^ 2) / 2) * (-(l * L ^ 2)))) l := by
    intro l
    have h2 : HasDerivAt (fun l : ℝ => -(l ^ 2 * L ^ 2) / 2) (-(l * L ^ 2)) l := by
      have := (((hasDerivAt_pow 2 l).mul_const (L ^ 2)).neg).div_const 2
      convert this using 1; push_cast; ring
    exact (hHd l).mul h2.exp
  have hanti : AntitoneOn u (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun l _ => (hud l).continuousAt.continuousWithinAt)
      (fun l _ => (hud l).differentiableAt.differentiableWithinAt) fun l hl => ?_
    rw [interior_Ici] at hl
    rw [(hud l).deriv]
    have h1 := hHerb l (le_of_lt hl)
    have he := exp_pos (-(l ^ 2 * L ^ 2) / 2)
    nlinarith
  have hu0 : u 0 = 1 := by
    simp [hu, hH, integral_const]
  have hHle : ∀ l, 0 ≤ l → H l ≤ exp (l ^ 2 * L ^ 2 / 2) := by
    intro l hl
    have := hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hl) hl
    rw [hu0] at this
    simp only [hu] at this
    have he := exp_pos (-(l ^ 2 * L ^ 2) / 2)
    have : H l ≤ 1 / exp (-(l ^ 2 * L ^ 2) / 2) := by
      rw [le_div_iff₀ he]; linarith
    rwa [one_div, ← exp_neg, neg_div, neg_neg] at this
  -- Chernoff
  have hfin : stdGaussianPi n {x | s ≤ f x - m} ≠ ⊤ := measure_ne_top _ _
  rw [← ENNReal.ofReal_toReal hfin]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases le_or_gt s 0 with hs | hs
  · rw [max_eq_right hs]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
      exp_zero]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by
      rw [ENNReal.ofReal_one]; exact prob_le_one)
  · rw [max_eq_left hs.le]
    set l := s / L ^ 2
    have hl : 0 ≤ l := by positivity
    have hch := measure_ge_le_exp_mul_mgf (μ := stdGaussianPi n) (X := f₀) s hl
      (integrable_of_continuous_bdd (continuous_exp.comp (continuous_const.mul hf₀c))
        (hexpb l))
    have hmgf : mgf f₀ (stdGaussianPi n) l = H l := rfl
    rw [hmgf] at hch
    calc (stdGaussianPi n {x | s ≤ f x - m}).toReal = (stdGaussianPi n).real {x | s ≤ f₀ x} := rfl
      _ ≤ exp (-l * s) * H l := hch
      _ ≤ exp (-l * s) * exp (l ^ 2 * L ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left (hHle l hl) (exp_pos _).le
      _ = exp (-s ^ 2 / (2 * L ^ 2)) := by
          rw [← exp_add]; congr 1; simp only [l]; field_simp; ring

end Herbst

section Lipschitz

open Concentration

/-- Sharp concentration for `C¹` functions with `‖∇f‖₂ ≤ L` that are bounded. -/
theorem tis_upper_contDiff {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) {L : ℝ} (hL : 0 < L)
    (hg : GradBound f L) {R : ℝ} (hfb : ∀ x, |f x| ≤ R) (s : ℝ) :
    stdGaussianPi n {x | s ≤ f x - ∫ y, f y ∂stdGaussianPi n} ≤
      ENNReal.ofReal (exp (-(max s 0) ^ 2 / (2 * L ^ 2))) := by
  have hd : ∀ x, HasFDerivAt f (∑ c, gradVec f x c •
      (ContinuousLinearMap.proj c : (Fin n → ℝ) →L[ℝ] ℝ)) x := fun x =>
    ((hf.differentiable (by norm_num)) x).hasFDerivAt.congr_fderiv
      (ContinuousLinearMap.ext fun v => by
        rw [fderiv_apply_eq_sum, clm_sum_proj_apply]
        exact Finset.sum_congr rfl fun c _ => by ring)
  have hc : ∀ c, Continuous fun x => gradVec f x c := fun c =>
    (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hb : ∀ c x, |gradVec f x c| ≤ L := fun c x => by
    have h1 := sum_sq_gradVec_le hg x
    have h2 : gradVec f x c ^ 2 ≤ L ^ 2 :=
      (Finset.single_le_sum (fun i _ => sq_nonneg (gradVec f x i)) (Finset.mem_univ c)).trans h1
    exact abs_le.2 (abs_le_of_sq_le_sq' h2 hL.le)
  exact tis_upper_bounded (Df := fun c x => gradVec f x c) hd hc hL.le
    ((abs_nonneg _).trans (hfb 0)) hL hb hfb (sum_sq_gradVec_le hg) s

lemma euclidLip_clamp {f : (Fin n → ℝ) → ℝ} {L : ℝ} (hf : EuclidLip f L) (N : ℝ) :
    EuclidLip (fun x => max (min (f x) N) (-N)) L := fun x y =>
  ((abs_max_sub_max_le_abs _ _ _).trans ((abs_min_sub_min_le_max _ _ _ _).trans
    (by simp))).trans (hf x y)

/-- **Sharp Gaussian concentration** (Tsirelson–Ibragimov–Sudakov, upper tail): for a
Euclidean-`L`-Lipschitz `f`, `P(f - E f ≥ t) ≤ exp(-t² / (2 L²))` for `t ≥ 0` (and the bound
`exp(-(max t 0)² / (2 L²))` for every real `t`). -/
theorem tis_upper {f : (Fin n → ℝ) → ℝ} {L : ℝ} (hL : 0 < L) (hf : EuclidLip f L) (t : ℝ) :
    stdGaussianPi n {x | t ≤ f x - ∫ y, f y ∂stdGaussianPi n} ≤
      ENNReal.ofReal (exp (-(max t 0) ^ 2 / (2 * L ^ 2))) := by
  set φ : ℝ → ℝ := fun s => exp (-(max s 0) ^ 2 / (2 * L ^ 2)) with hφ
  have hφc : Continuous φ := by
    simp only [hφ]; fun_prop
  have hφa : Antitone φ := by
    intro a b hab
    simp only [hφ]
    refine exp_le_exp.2 (div_le_div_of_nonneg_right ?_ (by positivity))
    have h0 : 0 ≤ max a 0 := le_max_right _ _
    have : max a 0 ≤ max b 0 := max_le_max hab le_rfl
    nlinarith
  set m := ∫ y, f y ∂stdGaussianPi n
  have hfi := integrable_of_euclidLip hL.le hf
  have hfc := hf.continuous hL.le
  -- the key estimate for every ε > 0
  have key : ∀ ε > 0, stdGaussianPi n {x | t ≤ f x - m} ≤
      ENNReal.ofReal (φ (t - ε)) + ENNReal.ofReal ε := by
    intro ε hε
    set clamp : ℕ → (Fin n → ℝ) → ℝ := fun N x => max (min (f x) N) (-(N : ℝ))
    have hclc : ∀ N, Continuous (clamp N) := fun N => by simp only [clamp]; fun_prop
    have t1 : Tendsto (fun N => ∫ x, clamp N x ∂stdGaussianPi n) atTop (𝓝 m) := by
      refine tendsto_integral_of_dominated_convergence (fun x => |f x|)
        (fun N => (hclc N).aestronglyMeasurable) hfi.abs
        (fun N => Filter.Eventually.of_forall fun x => ?_)
        (Filter.Eventually.of_forall fun x => ?_)
      · rw [Real.norm_eq_abs]
        simp only [clamp]
        rcases le_total (f x) N with h | h
        · rw [min_eq_left h]
          rcases le_total (f x) (-(N : ℝ)) with h' | h'
          · rw [max_eq_right h', abs_neg, abs_le]
            constructor <;> [linarith [abs_nonneg (f x), neg_abs_le (f x)]; linarith [Nat.cast_nonneg (α := ℝ) N, le_abs_self (f x), neg_abs_le (f x)]]
          · rw [max_eq_left h']
        · rw [min_eq_right h, max_eq_left (by linarith [Nat.cast_nonneg (α := ℝ) N])]
          rw [abs_of_nonneg (Nat.cast_nonneg N)]
          exact h.trans (le_abs_self _)
      · obtain ⟨N0, hN0⟩ := exists_nat_ge |f x|
        refine tendsto_const_nhds.congr' (Filter.eventually_atTop.2 ⟨N0, fun N hN => ?_⟩)
        have hN : |f x| ≤ N := hN0.trans (by exact_mod_cast hN)
        simp only [clamp]
        rw [min_eq_left ((le_abs_self _).trans hN),
          max_eq_left (by linarith [neg_abs_le (f x)])]
    have t2 : Tendsto (fun N : ℕ => stdGaussianPi n {x | (N : ℝ) < f x}) atTop (𝓝 0) := by
      have h := tendsto_measure_iInter_atTop (μ := stdGaussianPi n)
        (s := fun N : ℕ => {x | (N : ℝ) < f x})
        (fun N => (measurableSet_lt measurable_const hfc.measurable).nullMeasurableSet)
        (fun a b hab x (hx : (b : ℝ) < f x) => show (a : ℝ) < f x from
          lt_of_le_of_lt (by exact_mod_cast hab) hx)
        ⟨0, measure_ne_top _ _⟩
      have he : (⋂ N : ℕ, {x : Fin n → ℝ | (N : ℝ) < f x}) = ∅ := by
        ext x
        simp only [Set.mem_iInter, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false,
          not_forall, not_lt]
        exact exists_nat_ge (f x)
      rw [he, measure_empty] at h
      exact h
    obtain ⟨N, hN1, hN2⟩ := ((t1.eventually (Metric.closedBall_mem_nhds m
      (by linarith : (0 : ℝ) < ε / 2))).and (t2.eventually (eventually_lt_nhds
        (ENNReal.ofReal_pos.2 hε)))).exists
    rw [Real.dist_eq] at hN1
    obtain ⟨F, hF, hFg, hFf⟩ := exists_smooth_approx hL.le (euclidLip_clamp hf N)
      (by linarith : (0 : ℝ) < ε / 4)
    have hFb : ∀ x, |F x| ≤ N + ε / 4 := fun x => by
      have h1 := hFf x
      have h2 : |max (min (f x) N) (-(N : ℝ))| ≤ N := by
        rw [abs_le]; constructor
        · exact le_max_right _ _
        · exact max_le (min_le_right _ _) (by linarith [Nat.cast_nonneg (α := ℝ) N])
      calc |F x| ≤ |F x - max (min (f x) N) (-(N : ℝ))| + |max (min (f x) N) (-(N : ℝ))| := by
            have := abs_add_le (F x - max (min (f x) N) (-(N : ℝ))) (max (min (f x) N) (-(N : ℝ)))
            rwa [sub_add_cancel] at this
        _ ≤ ε / 4 + N := add_le_add h1 h2
        _ = N + ε / 4 := by ring
    have hFi : Integrable F (stdGaussianPi n) :=
      integrable_of_continuous_bdd (hF.continuous) hFb
    set mF := ∫ y, F y ∂stdGaussianPi n
    have hmF : |mF - ∫ x, clamp N x ∂stdGaussianPi n| ≤ ε / 4 := by
      have := norm_integral_le_of_norm_le_const (μ := stdGaussianPi n)
        (f := fun x => F x - clamp N x) (C := ε / 4) (Filter.Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs]; exact hFf x)
      rw [integral_sub hFi (integrable_of_continuous_bdd (hclc N) (C := N) (fun x => by
          simp only [clamp]; rw [abs_le]; constructor
          · exact le_max_right _ _
          · exact max_le (min_le_right _ _) (by linarith [Nat.cast_nonneg (α := ℝ) N]))),
        probReal_univ, mul_one, Real.norm_eq_abs] at this
      exact this
    have hsub : {x | t ≤ f x - m} ⊆ {x | t - ε ≤ F x - mF} ∪ {x | (N : ℝ) < f x} := by
      intro x hx
      simp only [Set.mem_setOf_eq, Set.mem_union] at hx ⊢
      by_cases hxN : (N : ℝ) < f x
      · exact Or.inr hxN
      · left
        have hc : f x ≤ clamp N x := by
          simp only [clamp]; rw [min_eq_left (not_lt.1 hxN)]; exact le_max_left _ _
        have h1 := hFf x
        rw [abs_le] at h1 hmF hN1
        linarith [h1.1, hmF.2, hN1.2]
    calc stdGaussianPi n {x | t ≤ f x - m}
        ≤ stdGaussianPi n ({x | t - ε ≤ F x - mF} ∪ {x | (N : ℝ) < f x}) := measure_mono hsub
      _ ≤ stdGaussianPi n {x | t - ε ≤ F x - mF} + stdGaussianPi n {x | (N : ℝ) < f x} :=
          measure_union_le _ _
      _ ≤ ENNReal.ofReal (φ (t - ε)) + ENNReal.ofReal ε :=
          add_le_add (tis_upper_contDiff hF hL hFg hFb (t - ε)) hN2.le
  -- let ε → 0
  set u : ℝ → ENNReal := fun ε => ENNReal.ofReal (φ (t - ε)) + ENNReal.ofReal ε
  have hu : Continuous u := by
    simp only [u]
    exact (ENNReal.continuous_ofReal.comp (hφc.comp (continuous_const.sub continuous_id))).add
      ENNReal.continuous_ofReal
  have hlim : Tendsto u (𝓝[>] 0) (𝓝 (u 0)) := (hu.tendsto 0).mono_left nhdsWithin_le_nhds
  have hu0 : u 0 = ENNReal.ofReal (φ t) := by simp [u]
  show _ ≤ ENNReal.ofReal (φ t)
  rw [← hu0]
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε => key ε hε)

end Lipschitz

end EllipsoidFitting.TighterWindow
