import Mathlib

/-!
# Gaussian integration by parts (Stein's identity)

* `stein_one`: for the standard real Gaussian `γ = gaussianReal 0 1` and a bounded `C¹` function
  `f` with bounded continuous derivative, `∫ x * f x ∂γ = ∫ f' x ∂γ`.
* `stein_pi`: the same identity in one coordinate of the standard Gaussian on `Fin k → ℝ`
  (`stdGaussianPi k`), for a bounded continuous function whose partial derivative in that
  coordinate is bounded and continuous.
-/

namespace EllipsoidFitting.TighterWindow

open MeasureTheory ProbabilityTheory Real

/-- The standard Gaussian measure on `Fin k → ℝ` (iid `N(0,1)` coordinates). -/
noncomputable def stdGaussianPi (k : ℕ) : Measure (Fin k → ℝ) :=
  Measure.pi fun _ : Fin k => gaussianReal 0 1

instance stdGaussianPi.isProbabilityMeasure (k : ℕ) : IsProbabilityMeasure (stdGaussianPi k) := by
  unfold stdGaussianPi; infer_instance

/-- The standard Gaussian density. -/
local notation "φ" => gaussianPDFReal 0 1

lemma gaussianPDFReal_std_eq (x : ℝ) :
    φ x = (√(2 * π))⁻¹ * exp (-(1 / 2) * x ^ 2) := by
  rw [gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  congr 2
  ring

lemma hasDerivAt_gaussianPDFReal_std (x : ℝ) :
    HasDerivAt (fun y => φ y) (-(x * φ x)) x := by
  have h : HasDerivAt (fun y : ℝ => (√(2 * π))⁻¹ * exp (-(1 / 2) * y ^ 2))
      ((√(2 * π))⁻¹ * (exp (-(1 / 2) * x ^ 2) * (-(1 / 2) * (2 * x)))) x := by
    have h1 : HasDerivAt (fun y : ℝ => -(1 / 2) * y ^ 2) (-(1 / 2) * (2 * x)) x := by
      simpa using ((hasDerivAt_pow 2 x).const_mul (-(1 / 2 : ℝ)))
    exact (h1.exp).const_mul _
  have he : (fun y => φ y) = fun y : ℝ => (√(2 * π))⁻¹ * exp (-(1 / 2) * y ^ 2) := by
    funext y; exact gaussianPDFReal_std_eq y
  rw [he]
  convert h using 1
  rw [gaussianPDFReal_std_eq]
  ring

lemma integrable_mul_gaussianPDFReal_std : Integrable (fun x : ℝ => x * φ x) := by
  have h := (integrable_mul_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)).const_mul
    (√(2 * π))⁻¹
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [gaussianPDFReal_std_eq, neg_mul]
  ring

/-- **Stein's identity** in dimension one. -/
theorem stein_one {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) (hf'c : Continuous f')
    {M M' : ℝ} (hM : ∀ x, |f x| ≤ M) (hM' : ∀ x, |f' x| ≤ M') :
    ∫ x, x * f x ∂gaussianReal 0 1 = ∫ x, f' x ∂gaussianReal 0 1 := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul]
  have i1 : Integrable (f * fun x => -(x * φ x)) := by
    have := (integrable_mul_gaussianPDFReal_std.neg).bdd_mul (f := f) (c := M)
      hfc.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
        simpa [Real.norm_eq_abs] using hM x)
    exact this
  have i2 : Integrable (f' * fun x => φ x) :=
    (integrable_gaussianPDFReal 0 1).bdd_mul (f := f') (c := M')
      hf'c.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
        simpa [Real.norm_eq_abs] using hM' x)
  have i3 : Integrable (f * fun x => φ x) :=
    (integrable_gaussianPDFReal 0 1).bdd_mul (f := f) (c := M)
      hfc.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
        simpa [Real.norm_eq_abs] using hM x)
  have key := integral_mul_deriv_eq_deriv_mul_of_integrable (u := f) (v := fun x => φ x)
    (u' := f') (v' := fun x => -(x * φ x)) (fun x _ => hf x)
    (fun x _ => hasDerivAt_gaussianPDFReal_std x) i1 i2 i3
  have e1 : (fun x => f x * -(x * φ x)) = fun x => -(φ x * (x * f x)) := by
    funext x; ring
  have e2 : (fun x => f' x * φ x) = fun x => φ x * f' x := by
    funext x; ring
  rw [e1, e2, integral_neg] at key
  exact neg_inj.1 key

lemma integrable_id_gaussianReal_std : Integrable id (gaussianReal 0 1) :=
  (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable (by norm_num)

lemma continuous_insertNth {n : ℕ} (c : Fin (n + 1)) (y : Fin n → ℝ) :
    Continuous fun s : ℝ => (Fin.insertNth c s y : Fin (n + 1) → ℝ) := by
  refine continuous_pi fun j => ?_
  induction j using Fin.succAboveCases c with
  | x => simp only [Fin.insertNth_apply_same]; exact continuous_id'
  | p j => simpa using continuous_const

/-- **Stein's identity** in coordinate `c` of the standard Gaussian on `Fin (n+1) → ℝ`. -/
theorem stein_pi_succ {n : ℕ} (c : Fin (n + 1)) {G G' : (Fin (n + 1) → ℝ) → ℝ}
    (hG : ∀ x s, HasDerivAt (fun t => G (Function.update x c t)) (G' (Function.update x c s)) s)
    (hGc : Continuous G) (hG'c : Continuous G') {M M' : ℝ} (hM : ∀ x, |G x| ≤ M)
    (hM' : ∀ x, |G' x| ≤ M') :
    ∫ x, x c * G x ∂stdGaussianPi (n + 1) = ∫ x, G' x ∂stdGaussianPi (n + 1) := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) c
  have hp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => gaussianReal 0 1) c
  set ν := (gaussianReal 0 1).prod (Measure.pi fun _ : Fin n => gaussianReal 0 1)
  have hsymm : ∀ y : ℝ × (Fin n → ℝ), e.symm y = Fin.insertNth c y.1 y.2 := fun y => rfl
  have tr : ∀ F : (Fin (n + 1) → ℝ) → ℝ,
      ∫ x, F x ∂stdGaussianPi (n + 1) = ∫ y, F (Fin.insertNth c y.1 y.2) ∂ν := by
    intro F
    have := hp.integral_comp' (f := e) (fun y => F (e.symm y))
    simp only [MeasurableEquiv.symm_apply_apply] at this
    exact this
  have hps : MeasurePreserving (fun y : ℝ × (Fin n → ℝ) => (Fin.insertNth c y.1 y.2 :
      Fin (n + 1) → ℝ)) ν (stdGaussianPi (n + 1)) := hp.symm e
  have intc : ∀ F : (Fin (n + 1) → ℝ) → ℝ, Continuous F → Integrable F (stdGaussianPi (n + 1)) →
      Integrable (fun y : ℝ × (Fin n → ℝ) => F (Fin.insertNth c y.1 y.2)) ν := by
    intro F hFc hF
    exact (hps.integrable_comp hFc.aestronglyMeasurable).2 hF
  have hev : Integrable (fun x : Fin (n + 1) → ℝ => x c) (stdGaussianPi (n + 1)) := by
    have h := (measurePreserving_eval (fun _ : Fin (n + 1) => gaussianReal 0 1) c).integrable_comp
      (g := id) (by fun_prop)
    exact h.2 integrable_id_gaussianReal_std
  have i1 : Integrable (fun x : Fin (n + 1) → ℝ => x c * G x) (stdGaussianPi (n + 1)) :=
    hev.mul_bdd hGc.aestronglyMeasurable (c := M) (Filter.Eventually.of_forall fun x => by
      simpa [Real.norm_eq_abs] using hM x)
  have i2 : Integrable G' (stdGaussianPi (n + 1)) :=
    Integrable.of_bound hG'c.aestronglyMeasurable M' (Filter.Eventually.of_forall fun x => by
      simpa [Real.norm_eq_abs] using hM' x)
  rw [tr, tr, integral_prod_symm _ (intc _ (by fun_prop) i1),
    integral_prod_symm _ (intc _ hG'c i2)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [Fin.insertNth_apply_same]
  have hic := continuous_insertNth c y
  refine stein_one (f := fun s => G (Fin.insertNth c s y))
    (f' := fun s => G' (Fin.insertNth c s y)) (fun s => ?_) (hG'c.comp hic)
    (fun s => hM _) (fun s => hM' _)
  have := hG (Fin.insertNth c s y) s
  simpa only [Fin.update_insertNth] using this

/-- **Stein's identity** in coordinate `c` of the standard Gaussian on `Fin k → ℝ`. -/
theorem stein_pi {k : ℕ} (c : Fin k) {G G' : (Fin k → ℝ) → ℝ}
    (hG : ∀ x s, HasDerivAt (fun t => G (Function.update x c t)) (G' (Function.update x c s)) s)
    (hGc : Continuous G) (hG'c : Continuous G') {M M' : ℝ} (hM : ∀ x, |G x| ≤ M)
    (hM' : ∀ x, |G' x| ≤ M') :
    ∫ x, x c * G x ∂stdGaussianPi k = ∫ x, G' x ∂stdGaussianPi k := by
  cases k with
  | zero => exact c.elim0
  | succ n => exact stein_pi_succ c hG hGc hG'c hM hM'

end EllipsoidFitting.TighterWindow
