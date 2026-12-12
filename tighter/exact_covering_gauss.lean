import Mathlib
import tighter.gordon_stein

/-!
# Gaussian inputs for KS Lemma 3.10 (worker A13)

The standard Gaussian measure on `p × q` matrices (`Fin p → Fin q → ℝ`, iid `N(0,1)` entries),
`matGauss p q = Measure.pi (fun _ => stdGaussianPi q)`, and:

* `cov_pi_map_add`: a generic Cameron–Martin formula for finite products;
* `matGauss_map_add`: `μ.map (· + x) = μ.withDensity (exp (⟨x,y⟩ - |x|²/2))`;
* `matGauss_shift`: for a measurable symmetric `S`, `e^{-|x|²/2} μ(S) ≤ μ{y | y + x ∈ S}`;
* `matGauss_tail`: `μ{⟨θ,y⟩ ≥ t} ≤ e^{-t²/2}` for `|θ| ≤ 1`, `t ≥ 0`.
-/

namespace EllipsoidFitting.TighterWindow

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal

/-- Entrywise inner product of matrices. -/
noncomputable def mdot {p q : ℕ} (x y : Fin p → Fin q → ℝ) : ℝ := ∑ a, ∑ j, x a j * y a j

/-- Squared Frobenius norm. -/
noncomputable def msq {p q : ℕ} (x : Fin p → Fin q → ℝ) : ℝ := ∑ a, ∑ j, x a j ^ 2

/-- The standard Gaussian measure on `p × q` matrices. -/
noncomputable def matGauss (p q : ℕ) : Measure (Fin p → Fin q → ℝ) :=
  Measure.pi fun _ : Fin p => stdGaussianPi q

instance matGauss.isProbabilityMeasure (p q : ℕ) : IsProbabilityMeasure (matGauss p q) := by
  unfold matGauss; infer_instance

theorem cov_cm_real (a : ℝ) :
    (gaussianReal 0 1).map (· + a) =
      (gaussianReal 0 1).withDensity (fun y => ENNReal.ofReal (exp (a * y - a ^ 2 / 2))) := by
  rw [gaussianReal_map_add_const, zero_add, gaussianReal_of_var_ne_zero _ one_ne_zero,
    gaussianReal_of_var_ne_zero _ one_ne_zero,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (Measurable.ennreal_ofReal (by fun_prop))]
  congr 1
  funext y
  simp only [Pi.mul_apply, gaussianPDF_def]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one]
  rw [mul_assoc, ← exp_add]
  congr 2
  ring

/-- **Generic Cameron–Martin formula for finite products.** -/
theorem cov_pi_map_add {ι : Type*} [Fintype ι] {Y : ι → Type*} [∀ i, MeasurableSpace (Y i)]
    [∀ i, Add (Y i)] {μ : ∀ i, Measure (Y i)} [∀ i, IsProbabilityMeasure (μ i)]
    (D : ∀ i, Y i → Y i → ℝ≥0∞) (hD : ∀ i a, Measurable (D i a))
    (hadd : ∀ i (a : Y i), Measurable (· + a))
    (h : ∀ i a, (μ i).map (· + a) = (μ i).withDensity (D i a)) (x : ∀ i, Y i) :
    (Measure.pi μ).map (· + x) =
      (Measure.pi μ).withDensity (fun y => ∏ i, D i (x i) (y i)) := by
  have e : (fun y : ∀ i, Y i => y + x) = fun y i => y i + x i := rfl
  rw [e, Measure.pi_map_pi (fun i => (hadd i (x i)).aemeasurable)]
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hi : ∀ i, (μ i).map (· + x i) (s i) = ∫⁻ y, (s i).indicator (D i (x i)) y ∂μ i := by
    intro i; rw [h, withDensity_apply _ (hs i), lintegral_indicator (hs i)]
  simp_rw [hi]
  rw [← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have e2 : (Set.univ.pi s).indicator (fun y => ∏ i, D i (x i) (y i)) =
      fun y => ∏ i, (s i).indicator (D i (x i)) (y i) := by
    funext y
    by_cases hy : y ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hy]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem (hy i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hy]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hy
      obtain ⟨i, hi⟩ := hy
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  rw [e2]
  have hm : ∀ i, Measurable ((s i).indicator (D i (x i))) := fun i => (hD i (x i)).indicator (hs i)
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun (μ := Measure.pi μ) Finset.univ
    (fun i (ω : ∀ i, Y i) => (s i).indicator (D i (x i)) (ω i))
    (iIndepFun_pi (X := fun i => (s i).indicator (D i (x i))) (fun i => (hm i).aemeasurable))
    (fun i => (hm i).comp (measurable_pi_apply i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact (measurePreserving_eval μ i).lintegral_comp (hm i)

theorem cov_pi_map_neg {ι : Type*} [Fintype ι] {Y : ι → Type*} [∀ i, MeasurableSpace (Y i)]
    [∀ i, Neg (Y i)] {μ : ∀ i, Measure (Y i)} [∀ i, IsProbabilityMeasure (μ i)]
    (hneg : ∀ i, Measurable (fun a : Y i => -a)) (h : ∀ i, (μ i).map (fun a => -a) = μ i) :
    (Measure.pi μ).map (fun y => -y) = Measure.pi μ := by
  have e : (fun y : ∀ i, Y i => -y) = fun y i => -(y i) := rfl
  rw [e, Measure.pi_map_pi (fun i => (hneg i).aemeasurable)]
  congr 1
  funext i
  exact h i

theorem stdGaussianPi_map_add (q : ℕ) (x : Fin q → ℝ) :
    (stdGaussianPi q).map (· + x) = (stdGaussianPi q).withDensity
      (fun y => ∏ j, ENNReal.ofReal (exp (x j * y j - x j ^ 2 / 2))) := by
  unfold stdGaussianPi
  exact cov_pi_map_add (fun _ a y => ENNReal.ofReal (exp (a * y - a ^ 2 / 2)))
    (fun _ a => Measurable.ennreal_ofReal (by fun_prop)) (fun _ a => measurable_add_const a)
    (fun _ a => cov_cm_real a) x

theorem matGauss_map_add' {p q : ℕ} (x : Fin p → Fin q → ℝ) :
    (matGauss p q).map (· + x) = (matGauss p q).withDensity
      (fun y => ∏ a, ∏ j, ENNReal.ofReal (exp (x a j * y a j - x a j ^ 2 / 2))) := by
  unfold matGauss
  have := cov_pi_map_add (ι := Fin p) (Y := fun _ => Fin q → ℝ)
    (μ := fun _ : Fin p => stdGaussianPi q)
    (fun _ (a : Fin q → ℝ) (y : Fin q → ℝ) => ∏ j, ENNReal.ofReal (exp (a j * y j - a j ^ 2 / 2)))
    (fun _ a => Finset.measurable_prod _ fun j _ => Measurable.ennreal_ofReal (by fun_prop))
    (fun _ a => measurable_add_const a) (fun _ a => stdGaussianPi_map_add q a) x
  exact this

theorem cov_density_eq {p q : ℕ} (x y : Fin p → Fin q → ℝ) :
    ∏ a, ∏ j, ENNReal.ofReal (exp (x a j * y a j - x a j ^ 2 / 2)) =
      ENNReal.ofReal (exp (mdot x y - msq x / 2)) := by
  have h1 : ∀ a, ∏ j, ENNReal.ofReal (exp (x a j * y a j - x a j ^ 2 / 2)) =
      ENNReal.ofReal (∏ j, exp (x a j * y a j - x a j ^ 2 / 2)) := fun a =>
    (ENNReal.ofReal_prod_of_nonneg fun j _ => (exp_pos _).le).symm
  simp_rw [h1]
  rw [← ENNReal.ofReal_prod_of_nonneg fun a _ => Finset.prod_nonneg fun j _ => (exp_pos _).le]
  congr 1
  simp_rw [← Real.exp_sum]
  congr 1
  simp only [mdot, msq, Finset.sum_sub_distrib, Finset.sum_div]

theorem matGauss_map_add {p q : ℕ} (x : Fin p → Fin q → ℝ) :
    (matGauss p q).map (· + x) =
      (matGauss p q).withDensity (fun y => ENNReal.ofReal (exp (mdot x y - msq x / 2))) := by
  rw [matGauss_map_add']
  congr 1
  funext y
  exact cov_density_eq x y

theorem matGauss_map_neg (p q : ℕ) : (matGauss p q).map (fun y => -y) = matGauss p q := by
  unfold matGauss
  refine cov_pi_map_neg (fun _ => measurable_neg) fun _ => ?_
  unfold stdGaussianPi
  refine cov_pi_map_neg (fun _ => measurable_neg) fun _ => ?_
  rw [gaussianReal_map_neg, neg_zero]

theorem measurable_cov_density {p q : ℕ} (x : Fin p → Fin q → ℝ) :
    Measurable (fun y : Fin p → Fin q → ℝ => ENNReal.ofReal (exp (mdot x y - msq x / 2))) := by
  unfold mdot
  exact Measurable.ennreal_ofReal (by fun_prop)

theorem mdot_neg_right {p q : ℕ} (x y : Fin p → Fin q → ℝ) : mdot x (-y) = -mdot x y := by
  simp [mdot, Finset.sum_neg_distrib]

/-- **Shift inequality.** -/
theorem matGauss_shift {p q : ℕ} (x : Fin p → Fin q → ℝ) (S : Set (Fin p → Fin q → ℝ))
    (hS : MeasurableSet S) (hsym : ∀ y ∈ S, -y ∈ S) :
    ENNReal.ofReal (exp (-(msq x) / 2)) * matGauss p q S ≤ matGauss p q {y | y + x ∈ S} := by
  set ρ : (Fin p → Fin q → ℝ) → ℝ≥0∞ := fun y => ENNReal.ofReal (exp (mdot x y - msq x / 2))
  have hρ : Measurable ρ := measurable_cov_density x
  have hI : matGauss p q {y | y + x ∈ S} = ∫⁻ y, S.indicator ρ y ∂(matGauss p q) := by
    have : {y | y + x ∈ S} = (· + x) ⁻¹' S := rfl
    rw [this, ← Measure.map_apply (measurable_add_const x) hS, matGauss_map_add,
      withDensity_apply _ hS, lintegral_indicator hS]
  have hI' : ∫⁻ y, S.indicator ρ y ∂(matGauss p q) =
      ∫⁻ y, S.indicator ρ (-y) ∂(matGauss p q) := by
    conv_lhs => rw [← matGauss_map_neg p q]
    exact lintegral_map (hρ.indicator hS) measurable_neg
  rw [hI]
  have h2 : (2 : ℝ≥0∞) * (ENNReal.ofReal (exp (-(msq x) / 2)) * matGauss p q S) ≤
      2 * ∫⁻ y, S.indicator ρ y ∂(matGauss p q) := by
    rw [two_mul (∫⁻ y, S.indicator ρ y ∂(matGauss p q))]
    nth_rewrite 2 [hI']
    rw [← lintegral_add_left (hρ.indicator hS), ← lintegral_indicator_const hS, ← lintegral_const_mul _
      ((measurable_const.indicator hS))]
    refine lintegral_mono fun y => ?_
    by_cases hy : y ∈ S
    · have hy' : -y ∈ S := hsym y hy
      rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, Set.indicator_of_mem hy']
      simp only [ρ, mdot_neg_right]
      rw [← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le, ← ENNReal.ofReal_ofNat 2,
        ← ENNReal.ofReal_mul (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      have e1 : exp (mdot x y - msq x / 2) = exp (mdot x y) * exp (-(msq x) / 2) := by
        rw [← exp_add]; ring_nf
      have e2 : exp (-mdot x y - msq x / 2) = exp (-mdot x y) * exp (-(msq x) / 2) := by
        rw [← exp_add]; ring_nf
      rw [e1, e2]
      have h3 := Real.add_one_le_exp (mdot x y)
      have h4 := Real.add_one_le_exp (-mdot x y)
      have h5 := exp_pos (-(msq x) / 2)
      nlinarith
    · rw [Set.indicator_of_notMem hy]; simp
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp h2

theorem mdot_smul_left {p q : ℕ} (t : ℝ) (x y : Fin p → Fin q → ℝ) :
    mdot (t • x) y = t * mdot x y := by
  simp only [mdot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by ring

theorem msq_smul {p q : ℕ} (t : ℝ) (x : Fin p → Fin q → ℝ) : msq (t • x) = t ^ 2 * msq x := by
  simp only [msq, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by ring

theorem msq_nonneg {p q : ℕ} (x : Fin p → Fin q → ℝ) : 0 ≤ msq x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- **Gaussian tail of a unit linear functional.** -/
theorem matGauss_tail {p q : ℕ} (θ : Fin p → Fin q → ℝ) (hθ : msq θ ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    matGauss p q {y | t ≤ mdot θ y} ≤ ENNReal.ofReal (exp (-(t ^ 2) / 2)) := by
  set μ := matGauss p q
  set x := t • θ
  set ρ : (Fin p → Fin q → ℝ) → ℝ≥0∞ := fun y => ENNReal.ofReal (exp (mdot x y - msq x / 2))
  have hρ : Measurable ρ := measurable_cov_density x
  have hint : ∫⁻ y, ρ y ∂μ = 1 := by
    have h := congrArg (fun ν : Measure (Fin p → Fin q → ℝ) => ν Set.univ) (matGauss_map_add x)
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      Measure.map_apply (measurable_add_const x) MeasurableSet.univ] at h
    rw [← h]; simp
  set a := ENNReal.ofReal (exp (t ^ 2 / 2))
  have hsub : {y | t ≤ mdot θ y} ⊆ {y | a ≤ ρ y} := by
    intro y hy
    change t ≤ mdot θ y at hy
    change a ≤ ρ y
    refine ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)
    simp only [x, mdot_smul_left, msq_smul]
    have : t * t ≤ t * mdot θ y := mul_le_mul_of_nonneg_left hy ht
    nlinarith [sq_nonneg t]
  have ha0 : a ≠ 0 := by simp [a, exp_pos]
  calc μ {y | t ≤ mdot θ y} ≤ μ {y | a ≤ ρ y} := measure_mono hsub
    _ ≤ (∫⁻ y, ρ y ∂μ) / a := meas_ge_le_lintegral_div hρ.aemeasurable ha0 ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (exp (-(t ^ 2) / 2)) := by
      rw [hint, one_div, ← ENNReal.ofReal_inv_of_pos (exp_pos _), ← exp_neg]
      congr 2; ring

end EllipsoidFitting.TighterWindow
