import Mathlib
import Ellipsoid.Library.tighter.gordon_stein

/-! # Gaussian translation for matrices -/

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

theorem measurable_cov_density {p q : ℕ} (x : Fin p → Fin q → ℝ) :
    Measurable (fun y : Fin p → Fin q → ℝ => ENNReal.ofReal (exp (mdot x y - msq x / 2))) := by
  unfold mdot
  exact Measurable.ennreal_ofReal (by fun_prop)

end EllipsoidFitting.TighterWindow
