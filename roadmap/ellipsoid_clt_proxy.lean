import roadmap.ellipsoid_clt_trace_swap
import roadmap.ellipsoid_clt_alignment
import random_matrix.finite_fitting_probability
import roadmap.ellipsoid_clt_pilot_tails
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import roadmap.ellipsoid_clt_threshold
import roadmap.ellipsoid_clt_haar
import roadmap.ellipsoid_clt_radial
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.CentralLimitTheorem

/-!
# The critical profile of the surrogate with one independent radial factor

This roadmap assembles the Gaussian-angular comparison for the **surrogate**. It separates
the chi-square moment calculation, rotation to an independent Gaussian capacity, and two
one-dimensional limit laws. The capacity is calibrated by the trace-deformed Haar problem.
Its variance includes a subtraction of 2 because calibration uses a random reference length.
At the end the *independent* replacement trace length restores those 2 units of variance.

All variables are functions of the explicit product Gaussian inputs in
`ellipsoid_clt_models`. In particular, independence is required of the reduced capacity,
rather than incorrectly assumed for an optimizer of the original rank-one constraints.
The rank-one comparison belongs
to a separate module.
-/

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped BigOperators Topology ENNReal NNReal

namespace EllipsoidFitting.CriticalCLT

noncomputable section

/-! ## Population and empirical weighted trace variances -/

abbrev ProxySample (d m : ℕ) := Fin m → RowNoise d

def proxyT {d : ℕ} (z : RowNoise d) : ℝ := traceCoordinate d (radiusSq z.1)

def proxyWeight {d : ℕ} (z : RowNoise d) : ℝ :=
  ((oneLegScale d (radiusSq z.1) (radiusSq z.2.1)) ^ 2)⁻¹

def weightedCenter (d : ℕ) : ℝ :=
  (∫ z, proxyWeight z * proxyT z ∂rowNoiseLaw d) / ∫ z, proxyWeight z ∂rowNoiseLaw d

def traceEnergy {d : ℕ} (z : RowNoise d) : ℝ :=
  proxyWeight z * (proxyT z - weightedCenter d)^2

def populationLoad (d : ℕ) : ℝ := ∫ z, traceEnergy z ∂rowNoiseLaw d

def energyVariance (d : ℕ) : ℝ :=
  ∫ z, (traceEnergy z - populationLoad d)^2 ∂rowNoiseLaw d

private lemma row_integral_radii {d : ℕ} (F : ℝ → ℝ → ℝ)
    (hF : Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) => F (radiusSq p.1) (radiusSq p.2))
      ((standardPointLaw d).prod (standardPointLaw d))) :
    (∫ z, F (radiusSq z.1) (radiusSq z.2.1) ∂rowNoiseLaw d) =
      ∫ g, ∫ h, F (radiusSq g) (radiusSq h) ∂standardPointLaw d ∂standardPointLaw d := by
  let γ := standardPointLaw d
  let π := Measure.pi fun _ : Fin d => γ
  let G (p : (Fin d → ℝ) × (Fin d → ℝ)) := F (radiusSq p.1) (radiusSq p.2)
  let project (z : RowNoise d) := (z.1, z.2.1)
  have hp : MeasurePreserving project (rowNoiseLaw d) (γ.prod γ) :=
    measurePreserving_fst.comp ((measurePreserving_prodAssoc γ γ π).symm MeasurableEquiv.prodAssoc)
  change (∫ z, G (project z) ∂rowNoiseLaw d) = _
  rw [← hp.map_eq] at hF
  rw [← integral_map hp.aemeasurable hF.aestronglyMeasurable]
  rw [hp.map_eq] at hF ⊢
  exact integral_prod G hF

/-- Weighting by the inverse product of the two squared radii tilts each chi-square law
from d to d−2 degrees of freedom. This specifies the change of measure for all bounded
continuous joint tests without introducing a density at radius zero. -/
theorem inverse_radius_tilt {d : ℕ} (hd : 2 < d) (f : ℝ × ℝ → ℝ)
    (hc : Continuous f) (hb : ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    (∫ z, proxyWeight z * f (radiusSq z.1, radiusSq z.2.1) ∂rowNoiseLaw d) =
      ((d : ℝ) / (d - 2 : ℝ))^2 *
        ∫ z, f (radiusSq z.1, radiusSq z.2.1) ∂rowNoiseLaw (d - 2) := by
  obtain ⟨C, hC⟩ := hb
  let F (r s : ℝ) := r⁻¹ * s⁻¹ * f (r, s)
  have hmeas (n : ℕ) : Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      f (radiusSq p.1, radiusSq p.2)) := by
    apply hc.comp
    unfold radiusSq
    fun_prop
  have hbound (n : ℕ) (p : (Fin n → ℝ) × (Fin n → ℝ)) :
      ‖f (radiusSq p.1, radiusSq p.2)‖ ≤ C := hC _
  have hinv := integrable_standardPoint_inv_one hd
  have hF : Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) => F (radiusSq p.1) (radiusSq p.2))
      ((standardPointLaw d).prod (standardPointLaw d)) :=
    (hinv.mul_prod hinv).mul_bdd (hmeas d).aestronglyMeasurable (ae_of_all _ (hbound d))
  have hf : Integrable (fun p : (Fin (d - 2) → ℝ) × (Fin (d - 2) → ℝ) =>
      f (radiusSq p.1, radiusSq p.2)) ((standardPointLaw (d - 2)).prod (standardPointLaw (d - 2))) :=
    Integrable.of_bound (hmeas _).aestronglyMeasurable C (ae_of_all _ (hbound _))
  have hw (z : RowNoise d) : proxyWeight z * f (radiusSq z.1, radiusSq z.2.1) =
      (d : ℝ) ^ 2 * F (radiusSq z.1) (radiusSq z.2.1) := by
    have hn {g : Fin d → ℝ} : 0 ≤ radiusSq g := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [proxyWeight, oneLegScale, div_pow, Real.sq_sqrt (mul_nonneg hn hn)]
    rw [inv_div]
    simp only [F, div_eq_mul_inv, _root_.mul_inv_rev]
    ring
  simp_rw [hw]
  rw [integral_const_mul, row_integral_radii F hF, row_integral_radii (fun r s => f (r, s)) hf]
  let G (r : ℝ) := ∫ h, f (r, radiusSq h) ∂standardPointLaw (d - 2)
  let c := 1 / ((d : ℝ) - 2)
  have inner (g : Fin d → ℝ) :
      (∫ h, F (radiusSq g) (radiusSq h) ∂standardPointLaw d) =
        c * ((radiusSq g)⁻¹ * G (radiusSq g)) := by
    simp only [F, mul_assoc]
    rw [integral_const_mul, standardPoint_inv_tilt hd (fun s => f (radiusSq g, s))]
    dsimp only [c, G]
    ring
  simp_rw [inner]
  rw [integral_const_mul, standardPoint_inv_tilt hd G]
  dsimp only [c, G]
  ring

/-- Compute the mean under the tilted law, extending bounded tests by truncation. -/
theorem weightedCenter_oneLeg {d : ℕ} (hd : 2 < d) :
    weightedCenter d = -Real.sqrt (2 / (d : ℝ)) := by
  have hd' : (2 : ℝ) < d := by exact_mod_cast hd
  let γ := standardPointLaw d
  let π : Measure (Fin d → Fin d → ℝ) := Measure.pi fun _ : Fin d => γ
  let D : ℝ := (d : ℝ)^2
  have hfst : MeasurePreserving (fun z : RowNoise d => z.1) (rowNoiseLaw d) γ :=
    measurePreserving_fst
  have hsnd : MeasurePreserving (fun z : RowNoise d => z.2.1) (rowNoiseLaw d) γ :=
    measurePreserving_fst.comp measurePreserving_snd
  have hR1 : ∀ᵐ z ∂rowNoiseLaw d, 0 < radiusSq z.1 :=
    hfst.quasiMeasurePreserving.ae (ae_standardPoint_radius_pos (by omega : 0 < d))
  have hR2 : ∀ᵐ z ∂rowNoiseLaw d, 0 < radiusSq z.2.1 :=
    hsnd.quasiMeasurePreserving.ae (ae_standardPoint_radius_pos (by omega : 0 < d))
  have hw : ∀ᵐ z ∂rowNoiseLaw d,
      proxyWeight z = (D * (radiusSq z.1)⁻¹) * (radiusSq z.2.1)⁻¹ := by
    filter_upwards [hR1, hR2] with z h1 h2
    dsimp [proxyWeight, oneLegScale, D]
    rw [div_pow, Real.sq_sqrt (by positivity : 0 ≤ radiusSq z.1 * radiusSq z.2.1)]
    field_simp [ne_of_gt h1, ne_of_gt h2]
  have hM : (∫ z, proxyWeight z ∂rowNoiseLaw d) = D / ((d : ℝ) - 2)^2 := by
    rw [integral_congr_ae hw]
    change (∫ z, (D * (radiusSq z.1)⁻¹) * (radiusSq z.2.1)⁻¹ ∂γ.prod (γ.prod π)) = _
    have hp : MeasurePreserving (fun q : (Fin d → ℝ) × (Fin d → Fin d → ℝ) => q.1)
        (γ.prod π) γ := measurePreserving_fst
    have hi := integrable_standardPoint_inv_one hd
    have hI : (∫ q : (Fin d → ℝ) × (Fin d → Fin d → ℝ), (radiusSq q.1)⁻¹ ∂γ.prod π) =
        1 / ((d : ℝ) - 2) := by
      calc
        _ = ∫ g, (radiusSq g)⁻¹ ∂(γ.prod π).map (fun q => q.1) :=
          (integral_map hp.aemeasurable (by fun_prop [radiusSq] : Measurable (fun g : Fin d → ℝ => (radiusSq g)⁻¹)).aestronglyMeasurable).symm
        _ = _ := by rw [hp.map_eq]; exact standardPoint_inv_one hd
    rw [integral_prod_mul
      (fun x : Fin d → ℝ => D * (radiusSq x)⁻¹)
      (fun q : (Fin d → ℝ) × (Fin d → Fin d → ℝ) => (radiusSq q.1)⁻¹), hI]
    rw [integral_const_mul, standardPoint_inv_one hd]
    field_simp
  have hn : ∀ᵐ z ∂rowNoiseLaw d, proxyWeight z * proxyT z =
      (D / Real.sqrt (2*d) * ((radiusSq z.1 - d) * (radiusSq z.1)⁻¹)) *
        (radiusSq z.2.1)⁻¹ := by
    filter_upwards [hw] with z hwz
    rw [hwz]
    dsimp [proxyT, traceCoordinate]
    ring
  have hN : (∫ z, proxyWeight z * proxyT z ∂rowNoiseLaw d) =
      D / Real.sqrt (2*d) * (1 - (d : ℝ) / ((d : ℝ)-2)) / ((d : ℝ)-2) := by
    rw [integral_congr_ae hn]
    change (∫ z, (D / Real.sqrt (2*d) * ((radiusSq z.1 - d) * (radiusSq z.1)⁻¹)) *
      (radiusSq z.2.1)⁻¹ ∂γ.prod (γ.prod π)) = _
    have hp : MeasurePreserving (fun q : (Fin d → ℝ) × (Fin d → Fin d → ℝ) => q.1)
        (γ.prod π) γ := measurePreserving_fst
    have hi := integrable_standardPoint_inv_one hd
    have hI : (∫ q : (Fin d → ℝ) × (Fin d → Fin d → ℝ), (radiusSq q.1)⁻¹ ∂γ.prod π) =
        1 / ((d : ℝ) - 2) := by
      calc
        _ = ∫ g, (radiusSq g)⁻¹ ∂(γ.prod π).map (fun q => q.1) :=
          (integral_map hp.aemeasurable (by fun_prop [radiusSq] :
            Measurable (fun g : Fin d → ℝ => (radiusSq g)⁻¹)).aestronglyMeasurable).symm
        _ = _ := by rw [hp.map_eq]; exact standardPoint_inv_one hd
    rw [integral_prod_mul
      (fun x : Fin d → ℝ => D / Real.sqrt (2*d) * ((radiusSq x - d) * (radiusSq x)⁻¹))
      (fun q : (Fin d → ℝ) × (Fin d → Fin d → ℝ) => (radiusSq q.1)⁻¹), hI,
      integral_const_mul]
    have hid : ∀ᵐ g ∂γ, (radiusSq g - d) * (radiusSq g)⁻¹ =
        1 - d * (radiusSq g)⁻¹ := by
      filter_upwards [ae_standardPoint_radius_pos (by omega : 0 < d)] with g hg
      field_simp [ne_of_gt hg]
    rw [integral_congr_ae hid, integral_sub (integrable_const 1) (hi.const_mul (d : ℝ)),
      integral_const_mul, standardPoint_inv_one hd]
    simp
    ring
  rw [weightedCenter, hN, hM]
  have hd2 : (d : ℝ) - 2 ≠ 0 := by linarith
  have hsqrt : Real.sqrt (2*d) = Real.sqrt 2 * Real.sqrt d := Real.sqrt_mul (by norm_num) (d : ℝ)
  have hdiv : Real.sqrt (2 / (d : ℝ)) = Real.sqrt 2 / Real.sqrt d :=
    Real.sqrt_div (by norm_num) (d : ℝ)
  rw [hsqrt, hdiv]
  have hs2 : Real.sqrt (2 : ℝ) ≠ 0 := by positivity
  have hsd : Real.sqrt (d : ℝ) ≠ 0 := by positivity
  dsimp [D]
  field_simp [hd2, hs2, hsd]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private lemma integrable_standardPoint_radius_aux {d : ℕ} :
    Integrable (fun g => radiusSq g) (standardPointLaw d) := by
  have hsq : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) := by
    have h := (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_norm_pow'
    simpa [norm_pow] using h
  unfold radiusSq standardPointLaw
  apply integrable_finsetSum
  intro i _
  exact integrable_comp_eval (μ := fun _ : Fin d => gaussianReal 0 1) hsq

private lemma standardPoint_radius_integral_aux {d : ℕ} :
    (∫ g, radiusSq g ∂standardPointLaw d) = (d : ℝ) := by
  have hsq : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) := by
    have h := (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_norm_pow'
    simpa [norm_pow] using h
  have hmoment : (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1) = 1 := by
    simpa only [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal,
      sub_zero, NNReal.coe_one] using (variance_fun_id_gaussianReal (μ := 0) (v := 1))
  unfold radiusSq standardPointLaw
  rw [integral_finsetSum]
  · simp_rw [integral_comp_eval (μ := fun _ : Fin d => gaussianReal 0 1)
      (by fun_prop : AEStronglyMeasurable (fun x : ℝ => x ^ 2) (gaussianReal 0 1))]
    simp [hmoment]
  · intro i _
    exact integrable_comp_eval (μ := fun _ : Fin d => gaussianReal 0 1) hsq

/-- The unnormalized variance of the standardized trace under the tilted law is d/(d−2). -/
theorem populationLoad_oneLeg {d : ℕ} (hd : 2 < d) :
    populationLoad d = (d : ℝ) / (d - 2 : ℝ) := by
  have hd' : (2 : ℝ) < d := by exact_mod_cast hd
  let γ := standardPointLaw d
  let π : Measure (Fin d → Fin d → ℝ) := Measure.pi fun _ : Fin d => γ
  let D : ℝ := (d : ℝ)^2
  have hfst : MeasurePreserving (fun z : RowNoise d => z.1) (rowNoiseLaw d) γ :=
    measurePreserving_fst
  have hsnd : MeasurePreserving (fun z : RowNoise d => z.2.1) (rowNoiseLaw d) γ :=
    measurePreserving_fst.comp measurePreserving_snd
  have hR1 : ∀ᵐ z ∂rowNoiseLaw d, 0 < radiusSq z.1 :=
    hfst.quasiMeasurePreserving.ae (ae_standardPoint_radius_pos (by omega : 0 < d))
  have hR2 : ∀ᵐ z ∂rowNoiseLaw d, 0 < radiusSq z.2.1 :=
    hsnd.quasiMeasurePreserving.ae (ae_standardPoint_radius_pos (by omega : 0 < d))
  have hw : ∀ᵐ z ∂rowNoiseLaw d,
      proxyWeight z = (D * (radiusSq z.1)⁻¹) * (radiusSq z.2.1)⁻¹ := by
    filter_upwards [hR1, hR2] with z h1 h2
    dsimp [proxyWeight, oneLegScale, D]
    rw [div_pow, Real.sq_sqrt (by positivity : 0 ≤ radiusSq z.1 * radiusSq z.2.1)]
    field_simp [ne_of_gt h1, ne_of_gt h2]
  have hp : MeasurePreserving (fun q : (Fin d → ℝ) × (Fin d → Fin d → ℝ) => q.1)
      (γ.prod π) γ := measurePreserving_fst
  have hi := integrable_standardPoint_inv_one hd
  have hIi : Integrable (fun q : (Fin d → ℝ) × (Fin d → Fin d → ℝ) =>
      (radiusSq q.1)⁻¹) (γ.prod π) := hp.integrable_comp_of_integrable hi
  have hI : (∫ q : (Fin d → ℝ) × (Fin d → Fin d → ℝ), (radiusSq q.1)⁻¹ ∂γ.prod π) =
      1 / ((d : ℝ) - 2) := by
    calc
      _ = ∫ g, (radiusSq g)⁻¹ ∂(γ.prod π).map (fun q => q.1) :=
        (integral_map hp.aemeasurable (by fun_prop [radiusSq] :
          Measurable (fun g : Fin d → ℝ => (radiusSq g)⁻¹)).aestronglyMeasurable).symm
      _ = _ := by rw [hp.map_eq]; exact standardPoint_inv_one hd
  have hM : (∫ z, proxyWeight z ∂rowNoiseLaw d) = D / ((d : ℝ) - 2)^2 := by
    rw [integral_congr_ae hw]
    change (∫ z, (D * (radiusSq z.1)⁻¹) * (radiusSq z.2.1)⁻¹ ∂γ.prod (γ.prod π)) = _
    rw [integral_prod_mul
      (fun x : Fin d → ℝ => D * (radiusSq x)⁻¹)
      (fun q : (Fin d → ℝ) × (Fin d → Fin d → ℝ) => (radiusSq q.1)⁻¹), hI,
      integral_const_mul, standardPoint_inv_one hd]
    field_simp
  have hMi : Integrable proxyWeight (rowNoiseLaw d) := by
    apply (integrable_congr hw).mpr
    exact (hi.const_mul D).mul_prod hIi
  have hRi : Integrable (fun g => radiusSq g) γ := integrable_standardPoint_radius_aux
  have hR : (∫ g, radiusSq g ∂γ) = (d : ℝ) := standardPoint_radius_integral_aux
  have hq : ∀ᵐ z ∂rowNoiseLaw d, proxyWeight z * proxyT z^2 =
      (D / (2*d) * ((radiusSq z.1 - d)^2 * (radiusSq z.1)⁻¹)) *
        (radiusSq z.2.1)⁻¹ := by
    filter_upwards [hw, hR1, hR2] with z hwz h1 h2
    rw [hwz]
    dsimp [proxyT, traceCoordinate]
    rw [div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2*d)]
    field_simp [ne_of_gt h1, ne_of_gt h2]
  have hqi : ∀ᵐ g ∂γ, (radiusSq g - d)^2 * (radiusSq g)⁻¹ =
      radiusSq g - 2*d + d^2 * (radiusSq g)⁻¹ := by
    filter_upwards [ae_standardPoint_radius_pos (by omega : 0 < d)] with g hg
    field_simp [ne_of_gt hg]
    ring
  have hQi : Integrable (fun z => proxyWeight z * proxyT z^2) (rowNoiseLaw d) := by
    apply (integrable_congr hq).mpr
    change Integrable (fun z : RowNoise d => _ * (radiusSq z.2.1)⁻¹) (γ.prod (γ.prod π))
    have hf : Integrable (fun x : Fin d → ℝ =>
        D / (2*d) * ((radiusSq x - d)^2 * (radiusSq x)⁻¹)) γ := by
      apply Integrable.const_mul
      apply (integrable_congr hqi).mpr
      exact (hRi.sub (integrable_const (2*(d : ℝ)))).add (hi.const_mul ((d : ℝ)^2))
    exact hf.mul_prod hIi
  have hIstd : (∫ g, (radiusSq g)⁻¹ ∂γ) = 1 / ((d : ℝ)-2) := by
    exact standardPoint_inv_one hd
  have hconst : (∫ _g : Fin d → ℝ, (d : ℝ) ∂γ) = (d : ℝ) := by simp
  have hprod : (∫ g : Fin d → ℝ, (d : ℝ)^2 * (radiusSq g)⁻¹ ∂γ) =
      (d : ℝ)^2 * (1 / ((d : ℝ)-2)) := by rw [integral_const_mul, hIstd]
  have hQ : (∫ z, proxyWeight z * proxyT z^2 ∂rowNoiseLaw d) = D / ((d : ℝ)-2)^2 := by
    rw [integral_congr_ae hq]
    change (∫ z, (D / (2*d) * ((radiusSq z.1 - d)^2 * (radiusSq z.1)⁻¹)) *
      (radiusSq z.2.1)⁻¹ ∂γ.prod (γ.prod π)) = _
    rw [integral_prod_mul
      (fun x : Fin d → ℝ => D / (2*d) * ((radiusSq x - d)^2 * (radiusSq x)⁻¹))
      (fun q : (Fin d → ℝ) × (Fin d → Fin d → ℝ) => (radiusSq q.1)⁻¹), hI,
      integral_const_mul, integral_congr_ae hqi,
      integral_add (f := fun g => radiusSq g - 2*(d : ℝ))
        (g := fun g => (d : ℝ)^2 * (radiusSq g)⁻¹)
        (hRi.sub (integrable_const (2*(d : ℝ)))) (hi.const_mul ((d : ℝ)^2)),
      integral_sub hRi (integrable_const (2*(d : ℝ))), hR, integral_const_mul, hconst, hprod]
    simp
    dsimp [D]
    field_simp
    ring
  have hn : ∀ᵐ z ∂rowNoiseLaw d, proxyWeight z * proxyT z =
      (D / Real.sqrt (2*d) * ((radiusSq z.1 - d) * (radiusSq z.1)⁻¹)) *
        (radiusSq z.2.1)⁻¹ := by
    filter_upwards [hw] with z hwz
    rw [hwz]
    dsimp [proxyT, traceCoordinate]
    ring
  have hni : ∀ᵐ g ∂γ, (radiusSq g - d) * (radiusSq g)⁻¹ =
      1 - d * (radiusSq g)⁻¹ := by
    filter_upwards [ae_standardPoint_radius_pos (by omega : 0 < d)] with g hg
    field_simp [ne_of_gt hg]
  have hNi : Integrable (fun z => proxyWeight z * proxyT z) (rowNoiseLaw d) := by
    apply (integrable_congr hn).mpr
    change Integrable (fun z : RowNoise d => _ * (radiusSq z.2.1)⁻¹) (γ.prod (γ.prod π))
    have hf : Integrable (fun x : Fin d → ℝ =>
        D / Real.sqrt (2*d) * ((radiusSq x - d) * (radiusSq x)⁻¹)) γ := by
      apply Integrable.const_mul
      apply (integrable_congr hni).mpr
      exact (integrable_const 1).sub (hi.const_mul (d : ℝ))
    exact hf.mul_prod hIi
  have hN : (∫ z, proxyWeight z * proxyT z ∂rowNoiseLaw d) =
      weightedCenter d * (D / ((d : ℝ)-2)^2) := by
    have hd2 : (d : ℝ) - 2 ≠ 0 := by linarith
    have hM0 : D / ((d : ℝ)-2)^2 ≠ 0 := by
      dsimp [D]
      positivity
    rw [weightedCenter, hM]
    exact (div_mul_cancel₀ (∫ z, proxyWeight z * proxyT z ∂rowNoiseLaw d) hM0).symm
  rw [populationLoad]
  have hdecomp (z : RowNoise d) : traceEnergy z =
      proxyWeight z * proxyT z^2 - 2 * weightedCenter d * (proxyWeight z * proxyT z) +
        (weightedCenter d)^2 * proxyWeight z := by
    dsimp [traceEnergy]
    ring
  simp_rw [hdecomp]
  rw [integral_add (f := fun z => proxyWeight z * proxyT z^2 -
        2 * weightedCenter d * (proxyWeight z * proxyT z))
      (g := fun z => (weightedCenter d)^2 * proxyWeight z)
      (hQi.sub (hNi.const_mul (2 * weightedCenter d))) (hMi.const_mul ((weightedCenter d)^2)),
    integral_sub hQi (hNi.const_mul (2 * weightedCenter d)), integral_const_mul,
    integral_const_mul, hN, hM, hQ]
  have hsqrt : 0 ≤ 2 / (d : ℝ) := by positivity
  have hcs : (weightedCenter d)^2 = 2 / (d : ℝ) := by
    rw [weightedCenter_oneLeg hd, neg_sq, Real.sq_sqrt hsqrt]
  rw [show D / ((d : ℝ)-2)^2 - 2 * weightedCenter d *
      (weightedCenter d * (D / ((d : ℝ)-2)^2)) +
      weightedCenter d^2 * (D / ((d : ℝ)-2)^2) =
      (D / ((d : ℝ)-2)^2) * (1-(weightedCenter d)^2) by ring, hcs]
  dsimp [D]
  field_simp

/-- Calibration against the earlier surrogate with both length factors from the same g. -/
def fullWeightedLoad (d : ℕ) : ℝ :=
  let w := fun z : RowNoise d => ((fullRadialScale d (radiusSq z.1))^2)⁻¹
  let r := (∫ z, w z * proxyT z ∂rowNoiseLaw d) / ∫ z, w z ∂rowNoiseLaw d
  ∫ z, w z * (proxyT z - r)^2 ∂rowNoiseLaw d

private lemma fullLoad_arithmetic {C : ℝ} {d : ℝ} (hC : 0 < C)
    (hCdef : C = d * (d + 2)) (hd : 4 < d) :
    let M := C / ((d - 2) * (d - 4))
    let N := C / Real.sqrt (2 * d) * (1 / (d - 2) - d / ((d - 2) * (d - 4)))
    let V := C / (2 * d) * (1 - 2 * d / (d - 2) + d^2 / ((d - 2) * (d - 4)))
    V - 2 * (N / M) * N + (N / M)^2 * M = (d + 2) / (d - 2) := by
  dsimp
  rw [hCdef]
  have hd2 : d - 2 ≠ 0 := by linarith
  have hd4 : d - 4 ≠ 0 := by linarith
  have hC0 : C ≠ 0 := ne_of_gt hC
  have hsqrt : Real.sqrt (2 * d) ≠ 0 := by positivity
  field_simp [hd2, hd4, hC0, hsqrt]
  rw [show Real.sqrt (d * 2) ^ 2 = 2 * d by
    rw [show d * 2 = 2 * d by ring]
    exact Real.sq_sqrt (by positivity)]
  ring

/-- Full radial weighting tilts by R⁻². Its total mass and mean exist for d>4. -/
theorem fullWeightedLoad_eq {d : ℕ} (hd : 4 < d) :
    fullWeightedLoad d = ((d : ℝ) + 2) / ((d : ℝ) - 2) := by
  let C := (d : ℝ) * ((d : ℝ) + 2)
  let w := fun z : RowNoise d => ((fullRadialScale d (radiusSq z.1)) ^ 2)⁻¹
  let T : RowNoise d → ℝ := proxyT
  have hd' : (4 : ℝ) < d := by exact_mod_cast hd
  have hC : 0 < C := by dsimp [C]; positivity
  have hfst : MeasurePreserving (fun z : RowNoise d => z.1) (rowNoiseLaw d) (standardPointLaw d) :=
    measurePreserving_fst
  -- The full-radial weight uses only the first Gaussian vector.
  have first_marginal (f : (Fin d → ℝ) → ℝ) :
      (∫ z, f z.1 ∂rowNoiseLaw d) = ∫ g, f g ∂standardPointLaw d := by
    simp [rowNoiseLaw, integral_fun_fst]
  have hI := (first_marginal (fun g => (radiusSq g)⁻¹)).trans
    (standardPoint_inv_one (by omega : 2 < d))
  have hA := (first_marginal (fun g => (radiusSq g ^ 2)⁻¹)).trans (standardPoint_inv_two hd)
  have hIi : Integrable (fun z => (radiusSq z.1)⁻¹) (rowNoiseLaw d) :=
    (integrable_standardPoint_inv_one (by omega : 2 < d)).comp_fst _
  have hAi : Integrable (fun z => (radiusSq z.1 ^ 2)⁻¹) (rowNoiseLaw d) :=
    (integrable_standardPoint_inv_two hd).comp_fst _
  have hR : ∀ᵐ z ∂rowNoiseLaw d, 0 < radiusSq z.1 :=
    hfst.quasiMeasurePreserving.ae (ae_standardPoint_radius_pos (by omega : 0 < d))
  have hw (z : RowNoise d) : w z = C * (radiusSq z.1 ^ 2)⁻¹ := by
    dsimp [w, fullRadialScale, C]
    rw [div_pow, inv_div, Real.sq_sqrt (by positivity : 0 ≤ (d : ℝ) * (d + 2))]
    ring
  have hM : (∫ z, w z ∂rowNoiseLaw d) = C / (((d : ℝ) - 2) * ((d : ℝ) - 4)) := by
    simp_rw [hw]
    rw [integral_const_mul, hA]
    ring
  have hMi : Integrable w (rowNoiseLaw d) := by
    rw [show w = (fun z : RowNoise d => C * (radiusSq z.1 ^ 2)⁻¹) from funext hw]
    exact hAi.const_mul C
  have hNid : ∀ᵐ z ∂rowNoiseLaw d, w z * T z =
      C / Real.sqrt (2 * d) * ((radiusSq z.1)⁻¹ - d * (radiusSq z.1 ^ 2)⁻¹) := by
    filter_upwards [hR] with z hz
    rw [hw]
    dsimp [T, proxyT, traceCoordinate]
    field_simp [ne_of_gt hz]
  have hNi : Integrable (fun z => w z * T z) (rowNoiseLaw d) := by
    have h := (hIi.sub (hAi.const_mul (d : ℝ))).const_mul (C / Real.sqrt (2 * d))
    exact (integrable_congr hNid).mpr h
  have hN : (∫ z, w z * T z ∂rowNoiseLaw d) =
      C / Real.sqrt (2 * d) *
        (1 / ((d : ℝ) - 2) - (d : ℝ) / (((d : ℝ) - 2) * ((d : ℝ) - 4))) := by
    rw [integral_congr_ae hNid, integral_const_mul, integral_sub hIi (hAi.const_mul (d : ℝ)),
      hI, integral_const_mul, hA]
    ring
  have hVid : ∀ᵐ z ∂rowNoiseLaw d, w z * T z ^ 2 = C / (2 * d) *
      (1 - 2 * d * (radiusSq z.1)⁻¹ + (d : ℝ) ^ 2 * (radiusSq z.1 ^ 2)⁻¹) := by
    filter_upwards [hR] with z hz
    rw [hw]
    dsimp [T, proxyT, traceCoordinate]
    rw [div_pow, Real.sq_sqrt (by positivity)]
    field_simp [ne_of_gt hz]
    ring
  have hVi : Integrable (fun z => w z * T z ^ 2) (rowNoiseLaw d) := by
    have hterm := ((integrable_const (1 : ℝ)).sub (hIi.const_mul (2 * d))).add
      (hAi.const_mul ((d : ℝ) ^ 2))
    have hscaled := hterm.const_mul (C / (2 * d))
    exact (integrable_congr hVid).mpr hscaled
  have hV : (∫ z, w z * T z ^ 2 ∂rowNoiseLaw d) = C / (2 * d) *
      (1 - 2 * d / ((d : ℝ) - 2) + (d : ℝ) ^ 2 / (((d : ℝ) - 2) * ((d : ℝ) - 4))) := by
    rw [integral_congr_ae hVid, integral_const_mul]
    have hlin : Integrable (fun z => 1 - 2 * d * (radiusSq z.1)⁻¹) (rowNoiseLaw d) :=
      (integrable_const (1 : ℝ)).sub (hIi.const_mul (2 * d))
    rw [integral_add hlin (hAi.const_mul ((d : ℝ) ^ 2)),
      integral_sub (integrable_const (1 : ℝ)) (hIi.const_mul (2 * d)),
      integral_const_mul, integral_const_mul, integral_const, hI, hA]
    simp only [probReal_univ, one_smul, div_eq_mul_inv, one_mul]
  let r := (∫ z, w z * T z ∂rowNoiseLaw d) / ∫ z, w z ∂rowNoiseLaw d
  change (∫ z, w z * (T z - r) ^ 2 ∂rowNoiseLaw d) = _
  have hexpand (z : RowNoise d) : w z * (T z - r) ^ 2 =
      w z * T z ^ 2 - (2 * r) * (w z * T z) + r ^ 2 * w z := by ring
  simp_rw [hexpand]
  calc
    _ = (∫ z, w z * T z ^ 2 - (2 * r) * (w z * T z) ∂rowNoiseLaw d) +
        ∫ z, r ^ 2 * w z ∂rowNoiseLaw d :=
      integral_add (hVi.sub (hNi.const_mul (2 * r))) (hMi.const_mul (r ^ 2))
    _ = _ := by
      rw [integral_sub hVi (hNi.const_mul (2 * r)), integral_const_mul, integral_const_mul]
      dsimp only [r]
      rw [hN, hM, hV]
      exact fullLoad_arithmetic hC rfl hd'

/-- Half the *excess weighted trace variance* is an exact finite-dimensional identity.
The center shifts themselves obey the ratio only to first order in d. -/
theorem oneLeg_excess_eq_half_full {d : ℕ} (hd : 4 < d) :
    populationLoad d - 1 = (fullWeightedLoad d - 1) / 2 := by
  rw [fullWeightedLoad_eq hd, populationLoad_oneLeg (by omega)]
  have h : (4 : ℝ) < d := by exact_mod_cast hd
  field_simp [show (d : ℝ)-2 ≠ 0 by linarith]
  ring

private lemma oneLeg_centered_fourth_identity {d : ℕ} (hd : 2 < d) :
    ∀ᵐ z ∂rowNoiseLaw d, proxyWeight z^2 * (proxyT z-weightedCenter d)^4 =
      ((d : ℝ)^4/(4*(d : ℝ)^2) *
        ((radiusSq z.1-((d : ℝ)-2))^4 * (radiusSq z.1^2)⁻¹)) *
        (radiusSq z.2.1^2)⁻¹ := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hr := weightedCenter_oneLeg (d := d) (by omega)
  let γ := standardPointLaw d
  have hfst : MeasurePreserving (fun z : RowNoise d => z.1) (rowNoiseLaw d) γ :=
    measurePreserving_fst
  have hsnd : MeasurePreserving (fun z : RowNoise d => z.2.1) (rowNoiseLaw d) γ :=
    measurePreserving_fst.comp measurePreserving_snd
  have hR1 : ∀ᵐ z ∂rowNoiseLaw d, 0 < radiusSq z.1 :=
    hfst.quasiMeasurePreserving.ae (ae_standardPoint_radius_pos (by omega : 0 < d))
  have hR2 : ∀ᵐ z ∂rowNoiseLaw d, 0 < radiusSq z.2.1 :=
    hsnd.quasiMeasurePreserving.ae (ae_standardPoint_radius_pos (by omega : 0 < d))
  have hsqrt : Real.sqrt (2 / (d : ℝ)) = 2 / Real.sqrt (2*d) := by
    rw [Real.sqrt_div (by norm_num) (d : ℝ), Real.sqrt_mul (by norm_num) (d : ℝ)]
    have hs2 : Real.sqrt (2 : ℝ) ≠ 0 := by positivity
    have hsd : Real.sqrt (d : ℝ) ≠ 0 := by positivity
    field_simp [hs2, hsd]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hY (z : RowNoise d) : proxyT z - weightedCenter d =
      (radiusSq z.1 - ((d : ℝ)-2)) / Real.sqrt (2*d) := by
    rw [hr, hsqrt]
    dsimp [proxyT, traceCoordinate]
    ring
  filter_upwards [hR1, hR2] with z h1 h2
  have hw : proxyWeight z =
      ((d : ℝ)^2 * (radiusSq z.1)⁻¹) * (radiusSq z.2.1)⁻¹ := by
    dsimp [proxyWeight, oneLegScale]
    rw [div_pow, Real.sq_sqrt (by positivity : 0 ≤ radiusSq z.1 * radiusSq z.2.1)]
    field_simp [ne_of_gt h1, ne_of_gt h2]
  rw [hY, hw, div_pow,
    show Real.sqrt (2*(d : ℝ))^4 = (Real.sqrt (2*(d : ℝ))^2)^2 by ring,
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2*d)]
  field_simp [ne_of_gt h1, ne_of_gt h2]
  ring

private lemma standardPoint_radius_sq_sub_linear {d : ℕ} (hd : 4 < d) :
    (∫ g, radiusSq g^2 - (4*((d : ℝ)-2))*radiusSq g ∂standardPointLaw d) =
      (d : ℝ)*((d : ℝ)+2) - 4*((d : ℝ)-2)*(d : ℝ) := by
  have hRi : Integrable (fun g => radiusSq g) (standardPointLaw d) :=
    integrable_standardPoint_radius_aux
  have hR2i : Integrable (fun g => (radiusSq g)^2) (standardPointLaw d) :=
    integrable_standardPoint_radius_sq (by omega)
  rw [integral_sub hR2i (hRi.const_mul (4*((d : ℝ)-2))), integral_const_mul,
    standardPoint_radius_sq (by omega), standardPoint_radius_integral_aux]

private lemma standardPoint_fourth_head_add_const {d : ℕ} (hd : 4 < d) :
    (∫ g, ((radiusSq g^2 - (4*((d : ℝ)-2))*radiusSq g) + 6*((d : ℝ)-2)^2)
      ∂standardPointLaw d) =
      (d : ℝ)*((d : ℝ)+2) - 4*((d : ℝ)-2)*(d : ℝ) + 6*((d : ℝ)-2)^2 := by
  have hRi : Integrable (fun g => radiusSq g) (standardPointLaw d) :=
    integrable_standardPoint_radius_aux
  have hR2i : Integrable (fun g => (radiusSq g)^2) (standardPointLaw d) :=
    integrable_standardPoint_radius_sq (by omega)
  rw [integral_add (f := fun g => radiusSq g^2 - (4*((d : ℝ)-2))*radiusSq g)
    (g := fun _ => 6*((d : ℝ)-2)^2) (hR2i.sub (hRi.const_mul (4*((d : ℝ)-2))))
    (integrable_const (6*((d : ℝ)-2)^2)), standardPoint_radius_sq_sub_linear hd]
  simp

private lemma standardPoint_fourth_head_add_integrable {d : ℕ} (hd : 4 < d) :
    Integrable (fun g => (radiusSq g^2 - (4*((d : ℝ)-2))*radiusSq g) +
      6*((d : ℝ)-2)^2) (standardPointLaw d) := by
  have hRi : Integrable (fun g => radiusSq g) (standardPointLaw d) :=
    integrable_standardPoint_radius_aux
  have hR2i : Integrable (fun g => (radiusSq g)^2) (standardPointLaw d) :=
    integrable_standardPoint_radius_sq (by omega)
  exact (hR2i.sub (hRi.const_mul (4*((d : ℝ)-2)))).add
    (integrable_const (6*((d : ℝ)-2)^2))

private lemma standardPoint_fourth_head_integrable {d : ℕ} (hd : 4 < d) :
    Integrable (fun g => ((radiusSq g^2 - (4*((d : ℝ)-2))*radiusSq g) +
      6*((d : ℝ)-2)^2) - (4*((d : ℝ)-2)^3)*(radiusSq g)⁻¹)
      (standardPointLaw d) := by
  have hi1 := integrable_standardPoint_inv_one (by omega : 2 < d)
  have hRi : Integrable (fun g => radiusSq g) (standardPointLaw d) :=
    integrable_standardPoint_radius_aux
  have hR2i : Integrable (fun g => (radiusSq g)^2) (standardPointLaw d) :=
    integrable_standardPoint_radius_sq (by omega)
  exact ((hR2i.sub (hRi.const_mul (4*((d : ℝ)-2)))).add
    (integrable_const (6*((d : ℝ)-2)^2))).sub
    (hi1.const_mul (4*((d : ℝ)-2)^3))

private lemma standardPoint_fourth_inverse_two_head {d : ℕ} (hd : 4 < d) :
    (∫ g, ((radiusSq g^2 - (4*((d : ℝ)-2))*radiusSq g) + 6*((d : ℝ)-2)^2) -
      (4*((d : ℝ)-2)^3)*(radiusSq g)⁻¹ ∂standardPointLaw d) =
      (d : ℝ)*((d : ℝ)+2) - 4*((d : ℝ)-2)*(d : ℝ) + 6*((d : ℝ)-2)^2 -
        4*((d : ℝ)-2)^3*(1/((d : ℝ)-2)) := by
  let γ := standardPointLaw d
  let k : ℝ := (d : ℝ)-2
  have hi1 := integrable_standardPoint_inv_one (by omega : 2 < d)
  change (∫ g, ((radiusSq g^2 - (4*k)*radiusSq g) + 6*k^2) -
    (4*k^3)*(radiusSq g)⁻¹ ∂γ) = _
  rw [integral_sub (f := fun g => (radiusSq g^2 - (4*k)*radiusSq g) + 6*k^2)
    (g := fun g => (4*k^3)*(radiusSq g)⁻¹)
    (by simpa only [k] using standardPoint_fourth_head_add_integrable hd)
    (hi1.const_mul (4*k^3))]
  rw [show (∫ g, ((radiusSq g^2 - (4*k)*radiusSq g) + 6*k^2) ∂γ) = _ by
    simpa only [γ, k] using standardPoint_fourth_head_add_const hd,
    integral_const_mul, show (∫ g, (radiusSq g)⁻¹ ∂γ) = 1/k by
      exact standardPoint_inv_one (by omega)]

private lemma standardPoint_fourth_inverse_two_expanded {d : ℕ} (hd : 4 < d) :
    (∫ g, (((radiusSq g^2 - (4*((d : ℝ)-2))*radiusSq g) + 6*((d : ℝ)-2)^2) -
      (4*((d : ℝ)-2)^3)*(radiusSq g)⁻¹) + ((d : ℝ)-2)^4*(radiusSq g^2)⁻¹
      ∂standardPointLaw d) =
      (d : ℝ)*((d : ℝ)+2) - 4*((d : ℝ)-2)*(d : ℝ) + 6*((d : ℝ)-2)^2 -
        4*((d : ℝ)-2)^3*(1/((d : ℝ)-2)) +
        ((d : ℝ)-2)^4*(1/(((d : ℝ)-2)*((d : ℝ)-4))) := by
  let k : ℝ := (d : ℝ)-2
  let n : ℝ := (d : ℝ)-4
  have hi1 := integrable_standardPoint_inv_one (by omega : 2 < d)
  have hi2 := integrable_standardPoint_inv_two hd
  rw [integral_add (f := fun g => ((radiusSq g^2 - (4*k)*radiusSq g) + 6*k^2) -
    (4*k^3)*(radiusSq g)⁻¹) (g := fun g => k^4*(radiusSq g^2)⁻¹)
    (by simpa only [k] using standardPoint_fourth_head_integrable hd)
    (hi2.const_mul (k^4)),
    show (∫ g, ((radiusSq g^2 - (4*k)*radiusSq g) + 6*k^2) -
      (4*k^3)*(radiusSq g)⁻¹ ∂standardPointLaw d) = _ by
        simpa only [k, n] using standardPoint_fourth_inverse_two_head hd,
    integral_const_mul, standardPoint_inv_two hd]

private lemma standardPoint_fourth_inverse_two {d : ℕ} (hd : 4 < d) :
    (∫ g, (radiusSq g-((d : ℝ)-2))^4 * (radiusSq g^2)⁻¹ ∂standardPointLaw d) =
      (d : ℝ)*((d : ℝ)+2) - 4*((d : ℝ)-2)*(d : ℝ) + 6*((d : ℝ)-2)^2 -
        4*((d : ℝ)-2)^3*(1/((d : ℝ)-2)) +
        ((d : ℝ)-2)^4*(1/(((d : ℝ)-2)*((d : ℝ)-4))) := by
  have hPid : ∀ᵐ g ∂standardPointLaw d, (radiusSq g-((d : ℝ)-2))^4 * (radiusSq g^2)⁻¹ =
      (((radiusSq g^2 - (4*((d : ℝ)-2))*radiusSq g) + 6*((d : ℝ)-2)^2) -
        (4*((d : ℝ)-2)^3)*(radiusSq g)⁻¹) + ((d : ℝ)-2)^4*(radiusSq g^2)⁻¹ := by
    filter_upwards [ae_standardPoint_radius_pos (by omega : 0 < d)] with g hg
    field_simp [ne_of_gt hg]
    ring
  rw [integral_congr_ae hPid]
  exact standardPoint_fourth_inverse_two_expanded hd

private lemma oneLeg_fourth_moment {d : ℕ} (hd : 4 < d) :
    Integrable (fun z : RowNoise d => proxyWeight z^2 * (proxyT z-weightedCenter d)^4)
      (rowNoiseLaw d) ∧
    (∫ z, proxyWeight z^2 * (proxyT z-weightedCenter d)^4 ∂rowNoiseLaw d) =
      (d : ℝ)^2*(3*((d : ℝ)-4)^2+8*((d : ℝ)-4)+4) /
        (((d : ℝ)-2)^2*((d : ℝ)-4)^2) := by
  have hr := weightedCenter_oneLeg (d := d) (by omega)
  have hd' : (4 : ℝ) < d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  have hk : (d : ℝ)-2 ≠ 0 := by linarith
  have hn : (d : ℝ)-4 ≠ 0 := by linarith
  let γ := standardPointLaw d
  let π : Measure (Fin d → Fin d → ℝ) := Measure.pi fun _ : Fin d => γ
  let D : ℝ := (d : ℝ)^2
  let k : ℝ := (d : ℝ)-2
  let n : ℝ := (d : ℝ)-4
  have hfst : MeasurePreserving (fun z : RowNoise d => z.1) (rowNoiseLaw d) γ :=
    measurePreserving_fst
  have hsnd : MeasurePreserving (fun z : RowNoise d => z.2.1) (rowNoiseLaw d) γ :=
    measurePreserving_fst.comp measurePreserving_snd
  have hR1 : ∀ᵐ z ∂rowNoiseLaw d, 0 < radiusSq z.1 :=
    hfst.quasiMeasurePreserving.ae (ae_standardPoint_radius_pos (by omega : 0 < d))
  have hR2 : ∀ᵐ z ∂rowNoiseLaw d, 0 < radiusSq z.2.1 :=
    hsnd.quasiMeasurePreserving.ae (ae_standardPoint_radius_pos (by omega : 0 < d))
  have hw : ∀ᵐ z ∂rowNoiseLaw d,
      proxyWeight z = (D * (radiusSq z.1)⁻¹) * (radiusSq z.2.1)⁻¹ := by
    filter_upwards [hR1, hR2] with z h1 h2
    dsimp [proxyWeight, oneLegScale, D]
    rw [div_pow, Real.sq_sqrt (by positivity : 0 ≤ radiusSq z.1 * radiusSq z.2.1)]
    field_simp [ne_of_gt h1, ne_of_gt h2]
  have hsqrt : Real.sqrt (2 / (d : ℝ)) = 2 / Real.sqrt (2*d) := by
    rw [Real.sqrt_div (by norm_num) (d : ℝ), Real.sqrt_mul (by norm_num) (d : ℝ)]
    have hs2 : Real.sqrt (2 : ℝ) ≠ 0 := by positivity
    have hsd : Real.sqrt (d : ℝ) ≠ 0 := by positivity
    field_simp [hs2, hsd]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hY (z : RowNoise d) : proxyT z - weightedCenter d =
      (radiusSq z.1 - k) / Real.sqrt (2*d) := by
    rw [hr, hsqrt]
    dsimp [proxyT, traceCoordinate, k]
    ring
  have hp : MeasurePreserving (fun q : (Fin d → ℝ) × (Fin d → Fin d → ℝ) => q.1)
      (γ.prod π) γ := measurePreserving_fst
  have hi1 := integrable_standardPoint_inv_one (by omega : 2 < d)
  have hi2 := integrable_standardPoint_inv_two hd
  have hi2' : Integrable (fun q : (Fin d → ℝ) × (Fin d → Fin d → ℝ) =>
      (radiusSq q.1^2)⁻¹) (γ.prod π) := hp.integrable_comp_of_integrable hi2
  have hI2 : (∫ q : (Fin d → ℝ) × (Fin d → Fin d → ℝ), (radiusSq q.1^2)⁻¹ ∂γ.prod π) =
      1 / (k*n) := by
    calc
      _ = ∫ g, (radiusSq g^2)⁻¹ ∂(γ.prod π).map (fun q => q.1) :=
        (integral_map hp.aemeasurable (by fun_prop [radiusSq] :
          Measurable (fun g : Fin d → ℝ => (radiusSq g^2)⁻¹)).aestronglyMeasurable).symm
      _ = _ := by rw [hp.map_eq]; exact standardPoint_inv_two hd
  have hPid : ∀ᵐ g ∂γ, (radiusSq g-k)^4 * (radiusSq g^2)⁻¹ =
      (((radiusSq g^2 - (4*k)*radiusSq g) + 6*k^2) - (4*k^3)*(radiusSq g)⁻¹) +
        k^4*(radiusSq g^2)⁻¹ := by
    filter_upwards [ae_standardPoint_radius_pos (by omega : 0 < d)] with g hg
    field_simp [ne_of_gt hg]
    ring
  have hRi : Integrable (fun g => radiusSq g) γ := integrable_standardPoint_radius_aux
  have hR : (∫ g, radiusSq g ∂γ) = (d : ℝ) := standardPoint_radius_integral_aux
  have hR2i : Integrable (fun g => (radiusSq g)^2) γ :=
    integrable_standardPoint_radius_sq (by omega)
  have hR2val : (∫ g, (radiusSq g)^2 ∂γ) = (d : ℝ)*((d : ℝ)+2) :=
    standardPoint_radius_sq (by omega)
  have hPi : Integrable (fun g =>
      (((radiusSq g^2 - (4*k)*radiusSq g) + 6*k^2) - (4*k^3)*(radiusSq g)⁻¹) +
        k^4*(radiusSq g^2)⁻¹) γ :=
    (((hR2i.sub (hRi.const_mul (4*k))).add (integrable_const (6*k^2))).sub
      (hi1.const_mul (4*k^3))).add (hi2.const_mul (k^4))
  have hA : (∫ g, (radiusSq g-k)^4 * (radiusSq g^2)⁻¹ ∂γ) =
      (d : ℝ)*((d : ℝ)+2) - 4*k*(d : ℝ) + 6*k^2 - 4*k^3*(1/k) +
        k^4*(1/(k*n)) := by
    simpa only [k, n, γ] using standardPoint_fourth_inverse_two hd
  have hE4 : ∀ᵐ z ∂rowNoiseLaw d, proxyWeight z^2 * (proxyT z-weightedCenter d)^4 =
      (D^2/(4*(d : ℝ)^2) * ((radiusSq z.1-k)^4 * (radiusSq z.1^2)⁻¹)) *
        (radiusSq z.2.1^2)⁻¹ := by
    filter_upwards [oneLeg_centered_fourth_identity (d := d) (by omega)] with z hz
    dsimp [D, k]
    convert hz using 1 <;> ring
  have hQ4i : Integrable (fun z => proxyWeight z^2 * (proxyT z-weightedCenter d)^4)
      (rowNoiseLaw d) := by
    apply (integrable_congr hE4).mpr
    change Integrable (fun z : RowNoise d => _ * (radiusSq z.2.1^2)⁻¹) (γ.prod (γ.prod π))
    exact (((integrable_congr hPid).mpr hPi).const_mul
      (D^2/(4*(d : ℝ)^2))).mul_prod hi2'
  have hQ4 : (∫ z, proxyWeight z^2 * (proxyT z-weightedCenter d)^4 ∂rowNoiseLaw d) =
      (d : ℝ)^2*(3*n^2+8*n+4)/(k^2*n^2) := by
    rw [integral_congr_ae hE4]
    change (∫ z, (D^2/(4*(d : ℝ)^2) * ((radiusSq z.1-k)^4 * (radiusSq z.1^2)⁻¹)) *
      (radiusSq z.2.1^2)⁻¹ ∂γ.prod (γ.prod π)) = _
    rw [integral_prod_mul
      (fun g : Fin d → ℝ => D^2/(4*(d : ℝ)^2) * ((radiusSq g-k)^4 * (radiusSq g^2)⁻¹))
      (fun q : (Fin d → ℝ) × (Fin d → Fin d → ℝ) => (radiusSq q.1^2)⁻¹),
      hI2, integral_const_mul, hA]
    dsimp [D, k, n]
    field_simp [hk, hn, hd0]
    ring
  exact ⟨hQ4i, hQ4⟩

/-- Finite-dimensional fourth-moment calculation. The extra inverse-radius randomness
is essential to the coefficient. -/
theorem energyVariance_oneLeg {d : ℕ} (hd : 4 < d) :
    energyVariance d =
      2 * (d : ℝ)^2 * ((d : ℝ)^2 - 4*d + 2) /
        ((d - 2 : ℝ)^2 * (d - 4 : ℝ)^2) := by
  have hν := populationLoad_oneLeg (d := d) (by omega)
  have hr := weightedCenter_oneLeg (d := d) (by omega)
  have hd' : (4 : ℝ) < d := by exact_mod_cast hd
  have hk : (d : ℝ)-2 ≠ 0 := by linarith
  have hn : (d : ℝ)-4 ≠ 0 := by linarith
  have hQ := oneLeg_fourth_moment hd
  have hQ4i := hQ.1
  have hQ4 := hQ.2
  have hE2eq (z : RowNoise d) : (proxyWeight z * (proxyT z-weightedCenter d)^2)^2 =
      proxyWeight z^2 * (proxyT z-weightedCenter d)^4 := by ring
  have hE2i : Integrable (fun z => (proxyWeight z * (proxyT z-weightedCenter d)^2)^2)
      (rowNoiseLaw d) := (integrable_congr (Eventually.of_forall hE2eq)).mpr hQ4i
  have hEm : AEStronglyMeasurable (@traceEnergy d) (rowNoiseLaw d) := by
    unfold traceEnergy proxyWeight proxyT oneLegScale traceCoordinate radiusSq
    fun_prop
  have hEi : Integrable (@traceEnergy d) (rowNoiseLaw d) :=
    ((memLp_two_iff_integrable_sq hEm).mpr hE2i).integrable (by norm_num)
  have hLoad : (∫ z, traceEnergy z ∂rowNoiseLaw d) = (d : ℝ)/((d : ℝ)-2) := by
    simpa only [populationLoad] using hν
  have hexpand (z : RowNoise d) : (traceEnergy z-populationLoad d)^2 =
      traceEnergy z^2 - (2*populationLoad d)*traceEnergy z + (populationLoad d)^2 := by ring
  simp_rw [energyVariance, hexpand]
  rw [integral_add (f := fun z => traceEnergy z^2 - (2*populationLoad d)*traceEnergy z)
    (g := fun _ => (populationLoad d)^2)
    (hE2i.sub (hEi.const_mul (2*populationLoad d))) (integrable_const _),
    integral_sub (f := fun z => traceEnergy z^2) (g := fun z => (2*populationLoad d)*traceEnergy z)
      hE2i (hEi.const_mul (2*populationLoad d)), integral_const_mul, hLoad]
  have hE2fun : (fun z : RowNoise d => traceEnergy z^2) =
      fun z => proxyWeight z^2 * (proxyT z-weightedCenter d)^4 := by
    funext z
    exact hE2eq z
  rw [hE2fun, hQ4, hν, integral_const]
  simp only [probReal_univ, one_smul]
  field_simp [hk, hn]
  ring

/-- The two limits needed by the triangular-array argument plus uniform integrability.
The latter follows from the inverse moments of chi-square variables in large dimension. -/
structure TraceMoments : Prop where
  mean_limit : Tendsto (fun d : ℕ => (d : ℝ) * (populationLoad d - 1)) atTop (𝓝 2)
  variance_limit : Tendsto energyVariance atTop (𝓝 2)
  third_bound : ∃ C : ℝ, ∀ᶠ d : ℕ in atTop,
    Integrable (fun z : RowNoise d => |traceEnergy z - populationLoad d|^3) (rowNoiseLaw d) ∧
    (∫ z, |traceEnergy z - populationLoad d|^3 ∂rowNoiseLaw d) ≤ C

private lemma standardPoint_sixth_head_left {d : ℕ} (hd : 6 < d) :
    (∫ g, radiusSq g^3 - 6*((d : ℝ)-2)*radiusSq g^2 ∂standardPointLaw d) =
      (d : ℝ)*((d : ℝ)+2)*((d : ℝ)+4) - 6*((d : ℝ)-2)*(d : ℝ)*((d : ℝ)+2) := by
  have hR2i := integrable_standardPoint_radius_sq (d := d) (by omega)
  have hR3i := integrable_standardPoint_radius_pow (d := d) (by omega) 3
  rw [integral_sub hR3i (hR2i.const_mul (6*((d : ℝ)-2))), integral_const_mul,
    standardPoint_radius_pow (by omega) 3, standardPoint_radius_pow (by omega) 2]
  simp [Finset.prod_range_succ]
  ring

private lemma standardPoint_sixth_head_left_integrable {d : ℕ} (hd : 6 < d) :
    Integrable (fun g => radiusSq g^3 - 6*((d : ℝ)-2)*radiusSq g^2)
      (standardPointLaw d) := by
  have hR2i := integrable_standardPoint_radius_sq (d := d) (by omega)
  have hR3i := integrable_standardPoint_radius_pow (d := d) (by omega) 3
  exact hR3i.sub (hR2i.const_mul (6*((d : ℝ)-2)))

private lemma standardPoint_sixth_head_mid_integrable {d : ℕ} (hd : 6 < d) :
    Integrable (fun g => (radiusSq g^3 - 6*((d : ℝ)-2)*radiusSq g^2) +
      15*((d : ℝ)-2)^2*radiusSq g) (standardPointLaw d) := by
  have hR1i := integrable_standardPoint_radius_aux (d := d)
  exact (standardPoint_sixth_head_left_integrable hd).add
    (hR1i.const_mul (15*((d : ℝ)-2)^2))

private lemma standardPoint_sixth_head_mid {d : ℕ} (hd : 6 < d) :
    (∫ g, (radiusSq g^3 - 6*((d : ℝ)-2)*radiusSq g^2) +
      15*((d : ℝ)-2)^2*radiusSq g ∂standardPointLaw d) =
      (d : ℝ)*((d : ℝ)+2)*((d : ℝ)+4) - 6*((d : ℝ)-2)*(d : ℝ)*((d : ℝ)+2) +
        15*((d : ℝ)-2)^2*(d : ℝ) := by
  have hR1i := integrable_standardPoint_radius_aux (d := d)
  calc
    (∫ g, (radiusSq g^3 - 6*((d : ℝ)-2)*radiusSq g^2) +
      15*((d : ℝ)-2)^2*radiusSq g ∂standardPointLaw d) =
        (∫ g, radiusSq g^3 - 6*((d : ℝ)-2)*radiusSq g^2 ∂standardPointLaw d) +
          ∫ g, 15*((d : ℝ)-2)^2*radiusSq g ∂standardPointLaw d :=
      integral_add (standardPoint_sixth_head_left_integrable hd)
        (hR1i.const_mul (15*((d : ℝ)-2)^2))
    _ = _ := by rw [standardPoint_sixth_head_left hd, integral_const_mul,
      standardPoint_radius_integral_aux]

private lemma standardPoint_sixth_head {d : ℕ} (hd : 6 < d) :
    (∫ g, radiusSq g^3 - 6*((d : ℝ)-2)*radiusSq g^2 +
      15*((d : ℝ)-2)^2*radiusSq g - 20*((d : ℝ)-2)^3 ∂standardPointLaw d) =
      (d : ℝ)*((d : ℝ)+2)*((d : ℝ)+4) -
        6*((d : ℝ)-2)*(d : ℝ)*((d : ℝ)+2) +
        15*((d : ℝ)-2)^2*(d : ℝ) - 20*((d : ℝ)-2)^3 := by
  rw [integral_sub (standardPoint_sixth_head_mid_integrable hd)
    (integrable_const (20*((d : ℝ)-2)^3)),
    standardPoint_sixth_head_mid hd]
  simp

private lemma standardPoint_sixth_tail {d : ℕ} (hd : 6 < d) :
    Integrable (fun g => 15*((d : ℝ)-2)^4*(radiusSq g)⁻¹ -
      6*((d : ℝ)-2)^5*(radiusSq g^2)⁻¹ + ((d : ℝ)-2)^6*(radiusSq g^3)⁻¹)
      (standardPointLaw d) ∧
    (∫ g, 15*((d : ℝ)-2)^4*(radiusSq g)⁻¹ - 6*((d : ℝ)-2)^5*(radiusSq g^2)⁻¹ +
      ((d : ℝ)-2)^6*(radiusSq g^3)⁻¹ ∂standardPointLaw d) =
      15*((d : ℝ)-2)^4*(1/((d : ℝ)-2)) -
        6*((d : ℝ)-2)^5*(1/(((d : ℝ)-2)*((d : ℝ)-4))) +
        ((d : ℝ)-2)^6*(1/(((d : ℝ)-2)*((d : ℝ)-4)*((d : ℝ)-6))) := by
  let k : ℝ := (d : ℝ)-2
  let n : ℝ := (d : ℝ)-4
  let q : ℝ := (d : ℝ)-6
  have hi1 := integrable_standardPoint_inv_one (by omega : 2 < d)
  have hi2 := integrable_standardPoint_inv_two (by omega : 4 < d)
  have hi3 := integrable_standardPoint_inv_three hd
  have hhead : Integrable (fun g => 15*k^4*(radiusSq g)⁻¹ -
      6*k^5*(radiusSq g^2)⁻¹) (standardPointLaw d) :=
    (hi1.const_mul (15*k^4)).sub (hi2.const_mul (6*k^5))
  refine ⟨(hhead.add (hi3.const_mul (k^6))), ?_⟩
  rw [integral_add hhead (hi3.const_mul (k^6)),
    integral_sub (hi1.const_mul (15*k^4)) (hi2.const_mul (6*k^5)),
    integral_const_mul, integral_const_mul, integral_const_mul,
    standardPoint_inv_one (by omega), standardPoint_inv_two (by omega),
    standardPoint_inv_three hd]

private lemma standardPoint_sixth_inverse_three {d : ℕ} (hd : 6 < d) :
    Integrable (fun g => (radiusSq g-((d : ℝ)-2))^6 * (radiusSq g^3)⁻¹)
      (standardPointLaw d) ∧
    (∫ g, (radiusSq g-((d : ℝ)-2))^6 * (radiusSq g^3)⁻¹ ∂standardPointLaw d) =
      8*(15*(d : ℝ)^2-100*(d : ℝ)+188)/(((d : ℝ)-4)*((d : ℝ)-6)) := by
  let γ := standardPointLaw d
  let k : ℝ := (d : ℝ)-2
  let n : ℝ := (d : ℝ)-4
  let q : ℝ := (d : ℝ)-6
  have hk : k ≠ 0 := by dsimp [k]; linarith [show (6 : ℝ) < d by exact_mod_cast hd]
  have hn : n ≠ 0 := by dsimp [n]; linarith [show (6 : ℝ) < d by exact_mod_cast hd]
  have hq : q ≠ 0 := by dsimp [q]; linarith [show (6 : ℝ) < d by exact_mod_cast hd]
  have htail := standardPoint_sixth_tail hd
  have hR2i := integrable_standardPoint_radius_sq (d := d) (by omega)
  have hR3i := integrable_standardPoint_radius_pow (d := d) (by omega) 3
  have hR1i := integrable_standardPoint_radius_aux (d := d)
  have hPid : ∀ᵐ g ∂γ, (radiusSq g-k)^6 * (radiusSq g^3)⁻¹ =
      (radiusSq g^3 - 6*k*radiusSq g^2 + 15*k^2*radiusSq g - 20*k^3) +
        (15*k^4*(radiusSq g)⁻¹ - 6*k^5*(radiusSq g^2)⁻¹ +
          k^6*(radiusSq g^3)⁻¹) := by
    filter_upwards [ae_standardPoint_radius_pos (by omega : 0 < d)] with g hg
    field_simp [ne_of_gt hg]
    ring
  have hhead : Integrable (fun g => radiusSq g^3 - 6*k*radiusSq g^2 +
      15*k^2*radiusSq g - 20*k^3) γ :=
    (((hR3i.sub (hR2i.const_mul (6*k))).add (hR1i.const_mul (15*k^2))).sub
      (integrable_const (20*k^3)))
  have hPint : Integrable (fun g => (radiusSq g-k)^6 * (radiusSq g^3)⁻¹) γ :=
    (integrable_congr hPid).mpr (hhead.add (by simpa only [k] using htail.1))
  refine ⟨hPint, ?_⟩
  rw [integral_congr_ae hPid,
    integral_add hhead (by simpa only [k] using htail.1),
    show (∫ g, radiusSq g^3 - 6*k*radiusSq g^2 + 15*k^2*radiusSq g - 20*k^3 ∂γ) = _ by
      simpa only [γ, k] using standardPoint_sixth_head hd,
    show (∫ g, 15*k^4*(radiusSq g)⁻¹ - 6*k^5*(radiusSq g^2)⁻¹ +
      k^6*(radiusSq g^3)⁻¹ ∂γ) = _ by simpa only [k, n, q] using htail.2]
  dsimp [k, n, q] at hk hn hq
  field_simp [hk, hn, hq]
  ring

private lemma oneLeg_third_energy_moment {d : ℕ} (hd : 6 < d) :
    Integrable (fun z : RowNoise d => traceEnergy z^3) (rowNoiseLaw d) ∧
    (∫ z, traceEnergy z^3 ∂rowNoiseLaw d) =
      (d : ℝ)^3*(15*(d : ℝ)^2-100*(d : ℝ)+188) /
        (((d : ℝ)-2)*((d : ℝ)-4)^2*((d : ℝ)-6)^2) := by
  have hd' : (6 : ℝ) < d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  have hk : (d : ℝ)-2 ≠ 0 := by linarith
  have hn : (d : ℝ)-4 ≠ 0 := by linarith
  have hq : (d : ℝ)-6 ≠ 0 := by linarith
  have hr := weightedCenter_oneLeg (d := d) (by omega)
  let γ := standardPointLaw d
  let π : Measure (Fin d → Fin d → ℝ) := Measure.pi fun _ : Fin d => γ
  let D : ℝ := (d : ℝ)^2
  let k : ℝ := (d : ℝ)-2
  let n : ℝ := (d : ℝ)-4
  let q : ℝ := (d : ℝ)-6
  have hfst : MeasurePreserving (fun z : RowNoise d => z.1) (rowNoiseLaw d) γ :=
    measurePreserving_fst
  have hsnd : MeasurePreserving (fun z : RowNoise d => z.2.1) (rowNoiseLaw d) γ :=
    measurePreserving_fst.comp measurePreserving_snd
  have hR1 : ∀ᵐ z ∂rowNoiseLaw d, 0 < radiusSq z.1 :=
    hfst.quasiMeasurePreserving.ae (ae_standardPoint_radius_pos (by omega))
  have hR2 : ∀ᵐ z ∂rowNoiseLaw d, 0 < radiusSq z.2.1 :=
    hsnd.quasiMeasurePreserving.ae (ae_standardPoint_radius_pos (by omega))
  have hw : ∀ᵐ z ∂rowNoiseLaw d,
      proxyWeight z = (D * (radiusSq z.1)⁻¹) * (radiusSq z.2.1)⁻¹ := by
    filter_upwards [hR1, hR2] with z h1 h2
    dsimp [proxyWeight, oneLegScale, D]
    rw [div_pow, Real.sq_sqrt (by positivity : 0 ≤ radiusSq z.1 * radiusSq z.2.1)]
    field_simp [ne_of_gt h1, ne_of_gt h2]
  have hsqrt : Real.sqrt (2 / (d : ℝ)) = 2 / Real.sqrt (2*d) := by
    rw [Real.sqrt_div (by norm_num) (d : ℝ), Real.sqrt_mul (by norm_num) (d : ℝ)]
    have hs2 : Real.sqrt (2 : ℝ) ≠ 0 := by positivity
    have hsd : Real.sqrt (d : ℝ) ≠ 0 := by positivity
    field_simp [hs2, hsd]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hY (z : RowNoise d) : proxyT z - weightedCenter d =
      (radiusSq z.1 - k) / Real.sqrt (2*d) := by
    rw [hr, hsqrt]
    dsimp [proxyT, traceCoordinate, k]
    ring
  have hp : MeasurePreserving (fun q : (Fin d → ℝ) × (Fin d → Fin d → ℝ) => q.1)
      (γ.prod π) γ := measurePreserving_fst
  have hi3 := integrable_standardPoint_inv_three hd
  have hi3' : Integrable (fun x : (Fin d → ℝ) × (Fin d → Fin d → ℝ) =>
      (radiusSq x.1^3)⁻¹) (γ.prod π) := hp.integrable_comp_of_integrable hi3
  have hI3 : (∫ x : (Fin d → ℝ) × (Fin d → Fin d → ℝ), (radiusSq x.1^3)⁻¹ ∂γ.prod π) =
      1 / (k*n*q) := by
    calc
      _ = ∫ g, (radiusSq g^3)⁻¹ ∂(γ.prod π).map (fun x => x.1) :=
        (integral_map hp.aemeasurable (by fun_prop [radiusSq] :
          Measurable (fun g : Fin d → ℝ => (radiusSq g^3)⁻¹)).aestronglyMeasurable).symm
      _ = _ := by rw [hp.map_eq]; exact standardPoint_inv_three hd
  have hE3 : ∀ᵐ z ∂rowNoiseLaw d, traceEnergy z^3 =
      (D^3/(8*(d : ℝ)^3) * ((radiusSq z.1-k)^6 * (radiusSq z.1^3)⁻¹)) *
        (radiusSq z.2.1^3)⁻¹ := by
    filter_upwards [hw, hR1, hR2] with z hwz h1 h2
    change (proxyWeight z * (proxyT z-weightedCenter d)^2)^3 = _
    rw [hY, hwz, div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2*d)]
    dsimp [D]
    field_simp [ne_of_gt h1, ne_of_gt h2]
    ring
  have hP := standardPoint_sixth_inverse_three hd
  have hPint : Integrable (fun g => (radiusSq g-k)^6 * (radiusSq g^3)⁻¹) γ := by
    simpa only [γ, k] using hP.1
  have hA : (∫ g, (radiusSq g-k)^6 * (radiusSq g^3)⁻¹ ∂γ) =
      8*(15*(d : ℝ)^2-100*(d : ℝ)+188)/(n*q) := by
    simpa only [γ, k] using hP.2
  refine ⟨?_, ?_⟩
  · apply (integrable_congr hE3).mpr
    change Integrable (fun z : RowNoise d => _ * (radiusSq z.2.1^3)⁻¹) (γ.prod (γ.prod π))
    exact (hPint.const_mul (D^3/(8*(d : ℝ)^3))).mul_prod hi3'
  · rw [integral_congr_ae hE3]
    change (∫ z, (D^3/(8*(d : ℝ)^3) * ((radiusSq z.1-k)^6 * (radiusSq z.1^3)⁻¹)) *
      (radiusSq z.2.1^3)⁻¹ ∂γ.prod (γ.prod π)) = _
    rw [integral_prod_mul
      (fun g : Fin d → ℝ => D^3/(8*(d : ℝ)^3) * ((radiusSq g-k)^6 * (radiusSq g^3)⁻¹))
      (fun x : (Fin d → ℝ) × (Fin d → Fin d → ℝ) => (radiusSq x.1^3)⁻¹),
      hI3, integral_const_mul, hA]
    dsimp [D, k, n, q]
    field_simp [hk, hn, hq, hd0]

private lemma abs_sub_cube_le_eight {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a-b|^3 ≤ 8*(a^3+b^3) := by
  have habs : |a-b| ≤ a+b := by
    simpa only [abs_of_nonneg ha, abs_of_nonneg hb] using abs_sub a b
  calc
    |a-b|^3 ≤ (a+b)^3 := pow_le_pow_left₀ (abs_nonneg _) habs 3
    _ ≤ 8*(a^3+b^3) := by
      have hfactor : 0 ≤ (a-b)^2*(a+b) := mul_nonneg (sq_nonneg _) (add_nonneg ha hb)
      ring_nf at hfactor
      have hbound : a*b^2+a^2*b ≤ a^3+b^3 := by nlinarith only [hfactor]
      have hdiff : 0 ≤ (a^3+b^3)-(a*b^2+a^2*b) := sub_nonneg.mpr hbound
      have hsum : 0 ≤ a^3+b^3 := add_nonneg (pow_nonneg ha _) (pow_nonneg hb _)
      have hpos : 0 ≤ 8*(a^3+b^3)-(a+b)^3 := by
        calc
          8*(a^3+b^3)-(a+b)^3 = 3*((a^3+b^3)-(a*b^2+a^2*b))+4*(a^3+b^3) := by ring
          _ ≥ 0 := by positivity
      exact sub_nonneg.mp hpos

/-- Absolute third moments suffice for Lyapunov. Large dimensions ensure that all
inverse-chi-square moments used by Hölder are finite. -/
theorem oneLeg_thirdMoment_bound :
    ∃ C : ℝ, ∀ᶠ d : ℕ in atTop,
      Integrable (fun z : RowNoise d => |traceEnergy z - populationLoad d|^3) (rowNoiseLaw d) ∧
      (∫ z, |traceEnergy z - populationLoad d|^3 ∂rowNoiseLaw d) ≤ C := by
  have h0 : Tendsto (fun d : ℕ => 1 / (d : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hc : ContinuousAt (fun x : ℝ =>
      (15-100*x+188*x^2) / ((1-2*x)*(1-4*x)^2*(1-6*x)^2)) 0 := by
    fun_prop (disch := norm_num)
  have hlim : Tendsto (fun d : ℕ =>
      (d : ℝ)^3*(15*(d : ℝ)^2-100*(d : ℝ)+188) /
        (((d : ℝ)-2)*((d : ℝ)-4)^2*((d : ℝ)-6)^2)) atTop (𝓝 15) := by
    have ht := hc.tendsto.comp h0
    norm_num [Function.comp_def] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (6 : ℕ)] with d hd
    have hd0 : (d : ℝ) ≠ 0 := by
      have : (6 : ℝ) < d := by exact_mod_cast hd
      linarith
    field_simp
  refine ⟨192, ?_⟩
  filter_upwards [eventually_gt_atTop (6 : ℕ),
    hlim.eventually_lt_const (by norm_num : (15 : ℝ) < 16)] with d hd hAb
  have hE := oneLeg_third_energy_moment hd
  have hp : populationLoad d < 2 := by
    rw [populationLoad_oneLeg (by omega)]
    have hd2 : (2 : ℝ) < d := by exact_mod_cast (by omega : 2 < d)
    apply (div_lt_iff₀ (by linarith : (0 : ℝ) < d-2)).mpr
    have hd6 : (6 : ℝ) < d := by exact_mod_cast hd
    linarith
  have hp0 : 0 ≤ populationLoad d := by
    rw [populationLoad_oneLeg (by omega)]
    exact div_nonneg (Nat.cast_nonneg _) (by
      have : (6 : ℝ) < d := by exact_mod_cast hd
      linarith)
  have hA0 : 0 ≤ ∫ z, traceEnergy z^3 ∂rowNoiseLaw d := by
    apply integral_nonneg
    intro z
    apply pow_nonneg
    exact mul_nonneg (show 0 ≤ proxyWeight z by unfold proxyWeight; positivity) (sq_nonneg _)
  have hpoint (z : RowNoise d) : |traceEnergy z-populationLoad d|^3 ≤
      8*(traceEnergy z^3+populationLoad d^3) := by
    have hE0 : 0 ≤ traceEnergy z :=
      mul_nonneg (show 0 ≤ proxyWeight z by unfold proxyWeight; positivity) (sq_nonneg _)
    exact abs_sub_cube_le_eight hE0 hp0
  have hf : AEStronglyMeasurable (fun z : RowNoise d => |traceEnergy z-populationLoad d|^3)
      (rowNoiseLaw d) := by
    unfold traceEnergy proxyWeight proxyT oneLegScale traceCoordinate radiusSq
    fun_prop
  have hmajor : Integrable (fun z : RowNoise d =>
      8*(traceEnergy z^3+populationLoad d^3)) (rowNoiseLaw d) :=
    (hE.1.add (integrable_const (populationLoad d^3))).const_mul 8
  have hInt : Integrable (fun z : RowNoise d => |traceEnergy z-populationLoad d|^3)
      (rowNoiseLaw d) := hmajor.mono' hf (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) 3)]
        exact hpoint z)
  refine ⟨hInt, ?_⟩
  have hbound : (∫ z, |traceEnergy z-populationLoad d|^3 ∂rowNoiseLaw d) ≤
      8*((∫ z, traceEnergy z^3 ∂rowNoiseLaw d)+populationLoad d^3) := by
    calc
      _ ≤ ∫ z, 8*(traceEnergy z^3+populationLoad d^3) ∂rowNoiseLaw d :=
        integral_mono hInt hmajor hpoint
      _ = _ := by
        rw [integral_const_mul, integral_add hE.1 (integrable_const (populationLoad d^3)),
          integral_const]
        simp only [probReal_univ, one_smul]
  apply hbound.trans
  rw [hE.2]
  nlinarith [sq_nonneg (populationLoad d)]

theorem traceMoments_oneLeg : TraceMoments := by
  have h0 : Tendsto (fun d : ℕ => 1 / (d : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hc : ContinuousAt (fun x : ℝ => 2 / (1 - 2*x)) 0 := by fun_prop (disch := norm_num)
  have hv : ContinuousAt (fun x : ℝ =>
    2*(1-4*x+2*x^2) / ((1-2*x)^2*(1-4*x)^2)) 0 := by fun_prop (disch := norm_num)
  refine ⟨?_, ?_, oneLeg_thirdMoment_bound⟩
  · have h := hc.tendsto.comp h0
    norm_num [Function.comp_def] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (2 : ℕ)] with d hd
    rw [populationLoad_oneLeg hd]
    have h2 : (2 : ℝ) < d := by exact_mod_cast hd
    field_simp
    ring
  · have h := hv.tendsto.comp h0
    norm_num [Function.comp_def] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (4 : ℕ)] with d hd
    rw [energyVariance_oneLeg hd]
    have h4 : (4 : ℝ) < d := by exact_mod_cast hd
    have h0' : (d : ℝ) ≠ 0 := by linarith
    have h2 : (d : ℝ) - 2 ≠ 0 := by linarith
    have h4' : (d : ℝ) - 4 ≠ 0 := by linarith
    have ha : 1-2*(d : ℝ)⁻¹ = ((d:ℝ)-2)/d := by field_simp
    have hb : 1-4*(d : ℝ)⁻¹ = ((d:ℝ)-4)/d := by field_simp
    simp only [one_div] at *
    simp only [ha,hb]
    field_simp [h0',h2,h4']

/-- Complete the weighted square of the trace coordinates. Subtracting their common level
removes one equation. Lean's zero-division convention only affects null/degenerate radii. -/
def traceLoad {d m : ℕ} (z : ProxySample d m) : ℝ :=
  (∑ i, proxyWeight (z i) * proxyT (z i)^2) -
    (∑ i, proxyWeight (z i) * proxyT (z i))^2 / ∑ i, proxyWeight (z i)

def centeringRemainder {d m : ℕ} (z : ProxySample d m) : ℝ :=
  (∑ i, proxyWeight (z i) * (proxyT (z i) - weightedCenter d))^2 /
    ∑ i, proxyWeight (z i)

/-- Exact separation into deterministic load, iid centered energy, and the sample-centering
correction. It is the correction divided by d that will vanish. -/
theorem traceLoad_decomposition {d m : ℕ} (z : ProxySample d m)
    (hw : 0 < ∑ i, proxyWeight (z i)) :
    traceLoad z = (m : ℝ) * populationLoad d +
      (∑ i, (traceEnergy (z i) - populationLoad d)) - centeringRemainder z := by
  classical
  let r := weightedCenter d
  let A := ∑ i, proxyWeight (z i) * proxyT (z i)^2
  let B := ∑ i, proxyWeight (z i) * proxyT (z i)
  let C := ∑ i, proxyWeight (z i)
  have hC : C ≠ 0 := ne_of_gt hw
  have hs : ∑ i, traceEnergy (z i) = A - 2*r*B + r^2*C := by
    unfold A B C
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold traceEnergy r
    ring
  have hlin : ∑ i, proxyWeight (z i) * (proxyT (z i) - r) = B-r*C := by
    unfold B C
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [Finset.sum_sub_distrib, hs]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change A-B^2/C = _ - (∑ i, proxyWeight (z i) * (proxyT (z i) - r))^2/C
  rw [hlin]
  field_simp [hC]
  ring

/-! ## The finite Gaussian capacity on a separate set of random coordinates -/

/-- Standard Gaussian map on the traceless subspace in m−1 output coordinates.
In applications the trace part of X vanishes. -/
def gaussianMap {d m : ℕ} (z : ProxySample d m) (X : Mat d) (i : Fin (m - 1)) : ℝ :=
  frobInner (tracelessGaussian (z ⟨i.val, by have := i.isLt; omega⟩).2.2) X

/-- Reach along the first output axis of the trace-normalized PSD section.
Admissible sample sizes ensure a nonempty output axis and almost sure full row rank. -/
def reachSet {d m : ℕ} (z : ProxySample d m) : Set ℝ :=
  {r | 0 ≤ r ∧ ∃ X : Mat d, X.PosSemidef ∧ frobInner (traceAxis d) X = 1 ∧
    ∀ i : Fin (m - 1), gaussianMap z (X - traceAxis d) i =
      if i.val = 0 then -r else 0}

def capacity {d m : ℕ} (z : ProxySample d m) : ℝ := sSup (reachSet z)

private def capSection {d : ℕ} : Set (Mat d) :=
  {X | X.PosSemidef ∧ frobInner (traceAxis d) X = 1}

private lemma capSection_compact {d : ℕ} (hd : 0 < d) : IsCompact (@capSection d) := by
  let : SecondCountableTopology (Mat d) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have ht (X : Mat d) (hX : X ∈ capSection) : X.trace = Real.sqrt d := by
    have hx : (√(d:ℝ))⁻¹ * X.trace = 1 := by
      simpa only [capSection, traceAxis, frobInner_smul_left, frobInner_one_left,
        Set.mem_ofPred_eq] using hX.2
    have hs := (Real.sqrt_pos.2 (by exact_mod_cast hd : (0:ℝ) < d)).ne'
    dsimp at hs hx ⊢
    simpa using (inv_mul_eq_iff_eq_mul₀ hs).mp hx
  let C : Set (Mat d) := Set.pi Set.univ
    (fun _ : Fin d => Set.pi Set.univ (fun _ : Fin d =>
      Set.Icc (-2*Real.sqrt d) (2*Real.sqrt d)))
  have hC : IsCompact C := isCompact_univ_pi fun _ =>
    isCompact_univ_pi fun _ => isCompact_Icc
  refine hC.of_isClosed_subset ?_ ?_
  · exact isClosed_setOfPred_posSemidef.inter (isClosed_eq
      (f := fun X : Mat d => frobInner (traceAxis d) X)
      (by simp only [frobInner_eq_sum]; fun_prop) continuous_const)
  · intro X hX i _ j _
    have htr := ht X hX
    have hdiag (a : Fin d) : X a a ≤ X.trace :=
      Finset.single_le_sum (f := fun l => X l l)
        (fun _ _ => hX.1.diag_nonneg) (Finset.mem_univ a)
    let ei : Fin d → ℝ := Pi.single i 1
    let ej : Fin d → ℝ := Pi.single j 1
    have eij : X j i = X i j := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hX.1.isHermitian.eq i) j
    have hp := hX.1.dotProduct_mulVec_nonneg (ei + ej)
    have hn := hX.1.dotProduct_mulVec_nonneg (ei - ej)
    simp [ei, ej, Pi.single_apply, Matrix.mulVec, dotProduct,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_add, mul_sub,
      add_mul, sub_mul, eij] at hp hn
    constructor <;> linarith [hdiag i, hdiag j, hX.1.diag_nonneg (i := i),
      hX.1.diag_nonneg (i := j), Real.sqrt_nonneg (d : ℝ)]

private lemma traceAxis_posSemidef {d : ℕ} : (traceAxis d).PosSemidef := by
  unfold traceAxis
  exact (Matrix.PosSemidef.smul Matrix.PosSemidef.one
    (inv_nonneg.mpr (Real.sqrt_nonneg _)))

private lemma traceAxis_inner {d : ℕ} (hd : 0 < d) :
    frobInner (traceAxis d) (traceAxis d) = 1 := by
  unfold frobInner traceAxis
  simp only [Matrix.transpose_smul,Matrix.transpose_one,Matrix.smul_mul,
    Matrix.one_mul,Matrix.trace_smul,Matrix.trace_one,smul_eq_mul,Fintype.card_fin]
  have h := (Real.sqrt_pos.2 (by exact_mod_cast hd : (0:ℝ) < d)).ne'
  field_simp [h]
  exact (Real.sq_sqrt (Nat.cast_nonneg _)).symm

private lemma exists_zero_reach {d m : ℕ} (hd : 0 < d) (_hm : 2 ≤ m) :
    ∀ z : ProxySample d m, (0:ℝ) ∈ reachSet z := by
  intro z
  refine ⟨le_rfl, traceAxis d, traceAxis_posSemidef, traceAxis_inner hd, ?_⟩
  have ht : traceAxis d - traceAxis d = 0 := sub_self _
  simp only [gaussianMap,ht]
  intro i
  simp only [frobInner_eq_sum]
  simp

private lemma zero_le_capacity {d m : ℕ} (_hd : 0 < d) (_hm : 2 ≤ m) :
    ∀ z : ProxySample d m, 0 ≤ capacity z := by
  intro z
  exact Real.sSup_nonneg fun _ h => h.1

private lemma closed_reachSet {d m : ℕ} (hd : 0 < d) (z : ProxySample d m) :
    IsClosed (reachSet z) := by
  let : SecondCountableTopology (Mat d) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  let : CompactSpace (@capSection d) :=
    isCompact_iff_compactSpace.mp (capSection_compact hd)
  let E := {p : ℝ × @capSection d | 0 ≤ p.1 ∧ ∀ i : Fin (m-1),
    gaussianMap z (p.2.val - traceAxis d) i = if i.val = 0 then -p.1 else 0}
  have hY : Continuous (fun p : ℝ × @capSection d =>
      p.2.val - traceAxis d) :=
    (continuous_subtype_val.comp continuous_snd).sub continuous_const
  have hG (i : Fin (m-1)) : Continuous
      (fun p : ℝ × @capSection d => gaussianMap z (p.2.val - traceAxis d) i) := by
    simp only [gaussianMap,frobInner_eq_sum]
    exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      continuous_const.mul (hY.matrix_elem a b)
  have hR (i : Fin (m-1)) : Continuous
      (fun p : ℝ × @capSection d => if i.val = 0 then -p.1 else 0) := by
    by_cases hi : i.val = 0 <;> simp only [hi,ite_true,ite_false]
    · exact continuous_fst.neg
    · exact continuous_const
  have he : E = {p : ℝ × @capSection d | 0 ≤ p.1} ∩ ⋂ i : Fin (m-1),
      {p | gaussianMap z (p.2.val - traceAxis d) i = if i.val = 0 then -p.1 else 0} := by
    ext p
    simp only [E,Set.mem_inter_iff,Set.mem_iInter,Set.mem_ofPred_eq]
  have hE : IsClosed E := by
    rw [he]
    exact (isClosed_le continuous_const continuous_fst).inter
      (isClosed_iInter fun i => isClosed_eq (hG i) (hR i))
  have hcl := isClosedMap_fst_of_compactSpace E hE
  convert hcl using 1
  ext r
  constructor
  · rintro ⟨hr,X,hP,hX,hi⟩
    refine ⟨((r,⟨X,hP,hX⟩) : ℝ × @capSection d), ?_, rfl⟩
    exact ⟨hr,hi⟩
  · rintro ⟨p,hp,hz⟩
    have hs : p.1 ∈ reachSet z :=
      ⟨hp.1,p.2.val,p.2.property.1,p.2.property.2,hp.2⟩
    simpa [hz] using hs

private lemma capacity_probes {d k : ℕ} (hd : 0 < d) (hk : k < d*(d+1)/2) :
    ∃ B : Fin k → Mat d, (∀ j, (B j).IsSymm ∧ (B j).trace = 0) ∧
      ∃ a b : Fin k → Fin d, ∀ i j : Fin k, B j (a i) (b i) = if i = j then 1 else 0 := by
  classical
  let o : Fin d := ⟨0, hd⟩
  let S := {x : Sym2 (Fin d) // ¬ x = s(o,o)}
  have hc : Fintype.card (Fin k) ≤ Fintype.card S := by
    unfold S
    rw [Fintype.card_fin, Fintype.card_subtype_compl, card_sym2_fin]
    simp only [Fintype.card_subtype_eq]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  have hrep (i : Fin k) : ∃ a b, (e i).val = s(a,b) :=
    Sym2.ind (f := fun x => ∃ a b, x = s(a,b)) (fun a b => ⟨a,b,rfl⟩) _
  choose a b hab using hrep
  let M (j : Fin k) : Mat d := Matrix.of fun x y => if s(x,y) = (e j).val then 1 else 0
  let E := Matrix.single o o (1:ℝ)
  have hE : E.IsSymm := by
    apply Matrix.IsSymm.ext
    intro x y
    simp [E, Matrix.single_apply, and_comm]
  have ht : E.trace = 1 := by
    simp [E, Matrix.trace]
  refine ⟨fun j => M j - (M j).trace • E, ?_, a, b, ?_⟩
  · intro j
    constructor
    · have hM : (M j).IsSymm := by
        apply Matrix.IsSymm.ext
        intro x y
        simp only [M, Matrix.of_apply]
        rw [Sym2.eq_swap (a := y) (b := x)]
      exact hM.sub (hE.smul _)
    · simp [Matrix.trace_sub, Matrix.trace_smul, ht]
  · intro i j
    have hne : ¬ (o = a i ∧ o = b i) := by
      intro h
      exact (e i).property (by rw [hab, ← h.1, ← h.2])
    have he : (e i).val = (e j).val ↔ i = j := by
      exact ⟨fun h => e.injective (Subtype.ext h), fun h => h ▸ rfl⟩
    simp [Matrix.sub_apply, E, hne, M, ← hab, he]

private lemma noiseLaw_angular {d m : ℕ} :
    (noiseLaw d m).map (fun z i j k => (z i).2.2 j k) =
      (Measure.pi fun _ : Fin m × Fin d × Fin d => gaussianReal 0 1).map
        (fun u i j k => u (i,j,k)) := by
  let f := fun _ : Fin m => fun z : RowNoise d => z.2.2
  let e := MeasurableEquiv.curry (Fin m) (Fin d × Fin d) ℝ
  let g := fun _ : Fin m => MeasurableEquiv.curry (Fin d) (Fin d) ℝ
  have h1 := Measure.infinitePi_map_curry
    (fun (_ : Fin m) (_ : Fin d × Fin d) => gaussianReal 0 1)
  have h2 := Measure.infinitePi_map_curry
    (fun (_ : Fin d) (_ : Fin d) => gaussianReal 0 1)
  simp only [Measure.infinitePi_eq_pi] at h1 h2
  change (Measure.pi fun _ : Fin m => rowNoiseLaw d).map (fun z i => f i (z i)) =
    (Measure.pi fun _ : Fin m × Fin d × Fin d => gaussianReal 0 1).map
      ((fun v i => g i (v i)) ∘ e)
  rw [Measure.pi_map_pi (f := f) (fun i => by dsimp [f]; fun_prop),
    ← Measure.map_map (by fun_prop) e.measurable]
  unfold e
  rw [h1, Measure.pi_map_pi (f := fun i => ⇑(g i)) (fun i => (g i).measurable.aemeasurable)]
  congr 1
  funext i
  dsimp only [g]
  rw [h2]
  change (rowNoiseLaw d).map (Prod.snd ∘ Prod.snd) = _
  rw [← Measure.map_map measurable_snd measurable_snd]
  simp [rowNoiseLaw, standardPointLaw]

private lemma gaussianMap_of_probe {d m : ℕ} (z : ProxySample d m) (A : Mat d)
    (hs : A.IsSymm) (ht : A.trace = 0) (i : Fin (m-1)) :
    gaussianMap z A i = ∑ x, ∑ y, (z (Fin.castLE (Nat.sub_le m 1) i)).2.2 x y * A x y := by
  let a := (z (Fin.castLE (Nat.sub_le m 1) i)).2.2
  change frobInner (tracelessGaussian a) A = ∑ x, ∑ y, a x y * A x y
  rw [tracelessGaussian, frobInner_comm (_ : Mat d) A, frobInner_sub_right]
  have hzero : frobInner A (((canonicalGaussian a).trace / (d : ℝ)) • (1 : Mat d)) = 0 := by
    rw [frobInner_comm A _, frobInner_smul_left, frobInner_one_left, ht, mul_zero]
  rw [hzero, sub_zero, frobInner_comm]
  unfold canonicalGaussian
  rw [frobInner_eq_sum]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
    smul_eq_mul, Matrix.of_apply]
  have hswap : (∑ i, ∑ j, (2 : ℝ)⁻¹ * a j i * A i j) =
      ∑ i, ∑ j, (2 : ℝ)⁻¹ * a i j * A i j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hs.apply]
  simp_rw [mul_add, add_mul, Finset.sum_add_distrib]
  rw [hswap]
  ring_nf
  simp_rw [← Finset.sum_mul]
  ring

private lemma gaussianMap_probe_unit {d m : ℕ} (B : Fin (m-1) → Mat d)
    (hB : ∀ j, (B j).IsSymm ∧ (B j).trace = 0)
    (a b : Fin (m-1) → Fin d)
    (hab : ∀ i j : Fin (m-1), B j (a i) (b i) = if i = j then 1 else 0) :
    ∀ᵐ z ∂noiseLaw d m, IsUnit (Matrix.of fun i j : Fin (m-1) => gaussianMap z (B j) i) := by
  classical
  let : NullSingletonClass (gaussianReal 0 (1 : ℝ≥0)) :=
    nullSingletonClass_gaussianReal (by norm_num)
  let e := Fin.castLE (Nat.sub_le m 1)
  let A (v : Fin m → Fin d → Fin d → ℝ) : Mat (m-1) :=
    Matrix.of fun i j => ∑ x, ∑ y, v (e i) x y * B j x y
  let P : MvPolynomial (Fin m × Fin d × Fin d) ℝ :=
    (Matrix.of fun i j : Fin (m-1) => ∑ x, ∑ y,
      MvPolynomial.X (e i, x, y) * MvPolynomial.C (B j x y)).det
  have heval (v : Fin m × Fin d × Fin d → ℝ) :
      MvPolynomial.eval v P = (A (fun i x y => v (i,x,y))).det := by
    dsimp only [P]
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [A]
  have hP : P ≠ 0 := by
    let v (p : Fin m × Fin d × Fin d) : ℝ :=
      if h : p.1.val < m-1 then
        if a ⟨p.1.val,h⟩ = p.2.1 ∧ b ⟨p.1.val,h⟩ = p.2.2 then 1 else 0
      else 0
    have hv : A (fun i x y => v (i,x,y)) = 1 := by
      ext i j
      simp [A, e, v, Fin.castLE, i.isLt, ite_and, hab, Matrix.one_apply]
    intro hp
    have hh := heval v
    rw [hp, map_zero, hv, Matrix.det_one] at hh
    exact zero_ne_one hh
  have hset : MeasurableSet {v | (A v).det = 0} := by
    exact (isClosed_eq (Continuous.matrix_det (by unfold A; fun_prop)) continuous_const).measurableSet
  have hnull : (noiseLaw d m) {z | (A (fun i => (z i).2.2)).det = 0} = 0 := by
    change (noiseLaw d m) ((fun z i => (z i).2.2) ⁻¹' {v | (A v).det = 0}) = 0
    rw [← Measure.map_apply (by fun_prop) hset, noiseLaw_angular, Measure.map_apply (by fun_prop) hset]
    have hh := MvPolynomial.measure_pi_zeroSet_eq_zero (gaussianReal 0 1) P hP
    simp_rw [heval] at hh
    exact hh
  have hu : ∀ᵐ z ∂noiseLaw d m, (A (fun i => (z i).2.2)).det ≠ 0 :=
    ae_iff.mpr (by simpa only [ne_eq, not_not] using hnull)
  filter_upwards [hu] with z hz
  have he : (Matrix.of fun i j : Fin (m-1) => gaussianMap z (B j) i) = A (fun i => (z i).2.2) := by
    ext i j
    exact gaussianMap_of_probe z (B j) (hB j).1 (hB j).2 i
  rw [he, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact hz

/-- Every prescribed response on the contrast rows can almost surely be realized
by a symmetric trace-zero matrix. -/
theorem ae_gaussianMap_surjective {d m : ℕ} (hd : 0 < d) (hk : m < d*(d+1)/2) :
    ∀ᵐ z ∂noiseLaw d m, ∀ y : Fin (m-1) → ℝ,
      ∃ D : Mat d, D.IsSymm ∧ D.trace = 0 ∧ gaussianMap z D = y := by
  obtain ⟨B, hB, a, b, hab⟩ := capacity_probes (k := m-1) hd (by omega)
  filter_upwards [gaussianMap_probe_unit B hB a b hab] with z hz
  intro y
  obtain ⟨w, hw⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hz y
  refine ⟨∑ j, w j • B j, ?_, ?_, ?_⟩
  · apply Matrix.IsSymm.ext
    intro x y
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [(hB j).1.apply]
  · simp [Matrix.trace_sum, Matrix.trace_smul, fun j => (hB j).2]
  · rw [← hw]
    ext i
    simp only [gaussianMap, frobInner, Matrix.mul_sum, Matrix.mul_smul,
      Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.of_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

section PositiveReach

open scoped MatrixOrder Matrix.Norms.L2Operator
open private near_identity_psd from random_matrix.finite_fitting_probability

private lemma small_psd_shift {d : ℕ} (hd : 0 < d) (D : Mat d) (hs : D.IsSymm) :
    ∃ r : ℝ, 0 < r ∧ (traceAxis d + r • D).PosSemidef := by
  let t : ℝ := (1 + ‖D‖)⁻¹
  have ht : 0 < t := by unfold t; positivity
  have hp : 0 < (Real.sqrt (d:ℝ))⁻¹ := by positivity
  refine ⟨(Real.sqrt (d:ℝ))⁻¹ * t, mul_pos hp ht, ?_⟩
  have hnorm : ‖(1 : Mat d) - (1 + t • D)‖ ≤ 1 := by
    rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    exact (inv_mul_le_iff₀ (by positivity : (0:ℝ) < 1 + ‖D‖)).mpr (by linarith)
  have hpsd := near_identity_psd (Matrix.isSymm_one.add (hs.smul t)) hnorm
  rw [traceAxis, mul_smul, ← smul_add]
  exact hpsd.smul hp.le

end PositiveReach

private lemma exists_pos_reach {d m : ℕ} (hd : 0 < d) (hk : m < d*(d+1)/2) :
    ∀ᵐ z ∂noiseLaw d m, ∃ r : ℝ, 0 < r ∧ r ∈ reachSet z := by
  filter_upwards [ae_gaussianMap_surjective hd hk] with z hz
  obtain ⟨D, hD, ht, hy⟩ := hz (fun i => if i.val = 0 then -1 else 0)
  obtain ⟨r, hr, hp⟩ := small_psd_shift hd D hD
  refine ⟨r, hr, hr.le, traceAxis d + r • D, hp, ?_, ?_⟩
  · rw [frobInner_add_right, traceAxis_inner hd, frobInner_comm _ (r • D),
      frobInner_smul_left, frobInner_comm D, traceAxis, frobInner_smul_left, frobInner_one_left, ht]
    ring
  · intro i
    rw [add_sub_cancel_left]
    change frobInner _ (r • D) = _
    rw [frobInner_comm, frobInner_smul_left, frobInner_comm]
    change r * gaussianMap z D i = _
    rw [hy]
    by_cases hi : i.val = 0 <;> simp [hi]

private lemma reach_bddAbove {d m : ℕ} (hd : 0 < d) (hm : 2 ≤ m) (z : ProxySample d m) :
    BddAbove (reachSet z) := by
  let i : Fin (m-1) := ⟨0, by omega⟩
  let f (X : Mat d) := -gaussianMap z (X - traceAxis d) i
  have hc : Continuous f := by
    simp only [f, gaussianMap, frobInner_eq_sum]
    fun_prop
  apply ((capSection_compact hd).bddAbove_image hc.continuousOn).mono
  rintro r ⟨_, X, hX, ht, he⟩
  exact ⟨X, ⟨hX, ht⟩, by simp [f, he i, i]⟩

private lemma reach_interpolate {d m : ℕ} (hd : 0 < d) (z : ProxySample d m) {r a : ℝ}
    (hr : r ∈ reachSet z) (ha : 0 ≤ a) (ha' : a ≤ 1) : a * r ∈ reachSet z := by
  rcases hr with ⟨hr, X, hX, ht, he⟩
  refine ⟨mul_nonneg ha hr, a • X + (1 - a) • traceAxis d,
    (hX.smul ha).add (traceAxis_posSemidef.smul (sub_nonneg.mpr ha')), ?_, ?_⟩
  · rw [frobInner_comm, frobInner_add_left, frobInner_smul_left, frobInner_smul_left,
      frobInner_comm X, ht, traceAxis_inner hd]
    ring
  · intro i
    have hlin : a • X + (1 - a) • traceAxis d - traceAxis d = a • (X - traceAxis d) := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [hlin]
    change frobInner _ (a • (X - traceAxis d)) = _
    rw [frobInner_comm, frobInner_smul_left, frobInner_comm]
    change a * gaussianMap z (X - traceAxis d) i = _
    rw [he]
    split <;> simp

/-- Compactness attains the endpoint and convexity gives every shorter reach. -/
theorem capacity_interval {d m : ℕ} (hd : 0 < d) (hm : 2 ≤ m) (hk : m < d*(d+1)/2) :
    ∀ᵐ z ∂noiseLaw d m, 0 < capacity z ∧ reachSet z = Set.Icc 0 (capacity z) := by
  filter_upwards [exists_pos_reach hd hk] with z hz
  obtain ⟨s, hs, hmem⟩ := hz
  have hb := reach_bddAbove hd hm z
  have hp : 0 < capacity z := hs.trans_le (le_csSup hb hmem)
  have hcap : capacity z ∈ reachSet z := (closed_reachSet hd z).csSup_mem ⟨s, hmem⟩ hb
  refine ⟨hp, Set.Subset.antisymm (fun r hr => ⟨hr.1, le_csSup hb hr⟩) ?_⟩
  rintro r ⟨hr, hl⟩
  have h := reach_interpolate hd z hcap (div_nonneg hr hp.le) ((div_le_one hp).mpr hl)
  rwa [div_mul_cancel₀ r hp.ne'] at h

private lemma cap_superlevel_of_bounded {d m : ℕ} (hd : 0 < d) (hm : 2 ≤ m)
    {r : ℝ} (_hr : 0 ≤ r) (z : ProxySample d m) (hb : BddAbove (reachSet z)) :
    r ≤ capacity z ↔ ∃ p : (ProxySample d m × @capSection d) × ℝ,
      0 ≤ p.2 ∧ r ≤ p.2 ∧ (∀ i : Fin (m-1),
        gaussianMap p.1.1 (p.1.2.val - traceAxis d) i =
          if i.val = 0 then -p.2 else 0) ∧ p.1.1 = z := by
  have hne : (reachSet z).Nonempty := ⟨0, exists_zero_reach hd hm z⟩
  constructor
  · intro h
    change r ≤ sSup (reachSet z) at h
    have hs := (closed_reachSet hd z).csSup_mem hne hb
    exact ⟨(⟨z,⟨hs.2.choose,hs.2.choose_spec.1,hs.2.choose_spec.2.1⟩⟩,sSup (reachSet z)),
      hs.1,h,hs.2.choose_spec.2.2, rfl⟩
  · rintro ⟨p,h0,hrs,hs,hz⟩
    have hs' : p.2 ∈ reachSet z :=
      ⟨h0,p.1.2.val,p.1.2.property.1,p.1.2.property.2,fun i => hz ▸ hs i⟩
    change r ≤ sSup (reachSet z)
    exact hrs.trans (le_csSup (hz ▸ hb) hs')

private lemma measurable_cap_projection {d m : ℕ} (hd : 0 < d) (_hm : 2 ≤ m)
    {r : ℝ} (_hr : 0 ≤ r) :
    MeasurableSet ((Prod.fst ∘ Prod.fst) '' {p : (ProxySample d m × @capSection d) × ℝ |
      0 ≤ p.2 ∧ r ≤ p.2 ∧ ∀ i : Fin (m-1),
        gaussianMap p.1.1 (p.1.2.val - traceAxis d) i = if i.val = 0 then -p.2 else 0}) := by
  let : SecondCountableTopology (Mat d) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  let : CompactSpace (@capSection d) :=
    isCompact_iff_compactSpace.mp (capSection_compact hd)
  let E := {p : (ProxySample d m × @capSection d) × ℝ | 0 ≤ p.2 ∧ r ≤ p.2 ∧
    ∀ i : Fin (m-1), gaussianMap p.1.1 (p.1.2.val - traceAxis d) i =
      if i.val = 0 then -p.2 else 0}
  have hG (i : Fin (m-1)) : Continuous
      (fun p : (ProxySample d m × @capSection d) × ℝ =>
        gaussianMap p.1.1 (p.1.2.val - traceAxis d) i) := by
    let j : Fin m := ⟨i.val,by omega⟩
    have hz : Continuous (fun p : (ProxySample d m × @capSection d) × ℝ => p.1.1 j) :=
      (continuous_apply j).comp (continuous_fst.comp continuous_fst)
    have hX : Continuous (fun p : (ProxySample d m × @capSection d) × ℝ =>
        (p.1.2.val : Mat d)) := (continuous_subtype_val.comp
      (continuous_snd.comp continuous_fst))
    have hF : Continuous (fun p : (ProxySample d m × @capSection d) × ℝ =>
        tracelessGaussian (p.1.1 j).2.2) := by
      unfold tracelessGaussian canonicalGaussian
      simp only [Matrix.smul_apply,Matrix.add_apply,Matrix.transpose_apply,
        Matrix.of_apply,smul_eq_mul,Matrix.trace,Matrix.diag]
      fun_prop (disch := exact hz)
    have hY : Continuous (fun p : (ProxySample d m × @capSection d) × ℝ =>
        p.1.2.val - traceAxis d) := hX.sub continuous_const
    simp only [gaussianMap,frobInner_eq_sum]
    exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      (hF.matrix_elem a b).mul (hY.matrix_elem a b)
  have hR (i : Fin (m-1)) : Continuous
      (fun p : (ProxySample d m × @capSection d) × ℝ => if i.val = 0 then -p.2 else 0) := by
    by_cases hi : i.val = 0 <;> simp only [hi,ite_true,ite_false]
    · exact continuous_snd.neg
    · exact continuous_const
  have he : E = {p : (ProxySample d m × @capSection d) × ℝ | 0 ≤ p.2} ∩
      ({p | r ≤ p.2} ∩ ⋂ i : Fin (m-1),
        {p | gaussianMap p.1.1 (p.1.2.val - traceAxis d) i = if i.val = 0 then -p.2 else 0}) := by
    ext p
    simp only [E,Set.mem_inter_iff,Set.mem_iInter,Set.mem_ofPred_eq]
  have hE : IsClosed E := by
    rw [he]
    exact (isClosed_le continuous_const continuous_snd).inter
      ((isClosed_le continuous_const continuous_snd).inter (isClosed_iInter fun i =>
        isClosed_eq (hG i) (hR i)))
  obtain ⟨K,hK,e⟩ := (isSigmaCompact_univ.of_isClosed_subset hE (Set.subset_univ E)).image
    (continuous_fst.comp continuous_fst)
  rw [← e]
  exact MeasurableSet.iUnion fun n => (hK n).measurableSet

private lemma measurable_bddAbove_reach {d m : ℕ} (hd : 0 < d) (hm : 2 ≤ m) :
    MeasurableSet {z : ProxySample d m | BddAbove (reachSet z)} := by
  have he : {z : ProxySample d m | ¬ BddAbove (reachSet z)} =
      ⋂ n : ℕ, (Prod.fst ∘ Prod.fst) ''
        {p : (ProxySample d m × @capSection d) × ℝ | 0 ≤ p.2 ∧
          ((n : ℝ) + 1) ≤ p.2 ∧ ∀ i : Fin (m-1),
            gaussianMap p.1.1 (p.1.2.val - traceAxis d) i =
              if i.val = 0 then -p.2 else 0} := by
    ext z
    simp only [Set.mem_ofPred_eq,Set.mem_iInter,Set.mem_image,Function.comp_apply]
    constructor
    · intro hu n
      obtain ⟨s,hs,hns⟩ := not_bddAbove_iff.mp hu ((n : ℝ)+1)
      refine ⟨(⟨z,⟨hs.2.choose,hs.2.choose_spec.1,hs.2.choose_spec.2.1⟩⟩,s), ?_, rfl⟩
      exact ⟨hs.1,hns.le,hs.2.choose_spec.2.2⟩
    · intro hu ⟨M,hM⟩
      obtain ⟨n,hn⟩ := exists_nat_ge M
      obtain ⟨p,hp,hz⟩ := hu n
      obtain ⟨h0,hrs,hs⟩ := hp
      have hs' : p.2 ∈ reachSet z :=
        ⟨h0,p.1.2.val,p.1.2.property.1,p.1.2.property.2,fun i => hz ▸ hs i⟩
      exact (not_le_of_gt (hn.trans_lt (lt_add_one (n : ℝ))))
        (hrs.trans (hM hs'))
  have hc : MeasurableSet {z : ProxySample d m | ¬ BddAbove (reachSet z)} := by
    rw [he]
    exact MeasurableSet.iInter fun (n : ℕ) =>
      measurable_cap_projection hd hm (show 0 ≤ (n+1 : ℝ) by positivity)
  simpa only [Set.compl_ofPred,not_not] using hc.compl

private lemma measurable_cap_superlevel_of_pos {d m : ℕ} (hd : 0 < d) (hm : 2 ≤ m)
    {r : ℝ} (hr : 0 < r) : MeasurableSet {z : ProxySample d m | r ≤ capacity z} := by
  have he : {z : ProxySample d m | r ≤ capacity z} =
      {z | BddAbove (reachSet z)} ∩ (Prod.fst ∘ Prod.fst) ''
        {p : (ProxySample d m × @capSection d) × ℝ | 0 ≤ p.2 ∧ r ≤ p.2 ∧
          ∀ i : Fin (m-1), gaussianMap p.1.1 (p.1.2.val - traceAxis d) i =
            if i.val = 0 then -p.2 else 0} := by
    ext z
    simp only [Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_image,Function.comp_apply]
    constructor
    · intro h
      have hb : BddAbove (reachSet z) := by
        by_contra hu
        have he : sSup (reachSet z) = 0 := by simpa using csSup_of_not_bddAbove hu
        change r ≤ sSup (reachSet z) at h
        rw [he] at h
        linarith
      obtain ⟨p,h0,hrs,hs,hz⟩ := (cap_superlevel_of_bounded hd hm hr.le z hb).mp h
      exact ⟨hb,p,⟨h0,hrs,hs⟩,hz⟩
    · rintro ⟨hb,p,⟨h0,hrs,hs⟩,hz⟩
      exact (cap_superlevel_of_bounded hd hm hr.le z hb).mpr ⟨p,h0,hrs,hs,hz⟩
  rw [he]
  exact (measurable_bddAbove_reach hd hm).inter
    (measurable_cap_projection hd hm hr.le)

theorem measurable_capacity {d m : ℕ} (hd : 0 < d) (hm : 2 ≤ m)
    (hk : m < d*(d+1)/2) : Measurable (@capacity d m) := by
  apply measurable_of_Ici
  intro r
  change MeasurableSet {z : ProxySample d m | r ≤ capacity z}
  by_cases hr : 0 < r
  · exact measurable_cap_superlevel_of_pos hd hm hr
  · rw [show {z : ProxySample d m | r ≤ capacity z} = Set.univ by
      ext z
      simp only [Set.mem_ofPred_eq,Set.mem_univ,iff_true]
      exact (le_of_not_gt hr).trans (zero_le_capacity hd hm z)]
    exact MeasurableSet.univ

/-- Along a fixed direction, feasibility is membership of the square root of the scalar
load in this compact radial section. -/
def alignedReach {d m : ℕ} (z : ProxySample d m) : Prop :=
  Real.sqrt (traceLoad z) ∈ reachSet z

/-- Weighted Cauchy--Schwarz makes the residual sum of squares nonnegative after the
common level has been projected out. -/
theorem traceLoad_nonneg {d m : ℕ} (z : ProxySample d m) : 0 ≤ traceLoad z := by
  classical
  let w := fun i => proxyWeight (z i)
  let t := fun i => proxyT (z i)
  let A := ∑ i, w i * t i ^ 2
  let B := ∑ i, w i * t i
  let W := ∑ i, w i
  have hw (i : Fin m) : 0 ≤ w i := by
    dsimp [w, proxyWeight]
    positivity
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  have hW : 0 ≤ W := Finset.sum_nonneg fun i _ => hw i
  have hcs : B ^ 2 ≤ W * A := by
    dsimp [A, B, W]
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (fun i _ => hw i) (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
    intro i _
    exact le_of_eq (by ring)
  change 0 ≤ A - B ^ 2 / W
  by_cases hzero : W = 0
  · rw [hzero]
    simpa using hA
  · have hpos : 0 < W := lt_of_le_of_ne hW (Ne.symm hzero)
    exact sub_nonneg.mpr ((div_le_iff₀ hpos).mpr (by simpa [mul_comm] using hcs))

/-- Every proxy weight is positive almost surely in positive dimension. -/
theorem ae_proxyWeight_pos {d m : ℕ} (hd : 0 < d) :
    ∀ᵐ z ∂noiseLaw d m, ∀ i, 0 < proxyWeight (z i) := by
  letI : NullSingletonClass (gaussianReal 0 (1 : ℝ≥0)) :=
    nullSingletonClass_gaussianReal (by norm_num)
  let j : Fin d := ⟨0, hd⟩
  have hg : ∀ᵐ g ∂standardPointLaw d, 0 < radiusSq g := by
    have h : ∀ᵐ g ∂standardPointLaw d, g j ≠ 0 := by
      exact Measure.ae_eval_ne (fun _ : Fin d => gaussianReal 0 1) j 0
    filter_upwards [h] with g hg
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨j, Finset.mem_univ _, sq_pos_of_ne_zero hg⟩
  have hrow : ∀ᵐ z ∂rowNoiseLaw d, 0 < radiusSq z.1 ∧ 0 < radiusSq z.2.1 := by
    have h1 : ∀ᵐ z ∂rowNoiseLaw d, 0 < radiusSq z.1 :=
      measurePreserving_fst.quasiMeasurePreserving.ae hg
    have h2 : ∀ᵐ z ∂rowNoiseLaw d, 0 < radiusSq z.2.1 := by
      have hsnd : MeasurePreserving (fun z : RowNoise d => z.2) (rowNoiseLaw d)
          ((standardPointLaw d).prod (Measure.pi fun _ : Fin d => standardPointLaw d)) :=
        measurePreserving_snd
      have hmid : MeasurePreserving
          (fun q : (Fin d → ℝ) × (Fin d → Fin d → ℝ) => q.1)
          ((standardPointLaw d).prod (Measure.pi fun _ : Fin d => standardPointLaw d))
          (standardPointLaw d) := measurePreserving_fst
      exact hsnd.quasiMeasurePreserving.ae (hmid.quasiMeasurePreserving.ae hg)
    filter_upwards [h1, h2] with z hz1 hz2
    exact ⟨hz1, hz2⟩
  have hall : ∀ᵐ z ∂noiseLaw d m, ∀ i,
      0 < radiusSq (z i).1 ∧ 0 < radiusSq (z i).2.1 := by
    apply eventually_all.2
    intro i
    exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin m => rowNoiseLaw d) (i := i)).eventually hrow
  filter_upwards [hall] with z hz i
  have hpos : 0 < Real.sqrt (radiusSq (z i).1 * radiusSq (z i).2.1) :=
    Real.sqrt_pos.2 (mul_pos (hz i).1 (hz i).2)
  dsimp [proxyWeight, oneLegScale]
  positivity

section
open WithLp
open scoped RealInnerProductSpace

private abbrev RotationSpace (m : ℕ) := EuclideanSpace ℝ (Fin m)
private abbrev RowRotation (m : ℕ) := RotationSpace m ≃ₗᵢ[ℝ] RotationSpace m
private abbrev AngularArray (d m : ℕ) := Fin m → Fin d → Fin d → ℝ
private abbrev RadialArray (d m : ℕ) := Fin m → (Fin d → ℝ) × (Fin d → ℝ)
private abbrev angularLaw (d m : ℕ) : Measure (AngularArray d m) :=
  Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin d => standardPointLaw d
private abbrev radialLaw (d m : ℕ) : Measure (RadialArray d m) :=
  Measure.pi fun _ : Fin m => (standardPointLaw d).prod (standardPointLaw d)

private lemma gaussianTranspose {α β γ : Type} [Fintype α] [Fintype β] [MeasurableSpace γ]
    (μ : Measure γ) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun z : α → β → γ => fun j i => z i j)
      (Measure.pi fun _ : α => Measure.pi fun _ : β => μ)
      (Measure.pi fun _ : β => Measure.pi fun _ : α => μ) := by
  let e := Equiv.prodComm α β
  have h1 : MeasurePreserving (MeasurableEquiv.curry α β γ)
      (Measure.pi fun _ : α × β => μ)
      (Measure.pi fun _ : α => Measure.pi fun _ : β => μ) :=
    ⟨(MeasurableEquiv.curry _ _ _).measurable, by simpa only [Measure.infinitePi_eq_pi] using Measure.infinitePi_map_curry (fun (_ : α) (_ : β) => μ)⟩
  have h2 : MeasurePreserving (MeasurableEquiv.curry β α γ)
      (Measure.pi fun _ : β × α => μ)
      (Measure.pi fun _ : β => Measure.pi fun _ : α => μ) :=
    ⟨(MeasurableEquiv.curry _ _ _).measurable, by simpa only [Measure.infinitePi_eq_pi] using Measure.infinitePi_map_curry (fun (_ : β) (_ : α) => μ)⟩
  have h3 := measurePreserving_piCongrLeft (fun _ : β × α => μ) e
  refine (h2.comp (h3.comp (h1.symm _))).congr (by fun_prop) ?_
  refine Eventually.of_forall fun z => ?_
  funext j i
  change (Equiv.piCongrLeft (fun _ => γ) e) (Function.uncurry z) (e (i,j)) = z i j
  exact Equiv.piCongrLeft_apply_apply _ _ _ _

private def spinRows {d m : ℕ} (U : RowRotation m) (A : AngularArray d m) :
    AngularArray d m := fun i x y => U (toLp 2 fun j => A j x y) i

private lemma gaussianSpin {d m : ℕ} (U : RowRotation m) :
    MeasurePreserving (spinRows (d := d) U) (angularLaw d m) (angularLaw d m) := by
  let E := MeasurableEquiv.toLp 2 (Fin m → ℝ)
  have hp : MeasurePreserving E (standardPointLaw m) (stdGaussian (RotationSpace m)) :=
    ⟨E.measurable, map_pi_eq_stdGaussian⟩
  have hU : MeasurePreserving U (stdGaussian (RotationSpace m)) (stdGaussian (RotationSpace m)) :=
    ⟨U.continuous.measurable, stdGaussian_map U⟩
  have h1 := gaussianTranspose (α := Fin m) (β := Fin d) (standardPointLaw d)
  have h2 := gaussianTranspose (α := Fin m) (β := Fin d) (gaussianReal 0 1)
  have h3 := gaussianTranspose (α := Fin d) (β := Fin m) (gaussianReal 0 1)
  have h4 := gaussianTranspose (α := Fin d) (β := Fin m) (standardPointLaw d)
  have h5 := measurePreserving_pi (fun _ : Fin d => standardPointLaw m)
    (fun _ => standardPointLaw m) (fun _ => (hp.symm E).comp (hU.comp hp))
  let ν := Measure.pi fun _ : Fin m => standardPointLaw d
  exact h4.comp ((measurePreserving_pi (fun _ : Fin d => ν) (fun _ => ν)
    (fun _ => h3.comp (h5.comp h2))).comp h1)

private def joinRows {d m : ℕ} (r : RadialArray d m) (A : AngularArray d m) :
    ProxySample d m := fun i => ((r i).1, (r i).2, A i)

private lemma joinRows_preserving (d m : ℕ) :
    MeasurePreserving (fun p : RadialArray d m × AngularArray d m => joinRows p.1 p.2)
      ((radialLaw d m).prod (angularLaw d m)) (noiseLaw d m) := by
  let G := Fin d → ℝ
  let A := Fin d → Fin d → ℝ
  let γ := standardPointLaw d
  let ν := Measure.pi fun _ : Fin d => γ
  have hp2 := measurePreserving_arrowProdEquivProdArrow (G × G) A (Fin m)
    (fun _ => γ.prod γ) (fun _ => ν)
  have hp1 := measurePreserving_pi (fun _ : Fin m => (γ.prod γ).prod ν)
    (fun _ => rowNoiseLaw d) (fun _ => measurePreserving_prodAssoc γ γ ν)
  exact hp1.comp (hp2.symm _)


private def angularResponse {d m : ℕ} (A : AngularArray d m) (D : Mat d) :
    RotationSpace m := toLp 2 fun i => frobInner (tracelessGaussian (A i)) D

private lemma angularResponse_spin {d m : ℕ} (U : RowRotation m) (A : AngularArray d m)
    {D : Mat d} (hs : D.IsSymm) (ht : D.trace = 0) :
    angularResponse (spinRows U A) D = U (angularResponse A D) := by
  have hprobe (M : Fin d → Fin d → ℝ) :
      frobInner (tracelessGaussian M) D = ∑ x, ∑ y, M x y * D x y := by
    exact gaussianMap_of_probe (m := 2) (fun _ => (0, 0, M)) D hs ht (0 : Fin 1)
  have h (N : AngularArray d m) :
      angularResponse N D = ∑ x, ∑ y, D x y • (toLp 2 (fun i => N i x y) : RotationSpace m) := by
    ext i
    simp only [angularResponse, ofLp_toLp, hprobe, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [h A]
  simp only [map_sum, map_smul]
  ext i
  simp only [angularResponse, spinRows, ofLp_toLp, hprobe, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

private lemma commonLevel_iff_axis {d m : ℕ} (hd : 0 < d) (B : Fin m → Mat d) :
    commonLevel B ↔ ∃ X : Mat d, X.PosSemidef ∧ frobInner (traceAxis d) X = 1 ∧
      ∃ b : ℝ, ∀ i, frobInner (B i) X = b := by
  constructor
  · rintro ⟨X, hX, hx, b, h⟩
    let a := frobInner (traceAxis d) X
    have ha : 0 < a := by
      have htr : 0 < X.trace :=
        lt_of_le_of_ne hX.trace_nonneg (Ne.symm (mt hX.trace_eq_zero_iff.mp hx))
      unfold a traceAxis
      rw [frobInner_smul_left, frobInner_one_left]
      positivity
    refine ⟨a⁻¹ • X, hX.smul (inv_pos.mpr ha).le, ?_, a⁻¹ * b, ?_⟩
    · rw [frobInner_comm, frobInner_smul_left, frobInner_comm]
      exact inv_mul_cancel₀ ha.ne'
    · intro i
      rw [frobInner_comm, frobInner_smul_left, frobInner_comm, h i]
  · rintro ⟨X, hX, ht, h⟩
    refine ⟨X, hX, ?_, h⟩
    intro he
    rw [he, frobInner_comm, frobInner_zero_left] at ht
    exact zero_ne_one ht

private lemma trace_axis_center {d : ℕ} (hd : 0 < d) (X : Mat d) (hX : X.PosSemidef)
    (ht : frobInner (traceAxis d) X = 1) :
    (X - traceAxis d).IsSymm ∧ (X - traceAxis d).trace = 0 := by
  refine ⟨(Matrix.isHermitian_iff_isSymm.mp hX.isHermitian).sub (Matrix.isSymm_one.smul _), ?_⟩
  have h : frobInner (traceAxis d) (X - traceAxis d) = 0 := by
    rw [frobInner_sub_right, ht, traceAxis_inner hd, sub_self]
  unfold traceAxis at h
  rw [frobInner_smul_left, frobInner_one_left] at h
  exact (mul_eq_zero.mp h).resolve_left (by positivity)

private lemma traceless_frob_axis {d : ℕ} (hd : 0 < d) (M : Fin d → Fin d → ℝ) :
    frobInner (tracelessGaussian M) (traceAxis d) = 0 := by
  have hp : (d:ℝ) ≠ 0 := by positivity
  rw [frobInner_comm, traceAxis, frobInner_smul_left, frobInner_one_left]
  simp [tracelessGaussian, Matrix.trace_sub, Matrix.trace_smul, hp]

private lemma rotated_constraints {m : ℕ} (hm : 2 ≤ m)
    (p q y : RotationSpace m) (hp : p ≠ 0) (U : RowRotation m)
    (hU : U p = EuclideanSpace.single ⟨m-1, by omega⟩ ‖p‖)
    (hQ : U q = EuclideanSpace.single ⟨0, by omega⟩ ‖q‖) :
    (∃ c : ℝ, q + y = c • p) ↔
      ∀ i : Fin (m-1), U y (Fin.castLE (Nat.sub_le m 1) i) =
        if i.val = 0 then -‖q‖ else 0 := by
  let k : Fin m := ⟨m-1, by omega⟩
  let o : Fin m := ⟨0, by omega⟩
  have hc (c : ℝ) : q + y = c • p ↔ ∀ j : Fin m,
      (if j = o then ‖q‖ else 0) + U y j = c * (if j = k then ‖p‖ else 0) := by
    rw [← U.injective.eq_iff, map_add, map_smul, hU, hQ]
    constructor
    · intro h j
      have h' := congrArg (fun v : RotationSpace m => v j) h
      simpa [o, k, EuclideanSpace.single, PiLp.single_apply] using h'
    · intro h
      ext j
      simpa [o, k, EuclideanSpace.single, PiLp.single_apply] using h j
  constructor
  · rintro ⟨c, h⟩ i
    have hx := (hc c).mp h (Fin.castLE (Nat.sub_le m 1) i)
    have hk : Fin.castLE (Nat.sub_le m 1) i ≠ k := by
      intro hh
      have he := congrArg Fin.val hh
      simp [Fin.castLE, k] at he
      omega
    have ho : Fin.castLE (Nat.sub_le m 1) i = o ↔ i.val = 0 := Fin.ext_iff
    simp only [hk, ite_false, ho, mul_zero] at hx
    split_ifs at hx ⊢ <;> linarith
  · intro h
    refine ⟨U y k / ‖p‖, (hc _).mpr ?_⟩
    intro j
    by_cases hj : j = k
    · have hko : k ≠ o := by
        simp only [k, o, ne_eq, Fin.mk.injEq]
        omega
      simp [hj, hko, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hp)]
    · have hj' : j.val < m-1 := by
        have : j.val ≠ m-1 := fun he => hj (Fin.ext he)
        omega
      have he : U y j = if j = o then -‖q‖ else 0 := by
        simp only [Fin.ext_iff]
        exact h ⟨j.val, hj'⟩
      simp only [hj, ite_false, he, mul_zero]
      split <;> simp

private lemma align_load {d m : ℕ} (hm : 2 ≤ m) (z : ProxySample d m)
    (hw : ∀ i, 0 < proxyWeight (z i)) :
    let s i := oneLegScale d (radiusSq (z i).1) (radiusSq (z i).2.1)
    ∃ c : ℝ, ∃ p q : RotationSpace m,
      (∀ i, p i = (s i)⁻¹) ∧ (∀ i, q i = (proxyT (z i) - c) * (s i)⁻¹) ∧
      p ≠ 0 ∧ ⟪p, q⟫ = 0 ∧ ‖q‖ = Real.sqrt (traceLoad z) := by
  intro s
  let B := ∑ i, proxyWeight (z i) * proxyT (z i)
  let W := ∑ i, proxyWeight (z i)
  let c := B / W
  let p : RotationSpace m := toLp 2 fun i => (s i)⁻¹
  let q : RotationSpace m := toLp 2 fun i => (proxyT (z i)-c) * (s i)⁻¹
  let i : Fin m := ⟨0, by omega⟩
  have hW : W ≠ 0 := ne_of_gt <| Finset.sum_pos' (fun j _ => (hw j).le)
    ⟨i, Finset.mem_univ _, hw i⟩
  have he (j : Fin m) : (s j)⁻¹ ^ 2 = proxyWeight (z j) := by
    rw [inv_pow]; rfl
  refine ⟨c,p,q,fun _ => rfl,fun _ => rfl, ?_, ?_, ?_⟩
  · intro hp
    have hz : (s i)⁻¹ = 0 := congrArg (fun v : RotationSpace m => v i) hp
    have hh := hw i
    rw [← he, hz] at hh
    simp at hh
  · rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    have hlin (j : Fin m) : q.ofLp j * (star p.ofLp) j =
        proxyWeight (z j) * proxyT (z j) - c * proxyWeight (z j) := by
      simp only [p, q, Pi.star_apply, star_trivial, ← he]
      ring
    simp_rw [hlin, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change B - c*W = 0
    rw [show c = B / W from rfl, div_mul_cancel₀ _ hW, sub_self]
  · rw [← Real.sqrt_sq (norm_nonneg q), EuclideanSpace.real_norm_sq_eq]
    congr 1
    have hlin (j : Fin m) : q.ofLp j ^ 2 = proxyWeight (z j) * proxyT (z j)^2 -
        2*c*(proxyWeight (z j) * proxyT (z j)) + c^2 * proxyWeight (z j) := by
      simp only [q, mul_pow, he]
      ring
    simp_rw [hlin, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change _ - 2*c*B+c^2*W = (∑ j, proxyWeight (z j) * proxyT (z j)^2) - B^2/W
    unfold c
    field_simp
    ring

private lemma oneLeg_rotate_fixed {d m : ℕ} (hd : 0 < d) (hm : 2 ≤ m) (r : RadialArray d m)
    (hw : ∀ i, 0 < proxyWeight ((joinRows r 0) i)) :
    ∃ U : RowRotation m, ∀ A : AngularArray d m,
      commonLevel (fun i => oneLegRow (joinRows r A i)) ↔ alignedReach (joinRows r (spinRows U A)) := by
  let z := joinRows r 0
  let s i := oneLegScale d (radiusSq (z i).1) (radiusSq (z i).2.1)
  obtain ⟨c,p,q,hp,hq,hpn,ho,hn⟩ := align_load hm z hw
  obtain ⟨U,hU,hQ⟩ := align_two_vectors hm p q hpn ho
  have hs (i : Fin m) : s i ≠ 0 := by
    intro hi
    have hw' : 0 < ((s i)^2)⁻¹ := hw i
    simp [hi] at hw'
  refine ⟨U, fun A => ?_⟩
  rw [commonLevel_iff_axis hd, alignedReach, reachSet, Set.mem_ofPred_eq,
    and_iff_right (Real.sqrt_nonneg _)]
  refine exists_congr fun X => and_congr_right fun hX => and_congr_right fun ht => ?_
  let y := angularResponse A (X - traceAxis d)
  have he (i : Fin m) :
      frobInner (oneLegRow (joinRows r A i)) X = proxyT (z i) + s i * y i := by
    rw [oneLegRow, frobInner_add_left, frobInner_smul_left, frobInner_smul_left, ht, mul_one]
    simp only [y, angularResponse, ofLp_toLp, frobInner_sub_right,
      traceless_frob_axis hd, sub_zero]
    rfl
  have hac : (∃ b : ℝ, ∀ i, frobInner (oneLegRow (joinRows r A i)) X = b) ↔
      ∃ b : ℝ, q + y = b • p := by
    constructor
    · rintro ⟨b, hb⟩
      refine ⟨b-c, ?_⟩
      ext i
      have hh := hb i
      rw [he] at hh
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hp, hq]
      change (proxyT (z i) - c) * (s i)⁻¹ + y i = (b-c) * (s i)⁻¹
      field_simp [hs i]
      linarith
    · rintro ⟨b,hb⟩
      refine ⟨b+c, fun i => ?_⟩
      rw [he]
      have hh := congrArg (fun v : RotationSpace m => v i) hb
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hp, hq] at hh
      change (proxyT (z i) - c) * (s i)⁻¹ + y i = b * (s i)⁻¹ at hh
      field_simp [hs i] at hh
      linarith
  obtain ⟨hds, hdt⟩ := trace_axis_center hd X hX ht
  rw [hac, rotated_constraints hm p q y hpn U hU hQ, hn]
  unfold y
  rw [← angularResponse_spin U A hds hdt]
  rfl

/-- Condition on all scalar inputs, eliminate the common level and rotate the remaining
m−1 equations. Each fixed radial fiber uses its own rotation. Integrating the two measurable
events avoids any measurability assumption about the choice of rotation. -/
theorem oneLeg_conditional_rotation {d m : ℕ} (hd : 0 < d) (hm : 2 ≤ m)
    (hk : m < d*(d+1)/2) :
    oneLegProb d m = ((noiseLaw d m) {z | alignedReach z}).toReal := by
  let S := {z : ProxySample d m | commonLevel (fun i => oneLegRow (z i))}
  let T := {z : ProxySample d m | traceLoad z ≤ capacity z ^ 2}
  have hS : MeasurableSet S := by
    have hh (z : ProxySample d m) : hybridRows z 0 = fun i => oneLegRow (z i) := by
      funext i
      simp [hybridRows]
    simpa only [hh, S] using measurableSet_hybridCommonLevel d m 0
  have hT : MeasurableSet T := by
    have hL : Measurable (@traceLoad d m) := by
      unfold traceLoad proxyWeight proxyT oneLegScale traceCoordinate radiusSq
      fun_prop
    exact measurableSet_le hL ((measurable_capacity hd hm hk).pow_const 2)
  have hreach : ∀ᵐ z ∂noiseLaw d m, alignedReach z ↔ z ∈ T := by
    filter_upwards [capacity_interval hd hm hk] with z hz
    simp only [T, Set.mem_ofPred_eq, alignedReach, hz.2, Set.mem_Icc, Real.sqrt_nonneg, true_and]
    rw [Real.sqrt_le_iff]
    simp [hz.1.le]
  have hp := joinRows_preserving d m
  have hw := Measure.ae_ae_of_ae_prod (hp.quasiMeasurePreserving.ae (ae_proxyWeight_pos hd))
  have hc := Measure.ae_ae_of_ae_prod (hp.quasiMeasurePreserving.ae hreach)
  change ((noiseLaw d m) S).toReal = _
  apply congrArg ENNReal.toReal
  calc
    _ = (noiseLaw d m) T := by
      rw [← hp.measure_preimage hS.nullMeasurableSet, ← hp.measure_preimage hT.nullMeasurableSet,
        Measure.prod_apply (hS.preimage hp.measurable), Measure.prod_apply (hT.preimage hp.measurable)]
      apply lintegral_congr_ae
      filter_upwards [hw, hc] with r hr hc'
      obtain ⟨A₀,h₀⟩ := hr.exists
      obtain ⟨U, hU⟩ := oneLeg_rotate_fixed hd hm r h₀
      have hspin := gaussianSpin (d := d) U
      rw [← hspin.measure_preimage
        ((hT.preimage hp.measurable).preimage (measurable_prodMk_left (x := r))).nullMeasurableSet]
      apply measure_congr
      filter_upwards [hspin.quasiMeasurePreserving.ae hc'] with A ha
      exact (hU A).trans ha
    _ = _ := measure_congr (hreach.mono fun _ hz => hz.symm)

end

/-- Exact finite capacity representation obtained by rotating the contrast equations
and using the endpoints of their feasible reach interval. -/
theorem oneLegProb_eq_capacity {d m : ℕ} (hd : 0 < d) (hm : 2 ≤ m)
    (hk : m < d*(d+1)/2) :
    oneLegProb d m =
      ((noiseLaw d m) {z | traceLoad z ≤ capacity z ^ 2}).toReal := by
  rw [oneLeg_conditional_rotation hd hm hk]
  congr 1
  apply measure_congr
  filter_upwards [capacity_interval hd hm hk] with z hz
  simp only [alignedReach, hz.2, Set.mem_Icc, Real.sqrt_nonneg, true_and]
  rw [Real.sqrt_le_iff]
  simp [hz.1.le]

def rescale (d m : ℕ) (x : ℝ) : ℝ :=
  (d : ℝ) / (2 * ((m - 1 : ℕ) : ℝ)) * (x - ((m - 1 : ℕ) : ℝ))

def capacityStat {d m : ℕ} (z : ProxySample d m) : ℝ := rescale d m (capacity z ^ 2)
def loadStat {d m : ℕ} (z : ProxySample d m) : ℝ := rescale d m (traceLoad z)

theorem oneLegProb_eq_crossing {d m : ℕ} (hd : 0 < d) (hm : 2 ≤ m)
    (hk : m < d*(d+1)/2) :
    oneLegProb d m = ((noiseLaw d m) {z | loadStat z ≤ capacityStat z}).toReal := by
  rw [oneLegProb_eq_capacity hd hm hk]
  congr 2
  ext z
  have hn : 0 < m - 1 := by omega
  have hpos : 0 < (d : ℝ) / (2 * ((m - 1 : ℕ) : ℝ)) := by positivity
  simp [loadStat, capacityStat, rescale, mul_le_mul_iff_right₀ hpos]

/-- The two Gaussian length vectors are independent of the angular matrix array. -/
theorem indep_radial_angular (d m : ℕ) :
    IndepFun (fun z : Fin m → RowNoise d => fun i => ((z i).1, (z i).2.1))
      (fun z => fun i => (z i).2.2) (noiseLaw d m) := by
  let G := Fin d → ℝ
  let A := Fin d → Fin d → ℝ
  let R := Fin m → (G × G)
  let Q := Fin m → A
  let γ : Measure G := standardPointLaw d
  let ν : Measure A := Measure.pi fun _ : Fin d => γ
  let r := fun z : Fin m → RowNoise d => fun i => ((z i).1, (z i).2.1)
  let a := fun z : Fin m → RowNoise d => fun i => (z i).2.2
  let e : RowNoise d → (G × G) × A := fun z => ((z.1, z.2.1), z.2.2)
  have he : MeasurePreserving e (rowNoiseLaw d) ((γ.prod γ).prod ν) := by
    exact (measurePreserving_prodAssoc γ γ ν).symm
  have hrmeas : Measurable r := by
    apply measurable_pi_iff.mpr
    intro i
    exact (measurable_pi_apply i).fst.prodMk (measurable_pi_apply i).snd.fst
  have hameas : Measurable a := by
    apply measurable_pi_iff.mpr
    intro i
    exact (measurable_pi_apply i).snd.snd
  have hp1 : MeasurePreserving (fun z i => e (z i)) (noiseLaw d m)
      (Measure.pi fun _ : Fin m => (γ.prod γ).prod ν) := by
    exact measurePreserving_pi _ _ (fun _ => he)
  have hp2 : MeasurePreserving (MeasurableEquiv.arrowProdEquivProdArrow (G × G) A (Fin m))
      (Measure.pi fun _ : Fin m => (γ.prod γ).prod ν)
      ((Measure.pi fun _ : Fin m => γ.prod γ).prod (Measure.pi fun _ : Fin m => ν)) := by
    exact measurePreserving_arrowProdEquivProdArrow (G × G) A (Fin m)
      (fun _ => γ.prod γ) (fun _ => ν)
  have hp := hp2.comp hp1
  have hpair : (fun z => (r z, a z)) =
      (MeasurableEquiv.arrowProdEquivProdArrow (G × G) A (Fin m)) ∘ (fun z i => e (z i)) := by
    rfl
  have hjoint : (noiseLaw d m).map (fun z => (r z, a z)) =
      (Measure.pi fun _ : Fin m => γ.prod γ).prod (Measure.pi fun _ : Fin m => ν) := by
    rw [hpair]
    exact hp.map_eq
  rw [indepFun_iff_map_prod_eq_prod_map_map hrmeas.aemeasurable hameas.aemeasurable]
  rw [hjoint]
  have hfst : (Measure.map Prod.fst
      (((Measure.pi fun _ : Fin m => γ.prod γ).prod (Measure.pi fun _ : Fin m => ν)))) =
      Measure.pi fun _ : Fin m => γ.prod γ := by simp
  have hsnd : (Measure.map Prod.snd
      (((Measure.pi fun _ : Fin m => γ.prod γ).prod (Measure.pi fun _ : Fin m => ν)))) =
      Measure.pi fun _ : Fin m => ν := by simp
  have hr : (noiseLaw d m).map r = Measure.pi fun _ : Fin m => γ.prod γ := by
    have h := congrArg (fun μ : Measure (R × Q) => μ.map Prod.fst) hjoint
    rw [Measure.map_map measurable_fst (hrmeas.prodMk hameas), hfst] at h
    exact h
  have ha : (noiseLaw d m).map a = Measure.pi fun _ : Fin m => ν := by
    have h := congrArg (fun μ : Measure (R × Q) => μ.map Prod.snd) hjoint
    rw [Measure.map_map measurable_snd (hrmeas.prodMk hameas), hsnd] at h
    exact h
  rw [hr, ha]

/-- Independence is exact at each d: the load uses only g,g' and the capacity only the
iid angular arrays. -/
theorem indep_load_capacity {d m : ℕ} (hd : 0 < d) (hm : 2 ≤ m)
    (hk : m < d*(d+1)/2) :
    IndepFun (@loadStat d m) (@capacityStat d m) (noiseLaw d m) := by
  let G := Fin d → ℝ
  let A := Fin d → Fin d → ℝ
  let r := fun z : Fin m → RowNoise d => fun i => ((z i).1, (z i).2.1)
  let a := fun z : Fin m → RowNoise d => fun i => (z i).2.2
  let L := fun q : Fin m → (G × G) =>
    @loadStat d m (fun i => ((q i).1, ((q i).2, fun _ _ => 0)))
  let C := fun q : Fin m → A =>
    @capacityStat d m (fun i => ((fun _ => 0), ((fun _ => 0), q i)))
  have hL : Measurable L := by
    dsimp [L, loadStat, rescale, traceLoad, proxyWeight, proxyT, oneLegScale,
      traceCoordinate, radiusSq]
    fun_prop
  have hc := measurable_capacity hd hm hk
  have hC : Measurable C := by
    dsimp [C, capacityStat, rescale]
    fun_prop
  have hcomp := (indep_radial_angular d m).comp hL hC
  have hLeq : L ∘ r = @loadStat d m := rfl
  have hCeq : C ∘ a = @capacityStat d m := rfl
  rw [hLeq, hCeq] at hcomp
  exact hcomp

/-! ## Gaussian limit of the radial load -/

/-- Distribution-function convergence to N(a,v), using a standard unit-variance CDF.
Positive limiting variances are stated separately at uses of this predicate. -/
def ProxyGaussianLimit (m : ℕ → ℕ) (X : (d : ℕ) → ProxySample d (m d) → ℝ)
    (a v : ℝ) : Prop :=
  ∀ t : ℝ, Tendsto (fun d => ((noiseLaw d (m d)) {z | X d z ≤ t}).toReal) atTop
    (𝓝 (Phi ((t-a)/Real.sqrt v)))

private lemma gaussianReal_Iic_scaled (a v t : ℝ) (hv : 0 < v) :
    (gaussianReal a v.toNNReal).real (Set.Iic t) = Phi ((t-a)/Real.sqrt v) := by
  have heq : gaussianReal a v.toNNReal =
      ((gaussianReal 0 1).map (fun x : ℝ => Real.sqrt v * x)).map (fun x : ℝ => a + x) := by
    rw [gaussianReal_map_const_mul, gaussianReal_map_const_add, mul_zero, zero_add, mul_one]
    have he : v.toNNReal = NNReal.mk ((Real.sqrt v)^2) (sq_nonneg _) := by
      ext
      exact (Real.coe_toNNReal v hv.le).trans (Real.sq_sqrt hv.le).symm
    rw [he]
  rw [heq, map_measureReal_apply (by fun_prop) measurableSet_Iic,
    map_measureReal_apply (by fun_prop) (measurableSet_Iic.preimage (by fun_prop)),
    Phi, cdf_eq_real]
  congr 1
  ext x
  change a + Real.sqrt v * x ≤ t ↔ x ≤ (t-a) / Real.sqrt v
  rw [le_div_iff₀ (Real.sqrt_pos.2 hv), mul_comm x]
  constructor <;> intro h <;> linarith

/-- Characteristic functions characterize the normal CDF limit on the varying row spaces.
Measurability is only used to compute the half-line probabilities for large dimensions. -/
theorem proxyGaussianLimit_iff_charFun {m : ℕ → ℕ}
    {X : (d : ℕ) → ProxySample d (m d) → ℝ} {a v : ℝ} (hv : 0 < v)
    (hX : ∀ᶠ d : ℕ in atTop, AEMeasurable (X d) (noiseLaw d (m d))) :
    ProxyGaussianLimit m X a v ↔ ∀ t : ℝ, Tendsto (fun d =>
      charFun ((noiseLaw d (m d)).map (X d)) t) atTop
        (𝓝 (charFun (gaussianReal a v.toNNReal) t)) := by
  let μ (d : ℕ) : ProbabilityMeasure ℝ := ⟨(noiseLaw d (m d)).map (X d), inferInstance⟩
  let ν : ProbabilityMeasure ℝ := ⟨gaussianReal a v.toNNReal, inferInstance⟩
  have heq (x : ℝ) : (fun d => (μ d : Measure ℝ).real (Set.Iic x)) =ᶠ[atTop]
      (fun d => ((noiseLaw d (m d)) {z | X d z ≤ x}).toReal) := by
    filter_upwards [hX] with d hd
    exact map_measureReal_apply_of_aemeasurable hd measurableSet_Iic
  have hν (x : ℝ) : (ν : Measure ℝ).real (Set.Iic x) = Phi ((x-a)/Real.sqrt v) :=
    gaussianReal_Iic_scaled a v x hv
  change ProxyGaussianLimit m X a v ↔ ∀ t : ℝ, Tendsto (fun d =>
      charFun (μ d : Measure ℝ) t) atTop (𝓝 (charFun (ν : Measure ℝ) t))
  rw [← ProbabilityMeasure.tendsto_iff_tendsto_charFun]
  constructor
  · intro h
    apply tendsto_probabilityMeasure_of_Iic
    intro x
    rw [hν]
    exact (h x).congr' (heq x).symm
  · intro h x
    let : NullSingletonClass (gaussianReal a v.toNNReal) :=
      nullSingletonClass_gaussianReal (ne_of_gt (Real.toNNReal_pos.mpr hv))
    have hb : (ν : Measure ℝ) (frontier (Set.Iic x)) = 0 := by
      rw [frontier_Iic]
      exact measure_singleton (μ := gaussianReal a v.toNNReal) x
    have hprob := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h hb
    have hreal : Tendsto (fun d => (μ d : Measure ℝ).real (Set.Iic x)) atTop
        (𝓝 ((ν : Measure ℝ).real (Set.Iic x))) :=
      (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hprob
    rw [hν] at hreal
    exact hreal.congr' (heq x)

theorem proxy_charFun_difference {d m : ℕ} {X Y : ProxySample d m → ℝ}
    (hx : AEMeasurable X (noiseLaw d m)) (hy : AEMeasurable Y (noiseLaw d m))
    (hi : IndepFun X Y (noiseLaw d m)) (t : ℝ) :
    charFun ((noiseLaw d m).map (fun z => X z - Y z)) t =
      charFun ((noiseLaw d m).map X) t * charFun ((noiseLaw d m).map Y) (-t) := by
  have hi' : IndepFun X (fun z => -Y z) (noiseLaw d m) :=
    hi.comp measurable_id measurable_neg
  have hnY : AEMeasurable (fun z => -Y z) (noiseLaw d m) := hy.neg
  have hn : charFun ((noiseLaw d m).map (fun z => -Y z)) t =
      charFun ((noiseLaw d m).map Y) (-t) := by
    rw [charFun_apply_real, charFun_apply_real,
      integral_map hnY (by fun_prop), integral_map hy (by fun_prop)]
    simp only [Complex.ofReal_neg, neg_mul, mul_neg]
  simp only [sub_eq_add_neg]
  rw [hi'.charFun_map_fun_add_eq_mul hx hnY, Pi.mul_apply, hn]

private lemma gaussianReal_charFun_diff (a b u v t : ℝ) (hu : 0 < u) (hv : 0 < v) :
    charFun (gaussianReal a u.toNNReal) t * charFun (gaussianReal b v.toNNReal) (-t) =
      charFun (gaussianReal (a-b) (u+v).toNNReal) t := by
  rw [charFun_gaussianReal, charFun_gaussianReal, charFun_gaussianReal, ← Complex.exp_add,
    Real.coe_toNNReal u hu.le, Real.coe_toNNReal v hv.le,
    Real.coe_toNNReal _ (add_pos hu hv).le]
  congr 1
  push_cast
  ring

def energySum {d m : ℕ} (z : ProxySample d m) : ℝ :=
  (d : ℝ) / (2 * ((m-1 : ℕ) : ℝ)) *
    ∑ i, (traceEnergy (z i) - populationLoad d)

private def centeredTrace {d : ℕ} (z : RowNoise d) : ℝ := traceEnergy z - populationLoad d

private lemma centeredTrace_mean {d : ℕ} (h : Integrable (@traceEnergy d) (rowNoiseLaw d)) :
    (∫ z, centeredTrace z ∂rowNoiseLaw d) = 0 := by
  dsimp [centeredTrace]
  rw [integral_sub h (integrable_const (populationLoad d))]
  simp only [integral_const, probReal_univ, one_smul]
  rw [←populationLoad]
  ring

private lemma centeredTrace_second {d : ℕ} :
    (∫ z, (centeredTrace z)^2 ∂rowNoiseLaw d) = energyVariance d := by
  rfl

private lemma centeredTrace_taylor_memLp {d : ℕ}
    (h : MemLp (@centeredTrace d) 3 (rowNoiseLaw d)) :
    MemLp id 3 ((rowNoiseLaw d).map (@centeredTrace d)) := by
  have hctm : AEStronglyMeasurable (centeredTrace) (rowNoiseLaw d) := by
    unfold centeredTrace traceEnergy proxyWeight proxyT oneLegScale traceCoordinate radiusSq
    fun_prop
  refine (memLp_map_measure_iff (f := (@centeredTrace d)) (g := id) (p := 3)
    (by fun_prop) hctm.aemeasurable).mpr ?_
  simpa only [Function.comp_def, id_eq] using h

private lemma measurable_centeredTrace (d : ℕ) : Measurable (@centeredTrace d) := by
  unfold centeredTrace traceEnergy proxyWeight proxyT oneLegScale traceCoordinate radiusSq
  fun_prop

private lemma centeredTrace_charFun_bound {d : ℕ} {C : ℝ}
    (hint : Integrable (fun z : RowNoise d => |traceEnergy z - populationLoad d|^3) (rowNoiseLaw d))
    (hbound : (∫ z, |traceEnergy z - populationLoad d|^3 ∂rowNoiseLaw d) ≤ C)
    {t : ℝ} (ht : 0 < t) :
    ‖charFun ((rowNoiseLaw d).map (@centeredTrace d)) t -
      (1 - (energyVariance d : ℂ) * (t : ℂ)^2 / 2)‖ ≤ C * t^3 / 2 := by
  let ν := (rowNoiseLaw d).map (@centeredTrace d)
  have hct := (measurable_centeredTrace d).aemeasurable (μ := rowNoiseLaw d)
  have h3 : MemLp (@centeredTrace d) 3 (rowNoiseLaw d) := by
    rw [← integrable_norm_rpow_iff hct.aestronglyMeasurable (by norm_num) (by norm_num)]
    norm_num [Real.norm_eq_abs, centeredTrace]
    exact hint
  have hi : Integrable (@traceEnergy d) (rowNoiseLaw d) := by
    have h := (h3.integrable (by norm_num)).add (integrable_const (populationLoad d))
    simpa only [Pi.add_def, centeredTrace, sub_add_cancel] using h
  have hν : MemLp id (↑(3:ℕ) : ℝ≥0∞) ν := by
    simpa using centeredTrace_taylor_memLp h3
  have hc := contDiff_charFun hν
  have hdiff := uniqueDiffOn_Icc ht
  have hder : ∀ y ∈ Set.Icc 0 t, ‖iteratedDerivWithin 3 (charFun ν) (Set.Icc 0 t) y‖ ≤ C := by
    intro y hy
    rw [iteratedDerivWithin_eq_iteratedDeriv hdiff hc.contDiffAt hy, iteratedDeriv_charFun hν,
      norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
    apply (norm_integral_le_integral_norm _).trans
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_mul,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    dsimp [ν]
    rw [integral_map hct (by fun_prop)]
    exact hbound
  have htar : taylorWithinEval (charFun ν) 2 (Set.Icc 0 t) 0 t =
      taylorWithinEval (charFun ν) 2 Set.univ 0 t := by
    rw [taylor_within_apply, taylor_within_apply]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ 3 := (Finset.mem_range.mp hk).le
    have hc' := contDiff_charFun (n := k) (hν.mono_exponent (by exact_mod_cast hk'))
    rw [iteratedDerivWithin_eq_iteratedDeriv hdiff hc'.contDiffAt (Set.left_mem_Icc.mpr ht.le),
      iteratedDerivWithin_univ]
  have h := taylor_mean_remainder_bound (n := 2) (f := charFun ν)
    (by convert hc.contDiffOn using 1; norm_num) (Set.right_mem_Icc.mpr ht.le) hder
  rw [htar, taylorWithinEval_charFun_two_zero hct (hν.mono_exponent (by norm_num)),
    centeredTrace_mean hi] at h
  simp only [Pi.pow_apply, centeredTrace_second, Complex.ofReal_zero, zero_mul, add_zero,
    sub_zero, Nat.factorial_two, Nat.cast_ofNat] at h
  exact h

private lemma energySum_charFun (d m : ℕ) (t : ℝ) :
    charFun ((noiseLaw d m).map (@energySum d m)) t =
      (charFun ((rowNoiseLaw d).map (@centeredTrace d))
        ((d : ℝ) / (2 * ((m-1 : ℕ) : ℝ)) * t)) ^ m := by
  let Z (i : Fin m) (z : ProxySample d m) := centeredTrace (z i)
  have hi : iIndepFun Z (noiseLaw d m) := iIndepFun_pi
    (X := fun _ : Fin m => @centeredTrace d) (μ := fun _ => rowNoiseLaw d)
    (fun _ => (measurable_centeredTrace d).aemeasurable)
  have hZ (i : Fin m) : Measurable (Z i) :=
    (measurable_centeredTrace d).comp (measurable_pi_apply i)
  have hlaw (i : Fin m) : (noiseLaw d m).map (Z i) = (rowNoiseLaw d).map (@centeredTrace d) := by
    have hp := measurePreserving_eval (fun _ : Fin m => rowNoiseLaw d) i
    change (noiseLaw d m).map (centeredTrace ∘ Function.eval i) = _
    rw [← Measure.map_map (measurable_centeredTrace d) hp.measurable]
    rw [show (noiseLaw d m).map (Function.eval i) = rowNoiseLaw d from hp.map_eq]
  change charFun ((noiseLaw d m).map
    (fun z => (d : ℝ) / (2 * ((m-1 : ℕ) : ℝ)) * ∑ i, Z i z)) t = _
  rw [charFun_map_mul_comp (Finset.aemeasurable_fun_sum _ (fun i _ => (hZ i).aemeasurable)),
    (hi.restrict _).charFun_map_fun_finsetSum_eq_prod (fun i _ => (hZ i).aemeasurable)]
  simp [hlaw]

private lemma proxy_norm_pow_sub_pow {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (n : ℕ) :
    ‖x^n - y^n‖ ≤ n * ‖x-y‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, show x^n*x-y^n*y = (x^n-y^n)*x + y^n*(x-y) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul, norm_pow, Nat.cast_succ, add_mul, one_mul]
    exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) hx).trans ih)
      (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hy))

private lemma proxy_charFun_pow_tendsto {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (f : ℕ → ℂ) (hf : ∀ d, ‖f d‖ ≤ 1) (t : ℝ)
    (hlim : Tendsto (fun d => (m d : ℂ) * (f d - 1)) atTop (𝓝 (-(t:ℂ)^2))) :
    Tendsto (fun d => (f d) ^ (m d)) atTop (𝓝 (Complex.exp (-(t:ℂ)^2))) := by
  let g (d : ℕ) : ℂ := 1 + (-(t:ℂ)^2) / m d
  have hbase : Tendsto (fun d => (g d) ^ (m d)) atTop (𝓝 (Complex.exp (-(t:ℂ)^2))) :=
    (Complex.tendsto_one_add_div_pow_exp _).comp hm
  have hm' : Tendsto (fun d => (m d : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  have hg : ∀ᶠ d in atTop, ‖g d‖ ≤ 1 := by
    filter_upwards [hm'.eventually_gt_atTop (t^2)] with d hd
    have hp : 0 < (m d : ℝ) := lt_of_le_of_lt (sq_nonneg _) hd
    have he : g d = ((1 - t^2/(m d : ℝ) : ℝ) : ℂ) := by
      simp [g, sub_eq_add_neg, neg_div]
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr
      ((div_le_one hp).mpr hd.le))]
    exact sub_le_self _ (by positivity)
  have herr : Tendsto (fun d => ‖f d ^ m d - g d ^ m d‖) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (hg.mono fun d h => proxy_norm_pow_sub_pow (hf d) h (m d)) ?_
    have h := (tendsto_iff_norm_sub_tendsto_zero.mp hlim)
    refine h.congr' ?_
    filter_upwards [hm.eventually_gt_atTop 0] with d hd
    have hp : (m d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    rw [show ((m d : ℂ) * (f d - 1) - -(t:ℂ)^2) = (m d : ℂ) * (f d - g d) by
      unfold g; field_simp; ring, norm_mul, Complex.norm_natCast]
  have hzero : Tendsto (fun d => f d ^ m d - g d ^ m d) atTop (𝓝 (0:ℂ)) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr herr
  simpa only [sub_add_cancel, zero_add] using hzero.add hbase

private lemma energy_frequency_limit {m : ℕ → ℕ} {α : ℝ} (hm : CriticalScale m α) (t : ℝ) :
    let r := fun d : ℕ => (d : ℝ) / (2 * ((m d-1 : ℕ) : ℝ)) * t
    Tendsto r atTop (𝓝 0) ∧ Tendsto (fun d => (m d : ℝ) * (r d)^2) atTop (𝓝 (t^2)) := by
  intro r
  have hs : Tendsto (fun d : ℕ => 1/(d:ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hn : Tendsto (fun d : ℕ => ((m d-1 : ℕ) : ℝ)/(d : ℝ)^2) atTop (𝓝 (1/4)) := by
    have h := hm.sampleCount_div_sq.sub (hs.mul hs)
    norm_num at h
    apply h.congr'
    filter_upwards [hm.eventually_interior] with d hd
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.1.ne'
    rw [Nat.cast_sub (by omega : 1 ≤ m d), Nat.cast_one]
    field_simp
  have hscale : Tendsto (fun d : ℕ => (d : ℝ) * r d) atTop (𝓝 (2*t)) := by
    have h := ((tendsto_const_nhds (x := (1:ℝ))).div (hn.const_mul 2) (by norm_num)).mul_const t
    norm_num at h
    apply h.congr'
    filter_upwards [hm.eventually_interior] with d hd
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.1.ne'
    unfold r
    field_simp
  constructor
  · have h := hscale.mul hs
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with d hd
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    field_simp
  · have h := hm.sampleCount_div_sq.mul (hscale.pow 2)
    rw [show (1:ℝ)/4 * (2*t)^2 = t^2 by ring] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with d hd
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    field_simp

private lemma energySum_tendsto_charFun_pos {m : ℕ → ℕ} {α : ℝ} (hm : CriticalScale m α)
    (h : TraceMoments) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun d => charFun ((noiseLaw d (m d)).map energySum) t) atTop
      (𝓝 (Complex.exp (-(t:ℂ)^2))) := by
  let r := fun d : ℕ => (d : ℝ) / (2 * ((m d-1 : ℕ) : ℝ)) * t
  let f (d : ℕ) := charFun ((rowNoiseLaw d).map (@centeredTrace d)) (r d)
  have hmt : Tendsto m atTop atTop :=
    tendsto_atTop_mono' atTop (hm.eventually_admissible.mono fun _ h => h.2) tendsto_id
  simp_rw [energySum_charFun]
  apply proxy_charFun_pow_tendsto hmt f (fun _ => norm_charFun_le_one _) t
  obtain ⟨hr, hr2⟩ := energy_frequency_limit hm t
  change Tendsto r atTop (𝓝 0) at hr
  change Tendsto (fun d => (m d : ℝ) * r d ^ 2) atTop (𝓝 (t ^ 2)) at hr2
  obtain ⟨C, hC⟩ := h.third_bound
  have herr : Tendsto (fun d => (m d : ℂ) * (f d -
      (1 - (energyVariance d : ℂ) * (r d : ℂ)^2 / 2))) atTop (𝓝 0) := by
    have hb : Tendsto (fun d => (m d : ℝ) * (C * r d ^ 3 / 2)) atTop (𝓝 0) := by
      have hsmall := ((hr2.mul hr).const_mul C).div_const 2
      rw [mul_zero, mul_zero, zero_div] at hsmall
      exact hsmall.congr fun d => by ring
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hb
    filter_upwards [hC, hm.eventually_interior] with d hc hd
    have hrp : 0 < r d := by
      have hp : 0 < (m d - 1 : ℕ) := by omega
      have := hd.1
      unfold r
      positivity
    rw [norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (centeredTrace_charFun_bound hc.1 hc.2 hrp) (by positivity)
  have hmain : Tendsto (fun d => (-((m d : ℝ) * r d ^ 2) * energyVariance d / 2 : ℝ))
      atTop (𝓝 (-t^2)) := by
    simpa only [mul_div_cancel_right₀ _ (by norm_num : (2:ℝ) ≠ 0)] using
      (hr2.neg.mul h.variance_limit).div_const 2
  have hmain' := (Complex.continuous_ofReal.tendsto _).comp hmain
  have hsum := herr.add hmain'
  rw [zero_add, Complex.ofReal_neg, Complex.ofReal_pow] at hsum
  refine hsum.congr fun d => ?_
  simp only [Function.comp_apply, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_natCast, Complex.ofReal_pow, Complex.ofReal_ofNat]
  ring

/-- Lyapunov CLT for independent rows. Here d/(2√m) tends to one, explaining the chosen
normalization for the fluctuations. -/
theorem centered_energy_CLT {m : ℕ → ℕ} {α : ℝ} (hm : CriticalScale m α)
    (h : TraceMoments) : ProxyGaussianLimit m (fun _ => energySum) 0 2 := by
  have hmeas (d : ℕ) : Measurable (@energySum d (m d)) := by
    unfold energySum traceEnergy proxyWeight proxyT oneLegScale traceCoordinate radiusSq
    fun_prop
  refine (proxyGaussianLimit_iff_charFun (by norm_num : (0:ℝ) < 2)
    (Eventually.of_forall fun d => (hmeas d).aemeasurable)).mpr ?_
  intro t
  rcases lt_trichotomy t 0 with ht|rfl|ht
  · have hp := energySum_tendsto_charFun_pos hm h (neg_pos.mpr ht)
    have h' := (Complex.continuous_conj.tendsto _).comp hp
    simpa [Function.comp_def, charFun_neg, charFun_gaussianReal, ← Complex.exp_conj] using h'
  · simp
  · simpa [charFun_gaussianReal] using energySum_tendsto_charFun_pos hm h ht

/-! ## The sample centering correction is negligible

The centering correction is `(∑ w x)² / ∑ w` with `w` the inverse-radius weight and
`x = T − b` the centered trace coordinate. Its mean vanishes because `b` is the
population weighted mean, so only a variance bound and a lower tail bound on `∑ w`
enter. -/

/-- The inverse-radius weight is integrable in dimensions above two. -/
private lemma proxyWeight_integrable {d : ℕ} (hd : 2 < d) :
    Integrable (fun z : RowNoise d => proxyWeight z) (rowNoiseLaw d) := by
  let γ := standardPointLaw d
  let π : Measure (Fin d → Fin d → ℝ) := Measure.pi fun _ : Fin d => γ
  let D : ℝ := (d : ℝ)^2
  have hfst : MeasurePreserving (fun z : RowNoise d => z.1) (rowNoiseLaw d) γ :=
    measurePreserving_fst
  have hsnd : MeasurePreserving (fun z : RowNoise d => z.2.1) (rowNoiseLaw d) γ :=
    measurePreserving_fst.comp measurePreserving_snd
  have hR1 : ∀ᵐ z ∂rowNoiseLaw d, 0 < radiusSq z.1 :=
    hfst.quasiMeasurePreserving.ae (ae_standardPoint_radius_pos (by omega : 0 < d))
  have hR2 : ∀ᵐ z ∂rowNoiseLaw d, 0 < radiusSq z.2.1 :=
    hsnd.quasiMeasurePreserving.ae (ae_standardPoint_radius_pos (by omega : 0 < d))
  have hw : ∀ᵐ z ∂rowNoiseLaw d,
      proxyWeight z = (D * (radiusSq z.1)⁻¹) * (radiusSq z.2.1)⁻¹ := by
    filter_upwards [hR1, hR2] with z h1 h2
    dsimp [proxyWeight, oneLegScale, D]
    rw [div_pow, Real.sq_sqrt (by positivity : 0 ≤ radiusSq z.1 * radiusSq z.2.1)]
    field_simp [ne_of_gt h1, ne_of_gt h2]
  have hp : MeasurePreserving (fun q : (Fin d → ℝ) × (Fin d → Fin d → ℝ) => q.1)
      (γ.prod π) γ := measurePreserving_fst
  have hi := integrable_standardPoint_inv_one hd
  have hIi : Integrable (fun q : (Fin d → ℝ) × (Fin d → Fin d → ℝ) =>
      (radiusSq q.1)⁻¹) (γ.prod π) := hp.integrable_comp_of_integrable hi
  apply (integrable_congr hw).mpr
  change Integrable (fun z : RowNoise d => _ * (radiusSq z.2.1)⁻¹) (γ.prod (γ.prod π))
  exact (hi.const_mul D).mul_prod hIi

/-- The inverse-radius weight has first moment `d²/(d−2)²`. -/
private lemma proxyWeight_integral {d : ℕ} (hd : 2 < d) :
    (∫ z : RowNoise d, proxyWeight z ∂rowNoiseLaw d) = (d:ℝ)^2 / ((d:ℝ)-2)^2 := by
  let γ := standardPointLaw d
  let π : Measure (Fin d → Fin d → ℝ) := Measure.pi fun _ : Fin d => γ
  let D : ℝ := (d : ℝ)^2
  have hfst : MeasurePreserving (fun z : RowNoise d => z.1) (rowNoiseLaw d) γ :=
    measurePreserving_fst
  have hsnd : MeasurePreserving (fun z : RowNoise d => z.2.1) (rowNoiseLaw d) γ :=
    measurePreserving_fst.comp measurePreserving_snd
  have hR1 : ∀ᵐ z ∂rowNoiseLaw d, 0 < radiusSq z.1 :=
    hfst.quasiMeasurePreserving.ae (ae_standardPoint_radius_pos (by omega : 0 < d))
  have hR2 : ∀ᵐ z ∂rowNoiseLaw d, 0 < radiusSq z.2.1 :=
    hsnd.quasiMeasurePreserving.ae (ae_standardPoint_radius_pos (by omega : 0 < d))
  have hw : ∀ᵐ z ∂rowNoiseLaw d,
      proxyWeight z = (D * (radiusSq z.1)⁻¹) * (radiusSq z.2.1)⁻¹ := by
    filter_upwards [hR1, hR2] with z h1 h2
    dsimp [proxyWeight, oneLegScale, D]
    rw [div_pow, Real.sq_sqrt (by positivity : 0 ≤ radiusSq z.1 * radiusSq z.2.1)]
    field_simp [ne_of_gt h1, ne_of_gt h2]
  have hp : MeasurePreserving (fun q : (Fin d → ℝ) × (Fin d → Fin d → ℝ) => q.1)
      (γ.prod π) γ := measurePreserving_fst
  have hi := integrable_standardPoint_inv_one hd
  have hIi : Integrable (fun q : (Fin d → ℝ) × (Fin d → Fin d → ℝ) =>
      (radiusSq q.1)⁻¹) (γ.prod π) := hp.integrable_comp_of_integrable hi
  have hI : (∫ q : (Fin d → ℝ) × (Fin d → Fin d → ℝ), (radiusSq q.1)⁻¹ ∂γ.prod π) =
      1 / ((d : ℝ) - 2) := by
    calc
      _ = ∫ g, (radiusSq g)⁻¹ ∂(γ.prod π).map (fun q => q.1) :=
        (integral_map hp.aemeasurable (by fun_prop [radiusSq] :
          Measurable (fun g : Fin d → ℝ => (radiusSq g)⁻¹)).aestronglyMeasurable).symm
      _ = _ := by rw [hp.map_eq]; exact standardPoint_inv_one hd
  rw [integral_congr_ae hw]
  change (∫ z, (D * (radiusSq z.1)⁻¹) * (radiusSq z.2.1)⁻¹ ∂γ.prod (γ.prod π)) = _
  rw [integral_prod_mul
      (fun x : Fin d → ℝ => D * (radiusSq x)⁻¹)
      (fun q : (Fin d → ℝ) × (Fin d → Fin d → ℝ) => (radiusSq q.1)⁻¹), hI,
      integral_const_mul, standardPoint_inv_one hd]
  dsimp [D]
  field_simp

/-- The weighted trace coordinate is integrable. -/
private lemma proxyWeight_proxyT_integrable {d : ℕ} (hd : 2 < d) :
    Integrable (fun z : RowNoise d => proxyWeight z * proxyT z) (rowNoiseLaw d) := by
  let γ := standardPointLaw d
  let π : Measure (Fin d → Fin d → ℝ) := Measure.pi fun _ : Fin d => γ
  let D : ℝ := (d : ℝ)^2
  have hfst : MeasurePreserving (fun z : RowNoise d => z.1) (rowNoiseLaw d) γ :=
    measurePreserving_fst
  have hsnd : MeasurePreserving (fun z : RowNoise d => z.2.1) (rowNoiseLaw d) γ :=
    measurePreserving_fst.comp measurePreserving_snd
  have hR1 : ∀ᵐ z ∂rowNoiseLaw d, 0 < radiusSq z.1 :=
    hfst.quasiMeasurePreserving.ae (ae_standardPoint_radius_pos (by omega : 0 < d))
  have hR2 : ∀ᵐ z ∂rowNoiseLaw d, 0 < radiusSq z.2.1 :=
    hsnd.quasiMeasurePreserving.ae (ae_standardPoint_radius_pos (by omega : 0 < d))
  have hw : ∀ᵐ z ∂rowNoiseLaw d,
      proxyWeight z = (D * (radiusSq z.1)⁻¹) * (radiusSq z.2.1)⁻¹ := by
    filter_upwards [hR1, hR2] with z h1 h2
    dsimp [proxyWeight, oneLegScale, D]
    rw [div_pow, Real.sq_sqrt (by positivity : 0 ≤ radiusSq z.1 * radiusSq z.2.1)]
    field_simp [ne_of_gt h1, ne_of_gt h2]
  have hp : MeasurePreserving (fun q : (Fin d → ℝ) × (Fin d → Fin d → ℝ) => q.1)
      (γ.prod π) γ := measurePreserving_fst
  have hi := integrable_standardPoint_inv_one hd
  have hIi : Integrable (fun q : (Fin d → ℝ) × (Fin d → Fin d → ℝ) =>
      (radiusSq q.1)⁻¹) (γ.prod π) := hp.integrable_comp_of_integrable hi
  have hn : ∀ᵐ z ∂rowNoiseLaw d, proxyWeight z * proxyT z =
      (D / Real.sqrt (2*d) * ((radiusSq z.1 - d) * (radiusSq z.1)⁻¹)) *
        (radiusSq z.2.1)⁻¹ := by
    filter_upwards [hw] with z hwz
    rw [hwz]
    dsimp [proxyT, traceCoordinate]
    ring
  have hni : ∀ᵐ g ∂γ, (radiusSq g - d) * (radiusSq g)⁻¹ =
      1 - d * (radiusSq g)⁻¹ := by
    filter_upwards [ae_standardPoint_radius_pos (by omega : 0 < d)] with g hg
    field_simp [ne_of_gt hg]
  apply (integrable_congr hn).mpr
  change Integrable (fun z : RowNoise d => _ * (radiusSq z.2.1)⁻¹) (γ.prod (γ.prod π))
  have hf : Integrable (fun x : Fin d → ℝ =>
      D / Real.sqrt (2*d) * ((radiusSq x - d) * (radiusSq x)⁻¹)) γ := by
    apply Integrable.const_mul
    apply (integrable_congr hni).mpr
    exact (integrable_const 1).sub (hi.const_mul (d : ℝ))
  exact hf.mul_prod hIi

/-- The centered weighted trace has mean zero. -/
private lemma proxyWeight_centered_integral {d : ℕ} (hd : 2 < d) :
    (∫ z : RowNoise d, proxyWeight z * (proxyT z - weightedCenter d) ∂rowNoiseLaw d) = 0 := by
  have hMi := proxyWeight_integrable hd
  have hNi := proxyWeight_proxyT_integrable hd
  have hMval : (∫ z, proxyWeight z ∂rowNoiseLaw d) = (d:ℝ)^2 / ((d:ℝ)-2)^2 :=
    proxyWeight_integral hd
  have hM0 : (∫ z, proxyWeight z ∂rowNoiseLaw d) ≠ 0 := by
    rw [hMval]
    have h2 : (2:ℝ) < d := by exact_mod_cast hd
    apply div_ne_zero
    · positivity
    · have : (0:ℝ) < (d:ℝ) - 2 := by linarith
      positivity
  have hsplit : (∫ z, proxyWeight z * (proxyT z - weightedCenter d) ∂rowNoiseLaw d)
      = (∫ z, proxyWeight z * proxyT z ∂rowNoiseLaw d) -
        weightedCenter d * (∫ z, proxyWeight z ∂rowNoiseLaw d) := by
    rw [← integral_const_mul, ← integral_sub hNi (hMi.const_mul (weightedCenter d))]
    apply integral_congr_ae
    filter_upwards with z
    ring
  rw [hsplit]
  have hc : weightedCenter d * (∫ z, proxyWeight z ∂rowNoiseLaw d) =
      (∫ z, proxyWeight z * proxyT z ∂rowNoiseLaw d) := by
    rw [weightedCenter]
    exact div_mul_cancel₀ _ hM0
  rw [hc, sub_self]

/-- Second moment of the inverse-radius weight: `d⁴/((d−2)(d−4))²`. -/
private lemma proxyWeight_sq_moment {d : ℕ} (hd : 4 < d) :
    Integrable (fun z : RowNoise d => proxyWeight z ^ 2) (rowNoiseLaw d) ∧
      (∫ z : RowNoise d, proxyWeight z ^ 2 ∂rowNoiseLaw d) =
        (d:ℝ)^4 / (((d:ℝ)-2)*((d:ℝ)-4))^2 := by
  let γ := standardPointLaw d
  let π : Measure (Fin d → Fin d → ℝ) := Measure.pi fun _ : Fin d => γ
  let D : ℝ := (d : ℝ)^2
  have hfst : MeasurePreserving (fun z : RowNoise d => z.1) (rowNoiseLaw d) γ :=
    measurePreserving_fst
  have hsnd : MeasurePreserving (fun z : RowNoise d => z.2.1) (rowNoiseLaw d) γ :=
    measurePreserving_fst.comp measurePreserving_snd
  have hR1 : ∀ᵐ z ∂rowNoiseLaw d, 0 < radiusSq z.1 :=
    hfst.quasiMeasurePreserving.ae (ae_standardPoint_radius_pos (by omega : 0 < d))
  have hR2 : ∀ᵐ z ∂rowNoiseLaw d, 0 < radiusSq z.2.1 :=
    hsnd.quasiMeasurePreserving.ae (ae_standardPoint_radius_pos (by omega : 0 < d))
  have hwlin : ∀ᵐ z ∂rowNoiseLaw d,
      proxyWeight z = (D * (radiusSq z.1)⁻¹) * (radiusSq z.2.1)⁻¹ := by
    filter_upwards [hR1, hR2] with z h1 h2
    dsimp [proxyWeight, oneLegScale, D]
    rw [div_pow, Real.sq_sqrt (by positivity : 0 ≤ radiusSq z.1 * radiusSq z.2.1)]
    field_simp [ne_of_gt h1, ne_of_gt h2]
  have hw : ∀ᵐ z ∂rowNoiseLaw d,
      proxyWeight z ^ 2 = (D^2 * (radiusSq z.1 ^ 2)⁻¹) * (radiusSq z.2.1 ^ 2)⁻¹ := by
    filter_upwards [hwlin] with z hz
    rw [hz, show ((D * (radiusSq z.1)⁻¹) * (radiusSq z.2.1)⁻¹) ^ 2 =
      (D^2 * (radiusSq z.1 ^ 2)⁻¹) * (radiusSq z.2.1 ^ 2)⁻¹ by
        rw [mul_pow, mul_pow, ← inv_pow, ← inv_pow]]
  have hp : MeasurePreserving (fun q : (Fin d → ℝ) × (Fin d → Fin d → ℝ) => q.1)
      (γ.prod π) γ := measurePreserving_fst
  have hi := integrable_standardPoint_inv_two hd
  have hIi : Integrable (fun q : (Fin d → ℝ) × (Fin d → Fin d → ℝ) =>
      (radiusSq q.1 ^ 2)⁻¹) (γ.prod π) := hp.integrable_comp_of_integrable hi
  have hI : (∫ q : (Fin d → ℝ) × (Fin d → Fin d → ℝ), (radiusSq q.1 ^ 2)⁻¹ ∂γ.prod π) =
      1 / (((d : ℝ) - 2) * ((d : ℝ) - 4)) := by
    calc
      _ = ∫ g, (radiusSq g ^ 2)⁻¹ ∂(γ.prod π).map (fun q => q.1) :=
        (integral_map hp.aemeasurable (by fun_prop [radiusSq] :
          Measurable (fun g : Fin d → ℝ => (radiusSq g ^ 2)⁻¹)).aestronglyMeasurable).symm
      _ = _ := by rw [hp.map_eq]; exact standardPoint_inv_two hd
  have hInt : Integrable (fun z : RowNoise d => proxyWeight z ^ 2) (rowNoiseLaw d) := by
    apply (integrable_congr hw).mpr
    change Integrable (fun z : RowNoise d => _ * (radiusSq z.2.1 ^ 2)⁻¹) (γ.prod (γ.prod π))
    exact (hi.const_mul (D^2)).mul_prod hIi
  refine ⟨hInt, ?_⟩
  rw [integral_congr_ae hw]
  change (∫ z, (D^2 * (radiusSq z.1 ^ 2)⁻¹) * (radiusSq z.2.1 ^ 2)⁻¹
    ∂γ.prod (γ.prod π)) = _
  rw [integral_prod_mul
      (fun x : Fin d → ℝ => D^2 * (radiusSq x ^ 2)⁻¹)
      (fun q : (Fin d → ℝ) × (Fin d → Fin d → ℝ) => (radiusSq q.1 ^ 2)⁻¹), hI,
      integral_const_mul, standardPoint_inv_two hd]
  dsimp [D]
  field_simp

/-- Second moment of the centered weighted trace: `d³/((d−4)²(d−2))`. -/
private lemma proxyWeight_centered_sq_moment {d : ℕ} (hd : 4 < d) :
    Integrable (fun z : RowNoise d => (proxyWeight z * (proxyT z - weightedCenter d))^2)
        (rowNoiseLaw d) ∧
      (∫ z : RowNoise d, (proxyWeight z * (proxyT z - weightedCenter d))^2 ∂rowNoiseLaw d) =
        (d:ℝ)^3 / (((d:ℝ)-4)^2 * ((d:ℝ)-2)) := by
  let γ := standardPointLaw d
  let π : Measure (Fin d → Fin d → ℝ) := Measure.pi fun _ : Fin d => γ
  let D : ℝ := (d : ℝ)^2
  have hfst : MeasurePreserving (fun z : RowNoise d => z.1) (rowNoiseLaw d) γ :=
    measurePreserving_fst
  have hsnd : MeasurePreserving (fun z : RowNoise d => z.2.1) (rowNoiseLaw d) γ :=
    measurePreserving_fst.comp measurePreserving_snd
  have hR1 : ∀ᵐ z ∂rowNoiseLaw d, 0 < radiusSq z.1 :=
    hfst.quasiMeasurePreserving.ae (ae_standardPoint_radius_pos (by omega : 0 < d))
  have hR2 : ∀ᵐ z ∂rowNoiseLaw d, 0 < radiusSq z.2.1 :=
    hsnd.quasiMeasurePreserving.ae (ae_standardPoint_radius_pos (by omega : 0 < d))
  have hwlin : ∀ᵐ z ∂rowNoiseLaw d,
      proxyWeight z = (D * (radiusSq z.1)⁻¹) * (radiusSq z.2.1)⁻¹ := by
    filter_upwards [hR1, hR2] with z h1 h2
    dsimp [proxyWeight, oneLegScale, D]
    rw [div_pow, Real.sq_sqrt (by positivity : 0 ≤ radiusSq z.1 * radiusSq z.2.1)]
    field_simp [ne_of_gt h1, ne_of_gt h2]
  have hprod2a : Real.sqrt (2/(d:ℝ)) * Real.sqrt ((d:ℝ)*2) = 2 := by
    rw [← Real.sqrt_mul (by positivity)]
    have h4 : (2:ℝ)/(d:ℝ) * ((d:ℝ)*2) = 4 := by
      field_simp
      norm_num
    rw [h4, show (4:ℝ) = 2^2 by ring, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  have hprod2b : Real.sqrt ((d:ℝ)*2) * Real.sqrt (2/(d:ℝ)) = 2 := by
    rw [mul_comm, hprod2a]
  have hx : ∀ g : Fin d → ℝ,
      (radiusSq g - (d:ℝ))/Real.sqrt (2*d) - weightedCenter d =
        (radiusSq g - ((d:ℝ)-2))/Real.sqrt (2*d) := by
    intro g
    have hb : weightedCenter d = -Real.sqrt (2 / (d:ℝ)) := weightedCenter_oneLeg (by omega : 2 < d)
    have hs : Real.sqrt (2*d) ≠ 0 := by positivity
    rw [hb, show Real.sqrt (2*(d:ℝ)) = Real.sqrt ((d:ℝ)*2) by rw [mul_comm]]
    field_simp
    rw [hprod2b]
    ring
  have hw : ∀ᵐ z ∂rowNoiseLaw d,
      (proxyWeight z * (proxyT z - weightedCenter d))^2 =
        ((D^2/(2*d)) * ((radiusSq z.1 - ((d:ℝ)-2))^2 / radiusSq z.1^2)) *
          (radiusSq z.2.1^2)⁻¹ := by
    filter_upwards [hwlin, hR1, hR2] with z hz h1 h2
    have hs2 : Real.sqrt ((d:ℝ)*2) ^ 2 = 2*(d:ℝ) := by
      rw [Real.sq_sqrt (by positivity)]
      ring
    rw [hz]
    dsimp only [proxyT, traceCoordinate]
    rw [hx (z.1), show Real.sqrt (2*(d:ℝ)) = Real.sqrt ((d:ℝ)*2) by rw [mul_comm]]
    have hd0 : (d:ℝ) ≠ 0 := by positivity
    have hsne : Real.sqrt ((d:ℝ)*2) ≠ 0 := by positivity
    field_simp [ne_of_gt h1, ne_of_gt h2, hd0, hsne]
    rw [hs2]
    ring
  have hp : MeasurePreserving (fun q : (Fin d → ℝ) × (Fin d → Fin d → ℝ) => q.1)
      (γ.prod π) γ := measurePreserving_fst
  have hi := integrable_standardPoint_inv_two hd
  have hIi : Integrable (fun q : (Fin d → ℝ) × (Fin d → Fin d → ℝ) =>
      (radiusSq q.1 ^ 2)⁻¹) (γ.prod π) := hp.integrable_comp_of_integrable hi
  have hI : (∫ q : (Fin d → ℝ) × (Fin d → Fin d → ℝ), (radiusSq q.1 ^ 2)⁻¹ ∂γ.prod π) =
      1 / (((d : ℝ) - 2) * ((d : ℝ) - 4)) := by
    calc
      _ = ∫ g, (radiusSq g ^ 2)⁻¹ ∂(γ.prod π).map (fun q => q.1) :=
        (integral_map hp.aemeasurable (by fun_prop [radiusSq] :
          Measurable (fun g : Fin d → ℝ => (radiusSq g ^ 2)⁻¹)).aestronglyMeasurable).symm
      _ = _ := by rw [hp.map_eq]; exact standardPoint_inv_two hd
  have hpt : ∀ᵐ g ∂γ, (radiusSq g - ((d:ℝ)-2))^2 / radiusSq g^2 =
      1 - 2*((d:ℝ)-2)*(radiusSq g)⁻¹ + ((d:ℝ)-2)^2*(radiusSq g^2)⁻¹ := by
    filter_upwards [ae_standardPoint_radius_pos (by omega : 0 < d)] with g hg
    field_simp [ne_of_gt hg]
    ring
  have hi1 := integrable_standardPoint_inv_one (by omega : 2 < d)
  have hi2 := integrable_standardPoint_inv_two hd
  have hquad : (∫ g : Fin d → ℝ, (radiusSq g - ((d:ℝ)-2))^2 / radiusSq g^2 ∂γ) =
      2/((d:ℝ)-4) := by
    rw [integral_congr_ae hpt]
    rw [integral_add (f := fun g => 1 - 2*((d:ℝ)-2)*(radiusSq g)⁻¹)
      (g := fun g => ((d:ℝ)-2)^2*(radiusSq g^2)⁻¹)
      ((integrable_const 1).sub (hi1.const_mul (2*((d:ℝ)-2)))) (hi2.const_mul _),
      integral_sub (integrable_const 1) (hi1.const_mul (2*((d:ℝ)-2))),
      integral_const, integral_const_mul, integral_const_mul,
      standardPoint_inv_one (by omega : 2 < d), standardPoint_inv_two hd,
      probReal_univ, smul_eq_mul, one_mul]
    have hd2 : (d:ℝ)-2 ≠ 0 := by
      have : (4:ℝ) < (d:ℝ) := by exact_mod_cast hd
      linarith
    have hd4 : (d:ℝ)-4 ≠ 0 := by
      have : (4:ℝ) < (d:ℝ) := by exact_mod_cast hd
      linarith
    field_simp
    ring
  have hInt : Integrable
      (fun z : RowNoise d => (proxyWeight z * (proxyT z - weightedCenter d))^2)
      (rowNoiseLaw d) := by
    apply (integrable_congr hw).mpr
    change Integrable (fun z : RowNoise d =>
      _ * (radiusSq z.2.1 ^ 2)⁻¹) (γ.prod (γ.prod π))
    have hf : Integrable (fun x : Fin d → ℝ =>
        (D^2/(2*d)) * ((radiusSq x - ((d:ℝ)-2))^2 / radiusSq x^2)) γ := by
      apply Integrable.const_mul
      exact (integrable_congr hpt).mpr
        (((integrable_const 1).sub (hi1.const_mul (2*((d:ℝ)-2)))).add
          (hi2.const_mul _))
    exact hf.mul_prod hIi
  refine ⟨hInt, ?_⟩
  rw [integral_congr_ae hw]
  change (∫ z, ((D^2/(2*d)) * ((radiusSq z.1 - ((d:ℝ)-2))^2 / radiusSq z.1^2)) *
    (radiusSq z.2.1^2)⁻¹ ∂γ.prod (γ.prod π)) = _
  rw [integral_prod_mul
      (fun x : Fin d → ℝ => (D^2/(2*d)) * ((radiusSq x - ((d:ℝ)-2))^2 / radiusSq x^2))
      (fun q : (Fin d → ℝ) × (Fin d → Fin d → ℝ) => (radiusSq q.1^2)⁻¹), hI,
      integral_const_mul, hquad]
  dsimp [D]
  field_simp

/-- Integrals of finite sums over a product of identically distributed samples. -/
private lemma integral_sum_eval {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (f : Ω → ℝ) (hf : Integrable f ν) :
    (∫ z : ι → Ω, ∑ i, f (z i) ∂(Measure.pi fun _ : ι => ν)) =
      (Fintype.card ι : ℝ) * ∫ y, f y ∂ν := by
  rw [integral_finsetSum]
  · have he (i : ι) : (∫ z : ι → Ω, f (z i) ∂(Measure.pi fun _ : ι => ν)) = ∫ y, f y ∂ν :=
      integral_comp_eval (μ := fun _ : ι => ν) (i := i) hf.aestronglyMeasurable
    simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · intro i _
    exact (measurePreserving_eval (μ := fun _ : ι => ν) (i := i)).integrable_comp_of_integrable hf

/-- Integrability of finite sums over a product of identically distributed samples. -/
private lemma integrable_sum_eval {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (f : Ω → ℝ) (hf : Integrable f ν) :
    Integrable (fun z : ι → Ω => ∑ i, f (z i)) (Measure.pi fun _ : ι => ν) :=
  integrable_finsetSum (s := Finset.univ) (f := fun i (z : ι → Ω) => f (z i))
    (fun i _ =>
      (measurePreserving_eval (μ := fun _ : ι => ν) (i := i)).integrable_comp_of_integrable hf)

/-- Variances of finite sums over a product of identically distributed samples. -/
private lemma variance_sum_eval {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (f : Ω → ℝ) (hf : MemLp f 2 ν) :
    Var[fun z : ι → Ω => ∑ i, f (z i); Measure.pi fun _ : ι => ν] =
      (Fintype.card ι : ℝ) * Var[f; ν] := by
  have h := variance_sum_pi (ι := ι) (Ω := fun _ : ι => Ω) (μ := fun _ : ι => ν)
    (X := fun _ : ι => f) (fun _ => hf)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  have hfun : (∑ i : ι, fun ω : ι → Ω => f (ω i)) = fun z => ∑ i, f (z i) := by
    funext z
    rw [Finset.sum_apply]
  rw [hfun] at h
  exact h

/-- A quotient by a half squared. -/
private lemma div_half_sq (x e : ℝ) (he : e ≠ 0) : x / (e/2)^2 = 4*x/e^2 := by
  field_simp
  norm_num

/-- Division by a quotient. -/
private lemma div_div_two_mul (x y c : ℝ) : x / (y / (2*c)) = 2*c*x/y := by
  by_cases hc : c = 0
  · simp [hc]
  by_cases hy : y = 0
  · simp [hy]
  field_simp

/-- The arithmetic envelope for the centering-correction bound. -/
private lemma center_model_arith {m d μw νw M4 cst EW ε : ℝ}
    (hd : 11 ≤ d) (hm : d^2/8 ≤ m) (hmpos : 0 < m)
    (hμlo : 1 ≤ μw) (hνhi : νw ≤ 4) (hMhi : M4 ≤ 8)
    (hcst : cst ≤ 8/d) (hcst0 : 0 ≤ cst) (hM0 : 0 ≤ M4)
    (hEW : EW = m*μw) (hε : 0 < ε) :
    4*(m*(νw - μw^2))/EW^2 + 2*cst*(m*M4)/(ε*EW) ≤ 128/d^2 + 128/(ε*d) := by
  have h1 : 4*(m*(νw - μw^2))/EW^2 ≤ 128/d^2 := by
    have h3 : νw - μw^2 ≤ 4 := by nlinarith [hνhi, sq_nonneg μw]
    have h4 : (1:ℝ) ≤ μw^2 := one_le_pow₀ hμlo
    have s1 : 4*(m*(νw - μw^2)) ≤ 16*m := by nlinarith [h3, hmpos]
    have s2 : m^2 ≤ EW^2 := by
      rw [hEW, mul_pow]
      nlinarith [h4, hmpos, sq_nonneg m, sq_nonneg μw]
    have hm2 : (0:ℝ) < m^2 := by positivity
    calc 4*(m*(νw - μw^2))/EW^2 ≤ 16*m/EW^2 :=
          div_le_div_of_nonneg_right s1 (by positivity)
      _ ≤ 16*m/m^2 := div_le_div_of_nonneg_left (by positivity) hm2 s2
      _ = 16/m := by field_simp
      _ ≤ 128/d^2 := by
          rw [div_le_iff₀ hmpos]
          rw [show (128:ℝ)/d^2 * m = 128*m/d^2 by ring]
          rw [le_div_iff₀ (by positivity : (0:ℝ) < d^2)]
          nlinarith [hm]
  have h2 : 2*cst*(m*M4)/(ε*EW) ≤ 128/(ε*d) := by
    have hM : cst*M4 ≤ (8/d)*8 := mul_le_mul hcst hMhi hM0 (by positivity)
    have hM2 : cst*M4 ≤ 64/d := by
      calc cst*M4 ≤ (8/d)*8 := hM
        _ = 64/d := by ring
    have hden : m ≤ EW := by
      rw [hEW]
      nlinarith [hμlo, hmpos]
    calc 2*cst*(m*M4)/(ε*EW) ≤ 2*cst*(m*M4)/(ε*m) :=
          div_le_div_of_nonneg_left (by positivity) (mul_pos hε hmpos)
            (mul_le_mul_of_nonneg_left hden hε.le)
      _ = 2*(cst*M4)/ε := by field_simp
      _ ≤ 2*(64/d)/ε := by
          apply div_le_div_of_nonneg_right _ hε.le
          linarith
      _ = 128/(ε*d) := by
          have hd0 : d ≠ 0 := by linarith
          field_simp
          norm_num
  linarith

/-- Coarse bounds on the three one-row moment constants. -/
private lemma weight_moment_bounds {d : ℕ} (hd : 11 ≤ d) :
    (1:ℝ) ≤ (d:ℝ)^2/((d:ℝ)-2)^2 ∧ (d:ℝ)^2/((d:ℝ)-2)^2 ≤ 2 ∧
    (d:ℝ)^4/((((d:ℝ)-2)*((d:ℝ)-4))^2) ≤ 4 ∧
    (d:ℝ)^3/(((d:ℝ)-4)^2*((d:ℝ)-2)) ≤ 8 := by
  have h11 : (11:ℝ) ≤ d := by exact_mod_cast hd
  have h2 : (0:ℝ) < (d:ℝ)-2 := by linarith
  have h4 : (0:ℝ) < (d:ℝ)-4 := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ (by positivity : (0:ℝ) < ((d:ℝ)-2)^2)]
    nlinarith
  · rw [div_le_iff₀ (by positivity : (0:ℝ) < ((d:ℝ)-2)^2)]
    nlinarith
  · have hr : (d:ℝ)^2/(((d:ℝ)-2)*((d:ℝ)-4)) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    calc (d:ℝ)^4/((((d:ℝ)-2)*((d:ℝ)-4))^2)
        = ((d:ℝ)^2/(((d:ℝ)-2)*((d:ℝ)-4)))^2 := by
          field_simp
      _ ≤ 2^2 := by
          exact pow_le_pow_left₀ (by positivity) hr 2
      _ = 4 := by norm_num
  · have h1 : (d:ℝ)/2 ≤ (d:ℝ)-4 := by linarith
    have h2'' : (d:ℝ)/2 ≤ (d:ℝ)-2 := by linarith
    have h1p : (0:ℝ) < (d:ℝ)/2 := by linarith
    have hden : (d:ℝ)^3/8 ≤ ((d:ℝ)-4)^2*((d:ℝ)-2) := by
      have hsq : ((d:ℝ)/2)^2 ≤ ((d:ℝ)-4)^2 := pow_le_pow_left₀ h1p.le h1 2
      calc (d:ℝ)^3/8 = ((d:ℝ)/2)^2 * ((d:ℝ)/2) := by ring
        _ ≤ ((d:ℝ)-4)^2 * ((d:ℝ)-2) :=
            mul_le_mul hsq h2'' h1p.le (by positivity)
    rw [div_le_iff₀ (by positivity : (0:ℝ) < ((d:ℝ)-4)^2*((d:ℝ)-2))]
    linarith

/-- The probability bound at a single dimension. -/
private lemma empirical_bound_d {m : ℕ → ℕ} {d : ℕ} {ε : ℝ} (hε : 0 < ε) (hd : 11 ≤ d)
    (hmlow : (d:ℝ)^2/8 ≤ (m d:ℝ)) :
    ((noiseLaw d (m d)) {z | ε < |(d:ℝ)/(2*((m d-1:ℕ):ℝ)) * centeringRemainder z|}).toReal
      ≤ 128/(d:ℝ)^2 + 128/(ε*(d:ℝ)) := by
  have hd4 : 4 < d := by omega
  have hd2' : 2 < d := by omega
  have h11 : (11:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
  obtain ⟨hμlo, hμhi, hνhi, hMhi⟩ := weight_moment_bounds hd
  set μd : Measure (ProxySample d (m d)) := noiseLaw d (m d) with hμd
  set W : ProxySample d (m d) → ℝ := fun z => ∑ i, proxyWeight (z i) with hW
  set S : ProxySample d (m d) → ℝ :=
    fun z => ∑ i, proxyWeight (z i) * (proxyT (z i) - weightedCenter d) with hS
  set μw : ℝ := (d:ℝ)^2/((d:ℝ)-2)^2 with hμw
  set νw : ℝ := (d:ℝ)^4/((((d:ℝ)-2)*((d:ℝ)-4))^2) with hνw
  set M4 : ℝ := (d:ℝ)^3/(((d:ℝ)-4)^2*((d:ℝ)-2)) with hM4
  set cst : ℝ := (d:ℝ)/(2*((m d-1:ℕ):ℝ)) with hcst
  set EW : ℝ := (m d:ℝ)*μw with hEW
  -- measurability of the one-row functions
  have hmw : Measurable (fun z : RowNoise d => proxyWeight z) := by
    unfold proxyWeight oneLegScale radiusSq
    fun_prop
  have hmt : Measurable (fun z : RowNoise d => proxyT z) := by
    unfold proxyT traceCoordinate radiusSq
    fun_prop
  have hmf : Measurable (fun z : RowNoise d =>
      proxyWeight z * (proxyT z - weightedCenter d)) :=
    hmw.mul (hmt.sub measurable_const)
  have hWm : Measurable W := by
    rw [hW]
    fun_prop
  have hSm : Measurable S := by
    rw [hS]
    fun_prop
  -- one-row moments
  have hwr : Integrable (fun z : RowNoise d => proxyWeight z) (rowNoiseLaw d) :=
    proxyWeight_integrable hd2'
  have hwr2 := proxyWeight_sq_moment hd4
  have hfr : Integrable (fun z : RowNoise d => proxyWeight z * (proxyT z - weightedCenter d))
      (rowNoiseLaw d) := by
    have h : (fun z : RowNoise d => proxyWeight z * (proxyT z - weightedCenter d)) =
        fun z => proxyWeight z * proxyT z - (weightedCenter d) * proxyWeight z := by
      funext z; ring
    rw [h]
    exact (proxyWeight_proxyT_integrable hd2').sub (hwr.const_mul _)
  have hfr2 := proxyWeight_centered_sq_moment hd4
  have hWir : MemLp (fun z : RowNoise d => proxyWeight z) 2 (rowNoiseLaw d) :=
    (memLp_two_iff_integrable_sq hmw.aestronglyMeasurable).mpr hwr2.1
  have hfrmem : MemLp (fun z : RowNoise d =>
      proxyWeight z * (proxyT z - weightedCenter d)) 2 (rowNoiseLaw d) :=
    (memLp_two_iff_integrable_sq hmf.aestronglyMeasurable).mpr hfr2.1
  -- the variance of a row function as second moment minus square of the mean
  have hVarForm (f : RowNoise d → ℝ) (hf : MemLp f 2 (rowNoiseLaw d)) :
      Var[f; rowNoiseLaw d] = (∫ z, f z ^ 2 ∂rowNoiseLaw d) -
        (∫ z, f z ∂rowNoiseLaw d)^2 := by
    rw [variance_eq_integral hf.aemeasurable]
    have hExp : ∀ z, (f z - (∫ y, f y ∂rowNoiseLaw d))^2 =
        f z ^ 2 - (2*(∫ y, f y ∂rowNoiseLaw d)) * f z +
          (∫ y, f y ∂rowNoiseLaw d)^2 := fun z => by ring
    simp only [hExp]
    have h1 := hf.integrable_sq
    have h2 := hf.integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
    have hsplit2 : (∫ z, f z ^ 2 - (2*(∫ y, f y ∂rowNoiseLaw d)) * f z +
        (∫ y, f y ∂rowNoiseLaw d)^2 ∂rowNoiseLaw d) =
        (∫ z, (f z ^ 2 - (2*(∫ y, f y ∂rowNoiseLaw d)) * f z) ∂rowNoiseLaw d) +
          (∫ y, f y ∂rowNoiseLaw d)^2 := by
      have hh := integral_add (μ := rowNoiseLaw d)
        (f := fun z : RowNoise d => f z ^ 2 - (2*(∫ y, f y ∂rowNoiseLaw d)) * f z)
        (g := fun _ => (∫ y, f y ∂rowNoiseLaw d)^2)
        (h1.sub (h2.const_mul _)) (integrable_const _)
      rw [integral_const, smul_eq_mul, probReal_univ, one_mul] at hh
      simpa only using hh
    have hsplit1 : (∫ z, f z ^ 2 - (2*(∫ y, f y ∂rowNoiseLaw d)) * f z ∂rowNoiseLaw d) =
        (∫ z, f z ^ 2 ∂rowNoiseLaw d) -
          (2*(∫ y, f y ∂rowNoiseLaw d)) * (∫ z, f z ∂rowNoiseLaw d) := by
      rw [integral_sub h1 (h2.const_mul _), integral_const_mul]
    rw [hsplit2, hsplit1]
    ring
  have hVarRowW : Var[fun z : RowNoise d => proxyWeight z; rowNoiseLaw d] = νw - μw^2 := by
    rw [hVarForm _ hWir, proxyWeight_integral hd2', hwr2.2, hμw, hνw]
  have hVarRowS : Var[fun z : RowNoise d =>
      proxyWeight z * (proxyT z - weightedCenter d); rowNoiseLaw d] = M4 := by
    rw [hVarForm _ hfrmem, proxyWeight_centered_integral hd2', hfr2.2, hM4]
    ring
  -- sample moments
  have hEWv : (∫ z : ProxySample d (m d), W z ∂μd) = EW := by
    have hmain := integral_sum_eval (ι := Fin (m d)) (Ω := RowNoise d) (ν := rowNoiseLaw d)
      (fun z : RowNoise d => proxyWeight z) hwr
    simpa only [hW, hμd, hEW, hμw, noiseLaw, Fintype.card_fin,
      proxyWeight_integral hd2'] using hmain
  have hS0 : (∫ z : ProxySample d (m d), S z ∂μd) = 0 := by
    have hmain := integral_sum_eval (ι := Fin (m d)) (Ω := RowNoise d) (ν := rowNoiseLaw d)
      (fun z : RowNoise d => proxyWeight z * (proxyT z - weightedCenter d)) hfr
    rw [Fintype.card_fin, proxyWeight_centered_integral hd2', mul_zero] at hmain
    simpa only [hS, hμd, noiseLaw] using hmain
  have hVarW : (∫ z : ProxySample d (m d), (W z - EW)^2 ∂μd) = (m d:ℝ)*(νw - μw^2) := by
    have hmean : μd[W] = EW := hEWv
    have hvar : Var[W; μd] = ∫ z, (W z - EW)^2 ∂μd := by
      rw [variance_eq_integral hWm.aemeasurable]
      have hfuneq : (fun ω : ProxySample d (m d) => (W ω - μd[W])^2) =
          fun ω => (W ω - EW)^2 := by
        funext z
        rw [hmean]
      rw [hfuneq]
    have hrow : Var[W; μd] = (m d:ℝ) * Var[fun z : RowNoise d => proxyWeight z;
        rowNoiseLaw d] := by
      have hmain := variance_sum_eval (ι := Fin (m d)) (Ω := RowNoise d)
        (ν := rowNoiseLaw d) (fun z : RowNoise d => proxyWeight z) hWir
      simpa only [hW, hμd, noiseLaw, Fintype.card_fin] using hmain
    rw [← hvar, hrow, hVarRowW]
  have hS2v : (∫ z : ProxySample d (m d), (S z)^2 ∂μd) = (m d:ℝ)*M4 := by
    have hmean : μd[S] = 0 := hS0
    have hvar : Var[S; μd] = ∫ z, (S z)^2 ∂μd := by
      rw [variance_eq_integral hSm.aemeasurable]
      have hfuneq : (fun ω : ProxySample d (m d) => (S ω - μd[S])^2) =
          fun ω => (S ω)^2 := by
        funext z
        rw [hmean]
        ring
      rw [hfuneq]
    have hrow : Var[S; μd] = (m d:ℝ) * Var[fun z : RowNoise d =>
        proxyWeight z * (proxyT z - weightedCenter d); rowNoiseLaw d] := by
      have hmain := variance_sum_eval (ι := Fin (m d)) (Ω := RowNoise d)
        (ν := rowNoiseLaw d)
        (fun z : RowNoise d => proxyWeight z * (proxyT z - weightedCenter d))
        hfrmem
      simpa only [hS, hμd, noiseLaw, Fintype.card_fin] using hmain
    rw [← hvar, hrow, hVarRowS]
  -- integrability of the squared statistics via Cauchy-Schwarz domination
  have hintW : Integrable (fun z : ProxySample d (m d) => (W z - EW)^2) μd := by
    have hrowI : Integrable (fun z : RowNoise d => (proxyWeight z - μw)^2) (rowNoiseLaw d) := by
      have h1 : (fun z : RowNoise d => (proxyWeight z - μw)^2) =
          fun z => proxyWeight z^2 - (2*μw)*proxyWeight z + μw^2 := by
        funext z; ring
      rw [h1]
      exact (hwr2.1.sub (hwr.const_mul _)).add (integrable_const _)
    have hdomI : Integrable (fun z : ProxySample d (m d) =>
        (m d:ℝ) * ∑ i, (proxyWeight (z i) - μw)^2) μd := by
      have hmain := integrable_sum_eval (ι := Fin (m d)) (Ω := RowNoise d)
        (ν := rowNoiseLaw d) (fun z : RowNoise d => (proxyWeight z - μw)^2) hrowI
      have h' : Integrable (fun z : ProxySample d (m d) =>
          ∑ i, (proxyWeight (z i) - μw)^2) μd := by
        simpa only [hμd, noiseLaw] using hmain
      exact h'.const_mul _
    refine hdomI.mono' ?_ ?_
    · exact ((hWm.sub_const EW).pow_const 2).aestronglyMeasurable
    · filter_upwards with z
      have hEWsum : EW = ∑ _i : Fin (m d), μw := by
        rw [hEW, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hEWsum, hW,
        ← Finset.sum_sub_distrib]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (m d)))
        (fun _ => (1:ℝ)) (fun i => proxyWeight (z i) - μw)
      simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] using hcs
  have hintS : Integrable (fun z : ProxySample d (m d) => (S z)^2) μd := by
    have hrowI : Integrable (fun z : RowNoise d =>
        (proxyWeight z * (proxyT z - weightedCenter d))^2) (rowNoiseLaw d) := hfr2.1
    have hdomI : Integrable (fun z : ProxySample d (m d) =>
        (m d:ℝ) * ∑ i, (proxyWeight (z i) * (proxyT (z i) - weightedCenter d))^2) μd := by
      have hmain := integrable_sum_eval (ι := Fin (m d)) (Ω := RowNoise d)
        (ν := rowNoiseLaw d)
        (fun z : RowNoise d => (proxyWeight z * (proxyT z - weightedCenter d))^2) hrowI
      have h' : Integrable (fun z : ProxySample d (m d) =>
          ∑ i, (proxyWeight (z i) * (proxyT (z i) - weightedCenter d))^2) μd := by
        simpa only [hμd, noiseLaw] using hmain
      exact h'.const_mul _
    refine hdomI.mono' ?_ ?_
    · rw [hS]
      fun_prop
    · filter_upwards with z
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      show (∑ i, proxyWeight (z i) * (proxyT (z i) - weightedCenter d)) ^ 2 ≤
        (m d:ℝ) * ∑ i, (proxyWeight (z i) * (proxyT (z i) - weightedCenter d)) ^ 2
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (m d)))
        (fun _ => (1:ℝ))
        (fun i => proxyWeight (z i) * (proxyT (z i) - weightedCenter d))
      simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] using hcs
  -- structural bounds
  have hmpos : (0:ℝ) < (m d:ℝ) := by
    have h1 : (0:ℝ) < (d:ℝ)^2/8 := by
      have h0 : (0:ℝ) < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
      positivity
    linarith [hmlow]
  have hmm : (0:ℕ) < m d - 1 := by
    have h2 : (2:ℝ) ≤ (m d:ℝ) := by
      have h1 : (11:ℝ)^2/8 ≤ (d:ℝ)^2/8 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        nlinarith
      linarith
    have h2' : (2:ℕ) ≤ m d := by exact_mod_cast h2
    omega
  have hEWpos : (0:ℝ) < EW := by
    rw [hEW]
    have h1 : (0:ℝ) < μw := by linarith
    exact mul_pos hmpos h1
  have hcstpos : (0:ℝ) < cst := by
    rw [hcst]
    have h1 : (0:ℝ) < ((m d - 1:ℕ):ℝ) := by exact_mod_cast hmm
    positivity
  have hcst_le : cst ≤ 8/(d:ℝ) := by
    have hm1 : (d:ℝ)^2/16 ≤ ((m d - 1:ℕ):ℝ) := by
      have hcast : ((m d - 1:ℕ):ℝ) = (m d:ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ m d), Nat.cast_one]
      rw [hcast]
      nlinarith [hmlow, sq_nonneg ((d:ℝ) - 11)]
    rw [hcst, div_le_iff₀ (by positivity : (0:ℝ) < 2*((m d - 1:ℕ):ℝ))]
    rw [show (8:ℝ)/(d:ℝ) * (2*((m d - 1:ℕ):ℝ)) = 8*(2*((m d - 1:ℕ):ℝ))/(d:ℝ) by ring,
      le_div_iff₀ (by linarith : (0:ℝ) < (d:ℝ))]
    nlinarith [hm1, h11, sq_nonneg ((d:ℝ) - 11)]
  have hM0' : (0:ℝ) ≤ M4 := by
    rw [hM4]
    have h2 : (0:ℝ) < (d:ℝ) - 2 := by linarith
    positivity
  -- the event inclusion
  have hmet : {z : ProxySample d (m d) | ε < |cst * centeringRemainder z|} ⊆
      {z : ProxySample d (m d) | W z < EW/2} ∪
        {z : ProxySample d (m d) | ε*EW/2 < cst * S z^2} := by
    intro z hz
    by_cases hW' : W z < EW/2
    · exact Or.inl hW'
    · right
      have hWpos : (0:ℝ) < W z := lt_of_lt_of_le (by linarith : (0:ℝ) < EW/2)
        (le_of_not_gt hW')
      have hCR : centeringRemainder z = S z ^ 2 / W z := rfl
      change ε < |cst * centeringRemainder z| at hz
      rw [hCR, abs_of_nonneg (by positivity : (0:ℝ) ≤ cst * (S z^2 / W z))] at hz
      change ε*EW/2 < cst * S z^2
      have h3 : ε * W z < cst * S z ^ 2 := by
        have h4 := mul_lt_mul_of_pos_right hz hWpos
        have heq : cst * (S z ^ 2 / W z) * W z = cst * S z ^ 2 := by
          field_simp [hWpos.ne']
        rw [heq] at h4
        linarith
      have h5 : ε * (EW/2) ≤ ε * W z := by
        apply mul_le_mul_of_nonneg_left _ hε.le
        linarith
      linarith
  -- Chebyshev on the lower tail of the weight sum
  have hA : μd.real {z : ProxySample d (m d) | W z < EW/2} ≤
      4*((m d:ℝ)*(νw - μw^2))/EW^2 := by
    have hsub : {z : ProxySample d (m d) | W z < EW/2} ⊆
        {z : ProxySample d (m d) | (EW/2)^2 ≤ (W z - EW)^2} := by
      intro z hz
      change W z < EW/2 at hz
      have h3 : EW/2 < |W z - EW| := by
        rw [abs_sub_comm, abs_of_pos (by linarith : (0:ℝ) < EW - W z)]
        linarith
      have h4 : (0:ℝ) ≤ EW/2 := by linarith
      have h5 : |EW/2| ≤ |W z - EW| := by
        rw [abs_of_nonneg h4]
        exact h3.le
      exact sq_le_sq.mpr h5
    have hmark := mul_meas_ge_le_integral_of_nonneg (μ := μd)
      (f := fun z => (W z - EW)^2) (Eventually.of_forall fun z => sq_nonneg _) hintW
      ((EW/2)^2)
    have hfin : ((EW/2)^2) * μd.real {z | (EW/2)^2 ≤ (W z - EW)^2} ≤
        (m d:ℝ)*(νw - μw^2) := by
      simpa only [hVarW] using hmark
    have hpos : (0:ℝ) < (EW/2)^2 := by positivity
    have hle : μd.real {z : ProxySample d (m d) | W z < EW/2} ≤
        ((m d:ℝ)*(νw - μw^2))/((EW/2)^2) := by
      rw [le_div_iff₀ hpos]
      calc μd.real {z : ProxySample d (m d) | W z < EW/2} * (EW/2)^2
          = (EW/2)^2 * μd.real {z : ProxySample d (m d) | W z < EW/2} := by ring
        _ ≤ (EW/2)^2 * μd.real {z : ProxySample d (m d) | (EW/2)^2 ≤ (W z - EW)^2} :=
            mul_le_mul_of_nonneg_left
              (measureReal_mono hsub (measure_ne_top _ _)) hpos.le
        _ ≤ _ := hfin
    calc μd.real {z : ProxySample d (m d) | W z < EW/2}
        ≤ ((m d:ℝ)*(νw - μw^2))/((EW/2)^2) := hle
      _ = 4*((m d:ℝ)*(νw - μw^2))/EW^2 := by
          rw [div_half_sq _ _ hEWpos.ne']
  -- Markov on the upper tail of the centered numerator
  have hB : μd.real {z : ProxySample d (m d) | ε*EW/2 < cst * S z^2} ≤
      2*cst*((m d:ℝ)*M4)/(ε*EW) := by
    have hsub : {z : ProxySample d (m d) | ε*EW/2 < cst * S z^2} ⊆
        {z : ProxySample d (m d) | ε*EW/(2*cst) ≤ (S z)^2} := by
      intro z hz
      change ε*EW/2 < cst * S z^2 at hz
      change ε*EW/(2*cst) ≤ S z^2
      rw [div_le_iff₀ (by positivity : (0:ℝ) < 2*cst)]
      nlinarith
    have hmark := mul_meas_ge_le_integral_of_nonneg (μ := μd)
      (f := fun z => (S z)^2) (Eventually.of_forall fun z => sq_nonneg _) hintS
      (ε*EW/(2*cst))
    have hfin : (ε*EW/(2*cst)) * μd.real {z | ε*EW/(2*cst) ≤ (S z)^2} ≤
        (m d:ℝ)*M4 := by
      simpa only [hS2v] using hmark
    have hpos : (0:ℝ) < ε*EW/(2*cst) := by positivity
    have hle : μd.real {z : ProxySample d (m d) | ε*EW/2 < cst * S z^2} ≤
        ((m d:ℝ)*M4)/(ε*EW/(2*cst)) := by
      rw [le_div_iff₀ hpos]
      calc μd.real {z : ProxySample d (m d) | ε*EW/2 < cst * S z^2} * (ε*EW/(2*cst))
          = (ε*EW/(2*cst)) * μd.real {z : ProxySample d (m d) | ε*EW/2 < cst * S z^2} :=
            by ring
        _ ≤ (ε*EW/(2*cst)) *
            μd.real {z : ProxySample d (m d) | ε*EW/(2*cst) ≤ (S z)^2} :=
            mul_le_mul_of_nonneg_left
              (measureReal_mono hsub (measure_ne_top _ _)) hpos.le
        _ ≤ _ := hfin
    calc μd.real {z : ProxySample d (m d) | ε*EW/2 < cst * S z^2}
        ≤ ((m d:ℝ)*M4)/(ε*EW/(2*cst)) := hle
      _ = 2*cst*((m d:ℝ)*M4)/(ε*EW) := by
          rw [div_div_two_mul]
  -- the arithmetic envelope
  have hRHS : 4*((m d:ℝ)*(νw - μw^2))/EW^2 + 2*cst*((m d:ℝ)*M4)/(ε*EW) ≤
      128/(d:ℝ)^2 + 128/(ε*(d:ℝ)) :=
    center_model_arith h11 hmlow hmpos hμlo hνhi hMhi hcst_le hcstpos.le hM0' hEW hε
  -- combine
  have h1 := measureReal_mono (μ := μd) hmet (measure_ne_top _ _)
  have h2 := measureReal_union_le (μ := μd)
    {z : ProxySample d (m d) | W z < EW/2}
    {z : ProxySample d (m d) | ε*EW/2 < cst * S z^2}
  calc μd.real {z : ProxySample d (m d) | ε < |cst * centeringRemainder z|}
      ≤ μd.real ({z : ProxySample d (m d) | W z < EW/2} ∪
          {z : ProxySample d (m d) | ε*EW/2 < cst * S z^2}) := h1
    _ ≤ μd.real {z : ProxySample d (m d) | W z < EW/2} +
        μd.real {z : ProxySample d (m d) | ε*EW/2 < cst * S z^2} := h2
    _ ≤ 4*((m d:ℝ)*(νw - μw^2))/EW^2 + 2*cst*((m d:ℝ)*M4)/(ε*EW) :=
        add_le_add hA hB
    _ ≤ 128/(d:ℝ)^2 + 128/(ε*(d:ℝ)) := hRHS

/-- The random centering correction is bounded in probability; multiplying by the CLT
prefactor sends it to zero. This uses a weak law for the denominator and a second moment
bound for the centered numerator. -/
theorem empirical_center_negligible {m : ℕ → ℕ} {α : ℝ} (hm : CriticalScale m α) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun d => ((noiseLaw d (m d))
      {z | ε < |(d : ℝ) / (2*((m d-1 : ℕ) : ℝ)) * centeringRemainder z|}).toReal)
      atTop (𝓝 0) := by
  intro ε hε
  -- the critical scale has `m d / d² → 1/4`
  have hcen : Tendsto (fun d : ℕ => (center d:ℝ)/(d:ℝ)^2) atTop (𝓝 (1/4)) := by
    have h : Tendsto (fun d : ℕ => 1/4 + (1/4 - kappa) * (1/(d:ℝ))) atTop
        (𝓝 (1/4 + (1/4-kappa)*0)) :=
      tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat.const_mul _)
    norm_num at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with d hd
    have hd0 : (0:ℝ) < (d:ℝ) := by exact_mod_cast hd
    rw [center_expanded]
    field_simp
  have hmd : Tendsto (fun d : ℕ => (m d:ℝ)/(d:ℝ)^2) atTop (𝓝 (1/4)) := by
    have h := hcen.sub (hm.mul tendsto_one_div_atTop_nhds_zero_nat)
    norm_num at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with d hd
    have hd0 : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    field_simp
    ring
  have hm_lower : ∀ᶠ d : ℕ in atTop, (d:ℝ)^2/8 ≤ (m d:ℝ) := by
    have h := hmd.eventually_const_lt (show (1/8:ℝ) < 1/4 by norm_num)
    filter_upwards [h] with d hd
    have hd0 : (0:ℝ) < (d:ℝ)^2 := by
      rcases Nat.eq_zero_or_pos d with h0 | h0
      · subst h0
        norm_num at hd
      · exact pow_pos (by exact_mod_cast h0) 2
    rw [lt_div_iff₀ hd0] at hd
    linarith
  have hlim : Tendsto (fun d : ℕ => 128/(d:ℝ)^2 + 128/(ε*(d:ℝ))) atTop (𝓝 0) := by
    have hd : Tendsto (fun d : ℕ => (d:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have h1 : Tendsto (fun d : ℕ => 128/(d:ℝ)^2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hd)
    have h2 : Tendsto (fun d : ℕ => 128/(ε*(d:ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hd.const_mul_atTop hε)
    simpa only [add_zero] using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun d => ?_)
    (by
      filter_upwards [eventually_ge_atTop (11:ℕ), hm_lower] with d hd11 hmlow
      exact empirical_bound_d hε hd11 hmlow)
  exact ENNReal.toReal_nonneg

/-- Closeness in probability, suitable for varying probability spaces. -/
def NegligibleNoise (m : ℕ → ℕ) (X : (d : ℕ) → ProxySample d (m d) → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun d =>
    ((noiseLaw d (m d)) {z | ε < |X d z|}).toReal) atTop (𝓝 0)

/-- The deterministic offset tends to one. Indeed mν−(m−1)=m(ν−1)+1 and
d(ν−1)→2. The random offset after subtracting the deterministic one is negligible
by completion of the square and the moment bound on the sample weighted mean. -/
theorem normalized_load_remainder {m : ℕ → ℕ} {α : ℝ} (hm : CriticalScale m α)
    (hν : Tendsto (fun d : ℕ => (d : ℝ)*(populationLoad d-1)) atTop (𝓝 2))
    (hrem : NegligibleNoise m
      (fun d z => (d:ℝ)/(2*((m d-1 : ℕ):ℝ))*centeringRemainder z)) :
    NegligibleNoise m (fun _ z => loadStat z - (1 + energySum z)) := by
  have hdtop : Tendsto (fun d : ℕ => (d : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlin : Tendsto (fun d : ℕ => (d : ℝ) / 4 + (1 / 4 - kappa)) atTop atTop := by
    apply tendsto_atTop_add_const_right
    simpa [div_eq_mul_inv, mul_comm] using hdtop.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 4)
  have hqbase := hlin.atTop_add hm.neg
  have hq : Tendsto (fun d => (m d : ℝ) / (d : ℝ)) atTop atTop := by
    apply hqbase.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with d hd
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    rw [center_expanded]
    field_simp
    ring
  have hkTop : Tendsto (fun d => m d - 1) atTop atTop := by
    apply tendsto_atTop.2
    intro N
    filter_upwards [hm.eventually_admissible, eventually_ge_atTop (N + 1)] with d h hdN
    omega
  have hkinv : Tendsto (fun d => (((m d - 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) := by
    exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hkTop)
  have hratio : Tendsto (fun d => (m d : ℝ) / ((m d - 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
    have h : Tendsto (fun d : ℕ => (1 : ℝ) + (((m d - 1 : ℕ) : ℝ))⁻¹) atTop
        (𝓝 (1 + 0)) := tendsto_const_nhds.add hkinv
    norm_num at h
    apply h.congr'
    filter_upwards [hm.eventually_interior] with d hd
    have hk : (0 : ℝ) < ((m d - 1 : ℕ) : ℝ) := by
      have : 0 < m d - 1 := by omega
      exact_mod_cast this
    have hn : m d - 1 + 1 = m d := Nat.sub_add_cancel (by omega)
    field_simp [ne_of_gt hk]
    exact_mod_cast hn
  have hB : Tendsto (fun d => (m d : ℝ) / (2 * ((m d - 1 : ℕ) : ℝ))) atTop (𝓝 (1 / 2)) := by
    simpa [div_div, mul_comm] using hratio.div_const (2 : ℝ)
  have hdm : Tendsto (fun d : ℕ => (d : ℝ) / (m d : ℝ)) atTop (𝓝 0) := by
    have h : Tendsto (fun d : ℕ => ((m d : ℝ) / (d : ℝ))⁻¹) atTop (𝓝 0) :=
      hq.inv_tendsto_atTop
    apply h.congr'
    filter_upwards [hm.eventually_admissible] with d hd
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.1.ne'
    have hm0 : (m d : ℝ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le hd.1 hd.2).ne'
    field_simp
  have hC : Tendsto (fun d : ℕ => (d : ℝ) / (2 * ((m d - 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
    have h : Tendsto (fun d : ℕ => ((d : ℝ) / (m d : ℝ)) *
        ((m d : ℝ) / (2 * ((m d - 1 : ℕ) : ℝ)))) atTop (𝓝 (0 * (1 / 2))) := hdm.mul hB
    norm_num at h
    apply h.congr'
    filter_upwards [hm.eventually_admissible] with d hd
    have hm0 : (m d : ℝ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le hd.1 hd.2).ne'
    field_simp
  let D := fun d => ((m d : ℝ) / (2 * ((m d - 1 : ℕ) : ℝ))) *
    ((d : ℝ) * (populationLoad d - 1)) + (d : ℝ) / (2 * ((m d - 1 : ℕ) : ℝ)) - 1
  have hD : Tendsto D atTop (𝓝 0) := by
    have h := ((hB.mul hν).add hC).sub_const 1
    norm_num at h
    exact h
  intro ε hε
  apply squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_ (hrem (ε / 2) (by linarith))
  filter_upwards [Metric.tendsto_nhds.mp hD (ε / 2) (by linarith), hm.eventually_admissible,
    eventually_ge_atTop (2 : ℕ)] with d hdD hd hd2
  have hW : ∀ᵐ z ∂noiseLaw d (m d), 0 < ∑ i, proxyWeight (z i) := by
    filter_upwards [ae_proxyWeight_pos hd.1] with z hz
    obtain ⟨i⟩ : Nonempty (Fin (m d)) := ⟨⟨0, lt_of_lt_of_le hd.1 hd.2⟩⟩
    exact Finset.sum_pos' (fun i _ => (hz i).le) ⟨i, Finset.mem_univ _, hz i⟩
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [hW] with z hzW hzerr
  have hn : m d - 1 + 1 = m d := Nat.sub_add_cancel (by omega)
  have hmk : ((m d - 1 : ℕ) : ℝ) + 1 = (m d : ℝ) := by exact_mod_cast hn
  have hid : loadStat z - (1 + energySum z) = D d -
      (d : ℝ) / (2 * ((m d - 1 : ℕ) : ℝ)) * centeringRemainder z := by
    dsimp [D, loadStat, energySum, rescale]
    rw [traceLoad_decomposition z hzW, ← hmk]
    have hk : (0 : ℝ) < ((m d - 1 : ℕ) : ℝ) := by
      have : 0 < m d - 1 := by omega
      exact_mod_cast this
    field_simp [ne_of_gt hk]
    ring
  rw [hid] at hzerr
  have hdD' : |D d| < ε / 2 := by simpa [Real.dist_eq] using hdD
  have htri : |D d - (d : ℝ) / (2 * ((m d - 1 : ℕ) : ℝ)) * centeringRemainder z| ≤
      |D d| + |(d : ℝ) / (2 * ((m d - 1 : ℕ) : ℝ)) * centeringRemainder z| := abs_sub _ _
  show ε / 2 < |(d : ℝ) / (2 * ((m d - 1 : ℕ) : ℝ)) * centeringRemainder z|
  linarith

/-- Slutsky's lemma in CDF form, for perturbing a Gaussian by a constant and an
error tending to zero in probability. -/
theorem normalLimit_perturb {m : ℕ → ℕ}
    {X Y : (d : ℕ) → ProxySample d (m d) → ℝ} {a b v : ℝ} (_hv : 0 < v)
    (hX : ProxyGaussianLimit m X a v)
    (hR : NegligibleNoise m (fun d z => Y d z - (b + X d z))) :
    ProxyGaussianLimit m Y (a+b) v := by
  intro t
  rw [Metric.tendsto_nhds]
  intro ε hε
  let G := fun r : ℝ => Phi ((t - b + r - a) / Real.sqrt v)
  have hG : ContinuousAt G 0 := by
    apply continuous_Phi.continuousAt.comp
    fun_prop
  have hGt : G 0 = Phi ((t - (a + b)) / Real.sqrt v) := by
    dsimp [G]
    congr 2
    ring
  obtain ⟨δ, hδ, hbound⟩ := Metric.continuousAt_iff.mp hG (ε / 3) (by linarith)
  let η := δ / 2
  have hη : 0 < η := by dsimp [η]; linarith
  have hηδ : η < δ := by dsimp [η]; linarith
  have hloG : dist (G (-η)) (G 0) < ε / 3 := by
    apply hbound
    simpa [Real.dist_eq, abs_of_pos hη] using hηδ
  have hhiG : dist (G η) (G 0) < ε / 3 := by
    apply hbound
    simpa [Real.dist_eq, abs_of_pos hη] using hηδ
  have hlo := hX (t - b - η)
  have hhi := hX (t - b + η)
  have harglo : (t - b - η - a) / Real.sqrt v = (t - b + (-η) - a) / Real.sqrt v := by ring
  rw [harglo] at hlo
  change Tendsto (fun d => ((noiseLaw d (m d)) {z | X d z ≤ t - b - η}).toReal)
    atTop (𝓝 (G (-η))) at hlo
  change Tendsto (fun d => ((noiseLaw d (m d)) {z | X d z ≤ t - b + η}).toReal)
    atTop (𝓝 (G η)) at hhi
  filter_upwards [Metric.tendsto_nhds.mp hlo (ε / 3) (by linarith),
    Metric.tendsto_nhds.mp hhi (ε / 3) (by linarith),
    (hR η hη).eventually_lt_const (show 0 < ε / 3 by linarith)] with d hloD hhiD hE
  let μ := noiseLaw d (m d)
  let Eset := {z | η < |Y d z - (b + X d z)|}
  let FY := μ.real {z | Y d z ≤ t}
  let FL := μ.real {z | X d z ≤ t - b - η}
  let FU := μ.real {z | X d z ≤ t - b + η}
  let FE := μ.real Eset
  change dist FL (G (-η)) < ε / 3 at hloD
  change dist FU (G η) < ε / 3 at hhiD
  change FE < ε / 3 at hE
  have hsubL : {z | X d z ≤ t - b - η} ⊆ {z | Y d z ≤ t} ∪ Eset := by
    intro z hz
    by_cases he : η < |Y d z - (b + X d z)|
    · exact Or.inr he
    · apply Or.inl
      have he' : |Y d z - (b + X d z)| ≤ η := le_of_not_gt he
      have hb := abs_le.mp he'
      simp only [Set.mem_ofPred_eq] at hz ⊢
      linarith
  have hsubU : {z | Y d z ≤ t} ⊆ {z | X d z ≤ t - b + η} ∪ Eset := by
    intro z hz
    by_cases he : η < |Y d z - (b + X d z)|
    · exact Or.inr he
    · apply Or.inl
      have he' : |Y d z - (b + X d z)| ≤ η := le_of_not_gt he
      have hb := abs_le.mp he'
      simp only [Set.mem_ofPred_eq] at hz ⊢
      linarith
  have hLm : FL ≤ FY + FE := by
    exact (measureReal_mono hsubL).trans (measureReal_union_le _ _)
  have hUm : FY ≤ FU + FE := by
    exact (measureReal_mono hsubU).trans (measureReal_union_le _ _)
  rw [Real.dist_eq] at hloD hhiD hloG hhiG
  rw [← hGt, Real.dist_eq, abs_lt]
  change -ε < FY - G 0 ∧ FY - G 0 < ε
  have hloD' := abs_lt.mp hloD
  have hhiD' := abs_lt.mp hhiD
  have hloG' := abs_lt.mp hloG
  have hhiG' := abs_lt.mp hhiG
  constructor <;> linarith

/-- The population excess supplies a limiting load mean of one. -/
theorem load_CLT_of_moments {m : ℕ → ℕ} {α : ℝ} (hm : CriticalScale m α)
    (h : TraceMoments) : ProxyGaussianLimit m (fun _ => loadStat) 1 2 := by
  have herr := normalized_load_remainder hm h.mean_limit (empirical_center_negligible hm)
  simpa only [zero_add] using normalLimit_perturb (by norm_num : (0:ℝ) < 2)
    (centered_energy_CLT hm h) herr

/-! ## Haar reference, independent deconvolution, and comparison at zero -/

/-- Reference chi-square length of m−1 independent Gaussians, separate from the capacity.
Taking the first point coordinate avoids coupling it to any angular array. -/
def referenceLoad {d m : ℕ} (z : ProxySample d m) : ℝ :=
  if hd : 0 < d then
    ∑ i : Fin (m-1), ((z ⟨i.val, by have := i.isLt; omega⟩).1 ⟨0, hd⟩)^2
  else 0

@[fun_prop] theorem measurable_referenceLoad {d m : ℕ} : Measurable (@referenceLoad d m) := by
  unfold referenceLoad
  split <;> fun_prop

def referenceStat {d m : ℕ} (z : ProxySample d m) : ℝ := rescale d m (referenceLoad z)

private noncomputable def gaussianSequenceLaw : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ => gaussianReal 0 1

instance : IsProbabilityMeasure gaussianSequenceLaw := by
  unfold gaussianSequenceLaw
  infer_instance

private def squaredCoord (i : ℕ) (f : ℕ → ℝ) : ℝ := f i ^ 2

private lemma gaussianSequence_squared_moments :
    (∫ f, squaredCoord 0 f ∂gaussianSequenceLaw) = 1 ∧
      MemLp (squaredCoord 0) 2 gaussianSequenceLaw ∧
      Var[squaredCoord 0; gaussianSequenceLaw] = 2 := by
  have heval : MeasurePreserving (fun f : ℕ → ℝ => f 0) gaussianSequenceLaw (gaussianReal 0 1) :=
    ⟨by fun_prop, Measure.infinitePi_map_eval _ 0⟩
  have hbase : IdentDistrib (fun x : ℝ => x^2) (squaredCoord 0)
      (gaussianReal 0 1) gaussianSequenceLaw := by
    refine ⟨by fun_prop, ((measurable_pi_apply 0).pow_const 2).aemeasurable, ?_⟩
    rw [show Measure.map (squaredCoord 0) gaussianSequenceLaw =
      (gaussianReal 0 1).map (fun x : ℝ => x^2) by
      rw [show squaredCoord 0 = (fun x : ℝ => x^2) ∘ (fun f : ℕ → ℝ => f 0) from rfl]
      rw [← Measure.map_map (by fun_prop) heval.measurable, heval.map_eq]]
  have htwo : (∫ x : ℝ, x^2 ∂gaussianReal 0 1) = 1 := by
    simpa only [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal,
      sub_zero, NNReal.coe_one] using (variance_fun_id_gaussianReal (μ := 0) (v := 1))
  have hfourth : (∫ x : ℝ, x^4 ∂gaussianReal 0 1) = 3 := by
    have he : MeasurePreserving (fun g : Fin 1 → ℝ => g 0) (standardPointLaw 1)
        (gaussianReal 0 1) :=
      measurePreserving_eval (fun _ : Fin (1 : ℕ) => gaussianReal 0 1) ⟨0, by omega⟩
    have h := standardPoint_radius_pow (d := 1) (by omega) 2
    have hfun : (fun g : Fin 1 → ℝ => (radiusSq g)^2) =
        fun g => (g ⟨0, by omega⟩)^4 := by
      funext g
      simp [radiusSq, pow_two]
      ring
    rw [hfun] at h
    have hi : Integrable (fun x : ℝ => x^4) (gaussianReal 0 1) := by
      have hh := (memLp_id_gaussianReal (μ := 0) (v := 1) 4).integrable_norm_pow'
      simp only [norm_pow, id_eq, Real.norm_eq_abs] at hh
      have heq : (fun x : ℝ => |x|^4) = fun x => x^4 := by
        funext x
        exact Even.pow_abs (by decide : Even 4) x
      rw [← heq]
      exact hh
    have hmap : (∫ g : Fin 1 → ℝ, (g ⟨0, by omega⟩)^4 ∂standardPointLaw 1) =
        ∫ x : ℝ, x^4 ∂gaussianReal 0 1 := by
      rw [← he.map_eq]
      exact (integral_map he.aemeasurable
        (show AEStronglyMeasurable (fun x : ℝ => x^4)
          ((standardPointLaw 1).map (fun g : Fin 1 → ℝ => g ⟨0, by omega⟩)) by fun_prop)).symm
    rw [← hmap]
    norm_num [Finset.prod_range_succ] at h ⊢
    exact h
  have hint : (∫ x : ℝ, x^2 ∂gaussianReal 0 1) = 1 := htwo
  have hmean : (∫ f, squaredCoord 0 f ∂gaussianSequenceLaw) = 1 :=
    hbase.symm.integral_eq.trans htwo
  have hbaseMem : MemLp (fun x : ℝ => x^2) 2 (gaussianReal 0 1) := by
    apply (memLp_two_iff_integrable_sq (by fun_prop)).mpr
    have hh := (memLp_id_gaussianReal (μ := 0) (v := 1) 4).integrable_norm_pow'
    simp only [norm_pow, id_eq, Real.norm_eq_abs] at hh
    have heq : (fun x : ℝ => |x|^4) = fun x => (x^2)^2 := by
      funext x
      rw [Even.pow_abs (by decide : Even 4)]
      ring
    rw [← heq]
    exact hh
  have hvarbase : Var[fun x : ℝ => x^2; gaussianReal 0 1] = 2 := by
    rw [variance_eq_integral (by fun_prop), htwo]
    have hi2 : Integrable (fun x : ℝ => x^2) (gaussianReal 0 1) := by
      have h := (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_norm_pow'
      simpa [norm_pow] using h
    have hi4 : Integrable (fun x : ℝ => x^4) (gaussianReal 0 1) := by
      have h := (memLp_id_gaussianReal (μ := 0) (v := 1) 4).integrable_norm_pow'
      simp only [norm_pow, id_eq, Real.norm_eq_abs] at h
      have heq : (fun x : ℝ => |x|^4) = fun x => x^4 := by
        funext x
        exact Even.pow_abs (by decide : Even 4) x
      rw [← heq]
      exact h
    have heq : (fun x : ℝ => (x^2-1)^2) = fun x => x^4-2*x^2+1 := by
      funext x
      ring
    rw [heq, integral_add (f := fun x : ℝ => x^4-2*x^2) (g := fun _ => (1 : ℝ))
      (hi4.sub (hi2.const_mul 2)) (integrable_const 1),
      integral_sub hi4 (hi2.const_mul 2), integral_const_mul, htwo, hfourth]
    simp
    norm_num
  refine ⟨hmean, hbase.memLp_iff.mp hbaseMem, hbase.symm.variance_eq.trans hvarbase⟩

private lemma referenceLoad_identDistrib {d m : ℕ} (hd : 0 < d) :
    IdentDistrib (@referenceLoad d m)
      (fun f : ℕ → ℝ => ∑ i ∈ Finset.range (m-1), squaredCoord i f)
      (noiseLaw d m) gaussianSequenceLaw := by
  let F : Fin (m-1) → ProxySample d m → ℝ := fun i z =>
    ((z ⟨i.val, by have := i.isLt; omega⟩).1 ⟨0, hd⟩)^2
  let G : Fin (m-1) → (ℕ → ℝ) → ℝ := fun i f => squaredCoord i.val f
  have hcoord : HasLaw (fun z : RowNoise d => z.1 ⟨0, hd⟩) (gaussianReal 0 1) (rowNoiseLaw d) := by
    refine ⟨by fun_prop, ?_⟩
    exact ((measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) ⟨0, hd⟩).comp
      measurePreserving_fst).map_eq
  have hsquare : HasLaw (fun x : ℝ => x^2) ((gaussianReal 0 1).map (fun x => x^2))
      (gaussianReal 0 1) := ⟨by fun_prop, rfl⟩
  have hF (i : Fin (m-1)) : HasLaw (F i) ((gaussianReal 0 1).map (fun x => x^2))
      (noiseLaw d m) := by
    have heval : HasLaw (fun z : ProxySample d m => z ⟨i.val, by have := i.isLt; omega⟩)
        (rowNoiseLaw d) (noiseLaw d m) :=
      ⟨(measurable_pi_apply _).aemeasurable,
        (measurePreserving_eval (fun _ : Fin m => rowNoiseLaw d) _).map_eq⟩
    exact (hsquare.comp hcoord).comp heval
  have hG (i : Fin (m-1)) : HasLaw (G i) ((gaussianReal 0 1).map (fun x => x^2))
      gaussianSequenceLaw := by
    have he : HasLaw (fun f : ℕ → ℝ => f i.val) (gaussianReal 0 1) gaussianSequenceLaw :=
      ⟨(measurable_pi_apply i.val).aemeasurable, Measure.infinitePi_map_eval _ i.val⟩
    simpa only [G, squaredCoord, Function.comp_def] using hsquare.comp he
  have hrows : iIndepFun (fun i (z : ProxySample d m) => z i) (noiseLaw d m) :=
    iIndepFun_pi (fun _ => aemeasurable_id)
  have hindF : iIndepFun F (noiseLaw d m) := by
    have h₁ := hrows.precomp
      (g := fun i : Fin (m-1) => ⟨i.val, by have := i.isLt; omega⟩)
      (fun a b hab => Fin.ext (congrArg (fun j : Fin m => j.val) hab))
    have h₂ := h₁.comp (fun _ : Fin (m-1) => fun z : RowNoise d => z.1 ⟨0, hd⟩)
      (fun _ => by fun_prop)
    have h₃ := h₂.comp (fun _ : Fin (m-1) => fun x : ℝ => x^2) (fun _ => by fun_prop)
    simpa only [F, Function.comp_def] using h₃
  have hindG : iIndepFun G gaussianSequenceLaw := by
    have hind₀ : iIndepFun (fun i (f : ℕ → ℝ) => f i) gaussianSequenceLaw := by
      simpa only [gaussianSequenceLaw, id_eq] using
        (iIndepFun_infinitePi (P := fun _ : ℕ => gaussianReal 0 1)
          (X := fun _ : ℕ => id) (fun _ : ℕ => measurable_id))
    have h₁ := hind₀.precomp (g := fun i : Fin (m-1) => i.val) Fin.val_injective
    have h₂ := h₁.comp (fun _ : Fin (m-1) => fun x : ℝ => x^2) (fun _ => by fun_prop)
    simpa only [G, squaredCoord, Function.comp_def, id_eq] using h₂
  have hjoint : IdentDistrib (fun z i => F i z) (fun f i => G i f)
      (noiseLaw d m) gaussianSequenceLaw := by
    refine ⟨aemeasurable_pi_iff.mpr (fun i => (hF i).aemeasurable),
      aemeasurable_pi_iff.mpr (fun i => (hG i).aemeasurable), ?_⟩
    rw [hindF.map_fun_eq_pi_map (fun i => (hF i).aemeasurable),
      hindG.map_fun_eq_pi_map (fun i => (hG i).aemeasurable)]
    congr 1
    funext i
    exact (hF i).map_eq.trans (hG i).map_eq.symm
  have hcomp := hjoint.comp (u := fun v : Fin (m-1) → ℝ => ∑ i, v i) (by fun_prop)
  rw [show @referenceLoad d m =
      (fun v : Fin (m-1) → ℝ => ∑ i, v i) ∘ (fun z i => F i z) from
      funext (fun z => by simp only [referenceLoad, dif_pos hd, Function.comp_def, F]),
    show (fun f : ℕ → ℝ => ∑ i ∈ Finset.range (m-1), squaredCoord i f) =
      (fun v : Fin (m-1) → ℝ => ∑ i, v i) ∘ (fun f i => G i f) from
      funext (fun f => (Fin.sum_univ_eq_sum_range (fun i => squaredCoord i f) (m-1)).symm)]
  exact hcomp

private lemma tendsto_monotone_of_tendsto_cutoff {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
    (hmono : ∀ n, Monotone (F n)) (hlim : ∀ u, Tendsto (fun n => F n u) atTop (𝓝 (G u)))
    {r : ℕ → ℝ} {t : ℝ} (hG : ContinuousAt G t) (hr : Tendsto r atTop (𝓝 t)) :
    Tendsto (fun n => F n (r n)) atTop (𝓝 (G t)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hGδ⟩ := Metric.continuousAt_iff.mp hG (ε/2) (half_pos hε)
  have hrδ := hr.eventually (Metric.ball_mem_nhds _ (half_pos hδ))
  have hu := (hlim (t+δ/2)).eventually (Metric.ball_mem_nhds _ (half_pos hε))
  have hl := (hlim (t-δ/2)).eventually (Metric.ball_mem_nhds _ (half_pos hε))
  have hdu : dist (t+δ/2) t < δ := by
    simp only [Real.dist_eq, add_sub_cancel_left]
    rw [abs_of_pos (half_pos hδ)]
    linarith
  have hdl : dist (t-δ/2) t < δ := by
    simp only [Real.dist_eq, sub_sub_cancel_left, abs_neg]
    rw [abs_of_pos (half_pos hδ)]
    linarith
  filter_upwards [hrδ, hu, hl] with n hn hun hln
  have hGdu := hGδ hdu
  have hGdl := hGδ hdl
  rw [Real.dist_eq, abs_lt] at hn hun hln hGdu hGdl
  have hup := hmono n (show r n ≤ t+δ/2 by linarith [hn.2])
  have hlow := hmono n (show t-δ/2 ≤ r n by linarith [hn.1])
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private def normalizedGaussianSum (n : ℕ) (f : ℕ → ℝ) : ℝ :=
  (Real.sqrt n)⁻¹ * ((∑ i ∈ Finset.range n, squaredCoord i f) - n)

private lemma normalizedGaussianSum_CLT (t : ℝ) :
    Tendsto (fun n => (gaussianSequenceLaw.map (normalizedGaussianSum n)).real (Set.Iic t))
      atTop (𝓝 (Phi (t/Real.sqrt 2))) := by
  have hd := gaussianSequence_squared_moments
  have hind : iIndepFun squaredCoord gaussianSequenceLaw := by
    unfold squaredCoord gaussianSequenceLaw
    exact iIndepFun_infinitePi (P := fun _ : ℕ => gaussianReal 0 1)
      (X := fun _ : ℕ => fun x : ℝ => x^2) (fun _ => by fun_prop)
  have hlaw (i : ℕ) : HasLaw (squaredCoord i) ((gaussianReal 0 1).map (fun x : ℝ => x^2))
      gaussianSequenceLaw := by
    have he : HasLaw (fun f : ℕ → ℝ => f i) (gaussianReal 0 1) gaussianSequenceLaw :=
      ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩
    have hs : HasLaw (fun x : ℝ => x^2) ((gaussianReal 0 1).map (fun x => x^2))
        (gaussianReal 0 1) := ⟨by fun_prop, rfl⟩
    exact hs.comp he
  have hident (i : ℕ) : IdentDistrib (squaredCoord i) (squaredCoord 0)
      gaussianSequenceLaw gaussianSequenceLaw := (hlaw i).identDistrib (hlaw 0)
  have hY : HasLaw id (gaussianReal 0 Var[squaredCoord 0; gaussianSequenceLaw].toNNReal)
      (gaussianReal 0 Var[squaredCoord 0; gaussianSequenceLaw].toNNReal) := HasLaw.id
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub hY hd.2.1 hind hident
  have hν : gaussianReal 0 Var[squaredCoord 0; gaussianSequenceLaw].toNNReal = gaussianReal 0 2 := by
    rw [hd.2.2]
    norm_num
  have hY2 : HasLaw id (gaussianReal 0 Var[squaredCoord 0; gaussianSequenceLaw].toNNReal)
      (gaussianReal 0 2) := ⟨by fun_prop, by rw [Measure.map_id, hν]⟩
  replace hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub hY2 hd.2.1 hind hident
  letI : NullSingletonClass (gaussianReal 0 (2 : ℝ≥0)) :=
    nullSingletonClass_gaussianReal (by norm_num)
  have hsingle : (gaussianReal 0 (2 : ℝ≥0)) {t} = 0 :=
    NullSingletonClass.measure_singleton t
  have hnull : (gaussianReal 0 (2 : ℝ≥0)) (frontier (Set.Iic t)) = 0 := by
    simpa only [frontier_Iic] using hsingle
  have hnull' : ((gaussianReal 0 (2 : ℝ≥0)).map id) (frontier (Set.Iic t)) = 0 := by
    rw [Measure.map_id]
    exact hnull
  have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto (E := Set.Iic t)
    hclt.tendsto (by
      simp only [ProbabilityMeasure.coeFn_mk, Measure.map_id]
      exact congrArg ENNReal.toNNReal hnull)
  have hreal := (NNReal.tendsto_coe).2 h
  rw [hd.1] at hreal
  have hscale : cdf (gaussianReal 0 2) t = Phi (t/Real.sqrt 2) := by
    have hsq : Real.sqrt 2 ≠ 0 := by positivity
    have hmap : gaussianReal 0 2 = (gaussianReal 0 1).map (fun x : ℝ => Real.sqrt 2*x) := by
      have hl := gaussianReal_const_mul (HasLaw.id (μ := gaussianReal 0 1)) (Real.sqrt 2)
      have hs : (Real.sqrt 2)^2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
      have hv : (2 : ℝ≥0) = .mk ((Real.sqrt 2)^2) (sq_nonneg _) * 1 := by
        ext
        simp [hs]
      rw [hv]
      simpa only [id_eq, mul_zero, mul_one] using hl.map_eq.symm
    rw [cdf_eq_real, hmap, Phi, cdf_eq_real]
    change ((gaussianReal 0 1).map (fun x : ℝ => Real.sqrt 2*x)).real (Set.Iic t) = _
    rw [Measure.real, Measure.real, Measure.map_apply (by fun_prop) measurableSet_Iic]
    rw [show (fun x : ℝ => Real.sqrt 2*x) ⁻¹' Set.Iic t = Set.Iic (t/Real.sqrt 2) from by
      ext x
      simp only [Set.mem_preimage, Set.mem_Iic]
      constructor
      · intro hx
        exact (le_div_iff₀ (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2))).mpr (by
          simpa [mul_comm] using hx)
      · intro hx
        calc
          Real.sqrt 2*x ≤ Real.sqrt 2*(t/Real.sqrt 2) :=
            mul_le_mul_of_nonneg_left hx (Real.sqrt_nonneg _)
          _ = t := by field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]]
  rw [← hscale, cdf_eq_real]
  convert hreal using 1
  · funext n
    simp only [normalizedGaussianSum, Measure.real, Function.comp_apply,
      ProbabilityMeasure.coe_mk, mul_one]
    congr 1
  · simp only [ProbabilityMeasure.coeFn_mk, Measure.map_id, Measure.real,
      ENNReal.coe_toNNReal_eq_toReal]

private lemma criticalScale_reference_factor_tendsto {m : ℕ → ℕ} {α : ℝ}
    (hm : CriticalScale m α) :
    Tendsto (fun d : ℕ => 1/(2*Real.sqrt (((m d-1 : ℕ) : ℝ)/(d : ℝ)^2))) atTop (𝓝 1) := by
  have hsmall : Tendsto (fun d : ℕ => 1/(d : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hdpos := eventually_gt_atTop (0 : ℕ)
  have hc0 : Tendsto (fun d : ℕ => (1/4-kappa)*(1/(d : ℝ))) atTop (𝓝 0) := by
    simpa using hsmall.const_mul (1/4-kappa)
  have hc : Tendsto (fun d : ℕ => center d/(d : ℝ)^2) atTop (𝓝 (1/4)) := by
    have h : Tendsto (fun d : ℕ => (1/4)+(1/4-kappa)*(1/(d : ℝ)))
        atTop (𝓝 (1/4+0)) := tendsto_const_nhds.add hc0
    norm_num at h
    apply h.congr'
    filter_upwards [hdpos] with d hd
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    rw [center_expanded]
    field_simp
  have hm0 : Tendsto (fun d : ℕ => ((center d-(m d : ℝ))/(d : ℝ))*(1/(d : ℝ)))
      atTop (𝓝 0) := by
    simpa using hm.mul hsmall
  have hm4 : Tendsto (fun d : ℕ => (m d : ℝ)/(d : ℝ)^2) atTop (𝓝 (1/4)) := by
    have h := hc.sub hm0
    norm_num at h
    apply h.congr'
    filter_upwards [hdpos] with d hd
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    field_simp
    ring
  have hn4 : Tendsto (fun d : ℕ => ((m d-1 : ℕ) : ℝ)/(d : ℝ)^2) atTop (𝓝 (1/4)) := by
    have h := hm4.sub (hsmall.mul hsmall)
    norm_num at h
    apply h.congr'
    filter_upwards [hm.eventually_interior] with d hd
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.1.ne'
    rw [Nat.cast_sub (by omega : 1 ≤ m d), Nat.cast_one]
    field_simp
  have hs := hn4.sqrt
  norm_num at hs
  have hden : Tendsto (fun d : ℕ => 2*Real.sqrt (((m d-1 : ℕ) : ℝ)/(d : ℝ)^2))
      atTop (𝓝 1) := by convert hs.const_mul 2 <;> norm_num
  have h : Tendsto (fun d : ℕ => 1/(2*Real.sqrt (((m d-1 : ℕ) : ℝ)/(d : ℝ)^2)))
      atTop (𝓝 (1/1)) := tendsto_const_nhds.div hden (by norm_num : (1 : ℝ) ≠ 0)
  simpa only [div_one] using h

theorem reference_load_CLT {m : ℕ → ℕ} {α : ℝ} (hm : CriticalScale m α) :
    ProxyGaussianLimit m (fun _ => referenceStat) 0 2 := by
  intro t
  simp only [sub_zero]
  let a : ℕ → ℝ := fun d => (d : ℝ) / (2*Real.sqrt ((m d-1 : ℕ) : ℝ))
  let r : ℕ → ℝ := fun d => t/a d
  let F : ℕ → ℝ → ℝ := fun n u =>
    (gaussianSequenceLaw.map (normalizedGaussianSum n)).real (Set.Iic u)
  have hF : ∀ u, Tendsto (fun n => F n u) atTop (𝓝 (Phi (u/Real.sqrt 2))) := by
    intro u
    exact normalizedGaussianSum_CLT u
  have hmono : ∀ n, Monotone (F n) := by
    intro n x y hxy
    exact measureReal_mono (Set.Iic_subset_Iic.mpr hxy)
  have ha : Tendsto a atTop (𝓝 1) := by
    apply (criticalScale_reference_factor_tendsto hm).congr'
    filter_upwards [hm.eventually_interior] with d hd
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd.1
    have hn0 : 0 < ((m d-1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m d-1)
    dsimp [a]
    rw [Real.sqrt_div (by positivity) ((d : ℝ)^2), Real.sqrt_sq hd0.le]
    field_simp [hd0.ne', (Real.sqrt_pos.2 hn0).ne']
  have hinv : Tendsto (fun d => (a d)⁻¹) atTop (𝓝 1) := by
    simpa using ha.inv₀ one_ne_zero
  have hr : Tendsto r atTop (𝓝 t) := by
    have h := hinv.const_mul t
    norm_num at h
    apply h.congr'
    filter_upwards [] with d
    dsimp [r]
    ring
  have hG : ContinuousAt (fun u : ℝ => Phi (u/Real.sqrt 2)) t := by
    apply continuous_Phi.continuousAt.comp
    fun_prop
  have hmTop : Tendsto m atTop atTop := by
    apply tendsto_atTop_mono' atTop _ tendsto_id
    exact hm.eventually_admissible.mono (fun _ h => h.2)
  have hN : Tendsto (fun d => m d-1) atTop atTop :=
    (Filter.tendsto_sub_atTop_nat 1).comp hmTop
  have hFclt : ∀ u, Tendsto (fun d => F (m d-1) u) atTop (𝓝 (Phi (u/Real.sqrt 2))) := by
    intro u
    exact (hF u).comp hN
  have hlim := tendsto_monotone_of_tendsto_cutoff (fun n => hmono (m n-1)) hFclt hG hr
  apply hlim.congr'
  filter_upwards [hm.eventually_interior] with d hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd.1
  have hn0 : 0 < ((m d-1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m d-1)
  have hs0 : Real.sqrt ((m d-1 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.2 hn0).ne'
  have ha0 : 0 < a d := by dsimp [a]; positivity
  let u : ℝ → ℝ := fun x => a d * (Real.sqrt ((m d-1 : ℕ) : ℝ))⁻¹ * (x-(m d-1 : ℕ))
  have hcomp := (referenceLoad_identDistrib (d := d) (m := m d) hd.1).comp (u := u) (by fun_prop)
  have hleft : (u ∘ @referenceLoad d (m d)) = @referenceStat d (m d) := by
    funext z
    dsimp [u, a, referenceStat, rescale]
    field_simp [hs0, hd0.ne']
    rw [Real.sq_sqrt hn0.le]
  rw [hleft] at hcomp
  have hcomp' : IdentDistrib (@referenceStat d (m d))
      (fun f => a d * normalizedGaussianSum (m d-1) f)
      (noiseLaw d (m d)) gaussianSequenceLaw := by
    simpa only [normalizedGaussianSum, Function.comp_def, u, mul_assoc] using hcomp
  have heq := congrArg ENNReal.toReal (hcomp'.measure_mem_eq (s := Set.Iic t) measurableSet_Iic)
  have hpre : {f : ℕ → ℝ | a d * normalizedGaussianSum (m d-1) f ≤ t} =
      {f : ℕ → ℝ | normalizedGaussianSum (m d-1) f ≤ t/a d} := by
    ext f
    exact (le_div_iff₀' ha0).symm
  dsimp [F, r]
  change ((gaussianSequenceLaw.map (normalizedGaussianSum (m d-1))) (Set.Iic (t/a d))).toReal =
    ((noiseLaw d (m d)) {z | referenceStat z ≤ t}).toReal
  calc
    _ = (gaussianSequenceLaw {f | a d * normalizedGaussianSum (m d-1) f ≤ t}).toReal := by
      rw [hpre, Measure.map_apply (by fun_prop [normalizedGaussianSum,
        squaredCoord]) measurableSet_Iic]
      rfl
    _ = _ := heq.symm

section
open WithLp
open scoped RealInnerProductSpace

private def rotateRadial {d m : ℕ} (U : RowRotation m) (r : RadialArray d m) :
    RadialArray d m := fun i => (fun j => U (toLp 2 fun k => (r k).1 j) i,
      fun j => U (toLp 2 fun k => (r k).2 j) i)

private lemma rotateRadial_preserving {d m : ℕ} (U : RowRotation m) :
    MeasurePreserving (rotateRadial (d := d) U) (radialLaw d m) (radialLaw d m) := by
  let E := MeasurableEquiv.toLp 2 (Fin m → ℝ)
  have hp : MeasurePreserving E (standardPointLaw m) (stdGaussian (RotationSpace m)) :=
    ⟨E.measurable, map_pi_eq_stdGaussian⟩
  have hU : MeasurePreserving U (stdGaussian (RotationSpace m)) (stdGaussian (RotationSpace m)) :=
    ⟨U.continuous.measurable, stdGaussian_map U⟩
  have h1 := gaussianTranspose (α := Fin m) (β := Fin d) (gaussianReal 0 1)
  have h2 := gaussianTranspose (α := Fin d) (β := Fin m) (gaussianReal 0 1)
  have h3 := measurePreserving_pi (fun _ : Fin d => standardPointLaw m)
    (fun _ => standardPointLaw m) (fun _ => (hp.symm E).comp (hU.comp hp))
  have h4 := h2.comp (h3.comp h1)
  have hs := measurePreserving_arrowProdEquivProdArrow (Fin d → ℝ) (Fin d → ℝ) (Fin m)
    (fun _ => standardPointLaw d) (fun _ => standardPointLaw d)
  exact (hs.symm _).comp ((h4.prod h4).comp hs)

private lemma norm_remove_last {m : ℕ} (hm : 2 ≤ m) (x : RotationSpace m) :
    let k : Fin m := ⟨m-1, by omega⟩
    ‖x - EuclideanSpace.single k (x k)‖ =
      Real.sqrt (∑ i : Fin (m-1), x (Fin.castLE (Nat.sub_le m 1) i) ^ 2) := by
  cases m with
  | zero => omega
  | succ n =>
    change ‖x - EuclideanSpace.single (Fin.last n) (x (Fin.last n))‖ =
      Real.sqrt (∑ i : Fin n, x i.castSucc ^ 2)
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
    simp [EuclideanSpace.single]

private def constantProbe (m : ℕ) : RotationSpace m := toLp 2 (fun _ => (1 : ℝ))

private lemma constantProbe_ne {m : ℕ} (hm : 2 ≤ m) : constantProbe m ≠ 0 := by
  intro h
  let i : Fin m := ⟨0, by omega⟩
  exact one_ne_zero (α := ℝ) (congrArg (fun x : RotationSpace m => x i) h)

private lemma intercept_residual {m : ℕ} (hm : 2 ≤ m) (U : RowRotation m)
    (hU : U (constantProbe m) = EuclideanSpace.single ⟨m-1, by omega⟩ ‖constantProbe m‖)
    (x : RotationSpace m) {a : ℝ} (ha : 0 < a) :
    ∃ (q : RotationSpace m) (c : ℝ),
      q = a • U.symm x - c • constantProbe m ∧ ⟪constantProbe m, q⟫ = 0 ∧
      ‖q‖ = a * Real.sqrt (∑ i : Fin (m-1), x (Fin.castLE (Nat.sub_le m 1) i) ^ 2) := by
  let p := constantProbe m
  let k : Fin m := ⟨m-1, by omega⟩
  let c := a * x k / ‖p‖
  let q := a • U.symm x - c • p
  have hq : U q = a • (x - EuclideanSpace.single k (x k)) := by
    have hc : c * ‖p‖ = a * x k := div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (constantProbe_ne hm))
    change U p = EuclideanSpace.single k ‖p‖ at hU
    rw [show q = a • U.symm x - c • p from rfl, map_sub, map_smul, map_smul, hU, U.apply_symm_apply]
    ext i
    by_cases hi : i = k <;> simp [EuclideanSpace.single, hi, hc]
  refine ⟨q, c, rfl, ?_, ?_⟩
  · rw [← U.inner_map_map, hU, hq, EuclideanSpace.inner_single_left]
    simp [k, EuclideanSpace.single]
  · rw [← U.norm_map q, hq, norm_smul, Real.norm_of_nonneg ha.le, norm_remove_last hm]


private def splitHaarRows {d m : ℕ} (hd : 0 < d) (a : ℝ) (z : ProxySample d m) : Fin m → Mat d :=
  fun i => (a * (z i).1 ⟨0,hd⟩) • traceAxis d + tracelessGaussian (z i).2.2

private lemma haar_rotate_fixed {d m : ℕ} (hd : 0 < d) (hm : 2 ≤ m)
    (U : RowRotation m)
    (hU : U (constantProbe m) = EuclideanSpace.single ⟨m-1, by omega⟩ ‖constantProbe m‖)
    {a : ℝ} (ha : 0 < a) (r : RadialArray d m) :
    ∃ V : RowRotation m, ∀ A : AngularArray d m,
      commonLevel (splitHaarRows hd a (joinRows (rotateRadial U.symm r) A)) ↔
      a * Real.sqrt (referenceLoad (joinRows r (spinRows V A))) ∈
        reachSet (joinRows r (spinRows V A)) := by
  let x : RotationSpace m := toLp 2 (fun i => (r i).1 ⟨0,hd⟩)
  obtain ⟨q,c,hq,ho,hn⟩ := intercept_residual hm U hU x ha
  obtain ⟨V,hV,hQ⟩ := align_two_vectors hm (constantProbe m) q (constantProbe_ne hm) ho
  refine ⟨V, fun A => ?_⟩
  have he : ‖q‖ = a * Real.sqrt (referenceLoad (joinRows r (spinRows V A))) := by
    rw [hn, referenceLoad, dite_eq_left hd]
    rfl
  rw [commonLevel_iff_axis hd, ← he, reachSet, Set.mem_ofPred_eq,
    and_iff_right (norm_nonneg _)]
  refine exists_congr fun X => and_congr_right fun hX => and_congr_right fun ht => ?_
  let y := angularResponse A (X - traceAxis d)
  have hlin (i : Fin m) :
      frobInner (splitHaarRows hd a (joinRows (rotateRadial U.symm r) A) i) X =
        a * (U.symm x) i + y i := by
    rw [splitHaarRows, frobInner_add_left, frobInner_smul_left, ht, mul_one]
    simp only [y, angularResponse, ofLp_toLp, frobInner_sub_right, traceless_frob_axis hd, sub_zero]
    rfl
  have hcon :
      (∃ b : ℝ, ∀ i, frobInner (splitHaarRows hd a (joinRows (rotateRadial U.symm r) A) i) X = b) ↔
      ∃ b : ℝ, q + y = b • constantProbe m := by
    constructor
    · rintro ⟨b, hb⟩
      refine ⟨b-c, ?_⟩
      ext i
      have hh := hb i
      rw [hlin] at hh
      simp only [hq, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, constantProbe,
        smul_eq_mul, mul_one]
      linarith
    · rintro ⟨b,hb⟩
      refine ⟨b+c, fun i => ?_⟩
      rw [hlin]
      have hh := congrArg (fun v : RotationSpace m => v i) hb
      simp only [hq, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, constantProbe,
        smul_eq_mul, mul_one] at hh
      linarith
  obtain ⟨hds,hdt⟩ := trace_axis_center hd X hX ht
  rw [hcon, rotated_constraints hm _ q y (constantProbe_ne hm) V hV hQ]
  unfold y
  rw [← angularResponse_spin V A hds hdt]
  rfl

private lemma ae_referenceLoad_pos {d m : ℕ} (hd : 0 < d) (hm : 2 ≤ m) :
    ∀ᵐ z ∂noiseLaw d m, 0 < referenceLoad z := by
  let : NullSingletonClass (gaussianReal 0 (1 : ℝ≥0)) :=
    nullSingletonClass_gaussianReal (by norm_num)
  let i : Fin (m-1) := ⟨0, by omega⟩
  have he : MeasurePreserving (fun z : ProxySample d m =>
      (z ⟨i.val, by have := i.isLt; omega⟩).1 ⟨0, hd⟩) (noiseLaw d m)
      (gaussianReal 0 1) := by
    exact ((measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) ⟨0, hd⟩).comp
      measurePreserving_fst).comp (measurePreserving_eval _ _)
  have he' := he.quasiMeasurePreserving.ae
    (show ∀ᵐ g ∂gaussianReal 0 1, g ≠ 0 from Measure.ae_ne _ 0)
  filter_upwards [he'] with z hz
  rw [referenceLoad, dite_eq_left hd]
  apply Finset.sum_pos' (fun i _ => sq_nonneg _)
  exact ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hz⟩

/-- Rotate an independent vector of Gaussian intercepts once to expose the last coordinate,
then on each fixed radial fiber align the remaining contrast with the first axis. -/
theorem deformedHaarProb_eq_ratio_tail {d m : ℕ} {t : ℝ} (hd : 0 < d)
    (hm : 2 ≤ m) (hk : m < d*(d+1)/2) (ht : 0 < 1+t/(d:ℝ)) :
    deformedHaarProb d m t = ((noiseLaw d m)
      {z | t ≤ (d : ℝ)*(capacity z/Real.sqrt (referenceLoad z)-1)}).toReal := by
  rw [deformedHaarProb_split hd t]
  let a := 1 + t / d
  let S := {z : ProxySample d m | commonLevel (splitHaarRows hd a z)}
  let T := {z : ProxySample d m | t ≤ (d : ℝ)*(capacity z/Real.sqrt (referenceLoad z)-1)}
  have hS : MeasurableSet S := by
    let _ : SecondCountableTopology (Mat d) :=
      inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
    apply (measurableSet_commonLevel d m).preimage
    apply Continuous.measurable
    apply continuous_pi
    intro j
    fun_prop [splitHaarRows, tracelessGaussian, canonicalGaussian]
  have hT : MeasurableSet T := by
    have h := measurable_capacity hd hm hk
    exact measurableSet_le measurable_const
      (((h.div measurable_referenceLoad.sqrt).sub measurable_const).const_mul _)
  have hreach : ∀ᵐ z ∂noiseLaw d m,
      a * Real.sqrt (referenceLoad z) ∈ reachSet z ↔ z ∈ T := by
    filter_upwards [capacity_interval hd hm hk, ae_referenceLoad_pos hd hm] with z hz hr
    have hpos : 0 < Real.sqrt (referenceLoad z) := Real.sqrt_pos.mpr hr
    have hd' : (0:ℝ) < d := by positivity
    have ha : 0 < a := ht
    simp only [T, Set.mem_ofPred_eq, hz.2, Set.mem_Icc, (mul_pos ha hpos).le, true_and]
    rw [← le_div_iff₀ hpos, ← div_le_iff₀' hd', le_sub_iff_add_le, add_comm]
  obtain ⟨U,hU,_⟩ := align_two_vectors hm (constantProbe m) 0
    (constantProbe_ne hm) (inner_zero_right _)
  have hp := joinRows_preserving d m
  have hid : MeasurePreserving id (angularLaw d m) (angularLaw d m) := ⟨measurable_id, Measure.map_id⟩
  have hq := hp.comp ((rotateRadial_preserving U.symm).prod hid)
  have hc := Measure.ae_ae_of_ae_prod (hp.quasiMeasurePreserving.ae hreach)
  change ((noiseLaw d m) S).toReal = ((noiseLaw d m) T).toReal
  apply congrArg ENNReal.toReal
  rw [← hq.measure_preimage hS.nullMeasurableSet, ← hp.measure_preimage hT.nullMeasurableSet,
    Measure.prod_apply (hS.preimage hq.measurable), Measure.prod_apply (hT.preimage hp.measurable)]
  apply lintegral_congr_ae
  filter_upwards [hc] with r hc'
  obtain ⟨V, hV⟩ := haar_rotate_fixed hd hm U hU ht r
  have hspin := gaussianSpin (d := d) V
  rw [← hspin.measure_preimage
    ((hT.preimage hp.measurable).preimage (measurable_prodMk_left (x := r))).nullMeasurableSet]
  apply measure_congr
  filter_upwards [hspin.quasiMeasurePreserving.ae hc'] with A ha
  exact (hV A).trans ha

end

/-- Distributional conversion of closed upper tails at all levels; the Gaussian CDF is
continuous and has the usual reflection symmetry. -/
theorem normalLimit_of_upperTails {m : ℕ → ℕ}
    {X : (d : ℕ) → ProxySample d (m d) → ℝ} {a v : ℝ} (_hv : 0 < v)
    (hX : ∀ᶠ d : ℕ in atTop, AEMeasurable (X d) (noiseLaw d (m d)))
    (h : ∀ t : ℝ, Tendsto (fun d => ((noiseLaw d (m d)) {z | t ≤ X d z}).toReal)
      atTop (𝓝 (Phi ((a-t)/Real.sqrt v)))) : ProxyGaussianLimit m X a v := by
  intro t
  rw [Metric.tendsto_nhds]
  intro ε hε
  let G := fun r : ℝ => Phi ((t + r - a) / Real.sqrt v)
  have hG : ContinuousAt G 0 := by
    apply continuous_Phi.continuousAt.comp
    fun_prop
  obtain ⟨δ, hδ, hbound⟩ := Metric.continuousAt_iff.mp hG (ε / 2) (by linarith)
  let η := δ / 2
  have hη : 0 < η := by dsimp [η]; linarith
  have hηδ : η < δ := by dsimp [η]; linarith
  have hiG : dist (G η) (G 0) < ε / 2 := by
    apply hbound
    simpa [Real.dist_eq, abs_of_pos hη] using hηδ
  have href0 : 1 - Phi ((a - t) / Real.sqrt v) = G 0 := by
    dsimp [G]
    rw [show (a - t) / Real.sqrt v = -((t + 0 - a) / Real.sqrt v) by ring]
    exact Phi_reflected _
  have hrefη : 1 - Phi ((a - (t + η)) / Real.sqrt v) = G η := by
    dsimp [G]
    rw [show (a - (t + η)) / Real.sqrt v = -((t + η - a) / Real.sqrt v) by ring]
    exact Phi_reflected _
  filter_upwards [hX, Metric.tendsto_nhds.mp (h t) (ε / 2) (by linarith),
    Metric.tendsto_nhds.mp (h (t + η)) (ε / 2) (by linarith)] with d hmeas hloD hhiD
  let μ := noiseLaw d (m d)
  let FL := μ.real {z | X d z ≤ t}
  let U0 := μ.real {z | t ≤ X d z}
  let Uη := μ.real {z | t + η ≤ X d z}
  let V0 := μ.real {z | X d z < t}
  let Vη := μ.real {z | X d z < t + η}
  change dist U0 (Phi ((a - t) / Real.sqrt v)) < ε / 2 at hloD
  change dist Uη (Phi ((a - (t + η)) / Real.sqrt v)) < ε / 2 at hhiD
  have hn0 : NullMeasurableSet {z | t ≤ X d z} μ :=
    nullMeasurableSet_le aemeasurable_const hmeas
  have hnη : NullMeasurableSet {z | t + η ≤ X d z} μ :=
    nullMeasurableSet_le aemeasurable_const hmeas
  have hc0 : V0 = 1 - U0 := by
    dsimp only [V0, U0]
    rw [show {z | X d z < t} = {z | t ≤ X d z}ᶜ by ext; simp]
    exact probReal_compl_eq_one_sub₀ hn0
  have hcη : Vη = 1 - Uη := by
    dsimp only [Vη, Uη]
    rw [show {z | X d z < t + η} = {z | t + η ≤ X d z}ᶜ by ext; simp]
    exact probReal_compl_eq_one_sub₀ hnη
  have hlow : V0 ≤ FL := measureReal_mono fun _ hz => le_of_lt (show X d _ < t from hz)
  have hupp : FL ≤ Vη := measureReal_mono fun z hz =>
    show X d z < t + η from lt_of_le_of_lt hz (lt_add_of_pos_right t hη)
  have hGt : G 0 = Phi ((t - a) / Real.sqrt v) := by simp [G]
  rw [← hGt, Real.dist_eq, abs_lt]
  change -ε < FL - G 0 ∧ FL - G 0 < ε
  rw [Real.dist_eq] at hloD hhiD hiG
  have hloD' := abs_lt.mp hloD
  have hhiD' := abs_lt.mp hhiD
  have hiG' := abs_lt.mp hiG
  constructor <;> linarith

/-- The trace deformation in the Haar profile calibrates the random capacity ratio at
every threshold t. The chosen center in `CriticalScale` adds one to the Gaussian mean. -/
theorem deformed_Haar_capacity_ratio_CLT {m : ℕ → ℕ} {α : ℝ} (hm : CriticalScale m α) :
    ProxyGaussianLimit m
      (fun d z => (d : ℝ) * (capacity z / Real.sqrt (referenceLoad z) - 1))
      (1 + α/kappa) (sigmaSq/kappa^2) := by
  have hσ : 0 < sigmaSq / kappa^2 := by positivity [sigmaSq_pos, kappa_pos]
  apply normalLimit_of_upperTails hσ
  · filter_upwards [hm.eventually_interior] with d h
    have hc := (measurable_capacity h.1 h.2.1 h.2.2).aemeasurable (μ := noiseLaw d (m d))
    apply Measurable.aemeasurable
    have hc' := measurable_capacity h.1 h.2.1 h.2.2
    fun_prop
  · intro t
    have hsqrt : Real.sqrt (sigmaSq/kappa^2) = sigma/kappa := by
      rw [Real.sqrt_div sigmaSq_pos.le, Real.sqrt_sq kappa_pos.le]
      rfl
    have harg : ((1+α/kappa)-t)/(sigma/kappa) = (α+kappa-kappa*t)/sigma := by
      field_simp [kappa_pos.ne', sigma_pos.ne']
      ring
    rw [hsqrt, harg]
    apply (deformed_Haar_fit_limit hm t).congr'
    have hnat : Tendsto (fun d : ℕ => (d : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    filter_upwards [hm.eventually_interior, hnat.eventually_gt_atTop (-t)] with d h hdt
    apply deformedHaarProb_eq_ratio_tail h.1 h.2.1 h.2.2
    have hd : (0 : ℝ) < d := by exact_mod_cast h.1
    have : -1 < t / (d:ℝ) := (lt_div_iff₀ hd).2 (by linarith)
    linarith

/-- The baseline length is sampled from different independent Gaussian coordinates than
the capacity, so division of their characteristic functions is legitimate. -/
theorem reference_indep_capacity {d m : ℕ} (hd : 0 < d) (hm : 2 ≤ m)
    (hk : m < d*(d+1)/2) :
    IndepFun (@referenceStat d m) (@capacityStat d m) (noiseLaw d m) := by
  let G := Fin d → ℝ
  let A := Fin d → Fin d → ℝ
  let r := fun z : Fin m → RowNoise d => fun i => ((z i).1, (z i).2.1)
  let a := fun z : Fin m → RowNoise d => fun i => (z i).2.2
  let R := fun q : Fin m → (G × G) =>
    @referenceStat d m (fun i => ((q i).1, ((q i).2, fun _ _ => 0)))
  let C := fun q : Fin m → A =>
    @capacityStat d m (fun i => ((fun _ => 0), ((fun _ => 0), q i)))
  have hR : Measurable R := by
    dsimp [R, referenceStat, rescale]
    fun_prop
  have hc := measurable_capacity hd hm hk
  have hC : Measurable C := by
    dsimp [C, capacityStat, rescale]
    fun_prop
  have hcomp := (indep_radial_angular d m).comp hR hC
  have hReq : R ∘ r = @referenceStat d m := rfl
  have hCeq : C ∘ a = @capacityStat d m := rfl
  rw [hReq, hCeq] at hcomp
  exact hcomp

/-- If independent summands have normal limits for Y and X−Y, then X converges to the
deconvolution. Divide characteristic functions pointwise. With u>v the limiting quotient
is the characteristic function of N(a+b,u−v). -/
theorem independent_normal_deconvolution {m : ℕ → ℕ}
    {X Y : (d : ℕ) → ProxySample d (m d) → ℝ} {a b u v : ℝ}
    (hv : 0 < v) (huv : 0 < u-v)
    (hmeas : ∀ᶠ d : ℕ in atTop,
      AEMeasurable (X d) (noiseLaw d (m d)) ∧ AEMeasurable (Y d) (noiseLaw d (m d)))
    (hind : ∀ᶠ d : ℕ in atTop, IndepFun (Y d) (X d) (noiseLaw d (m d)))
    (hDiff : ProxyGaussianLimit m (fun d z => X d z - Y d z) a u)
    (hY : ProxyGaussianLimit m Y b v) : ProxyGaussianLimit m X (a+b) (u-v) := by
  have hu : 0 < u := by linarith
  have hx := hmeas.mono fun _ h => h.1
  have hy := hmeas.mono fun _ h => h.2
  have hd : ∀ᶠ d in atTop, AEMeasurable (fun z => X d z - Y d z) (noiseLaw d (m d)) :=
    hmeas.mono fun _ h => h.1.sub h.2
  apply (proxyGaussianLimit_iff_charFun huv hx).mpr
  intro t
  have hD := (proxyGaussianLimit_iff_charFun hu hd).mp hDiff t
  have hB := (proxyGaussianLimit_iff_charFun hv hy).mp hY (-t)
  have hb : charFun (gaussianReal b v.toNNReal) (-t) ≠ 0 := by
    rw [charFun_gaussianReal]
    exact Complex.exp_ne_zero _
  have he : charFun (gaussianReal a u.toNNReal) t / charFun (gaussianReal b v.toNNReal) (-t) =
      charFun (gaussianReal (a+b) (u-v).toNNReal) t := by
    apply (div_eq_iff hb).mpr
    rw [gaussianReal_charFun_diff _ _ _ _ _ huv hv, add_sub_cancel_right, sub_add_cancel]
  rw [← he]
  refine (hD.div hB hb).congr' ?_
  filter_upwards [hmeas, hind, hB.eventually_ne hb] with d hm hi hne
  exact (div_eq_iff hne).mpr (proxy_charFun_difference hm.1 hm.2 hi.symm t)

private lemma large_window_of_normalLimit {m : ℕ → ℕ}
    {X : (d : ℕ) → ProxySample d (m d) → ℝ} {a v : ℝ} (hv : 0 < v)
    (hX : ProxyGaussianLimit m X a v)
    (hM : ∀ᶠ d : ℕ in atTop, AEMeasurable (X d) (noiseLaw d (m d))) :
    ∀ ρ : ℝ, 0 < ρ → ∃ N : ℝ, 0 < N ∧ ∀ᶠ d : ℕ in atTop,
      (noiseLaw d (m d)).real {z | N < |X d z|} < ρ := by
  let G : ℝ → ℝ := fun t => Phi ((t-a)/Real.sqrt v)
  have hscale : Tendsto (fun x : ℝ => x/Real.sqrt v) atTop atTop :=
    tendsto_id.atTop_div_const (Real.sqrt_pos.2 hv)
  have htop : Tendsto G atTop (𝓝 1) := by
    have hs := tendsto_atTop_add_const_right atTop (-a/Real.sqrt v) hscale
    refine ((tendsto_cdf_atTop (gaussianReal 0 1)).comp hs).congr' ?_
    filter_upwards [] with x
    dsimp [G, Phi]
    congr 2
    ring
  have hbot : Tendsto G atBot (𝓝 0) := by
    have hscale' : Tendsto (fun x : ℝ => x/Real.sqrt v) atBot atBot := by
      simpa [div_eq_mul_inv] using
        tendsto_id.atBot_mul_const' (inv_pos.2 (Real.sqrt_pos.2 hv))
    have hs := tendsto_atBot_add_const_right atBot (-a/Real.sqrt v) hscale'
    refine ((tendsto_cdf_atBot (gaussianReal 0 1)).comp hs).congr' ?_
    filter_upwards [] with x
    dsimp [G, Phi]
    congr 2
    ring
  intro ρ hρ
  have hT : Tendsto (fun N : ℝ => G (-N) + (1-G N)) atTop (𝓝 0) := by
    have h := (hbot.comp (tendsto_neg_atTop_atBot)).add (htop.const_sub 1)
    norm_num at h
    simpa using h
  obtain ⟨N, hN⟩ := (hT.eventually_lt_const hρ).exists
  have hN' : G (-N) + (1-G N) < ρ := hN
  have h := (hX (-N)).add ((hX N).const_sub 1)
  have he : Tendsto (fun d => ((noiseLaw d (m d)) {z | X d z ≤ -N}).toReal +
      (1 - ((noiseLaw d (m d)) {z | X d z ≤ N}).toReal)) atTop
      (𝓝 (G (-N) + (1-G N))) := by
    simpa only [G] using h
  refine ⟨max 1 N, by positivity, ?_⟩
  filter_upwards [he.eventually_lt_const hN', hM] with d hd hmeas
  have hsub : {z | max 1 N < |X d z|} ⊆ {z | X d z ≤ -N} ∪ {z | X d z ≤ N}ᶜ := by
    intro z hz
    change max 1 N < |X d z| at hz
    by_cases hx : X d z ≤ N
    · left
      have hxneg : max 1 N < -X d z := by
        have hs := lt_abs.mp hz
        apply hs.resolve_left
        exact not_lt_of_ge (hx.trans (le_max_right 1 N))
      dsimp
      have hle : N ≤ max 1 N := le_max_right _ _
      linarith
    · exact Or.inr hx
  calc
    (noiseLaw d (m d)).real {z | max 1 N < |X d z|} ≤
        (noiseLaw d (m d)).real ({z | X d z ≤ -N} ∪ {z | X d z ≤ N}ᶜ) :=
      measureReal_mono hsub
    _ ≤ ((noiseLaw d (m d)) {z | X d z ≤ -N}).toReal +
        (1 - ((noiseLaw d (m d)) {z | X d z ≤ N}).toReal) := by
      apply (measureReal_union_le _ _).trans_eq
      rw [measureReal_compl₀ (nullMeasurableSet_le hmeas aemeasurable_const), probReal_univ]
      rfl
    _ < ρ := hd

private lemma bounded_pair_of_normalLimits {m : ℕ → ℕ}
    {X Y : (d : ℕ) → ProxySample d (m d) → ℝ} {a b u v : ℝ}
    (hu : 0 < u) (hv : 0 < v)
    (hX : ProxyGaussianLimit m X a u) (hY : ProxyGaussianLimit m Y b v)
    (hM : ∀ᶠ d : ℕ in atTop,
      AEMeasurable (X d) (noiseLaw d (m d)) ∧ AEMeasurable (Y d) (noiseLaw d (m d))) :
    ∀ ρ : ℝ, 0 < ρ → ∃ N : ℝ, 0 < N ∧ ∀ᶠ d : ℕ in atTop,
      (noiseLaw d (m d)).real {z | N < |X d z| ∨ N < |Y d z|} < ρ := by
  intro ρ hρ
  obtain ⟨N₁, hN₁, h₁⟩ := large_window_of_normalLimit hu hX (hM.mono fun _ h => h.1) (ρ/2) (half_pos hρ)
  obtain ⟨N₂, hN₂, h₂⟩ := large_window_of_normalLimit hv hY (hM.mono fun _ h => h.2) (ρ/2) (half_pos hρ)
  refine ⟨max N₁ N₂, by positivity, ?_⟩
  filter_upwards [h₁, h₂] with d h1 h2
  have hsub : {z | max N₁ N₂ < |X d z| ∨ max N₁ N₂ < |Y d z|} ⊆
      {z | N₁ < |X d z|} ∪ {z | N₂ < |Y d z|} := by
    intro z hz
    rcases hz with hx | hy
    · exact Or.inl (lt_of_le_of_lt (le_max_left _ _) hx)
    · exact Or.inr (lt_of_le_of_lt (le_max_right _ _) hy)
  exact (measureReal_mono hsub).trans_lt ((measureReal_union_le _ _).trans_lt (by linarith))

/-- The exact identity W−Z=(G/k)(C+C²/(2d)) turns convergence of the Haar ratio
C=d(r*/√G−1) into convergence of the difference. G/k tends to one and C is tight. -/
private def Hstat (d : ℕ) {m : ℕ} (z : ProxySample d m) : ℝ :=
  (d : ℝ) * (capacity z / Real.sqrt (referenceLoad z) - 1)

private lemma reference_difference_negligible {m : ℕ → ℕ} {α : ℝ}
    (hm : CriticalScale m α)
    (hH : ProxyGaussianLimit m
      (fun d z => (d : ℝ) * (capacity z / Real.sqrt (referenceLoad z) - 1))
      (1 + α/kappa) (sigmaSq/kappa^2))
    (hG : ProxyGaussianLimit m (fun _ => referenceStat) 0 2) :
    NegligibleNoise m (fun d z => capacityStat z-referenceStat z-Hstat d z) := by
  have hM : ∀ᶠ d : ℕ in atTop,
      AEMeasurable (@Hstat d (m d)) (noiseLaw d (m d)) ∧
      AEMeasurable (@referenceStat d (m d)) (noiseLaw d (m d)) := by
    filter_upwards [hm.eventually_interior] with d hd
    have hc := (measurable_capacity hd.1 hd.2.1 hd.2.2).aemeasurable
      (μ := noiseLaw d (m d))
    have hcap := measurable_capacity hd.1 hd.2.1 hd.2.2
    constructor
    · apply Measurable.aemeasurable
      unfold Hstat
      exact ((hcap.div measurable_referenceLoad.sqrt).sub measurable_const).const_mul (d : ℝ)
    · apply Measurable.aemeasurable
      unfold referenceStat rescale
      fun_prop
  intro ε hε
  rw [Metric.tendsto_nhds]
  intro ρ hρ
  obtain ⟨N, hN, hbad⟩ := bounded_pair_of_normalLimits
    (by positivity [sigmaSq_pos, kappa_pos] : (0 : ℝ) < sigmaSq/kappa^2)
    (by norm_num : (0 : ℝ) < 2)
    hH hG hM ρ hρ
  obtain ⟨K, hK⟩ := exists_nat_gt (3*N^2/ε)
  have hdN : ∀ᶠ d : ℕ in atTop,
      ∀ᵐ z ∂noiseLaw d (m d),
        |Hstat d z| ≤ N → |referenceStat z| ≤ N →
        |(capacityStat z-referenceStat z)-Hstat d z| ≤ 3*N^2/(d : ℝ) := by
    filter_upwards [hm.eventually_interior, eventually_ge_atTop ⌈2*N⌉₊,
      eventually_ge_atTop K] with d hd hdN hbig
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd.1
    have hcoord : ∀ᵐ z ∂noiseLaw d (m d), 0 < referenceLoad z := by
      letI : NullSingletonClass (gaussianReal 0 (1 : ℝ≥0)) :=
        nullSingletonClass_gaussianReal (by norm_num)
      let i : Fin (m d-1) := ⟨0, by omega⟩
      have he : MeasurePreserving (fun z : ProxySample d (m d) =>
          (z ⟨i.val, by have := i.isLt; omega⟩).1 ⟨0, hd.1⟩) (noiseLaw d (m d))
          (gaussianReal 0 1) := by
        exact ((measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) ⟨0, hd.1⟩).comp
          measurePreserving_fst).comp (measurePreserving_eval _ _)
      have hp : ∀ᵐ g ∂standardPointLaw d, 0 < radiusSq g :=
        ae_standardPoint_radius_pos hd.1
      have he' := he.quasiMeasurePreserving.ae
        (show ∀ᵐ g ∂gaussianReal 0 1, g ≠ 0 from Measure.ae_ne _ 0)
      filter_upwards [he'] with z hz
      unfold referenceLoad
      simp only [referenceLoad, dif_pos hd.1]
      apply Finset.sum_pos' (fun i _ => sq_nonneg _)
      exact ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hz⟩
    apply hcoord.mono
    intro z hzG hHabs hZabs
    let G := referenceLoad z
    let k : ℝ := (m d - 1 : ℕ)
    let H : ℝ := Hstat d z
    let q : ℝ := G/k
    let Z := referenceStat z
    have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega : 0 < m d-1)
    have hkne : ((m d-1 : ℕ) : ℝ) ≠ 0 := by
      have hn : 0 < m d-1 := by omega
      exact_mod_cast hn.ne'
    have hC : capacity z = (1+H/(d : ℝ))*Real.sqrt G := by
      dsimp [H, Hstat, G]
      field_simp [hd0.ne', ne_of_gt hzG]
      nlinarith [Real.sq_sqrt hzG.le]
    have hW : capacityStat z-referenceStat z = q*(H+H^2/(2*(d : ℝ))) := by
      dsimp [q, capacityStat, referenceStat, rescale, G, k, H]
      rw [hC]
      field_simp [hd0.ne', hkne, ne_of_gt hzG]
      rw [Real.sq_sqrt hzG.le]
      dsimp [Hstat]
      rw [hC]
      simp only [G, Real.sq_sqrt hzG.le]
      field_simp [(Real.sqrt_pos.2 hzG).ne', hd0.ne']
      ring
    have hZrel : Z = (d : ℝ)/2*(q-1) := by
      dsimp [Z, referenceStat, rescale, G, q, k]
      dsimp [k] at hk0
      field_simp [hd0.ne', hkne]
    have hqnonneg : 0 ≤ q := by
      dsimp [q]
      exact div_nonneg hzG.le hk0.le
    have hqone : q-1 = (2/(d : ℝ))*Z := by
      rw [hZrel]
      field_simp [hd0.ne']
    have hqle : q ≤ 2 := by
      have hzle : Z ≤ N := (abs_le.mp ‹|Z| ≤ N›).2
      have hceil : 2*N ≤ (⌈2*N⌉₊ : ℝ) := Nat.le_ceil _
      have hcast : 2*N ≤ (d : ℝ) := hceil.trans (by exact_mod_cast hdN)
      rw [show q = 1 + (2/(d : ℝ))*Z by linarith [hqone]]
      have hquot : 2*N/(d : ℝ) ≤ 1 := (div_le_iff₀ hd0).mpr (by linarith)
      nlinarith [mul_le_mul_of_nonneg_left hzle (show 0 ≤ 2/(d : ℝ) by positivity)]
    have hqabs : |q-1| ≤ 2*(N/(d : ℝ)) := by
      rw [hqone, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2/d)]
      exact (mul_le_mul_of_nonneg_left hZabs (by positivity)).trans_eq (by ring)
    have hH2 : H^2 ≤ N^2 := sq_le_sq.mpr (by simpa only [abs_of_pos hN] using hHabs)
    have hdiv : H^2/(2*(d : ℝ)) ≤ N^2/(2*(d : ℝ)) :=
      div_le_div_of_nonneg_right hH2 (by positivity)
    have hterm1 : q*(H^2/(2*(d : ℝ))) ≤ 2*(N^2/(2*(d : ℝ))) := by
      have hmul := mul_le_mul hqle hdiv (by positivity) (by positivity)
      exact hmul
    have hterm2 : |(q-1)*Hstat d z| ≤ (2*N/(d : ℝ))*N := by
      calc
        |(q-1)*(Hstat d z)| = |q-1| * |Hstat d z| := abs_mul _ _
        _ ≤ (2*N/(d : ℝ))*N := by
          have ht := mul_le_mul hqabs hHabs (abs_nonneg _) (by positivity)
          ring_nf at ht ⊢
          simpa only [abs_mul] using ht
    change |capacityStat z-referenceStat z-H| ≤ 3*N^2/(d : ℝ)
    rw [hW]
    have herr : q*(H+H^2/(2*(d : ℝ)))-H = q*H^2/(2*(d : ℝ))+(q-1)*H := by ring
    rw [herr]
    calc
      |q*H^2/(2*(d : ℝ))+(q-1)*H| ≤
          |q*H^2/(2*(d : ℝ))|+|(q-1)*H| := abs_add_le _ _
      _ = q*H^2/(2*(d : ℝ))+|(q-1)*H| := by
        rw [abs_of_nonneg (div_nonneg (mul_nonneg hqnonneg (sq_nonneg _)) (by positivity))]
      _ ≤ 2*(N^2/(2*(d : ℝ)))+(2*N/(d : ℝ))*N := by
        simpa only [mul_div_assoc] using add_le_add hterm1 hterm2
      _ = 3*N^2/(d : ℝ) := by field_simp [hd0.ne']; ring
  filter_upwards [hbad, hdN, hm.eventually_interior, eventually_ge_atTop K]
    with d hd hdB hdD hbig
  have hsub : ∀ᵐ z ∂noiseLaw d (m d),
      ε < |(capacityStat z-referenceStat z)-Hstat d z| →
        N < |Hstat d z| ∨ N < |referenceStat z| := by
    filter_upwards [hdB] with z hzB
    intro hz
    by_contra hnot
    have hb : |Hstat d z| ≤ N ∧ |referenceStat z| ≤ N := by
      refine ⟨le_of_not_gt (fun h => hnot (Or.inl h)),
        le_of_not_gt (fun h => hnot (Or.inr h))⟩
    have hle := hzB hb.1 hb.2
    change ε < |(capacityStat z-referenceStat z)-Hstat d z| at hz
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hdD.1
    have hc : 3*N^2/(ε : ℝ) < (d : ℝ) :=
      hK.trans_le (by exact_mod_cast hbig)
    have hc' := mul_lt_mul_of_pos_left hc hε
    have hmid : 3*N^2 = ε*(3*N^2/ε) := by field_simp [hε.ne']
    have hsmall : 3*N^2/(d : ℝ) < ε := (div_lt_iff₀ hd0).mpr (by
      nlinarith only [hc', hmid])
    linarith only [hle, hsmall, hz]
  calc
    dist (show ℝ from (noiseLaw d (m d)).real {z : ProxySample d (m d) |
      ε < |(capacityStat z-referenceStat z)-Hstat d z|}) 0 =
        (noiseLaw d (m d)).real {z : ProxySample d (m d) |
          ε < |(capacityStat z-referenceStat z)-Hstat d z|} := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    _ ≤ (noiseLaw d (m d)).real {z | N < |Hstat d z| ∨ N < |referenceStat z|} :=
      by
        apply ENNReal.toReal_mono (measure_ne_top _ _)
        exact measure_mono_ae hsub
    _ < ρ := hd

/-- The exact identity W−Z=(G/k)(C+C²/(2d)) turns convergence of the Haar ratio
C=d(r*/√G−1) into convergence of the difference. G/k tends to one and C is tight. -/
theorem reference_difference_CLT {m : ℕ → ℕ} {α : ℝ} (hm : CriticalScale m α)
    (hH : ProxyGaussianLimit m
      (fun d z => (d : ℝ) * (capacity z / Real.sqrt (referenceLoad z) - 1))
      (1 + α/kappa) (sigmaSq/kappa^2))
    (hG : ProxyGaussianLimit m (fun _ => referenceStat) 0 2) :
    ProxyGaussianLimit m (fun _ z => capacityStat z - referenceStat z)
      (1 + α/kappa) (sigmaSq/kappa^2) := by
  have hp := normalLimit_perturb (X := fun d z => Hstat d z)
    (Y := fun d z => capacityStat z-referenceStat z)
    (a := 1+α/kappa) (b := 0) (v := sigmaSq/kappa^2)
    (by positivity [sigmaSq_pos, kappa_pos]) hH
    (by simpa only [zero_add] using reference_difference_negligible hm hH hG)
  simpa only [add_zero] using hp

/-- Remove the reference variance to get the capacity law itself. -/
theorem capacity_CLT_of_Haar {m : ℕ → ℕ} {α : ℝ} (hm : CriticalScale m α)
    (hH : ProxyGaussianLimit m
      (fun d z => (d : ℝ) * (capacity z / Real.sqrt (referenceLoad z) - 1))
      (1 + α/kappa) (sigmaSq/kappa^2))
    (hG : ProxyGaussianLimit m (fun _ => referenceStat) 0 2) :
    ProxyGaussianLimit m (fun _ => capacityStat) (1 + α/kappa) (sigmaSq/kappa^2 - 2) := by
  have hM : ∀ᶠ d : ℕ in atTop,
      AEMeasurable (@capacityStat d (m d)) (noiseLaw d (m d)) ∧
      AEMeasurable (@referenceStat d (m d)) (noiseLaw d (m d)) := by
    filter_upwards [hm.eventually_interior] with d h
    have hc := (measurable_capacity h.1 h.2.1 h.2.2).aemeasurable (μ := noiseLaw d (m d))
    constructor
    · unfold capacityStat rescale
      fun_prop
    · apply Measurable.aemeasurable
      unfold referenceStat rescale
      fun_prop
  have hi := hm.eventually_interior.mono fun _ h => reference_indep_capacity h.1 h.2.1 h.2.2
  simpa only [add_zero] using independent_normal_deconvolution (by norm_num : (0:ℝ) < 2)
    capacity_variance_pos hM hi (reference_difference_CLT hm hH hG) hG

/-- Convert two independent limiting normals into a crossing probability. The boundary
has measure zero because the sum of the two variances is positive. This lemma does not
require a coupling across dimensions. -/
theorem independent_crossing_limit
    {m : ℕ → ℕ} {X Y : (d : ℕ) → ProxySample d (m d) → ℝ} {a b u v : ℝ}
    (hu : 0 < u) (hv : 0 < v)
    (hmeas : ∀ᶠ d : ℕ in atTop, AEMeasurable (X d) (noiseLaw d (m d)) ∧
       AEMeasurable (Y d) (noiseLaw d (m d)))
    (hind : ∀ᶠ d : ℕ in atTop, IndepFun (X d) (Y d) (noiseLaw d (m d)))
    (hX : ProxyGaussianLimit m X a u) (hY : ProxyGaussianLimit m Y b v) :
    Tendsto (fun d => ((noiseLaw d (m d)) {z | X d z ≤ Y d z}).toReal) atTop
      (𝓝 (Phi ((b-a)/Real.sqrt (u+v)))) := by
  have hx := hmeas.mono fun _ h => h.1
  have hy := hmeas.mono fun _ h => h.2
  have hd : ∀ᶠ d in atTop, AEMeasurable (fun z => X d z - Y d z) (noiseLaw d (m d)) :=
    hmeas.mono fun _ h => h.1.sub h.2
  have hD : ProxyGaussianLimit m (fun d z => X d z - Y d z) (a-b) (u+v) := by
    apply (proxyGaussianLimit_iff_charFun (add_pos hu hv) hd).mpr
    intro t
    have hA := (proxyGaussianLimit_iff_charFun hu hx).mp hX t
    have hB := (proxyGaussianLimit_iff_charFun hv hy).mp hY (-t)
    rw [← gaussianReal_charFun_diff _ _ _ _ _ hu hv]
    refine (hA.mul hB).congr' ?_
    filter_upwards [hmeas, hind] with d hm hi
    exact (proxy_charFun_difference hm.1 hm.2 hi t).symm
  simpa only [sub_nonpos, zero_sub, neg_sub] using hD 0

theorem measurable_stats {d m : ℕ} (hd : 0 < d) (hm : 2 ≤ m) (hk : m < d*(d+1)/2) :
    AEMeasurable (@loadStat d m) (noiseLaw d m) ∧
      AEMeasurable (@capacityStat d m) (noiseLaw d m) := by
  have hc := (measurable_capacity hd hm hk).aemeasurable (μ := noiseLaw d m)
  constructor
  · unfold loadStat rescale traceLoad proxyWeight proxyT oneLegScale traceCoordinate radiusSq
    fun_prop
  · unfold capacityStat rescale
    fun_prop

/-- The independent-radii model reproduces the Haar variance and subtracts κd from its
center. The shift comes from the load mean, while the two independent noise variances add. -/
theorem oneLeg_fit_profile {m : ℕ → ℕ} {α : ℝ} (hm : CriticalScale m α) :
    Tendsto (fun d => oneLegProb d (m d)) atTop (𝓝 (profile α)) := by
  have hL := load_CLT_of_moments hm traceMoments_oneLeg
  have hC := capacity_CLT_of_Haar hm (deformed_Haar_capacity_ratio_CLT hm)
    (reference_load_CLT hm)
  have hlim := independent_crossing_limit (by norm_num : (0:ℝ) < 2)
    capacity_variance_pos
    (hm.eventually_interior.mono fun _ h => measurable_stats h.1 h.2.1 h.2.2)
    (hm.eventually_interior.mono fun _ h => indep_load_capacity h.1 h.2.1 h.2.2) hL hC
  have hvar : 2 + (sigmaSq/kappa^2 - 2) = sigmaSq/kappa^2 := by ring
  have hsqrt : Real.sqrt (sigmaSq / kappa^2) = sigma / kappa := by
    rw [Real.sqrt_div sigmaSq_pos.le, Real.sqrt_sq kappa_pos.le]
    rfl
  have harg : ((1 + α/kappa) - 1)/(sigma/kappa) = α/sigma := by
    field_simp [kappa_pos.ne', sigma_pos.ne']
    ring
  rw [hvar, hsqrt, harg] at hlim
  apply hlim.congr'
  filter_upwards [hm.eventually_interior] with d h
  exact (oneLegProb_eq_crossing h.1 h.2.1 h.2.2).symm

end
end EllipsoidFitting.CriticalCLT
