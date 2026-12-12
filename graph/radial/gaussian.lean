import definitions
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import graph.h2.row

/-!
# Gaussian

This module collects the following parts, each in its own section:

- `gaussian_density`
- `gaussian_annulus`
-/

/-! ## `gaussian_density` -/

section

open Matrix MeasureTheory ProbabilityTheory Filter
open scoped Classical BigOperators Topology ENNReal NNReal

namespace EllipsoidFitting.Graph.RadialGaussianStein
variable {d : ℕ}

noncomputable def sqRadius (x : Fin d → ℝ) : ℝ := ∑i,x i^2

theorem sqRadius_eq_dot (x : Fin d → ℝ) : sqRadius x=x ⬝ᵥx := by
  simp only [sqRadius,dotProduct,pow_two]

theorem continuous_sqRadius : Continuous (sqRadius (d:=d)) := by
  unfold sqRadius
  fun_prop

theorem hasLineDerivAt_sqRadius (x : Fin d → ℝ) (i : Fin d) :
    HasLineDerivAt ℝ sqRadius (2*x i) x (Pi.single i 1) := by
  unfold HasLineDerivAt sqRadius
  have hh (j : Fin d) : HasDerivAt
      (fun t : ℝ => (x j+t*(Pi.single i (1 : ℝ) : Fin d → ℝ) j)^2)
      (2*x j*(Pi.single i (1 : ℝ) : Fin d → ℝ) j) 0 := by
    convert! (((hasDerivAt_id (0 : ℝ)).mul_const ((Pi.single i (1 : ℝ) : Fin d → ℝ) j)).const_add (x j)).pow 2 using 1
    simp
  convert! HasDerivAt.fun_sum (u:=Finset.univ) (fun j _=>hh j) using 1
  simp [Pi.single_apply]

/-- Compact scalar radial support gives genuine compact support in the
finite-dimensional sample space, including at the origin. -/
theorem HasCompactSupport.comp_sqRadius {h : ℝ → ℝ} (hh : HasCompactSupport h) :
    HasCompactSupport (fun x : Fin d → ℝ => h (sqRadius x)) := by
  obtain ⟨R,hR⟩ := hh.isCompact.bddAbove
  apply HasCompactSupport.intro (isCompact_closedBall (0 : Fin d → ℝ) (|R|+1))
  intro x hx
  by_contra hn
  have hs : sqRadius x≤ R := hR (subset_tsupport h (by exact hn))
  have hxi (i : Fin d) : |x i|≤|R|+1 := by
    have hi : (x i)^2 ≤ sqRadius x := Finset.single_le_sum
      (fun j _=>sq_nonneg (x j)) (Finset.mem_univ i)
    have hRR : R≤|R| := le_abs_self R
    have hpos : 0≤|R| := abs_nonneg R
    have hsq : |x i|^2=(x i)^2 := sq_abs (x i)
    nlinarith [sq_nonneg (|R|)]
  apply hx
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun i=>by simpa using hxi i)

private theorem lintegral_pi_prod {n : ℕ} (μ : Fin n → Measure ℝ) [∀i,SigmaFinite (μ i)]
    (f : Fin n → ℝ → ℝ≥0∞) (hf : ∀i,Measurable (f i)) :
    ∫⁻x,∏i,f i (x i) ∂Measure.pi μ=∏i,∫⁻x,f i x ∂μ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = ∫⁻p : ℝ×(Fin n → ℝ),f 0 p.1*∏i : Fin n,f i.succ (p.2 i)
          ∂((μ 0).prod (Measure.pi fun i : Fin n=>μ i.succ)) := by
        rw [←((measurePreserving_piFinSuccAbove μ 0).symm).lintegral_comp_emb
          (MeasurableEquiv.measurableEmbedding _)]
        congr 1
        ext p
        simp [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Fin.prod_univ_succ]
      _ = (∫⁻x,f 0 x ∂μ 0)*∫⁻y,∏i : Fin n,f i.succ (y i) ∂Measure.pi (fun i : Fin n=>μ i.succ) := by
        exact lintegral_prod_mul (hf 0).aemeasurable
          (Finset.measurable_prod _ (fun (i : Fin n) _=>(hf i.succ).comp (measurable_pi_apply i))).aemeasurable
      _ = _ := by rw [ih (fun i=>μ i.succ) (fun i=>f i.succ) (fun i=>hf i.succ),Fin.prod_univ_succ]

noncomputable def radialDensity (d : ℕ) (x : Fin d → ℝ) : ℝ :=
  (Real.sqrt (2*Real.pi*((d : ℝ)⁻¹)))⁻¹^d*Real.exp (-(d : ℝ)/2*sqRadius x)

theorem continuous_radialDensity : Continuous (radialDensity d) := by
  unfold radialDensity sqRadius
  fun_prop

theorem radialDensity_nonneg (x : Fin d → ℝ) : 0≤ radialDensity d x := by
  unfold radialDensity
  positivity

theorem gaussianPoint_eq_radialDensity (hd : 0< d) :
    gaussianPoint d=volume.withDensity (fun x=>ENNReal.ofReal (radialDensity d x)) := by
  have hv : ((d : ℝ≥0)⁻¹)≠0 := inv_ne_zero (by exact_mod_cast hd.ne')
  have he : gaussianPoint d=volume.withDensity
      (fun x=>∏i : Fin d,gaussianPDF 0 (d : ℝ≥0)⁻¹ (x i)) := by
    unfold gaussianPoint
    refine Measure.pi_eq fun s hs=>?_ 
    rw [withDensity_apply _ (MeasurableSet.univ_pi hs),volume_pi,Measure.restrict_pi_pi,
      lintegral_pi_prod _ _ (fun _=>measurable_gaussianPDF _ _)]
    apply Finset.prod_congr rfl
    intro i _
    rw [gaussianReal_apply _ hv]
  rw [he]
  congr 1
  funext x
  simp only [gaussianPDF]
  rw [←ENNReal.ofReal_prod_of_nonneg (fun i _=>gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal,sub_zero,NNReal.coe_inv,NNReal.coe_natCast,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,←Real.exp_sum,radialDensity]
  congr 2
  unfold sqRadius
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  field_simp

theorem integral_gaussianPoint_eq_density (hd : 0< d) (f : (Fin d → ℝ) → ℝ) :
    ∫x,f x ∂gaussianPoint d=∫x,radialDensity d x*f x := by
  rw [gaussianPoint_eq_radialDensity hd,
    integral_withDensity_eq_integral_toReal_smul (continuous_radialDensity.measurable.ennreal_ofReal)
      (Filter.Eventually.of_forall fun x=>ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (radialDensity_nonneg _),smul_eq_mul]

theorem hasLineDerivAt_radialDensity (x : Fin d → ℝ) (i : Fin d) :
    HasLineDerivAt ℝ (radialDensity d) (-(d : ℝ)*x i*radialDensity d x) x (Pi.single i 1) := by
  have hh := (((hasLineDerivAt_sqRadius x i).const_mul (-(d : ℝ)/2)).exp).const_mul
    ((Real.sqrt (2*Real.pi*((d : ℝ)⁻¹)))⁻¹^d)
  change HasDerivAt (fun t=>radialDensity d (x+t • Pi.single i 1)) _ 0
  convert! hh using 1
  simp only [radialDensity,zero_smul,add_zero]
  ring

end EllipsoidFitting.Graph.RadialGaussianStein

end

/-! ## `gaussian_annulus` -/

section

open Matrix MeasureTheory Filter
open scoped Classical BigOperators ENNReal

namespace EllipsoidFitting.Graph.RemainingScaffold.RadialMatrixMoment
open RadialGaussianStein

/-- Leaving the central annulus forces a fixed deviation from the mean squared
radius. The larger upper endpoint only makes this implication stronger. -/
theorem half_lt_abs_centered_of_not_mem_annulus {t : ℝ}
    (ht : t ∉ Set.Icc (1/2 : ℝ) 2) : 1/2 < |t-1| := by
  by_contra h
  have hab := abs_le.mp (le_of_not_gt h)
  exact ht ⟨by linarith [hab.1], by linarith [hab.2]⟩

/-- Uniform finite-sample annulus failure from the already proved arbitrary
even moments of each actual Gaussian row norm. -/
theorem gaussianSample_annulus_failure_le {d m : ℕ} (hd : 0 < d) (q : ℕ) :
    gaussianSample d m {v | ∃i, sqRadius (v i) ∉ Set.Icc (1/2 : ℝ) 2} ≤
      ENNReal.ofReal ((m : ℝ) * ((8*q : ℕ) : ℝ)^(2*q) / (d : ℝ)^q) := by
  have hrow (i : Fin m) :
      gaussianSample d m {v | sqRadius (v i) ∉ Set.Icc (1/2 : ℝ) 2} ≤
        ENNReal.ofReal (((8*q : ℕ) : ℝ)^(2*q) / (d : ℝ)^q) := by
    have hsub : {v : Fin m → Fin d → ℝ | sqRadius (v i) ∉ Set.Icc (1/2 : ℝ) 2} ⊆
        {v | (1/2 : ℝ) < |H2RowNorm.fluctuation v i|} := by
      intro v hv
      change (1/2 : ℝ) < |H2RowNorm.fluctuation v i|
      rw [H2RowNorm.fluctuation_eq_norm_sub_one hd, ←sqRadius_eq_dot]
      exact half_lt_abs_centered_of_not_mem_annulus hv
    apply (measure_mono hsub).trans
    apply (H2RowNorm.fluctuation_tail_le q hd i (by norm_num : (0 : ℝ)<1/2)).trans
    apply ENNReal.ofReal_le_ofReal
    apply le_of_eq
    have h8 : ((8*q : ℕ) : ℝ)=((4*q : ℕ) : ℝ)*2 := by push_cast; ring
    rw [h8, mul_pow, inv_pow]
    rw [div_eq_mul_inv, ←inv_pow, ←inv_pow, show ((1/2 : ℝ)⁻¹)=2 by norm_num]
    ring
  have hset : {v : Fin m → Fin d → ℝ | ∃i, sqRadius (v i) ∉ Set.Icc (1/2 : ℝ) 2} =
      ⋃i : Fin m, {v | sqRadius (v i) ∉ Set.Icc (1/2 : ℝ) 2} := by
    ext v
    simp
  rw [hset]
  calc
    _ ≤ ∑i : Fin m, gaussianSample d m
        {v | sqRadius (v i) ∉ Set.Icc (1/2 : ℝ) 2} := measure_iUnion_fintype_le _ _
    _ ≤ ∑_i : Fin m, ENNReal.ofReal (((8*q : ℕ) : ℝ)^(2*q)/(d : ℝ)^q) :=
      Finset.sum_le_sum (fun i _=>hrow i)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [←ENNReal.ofReal_natCast, ←ENNReal.ofReal_mul (Nat.cast_nonneg m)]
      congr 1
      ring

/-- With at most `d²` rows, a fixed tenth moment leaves an explicit cubic
decay in the dimension. -/
theorem gaussianSample_annulus_failure_le_cubic {d m : ℕ} (hd : 0 < d)
    (hm : m ≤ d^2) :
    gaussianSample d m {v | ∃i, sqRadius (v i) ∉ Set.Icc (1/2 : ℝ) 2} ≤
      ENNReal.ofReal ((40 : ℝ)^10 / (d : ℝ)^3) := by
  apply (gaussianSample_annulus_failure_le hd 5).trans
  apply ENNReal.ofReal_le_ofReal
  have hmR : (m : ℝ) ≤ (d : ℝ)^2 := by exact_mod_cast hm
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  calc
    _ ≤ (d : ℝ)^2 * (40 : ℝ)^10 / (d : ℝ)^5 :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hmR (by positivity)) (by positivity)
    _ = _ := by field_simp

/-- The annulus can be imposed at any fixed quadratic failure share under the
original sample-size upper bound. -/
theorem eventually_gaussianSample_annulus_failure_le_fraction
    (b : ℝ) (hb : 0 < b) :
    ∀ᶠ d : ℕ in atTop, ∀m : ℕ, m ≤ d^2 →
      gaussianSample d m {v | ∃i, sqRadius (v i) ∉ Set.Icc (1/2 : ℝ) 2} ≤
        ENNReal.ofReal (1 / (b*(d : ℝ)^2)) := by
  filter_upwards [eventually_ge_atTop (⌈b*(40 : ℝ)^10⌉₊+1)] with d hd m hm
  have hdpos : 0 < d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hdpos
  have hc : b*(40 : ℝ)^10 ≤ d := by
    exact (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈b*(40 : ℝ)^10⌉₊ ≤ d))
  apply (gaussianSample_annulus_failure_le_cubic hdpos hm).trans
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_div_iff₀ (pow_pos hdR 3) (mul_pos hb (pow_pos hdR 2))).mpr
  nlinarith [mul_le_mul_of_nonneg_right hc (sq_nonneg (d : ℝ))]

end EllipsoidFitting.Graph.RemainingScaffold.RadialMatrixMoment

end
