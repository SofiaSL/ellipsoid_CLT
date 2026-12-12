import graph.finite.mp.even_cyclic_detector_bound
import graph.offdiag.gram.ordered.gap_mp_series
import graph.finite.mp.logarithmic_ratio

/-! # Literal finite-label local strip series retain signed MP decay

The actual local tree and complete source-gap families are substituted
before the detector is applied. The finite coordinate scale is retained
exactly, including its fixed boundary normalization. No graph-family
reconstruction or independent scheme assertion is used.
-/

open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open MPInverse FiniteNoncrossing

private theorem rescale_series_inv (a : ℝ) (S : PowerSeries ℝ)
    (hS : PowerSeries.constantCoeff S≠0) :
    PowerSeries.rescale a (S⁻¹)=(PowerSeries.rescale a S)⁻¹ := by
  have hR : PowerSeries.constantCoeff (PowerSeries.rescale a S)≠0 := by
    rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.coeff_rescale,
      pow_zero,one_mul,PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact hS
  have hm:=congrArg (PowerSeries.rescale a) (PowerSeries.mul_inv_cancel S hS)
  rw [map_mul,map_one] at hm
  calc
    _=((PowerSeries.rescale a S)⁻¹*PowerSeries.rescale a S)*PowerSeries.rescale a (S⁻¹) := by
      rw [PowerSeries.inv_mul_cancel _ hR,one_mul]
    _=_ := by rw [mul_assoc,hm,mul_one]

noncomputable def gramActualLocalStripWeightSeries (d m : ℕ) (γ : ℝ)
    (c b s t : ℕ) : PowerSeries ℝ :=
  PowerSeries.X^(c+b)*(gramIndependentGapWeightSeries d m)^c*(gramLocalTreeWeightSeries d m)^b*
    ((1-PowerSeries.C (gramFiniteFeatureScale d*γ)*PowerSeries.X^2*
      (gramIndependentGapWeightSeries d m)^2)⁻¹)^s*
    ((1-PowerSeries.C γ*PowerSeries.X*gramLocalTreeWeightSeries d m)⁻¹)^t

/-- The literal finite d,m local families equal the normalized MP
resolvent after exact coordinate scaling, including every boundary edge. -/
theorem gramActualLocalStripWeightSeries_eq_rescale {d m : ℕ} (hd : 1 < d) (hm : 0 < m)
    {γ : ℝ} (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (c b s t : ℕ) :
    gramActualLocalStripWeightSeries d m γ c b s t=
      PowerSeries.C ((gramFiniteFeatureScale d)⁻¹^(c+b))*
        PowerSeries.rescale (gramFiniteFeatureScale d)
          (mpWholeStripResolventSeries (γ/gramFiniteFeatureScale d)
            (ncMPMoment (γ/gramFiniteFeatureScale d)) c b s t) := by
  let a:=gramFiniteFeatureScale d
  let ν:=γ/a
  let M:=ncMPMoment ν
  have ha : 0 < a := by
    dsimp only [a]
    rw [gramFiniteFeatureScale_eq_pair_scale hd]
    have hdR : (1 : ℝ) < d := by exact_mod_cast hd
    positivity
  have hν : gramFiniteFeatureAspect d m=ν := by
    dsimp only [gramFiniteFeatureAspect,ν,a]
    rw [hcal]
  have htree : gramLocalTreeWeightSeries d m=PowerSeries.rescale a (mpRecurrenceSeries M) := by
    have h:=gramLocalTreeWeightSeries_eq_rescale hd hm
    rw [hν] at h
    exact h
  have hgap : gramIndependentGapWeightSeries d m=PowerSeries.rescale a (mpRecurrenceTailSeries M) := by
    have h:=gramIndependentGapWeightSeries_eq_finite_MP_tail hd hm
    rw [hν] at h
    exact h
  have hclean : PowerSeries.rescale a
      (1-PowerSeries.C ν*PowerSeries.X^2*(mpRecurrenceTailSeries M)^2)=
      1-PowerSeries.C (a*γ)*PowerSeries.X^2*(gramIndependentGapWeightSeries d m)^2 := by
    simp only [map_sub,map_one,map_mul,map_pow,gramSourceGap_rescale_C,PowerSeries.rescale_X]
    rw [←hgap]
    have hνa : ν*a^2=a*γ := by dsimp only [ν];field_simp [ha.ne']
    rw [mul_pow,←map_pow]
    calc
      _=1-PowerSeries.C (ν*a^2)*PowerSeries.X^2*(gramIndependentGapWeightSeries d m)^2 := by
        rw [map_mul]
        ring
      _=_ := by rw [hνa,map_mul]
  have hdirty : PowerSeries.rescale a
      (1-PowerSeries.C ν*PowerSeries.X*mpRecurrenceSeries M)=
      1-PowerSeries.C γ*PowerSeries.X*gramLocalTreeWeightSeries d m := by
    simp only [map_sub,map_one,map_mul,gramSourceGap_rescale_C,PowerSeries.rescale_X]
    rw [←htree]
    have hνa : ν*a=γ := by dsimp only [ν];field_simp [ha.ne']
    calc
      _=1-PowerSeries.C (ν*a)*PowerSeries.X*gramLocalTreeWeightSeries d m := by
        rw [map_mul]
        ring
      _=_ := by rw [hνa]
  have hres : PowerSeries.rescale a (mpWholeStripResolventSeries ν M c b s t)=
      PowerSeries.C (a^(c+b))*gramActualLocalStripWeightSeries d m γ c b s t := by
    unfold mpWholeStripResolventSeries
    rw [map_mul,map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,map_pow,map_pow,
      rescale_series_inv a _ (by simp),rescale_series_inv a _ (by simp),hclean,hdirty,
      PowerSeries.rescale_X,←htree,←hgap]
    unfold gramActualLocalStripWeightSeries
    change _=PowerSeries.C (a^(c+b))*(PowerSeries.X^(c+b)*
      (gramIndependentGapWeightSeries d m)^c*(gramLocalTreeWeightSeries d m)^b*
      ((1-PowerSeries.C (a*γ)*PowerSeries.X^2*(gramIndependentGapWeightSeries d m)^2)⁻¹)^s*
      ((1-PowerSeries.C γ*PowerSeries.X*gramLocalTreeWeightSeries d m)⁻¹)^t)
    rw [mul_pow,←map_pow]
    ring
  change gramActualLocalStripWeightSeries d m γ c b s t=
    PowerSeries.C (a⁻¹^(c+b))*PowerSeries.rescale a (mpWholeStripResolventSeries ν M c b s t)
  rw [hres,←mul_assoc,←map_mul,←mul_pow,inv_mul_cancel₀ ha.ne',one_pow,map_one,one_mul]

theorem gramSeriesRootFunctional_C_mul (p : ℝ[X]) (S : PowerSeries ℝ) (x : ℝ) :
    mpSeriesRootFunctional p (PowerSeries.C x*S)=x*mpSeriesRootFunctional p S := by
  simp only [mpSeriesRootFunctional,PowerSeries.coeff_C_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Actual finite-label local series have only a polynomial detector
cost per fixed suppressed-skeleton cell on the original aspect window. -/
theorem gramActualLocalStrip_detector_abs_le {d m : ℕ} (hd : 2000 ≤ d) (hm : 0 < m)
    {γ : ℝ} (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ)
    (hγ0 : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4) (n c b s t : ℕ) :
    |mpSeriesRootFunctional ((finiteMPOrthogonal (gramFiniteFeatureScale d) γ (n+1))^2)
        (gramActualLocalStripWeightSeries d m γ c b s t)| ≤
      (8*((n+1 : ℕ) : ℝ)*((4*n+4 : ℕ) : ℝ)^4*(gramFiniteFeatureScale d*γ)^(n+1))*
        (64*((2*n+3 : ℕ) : ℝ))^(c+b+s+t) := by
  let a:=gramFiniteFeatureScale d
  have hp:=finite_mp_scale_parameters hd hγ0 hγ1
  have ha : 0 < a := hp.1
  have hγ : 0 < γ := by linarith
  have hνlo : 1/4 ≤ γ/a := hp.2.2.2.1
  have hνhi : γ/a ≤ 7/8 := hp.2.2.2.2.trans (by norm_num)
  have haL : (1/2 : ℝ) ≤ a := by
    have h:=hp.2.2.1
    change 1-a ≤ 1/2000 at h
    linarith
  have hai : a⁻¹ ≤ (2 : ℝ) := by
    calc
      a⁻¹ ≤ ((1/2 : ℝ))⁻¹ := inv_anti₀ (by norm_num) haL
      _=2 := by norm_num
  have hbase:=finiteMPWholeStripResolvent_detector_window_abs_le ha hγ hνlo hνhi
    (ncMPMoment_isMPRecurrence (γ/a)) n c b s t
  have hf : a⁻¹^(c+b) ≤ (2 : ℝ)^(c+b+s+t) :=
    (pow_le_pow_left₀ (inv_nonneg.mpr ha.le) hai _).trans
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega))
  rw [gramActualLocalStripWeightSeries_eq_rescale (by omega) hm hcal,
    gramSeriesRootFunctional_C_mul,abs_mul,abs_of_nonneg (pow_nonneg (inv_nonneg.mpr ha.le) _)]
  calc
    _≤(2 : ℝ)^(c+b+s+t)*
        ((8*((n+1 : ℕ) : ℝ)*((4*n+4 : ℕ) : ℝ)^4*(a*γ)^(n+1))*
          (32*((2*n+3 : ℕ) : ℝ))^(c+b+s+t)) :=
      mul_le_mul hf hbase (abs_nonneg _) (by positivity)
    _=_ := by
      have hpow : (64*((2*n+3 : ℕ) : ℝ))^(c+b+s+t)=
          (2 : ℝ)^(c+b+s+t)*(32*((2*n+3 : ℕ) : ℝ))^(c+b+s+t) := by
        rw [show 64*((2*n+3 : ℕ) : ℝ)=2*(32*((2*n+3 : ℕ) : ℝ)) by ring,
          mul_pow]
      rw [hpow]
      ring

end EllipsoidFitting.Graph.CompressedLiftGram
