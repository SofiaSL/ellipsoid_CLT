import graph.offdiag.schur.random.centered_inverse_probability
import graph.offdiag.gram.unscaled_inverse_mean_bias
import graph.middle.tail_envelope
import graph.offdiag.gram.two.trace_inverse_covariance_bound

/-!
# Fixed

This module collects the following parts, each in its own section:

- `center_failure_union`
- `center_variance_failure`
- `center_inverse_probability`
-/

/-! ## `center_failure_union` -/

section

open Matrix MeasureTheory Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.CompressedLiftGram
open GramRankOne

/-- The exact random-center split costs only the scalar centering error. -/
theorem norm_schurPolynomialKernel_fixed_center_le_random
    {d m : ℕ} (hd : d  ≠  0) (v : Fin m  →  Fin d  →  ℝ) (p : ℝ[X]) (β : ℝ) :
    ‖traceFreeDiagonalSchurPolynomialKernel v p-β • diagonalCoordinateProjector d‖  ≤ 
      ‖schurRandomCenteredKernel v p‖+|schurRandomTraceCenter v p-β| := by
  rw [traceFreeDiagonalSchurPolynomialKernel_centered_split]
  calc
    _  ≤  ‖schurRandomCenteredKernel v p‖+
        ‖(schurRandomTraceCenter v p-β) • diagonalCoordinateProjector d‖ := norm_add_le _ _
    _ = ‖schurRandomCenteredKernel v p‖+
        |schurRandomTraceCenter v p-β| *‖diagonalCoordinateProjector d‖ := by
      rw [norm_smul,Real.norm_eq_abs]
    _  ≤  _ := add_le_add le_rfl
      ((mul_le_mul_of_nonneg_left (diagonalCoordinateProjector_norm_le_one hd)
        (abs_nonneg _)).trans_eq (mul_one _))

/-- These are the literal failure events for the same original polynomial
and random center; no independence is needed. -/
theorem schurPolynomialKernel_fixed_center_failure_subset
    {d m : ℕ} (hd : d  ≠  0) (p : ℝ[X]) (β R S : ℝ) :
    {v : Fin m  →  Fin d  →  ℝ |
      R+S < ‖traceFreeDiagonalSchurPolynomialKernel v p-β • diagonalCoordinateProjector d‖} ⊆
      {v | R < ‖schurRandomCenteredKernel v p‖} ∪
        {v | S < |schurRandomTraceCenter v p-β|} := by
  intro v hv
  by_cases hR : R < ‖schurRandomCenteredKernel v p‖
  · exact Or.inl hR
  · by_cases hS : S < |schurRandomTraceCenter v p-β|
    · exact Or.inr hS
    · have hb := norm_schurPolynomialKernel_fixed_center_le_random hd v p β
      have hsum := add_le_add (le_of_not_gt hR) (le_of_not_gt hS)
      exact False.elim (not_lt_of_ge (hb.trans hsum) hv)

theorem schurPolynomialKernel_fixed_center_failure_measure_le
    {d m : ℕ} (hd : d  ≠  0) (p : ℝ[X]) (β R S : ℝ)
    (μ : Measure (Fin m  →  Fin d  →  ℝ)) :
    μ {v | R+S < ‖traceFreeDiagonalSchurPolynomialKernel v p-β • diagonalCoordinateProjector d‖}  ≤ 
      μ {v | R < ‖schurRandomCenteredKernel v p‖}+
        μ {v | S < |schurRandomTraceCenter v p-β|} :=
  (measure_mono (schurPolynomialKernel_fixed_center_failure_subset hd p β R S)).trans
    (measure_union_le _ _)

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `center_variance_failure` -/

section

open Filter Matrix MeasureTheory Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.CompressedLiftGram
open GramRankOne OriginalEstimatesProof Quantitative MPInverse

/-- The scalar mean is bounded by its genuine long-cap bias theorem.
The remaining scalar contribution is exactly its actual variance. -/
theorem eventually_schurPolynomialKernel_fixed_center_failure_le_actual_variance
    (ε κ : ℝ) (hκ : 640  ≤  κ) :
    ∀ᶠ d : ℕ in atTop,∀ (m N Dv : ℕ) (γ t : ℝ),
      0 < m  →  2*((m : ℝ)/(d : ℝ)^2)=γ  →  1/4  ≤  γ  →  γ  ≤  3/4  → 
      (rawVertexBudget N Dv : ℝ)  ≤  Real.log (d : ℝ)  →  0 < t  → 
      gaussianSample d m {v : Fin m  →  Fin d  →  ℝ |
        (4*schurRandomCenteredInverseRadius)*(sharpenedTraceOrder ε d : ℝ)^2*
            (d : ℝ)^(-1/2 : ℝ) + (t+gramInverseMeanBiasConstant/(d : ℝ)) <
          ‖traceFreeDiagonalSchurPolynomialKernel v
              (mpInversePolynomial γ (mpLongInverseCap κ d N))-
            (γ/(1-γ)) • diagonalCoordinateProjector d‖}  ≤ 
        ENNReal.ofReal (1/(8*(d : ℝ)^2)) +
          ENNReal.ofReal (schurRandomTraceVariance d m
            (mpInversePolynomial γ (mpLongInverseCap κ d N))/t^2) := by
  have hκ0 : 0  ≤  κ := by linarith only [hκ]
  filter_upwards [eventually_schurRandomCenteredInverse_failure_le ε κ hκ0,
    eventually_integral_schurRandomTraceCenter_inverse_long_cap_bias_le κ hκ,
    eventually_ge_atTop (1 : ℕ)]
    with d hrandom hmean hd m N Dv γ t hm hcal hγ hγ1 hbudget ht
  let p := mpInversePolynomial γ (mpLongInverseCap κ d N)
  let R := (4*schurRandomCenteredInverseRadius)*(sharpenedTraceOrder ε d : ℝ)^2*
    (d : ℝ)^(-1/2 : ℝ)
  let S := t+gramInverseMeanBiasConstant/(d : ℝ)
  have hR : 0  ≤  R := by
    dsimp only [R]
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num)
        schurRandomCenteredInverseRadius_pos.le) (sq_nonneg _))
      (Real.rpow_nonneg (Nat.cast_nonneg d) _)
  have hrandom' : gaussianSample d m {v : Fin m  →  Fin d  →  ℝ |
      R < ‖schurRandomCenteredKernel v p‖}  ≤ 
      ENNReal.ofReal (1/(8*(d : ℝ)^2)) := by
    apply (measure_mono (show {v : Fin m  →  Fin d  →  ℝ |
        R < ‖schurRandomCenteredKernel v p‖} ⊆
        {v | ¬QFBound (schurRandomCenteredKernel v p) R} from ?_)).trans
      (hrandom N Dv (mpLongInverseCap κ d N) hbudget le_rfl m γ hm hcal hγ hγ1)
    intro v hv hq
    exact not_lt_of_ge (MiddleTailSourceVariance.norm_le_of_qfBound hq hR) hv
  have hbias : |schurRandomTraceMean d m p-γ/(1-γ)|  ≤ 
      gramInverseMeanBiasConstant/(d : ℝ) :=
    hmean m N Dv γ hm hcal hγ hγ1 hbudget
  have hscalar : gaussianSample d m {v : Fin m  →  Fin d  →  ℝ |
      S < |schurRandomTraceCenter v p-γ/(1-γ)|}  ≤ 
      ENNReal.ofReal (schurRandomTraceVariance d m p/t^2) := by
    apply (measure_mono (show {v : Fin m  →  Fin d  →  ℝ |
        S < |schurRandomTraceCenter v p-γ/(1-γ)|} ⊆
        {v | t+|schurRandomTraceMean d m p-γ/(1-γ)| <
          |schurRandomTraceCenter v p-γ/(1-γ)|} from ?_)).trans
      (schurRandomTraceCenter_strict_bias_tail_le_variance p (γ/(1-γ)) ht)
    intro v hv
    exact (add_le_add le_rfl hbias).trans_lt hv
  exact (schurPolynomialKernel_fixed_center_failure_measure_le
    (by omega : d  ≠  0) p (γ/(1-γ)) R S (gaussianSample d m)).trans
      (add_le_add hrandom' hscalar)

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `center_inverse_probability` -/

section

open Filter Matrix MeasureTheory Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.CompressedLiftGram
open GramRankOne OriginalEstimatesProof Quantitative MPInverse
open TwoTraceLeading.FlatTwoPath.CleanNumeric

noncomputable def schurFixedInverseScalarRadius : ℝ :=
  8*nativeInverseTraceVarianceConstant+1

theorem schurFixedInverseScalarRadius_pos : 0 < schurFixedInverseScalarRadius := by
  have hc := nativeInverseTraceVarianceConstant_pos
  unfold schurFixedInverseScalarRadius
  linarith

private theorem fixedInverse_mean_bias_nonneg : 0 ≤ gramInverseMeanBiasConstant := by
  have hm : 0 ≤ gramInverseMeanMarkedScale := by
    unfold gramInverseMeanMarkedScale
    exact mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
      (Nat.cast_nonneg _)
  have hp : 0 ≤ gramInverseMeanPureConstant := by
    unfold gramInverseMeanPureConstant
    exact mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4)
      (pow_nonneg (by norm_num : (0 : ℝ) ≤ 31) _)) (by norm_num)
  unfold gramInverseMeanBiasConstant
  linarith

private theorem schurFixedInverseScalarRadius_square_funds_variance :
    8*nativeInverseTraceVarianceConstant  ≤  schurFixedInverseScalarRadius^2 := by
  have hc:=nativeInverseTraceVarianceConstant_pos
  unfold schurFixedInverseScalarRadius
  nlinarith

private theorem fixedInverse_sqrt_dimension_square {d : ℕ} (hd : 0 < d) :
    ((d : ℝ)^(-1/2 : ℝ))^2=(d : ℝ)⁻¹ := by
  have hdR : (0 : ℝ) < d:=by exact_mod_cast hd
  rw [←Real.rpow_mul_natCast hdR.le,show (-1/2 : ℝ)*(2 : ℕ)=-1 by norm_num,
    Real.rpow_neg hdR.le,Real.rpow_one]

/-- The literal original trace variance pays one eighth of the d^-2
failure budget at a fixed constant times d^-1/2 scalar radius. -/
theorem eventually_schurRandomTraceVariance_inverse_long_cap_ratio_le
    (κ : ℝ) (hκ : 0  ≤  κ) :
    ∀ᶠ d : ℕ in atTop,∀ (m N Dv : ℕ) (γ : ℝ),
      0 < m  →  2*((m : ℝ)/(d : ℝ)^2)=γ  →  1/4  ≤  γ  →  γ  ≤  3/4  → 
      (rawVertexBudget N Dv : ℝ)  ≤  Real.log (d : ℝ)  → 
      schurRandomTraceVariance d m (mpInversePolynomial γ (mpLongInverseCap κ d N))/
        (schurFixedInverseScalarRadius*(d : ℝ)^(-1/2 : ℝ))^2  ≤  1/(8*(d : ℝ)^2) := by
  filter_upwards [eventually_integral_randomTraceCenter_inverse_long_cap_variance_le κ hκ,
    eventually_ge_atTop (1 : ℕ)] with d hvar hd m N Dv γ hm hcal hγ0 hγ1 hbudget
  have hdR : (0 : ℝ) < d:=by exact_mod_cast (by omega : 0 < d)
  have hA:=schurFixedInverseScalarRadius_pos
  have hA2 : 0 < schurFixedInverseScalarRadius^2:=sq_pos_of_pos hA
  have hv : schurRandomTraceVariance d m (mpInversePolynomial γ (mpLongInverseCap κ d N))  ≤ 
      nativeInverseTraceVarianceConstant/(d : ℝ)^3 := by
    simpa only [schurRandomTraceVariance,schurRandomTraceDeviation,schurRandomTraceMean] using
      hvar m N Dv γ hm hcal hγ0 hγ1 hbudget
  have ht2 : (schurFixedInverseScalarRadius*(d : ℝ)^(-1/2 : ℝ))^2=
      schurFixedInverseScalarRadius^2*(d : ℝ)⁻¹ := by
    rw [mul_pow,fixedInverse_sqrt_dimension_square (by omega : 0 < d)]
  have hcoeff : nativeInverseTraceVarianceConstant/schurFixedInverseScalarRadius^2  ≤  (1/8 : ℝ) := by
    apply (div_le_iff₀ hA2).mpr
    nlinarith [schurFixedInverseScalarRadius_square_funds_variance]
  calc
    _  ≤  (nativeInverseTraceVarianceConstant/(d : ℝ)^3)/
        (schurFixedInverseScalarRadius*(d : ℝ)^(-1/2 : ℝ))^2 :=
      div_le_div_of_nonneg_right hv (sq_nonneg _)
    _ = (nativeInverseTraceVarianceConstant/schurFixedInverseScalarRadius^2)/(d : ℝ)^2 := by
      rw [ht2]
      field_simp [hdR.ne',hA.ne']
    _  ≤  (1/8 : ℝ)/(d : ℝ)^2 := div_le_div_of_nonneg_right hcoeff (sq_nonneg _)
    _ = _ := by rw [div_div]

/-- A genuine fixed deterministic-center inverse operator estimate,
with actual beta=gamma/(1-gamma), actual polynomial cap, and total failure
at most one quarter of d^-2. The two scalar and operator radii are paid
by the SAME original random trace and its proved bias and variance. -/
theorem eventually_schurPolynomialKernel_fixed_center_inverse_failure_le
    (ε κ : ℝ) (hκ : 640  ≤  κ) :
    ∀ᶠ d : ℕ in atTop,∀ (m N Dv : ℕ) (γ : ℝ),
      0 < m  →  2*((m : ℝ)/(d : ℝ)^2)=γ  →  1/4  ≤  γ  →  γ  ≤  3/4  → 
      (rawVertexBudget N Dv : ℝ)  ≤  Real.log (d : ℝ)  → 
      gaussianSample d m {v : Fin m → Fin d → ℝ |
        (4*schurRandomCenteredInverseRadius)*(sharpenedTraceOrder ε d : ℝ)^2*
            (d : ℝ)^(-1/2 : ℝ)+
          (schurFixedInverseScalarRadius*(d : ℝ)^(-1/2 : ℝ)+gramInverseMeanBiasConstant/(d : ℝ)) <
        ‖traceFreeDiagonalSchurPolynomialKernel v
            (mpInversePolynomial γ (mpLongInverseCap κ d N))-
          (γ/(1-γ)) • diagonalCoordinateProjector d‖}  ≤ 
        ENNReal.ofReal (1/(4*(d : ℝ)^2)) := by
  have hκ0 : 0  ≤  κ:=by linarith
  filter_upwards [eventually_schurPolynomialKernel_fixed_center_failure_le_actual_variance ε κ hκ,
    eventually_schurRandomTraceVariance_inverse_long_cap_ratio_le κ hκ0,
    eventually_ge_atTop (1 : ℕ)] with d hfailure hvariance hd m N Dv γ hm hcal hγ0 hγ1 hbudget
  have hdR : (0 : ℝ) < d:=by exact_mod_cast (by omega : 0 < d)
  have ht : 0 < schurFixedInverseScalarRadius*(d : ℝ)^(-1/2 : ℝ) :=
    mul_pos schurFixedInverseScalarRadius_pos (Real.rpow_pos_of_pos hdR _)
  have hf:=hfailure m N Dv γ
    (schurFixedInverseScalarRadius*(d : ℝ)^(-1/2 : ℝ)) hm hcal hγ0 hγ1 hbudget ht
  have hv:=hvariance m N Dv γ hm hcal hγ0 hγ1 hbudget
  apply hf.trans
  calc
    _  ≤  ENNReal.ofReal (1/(8*(d : ℝ)^2))+ENNReal.ofReal (1/(8*(d : ℝ)^2)) :=
      add_le_add le_rfl (ENNReal.ofReal_le_ofReal hv)
    _ = ENNReal.ofReal (1/(8*(d : ℝ)^2)+1/(8*(d : ℝ)^2)) :=
      (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    _ = _ := by congr 1;field_simp [hdR.ne']; ring

noncomputable def schurFixedCenteredInverseRadius : ℝ :=
  4*schurRandomCenteredInverseRadius+schurFixedInverseScalarRadius+gramInverseMeanBiasConstant

theorem schurFixedCenteredInverseRadius_pos : 0 < schurFixedCenteredInverseRadius := by
  have hR:=schurRandomCenteredInverseRadius_pos
  have hA:=schurFixedInverseScalarRadius_pos
  have hB : 0 ≤ gramInverseMeanBiasConstant := fixedInverse_mean_bias_nonneg
  unfold schurFixedCenteredInverseRadius
  linarith

/-- Uniform original deterministic-center Schur bound at the same
q²/sqrt(d) scale as the strict random-centered operator estimate. -/
theorem eventually_schurFixedCenteredInverse_failure_le
    (ε κ : ℝ) (hκ : 640  ≤  κ) :
    ∀ᶠ d : ℕ in atTop,∀ (m N Dv : ℕ) (γ : ℝ),
      0 < m  →  2*((m : ℝ)/(d : ℝ)^2)=γ  →  1/4  ≤  γ  →  γ  ≤  3/4  → 
      (rawVertexBudget N Dv : ℝ)  ≤  Real.log (d : ℝ)  → 
      gaussianSample d m {v : Fin m → Fin d → ℝ |
        schurFixedCenteredInverseRadius*(sharpenedTraceOrder ε d : ℝ)^2*(d : ℝ)^(-1/2 : ℝ) <
        ‖traceFreeDiagonalSchurPolynomialKernel v
            (mpInversePolynomial γ (mpLongInverseCap κ d N))-
          (γ/(1-γ)) • diagonalCoordinateProjector d‖}  ≤ 
        ENNReal.ofReal (1/(4*(d : ℝ)^2)) := by
  filter_upwards [eventually_schurPolynomialKernel_fixed_center_inverse_failure_le ε κ hκ,
    eventually_sharpenedTraceOrder ε,eventually_ge_atTop (1 : ℕ)] with
    d hfail hq hd m N Dv γ hm hcal hγ0 hγ1 hbudget
  have hdR : (1 : ℝ)  ≤  d:=by exact_mod_cast hd
  have hdpos : 0 < d:=by omega
  have hs0 : (0 : ℝ)  ≤  (d : ℝ)^(-1/2 : ℝ):=Real.rpow_nonneg (Nat.cast_nonneg d) _
  have hs1 : (d : ℝ)^(-1/2 : ℝ)  ≤  1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hdR (by norm_num)
  have hds : (d : ℝ)⁻¹  ≤  (d : ℝ)^(-1/2 : ℝ) := by
    rw [←fixedInverse_sqrt_dimension_square hdpos]
    simpa only [pow_two,mul_one] using mul_le_mul_of_nonneg_left hs1 hs0
  have hq0 : 0 < sharpenedTraceOrder ε d:=hq.2.1
  have hq1 : (1 : ℝ)  ≤  (sharpenedTraceOrder ε d : ℝ)^2 := by
    have hqr : (1 : ℝ)  ≤  sharpenedTraceOrder ε d := by exact_mod_cast hq0
    nlinarith
  have hA0:=schurFixedInverseScalarRadius_pos.le
  have hB0 : 0 ≤ gramInverseMeanBiasConstant := fixedInverse_mean_bias_nonneg
  have hA : schurFixedInverseScalarRadius*(d : ℝ)^(-1/2 : ℝ)  ≤ 
      schurFixedInverseScalarRadius*(sharpenedTraceOrder ε d : ℝ)^2*(d : ℝ)^(-1/2 : ℝ) := by
    have hh:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq1 hA0) hs0
    simpa only [mul_one] using hh
  have hB : gramInverseMeanBiasConstant/(d : ℝ)  ≤ 
      gramInverseMeanBiasConstant*(sharpenedTraceOrder ε d : ℝ)^2*(d : ℝ)^(-1/2 : ℝ) := by
    calc
      _=gramInverseMeanBiasConstant*(d : ℝ)⁻¹:=div_eq_mul_inv _ _
      _  ≤  gramInverseMeanBiasConstant*(d : ℝ)^(-1/2 : ℝ):=mul_le_mul_of_nonneg_left hds hB0
      _  ≤  _ := by
        have hh:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq1 hB0) hs0
        simpa only [mul_one] using hh
  have hradius :
      (4*schurRandomCenteredInverseRadius)*(sharpenedTraceOrder ε d : ℝ)^2*(d : ℝ)^(-1/2 : ℝ)+
        (schurFixedInverseScalarRadius*(d : ℝ)^(-1/2 : ℝ)+gramInverseMeanBiasConstant/(d : ℝ))  ≤ 
      schurFixedCenteredInverseRadius*(sharpenedTraceOrder ε d : ℝ)^2*(d : ℝ)^(-1/2 : ℝ) := by
    unfold schurFixedCenteredInverseRadius
    nlinarith only [hA,hB]
  apply (measure_mono (show {v : Fin m → Fin d → ℝ |
      schurFixedCenteredInverseRadius*(sharpenedTraceOrder ε d : ℝ)^2*(d : ℝ)^(-1/2 : ℝ) <
        ‖traceFreeDiagonalSchurPolynomialKernel v
          (mpInversePolynomial γ (mpLongInverseCap κ d N))-
            (γ/(1-γ)) • diagonalCoordinateProjector d‖} ⊆
    {v : Fin m → Fin d → ℝ |
      (4*schurRandomCenteredInverseRadius)*(sharpenedTraceOrder ε d : ℝ)^2*(d : ℝ)^(-1/2 : ℝ)+
        (schurFixedInverseScalarRadius*(d : ℝ)^(-1/2 : ℝ)+gramInverseMeanBiasConstant/(d : ℝ)) <
        ‖traceFreeDiagonalSchurPolynomialKernel v
          (mpInversePolynomial γ (mpLongInverseCap κ d N))-
            (γ/(1-γ)) • diagonalCoordinateProjector d‖} from ?_)).trans
      (hfail m N Dv γ hm hcal hγ0 hγ1 hbudget)
  intro v hv
  exact hradius.trans_lt hv

end EllipsoidFitting.Graph.CompressedLiftGram

end
