import graph.offdiag.schur.fixed
import graph.vertical.offdiag.actual_witness

open Filter Topology Matrix MeasureTheory Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.CompressedLiftGram
open GramRankOne OriginalEstimatesProof Quantitative MPInverse
open TwoTraceLeading.FlatTwoPath.CleanNumeric

/-- Actual mean at the polynomial cutoff T-2 used by the raw vertical
witness. The two removed padding levels are retained literally. -/
theorem eventually_integral_schurRandomTraceCenter_inverse_padded_bias_le
    (κ : ℝ) (hκ : 640  ≤  κ) :
    ∀ᶠ d : ℕ in atTop,∀ (m N Dv : ℕ) (γ : ℝ),
      0 < m  →  2*((m : ℝ)/(d : ℝ)^2)=γ  →  1/4  ≤  γ  →  γ  ≤  3/4  → 
      (rawVertexBudget N Dv : ℝ)  ≤  Real.log (d : ℝ)  → 
      |(∫v : Fin m → Fin d → ℝ,
        schurRandomTraceCenter v (mpInversePolynomial γ (mpLongInverseCap κ d N-2))
          ∂gaussianSample d m)-γ/(1-γ)|  ≤ 
        (gramInverseMeanBiasConstant+6)/(d : ℝ) := by
  let K : ℝ := 2*κ+7
  let Z : ℝ := max 1 gramInverseMeanMarkedScale
  have hZ1 : 1  ≤  Z := le_max_left _ _
  have hZ0 : 0  ≤  Z := zero_le_one.trans hZ1
  have hscale : gramInverseMeanMarkedScale  ≤  Z := le_max_right _ _
  have hratio := eventually_log_degree_polynomial_ratio_le_half K Z 112 hZ0
  have hlog : ∀ᶠ d : ℕ in atTop,1  ≤  Real.log (d : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [hratio,hlog,eventually_mp_inverse_tail_at_long_cap κ hκ,
    eventually_ge_atTop (2000 : ℕ)] with
    d hratio hlog htail hd m N Dv γ hm hcal hγ0 hγ1 hbudget
  let T := mpLongInverseCap κ d N
  let L := T-2
  let D := 2*(mpInversePolynomial γ L).natDegree+3
  have hdpos : 0 < d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hdpos
  have hdR1 : (1 : ℝ)  ≤  d := by exact_mod_cast (by omega : 1  ≤  d)
  have hκ0 : 0  ≤  κ := by linarith only [hκ]
  have hcapT : (T : ℝ)  ≤  (κ+2)*Real.log (d : ℝ) :=
    mpLongInverseCap_le_log_multiple_of_budget hκ0 hlog hbudget
  have hLT : L  ≤  T := Nat.sub_le _ _
  have hcap : (L : ℝ)  ≤  (κ+2)*Real.log (d : ℝ) :=
    (show (L : ℝ)  ≤  T by exact_mod_cast hLT).trans hcapT
  have hdegree := mpInversePolynomial_natDegree_le γ L
  have hDlog : (D : ℝ)  ≤  K*Real.log (d : ℝ) := by
    have hdegreeR : ((mpInversePolynomial γ L).natDegree : ℝ)  ≤  L := by
      exact_mod_cast hdegree
    dsimp only [D,K]
    push_cast
    nlinarith only [hdegreeR,hcap,hlog]
  have hratioD := hratio D hDlog
  have hZpow : Z  ≤  Z^112 := by
    simpa only [pow_one] using pow_le_pow_right₀ hZ1 (show 1  ≤  112 by decide)
  have hDpow : (D : ℝ)^112  ≤  ((D : ℝ)+1)^112 :=
    pow_le_pow_left₀ (Nat.cast_nonneg D) (by linarith) 112
  have hnum : gramInverseMeanMarkedScale*(D : ℝ)^112  ≤ 
      (Z*((D : ℝ)+1))^112 := by
    rw [mul_pow]
    exact mul_le_mul (hscale.trans hZpow) hDpow
      (pow_nonneg (Nat.cast_nonneg D) _) (pow_nonneg hZ0 _)
  have hsmall : gramInverseMeanMarkedScale*(D : ℝ)^112/(d : ℝ)  ≤  1/2 :=
    (div_le_div_of_nonneg_right hnum hdR.le).trans hratioD
  have hfull := integral_schurRandomTraceCenter_inverse_bias_le
    hd hm hcal hγ0 hγ1 L hsmall
  have hT : 2  ≤  T := by
    have hc : κ*Real.log (d : ℝ)  ≤  (Nat.ceil (κ*Real.log (d : ℝ)) : ℝ) := Nat.le_ceil _
    have hlarge : (2 : ℝ)  ≤  (Nat.ceil (κ*Real.log (d : ℝ)) : ℝ) := by
      nlinarith only [hc, hκ, hlog]
    have hn : 2  ≤  Nat.ceil (κ*Real.log (d : ℝ)) := by exact_mod_cast hlarge
    dsimp only [T,mpLongInverseCap]
    omega
  have htailT : 200*((T+2 : ℕ) : ℝ)*(15/16 : ℝ)^T  ≤  (d : ℝ)^(-10 : ℝ) := by
    simpa only [T,mpLongInverseCap] using htail N
  have htailL : 200*((L+2 : ℕ) : ℝ)*(15/16 : ℝ)^L  ≤  2*(d : ℝ)^(-10 : ℝ) :=
    (HorizontalMPEvolution.mpInverseTail_sub_two_le T hT).trans
      (mul_le_mul_of_nonneg_left htailT (by norm_num))
  rw [show (-10 : ℝ)=-(10 : ℝ) by norm_num,Real.rpow_neg hdR.le,Real.rpow_ofNat] at htailL
  have hpow : (d : ℝ)  ≤  (d : ℝ)^10 := by
    simpa only [pow_one] using pow_le_pow_right₀ hdR1 (show 1  ≤  10 by decide)
  have ht : 200*((L+2 : ℕ) : ℝ)*(15/16 : ℝ)^L  ≤  2*(d : ℝ)⁻¹ :=
    htailL.trans (mul_le_mul_of_nonneg_left (inv_anti₀ hdR hpow) (by norm_num))
  have htails := (meanBias_geometric_tail_comparison L).trans
    (mul_le_mul_of_nonneg_left ht (by norm_num : (0 : ℝ)  ≤  6))
  have hpure : 2*gramInverseMeanPureConstant/(d : ℝ)^2  ≤ 
      2*gramInverseMeanPureConstant/(d : ℝ) := by
    apply div_le_div_of_nonneg_left (by unfold gramInverseMeanPureConstant;positivity) hdR
    have hh := mul_le_mul_of_nonneg_left hdR1 hdR.le
    simpa only [mul_one,pow_two] using hh
  calc
    _  ≤  _ := hfull
    _  ≤  12*(d : ℝ)⁻¹+(32+4*gramInverseMeanMarkedScale)/(d : ℝ)+
        2*gramInverseMeanPureConstant/(d : ℝ) := by linarith only [htails,hpure]
    _ = _ := by unfold gramInverseMeanBiasConstant;ring

private theorem paddedFixed_sqrt_dimension_square {d : ℕ} (hd : 0 < d) :
    ((d : ℝ)^(-1/2 : ℝ))^2=(d : ℝ)⁻¹ := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  rw [←Real.rpow_mul_natCast hdR.le,show (-1/2 : ℝ)*(2 : ℕ)=-1 by norm_num,
    Real.rpow_neg hdR.le,Real.rpow_one]

/-- Actual variance pays the scalar event uniformly at EVERY lower cap;
in particular this includes the literal padded polynomial cutoff. -/
theorem eventually_schurRandomTraceVariance_inverse_ratio_le_of_cap
    (κ : ℝ) (hκ : 0  ≤  κ) :
    ∀ᶠ d : ℕ in atTop,∀ (m N Dv L : ℕ) (γ : ℝ),
      0 < m  →  2*((m : ℝ)/(d : ℝ)^2)=γ  →  1/4  ≤  γ  →  γ  ≤  3/4  → 
      (rawVertexBudget N Dv : ℝ)  ≤  Real.log (d : ℝ)  → 
      L  ≤  mpLongInverseCap κ d N  → 
      schurRandomTraceVariance d m (mpInversePolynomial γ L)/
        (schurFixedInverseScalarRadius*(d : ℝ)^(-1/2 : ℝ))^2  ≤  1/(8*(d : ℝ)^2) := by
  filter_upwards [eventually_integral_randomTraceCenter_inverse_variance_le_of_cap κ hκ,
    eventually_ge_atTop (1 : ℕ)] with d hvar hd m N Dv L γ hm hcal hγ0 hγ1 hbudget hL
  have hdpos : 0 < d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hdpos
  have hA := schurFixedInverseScalarRadius_pos
  have hA2 : 0 < schurFixedInverseScalarRadius^2 := sq_pos_of_pos hA
  have hv : schurRandomTraceVariance d m (mpInversePolynomial γ L)  ≤ 
      nativeInverseTraceVarianceConstant/(d : ℝ)^3 := by
    simpa only [schurRandomTraceVariance,schurRandomTraceDeviation,schurRandomTraceMean] using
      hvar m N Dv L γ hm hcal hγ0 hγ1 hbudget hL
  have ht2 : (schurFixedInverseScalarRadius*(d : ℝ)^(-1/2 : ℝ))^2=
      schurFixedInverseScalarRadius^2*(d : ℝ)⁻¹ := by
    rw [mul_pow,paddedFixed_sqrt_dimension_square hdpos]
  have hcoeff : nativeInverseTraceVarianceConstant/schurFixedInverseScalarRadius^2  ≤  (1/8 : ℝ) := by
    apply (div_le_iff₀ hA2).mpr
    have hC := nativeInverseTraceVarianceConstant_pos
    unfold schurFixedInverseScalarRadius
    nlinarith
  calc
    _  ≤  (nativeInverseTraceVarianceConstant/(d : ℝ)^3)/
        (schurFixedInverseScalarRadius*(d : ℝ)^(-1/2 : ℝ))^2 :=
      div_le_div_of_nonneg_right hv (sq_nonneg _)
    _ = (nativeInverseTraceVarianceConstant/schurFixedInverseScalarRadius^2)/(d : ℝ)^2 := by
      rw [ht2]
      field_simp [hdR.ne',hA.ne']
    _  ≤  (1/8 : ℝ)/(d : ℝ)^2 := div_le_div_of_nonneg_right hcoeff (sq_nonneg _)
    _ = _ := by rw [div_div]

/-- Fixed beta probability at EXACT inverse degree T-2. All three inputs
are proved for this SAME polynomial: random operator, mean and variance. -/
theorem eventually_schurPolynomialKernel_padded_fixed_center_failure_le
    (ε κ : ℝ) (hκ : 640  ≤  κ) :
    ∀ᶠ d : ℕ in atTop,∀ (m N Dv : ℕ) (γ : ℝ),
      0 < m  →  2*((m : ℝ)/(d : ℝ)^2)=γ  →  1/4  ≤  γ  →  γ  ≤  3/4  → 
      (rawVertexBudget N Dv : ℝ)  ≤  Real.log (d : ℝ)  → 
      gaussianSample d m {v : Fin m → Fin d → ℝ |
        (4*schurRandomCenteredInverseRadius)*(sharpenedTraceOrder ε d : ℝ)^2*
          (d : ℝ)^(-1/2 : ℝ)+
          (schurFixedInverseScalarRadius*(d : ℝ)^(-1/2 : ℝ)+
            (gramInverseMeanBiasConstant+6)/(d : ℝ)) <
        ‖traceFreeDiagonalSchurPolynomialKernel v
            (mpInversePolynomial γ (mpLongInverseCap κ d N-2))-
          (γ/(1-γ)) • diagonalCoordinateProjector d‖}  ≤ 
        ENNReal.ofReal (1/(4*(d : ℝ)^2)) := by
  have hκ0 : 0  ≤  κ := by linarith only [hκ]
  filter_upwards [eventually_schurRandomCenteredInverse_failure_le ε κ hκ0,
    eventually_integral_schurRandomTraceCenter_inverse_padded_bias_le κ hκ,
    eventually_schurRandomTraceVariance_inverse_ratio_le_of_cap κ hκ0,
    eventually_ge_atTop (1 : ℕ)] with
    d hoperator hmean hvariance hd m N Dv γ hm hcal hγ0 hγ1 hbudget
  let L := mpLongInverseCap κ d N-2
  let p := mpInversePolynomial γ L
  let R := (4*schurRandomCenteredInverseRadius)*(sharpenedTraceOrder ε d : ℝ)^2*
    (d : ℝ)^(-1/2 : ℝ)
  let t := schurFixedInverseScalarRadius*(d : ℝ)^(-1/2 : ℝ)
  let S := t+(gramInverseMeanBiasConstant+6)/(d : ℝ)
  have hdpos : 0 < d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hdpos
  have hL : L  ≤  mpLongInverseCap κ d N := Nat.sub_le _ _
  have ht : 0 < t := mul_pos schurFixedInverseScalarRadius_pos (Real.rpow_pos_of_pos hdR _)
  have hR : 0  ≤  R := by
    dsimp only [R]
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) schurRandomCenteredInverseRadius_pos.le) (sq_nonneg _))
      (Real.rpow_nonneg (Nat.cast_nonneg d) _)
  have hrandom : gaussianSample d m {v : Fin m → Fin d → ℝ |
      R < ‖schurRandomCenteredKernel v p‖}  ≤  ENNReal.ofReal (1/(8*(d : ℝ)^2)) := by
    apply (measure_mono (show {v : Fin m → Fin d → ℝ | R < ‖schurRandomCenteredKernel v p‖} ⊆
      {v | ¬QFBound (schurRandomCenteredKernel v p) R} from ?_)).trans
      (hoperator N Dv L hbudget hL m γ hm hcal hγ0 hγ1)
    intro v hv hq
    exact not_lt_of_ge (MiddleTailSourceVariance.norm_le_of_qfBound hq hR) hv
  have hbias : |schurRandomTraceMean d m p-γ/(1-γ)|  ≤ 
      (gramInverseMeanBiasConstant+6)/(d : ℝ) :=
    hmean m N Dv γ hm hcal hγ0 hγ1 hbudget
  have hscalar : gaussianSample d m {v : Fin m → Fin d → ℝ |
      S < |schurRandomTraceCenter v p-γ/(1-γ)|}  ≤ 
      ENNReal.ofReal (schurRandomTraceVariance d m p/t^2) := by
    apply (measure_mono (show {v : Fin m → Fin d → ℝ |
        S < |schurRandomTraceCenter v p-γ/(1-γ)|} ⊆
      {v | t+|schurRandomTraceMean d m p-γ/(1-γ)| <
        |schurRandomTraceCenter v p-γ/(1-γ)|} from ?_)).trans
      (schurRandomTraceCenter_strict_bias_tail_le_variance p (γ/(1-γ)) ht)
    intro v hv
    exact (add_le_add le_rfl hbias).trans_lt hv
  have hfailure := (schurPolynomialKernel_fixed_center_failure_measure_le
    hdpos.ne' p (γ/(1-γ)) R S (gaussianSample d m)).trans
      (add_le_add hrandom hscalar)
  apply hfailure.trans
  calc
    _  ≤  ENNReal.ofReal (1/(8*(d : ℝ)^2))+ENNReal.ofReal (1/(8*(d : ℝ)^2)) :=
      add_le_add le_rfl (ENNReal.ofReal_le_ofReal
        (hvariance m N Dv L γ hm hcal hγ0 hγ1 hbudget hL))
    _ = ENNReal.ofReal (1/(8*(d : ℝ)^2)+1/(8*(d : ℝ)^2)) :=
      (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    _ = _ := by congr 1;field_simp [hdR.ne']; ring

noncomputable def schurPaddedFixedCenteredInverseRadius : ℝ :=
  4*schurRandomCenteredInverseRadius+schurFixedInverseScalarRadius+gramInverseMeanBiasConstant+6

theorem schurPaddedFixedCenteredInverseRadius_pos : 0 < schurPaddedFixedCenteredInverseRadius := by
  have h := schurFixedCenteredInverseRadius_pos
  unfold schurFixedCenteredInverseRadius at h
  unfold schurPaddedFixedCenteredInverseRadius
  linarith

/-- The SAME padded polynomial satisfies the uniform q²/sqrt(d) bound. -/
theorem eventually_schurPaddedFixedCenteredInverse_failure_le
    (ε κ : ℝ) (hκ : 640  ≤  κ) :
    ∀ᶠ d : ℕ in atTop,∀ (m N Dv : ℕ) (γ : ℝ),
      0 < m  →  2*((m : ℝ)/(d : ℝ)^2)=γ  →  1/4  ≤  γ  →  γ  ≤  3/4  → 
      (rawVertexBudget N Dv : ℝ)  ≤  Real.log (d : ℝ)  → 
      gaussianSample d m {v : Fin m → Fin d → ℝ |
        schurPaddedFixedCenteredInverseRadius*(sharpenedTraceOrder ε d : ℝ)^2*
          (d : ℝ)^(-1/2 : ℝ) <
        ‖traceFreeDiagonalSchurPolynomialKernel v
            (mpInversePolynomial γ (mpLongInverseCap κ d N-2))-
          (γ/(1-γ)) • diagonalCoordinateProjector d‖}  ≤ 
        ENNReal.ofReal (1/(4*(d : ℝ)^2)) := by
  filter_upwards [eventually_schurPolynomialKernel_padded_fixed_center_failure_le ε κ hκ,
    eventually_sharpenedTraceOrder ε,eventually_ge_atTop (1 : ℕ)] with
    d hfail hq hd m N Dv γ hm hcal hγ0 hγ1 hbudget
  have hdR : (1 : ℝ)  ≤  d := by exact_mod_cast hd
  have hdpos : 0 < d := by omega
  have hs0 : (0 : ℝ)  ≤  (d : ℝ)^(-1/2 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg d) _
  have hs1 : (d : ℝ)^(-1/2 : ℝ)  ≤  1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hdR (by norm_num)
  have hds : (d : ℝ)⁻¹  ≤  (d : ℝ)^(-1/2 : ℝ) := by
    rw [←paddedFixed_sqrt_dimension_square hdpos]
    simpa only [pow_two,mul_one] using mul_le_mul_of_nonneg_left hs1 hs0
  have hq0 : 0 < sharpenedTraceOrder ε d := hq.2.1
  have hq1 : (1 : ℝ)  ≤  (sharpenedTraceOrder ε d : ℝ)^2 := by
    have hqr : (1 : ℝ)  ≤  sharpenedTraceOrder ε d := by exact_mod_cast hq0
    nlinarith
  have hA0 := schurFixedInverseScalarRadius_pos.le
  have hB0 : 0  ≤  gramInverseMeanBiasConstant+6 := by
    unfold gramInverseMeanBiasConstant gramInverseMeanMarkedScale gramInverseMeanPureConstant
    positivity
  have hA : schurFixedInverseScalarRadius*(d : ℝ)^(-1/2 : ℝ)  ≤ 
      schurFixedInverseScalarRadius*(sharpenedTraceOrder ε d : ℝ)^2*(d : ℝ)^(-1/2 : ℝ) := by
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq1 hA0) hs0
    simpa only [mul_one] using hh
  have hB : (gramInverseMeanBiasConstant+6)/(d : ℝ)  ≤ 
      (gramInverseMeanBiasConstant+6)*(sharpenedTraceOrder ε d : ℝ)^2*(d : ℝ)^(-1/2 : ℝ) := by
    calc
      _=(gramInverseMeanBiasConstant+6)*(d : ℝ)⁻¹ := div_eq_mul_inv _ _
      _  ≤  (gramInverseMeanBiasConstant+6)*(d : ℝ)^(-1/2 : ℝ) :=
        mul_le_mul_of_nonneg_left hds hB0
      _  ≤  _ := by
        have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq1 hB0) hs0
        simpa only [mul_one] using hh
  have hradius :
      (4*schurRandomCenteredInverseRadius)*(sharpenedTraceOrder ε d : ℝ)^2*(d : ℝ)^(-1/2 : ℝ)+
        (schurFixedInverseScalarRadius*(d : ℝ)^(-1/2 : ℝ)+
          (gramInverseMeanBiasConstant+6)/(d : ℝ))  ≤ 
      schurPaddedFixedCenteredInverseRadius*(sharpenedTraceOrder ε d : ℝ)^2*(d : ℝ)^(-1/2 : ℝ) := by
    unfold schurPaddedFixedCenteredInverseRadius
    nlinarith only [hA,hB]
  apply (measure_mono (show {v : Fin m → Fin d → ℝ |
      schurPaddedFixedCenteredInverseRadius*(sharpenedTraceOrder ε d : ℝ)^2*(d : ℝ)^(-1/2 : ℝ) <
        ‖traceFreeDiagonalSchurPolynomialKernel v
          (mpInversePolynomial γ (mpLongInverseCap κ d N-2))-
            (γ/(1-γ)) • diagonalCoordinateProjector d‖} ⊆
    {v : Fin m → Fin d → ℝ |
      (4*schurRandomCenteredInverseRadius)*(sharpenedTraceOrder ε d : ℝ)^2*(d : ℝ)^(-1/2 : ℝ)+
        (schurFixedInverseScalarRadius*(d : ℝ)^(-1/2 : ℝ)+
          (gramInverseMeanBiasConstant+6)/(d : ℝ)) <
        ‖traceFreeDiagonalSchurPolynomialKernel v
          (mpInversePolynomial γ (mpLongInverseCap κ d N-2))-
            (γ/(1-γ)) • diagonalCoordinateProjector d‖} from ?_)).trans
      (hfail m N Dv γ hm hcal hγ0 hγ1 hbudget)
  intro v hv
  exact hradius.trans_lt hv

end EllipsoidFitting.Graph.CompressedLiftGram
