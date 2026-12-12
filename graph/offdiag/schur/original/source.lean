import graph.offdiag.schur.source.coordinate_probability
import graph.offdiag.schur.source.energy_all_prefix_probability
import graph.vertical.root.pair.raw.combination_probability
import graph.offdiag.schur.complete_polynomial_source_transfer
import graph.offdiag.schur.padded_fixed_center_inverse_probability
import graph.offdiag.projected.diagonal_padded_eventual

/-!
# Source

This module collects the following parts, each in its own section:

- `source_scale_budget`
- `source_good_event`
- `source_probability`
-/

/-! ## `source_scale_budget` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SourceSchurBudget
open ProperRecursion OriginalEstimatesProof Quantitative SourceEnergy
open VerticalRootPairGramWick.FreeInterval

/-- The original source base includes Dv=0 without dividing by its size. -/
noncomputable def originalSourceBase (A : ℝ) (Dv : ℕ) : ℝ :=
  A*(27 : ℝ)^Dv*((Dv+1 : ℕ) : ℝ)^2

theorem originalSourceBase_nonneg {A : ℝ} (hA : 0  ≤  A) (Dv : ℕ) :
    0  ≤  originalSourceBase A Dv := by unfold originalSourceBase;positivity

private theorem source83_twentySeven_pow (Dv : ℕ) :
    (27 : ℝ)^Dv=(3 : ℝ)^(3*Dv) := by rw [pow_mul];norm_num

/-- Both the source degree and the quadratic size factor are funded at
the ORIGINAL N,Dv. No inverse cutoff is used as a source budget. -/
theorem originalSourceBase_q_square_le_target (N Dv q : ℕ) {A : ℝ} (hA : 0  ≤  A) :
    originalSourceBase A Dv*(q : ℝ)^2  ≤ 
      coefficientMomentFactor (rawCoefficientBudget N A) (q : ℝ) (rawVertexBudget N Dv) := by
  let B := rawCoefficientBudget N A
  let V := rawVertexBudget N Dv
  have hB1 : 1  ≤  B := by
    have hh : 0  ≤  144*(N+1 : ℝ)*A := by positivity
    dsimp only [B,rawCoefficientBudget]
    linarith
  have hAB : A  ≤  B := by
    dsimp only [B,rawCoefficientBudget]
    nlinarith [(Nat.cast_nonneg N : (0 : ℝ)  ≤  N),
      mul_nonneg (Nat.cast_nonneg N : (0 : ℝ)  ≤  N) hA]
  have h3 : (3 : ℝ)  ≤  3*B := by linarith
  have hVB : 3*Dv+1  ≤  3*V := by dsimp only [V,rawVertexBudget];omega
  have hV : Dv+1  ≤  V := by dsimp only [V,rawVertexBudget];omega
  have hsource : A*(27 : ℝ)^Dv  ≤  (3*B)^(3*V) := by
    rw [source83_twentySeven_pow]
    calc
      _  ≤  (3*B)*(3*B)^(3*Dv) := mul_le_mul (hAB.trans (by linarith))
        (pow_le_pow_left₀ (by norm_num) h3 _) (by positivity) (by linarith)
      _=(3*B)^(3*Dv+1) := by rw [pow_succ];ring
      _  ≤  _ := pow_le_pow_right₀ (by linarith) hVB
  have hquad : ((q : ℝ)*((Dv+1 : ℕ) : ℝ))^2  ≤  ((q : ℝ)*(V : ℝ))^2 :=
    pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hV) (Nat.cast_nonneg q)) 2
  change originalSourceBase A Dv*(q : ℝ)^2  ≤  (3*B)^(3*V)*((q : ℝ)*(V : ℝ))^2
  calc
    _=(A*(27 : ℝ)^Dv)*((q : ℝ)*((Dv+1 : ℕ) : ℝ))^2 := by
      unfold originalSourceBase
      ring
    _  ≤  _ := mul_le_mul hsource hquad (by positivity) (by positivity)

theorem originalSourceBase_q_square_dimension_le_target
    (d N Dv q : ℕ) {A : ℝ} (hA : 0  ≤  A) :
    (q : ℝ)^2*(d : ℝ)^(-1/2 : ℝ)*originalSourceBase A Dv  ≤ 
      rawRootPairOriginalNoise d q N Dv A := by
  have h := mul_le_mul_of_nonneg_left
    (originalSourceBase_q_square_le_target N Dv q hA)
    (Real.rpow_nonneg (Nat.cast_nonneg d) (-1/2 : ℝ))
  calc
    _=(d : ℝ)^(-1/2 : ℝ)*(originalSourceBase A Dv*(q : ℝ)^2) := by ring
    _  ≤  _ := h

theorem originalSourceEnergyRadius_le_sourceBase {A : ℝ} (hA : 0  ≤  A) (Dv : ℕ) :
    SourceEnergy.Probability.originalSourceEnergyRadius A Dv  ≤ 
      FourthScalar.sourceRadiusConstant*originalSourceBase A Dv := by
  have hsize : (Dv : ℝ)^2  ≤  ((Dv+1 : ℕ) : ℝ)^2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg Dv) (by exact_mod_cast (by omega : Dv  ≤  Dv+1)) 2
  have h := mul_le_mul_of_nonneg_left hsize
    (show 0  ≤  FourthScalar.sourceRadiusConstant*A*(27 : ℝ)^Dv by
      unfold FourthScalar.sourceRadiusConstant;positivity)
  simpa only [SourceEnergy.Probability.originalSourceEnergyRadius,originalSourceBase,mul_assoc]
    using h

/-- The source-QF event is also paid at this same original base. -/
theorem horizontalSourceRadius_le_four_sourceBase {A : ℝ} (hA : 0  ≤  A) (Dv : ℕ) :
    4*A*(4 : ℝ)^Dv  ≤  4*originalSourceBase A Dv := by
  have hp : (4 : ℝ)^Dv  ≤  (27 : ℝ)^Dv :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) Dv
  have hs : (1 : ℝ)  ≤  ((Dv+1 : ℕ) : ℝ)^2 := by
    have hh : (1 : ℝ)  ≤  ((Dv+1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1  ≤  Dv+1)
    nlinarith
  have h0 : 0  ≤  A*(27 : ℝ)^Dv := by positivity
  have hscale : A*(27 : ℝ)^Dv ≤ A*(27 : ℝ)^Dv*((Dv+1 : ℕ) : ℝ)^2 := by
    simpa only [mul_one] using (mul_le_mul_of_nonneg_left hs h0)
  calc
    _=4*(A*(4 : ℝ)^Dv) := by ring
    _  ≤  4*(A*(27 : ℝ)^Dv) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hp hA) (by norm_num)
    _  ≤  4*(A*(27 : ℝ)^Dv*((Dv+1 : ℕ) : ℝ)^2) := by
      exact mul_le_mul_of_nonneg_left hscale (by norm_num : (0 : ℝ) ≤ 4)
    _=4*originalSourceBase A Dv := rfl

/-- The diagonal coordinate estimate from current82 fits the original
target directly, with no extra size or cutoff factor. -/
theorem coordinateMomentRadius_le_original_noise
    (d N Dv q : ℕ) {A : ℝ} (hA : 0  ≤  A) :
    SourceCoordinate.Combination.coordinateMomentRadius d q Dv A  ≤ 
      SourceCoordinate.Scalar.sourceRadiusConstant*rawRootPairOriginalNoise d q N Dv A := by
  have h := rawRootPair_source_scale_le_target N Dv q hA
  have hcoef : 0  ≤  SourceCoordinate.Scalar.sourceRadiusConstant :=
    SourceCoordinate.Scalar.sourceRadiusConstant_pos.le
  have hh := mul_le_mul_of_nonneg_left h
    (mul_nonneg hcoef (Real.rpow_nonneg (Nat.cast_nonneg d) (-1/2 : ℝ)))
  calc
    _=SourceCoordinate.Scalar.sourceRadiusConstant*(d : ℝ)^(-1/2 : ℝ)*
        (A*(3 : ℝ)^(3*Dv)*((q : ℝ)*(Dv : ℝ))^2) := by
      unfold SourceCoordinate.Combination.coordinateMomentRadius
      rw [source83_twentySeven_pow]
      push_cast
      ring
    _  ≤  SourceCoordinate.Scalar.sourceRadiusConstant*(d : ℝ)^(-1/2 : ℝ)*
        coefficientMomentFactor (rawCoefficientBudget N A) (q : ℝ) (rawVertexBudget N Dv) := hh
    _=_ := by unfold rawRootPairOriginalNoise;ring

end EllipsoidFitting.Graph.CompressedLiftGram.SourceSchurBudget

end

/-! ## `source_good_event` -/

section

open Matrix Polynomial
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.CompressedLiftGram.SourceSchurBudget
open GramRankOne ProperRecursion OriginalEstimatesProof SourceEnergy NonrootSourceSurrogate
open SourceEnergy.Probability SourceEnergy.Combination VerticalRootPairGramWick.FreeInterval

/-- A scalar estimate for the literal complete Schur radius. The kernel
trace order occurs once, while the source energy has no trace-order factor. -/
theorem complete_polynomial_radius_le_sourceBase
    {d : ℕ} {b K c q2 s δ Rsrc Ru Rk : ℝ}
    (hb : 0  ≤  b) (hK : 0  ≤  K) (_hc : 0  ≤  c) (hq2 : 1  ≤  q2)
    (hs : 0  ≤  s) (hs1 : s  ≤  1) (hδ : 0  ≤  δ)
    (hδs : δ  ≤  s) (hdδ : (d : ℝ)*δ  ≤  s)
    (hRsrc0 : 0  ≤  Rsrc) (hRsrc : Rsrc  ≤  4*b)
    (hRu0 : 0  ≤  Ru) (hRu : Ru  ≤  3*c*b) (hRk : Rk  ≤  K*q2*s) :
    1281*(Rk+2*δ)*(2*Ru+4*(d : ℝ)*Rsrc*δ)+200000*(d : ℝ)*Rsrc*δ  ≤ 
      (1281*(K+2)*(6*c+16)+800000)*q2*s*b := by
  have hqs : s  ≤  q2*s := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hq2 hs
  have hfirst : Rk+2*δ  ≤  (K+2)*q2*s := by nlinarith only [hRk,hδs,hqs]
  have hdeltaR : (d : ℝ)*Rsrc*δ  ≤  4*s*b := by
    calc
      _=Rsrc*((d : ℝ)*δ) := by ring
      _  ≤  (4*b)*s := mul_le_mul hRsrc hdδ (by positivity) (by positivity)
      _=_ := by ring
  have hsb : s*b  ≤  b := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hs1 hb
  have hdeltaR1 : (d : ℝ)*Rsrc*δ  ≤  4*b := hdeltaR.trans (by nlinarith only [hsb])
  have hsecond : 2*Ru+4*(d : ℝ)*Rsrc*δ  ≤  (6*c+16)*b := by
    nlinarith only [hRu,hdeltaR1]
  have hproduct := mul_le_mul hfirst hsecond (by positivity) (by positivity)
  have htail := mul_le_mul_of_nonneg_left hdeltaR (by norm_num : (0 : ℝ)  ≤  200000)
  have hqsb := mul_le_mul_of_nonneg_right hqs hb
  have htailq : 200000*(d : ℝ)*Rsrc*δ ≤ 800000*q2*s*b := by
    nlinarith only [htail,hqsb]
  have hmain : 1281*(Rk+2*δ)*(2*Ru+4*(d : ℝ)*Rsrc*δ) ≤
      1281*(((K+2)*q2*s)*((6*c+16)*b)) := by
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_left hproduct (by norm_num : (0 : ℝ) ≤ 1281)
  calc
    _ ≤ 1281*(((K+2)*q2*s)*((6*c+16)*b))+800000*q2*s*b := add_le_add hmain htailq
    _=_ := by ring

/-- The true inverse-square tail is smaller than the square-root
dimension scale, including the additional dimension in the source transfer. -/
theorem inverse_square_satisfies_source_transfer_scale (d : ℕ) (hd : 1  ≤  d) :
    0  ≤  ((d : ℝ)⁻¹)^2 ∧
      ((d : ℝ)⁻¹)^2  ≤  (d : ℝ)^(-1/2 : ℝ) ∧
      (d : ℝ)*((d : ℝ)⁻¹)^2  ≤  (d : ℝ)^(-1/2 : ℝ) := by
  have hdR : (1 : ℝ)  ≤  d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := zero_lt_one.trans_le hdR
  let s := (d : ℝ)^(-1/2 : ℝ)
  have hs : 0  ≤  s := Real.rpow_nonneg (Nat.cast_nonneg d) _
  have hs1 : s  ≤  1 := Real.rpow_le_one_of_one_le_of_nonpos hdR (by norm_num)
  have hsq : s^2=(d : ℝ)⁻¹ := by
    dsimp only [s]
    rw [←Real.rpow_mul_natCast hdpos.le,
      show (-1/2 : ℝ)*(2 : ℕ)=-1 by norm_num,Real.rpow_neg hdpos.le,Real.rpow_one]
  have hinvs : (d : ℝ)⁻¹  ≤  s := by
    rw [←hsq]
    nlinarith only [mul_nonneg hs (sub_nonneg.mpr hs1)]
  have hinv0 : 0  ≤  (d : ℝ)⁻¹ := inv_nonneg.mpr hdpos.le
  have hinv1 : (d : ℝ)⁻¹  ≤  1 := hinvs.trans hs1
  have hδinv : ((d : ℝ)⁻¹)^2  ≤  (d : ℝ)⁻¹ := by
    nlinarith only [mul_nonneg hinv0 (sub_nonneg.mpr hinv1)]
  have he : (d : ℝ)*((d : ℝ)⁻¹)^2=(d : ℝ)⁻¹ := by
    rw [pow_two,←mul_assoc,mul_inv_cancel₀ hdpos.ne',one_mul]
  exact ⟨sq_nonneg _,hδinv.trans hinvs,he.trans_le hinvs⟩

noncomputable def originalSchurTransferConstant : ℝ :=
  1281*(schurPaddedFixedCenteredInverseRadius+2)*
    (6*FourthScalar.sourceRadiusConstant+16)+800000

theorem originalSchurTransferConstant_pos : 0 < originalSchurTransferConstant := by
  have hK := schurPaddedFixedCenteredInverseRadius_pos
  unfold originalSchurTransferConstant FourthScalar.sourceRadiusConstant
  positivity

/-- The actual complete inverse/polynomial Schur comparison is funded
at the ORIGINAL N,Dv,A graph scale. Its inputs are actual finite norm,
QF and energy events on the same sample and original coefficient H. -/
theorem originalSchurTransfer_qfBound_of_good_events
    (d m N Dv q : ℕ) (hd : 2  ≤  d) (hm : m  ≤  d^2) (hq : 0 < q)
    (H : FramedCombination) {A γ : ℝ} (hA : 0  ≤  A)
    (v : Fin m  →  Fin d  →  ℝ) (hγ0 : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ)))
    (hH2 : ‖H2Covariance.h2Gram v‖  ≤  2)
    (hPI : QFBound (projPerp v (1 : Mat d)) 64)
    (hSource : QFBound (evaluateFramed v H) (4*A*(4 : ℝ)^Dv))
    (p : Polynomial ℝ)
    (hApprox : ‖(offdiagGram v)⁻¹-aeval (offdiagGram v) p‖  ≤  ((d : ℝ)⁻¹)^2)
    (hEnergy : combinationEnergy H p v  ≤  9*(originalSourceEnergyRadius A Dv)^2)
    (hKernel : ‖traceFreeDiagonalSchurPolynomialKernel v p-
      (γ/(1-γ)) • diagonalCoordinateProjector d‖  ≤ 
        schurPaddedFixedCenteredInverseRadius*(q : ℝ)^2*(d : ℝ)^(-1/2 : ℝ)) :
    QFBound
      ((1-γ)⁻¹ • projPerp v (offdiagInverseLiftDiagonal v (evaluateFramed v H))-
        NonrootSourceSurrogate.polynomialSourceSurrogate v γ p (evaluateFramed v H))
      (originalSchurTransferConstant*rawRootPairOriginalNoise d q N Dv A) := by
  let B := originalSourceEnergyRadius A Dv
  let s := (d : ℝ)^(-1/2 : ℝ)
  have hB : 0  ≤  B := originalSourceEnergyRadius_nonneg hA Dv
  have hs : 0  ≤  s := Real.rpow_nonneg (Nat.cast_nonneg d) _
  have hs1 : s  ≤  1 := Real.rpow_le_one_of_one_le_of_nonpos
    (by exact_mod_cast (by omega : 1  ≤  d)) (by norm_num)
  have hsmall := inverse_square_satisfies_source_transfer_scale d (by omega)
  have hδ1 : ((d : ℝ)⁻¹)^2  ≤  1 := hsmall.2.1.trans hs1
  have hPoly : sourceCoordinates v (aeval (offdiagGram v) p) (evaluateFramed v H) ⬝ᵥ
      sourceCoordinates v (aeval (offdiagGram v) p) (evaluateFramed v H)  ≤  (3*B)^2 := by
    change combinationEnergy H p v  ≤  (3*B)^2
    nlinarith only [hEnergy]
  have hfull := scaled_projectedInverse_sub_polynomialSurrogate_qfBound_of_polynomial_events
    hd hm v hγ0 hγ1 hG hH2 hPI hSource (by positivity : 0  ≤  3*B)
      p hApprox hδ1 hPoly hKernel
  apply hfull.mono
  have hc : 0  ≤  FourthScalar.sourceRadiusConstant := by
    unfold FourthScalar.sourceRadiusConstant
    positivity
  have hq2 : (1 : ℝ)  ≤  (q : ℝ)^2 := by
    have hh : (1 : ℝ)  ≤  q := by exact_mod_cast (by omega : 1  ≤  q)
    nlinarith
  have hRu : 3*B  ≤  3*FourthScalar.sourceRadiusConstant*originalSourceBase A Dv := by
    have hh := mul_le_mul_of_nonneg_left (originalSourceEnergyRadius_le_sourceBase hA Dv)
      (by norm_num : (0 : ℝ)  ≤  3)
    simpa only [mul_assoc] using hh
  have hr := complete_polynomial_radius_le_sourceBase
    (originalSourceBase_nonneg hA Dv) schurPaddedFixedCenteredInverseRadius_pos.le hc hq2
    hs hs1 hsmall.1 hsmall.2.1 hsmall.2.2
    (by positivity : 0  ≤  4*A*(4 : ℝ)^Dv) (horizontalSourceRadius_le_four_sourceBase hA Dv)
    (by positivity : 0  ≤  3*B) hRu (le_refl
      (schurPaddedFixedCenteredInverseRadius*(q : ℝ)^2*s))
  calc
    _  ≤  originalSchurTransferConstant*(q : ℝ)^2*s*originalSourceBase A Dv := hr
    _=originalSchurTransferConstant*((q : ℝ)^2*s*originalSourceBase A Dv) := by ring
    _  ≤  _ := mul_le_mul_of_nonneg_left
      (originalSourceBase_q_square_dimension_le_target d N Dv q hA)
      originalSchurTransferConstant_pos.le

end EllipsoidFitting.Graph.CompressedLiftGram.SourceSchurBudget

end

/-! ## `source_probability` -/

section

open Filter Topology Matrix Polynomial MeasureTheory
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.CompressedLiftGram.SourceSchurBudget
open GramRankOne MPInverse ProperRecursion OriginalEstimatesProof Quantitative
open SourceEnergy.Probability SourceEnergy.Combination VerticalRootPairGramWick.FreeInterval

/-- The actual inverse error at the literal T-2 is eventually at most
d^-2. The tail estimate is taken at the genuine T, with no enlarged cap. -/
theorem eventually_inverse_sub_two_norm_le_inverse_square
    (κ : ℝ) (hκ : 1280  ≤  κ) :
    ∀ᶠ d : ℕ in atTop,∀ (m N : ℕ) (γ : ℝ) (v : Fin m  →  Fin d  →  ℝ),
      1/4  ≤  γ  →  γ  ≤  3/4  → 
      QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
        (2*Real.sqrt γ*(1001/1000 : ℝ))  → 
      ‖(offdiagGram v)⁻¹-aeval (offdiagGram v)
        (mpInversePolynomial γ (mpLongInverseCap κ d N-2))‖  ≤  ((d : ℝ)⁻¹)^2 := by
  have hlog : ∀ᶠ d : ℕ in atTop,1  ≤  Real.log (d : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [eventually_mp_inverse_tail_le_dimension_twentieth κ hκ,
    hlog,eventually_ge_atTop (2 : ℕ)] with d htail hlog hd m N γ v hγ0 hγ1 hG
  let T := mpLongInverseCap κ d N
  have hcap : κ*Real.log (d : ℝ)  ≤  (T : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right N (Nat.ceil (κ*Real.log (d : ℝ))))
  have hT : 2  ≤  T := by
    have hκ0 : 0  ≤  κ := by linarith only [hκ]
    have hh := mul_le_mul_of_nonneg_left hlog hκ0
    have hhT : (2 : ℝ)  ≤  T := by
      simp only [mul_one] at hh
      linarith only [hh,hcap,hκ]
    exact_mod_cast hhT
  have htailT := htail T hcap
  have htailL : 200*((T-2+2 : ℕ) : ℝ)*(15/16 : ℝ)^(T-2)  ≤  2/(d : ℝ)^20 :=
    (HorizontalMPEvolution.mpInverseTail_sub_two_le T hT).trans (by
      simpa only [mul_one_div] using
        mul_le_mul_of_nonneg_left htailT (by norm_num : (0 : ℝ)  ≤  2))
  have hdR : (2 : ℝ)  ≤  d := by exact_mod_cast hd
  have hd1 : (1 : ℝ)  ≤  d := by linarith
  have hdpos : (0 : ℝ) < d := by linarith
  have hpow : 2*(d : ℝ)^2  ≤  (d : ℝ)^20 := by
    calc
      _  ≤  (d : ℝ)^3 := by
        have hh := mul_le_mul_of_nonneg_right hdR (sq_nonneg (d : ℝ))
        nlinarith only [hh]
      _  ≤  _ := pow_le_pow_right₀ hd1 (by decide : 3  ≤  20)
  have hsmall : 2/(d : ℝ)^20  ≤  ((d : ℝ)⁻¹)^2 := by
    have hh : 2/(d : ℝ)^20  ≤  1/(d : ℝ)^2 := by
      apply (div_le_div_iff₀ (pow_pos hdpos _) (pow_pos hdpos 2)).mpr
      simpa only [one_mul] using hpow
    simpa only [inv_pow,one_div] using hh
  rw [norm_sub_rev]
  exact ((mpInversePolynomial_matrix_error hγ0 hγ1 hG (T-2)).2.trans htailL).trans hsmall

end EllipsoidFitting.Graph.CompressedLiftGram.SourceSchurBudget

end
