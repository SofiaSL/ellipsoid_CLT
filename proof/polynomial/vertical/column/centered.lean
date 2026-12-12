import proof.polynomial.vertical.column.response
import proof.polynomial.vertical.column.source_difference
import graph.polynomial.vertical.column_influence
import proof.polynomial.vertical.column.pin_modes

/-!
# Centered

This module collects the following parts, each in its own section:

- `switch`: Switching between the deleted and full inverse on the same measured source
- `energy_cap`: Uniform control of the measured energy in each deleted environment
- `centered`: Centered physical pin error for the actual inverse measured source
-/

/-! ## `switch` -/

section

/-! # Switching between the deleted and full inverse on the same measured source -/

open Filter Topology Matrix MeasureTheory
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof PhysicalColumnLeverage CompressedLiftGram
  CompressedLiftGram.PolynomialDiagonal MPInverse

private theorem pin_restore_gram {d m : ℕ} (G B : Mat m) (E : Matrix (Fin m) (Fin d) ℝ)
    (hG : IsUnit G.det) (hB : IsUnit B.det) (hS : B.IsSymm)
    (hup : G=B+(2:ℝ) • (E*Eᵀ)) (h b : Fin m → ℝ) :
    |h ⬝ᵥ (G⁻¹ *ᵥ b)-h ⬝ᵥ (B⁻¹ *ᵥ b)| ≤
      2*euclidean (Eᵀ *ᵥ (B⁻¹ *ᵥ h))*euclidean (Eᵀ *ᵥ (G⁻¹ *ᵥ b)) := by
  let y := G⁻¹ *ᵥ b
  have hGy : G *ᵥ y=b := by rw [show y=G⁻¹ *ᵥ b by rfl,mulVec_mulVec,mul_nonsing_inv _ hG,one_mulVec]
  have he : B⁻¹ *ᵥ b=y+(2:ℝ) • (B⁻¹ *ᵥ (E *ᵥ (Eᵀ *ᵥ y))) := by
    nth_rw 1 [←hGy]
    rw [hup,add_mulVec,smul_mulVec,←mulVec_mulVec,mulVec_add,mulVec_smul,mulVec_mulVec,nonsing_inv_mul _ hB,one_mulVec]
  have hswap (z : Fin m → ℝ) : h ⬝ᵥ (B⁻¹ *ᵥ z)=z ⬝ᵥ (B⁻¹ *ᵥ h) := by
    simpa only [transpose_nonsing_inv,hS.eq] using dotProduct_transpose_mulVec B⁻¹ h z
  change |h ⬝ᵥ y-h ⬝ᵥ (B⁻¹ *ᵥ b)|≤_
  rw [he,dotProduct_add,dotProduct_smul,smul_eq_mul,hswap,dotProduct_comm (E *ᵥ _) (B⁻¹ *ᵥ h),
    ←dotProduct_transpose_mulVec E (Eᵀ *ᵥ y) (B⁻¹ *ᵥ h),sub_add_cancel_left,abs_neg,abs_mul,abs_of_nonneg (by norm_num : 0≤(2:ℝ))]
  have hle := abs_dot_euclidean (Eᵀ *ᵥ y) (Eᵀ *ᵥ (B⁻¹ *ᵥ h))
  nlinarith only [hle]

def FullProjectionRowBound (M : ℕ → ℕ) (H : ℕ → FramedCombination) :=
  GaussianSampleGood (fun d (v : Fin (M d) → Fin d → ℝ) => ∀i,
    euclidean ((erasedCross v i)ᵀ *ᵥ ((offdiagGram v)⁻¹ *ᵥ constraintMap v (evaluateFramed v (H d))))≤(d:ℝ)^(71/200:ℝ))

theorem actual_inverse_pin_switch {M : ℕ → ℕ} (H : ℕ → FramedCombination)
    (ha : AdmissibleFamily 0 1 M (fun d => aspect d (M d))) (hdel : DeletedColumnWindow M)
    (hrow : FullProjectionRowBound M H) :
    GaussianSampleGood (fun d (v : Fin (M d) → Fin d → ℝ) => ∀i,
      let Z := erasePhysicalPair v i i
      let b := constraintMap v (evaluateFramed v (H d))
      let h := centeredColumnSquare d (fun r => v r i)
      |h ⬝ᵥ ((offdiagGram v)⁻¹ *ᵥ b)-h ⬝ᵥ deletedConditionalWeight (H d) Z i (fun r => v r i)|≤4*(d:ℝ)^(-(1/50):ℝ)) := by
  have hw : GaussianSampleGood (fun d (v : Fin (M d) → Fin d → ℝ) => feedbackWindow (aspect d (M d)) v) := by
    apply feedback_good_of_rate (feedback_rate_square 4)
    filter_upwards [ha.aspect_range,eventually_offdiagGram_window_failure_le] with d hg hh
    exact hh _ _ (by unfold aspect;ring) hg.1 hg.2
  apply (((cubic_cross_good ha hdel).and hrow).and (hw.and hdel)).mono
  filter_upwards [ha.aspect_range,eventually_ge_atTop (1:ℕ)] with d hg hd v hv i
  let Z := erasePhysicalPair v i i
  let b := constraintMap v (evaluateFramed v (H d))
  let h := centeredColumnSquare d (fun r => v r i)
  have hx : (0:ℝ)< d := Nat.cast_pos.mpr hd
  have hr : restoreColumn Z i (fun r => v r i)=v := by
    ext r j;by_cases hj : j=i <;> simp [restoreColumn,Z,erasePhysicalPair,hj]
  have hu : deletedConditionalWeight (H d) Z i (fun r => v r i)=(offdiagGram Z)⁻¹ *ᵥ b := by
    simp only [deletedConditionalWeight,restoredMeasurement,hr,b]
  change |h ⬝ᵥ ((offdiagGram v)⁻¹ *ᵥ b)-h ⬝ᵥ deletedConditionalWeight (H d) Z i (fun r => v r i)|≤_
  rw [hu]
  apply (pin_restore_gram _ _ _ (isUnit_det_of_mp_window hg.1 hg.2 hv.2.1)
    (hv.2.2 i).1 (offdiagGram_isSymm Z) (offdiagGram_eq_singleColumn_update v i) h b).trans
  have hh := mul_le_mul (hv.1.1 i) (hv.1.2 i) (euclidean_nonneg _)
    (by dsimp [columnCubicCut];positivity)
  have hrpow : (d:ℝ)^(-(3/8):ℝ)*(d:ℝ)^(71/200:ℝ)=(d:ℝ)^(-(1/50):ℝ) := by rw [←Real.rpow_add hx];norm_num
  change euclidean ((erasedCross v i)ᵀ *ᵥ ((offdiagGram Z)⁻¹ *ᵥ h))*euclidean ((erasedCross v i)ᵀ *ᵥ ((offdiagGram v)⁻¹ *ᵥ b))≤2*(d:ℝ)^(-(3/8):ℝ)*(d:ℝ)^(71/200:ℝ) at hh
  change 2*euclidean ((erasedCross v i)ᵀ *ᵥ ((offdiagGram Z)⁻¹ *ᵥ h))*euclidean ((erasedCross v i)ᵀ *ᵥ ((offdiagGram v)⁻¹ *ᵥ b))≤_
  nlinarith only [hh,hrpow]

end EllipsoidFitting.Quantitative.polynomialWitness

end

/-! ## `energy_cap` -/

section

/-! # Uniform control of the measured energy in each deleted environment -/

open MeasureTheory Filter Topology Matrix
open scoped BigOperators Classical NNReal Matrix.Norms.L2Operator
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph PhysicalColumnLeverage ProperRecursion OriginalEstimatesProof
  DoubleHitMoments HorizontalSpaceSupport GaussianPolynomialEnergy VerticalLongNormalOccupied VerticalLongFiniteCoefficients
  CompressedLiftGram CompressedLiftGram.PolynomialDiagonal RemainingScaffold.VerticalLong.SingleHitDefect
  RemainingScaffold.InitialUsedColumn
local notation "K" => polynomialDegree

theorem horizontal_total_column_cost {M : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 M (fun d => aspect d (M d))) (hc : ∀ᶠ d in atTop,c d 1=0)
    (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (M d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1) :
    GaussianSampleGood (fun d (v : Fin (M d) → Fin d → ℝ) =>
      ∑i,columnCost (horizontalSource c d) v i≤(d:ℝ)*(K d:ℝ)^14) := by
  let C := 45*(polynomialSizeCutoff+1)+10
  let A := (C:ℝ)^2*8192*(4*C)^3*15^2*5^2
  have hl := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<2)).comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp polynomialDegree.tendsto_degree)).const_mul A
  simp only [Function.comp_def,Real.rpow_neg (Nat.cast_nonneg _),Real.rpow_ofNat,mul_zero] at hl
  apply feedback_good_of_rate (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hl)
  filter_upwards [ha.aspect_range,feedback_dimensions ha,hc,hv,polynomialDegree.tendsto_degree.eventually_ge_atTop 1,
    eventually_ge_atTop (1:ℕ)] with d hg hm h1 hvar hk hd
  let γ := aspect d (M d)
  let D := 12*K d+2
  let S := polynomialWitness.size d
  let V := 3*(D*S)+1
  let f := retained (c d) (K d) D S
  let H := horizontalSource c d
  let μ := gaussianSample d (M d)
  let k : ℝ := K d
  have hd0 : (0:ℝ)< d := Nat.cast_pos.mpr hd
  have hk0 : 0< k := Nat.cast_pos.mpr hk
  have hcal : (M d:ℝ)/(d:ℝ)^2≤γ/2 := by dsimp only [γ,aspect];apply le_of_eq;ring
  obtain ⟨hD,_,hV,hW,_,_⟩ := coordinate_witness_dimensions hk (Nat.zero_le (K d))
  change (D:ℝ)+1≤15*k at hD
  change (V:ℝ)+1≤ C*k^2 at hV
  simp only [Nat.cast_zero] at hW
  change (V:ℝ)+0+2≤ C*k^2 at hW
  have hC : 0≤ C := nonneg_of_mul_nonneg_left ((by positivity : 0≤(V:ℝ)+1).trans hV) (pow_pos hk0 2)
  have hH : H∈horizontalSpace := properHorizontalPolynomial_mem_horizontalSpace _ _ _ (retained_support_proper _ _ _ _ h1)
  rw [retained_leadingVariance_eq _ _ _ _ h1] at hvar
  have hE := measured_input_gradient_energy (D:=D) hd hm.2.1 (le_trans (by norm_num) hg.1) (hg.2.trans (by norm_num))
    hcal f (retained_support_proper _ _ _ _ h1) (retained_support_cost _ _ _ _) hvar (activationCoefficients (K d)) (activationCoefficients_abs_le _)
    none (T:=0) (by decide)
  change fieldEnergy (gradientFamily (measuredInputRow (d:=d) (m:=M d) (sourceMap H none)))≤_ at hE
  rw [sourceMap_none] at hE
  simp only [Nat.cast_zero] at hE
  have hh : (∫v,∑i,columnCost H v i ∂μ)≤ A*d*k^12 := by
    rw [total_column_cost hd H (fun τ hτ => InitialRootedWick.horizontal_source_regularColumns (horizontalSpace_support hH τ hτ))]
    apply (mul_le_mul_of_nonneg_left hE (inv_nonneg.mpr hd0.le)).trans
    change (d:ℝ)⁻¹*((V+1:ℝ)^2*(8192*(d:ℝ)^2*(4*(V+0+2:ℝ))^3*(D+1:ℝ)^2*5^2))≤ A*d*k^12
    calc
      _ ≤ (d:ℝ)⁻¹*((C*k^2)^2*(8192*(d:ℝ)^2*(4*(C*k^2))^3*(15*k)^2*5^2)) := by gcongr
      _ = _ := by dsimp only [A];field_simp
  let R := (d:ℝ)*k^14
  have hR : 0< R := mul_pos hd0 (pow_pos hk0 _)
  apply (((total_column_cost_integrable (m:=M d) H).div_const R).measure_le_integral
    (Filter.Eventually.of_forall fun v => div_nonneg (Finset.sum_nonneg fun i _ => column_cost_nonneg H v i) hR.le)
    (fun v h => (one_le_div hR).mpr (le_of_not_ge h))).trans
  rw [integral_div]
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_div_of_nonneg_right hh hR.le).trans_eq
  change (A*d*k^12)/((d:ℝ)*k^14)=A*(k^2)⁻¹
  field_simp

theorem horizontal_conditional_energy_good {M : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 M (fun d => aspect d (M d))) (hc : ∀ᶠ d in atTop,c d 1=0)
    (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (M d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1) :
    GaussianSampleGood (fun d (v : Fin (M d) → Fin d → ℝ) => ∀i,
      let Z := erasePhysicalPair v i i
      let H := horizontalSource c d
      ∀A : Mat (M d),(∫x,∑r,(A *ᵥ restoredMeasurement H Z i x) r^2 ∂GaussianLinearHilbertMoment.iidGaussian (Fin (M d)) (d:ℝ≥0)⁻¹)
        ≤10*‖A‖^2*((d:ℝ)*(K d:ℝ)^14)) := by
  apply ((horizontal_total_column_cost c ha hc hv).and (feedback_source_gates c ha hc hv)).mono
  filter_upwards [ha.aspect_range,polynomialDegree.tendsto_degree.eventually_ge_atTop 1] with d hg hk v ev i
  dsimp only
  intro A
  let H := horizontalSource c d
  let X := evaluateFramed v H
  let b := constraintMap v X
  have hx : offdiagProjection d X=X := by
    apply offdiagProjection_eq_self_of_diag_zero;intro j
    simp only [X,evaluateFramed,Finsupp.linearCombination_apply,Finsupp.sum,Matrix.sum_apply,Matrix.smul_apply,
      FramedShape.matrix_diag_eq_zero,smul_zero,Finset.sum_const_zero]
  have hE : (∑r,b r^2)≤4*((d:ℝ)*(K d:ℝ)^4) := by
    have hh := (constraintMap_energy_le_frob_of_mp_window v hg.1 hg.2 ev.2.1 X hx).trans
      (mul_le_mul_of_nonneg_left ev.2.2.2.2 (by norm_num : (0:ℝ)≤4))
    simpa only [dotProduct,←sq,b,X,H] using hh
  have hcost : columnCost H v i≤(d:ℝ)*(K d:ℝ)^14 :=
    (Finset.single_le_sum (fun j _ => column_cost_nonneg H v j) (Finset.mem_univ i)).trans ev.1
  have hle := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (show (1:ℝ)≤(K d:ℝ) by exact_mod_cast hk) (by decide : 4≤14)) (Nat.cast_nonneg d (α:=ℝ))
  apply (erased_conditional_energy_le H v i A).trans
  change 2*‖A‖^2*(columnCost H v i+∑r,b r^2)≤_
  have hsum : columnCost H v i+(∑r,b r^2)≤5*((d:ℝ)*(K d:ℝ)^14) := by linarith only [hcost,hE,hle]
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring)

end EllipsoidFitting.Quantitative.polynomialWitness

end

/-! ## `centered` -/

section

/-! # Centered physical pin error for the actual inverse measured source -/

open Filter Topology MeasureTheory Matrix Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof PhysicalColumnLeverage
  CompressedLiftGram CompressedLiftGram.PolynomialDiagonal MPInverse RadialGaussianStein VerticalLongFiniteCoefficients
local notation "K" => polynomialDegree

private theorem conditional_pin_rate :
    ∀ᶠ d : ℕ in atTop,(d:ℝ)^(-(7/10):ℝ)*(1000*(Real.sqrt d*(K d:ℝ)^7))≤(d:ℝ)^(-(1/8):ℝ) := by
  have hlim := (polynomialDegree.pow_div_dimension 7 (t:=3/40) (by norm_num)).trans_tendsto
    (quadraticDegree.slack_tendsto polynomialDegree.tendsto_degree)
  filter_upwards [hlim.eventually_le_const (by norm_num : (0:ℝ)<1/1000),eventually_ge_atTop (1:ℕ)] with d h hd
  have hx : (0:ℝ)< d := Nat.cast_pos.mpr hd
  have he : (d:ℝ)^(-(7/10):ℝ)*Real.sqrt d*(d:ℝ)^(1/8:ℝ)=((d:ℝ)^(3/40:ℝ))⁻¹ := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_add hx,←Real.rpow_add hx,←Real.rpow_neg hx.le];norm_num
  rw [show (d:ℝ)^(-(1/8):ℝ)=1/((d:ℝ)^(1/8:ℝ)) by rw [Real.rpow_neg hx.le,one_div ((d:ℝ)^(1/8:ℝ))],le_div_iff₀ (Real.rpow_pos_of_pos hx _)]
  change (K d:ℝ)^7/(d:ℝ)^(3/40:ℝ)≤1/1000 at h
  rw [div_eq_mul_inv] at h
  nlinarith only [h,congrArg (fun a : ℝ => a*(K d:ℝ)^7) he]

theorem horizontal_deleted_pin_fluctuation_good {M : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 M (fun d => aspect d (M d))) (hdel : DeletedColumnWindow M)
    (hc : ∀ᶠ d in atTop,c d 1=0) (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (M d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1) :
    GaussianSampleGood (fun d (v : Fin (M d) → Fin d → ℝ) => ∀i,
      let Z := erasePhysicalPair v i i
      |deletedConditionalPinFluctuation (horizontalSource c d) Z i (fun r => v r i)|≤(d:ℝ)^(-(1/8):ℝ)) := by
  apply (((horizontal_deleted_conditional_pin_good c hc).and (horizontal_conditional_energy_good c ha hc hv)).and hdel).mono
  filter_upwards [conditional_pin_rate,eventually_ge_atTop (1:ℕ),polynomialDegree.tendsto_degree.eventually_ge_atTop 1] with d hrate hd hk v h i
  let Z := erasePhysicalPair v i i
  let A := (offdiagGram Z)⁻¹
  let H := horizontalSource c d
  have hn : ‖A‖≤200 := (h.2 i).2.1
  have hE : deletedConditionalEnergy H Z i≤400000*((d:ℝ)*(K d:ℝ)^14) := by
    apply (h.1.2 i A).trans
    have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg A) hn 2) (by positivity : 0≤(d:ℝ)*(K d:ℝ)^14)
    linarith only [hh]
  have he : Real.sqrt (1+deletedConditionalEnergy H Z i)≤1000*(Real.sqrt d*(K d:ℝ)^7) := by
    apply (Real.sqrt_le_iff).mpr ⟨by positivity,?_⟩
    have h1 : 1≤(d:ℝ)*(K d:ℝ)^14 := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hd) (one_le_pow₀ (by exact_mod_cast hk))
    have hpoly : (1000*(Real.sqrt d*(K d:ℝ)^7))^2=1000000*((d:ℝ)*(K d:ℝ)^14) := by
      simp only [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),←pow_mul];ring
    rw [hpoly]
    linarith only [hE,h1]
  exact (h.1.1 i).trans ((mul_le_mul_of_nonneg_left he (by positivity)).trans hrate)

theorem horizontal_inverse_pin_minus_mean_good {M : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 M (fun d => aspect d (M d))) (hdel : DeletedColumnWindow M)
    (hc : ∀ᶠ d in atTop,c d 1=0) (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (M d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1) (hrow : FullProjectionRowBound M (horizontalSource c)) :
    GaussianSampleGood (fun d (v : Fin (M d) → Fin d → ℝ) => ∀i,
      let H := horizontalSource c d
      let Z := erasePhysicalPair v i i
      let b := constraintMap v (evaluateFramed v H)
      let h := centeredColumnSquare d (fun r => v r i)
      |h ⬝ᵥ ((offdiagGram v)⁻¹ *ᵥ b)-deletedConditionalPinMean H Z i|≤5*(d:ℝ)^(-(1/50):ℝ)) := by
  apply ((actual_inverse_pin_switch _ ha hdel hrow).and (horizontal_deleted_pin_fluctuation_good c ha hdel hc hv)).mono
  filter_upwards [eventually_ge_atTop (1:ℕ)] with d hd v ev i
  have he := ev.1 i
  have hs := ev.2 i
  dsimp only at he hs ⊢
  unfold deletedConditionalPinFluctuation at hs
  have hpow : (d:ℝ)^(-(1/8):ℝ)≤(d:ℝ)^(-(1/50):ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd) (by norm_num)
  apply (abs_sub_le _ (centeredColumnSquare d (fun r => v r i) ⬝ᵥ deletedConditionalWeight (horizontalSource c d) (erasePhysicalPair v i i) i (fun r => v r i)) _).trans
  linarith only [he,hs,hpow]

theorem horizontal_polynomial_pin_minus_mean_good {M : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 M (fun d => aspect d (M d))) (hdel : DeletedColumnWindow M)
    (hc : ∀ᶠ d in atTop,c d 1=0) (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (M d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1) (hrow : FullProjectionRowBound M (horizontalSource c)) :
    GaussianSampleGood (fun d (v : Fin (M d) → Fin d → ℝ) => ∀i,
      let H := horizontalSource c d
      let Z := erasePhysicalPair v i i
      let b := constraintMap v (evaluateFramed v H)
      let p := verticalDiagonalPolynomial (d:=d) (aspect d (M d))
      let h := centeredColumnSquare d (fun r => v r i)
      |h ⬝ᵥ (aeval (offdiagGram v) p *ᵥ b)-deletedConditionalPinMean H Z i|≤6*(d:ℝ)^(-(1/50):ℝ)) := by
  apply ((horizontal_inverse_pin_minus_mean_good c ha hdel hc hv hrow).and ((feedback_source_gates c ha hc hv).and (tight_radius_good ha))).mono
  filter_upwards [ha.aspect_range,feedback_dimensions ha,eventually_ge_atTop (1:ℕ),polynomialDegree.tendsto_degree.eventually_ge_atTop 1,
    SourceSchurBudget.eventually_inverse_sub_two_norm_le_inverse_square 1280 (by norm_num),conditional_pin_rate] with d hg hm hd hk hp hrate v ev i
  let H := horizontalSource c d
  let Z := erasePhysicalPair v i i
  let X := evaluateFramed v H
  let b := constraintMap v X
  let G := offdiagGram v
  let h := centeredColumnSquare d (fun r => v r i)
  let P := aeval G (verticalDiagonalPolynomial (d:=d) (aspect d (M d)))
  have hx : offdiagProjection d X=X := by
    apply offdiagProjection_eq_self_of_diag_zero;intro j
    simp only [X,evaluateFramed,Finsupp.linearCombination_apply,Finsupp.sum,Matrix.sum_apply,Matrix.smul_apply,
      FramedShape.matrix_diag_eq_zero,smul_zero,Finset.sum_const_zero]
  have hP : ‖P-G⁻¹‖≤((d:ℝ)⁻¹)^2 := by
    rw [norm_sub_rev]
    simpa only [P,G,verticalDiagonalPolynomial,mpLongInverseCap,Nat.zero_max] using hp (M d) 0 _ v hg.1 hg.2 ev.2.1.1
  have hb : euclidean b≤2*(Real.sqrt d*(K d:ℝ)^2) := by
    apply (sq_le_sq₀ (euclidean_nonneg _) (by positivity)).mp
    rw [euclidean_sq]
    have he := (constraintMap_energy_le_frob_of_mp_window v hg.1 hg.2 ev.2.1.1 X hx).trans
      (mul_le_mul_of_nonneg_left ev.2.1.2.2.2 (by norm_num : (0:ℝ)≤4))
    simpa only [mul_pow,Real.sq_sqrt (Nat.cast_nonneg d),←pow_mul,Nat.reduceMul,show (2:ℝ)^2=4 by norm_num] using he
  have hh : euclidean h≤2*(d:ℝ) := squareColumn_norm hd hm.2.1 v (fun r => by
    have hrad := (abs_le.mp (ev.2.2 r)).2
    have h1 : 1≤(d:ℝ)^(1/3:ℝ) := Real.one_le_rpow (by exact_mod_cast hd) (by norm_num)
    linarith only [hrad,inv_le_one_of_one_le₀ h1]) i
  have hd1 : (1:ℝ)≤ d := by exact_mod_cast hd
  have hk1 : (1:ℝ)≤ K d := by exact_mod_cast hk
  have hkill : (d:ℝ)⁻¹≤(d:ℝ)^(-(7/10):ℝ) := by rw [←Real.rpow_neg_one];exact Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)
  have hf : |h ⬝ᵥ (P *ᵥ b)-h ⬝ᵥ (G⁻¹ *ᵥ b)|≤(d:ℝ)^(-(1/8):ℝ) := by
    rw [←dotProduct_sub,←sub_mulVec]
    apply (abs_dot_euclidean h _).trans ((mul_le_mul_of_nonneg_left (euclidean_mulVec _ b) (euclidean_nonneg h)).trans ?_)
    apply (mul_le_mul hh (mul_le_mul hP hb (euclidean_nonneg _) (by positivity)) (mul_nonneg (norm_nonneg _) (euclidean_nonneg _)) (by positivity)).trans
    have hId : (2*(d:ℝ))*(((d:ℝ)⁻¹)^2*(2*(Real.sqrt d*(K d:ℝ)^2))) = (d:ℝ)⁻¹*(4*(Real.sqrt d*(K d:ℝ)^2)) := by field_simp;ring
    rw [hId]
    apply le_trans _ hrate
    gcongr <;> norm_num
  have ht := ev.1 i
  have hw : (d:ℝ)^(-(1/8):ℝ)≤(d:ℝ)^(-(1/50):ℝ) := Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)
  change |h ⬝ᵥ (G⁻¹ *ᵥ b)-deletedConditionalPinMean H Z i|≤_ at ht
  change |h ⬝ᵥ (P *ᵥ b)-deletedConditionalPinMean H Z i|≤_
  exact (abs_sub_le _ (h ⬝ᵥ (G⁻¹ *ᵥ b)) _).trans ((add_le_add (hf.trans hw) ht).trans_eq (by ring))

end EllipsoidFitting.Quantitative.polynomialWitness

end
