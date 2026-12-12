import graph.polynomial.vertical.schur_grid_projection
import proof.polynomial.vertical.polynomial_constraints
import proof.polynomial.vertical.schur.projection
import quantitative.polynomial
import proof.polynomial.vertical.column.centered
import proof.polynomial.vertical.inverse_projection_row
import proof.polynomial.vertical.column.hessian_energy
import graph.polynomial.vertical.column_bias_opening

/-!
# Coefficient threshold

This module collects the following parts, each in its own section:

- `rotated_diagonal`: A uniform logarithmic operator bound for projecting a diagonal matrix
- `pin_threshold`: Polynomial slack from the largest inverse-weighted coordinate
- `centered_mean_threshold`: Reduction to variation of the exact one-column conditional means
- `coefficient_threshold`: The horizontal coefficient variation sufficient for the polynomial threshold
-/

/-! ## `rotated_diagonal` -/

section

/-! # A uniform logarithmic operator bound for projecting a diagonal matrix -/

open Filter Topology MeasureTheory Matrix Polynomial Asymptotics
open scoped BigOperators Classical ENNReal
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof CompressedLiftGram SchurRotation
  PolynomialDiagonal ProjectedIdentityRotation GramRankOne
local notation "K" => polynomialDegree

/-- Uniform in every diagonal vector on the original sample, even when the vector
is chosen after observing all the Gaussian samples. -/
theorem diagonal_projection_probability {m : ℕ → ℕ}
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ∀ (x : Fin d → ℝ) (b : ℝ), 0≤ b → (∀i,|x i|≤ b) →
        QFBound (projPerp v (diagonal x)) (16*haarGridRadius d*b)) := by
  have hw : GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) => feedbackWindow (aspect d (m d)) v) := by
    apply feedback_good_of_rate (feedback_rate_square 4)
    filter_upwards [eventually_offdiagGram_window_failure_le,ha.aspect_range] with d hd hg
    exact hd _ _ (by unfold aspect;ring) hg.1 hg.2
  have hi : GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) => QFBound (projPerp v (1:Mat d)) 64) := by
    apply feedback_good_of_rate (feedback_rate_square 128)
    filter_upwards [feedback_dimensions ha,eventually_ge_atTop (1:ℕ)] with d h hd
    exact WishartProjection.projected_identity_failure_le_unconditional hd h.1
  have hlim : Tendsto (fun d : ℕ => Real.exp (-(d:ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have hr : GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) => IsUnit (gramMatrix v).det →
      QFBound (projPerp v (1:Mat d)) 64 →
      ∀S : Finset (Fin d),QFBound (projPerp v (subsetProjection S)) (8*haarGridRadius d)) := by
    apply feedback_good_of_rate (by simpa only [mul_zero,ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal (hlim.const_mul 2))
    filter_upwards [eventually_ge_atTop (1:ℕ)] with d hd
    apply le_trans (measure_mono ?_) (original_subsets_failure_of_rotated (d:=d) (m:=m d) (rotated_subsets_failure_le hd))
    intro v h
    by_contra hn
    apply h
    intro hg hi
    by_contra hs
    exact hn ⟨hg,hi,hs⟩
  apply ((hw.and hi).and hr).mono
  filter_upwards [ha.aspect_range] with d hg v hv x b hb hx
  have hG := (gramMatrix_inverse_of_offdiag_window v hg.1 hg.2 hv.1.1).1
  have H := diagonal_of_subsets v hG hb (hv.2 hG hv.1.2) x hx
  exact H.mono (by ring_nf;rfl)

/-- One extra inverse power of K in the supremum norm pays for the random
coordinate-subspace test, whose radius grows logarithmically. -/
theorem haar_grid_pin_radius_small :
    (fun d => haarGridRadius d*finiteForcingRadius d) =o[atTop] inverseDegreeCube K := by
  have hlog := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/600)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have he := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/600)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hdom : ∀ᶠ d : ℕ in atTop, haarGridRadius d ≤ 82*(d:ℝ)^(1/600:ℝ) := by
    filter_upwards [hlog.bound (by norm_num : (0:ℝ)<1),he.eventually_ge_atTop (8*Real.log 34),
      eventually_ge_atTop (1:ℕ)] with d hL hc hd
    have hd' : 1≤(d:ℝ) := by exact_mod_cast hd
    have hL' : Real.log (d:ℝ)≤(d:ℝ)^(1/600:ℝ) := by
      simpa only [Function.comp_apply,Real.norm_of_nonneg (Real.log_nonneg hd'),
        Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),one_mul] using hL
    have hh := Real.log_le_log (show 0<2*(16*(d:ℝ)+1) by positivity)
      (show 2*(16*(d:ℝ)+1)≤34*d by linarith only [hd'])
    rw [Real.log_mul (by norm_num) (zero_lt_one.trans_le hd').ne'] at hh
    change 8*Real.log 34 ≤ (d:ℝ)^(1/600:ℝ) at hc
    unfold haarGridRadius
    linarith only [hh,hL',hc,Real.one_le_rpow hd' (by norm_num : (0:ℝ)≤1/600)]
  apply isLittleO_of_tendsto'
  · exact (quadraticDegree.slack_pos polynomialDegree.tendsto_degree).mono fun _ h h0 => (h.ne' h0).elim
  have ht := (tendsto_rpow_neg_atTop (by norm_num [polynomialExponent, polynomialRoot] : (0:ℝ)< polynomialExponent-1/600)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa only [mul_zero] using ht.const_mul 82)
  · exact .of_forall fun d => by dsimp only [inverseDegreeCube,finiteForcingRadius];positivity [haarGridRadius_nonneg d]
  filter_upwards [hdom,eventually_ge_atTop (1:ℕ),polynomialDegree.tendsto_degree.eventually_ge_atTop 1] with d h hd hk
  have hp : 0<(K d:ℝ) := Nat.cast_pos.mpr hk
  have hd0 : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have hquot : (haarGridRadius d*finiteForcingRadius d)/inverseDegreeCube K d=haarGridRadius d/(K d:ℝ) := by
    unfold finiteForcingRadius inverseDegreeCube
    rw [Real.rpow_neg hp.le,Real.rpow_ofNat]
    field_simp
  rw [hquot]
  apply (div_le_div_of_nonneg_right h hp.le).trans
  apply (div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hd0 _) (polynomialDegree.bounds hd).1).trans_eq
  rw [mul_div_assoc,←Real.rpow_sub hd0]; congr 2; ring

end EllipsoidFitting.Quantitative.polynomialWitness

end

/-! ## `pin_threshold` -/

section

/-! # Polynomial slack from the largest inverse-weighted coordinate -/

open Filter Topology MeasureTheory Matrix Polynomial Asymptotics
open scoped BigOperators Classical
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof CompressedLiftGram
  PolynomialDiagonal ProjectedIdentityRotation SchurRotation
local notation "K" => polynomialDegree

/-- A radius for the column maximum pays only a logarithmic factor in the
operator estimate. All random quantities are on the original sample. -/
noncomputable def verticalComparisonOfColumnPins {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) (hc : ∀ᶠ d in atTop,c d 1=0)
    (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1)
    (b : ℕ → ℝ) (hb : ∀ᶠ d in atTop, 0≤ b d)
    (hs : (fun d => haarGridRadius d*b d) =o[atTop] inverseDegreeCube K)
    (hpins : GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ∀i, |directTrialPin (horizontalSource c d) (aspect d (m d)) v i|≤ b d)) :
    VerticalComparison m c := by
  apply verticalComparisonOfSchurConstraint c ha hc hv _
    ((((verticalDiagonalTrialRadius_small.add verticalFeedbackRadius_small).add
      (schurKernelStepRadius_small.const_mul_left 8)).add (hs.const_mul_left 128)))
  apply (((schur_add_projected_probability c ha hc hv).and (diagonal_projection_probability ha)).and hpins).mono
  filter_upwards [ha.aspect_range,eventually_ge_atTop (1:ℕ),hb] with d hg hd hbd v h
  let γ := aspect d (m d)
  let u := directTrialPin (horizontalSource c d) γ v
  have hu : γ<1 := by dsimp only [γ];linarith only [hg.2]
  have ha' : |(1-γ)⁻¹|≤4 := by
    rw [abs_of_pos (inv_pos.mpr (sub_pos.mpr hu))]
    apply (inv_le_comm₀ (sub_pos.mpr hu) (by norm_num : (0:ℝ)<4)).mpr
    dsimp only [γ];linarith only [hg.2]
  have ht := (verticalTraceFreePart_qf hd (h.1.2 u (b d) hbd h.2)).smul ((1-γ)⁻¹)
  have hq := h.1.1.sub ht
  simp only [γ,u,add_sub_cancel_right] at hq
  apply hq.mono
  have hc' := mul_le_mul_of_nonneg_right ha' (show 0≤2*(16*haarGridRadius d*b d) by positivity [haarGridRadius_nonneg d])
  dsimp only [γ] at hc'
  linarith only [hc']

theorem positive_of_column_pins
    (hpins : GaussianSampleGood (fun d (v : Fin (polynomialWitness.sampleMinus d) → Fin d → ℝ) =>
      ∀i, |directTrialPin (horizontalSource polynomialWitness.primalCoefficients d)
        (polynomialWitness.aspectMinus d) v i|≤ finiteForcingRadius d))
    (m : ℕ → ℕ) (hm : ∀ᶠ d : ℕ in atTop, m d ≤ d^2/4-polynomialWindowConstant * d ^ (2 - polynomialWindowExponent)) :
    Tendsto (fun d => fitProb d (m d)) atTop (𝓝 1) :=
  positive_of_vertical_estimate (verticalComparisonOfColumnPins _ polynomialWitness.endpointPrimalAdmissible
    (polynomialWitness.eventually_primal_coefficients.mono fun _ h => h.1)
    (polynomialWitness.eventually_primal_variance.mono fun _ h => h.2) _
    (.of_forall fun d => by unfold finiteForcingRadius;positivity) haar_grid_pin_radius_small hpins) m hm

theorem negative_of_column_pins
    (hpins : GaussianSampleGood (fun d (v : Fin (polynomialWitness.samplePlus d) → Fin d → ℝ) =>
      ∀i, |directTrialPin (horizontalSource polynomialWitness.dualCoefficients d)
        (polynomialWitness.aspectPlus d) v i|≤ finiteForcingRadius d))
    (m : ℕ → ℕ) (hm : ∀ᶠ d : ℕ in atTop, d^2/4+polynomialWindowConstant * d ^ (2 - polynomialWindowExponent) ≤ m d) :
    Tendsto (fun d => fitProb d (m d)) atTop (𝓝 0) :=
  negative_of_vertical_estimate (verticalComparisonOfColumnPins _ polynomialWitness.endpointDualAdmissible
    (polynomialWitness.eventually_dual_coefficients.mono fun _ h => h.1)
    (polynomialWitness.eventually_dual_variance.mono fun _ h => h.2) _
    (.of_forall fun d => by unfold finiteForcingRadius;positivity) haar_grid_pin_radius_small hpins) m hm

end EllipsoidFitting.Quantitative.polynomialWitness

end

/-! ## `centered_mean_threshold` -/

section

/-! # Reduction to variation of the exact one-column conditional means -/

open MeasureTheory Filter Topology Matrix Polynomial Asymptotics
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph PhysicalColumnLeverage ProperRecursion OriginalEstimatesProof CompressedLiftGram
  PolynomialDiagonal MPInverse GramRankOne VerticalLongFiniteCoefficients
local notation "K" => polynomialDegree

noncomputable def centeredColumnMeans {d m : ℕ} (H : FramedCombination) (v : Fin m → Fin d → ℝ) : Fin d → ℝ :=
  centerPin (fun i => deletedConditionalPinMean H (erasePhysicalPair v i i) i)

theorem center_pin_bound {d : ℕ} (hd : 0< d) (y : Fin d → ℝ) (b : ℝ) (hy : ∀i,|y i|≤ b) (i : Fin d) :
    |centerPin y i|≤2*b := by
  have hd0 := Nat.cast_pos (α:=ℝ).mpr hd
  have hh : |(∑j,y j)/(d:ℝ)|≤ b := by
    rw [abs_div,abs_of_nonneg hd0.le,div_le_iff₀ hd0]
    exact (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum fun j _ => hy j).trans_eq (by simp [mul_comm]))
  exact (abs_sub _ _).trans ((add_le_add (hy i) hh).trans_eq (by ring))

theorem inverse_pin_rate (A : ℝ) : ∀ᶠ d : ℕ in atTop,
    A*(d:ℝ)^(-(1/50):ℝ)≤ finiteForcingRadius d := by
  have ht := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/50-4*polynomialExponent)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (2048^4*A)
  filter_upwards [ht,eventually_ge_atTop (1:ℕ),polynomialDegree.tendsto_degree.eventually_ge_atTop 1] with d h hd hk
  have hd0 : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have hk0 : 0<(K d:ℝ) := Nat.cast_pos.mpr hk
  have hK : (K d:ℝ)^4≤2048^4*(d:ℝ)^(4*polynomialExponent) := by
    simpa only [Nat.cast_ofNat] using
      polynomialDegree.pow_le_rpow hd 4
  by_cases hA : 0≤ A
  · rw [finiteForcingRadius,Real.rpow_neg hd0.le,←div_eq_mul_inv,div_le_div_iff₀ (Real.rpow_pos_of_pos hd0 _) (pow_pos hk0 _),one_mul]
    change 2048^4*A≤(d:ℝ)^(1/50-4*polynomialExponent:ℝ) at h
    calc
      _ ≤ A*(2048^4*(d:ℝ)^(4*polynomialExponent)) := mul_le_mul_of_nonneg_left hK hA
      _ = (2048^4*A)*(d:ℝ)^(4*polynomialExponent) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hd0.le _)).trans_eq (by rw [←Real.rpow_add hd0]; congr 1; ring)
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hA) (Real.rpow_nonneg hd0.le _)).trans (by unfold finiteForcingRadius;positivity)

theorem direct_pin_sub_centered_means_good {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) (hc : ∀ᶠ d in atTop,c d 1=0)
    (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1)
    (hdel : DeletedColumnWindow m) (hrow : FullProjectionRowBound m (horizontalSource c)) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) => ∀i,
      |directTrialPin (horizontalSource c d) (aspect d (m d)) v i -
        centeredColumnMeans (horizontalSource c d) v i|≤ finiteForcingRadius d) := by
  apply (horizontal_polynomial_pin_minus_mean_good c ha hdel hc hv hrow).mono
  filter_upwards [eventually_ge_atTop (1:ℕ),inverse_pin_rate 12] with d hd hr v ev i
  let H := horizontalSource c d
  let p := verticalDiagonalPolynomial (d:=d) (aspect d (m d))
  let μ := fun j => deletedConditionalPinMean H (erasePhysicalPair v j j) j
  let z := fun j => columnPin d (directSourceWeight H p v) (fun r => v r j)
  have hz (j) : |(z-μ) j|≤6*(d:ℝ)^(-(1/50):ℝ) := by
    simpa only [z,μ,directSourceWeight,columnPin_eq,centeredColumnSquare,Pi.sub_apply,dotProduct,H,p] using ev j
  simp only [directTrialPin,actual_coordinates_centered_pins hd,centeredColumnMeans]
  change |centerPin z i-centerPin μ i|≤_
  have hh := center_pin_bound hd _ _ hz i
  rw [centerPin_sub,Pi.sub_apply] at hh
  linarith only [hh,hr]

noncomputable def verticalComparisonOfCenteredMeans {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) (hc : ∀ᶠ d in atTop,c d 1=0)
    (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1)
    (hdel : DeletedColumnWindow m) (hrow : FullProjectionRowBound m (horizontalSource c))
    (hmean : GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) => ∀i,
      |centeredColumnMeans (horizontalSource c d) v i|≤ finiteForcingRadius d)) :
    VerticalComparison m c := by
  apply verticalComparisonOfColumnPins c ha hc hv (fun d => 2*finiteForcingRadius d)
    (.of_forall fun _ => by unfold finiteForcingRadius;positivity)
  · convert haar_grid_pin_radius_small.const_mul_left 2 using 1
    ext d
    ring
  · apply ((direct_pin_sub_centered_means_good c ha hc hv hdel hrow).and hmean).mono
    exact .of_forall fun d v h i => by
      have hh := abs_add_le (directTrialPin (horizontalSource c d) (aspect d (m d)) v i -
        centeredColumnMeans (horizontalSource c d) v i) (centeredColumnMeans (horizontalSource c d) v i)
      rw [sub_add_cancel] at hh
      linarith only [hh,h.1 i,h.2 i]

theorem positive_of_centered_means
    (hmean : GaussianSampleGood (fun d (v : Fin (polynomialWitness.sampleMinus d) → Fin d → ℝ) => ∀i,
      |centeredColumnMeans (horizontalSource polynomialWitness.primalCoefficients d) v i|≤ finiteForcingRadius d))
    (m : ℕ → ℕ) (hm : ∀ᶠ d : ℕ in atTop, m d ≤ d^2/4-polynomialWindowConstant * d ^ (2 - polynomialWindowExponent)) :
    Tendsto (fun d => fitProb d (m d)) atTop (𝓝 1) :=
  positive_of_vertical_estimate (verticalComparisonOfCenteredMeans _ polynomialWitness.endpointPrimalAdmissible
    (polynomialWitness.eventually_primal_coefficients.mono fun _ h => h.1)
    (polynomialWitness.eventually_primal_variance.mono fun _ h => h.2) deleted_column_at_calibrated_samples.1
    inverse_projection_rows_at_calibrated_samples.1 hmean) m hm

theorem negative_of_centered_means
    (hmean : GaussianSampleGood (fun d (v : Fin (polynomialWitness.samplePlus d) → Fin d → ℝ) => ∀i,
      |centeredColumnMeans (horizontalSource polynomialWitness.dualCoefficients d) v i|≤ finiteForcingRadius d))
    (m : ℕ → ℕ) (hm : ∀ᶠ d : ℕ in atTop, d^2/4+polynomialWindowConstant * d ^ (2 - polynomialWindowExponent) ≤ m d) :
    Tendsto (fun d => fitProb d (m d)) atTop (𝓝 0) :=
  negative_of_vertical_estimate (verticalComparisonOfCenteredMeans _ polynomialWitness.endpointDualAdmissible
    (polynomialWitness.eventually_dual_coefficients.mono fun _ h => h.1)
    (polynomialWitness.eventually_dual_variance.mono fun _ h => h.2) deleted_column_at_calibrated_samples.2
    inverse_projection_rows_at_calibrated_samples.2 hmean) m hm

end EllipsoidFitting.Quantitative.polynomialWitness

end

/-! ## `coefficient_threshold` -/

section

/-! # The horizontal coefficient variation sufficient for the polynomial threshold -/

open Filter Topology MeasureTheory Matrix Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph PhysicalColumnLeverage ProperRecursion OriginalEstimatesProof CompressedLiftGram
  CompressedLiftGram.PolynomialDiagonal MPInverse
local notation "K" => polynomialDegree

noncomputable def centeredSourceCoefficient {m d : ℕ} (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (i : Fin d) : Mat m :=
  sourceSquareCoefficient H v i-(d:ℝ)⁻¹ • ∑j,sourceSquareCoefficient H v j

def CoefficientVariationBound (M : ℕ → ℕ) (H : ℕ → FramedCombination) :=
  GaussianSampleGood (fun d (v : Fin (M d) → Fin d → ℝ) => ∀i,
    receiverMass (centeredSourceCoefficient (H d) v i)≤(d:ℝ)^(49/25:ℝ))

theorem pinCoefficientMatrix_eq_sourceSquareCoefficient {m d : ℕ} (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (i : Fin d) :
    pinCoefficientMatrix H (erasePhysicalPair v i i) i=sourceSquareCoefficient H v i := by
  have h (x : Fin m → ℝ) : restoreColumn (erasePhysicalPair v i i) i x=restoreColumn v i x := by
    ext r j;by_cases hj : j=i <;> simp [restoreColumn,erasePhysicalPair,hj]
  ext s r
  simp only [pinCoefficientMatrix,sourceSquareCoefficient,restoredMeasurement,h]

theorem center_common_inverse_mean {m d : ℕ} (H : FramedCombination) (v : Fin m → Fin d → ℝ) (i : Fin d) :
    centerPin (commonInversePinMean H v) i=(2*(d:ℝ)⁻¹^2)*((offdiagGram v)⁻¹*centeredSourceCoefficient H v i).trace := by
  let A := (offdiagGram v)⁻¹
  let C := sourceSquareCoefficient H v
  have h (j : Fin d) : commonInversePinMean H v j=(2*(d:ℝ)⁻¹^2)*(A*C j).trace := by
    dsimp only [commonInversePinMean]
    rw [pinCoefficientMatrix_eq_sourceSquareCoefficient]
    rfl
  simp only [centerPin,h,centeredSourceCoefficient,Matrix.mul_sub,Matrix.mul_smul,Finset.mul_sum,
    Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_sum,smul_eq_mul,div_eq_mul_inv,A,C]
  simp_rw [←Finset.mul_sum]
  ring

private theorem trace_hilbert_bound {m : ℕ} (A C : Mat m) :
    |(A*C).trace|≤ Real.sqrt (m:ℝ)*‖A‖*Real.sqrt (receiverMass C) := by
  have ha : (∑r,∑s,A r s^2)≤(m:ℝ)*‖A‖^2 := by
    have hrow (r : Fin m) : (∑s,A r s^2)≤‖A‖^2 := by
      have h := rectangular_mulVec_energy_le_l2_opNorm Aᵀ (Pi.single r 1)
      simpa [dotProduct,Pi.single_apply,←sq,realMatrix_l2_opNorm_transpose] using h
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using Finset.sum_le_sum (s:=Finset.univ) (fun r _ => hrow r)
  have hn : 0≤ receiverMass C := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs,mul_pow,mul_pow,Real.sq_sqrt hn,Real.sq_sqrt (Nat.cast_nonneg _)]
  apply le_trans _ (mul_le_mul_of_nonneg_right ha hn)
  simpa only [Fintype.sum_prod_type,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,receiverMass] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j : Fin m × Fin m => A j.1 j.2) (fun j => C j.2 j.1)

theorem common_inverse_mean_of_coefficient_mass {m d : ℕ} (hd : 1≤ d) (hm : m≤ d^2)
    (H : FramedCombination) (v : Fin m → Fin d → ℝ) (i : Fin d)
    (hA : ‖(offdiagGram v)⁻¹‖≤100)
    (hC : receiverMass (centeredSourceCoefficient H v i)≤(d:ℝ)^(49/25:ℝ)) :
    |centerPin (commonInversePinMean H v) i|≤200*(d:ℝ)^(-(1/50):ℝ) := by
  have hx := Nat.cast_pos (α:=ℝ).mpr hd
  have hm' : Real.sqrt (m:ℝ)≤(d:ℝ) := Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _,by exact_mod_cast hm⟩
  have hroot : Real.sqrt (receiverMass (centeredSourceCoefficient H v i))≤(d:ℝ)^(49/50:ℝ) := by
    apply Real.sqrt_le_iff.mpr ⟨by positivity,hC.trans_eq ?_⟩
    rw [←Real.rpow_mul_natCast hx.le];norm_num
  rw [center_common_inverse_mean,abs_mul,abs_of_nonneg (by positivity : 0≤2*(d:ℝ)⁻¹^2)]
  apply (mul_le_mul_of_nonneg_left (trace_hilbert_bound _ _) (by positivity)).trans
  calc
    _ ≤ (2*(d:ℝ)⁻¹^2)*((d:ℝ)*100*((d:ℝ)^(49/50:ℝ))) := by gcongr
    _ = 200*((d:ℝ)⁻¹*(d:ℝ)^(49/50:ℝ)) := by field_simp;ring
    _ = _ := by rw [←Real.rpow_neg_one,←Real.rpow_add hx];norm_num

theorem centered_means_of_coefficient_variation {M : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 M (fun d => aspect d (M d))) (hdel : DeletedColumnWindow M)
    (hc : ∀ᶠ d in atTop,c d 1=0) (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (M d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1)
    (hC : CoefficientVariationBound M (horizontalSource c)) :
    GaussianSampleGood (fun d (v : Fin (M d) → Fin d → ℝ) => ∀i,
      |centeredColumnMeans (horizontalSource c d) v i|≤ finiteForcingRadius d) := by
  apply (((horizontal_common_inverse_pin_bias_good c ha hdel hc hv).and hC).and (feedback_source_gates c ha hc hv)).mono
  filter_upwards [eventually_ge_atTop (1:ℕ),feedback_dimensions ha,ha.aspect_range,inverse_pin_rate 202] with d hd hm hg hrate v ev i
  let H := horizontalSource c d
  let y := fun j => deletedConditionalPinMean H (erasePhysicalPair v j j) j
  let z := commonInversePinMean H v
  have hdiff j : |(y-z) j|≤(d:ℝ)^(-(1/8):ℝ) := by rw [Pi.sub_apply,abs_sub_comm];exact ev.1.1 j
  have h0 := center_pin_bound hd _ _ hdiff i
  have hI := common_inverse_mean_of_coefficient_mass hd hm.2.1 H v i (norm_inverse_le_of_mp_window hg.1 hg.2 ev.2.1) (ev.1.2 i)
  have h1 : (d:ℝ)^(-(1/8):ℝ)≤(d:ℝ)^(-(1/50):ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd) (by norm_num)
  have h2 : (d:ℝ)^(-(1/50):ℝ)≤(d:ℝ)^(-(1/50):ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd) (by norm_num)
  change |centerPin y i|≤_
  have he : centerPin y i=centerPin (y-z) i+centerPin z i := by rw [centerPin_sub,Pi.sub_apply,sub_add_cancel]
  rw [he]
  apply (abs_add_le ..).trans ((add_le_add h0 hI).trans (le_trans _ hrate))
  linarith only [h1,h2]

theorem positive_of_coefficient_variation
    (hC : CoefficientVariationBound polynomialWitness.sampleMinus (horizontalSource polynomialWitness.primalCoefficients))
    (m : ℕ → ℕ) (hm : ∀ᶠ d : ℕ in atTop, m d ≤ d^2/4-polynomialWindowConstant * d ^ (2 - polynomialWindowExponent)) :
    Tendsto (fun d => fitProb d (m d)) atTop (𝓝 1) :=
  positive_of_centered_means (centered_means_of_coefficient_variation _ polynomialWitness.endpointPrimalAdmissible
    deleted_column_at_calibrated_samples.1 (polynomialWitness.eventually_primal_coefficients.mono fun _ h => h.1)
    (polynomialWitness.eventually_primal_variance.mono fun _ h => h.2) hC) m hm

theorem negative_of_coefficient_variation
    (hC : CoefficientVariationBound polynomialWitness.samplePlus (horizontalSource polynomialWitness.dualCoefficients))
    (m : ℕ → ℕ) (hm : ∀ᶠ d : ℕ in atTop, d^2/4+polynomialWindowConstant * d ^ (2 - polynomialWindowExponent) ≤ m d) :
    Tendsto (fun d => fitProb d (m d)) atTop (𝓝 0) :=
  negative_of_centered_means (centered_means_of_coefficient_variation _ polynomialWitness.endpointDualAdmissible
    deleted_column_at_calibrated_samples.2 (polynomialWitness.eventually_dual_coefficients.mono fun _ h => h.1)
    (polynomialWitness.eventually_dual_variance.mono fun _ h => h.2) hC) m hm

end EllipsoidFitting.Quantitative.polynomialWitness

end
