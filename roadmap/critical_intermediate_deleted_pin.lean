import roadmap.critical_intermediate_column_pin

/-! Uniform control of the restored physical-column source pins with the
deleted Gram inverse for the two calibrated samples. -/
open Filter Topology Matrix MeasureTheory
open scoped BigOperators Classical NNReal Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.VerticalPolynomial
open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof
  Quantitative.polynomialWitness PhysicalColumnLeverage GaussianLinearHilbertMoment
  MPInsertion.GaussianIBP HorizontalSpaceSupport GaussianPolynomialEnergy DoubleHitMoments
  VerticalLongNormalOccupied VerticalLongFiniteCoefficients RemainingScaffold.InitialUsedColumn
  RemainingScaffold.VerticalLong.SingleHitDefect CompressedLiftGram
  CompressedLiftGram.PolynomialDiagonal RadialRowDecoupling MPInverse RadialGaussianStein
open private source_energy_good_at near_trial_gates from roadmap.critical_window_construction
open private receiver_test_good test_sqrt_bound from proof.polynomial.vertical.column.hessian_energy

variable {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2) {M : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu M c)
include fam

private theorem pin_calibration :
    AdmissibleFamily 0 1 M (fun d => aspect d (M d)) ∧
    (∀ᶠ d in atTop, c d 1=0) ∧
    (∀ᶠ d in atTop, leadingVariance (aspect d (M d)) (retainedWith ε c (witness hε hu).size d) ≤ 1) ∧
    DeletedColumnWindow M := by
  let P := witness hε hu
  rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨P.endpointPrimalAdmissible,P.eventually_primal_coefficients.mono (fun _ h => h.1),
      P.eventually_primal_variance.mono (fun _ h => h.2),deleted_column_window P.endpointPrimalAdmissible
      (P.eventually_scalar_parameters.mono fun _ h => h.2.1.trans (by norm_num))⟩
  · refine ⟨P.endpointDualAdmissible,P.eventually_dual_coefficients.mono (fun _ h => h.1),
      P.eventually_dual_variance.mono (fun _ h => h.2),deleted_column_window P.endpointDualAdmissible ?_⟩
    have hlim := P.slack_tendsto.const_mul P.width
    rw [mul_zero] at hlim
    filter_upwards [P.parameters,hlim.eventually_le_const (by norm_num : (0:ℝ)<1/3),
      eventually_ge_atTop (1:ℕ)] with d hp hsl hd
    have h := hp.2.2.2.2.1
    change (P.samplePlus d:ℝ) ≤ (1+P.width*(inverseDegreeCube (degree ε) d))*(d:ℝ)^2/4 at h
    have hh := mul_le_mul_of_nonneg_right hsl (sq_nonneg (d:ℝ))
    have hd' : 0<(d:ℝ) := Nat.cast_pos.mpr hd
    apply (div_le_iff₀ (sq_pos_of_pos hd')).mpr
    nlinarith only [h,hh]

theorem calibrated_total_column_cost_mean :
    ∃A : ℝ,0≤ A ∧ ∀ᶠ d : ℕ in atTop,
      (∫v : Fin (M d) → Fin d → ℝ, ∑i,columnCost (source ε c (witness hε hu).size d) v i
        ∂gaussianSample d (M d)) ≤ A*d*(degree ε d:ℝ)^12 := by
  obtain ⟨ha,hc,hv,-⟩ := pin_calibration hε hu fam
  let C : ℝ := 45*(witnessCutoff+1)+10
  let A := (C:ℝ)^2*8192*(4*C)^3*15^2*5^2
  have hC : 0≤ C := by dsimp only [C];linarith only [witnessCutoff_pos]
  refine ⟨A,by dsimp only [A];positivity,?_⟩
  filter_upwards [ha.aspect_range,feedback_dimensions ha,hc,hv,(degree_tendsto hu).eventually_ge_atTop 1,
    eventually_ge_atTop (1:ℕ)] with d hg hm h1 hvar hk hd
  let γ := aspect d (M d)
  let D := 12*degree ε d+2
  let S := (witness hε hu).size d
  let V := 3*(D*S)+1
  let f := retained (c d) (degree ε d) D S
  let H := source ε c (witness hε hu).size d
  let μ := gaussianSample d (M d)
  let k : ℝ := degree ε d
  have hd0 : (0:ℝ)< d := Nat.cast_pos.mpr hd
  have hk0 : 0< k := Nat.cast_pos.mpr hk
  have hcal : (M d:ℝ)/(d:ℝ)^2≤γ/2 := by dsimp only [γ,aspect];apply le_of_eq;ring
  obtain ⟨hD,_,hV,hW⟩ := calibrated_coordinate_dimensions (N:=0) hε hu hk (Nat.zero_le _)
  change (D:ℝ)+1≤15*k at hD
  change (V:ℝ)+1≤ C*k^2 at hV
  change (V:ℝ)+0+2≤ C*k^2 at hW
  have hC : 0≤ C := nonneg_of_mul_nonneg_left ((by positivity : 0≤(V:ℝ)+1).trans hV) (pow_pos hk0 2)
  have hH : H∈horizontalSpace := properHorizontalPolynomial_mem_horizontalSpace _ _ _ (retained_support_proper _ _ _ _ h1)
  change leadingVariance _ (retained (c d) (degree ε d) D S) ≤ 1 at hvar
  rw [retained_leadingVariance_eq _ _ _ _ h1] at hvar
  have hE := measured_input_gradient_energy (D:=D) hd hm.2.1 (le_trans (by norm_num) hg.1) (hg.2.trans (by norm_num))
    hcal f (retained_support_proper _ _ _ _ h1) (retained_support_cost _ _ _ _) hvar (activationCoefficients (degree ε d)) (activationCoefficients_abs_le _)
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
  exact hh

private theorem calibrated_total_column_cost :
    GaussianSampleGood (fun d (v : Fin (M d) → Fin d → ℝ) =>
      ∑i,columnCost (source ε c (witness hε hu).size d) v i≤(d:ℝ)*(degree ε d:ℝ)^14) := by
  obtain ⟨A,_,hmean⟩ := calibrated_total_column_cost_mean hε hu fam
  have hl := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<2)).comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp (degree_tendsto hu))).const_mul A
  simp only [Function.comp_def,Real.rpow_neg (Nat.cast_nonneg _),Real.rpow_ofNat,mul_zero] at hl
  apply feedback_good_of_rate (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hl)
  filter_upwards [hmean,(degree_tendsto hu).eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ)] with d hh hk hd
  let H := source ε c (witness hε hu).size d
  let k : ℝ := degree ε d
  have hd0 : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have hk0 : 0< k := Nat.cast_pos.mpr hk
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

private theorem calibrated_conditional_energy_good :
    GaussianSampleGood (fun d (v : Fin (M d) → Fin d → ℝ) => ∀i,
      let Z := erasePhysicalPair v i i
      let H := source ε c (witness hε hu).size d
      ∀A : Mat (M d),(∫x,∑r,(A *ᵥ restoredMeasurement H Z i x) r^2 ∂GaussianLinearHilbertMoment.iidGaussian (Fin (M d)) (d:ℝ≥0)⁻¹)
        ≤10*‖A‖^2*((d:ℝ)*(degree ε d:ℝ)^14)) := by
  obtain ⟨ha,hc,hv,-⟩ := pin_calibration hε hu fam
  apply ((calibrated_total_column_cost hε hu fam).and ((near_trial_gates ha).and (source_energy_good_at c _ (degree ε) (degree_tendsto hu) hc hv))).mono
  filter_upwards [ha.aspect_range,(degree_tendsto hu).eventually_ge_atTop 1] with d hg hk v ev i
  dsimp only
  intro A
  let H := source ε c (witness hε hu).size d
  let X := evaluateFramed v H
  let b := constraintMap v X
  have hx : offdiagProjection d X=X := by
    apply offdiagProjection_eq_self_of_diag_zero;intro j
    simp only [X,evaluateFramed,Finsupp.linearCombination_apply,Finsupp.sum,Matrix.sum_apply,Matrix.smul_apply,
      FramedShape.matrix_diag_eq_zero,smul_zero,Finset.sum_const_zero]
  have hE : (∑r,b r^2)≤4*((d:ℝ)*(degree ε d:ℝ)^4) := by
    have hh := (constraintMap_energy_le_frob_of_mp_window v hg.1 hg.2 ev.2.1.1 X hx).trans
      (mul_le_mul_of_nonneg_left ev.2.2 (by norm_num : (0:ℝ)≤4))
    simpa only [dotProduct,←sq,b,X,H] using hh
  have hcost : columnCost H v i≤(d:ℝ)*(degree ε d:ℝ)^14 :=
    (Finset.single_le_sum (fun j _ => column_cost_nonneg H v j) (Finset.mem_univ i)).trans ev.1
  have hle := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (show (1:ℝ)≤(degree ε d:ℝ) by exact_mod_cast hk) (by decide : 4≤14)) (Nat.cast_nonneg d (α:=ℝ))
  apply (erased_conditional_energy_le H v i A).trans
  change 2*‖A‖^2*(columnCost H v i+∑r,b r^2)≤_
  have hsum : columnCost H v i+(∑r,b r^2)≤5*((d:ℝ)*(degree ε d:ℝ)^14) := by linarith only [hcost,hE,hle]
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring)

section
omit fam
private theorem calibrated_normalized_fluctuation {M : ℕ → ℕ} (H : ℕ → FramedCombination)
    (hH : ∀ᶠ d : ℕ in atTop,∀τ∈(H d).support,τ.RegularColumns) :
    GaussianSampleGood (fun d (v : Fin (M d) → Fin d → ℝ) => ∀i,
      let Z := erasePhysicalPair v i i
      |deletedConditionalPinFluctuation (H d) Z i (fun r => v r i)| ≤
        (d:ℝ)^(-(149/200):ℝ)*Real.sqrt (1+deletedConditionalEnergy (H d) Z i)) := by
  let C : ℝ := 8*256^4*4096^2
  have ht := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/50)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul C
  apply feedback_good_of_rate (by simpa only [Function.comp_def,mul_zero,ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ht)
  filter_upwards [eventually_ge_atTop (1:ℕ),hH] with d hd hh
  have hx : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have h := deleted_pin_fluctuations_failure (m:=M d) hd (H d) hh (ρ:=(d:ℝ)^(-(149/200):ℝ)) (Real.rpow_pos_of_pos hx _)
  refine (measure_mono (fun v hv => ?_)).trans (h.trans_eq ?_)
  · push Not at hv
    obtain ⟨i,hi⟩ := hv
    exact ⟨i,lt_of_not_ge hi⟩
  · congr 1
    change (d:ℝ)*(C*(d:ℝ)⁻¹^4/((d:ℝ)^(-(149/200):ℝ))^4)=C*(d:ℝ)^(-(1/50):ℝ)
    have h1 : ((d:ℝ)^(-(149/200):ℝ))^4=(d:ℝ)^(-(149/50):ℝ) := by
      rw [←Real.rpow_mul_natCast hx.le];norm_num
    have h4 : (d:ℝ)⁻¹^4=(d:ℝ)^(-4:ℝ) := by rw [Real.rpow_neg hx.le,Real.rpow_ofNat,inv_pow]
    rw [h1,h4,div_eq_mul_inv,←Real.rpow_neg hx.le,neg_neg]
    calc _=C*((d:ℝ)^((1:ℝ))*(d:ℝ)^(-4:ℝ)*(d:ℝ)^(149/50:ℝ)) := by rw [Real.rpow_one];ring
         _=_ := by rw [←Real.rpow_add hx,←Real.rpow_add hx];norm_num

end

omit fam in
include hu in
private theorem calibrated_degree_seven (hκ : exponent ε ≤ 1/45) {d : ℕ} (hd : 1 ≤ d) :
    (degree ε d:ℝ)^7 ≤ 128*(d:ℝ)^(7/45:ℝ) := by
  have hd0 : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  calc _ ≤ (2*(d:ℝ)^exponent ε)^7 := pow_le_pow_left₀ (Nat.cast_nonneg _) (degree_bounds hu hd).2 _
       _ ≤ _ := by
         rw [mul_pow,←Real.rpow_mul_natCast hd0.le]
         norm_num
         exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd) (by linarith only [hκ])

omit fam in
include hu in
private theorem calibrated_pin_rates (hκ : exponent ε ≤ 1/45) {d : ℕ} (hd : 1 ≤ d) :
    (d:ℝ)^(-(149/200):ℝ)*(1000*(Real.sqrt d*(degree ε d:ℝ)^7)) ≤ 128000*(d:ℝ)^(-(1/12):ℝ) ∧
    (2*(d:ℝ)⁻¹^2)*(2*(300*(d:ℝ)^(5/8:ℝ))*(1000*(d:ℝ)^(9/8:ℝ)*(degree ε d:ℝ)^7)) ≤
      153600000*(d:ℝ)^(-(1/12):ℝ) := by
  have hx : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hk := calibrated_degree_seven hu hκ hd
  rw [Real.sqrt_eq_rpow]
  constructor
  · calc
      _ ≤ (d:ℝ)^(-(149/200):ℝ)*(1000*((d:ℝ)^(1/2:ℝ)*(128*(d:ℝ)^(7/45:ℝ)))) := by gcongr
      _ = 128000*((d:ℝ)^(-(149/200):ℝ)*(d:ℝ)^(1/2:ℝ)*(d:ℝ)^(7/45:ℝ)) := by ring
      _ ≤ _ := by rw [←Real.rpow_add hx,←Real.rpow_add hx];gcongr;norm_num
  · have he : (d:ℝ)⁻¹^2 = (d:ℝ)^(-2:ℝ) := by rw [Real.rpow_neg hx.le,Real.rpow_two,inv_pow]
    rw [he]
    calc
      _ ≤ (2*(d:ℝ)^(-2:ℝ))*(2*(300*(d:ℝ)^(5/8:ℝ))*(1000*(d:ℝ)^(9/8:ℝ)*(128*(d:ℝ)^(7/45:ℝ)))) := by gcongr
      _ = 153600000*((d:ℝ)^(-2:ℝ)*(d:ℝ)^(5/8:ℝ)*(d:ℝ)^(9/8:ℝ)*(d:ℝ)^(7/45:ℝ)) := by ring
      _ ≤ _ := by rw [←Real.rpow_add hx,←Real.rpow_add hx,←Real.rpow_add hx];gcongr;norm_num

private theorem calibrated_deleted_pin_fluctuation (hκ : exponent ε ≤ 1/45) :
    GaussianSampleGood (fun d (v : Fin (M d) → Fin d → ℝ) => ∀i,
      let Z := erasePhysicalPair v i i
      |deletedConditionalPinFluctuation (source ε c (witness hε hu).size d) Z i (fun r => v r i)|≤128000*(d:ℝ)^(-(1/12):ℝ)) := by
  obtain ⟨_,_,_,hdel⟩ := pin_calibration hε hu fam
  have hh : ∀ᶠ d : ℕ in atTop,∀τ∈(source ε c (witness hε hu).size d).support,τ.RegularColumns := by
    filter_upwards [ProfileEscape.calibrated_profile_inputs hε hu fam] with d ⟨_,_,_,hp,_,_,_⟩ τ hτ
    exact InitialRootedWick.horizontal_source_regularColumns (horizontalSpace_support
      (properHorizontalPolynomial_mem_horizontalSpace _ _ _ hp) τ hτ)
  apply (((calibrated_normalized_fluctuation _ hh).and (calibrated_conditional_energy_good hε hu fam)).and hdel).mono
  filter_upwards [eventually_ge_atTop (1:ℕ),(degree_tendsto hu).eventually_ge_atTop 1] with d hd hk v h i
  have hrate := (calibrated_pin_rates hu hκ hd).1
  let Z := erasePhysicalPair v i i
  let A := (offdiagGram Z)⁻¹
  let H := source ε c (witness hε hu).size d
  have hn : ‖A‖≤200 := (h.2 i).2.1
  have hE : deletedConditionalEnergy H Z i≤400000*((d:ℝ)*(degree ε d:ℝ)^14) := by
    apply (h.1.2 i A).trans
    have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg A) hn 2) (by positivity : 0≤(d:ℝ)*(degree ε d:ℝ)^14)
    linarith only [hh]
  have he : Real.sqrt (1+deletedConditionalEnergy H Z i)≤1000*(Real.sqrt d*(degree ε d:ℝ)^7) := by
    apply (Real.sqrt_le_iff).mpr ⟨by positivity,?_⟩
    have h1 : 1≤(d:ℝ)*(degree ε d:ℝ)^14 := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hd) (one_le_pow₀ (by exact_mod_cast hk))
    have hpoly : (1000*(Real.sqrt d*(degree ε d:ℝ)^7))^2=1000000*((d:ℝ)*(degree ε d:ℝ)^14) := by
      simp only [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),←pow_mul];ring
    rw [hpoly]
    linarith only [hE,h1]
  exact (h.1.1 i).trans ((mul_le_mul_of_nonneg_left he (by positivity)).trans hrate)


private theorem calibrated_deleted_pin_bias (hκ : exponent ε ≤ 1/45) :
    GaussianSampleGood (fun d (v : Fin (M d) → Fin d → ℝ) => ∀i,
      let H := source ε c (witness hε hu).size d
      let Z := erasePhysicalPair v i i
      |commonInversePinMean H v i-deletedConditionalPinMean H Z i|≤153600000*(d:ℝ)^(-(1/12):ℝ)) := by
  obtain ⟨ha,hc,_,hdel⟩ := pin_calibration hε hu fam
  let C := fun (d : ℕ) (i : Fin d) (Z : Fin (M d) → Fin d → ℝ) => pinCoefficientMatrix (source ε c (witness hε hu).size d) Z i
  have hC := receiver_test_good C (fun d i => measurable_pinCoefficientMatrix _ i)
  have hI := receiver_test_good (M:=M) (fun _ _ _ => 1) (fun _ _ _ _ => measurable_const)
  apply (((hI.and hC).and (calibrated_conditional_energy_good hε hu fam)).and
    ((hdel.and (tight_radius_good ha)).and (near_trial_gates ha))).mono
  filter_upwards [eventually_ge_atTop (1:ℕ),(degree_tendsto hu).eventually_ge_atTop 1,
    ha.aspect_range,feedback_dimensions ha,hc] with d hd hk hg hm h1 v ev i
  have hrate := (calibrated_pin_rates hu hκ hd).2
  let H := source ε c (witness hε hu).size d
  let Z := erasePhysicalPair v i i
  let A := (offdiagGram Z)⁻¹
  let Q := C d i Z
  let x := fun r => v r i
  have hdz : (0:ℝ)< d := Nat.cast_pos.mpr hd
  have hA : ‖A‖≤200 := (ev.2.1.1 i).2.1
  have hZ : rowEnergiesWithin Z 2 := by
    intro r
    calc
      _ ≤ sqRadius (v r) := by
        apply Finset.sum_le_sum;intro j _
        by_cases hj : j=i <;> simp [Z,erasePhysicalPair,hj,sq_nonneg]
      _ ≤ 2 := by
        have hh := (abs_le.mp (ev.2.1.2 r)).2
        have hz : 1≤(d:ℝ)^(1/3:ℝ) := Real.one_le_rpow (by exact_mod_cast hd) (by norm_num)
        linarith only [hh,inv_le_one_of_one_le₀ hz]
  have hT (R : Mat (M d)) : coefficientEnergy (receiverTensor Z A R)≤80000*receiverMass R := by
    apply (receiverTensor_energy Z A R hZ).trans
    have hR : 0≤ receiverMass R := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    apply mul_le_mul_of_nonneg_right _ hR
    have hsq := pow_le_pow_left₀ (norm_nonneg A) hA 2
    linarith only [hsq]
  have hI' : 1+coefficientEnergy (receiverTensor Z A 1)≤300^2*((d:ℝ)^2*1^2) := by
    have hle := hT 1
    rw [receiverMass_one] at hle
    have hm' : (M d:ℝ)≤(d:ℝ)^2 := by exact_mod_cast hm.2.1
    have hlow : 1≤(d:ℝ)^2 := one_le_pow₀ (by exact_mod_cast hd)
    linarith only [hle,hm',hlow]
  have hJ := (ev.1.1.1 i).trans (mul_le_mul_of_nonneg_left hI' (by positivity))
  have hsI : Real.sqrt (hilbertEnergy (receiverTensor Z A 1) x)≤300*(d:ℝ)^(5/8:ℝ) := by
    simpa only [mul_one] using test_sqrt_bound hd 2 (5/8) (by norm_num) hJ (by norm_num) (by norm_num)
  have hreg : ∀τ∈H.support,τ.RegularColumns := fun τ hτ => InitialRootedWick.horizontal_source_regularColumns
    (horizontalSpace_support (properHorizontalPolynomial_mem_horizontalSpace _ _ _ (retained_support_proper _ _ _ _ h1)) τ hτ)
  let : Nonempty (Fin (M d)) := ⟨⟨0,hm.2.2⟩⟩
  have hE := ev.1.2 i (1:Mat (M d))
  simp only [one_mulVec,norm_one,one_pow,mul_one] at hE
  have hQ := (coefficient_energy_of_restored_mean H hreg Z i).trans hE
  change 2*(d:ℝ)⁻¹^2*receiverMass Q≤10*((d:ℝ)*(degree ε d:ℝ)^14) at hQ
  have hQ' : receiverMass Q≤5*((d:ℝ)^3*(degree ε d:ℝ)^14) := by
    have hh := mul_le_mul_of_nonneg_left hQ (sq_nonneg (d:ℝ))
    have he : (d:ℝ)^2*((2*(d:ℝ)⁻¹^2)*receiverMass Q)=2*receiverMass Q := by field_simp
    rw [he] at hh
    linarith only [hh]
  have hU : 1+coefficientEnergy (receiverTensor Z A Q)≤1000^2*((d:ℝ)^3*((degree ε d:ℝ)^7)^2) := by
    have hk' : (1:ℝ)≤ degree ε d := by exact_mod_cast hk
    have hlow : 1≤(d:ℝ)^3*(degree ε d:ℝ)^14 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast hd)) (one_le_pow₀ hk')
    linarith only [hT Q,hQ',hlow]
  have hJ' := (ev.1.1.2 i).trans (mul_le_mul_of_nonneg_left hU (by positivity))
  have hsC : Real.sqrt (hilbertEnergy (receiverTensor Z A Q) x)≤1000*(d:ℝ)^(9/8:ℝ)*(degree ε d:ℝ)^7 :=
    test_sqrt_bound hd 3 (9/8) (by norm_num) hJ' (by norm_num) (by positivity)
  have htr := trace_update_bound (offdiagGram v) (offdiagGram Z) Z x Q
    (isUnit_det_of_mp_window hg.1 hg.2 ev.2.2.1) (ev.2.1.1 i).1 (offdiagGram_posSemidef Z)
    (offdiagGram_isSymm v) (offdiagGram_eq_singleColumn_update v i)
  have he : deletedConditionalPinMean H Z i=(2*(d:ℝ)⁻¹^2)*∑r,(A *ᵥ (fun s => Q s r)) r := by
    unfold deletedConditionalPinMean deletedConditionalWeight
    congr 1
    apply Finset.sum_congr rfl;intro r _
    rw [←Pi.sub_apply,←mulVec_sub]
    rfl
  change |commonInversePinMean H v i-deletedConditionalPinMean H Z i|≤_
  rw [he,show commonInversePinMean H v i=(2*(d:ℝ)⁻¹^2)*∑r,((offdiagGram v)⁻¹ *ᵥ fun s => Q s r) r by rfl,←mul_sub,abs_mul,
    abs_of_nonneg (by positivity : 0≤2*(d:ℝ)⁻¹^2)]
  apply (mul_le_mul_of_nonneg_left htr (by positivity)).trans (le_trans _ hrate)
  gcongr


/-- For the true restored source and the Gram inverse with column i deleted,
the centered diagonal pin is uniformly O(d^(-1/12)) on each calibrated sample. -/
theorem calibrated_restored_source_deleted_pin (hκ : exponent ε ≤ 1/45) :
    GaussianSampleGood (fun d (v : Fin (M d) → Fin d → ℝ) => ∀i,
      let H := source ε c (witness hε hu).size d
      let q := fun j => centeredColumnSquare d (fun r => v r j) ⬝ᵥ
        deletedConditionalWeight H (erasePhysicalPair v j j) j (fun r => v r j)
      |centerPin q i| ≤ 307456200*(d:ℝ)^(-(1/12):ℝ)) := by
  apply (((calibrated_deleted_pin_fluctuation hε hu fam hκ).and (calibrated_deleted_pin_bias hε hu fam hκ)).and
    (calibrated_common_inverse_pin hε hu hκ fam)).mono
  filter_upwards [eventually_ge_atTop (1:ℕ)] with d hd v h i
  let H := source ε c (witness hε hu).size d
  let q := fun j => centeredColumnSquare d (fun r => v r j) ⬝ᵥ
    deletedConditionalWeight H (erasePhysicalPair v j j) j (fun r => v r j)
  let a := commonInversePinMean H v
  let R := (d:ℝ)^(-(1/12):ℝ)
  have hq (j : Fin d) : |(q-a) j| ≤ 153728000*R := by
    let b := deletedConditionalPinMean H (erasePhysicalPair v j j) j
    have h1 : |q j-b| ≤ 128000*R := h.1.1 j
    have h2 : |a j-b| ≤ 153600000*R := h.1.2 j
    rw [abs_sub_comm] at h2
    exact (abs_sub_le (q j) b (a j)).trans ((add_le_add h1 h2).trans_eq (by ring))
  have hh := center_pin_bound hd (q-a) _ hq i
  rw [centerPin_sub,Pi.sub_apply] at hh
  have hb : |centerPin a i| ≤ 200*R := h.2 i
  change |centerPin q i| ≤ 307456200*R
  calc _ = |centerPin q i-centerPin a i+centerPin a i| := by rw [sub_add_cancel]
       _ ≤ _ := (abs_add_le _ _).trans ((add_le_add hh hb).trans_eq (by ring))

end EllipsoidFitting.Roadmap.VerticalPolynomial
