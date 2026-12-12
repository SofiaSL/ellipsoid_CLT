import roadmap.critical_intermediate_column_moment
import roadmap.critical_intermediate_scalar_constant

/-! For the actual calibrated horizontal polynomial, eighth moments of the
masked quadratic probes control the maximum centered coefficient energy over
all physical columns. Its common-inverse conditional pin is O(d^(-1/12)). -/

open Filter Topology MeasureTheory Matrix
open scoped BigOperators Classical NNReal Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.VerticalPolynomial

open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof
  Quantitative.polynomialWitness PhysicalColumnLeverage GaussianLinearHilbertMoment
  MPInsertion.GaussianIBP HorizontalSpaceSupport GaussianPolynomialEnergy DoubleHitMoments
  VerticalLongNormalOccupied VerticalLongFiniteCoefficients RemainingScaffold.InitialUsedColumn
  CompressedLiftGram CompressedLiftGram.PolynomialDiagonal RadialRowDecoupling MPInverse
open private near_trial_gates from roadmap.critical_window_construction
open private trace_hilbert_bound from proof.polynomial.vertical.coefficient_threshold

private theorem calibrated_pair_budget {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∃ A : ℝ,0 ≤ A ∧ ∀ᶠ d : ℕ in atTop, ∀ i j : Fin d,i ≠ j →
      let H := source ε c (witness hε hu).size d
      (∫ v : Fin (m d) → Fin d → ℝ,(∫x,receiverMass (centeredPairResponse H v i j x)
        ∂iidGaussian (Fin (m d)) (d:ℝ≥0)⁻¹) ∂gaussianSample d (m d)) ≤
        A*(d:ℝ)*(degree ε d:ℝ)^16 := by
  let C : ℝ := 45*(witnessCutoff+1)+10
  let A := C^2*131072*(4*C)^5*15^2*5^2
  have hC : 0 < C := by dsimp only [C];linarith only [witnessCutoff_pos]
  have hA : 0 ≤ A := by dsimp only [A];positivity
  refine ⟨2*A,by positivity,?_⟩
  have ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) := by
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (witness hε hu).endpointPrimalAdmissible
    · exact (witness hε hu).endpointDualAdmissible
  filter_upwards [ha.aspect_range,feedback_dimensions ha, ProfileEscape.calibrated_profile_inputs hε hu fam,
    (degree_tendsto hu).eventually_ge_atTop 1,eventually_ge_atTop (2:ℕ)]
    with d hg hdim ⟨hd,_,_,hp,hcost,hmass,_⟩ hk hd2 i j hij
  let D := 12*degree ε d+2
  let S := (witness hε hu).size d
  let V := 3*(D*S)+1
  let k : ℝ := degree ε d
  let f := retained (c d) (degree ε d) D S
  let H := source ε c (witness hε hu).size d
  have hH : H ∈ horizontalSpace := properHorizontalPolynomial_mem_horizontalSpace _ _ _ hp
  have hreg := fun τ hτ => InitialRootedWick.horizontal_source_regularColumns (horizontalSpace_support hH τ hτ)
  obtain ⟨hD,_,hV,hW⟩ := calibrated_coordinate_dimensions (N:=0) hε hu hk (Nat.zero_le _)
  change (D:ℝ)+1 ≤ 15*k at hD
  change (V:ℝ)+1 ≤ C*k^2 at hV
  change (V:ℝ)+0+2 ≤ C*k^2 at hW
  have hcal : (m d:ℝ)/(d:ℝ)^2 ≤ aspect d (m d)/2 := by unfold aspect; exact le_of_eq (by ring)
  have hh := measured_input_third_energy (D:=D) hd hdim.2.1 (le_trans (by norm_num) hg.1)
    (hg.2.trans (by norm_num)) hcal f hp hcost hmass (activationCoefficients (degree ε d))
    (activationCoefficients_abs_le _) none (T:=0) (by decide)
  change fieldEnergy (gradientFamily (gradientFamily (gradientFamily (measuredInputRow (d:=d) (m:=m d) (sourceMap H none))))) ≤ _ at hh
  rw [sourceMap_none] at hh
  have he : fieldEnergy (gradientFamily (gradientFamily (gradientFamily (measuredInputRow (d:=d) (m:=m d) H)))) ≤ A*(d:ℝ)^4*k^16 := by
    apply hh.trans
    change (V+1:ℝ)^2*(131072*(d:ℝ)^4*(4*(V+0+2:ℝ))^5*(D+1:ℝ)^2*5^2) ≤ _
    calc _ ≤ (C*k^2)^2*(131072*(d:ℝ)^4*(4*(C*k^2))^5*(15*k)^2*5^2) := by gcongr
         _ = _ := by dsimp only [A];ring
  have hd0 : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have htotal := (coefficient_refresh_energy (m:=m d) hd H hreg).trans
    (mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hd0.le))
  rw [total_refresh_energy_eq hd H hreg i j hij] at htotal
  have hd2' : (2:ℝ) ≤ d := by exact_mod_cast hd2
  apply (centered_pair_mean_energy_le_refresh H hreg hij).trans
  apply (mul_le_mul_iff_right₀ (show 0 < (d:ℝ)*((d:ℝ)-1) by positivity [show 0 < (d:ℝ)-1 by linarith])).mp
  have heq : (d:ℝ)⁻¹*(A*(d:ℝ)^4*k^16) = A*(d:ℝ)^3*k^16 := by field_simp
  rw [heq] at htotal
  exact htotal.trans (by nlinarith only [mul_nonneg (sub_nonneg.mpr hd2') (by positivity : 0 ≤ A*(d:ℝ)^2*k^16)])

/-- Uniform centered coefficient-mass bound at degree exponent one forty-fifth,
using only second moments of the random exterior environment. -/
theorem calibrated_centered_coefficient_mass {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hκ : exponent ε ≤ 1/45) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ∀ i,receiverMass (centeredSourceCoefficient (source ε c (witness hε hu).size d) v i) ≤ (d:ℝ)^(11/6:ℝ)) := by
  obtain ⟨A,hA,hpair⟩ := calibrated_pair_budget hε hu fam
  let C : ℝ := 45*(witnessCutoff+1)+10
  let L := 4*(2*C)^4*1024*(4*A)*2^24
  have hC : 0 < C := by dsimp only [C];linarith only [witnessCutoff_pos]
  have ht := ((tendsto_rpow_neg_atTop (by norm_num : 0 < (1/20:ℝ))).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul L
  apply feedback_good_of_rate (by simpa only [mul_zero,ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ht)
  filter_upwards [hpair,ProfileEscape.calibrated_profile_inputs hε hu fam,(degree_tendsto hu).eventually_ge_atTop 1]
    with d hpair ⟨hd,_,_,hp,hcost,_,_⟩ hk
  let H := source ε c (witness hε hu).size d
  let k : ℝ := degree ε d
  let D := 12*degree ε d+2
  let S := (witness hε hu).size d
  let N := 3*(D*S)+1
  let p := sparseRootRate N
  have hd0 : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have hd1 : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hH : H ∈ horizontalSpace := properHorizontalPolynomial_mem_horizontalSpace _ _ _ hp
  have hs (τ : FramedShape) (hτ : τ ∈ H.support) : τ.RegularColumns ∧ τ.interior+2≤ N := by
    have h := properHorizontalPolynomial_support_vertexCount (activationCoefficients (degree ε d)) D _ S hcost τ hτ
    change τ.squares+(τ.interior+2) ≤ N at h
    exact ⟨InitialRootedWick.horizontal_source_regularColumns (horizontalSpace_support hH τ hτ),by omega⟩
  obtain ⟨hpp,hpu⟩ := sparseRootRate_bounds N
  have hM := maskedSquareResponse_estimate (m:=m d) hd H N hs p 2 (A*(d:ℝ)*k^16)
    hpp.ne' (sub_pos.mpr hpu).ne' (by norm_num) (by positivity) (fun _ h => mask_multiplier_le_two h) hpair
  have hf := masked_coefficient_fourth_failure hd H hpp hpu.le _ hM (ρ:=(d:ℝ)^(11/6:ℝ)) (Real.rpow_pos_of_pos hd0 _)
  apply hf.trans (ENNReal.ofReal_le_ofReal ?_)
  obtain ⟨_,_,hN,_⟩ := calibrated_coordinate_dimensions (N:=0) hε hu hk (Nat.zero_le _)
  change (N:ℝ)+1 ≤ C*k^2 at hN
  have hinv : (p^2)⁻¹^2 ≤ (2*C)^4*k^8 := by
    change ((1/(2*((N:ℝ)+1)))^2)⁻¹^2 ≤ _
    simp only [one_div,inv_pow,inv_inv,←pow_mul]
    apply (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hN (by norm_num : (0:ℝ) ≤ 2)) 4).trans_eq
    ring
  have h24 : k^24 ≤ 2^24*(d:ℝ)^(24/45:ℝ) := calc
    _ ≤ (2*(d:ℝ)^exponent ε)^24 := pow_le_pow_left₀ (Nat.cast_nonneg _) (degree_bounds hu hd).2 _
    _ ≤ _ := by
      rw [mul_pow,←Real.rpow_mul_natCast hd0.le]
      apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hd1 (by push_cast;linarith only [hκ])) (by positivity)
  let B := 4*(2*C)^4*1024*(4*A)
  have hB : 0 ≤ B := by dsimp only [B];positivity
  have hsqrt : Real.sqrt (Real.sqrt (d:ℝ)) = (d:ℝ)^(1/4:ℝ) := by
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,←Real.rpow_mul hd0.le]
    norm_num
  change 4*(p^2)⁻¹^2*(Real.sqrt (Real.sqrt (d:ℝ))*1024*(2^2*(A*d*k^16)))/(d:ℝ)^(11/6:ℝ) ≤ _
  rw [hsqrt]
  calc
    _ ≤ 4*((2*C)^4*k^8)*((d:ℝ)^(1/4:ℝ)*1024*(2^2*(A*d*k^16)))/(d:ℝ)^(11/6:ℝ) := by gcongr
    _ = B*((d:ℝ)^(1/4:ℝ)*d/(d:ℝ)^(11/6:ℝ))*k^24 := by dsimp only [B];ring
    _ ≤ B*((d:ℝ)^(1/4:ℝ)*d/(d:ℝ)^(11/6:ℝ))*(2^24*(d:ℝ)^(24/45:ℝ)) := by gcongr
    _ = L*(d:ℝ)^(-(1/20:ℝ)) := by
      rw [←Real.rpow_add_one hd0.ne',←Real.rpow_sub hd0]
      rw [show B*(d:ℝ)^(1/4+1-11/6:ℝ)*(2^24*(d:ℝ)^(24/45:ℝ)) =
        L*((d:ℝ)^(1/4+1-11/6:ℝ)*(d:ℝ)^(24/45:ℝ)) by dsimp only [B,L];ring,←Real.rpow_add hd0]
      norm_num

/-- Every centered common-inverse pin on the actual sample is at most
200 d^(-1/12). The inverse and coefficient matrix use the same sample. -/
theorem calibrated_common_inverse_pin {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hκ : exponent ε ≤ 1/45) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) => ∀i,
      |centerPin (commonInversePinMean (source ε c (witness hε hu).size d) v) i| ≤ 200*(d:ℝ)^(-(1/12:ℝ))) := by
  have ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) := by
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (witness hε hu).endpointPrimalAdmissible
    · exact (witness hε hu).endpointDualAdmissible
  apply ((calibrated_centered_coefficient_mass hε hu hκ fam).and (near_trial_gates ha)).mono
  filter_upwards [eventually_ge_atTop (1:ℕ),feedback_dimensions ha,ha.aspect_range]
    with d hd hdim hg v h i
  have hd0 : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have hm : Real.sqrt (m d:ℝ) ≤ d := Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _,by exact_mod_cast hdim.2.1⟩
  have hc : Real.sqrt (receiverMass (centeredSourceCoefficient (source ε c (witness hε hu).size d) v i)) ≤ (d:ℝ)^(11/12:ℝ) := by
    apply Real.sqrt_le_iff.mpr ⟨by positivity,(h.1 i).trans_eq ?_⟩
    rw [←Real.rpow_mul_natCast hd0.le];norm_num
  rw [center_common_inverse_mean,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*(d:ℝ)⁻¹^2)]
  apply (mul_le_mul_of_nonneg_left (trace_hilbert_bound _ _) (by positivity)).trans
  calc
    _ ≤ (2*(d:ℝ)⁻¹^2)*((d:ℝ)*100*(d:ℝ)^(11/12:ℝ)) := by
      gcongr
      exact norm_inverse_le_of_mp_window hg.1 hg.2 h.2.1
    _ = 200*((d:ℝ)⁻¹*(d:ℝ)^(11/12:ℝ)) := by field_simp;ring
    _ = _ := by rw [←Real.rpow_neg_one,←Real.rpow_add hd0];norm_num

end EllipsoidFitting.Roadmap.VerticalPolynomial
