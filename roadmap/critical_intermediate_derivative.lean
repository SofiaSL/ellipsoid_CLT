import roadmap.critical_intermediate_single_response

/-! The occupied derivative in the calibrated kernel remainder can use the
exact off-diagonal Gram inverse with operator error at most 2/d^9. Trace
removal doubles this error when the signed newest-root response is retained. -/

open Filter Topology MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.VerticalPolynomial

open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof RemainingScaffold
  Quantitative.polynomialWitness HorizontalMPEvolution VerticalLongFiniteCoefficients
  VerticalLongNormalOccupied CompressedLiftGram MPInverse WrapTelescope MPInsertion
  MPInsertion.GaussianIBP

open private near_trial_gates from roadmap.critical_window_construction
open private kernel_sub_receiver from proof.polynomial.vertical.propagated_constraints

/-- The finite MP prefix of the initial derivative differs from its true
Gram-inverse receiver by at most 2/d^9 on either calibrated sample. -/
theorem calibrated_derivative_inverse_good {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hκ : exponent ε ≤ 1/45) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let H := source ε c (witness hε hu).size d
      QFBound (sourceDerivativeInitialRawResponse H v (aspect d (m d)) ⌈1280*Real.log (d:ℝ)⌉₊ -
        derivativeInverseReceiver H v) (2/(d:ℝ)^9)) := by
  let C := 45*(witnessCutoff+1)+10
  let A := 256*C^2*(4*C)^2*15^2*5^2
  have ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) := by
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (witness hε hu).endpointPrimalAdmissible
    · exact (witness hε hu).endpointDualAdmissible
  let E := fun d (v : Fin (m d) → Fin d → ℝ) =>
    ∑ r,(sourceDerivativeInitialCoordinates (source ε c (witness hε hu).size d) v r)^2
  have hz := (pow_div_dimension hu 10 (t:=2) (by push_cast;linarith only [hκ])).trans_tendsto
    (quadraticDegree.slack_tendsto (degree_tendsto hu))
  have hlim := hz.const_mul A
  simp only [mul_zero,Real.rpow_ofNat] at hlim
  have hE : GaussianSampleGood (fun d v => E d v ≤ (d:ℝ)^2) := by
    apply feedback_good_of_rate (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hlim)
    filter_upwards [ProfileEscape.calibrated_profile_inputs hε hu fam,(degree_tendsto hu).eventually_ge_atTop 1]
      with d ⟨hd,_,_,hp,hcost,hmass,_⟩ hk
    let k : ℝ := degree ε d
    let D := 12*degree ε d+2
    let S := (witness hε hu).size d
    let V := 3*(D*S)+1
    let H := source ε c (witness hε hu).size d
    let f := retained (c d) (degree ε d) D S
    let μ := gaussianSample d (m d)
    have hd0 : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
    obtain ⟨hD,_,hV,_⟩ := calibrated_coordinate_dimensions (N:=0) hε hu hk (Nat.zero_le _)
    change (D:ℝ)+1 ≤ 15*k at hD
    change (V:ℝ)+1 ≤ C*k^2 at hV
    have h4V : 4*(V:ℝ)+1 ≤ (4*C)*k^2 := by linarith only [hV]
    have hH : H ∈ horizontalSpace := properHorizontalPolynomial_mem_horizontalSpace _ _ _ hp
    have hi : Integrable (E d) μ := integrable_finsetSum _ fun r _ =>
      ((sourceDerivativeInitialCoordinates_isPolyFn H hH r).pow 2).integrable
    have hM : (∫ v,E d v ∂μ) ≤ A*k^10 := by
      apply (derivative_coordinates_energy hd (γ:=aspect d (m d)) (by unfold aspect;positivity)
        (by unfold aspect;exact le_of_eq (by ring)) f hp hcost hmass
        (activationCoefficients (degree ε d)) (activationCoefficients_abs_le _)).trans
      change 256*(V+1:ℝ)^2*(4*V+1:ℝ)^2*(D+1:ℝ)^2*5^2 ≤ _
      calc
        _ ≤ 256*(C*k^2)^2*((4*C)*k^2)^2*(15*k)^2*5^2 := by gcongr
        _ = _ := by dsimp only [A];ring
    apply ((hi.div_const ((d:ℝ)^2)).measure_le_integral
      (.of_forall fun _ => div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
      (fun _ hx => (one_le_div (sq_pos_of_pos hd0)).mpr (le_of_not_ge (show ¬ E d _ ≤ _ from hx)))).trans
    rw [integral_div]
    exact ENNReal.ofReal_le_ofReal ((div_le_div_of_nonneg_right hM (sq_nonneg _)).trans_eq (by ring))
  apply ((near_trial_gates ha).and hE).mono
  filter_upwards [eventually_rawPrimitivePrefix_sub_inverse_le 1280 (by norm_num),
    eventually_cap_near_optimal (κ:=1280) hu (by norm_num),ha.aspect_range,eventually_ge_atTop (1:ℕ)]
    with d htail hcap hg hd v ⟨hG,he⟩
  let N := ⌈1280*Real.log (d:ℝ)⌉₊
  have hd0 : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have hcut : mpLongInverseCap 1280 d (N+1)-2+1 = N := by
    change max (N+1) N-2+1=N
    have hN : 2 ≤ N := hcap.2.1
    omega
  have ht := htail (m d) (N+1) (offdiagGram v) (aspect d (m d)) hg.1 hg.2 hG.1
  rw [hcut,Real.rpow_neg hd0.le,Real.rpow_ofNat] at ht
  dsimp only
  rw [sourceDerivativeInitialRawResponse_eq_prefix,sourceDerivativeInitial_eq_offdiagLift,
    offdiagLift_matrix_polynomial_intertwine,derivativeInverseReceiver,←map_sub,←Matrix.sub_mulVec]
  apply (offdiagLift_mulVec_qfBound_of_mp_window v hg.1 hg.2 hG.1 _ _
    (inv_nonneg.mpr (pow_nonneg hd0.le 10)) hd0.le ht (by simpa only [E,dotProduct,pow_two] using he)).mono
  exact le_of_eq (by field_simp)

/-- The exact derivative receiver and the signed newest-root response together
replace the finite derivative term in the trace-free kernel remainder. -/
theorem calibrated_kernel_sub_receiver_root_good {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hκ : exponent ε ≤ 1/45) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let H := source ε c (witness hε hu).size d
      let γ := aspect d (m d)
      let T := ⌈1280*Real.log (d:ℝ)⌉₊
      QFBound (verticalKernelRemainder v γ H -
        (verticalReceiverRemainder v γ H + verticalTraceFreePart (rootSingleCombinedRawResponse H v γ T)))
        (4/(d:ℝ)^9)) := by
  apply (calibrated_derivative_inverse_good hε hu hκ fam).mono
  filter_upwards [eventually_ge_atTop (1:ℕ)] with d hd v h
  dsimp only
  rw [← sub_sub, kernel_sub_receiver,← verticalTraceFreePart_sub,add_sub_cancel_right]
  exact (verticalTraceFreePart_qf hd h).mono (by ring_nf;exact le_rfl)

/-- A bound on the full signed newest-root response removes it from the
kernel-to-receiver comparison, at twice the root radius after trace removal. -/
theorem calibrated_kernel_sub_receiver_of_root {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hκ : exponent ε ≤ 1/45) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c) (r : ℕ → ℝ)
    (hr : GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      QFBound (rootSingleCombinedRawResponse (source ε c (witness hε hu).size d) v
        (aspect d (m d)) ⌈1280*Real.log (d:ℝ)⌉₊) (r d))) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let H := source ε c (witness hε hu).size d
      let γ := aspect d (m d)
      QFBound (verticalKernelRemainder v γ H - verticalReceiverRemainder v γ H)
        (2*(2/(d:ℝ)^9+r d))) := by
  apply ((calibrated_derivative_inverse_good hε hu hκ fam).and hr).mono
  filter_upwards [eventually_ge_atTop (1:ℕ)] with d hd v ⟨h,hroot⟩
  dsimp only
  rw [kernel_sub_receiver]
  exact verticalTraceFreePart_qf hd (h.add hroot)

end EllipsoidFitting.Roadmap.VerticalPolynomial
