import roadmap.critical_vertical_path_mean
import proof.polynomial.mixed

/-! The scalar part of the critical vertical estimate can be tested on the native signed
graph matrices. The compressed diagonal cancels exactly in the projected-identity
pairing. The finite response and inverse approximation cost any positive power of d. -/

open Filter Topology MeasureTheory Matrix Asymptotics
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.VerticalPolynomial

open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof RemainingScaffold
  Quantitative.polynomialWitness GramRankOne MPInverse CompressedLiftGram ProjectedIdentityFeedback
  VerticalRawEvaluation HorizontalMPEvolution VerticalLongFiniteCoefficients

open private inverse_gates from roadmap.critical_vertical_polynomial
open private near_trial_gates near_finite_dimensions from roadmap.critical_window_construction
open private abs_pair_le pair_smul_right from roadmap.critical_vertical_scalar_polynomial

variable {d m : ℕ}

/-- Coefficient, upper variance and cost bounds for native vertical sources on either
calibrated sample at every positive internal slack below one half. -/
theorem calibrated_native_inputs {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    let S := (witness hε hu).size
    ∀ᶠ d : ℕ in atTop, 0 < d ∧ c d 1 = 0 ∧
      leadingVariance (aspect d (m d)) (retainedWith ε c S d) ≤ 1 ∧
      FiniteForcing.costMoment (aspect d (m d)) (retainedWith ε c S d) ≤ 300000000 := by
  intro S
  let P := witness hε hu
  have hM := RetainedCost.calibrated_second_cost P.toWitnessGeometry
  rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · filter_upwards [eventually_gt_atTop (0:ℕ),P.eventually_primal_coefficients,
      P.eventually_primal_variance,hM] with d hd hc hv hm
    exact ⟨hd,hc.1,hv.2,hm.1⟩
  · filter_upwards [eventually_gt_atTop (0:ℕ),P.eventually_dual_coefficients,
      P.eventually_dual_variance,hM] with d hd hc hv hm
    exact ⟨hd,hc.1,hv.2,hm.2⟩

/-- The finite native graph receiver uses only injectively labeled source words and
their wrapped stems. -/
noncomputable def nativeReceiver (v : Fin m → Fin d → ℝ) (γ : ℝ) (H : FramedCombination) : Mat d :=
  rawVerticalLeading v γ ⌈1280*Real.log (d:ℝ)⌉₊ H + ((1-γ)⁻¹*γ) • evaluateFramed v H

private theorem offdiag_projected_pair (v : Fin m → Fin d → ℝ)
    (hG : IsUnit (offdiagGram v).det) (hM : IsUnit (gramMatrix v).det)
    (X : Mat d) (hX : X.trace = 0) :
    frobInner (projPerp v (1:Mat d)) (offdiagInverseProjection v X) =
      frobInner (projPerp v (1:Mat d)) X := by
  have hoff : (offdiagInverseProjection v X).trace = 0 := by
    change (offdiagLift v _).trace = 0
    simp [Matrix.trace,Matrix.diag,offdiagLift_apply,SeedAlgebra.seedOffDiag]
  rw [projPerp_apply]
  simp only [frobInner_comm (1-projS v (1:Mat d)) _,frobInner_sub_right,frobInner_one_right,
    hX,hoff,frobInner_comm _ (projS v (1:Mat d)),frobInner_projS_comm v hM,
    offdiagInverseProjection_full_projection v hG]

/-- Exact comparison with the two corrections already bounded in the vertical reduction.
The test on the full projected lift diagonal produces minus the original source pairing. -/
theorem native_pair_error_identity (v : Fin m → Fin d → ℝ)
    (hG : IsUnit (offdiagGram v).det) (hM : IsUnit (gramMatrix v).det)
    (γ : ℝ) (H : FramedCombination) (hH : H ∈ horizontalSpace) :
    let Y := projPerp v (1:Mat d)
    let F := finiteCoefficientRawResponse H v γ ⌈1280*Real.log (d:ℝ)⌉₊
    frobInner Y (nativeReceiver v γ H) -
      frobInner Y (collisionConvolution v γ H+(1-γ)⁻¹ • evaluateFramed v H) =
      frobInner Y (rawVerticalError v γ H - verticalSignedCollisionError v γ H) + frobInner Y F := by
  intro Y F
  let X := evaluateFramed v H
  have hproj : frobInner Y (projS v X) = 0 := by
    rw [frobInner_comm]; exact frobInner_projS_projPerp v hM _ _
  have hoff := offdiag_projected_pair v hG hM X (VerticalMPCollision.evaluateFramed_trace_eq_zero v H)
  have hD : frobInner Y (projPerp v (offdiagInverseLiftDiagonal v X)) = -frobInner Y X := by
    rw [←projS_sub_offdiagInverseProjection v hG hM X,frobInner_sub_right,hproj]
    change _ - frobInner (projPerp v (1:Mat d)) (offdiagInverseProjection v X) = _
    rw [hoff,zero_sub]
  have he := actual_horizontalRawMPError_eq_finite_add_remainder H hH v γ ⌈1280*Real.log (d:ℝ)⌉₊
  change _ = F + collisionConvolution v γ H at he
  simp only [nativeReceiver,rawVerticalError,verticalSignedCollisionError,corrPrimal,LinearMap.smul_apply,
    LinearMap.sub_apply,LinearMap.id_apply,he,frobInner_sub_right,frobInner_add_right,pair_smul_right]
  change _ = _ + ((1-γ)⁻¹*(γ*frobInner Y X - frobInner Y (projS v X))) -
    (_ - (1-γ)⁻¹*frobInner Y (projPerp v (offdiagInverseLiftDiagonal v X))) + _
  rw [hproj,hD]
  dsimp only [X]; ring

/-- The difference of the two signed scores is bounded by any positive power uniformly
on either calibrated schedule, without a transverse estimate. -/
theorem native_pair_error_good_all_slacks {ε η : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hη : 0 < η) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let γ := aspect d (m d)
      let H := source ε c (witness hε hu).size d
      let Y := projPerp v (1:Mat d)
      |frobInner Y (nativeReceiver v γ H) -
        frobInner Y (collisionConvolution v γ H+(1-γ)⁻¹ • evaluateFramed v H)| ≤
          10^11*(d:ℝ)^η) := by
  let P := witness hε hu
  let S := P.size
  have ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) := by
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact P.endpointPrimalAdmissible
    · exact P.endpointDualAdmissible
  have hinputs := calibrated_native_inputs hε hu fam
  have hc := hinputs.mono (fun d h => h.2.1)
  have hv := hinputs.mono (fun d h => h.2.2.1)
  have hsize := witness_size_le hε hu
  have hI : GaussianSampleGood (m:=m) (fun d v => QFBound
      (rawVerticalError v (aspect d (m d)) (source ε c S d) -
        verticalSignedCollisionError v (aspect d (m d)) (source ε c S d)) (nearInverseRadius ε d)) := by
    have hi : (fun d : ℕ => (degree ε d : ℝ)/(d:ℝ)) =o[atTop] inverseDegreeCube (degree ε) := by
      simpa only [pow_one, Real.rpow_one] using pow_div_dimension hu 1 (t:=1)
        (by unfold exponent; push_cast; linarith)
    have ht := (hi.trans_tendsto (quadraticDegree.slack_tendsto (degree_tendsto hu))).const_mul 31
    apply feedback_good_of_rate (by simpa only [mul_zero,ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ht)
    exact vertical_inverse_near_optimal hε hu S _ hsize c ha hc hv
  have hF := FiniteForcing.response_good (show 0 < 2*η by positivity) ha (degree ε) S (retainedWith ε c S)
    (by norm_num : (0:ℝ) ≤ 300000000) (by
      filter_upwards [hinputs] with d h
      have hm := h.2.2.1
      unfold retainedWith at hm
      rw [retained_leadingVariance_eq _ _ _ _ h.2.1] at hm
      exact ⟨retained_support_proper _ _ _ _ h.2.1,retained_support_cost _ _ _ _,hm,h.2.2.2⟩)
    (near_finite_dimensions hε hu S _ hsize)
  apply (((hI.and hF).and (near_trial_gates ha)).and (inverse_gates ha)).mono
  filter_upwards [ha.aspect_range,feedback_dimensions ha,hc,eventually_ge_atTop (1:ℕ)] with d hg hm hc hd v h
  obtain ⟨⟨⟨hI,hF⟩,hgate⟩,hinv⟩ := h
  let γ := aspect d (m d)
  let H := source ε c S d
  let Y := projPerp v (1:Mat d)
  have hd1 : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd1
  have hG := isUnit_det_of_mp_window hg.1 hg.2 hgate.1
  have hM := (gramMatrix_inv_eq_rankOne (by omega : d ≠ 0) v
    (isUnit_det_of_mp_window hg.1 hg.2 hinv.1)).1
  have hY := (WishartProjection.frob_projected_identity_le_wishartStatistic hm.2.2.ne' v hM).trans hinv.2.1
  have hpair (A : Mat d) (r : ℝ) (hr : 0 ≤ r) (hh : QFBound A r) :
      |frobInner Y A| ≤ 64 * (Real.sqrt d*r) := by
    apply abs_pair_le (by norm_num) (by positivity) (by norm_num; exact hY)
    simpa only [mul_pow,Real.sq_sqrt (Nat.cast_nonneg d)] using
      MiddleTailSourceVariance.frob_le_dim_of_qfBound hh hr
  have hH : H ∈ horizontalSpace := properHorizontalPolynomial_mem_horizontalSpace _ _ _
    (retained_support_proper _ _ _ _ hc)
  change |frobInner Y (nativeReceiver v γ H)-_| ≤ _
  rw [native_pair_error_identity v hG hM γ H hH]
  apply (abs_add_le ..).trans
  have hk : (degree ε d:ℝ) ≤ 2*Real.sqrt d := by
    rw [Real.sqrt_eq_rpow]
    apply (degree_bounds hu hd).2.trans
    gcongr
    unfold exponent; linarith
  have hi : Real.sqrt d * nearInverseRadius ε d ≤ 800000000 := by
    unfold nearInverseRadius
    rw [mul_div_assoc',←mul_div_assoc,div_le_iff₀ hd0]
    nlinarith only [mul_le_mul_of_nonneg_left hk (Real.sqrt_nonneg (d:ℝ)), Real.sq_sqrt hd0.le]
  have hf : Real.sqrt d * (d:ℝ)^(-(1/2-2*η/2)) = (d:ℝ)^η := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_add hd0]; congr 1; ring
  have h₁ := hpair _ _ (by unfold nearInverseRadius; positivity) hI
  have h₂ := hpair _ _ (Real.rpow_nonneg hd0.le _) hF
  rw [hf] at h₂
  change |frobInner Y (rawVerticalError v γ H-verticalSignedCollisionError v γ H)| +
    |frobInner Y (finiteCoefficientRawResponse H v γ ⌈1280*Real.log (d:ℝ)⌉₊)| ≤ _
  change |frobInner Y (rawVerticalError v γ H-verticalSignedCollisionError v γ H)| ≤ _ at h₁
  change |frobInner Y (finiteCoefficientRawResponse H v γ ⌈1280*Real.log (d:ℝ)⌉₊)| ≤ _ at h₂
  nlinarith only [h₁,h₂,hi,Real.one_le_rpow hd1 hη.le]

theorem native_pair_error_good {ε η : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hs : ε ≤ 1/4)
    (hη : 0 < η) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let γ := aspect d (m d)
      let H := source ε c (witness hε hu).size d
      let Y := projPerp v (1:Mat d)
      |frobInner Y (nativeReceiver v γ H) -
        frobInner Y (collisionConvolution v γ H+(1-γ)⁻¹ • evaluateFramed v H)| ≤
          10^11*(d:ℝ)^η) := by
  clear hs
  exact native_pair_error_good_all_slacks hε hu hη fam

open VerticalTailVariance

/-- The native wrapped graph sum has uniformly bounded leading variance at every cap.
The coefficient of each path carries the geometric damping of its stem length. -/
theorem raw_graph_variance {K D N : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) (hu : γ ≤ 3/4)
    (f : DerivationTree →₀ ℝ) (hf : ∀ t ∈ f.support, Cactus.Proper t)
    (hm : orderedMass γ f ≤ 1)
    (hc : (∑ j : Fin (D+1), activationCoefficients K j.val^2) ≤ 4) :
    ∃ g : DerivationTree →₀ ℝ, leadingVariance γ g ≤ 512^2 ∧
      ∀ {d m : ℕ} (v : Fin m → Fin d → ℝ), evaluate v g =
        rawVerticalLeading v γ N (properHorizontalPolynomial (activationCoefficients K) D f) := by
  let b := nonconstantCoefficients (activationCoefficients K)
  let g := ∑ l ∈ Finset.range (N+1), rawPathCutMultiplier γ N l • pathLevel b D f l
  have hb1 : b 1 = 0 := by simp [b]
  have hcoeff : (∑ j : Fin (D+1), b j.val^2) ≤ (2:ℝ)^2 :=
    (nonconstant_square_sum_le (activationCoefficients K) D).trans (by norm_num; exact hc)
  have hlevel (l : ℕ) : Real.sqrt (leadingVariance γ (pathLevel b D f l)) ≤ 2*(7/8:ℝ)^l := by
    have h := (leadingVariance_le _ (pathLevel_support_proper b hb1 D f hf l) hγ).trans
      (pathLevel_mass_le γ hγ b D f hm l)
    have hpow : γ^(l+1) ≤ ((7/8:ℝ)^l)^2 := calc
      _ ≤ γ^l := pow_le_pow_of_le_one hγ (by linarith) (by omega)
      _ ≤ ((7/8:ℝ)^2)^l := pow_le_pow_left₀ hγ (by linarith) _
      _ = _ := by rw [←pow_mul,Nat.mul_comm,pow_mul]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,h.trans ?_⟩
    rw [mul_pow,mul_comm ((2:ℝ)^2)]
    exact mul_le_mul hpow hcoeff (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  have hv : Real.sqrt (leadingVariance γ g) ≤ 512 := by
    apply (VarianceSeminorm.leadingVariance_sqrt_weighted_sum_le _ hγ _ _).trans
    calc
      _ ≤ ∑ l ∈ Finset.range (N+1), 64*(7/8:ℝ)^l := by
        apply Finset.sum_le_sum
        intro l _
        exact (mul_le_mul (VeryLongSeedTail.rawPathCutMultiplier_abs_le hγ hu N l)
          (hlevel l) (Real.sqrt_nonneg _) (by norm_num)).trans_eq (by ring)
      _ = 64*(∑ l ∈ Finset.Ico 0 (N+1), (7/8:ℝ)^l) := by rw [Nat.Ico_zero_eq_range,Finset.mul_sum]
      _ ≤ 64*((7/8:ℝ)^0/(1-7/8)) := mul_le_mul_of_nonneg_left
        (geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)) (by norm_num)
      _ = _ := by norm_num
  refine ⟨g,?_,?_⟩
  · simpa only [Real.sq_sqrt (leadingVariance_nonneg hγ g)] using
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hv 2
  · intro d m v
    simp only [g,map_sum,map_smul,evaluate_pathLevel v b hb1,b,nonconstantCoefficients_zero,
      zero_smul,zero_add,nonconstant_horizontal,rawVerticalLeading,LinearMap.sum_apply,LinearMap.smul_apply]

private theorem native_qf_good_all_slacks {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      QFBound (rawVerticalLeading v (aspect d (m d)) ⌈1280*Real.log (d:ℝ)⌉₊
        (source ε c (witness hε hu).size d)) (d:ℝ)) := by
  have ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) := by
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (witness hε hu).endpointPrimalAdmissible
    · exact (witness hε hu).endpointDualAdmissible
  have ht := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (512^2:ℝ)
  apply feedback_good_of_rate (by simpa only [mul_zero,ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ht)
  filter_upwards [calibrated_native_inputs hε hu fam,ha.aspect_range,
    (positiveLocalizedActivation_mass_tendsto.comp (degree_tendsto hu)).eventually_le_const
      (by norm_num : (1:ℝ) < 4)] with d h hg hm
  let S := (witness hε hu).size
  let f := retainedWith ε c S d
  let γ := aspect d (m d)
  have hc : ∑ j : Fin (12*degree ε d+2+1), activationCoefficients (degree ε d) j.val^2 ≤ 4 := by
    rw [←show (∑ j : Fin (12*degree ε d+2+1), primalActivationCoefficients (degree ε d) j.val^2) =
      (∑ j : Fin (12*degree ε d+2+1), activationCoefficients (degree ε d) j.val^2) by
        simp only [primalActivationCoefficients,neg_sq],primalActivationCoefficients_mass]
    exact hm
  have hmass := h.2.2.1
  unfold retainedWith at hmass
  rw [retained_leadingVariance_eq _ _ _ _ h.2.1] at hmass
  obtain ⟨g,hg',he⟩ := raw_graph_variance (N:=⌈1280*Real.log (d:ℝ)⌉₊)
    (by dsimp [γ]; linarith only [hg.1] : 0 ≤ γ) hg.2 f
    (retained_support_proper _ _ _ _ h.2.1) hmass hc
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast h.1
  have hp := evaluate_failure_le_second_moment g h.1
    (show (m d:ℝ)/(d:ℝ)^2 ≤ γ/2 by dsimp [γ,aspect]; apply le_of_eq; ring) hd0
  simp_rw [he] at hp
  apply hp.trans
  apply ENNReal.ofReal_le_ofReal
  calc (d:ℝ)*leadingVariance γ g/(d:ℝ)^2 ≤ d*512^2/(d:ℝ)^2 := by gcongr
       _ = _ := by dsimp; field_simp

/-- An inverse-free signed polynomial test involving native sources and stems only. -/
noncomputable def nativePathScalar (v : Fin m → Fin d → ℝ) (γ : ℝ) (H : FramedCombination) : ℝ :=
  frobInner (((d:ℝ)⁻¹) • AngularProjection.centeredPath v γ (mpLongInverseCap 1280 d 0))
    (nativeReceiver v γ H)

open private centeredPath_poly from roadmap.angular

theorem nativePathScalar_poly (hd : 0 < d) (γ : ℝ) (H : FramedCombination) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => nativePathScalar v γ H) := by
  simp only [nativePathScalar,nativeReceiver,rawVerticalLeading,LinearMap.sum_apply,LinearMap.smul_apply,
    verticalLevel,Finsupp.linearCombination_apply,Finsupp.sum,frobInner_eq_sum,Matrix.add_apply,
    Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul]
  apply IsPolyFn.sum
  intro i _
  apply IsPolyFn.sum
  intro b _
  apply ((centeredPath_poly hd γ _ i b).smul _).mul
  apply IsPolyFn.add _ ((evaluateFramed_isPolyFn H i b).smul _)
  apply IsPolyFn.sum
  intro l _
  apply IsPolyFn.smul
  apply IsPolyFn.sum
  intro τ _
  exact (((FramedShape.stem l τ.wrap).toShape.matrix_isPolyFn i b).smul _).smul _

open private source_energy_good_at from roadmap.critical_window_construction
open private abs_frob_two_bounds from proof.polynomial.mixed

/-- Uniform inverse-path replacement in the entire native scalar, on the original sample.
The absolute error vanishes at an inverse dimension. -/
theorem native_polynomial_transfer_good_all_slacks {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let γ := aspect d (m d)
      let L := mpLongInverseCap 1280 d 0
      let H := source ε c (witness hε hu).size d
      1/8192 ≤ polynomialScale v γ L ∧
      |polynomialScale v γ L * frobInner (projPerp v (1:Mat d)) (nativeReceiver v γ H) +
        nativePathScalar v γ H| ≤ 70720/(d:ℝ)) := by
  let S := (witness hε hu).size
  have ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) := by
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (witness hε hu).endpointPrimalAdmissible
    · exact (witness hε hu).endpointDualAdmissible
  have hdata := calibrated_native_inputs hε hu fam
  have hc := hdata.mono (fun d h => h.2.1)
  have hv := hdata.mono (fun d h => h.2.2.1)
  apply (((identity_transfer_good ha).and (native_qf_good_all_slacks hε hu fam)).and
    (source_energy_good_at c S (degree ε) (degree_tendsto hu) hc hv)).mono
  filter_upwards [ha.aspect_range,hc,eventually_ge_atTop (1:ℕ)] with d hg hc hd v h
  let γ := aspect d (m d)
  let H := source ε c S d
  let Z := nativeReceiver v γ H
  let Y := projPerp v (1:Mat d)
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd1
  have hk : (degree ε d:ℝ) ≤ 2*(d:ℝ)^(1/4:ℝ) :=
    (degree_bounds hu hd).2.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hd1 (by unfold exponent; linarith)) (by norm_num))
  have hX : frobInner (evaluateFramed v H) (evaluateFramed v H) ≤ (4*(d:ℝ))^2 := calc
    _ ≤ (d:ℝ)*(degree ε d:ℝ)^4 := h.2
    _ ≤ (d:ℝ)*(2*(d:ℝ)^(1/4:ℝ))^4 := by gcongr
    _ = _ := by rw [mul_pow,←Real.rpow_mul_natCast hd0.le]; norm_num; ring
  have hH : H ∈ horizontalSpace := properHorizontalPolynomial_mem_horizontalSpace _ _ _
    (retained_support_proper _ _ _ _ hc)
  have hXq := QFBound_of_frobInner_self_le (VerticalMPCollision.evaluateFramed_horizontalSpace_isSymm v H hH)
    (by positivity : 0 ≤ 4*(d:ℝ)) hX
  have hsγ : |(1-γ)⁻¹*γ| ≤ 4 := by
    have hpos : 0 < 1-γ := by dsimp [γ]; linarith only [hg.2]
    rw [inv_mul_eq_div,abs_of_nonneg (div_nonneg (by dsimp [γ]; linarith only [hg.1]) hpos.le),
      div_le_iff₀ hpos]
    dsimp [γ]; linarith only [hg.2]
  have hZ : QFBound Z (17*(d:ℝ)) := by
    apply (h.1.2.add (hXq.smul ((1-γ)⁻¹*γ))).mono
    nlinarith only [mul_le_mul_of_nonneg_right hsγ (show 0 ≤ 4*(d:ℝ) by positivity)]
  have htr : Z.trace = 0 := by
    simp only [Z,nativeReceiver,rawVerticalLeading,LinearMap.sum_apply,LinearMap.smul_apply,
      verticalLevel,Finsupp.linearCombination_apply,Finsupp.sum,Matrix.trace_add,Matrix.trace_sum,
      Matrix.trace_smul,smul_eq_mul,VerticalMPCollision.evaluateFramed_trace_eq_zero,mul_zero,add_zero]
    simp [Matrix.trace,Matrix.diag,FramedShape.matrix_diag_eq_zero]
  have he := abs_frob_two_bounds h.1.1.2 hZ (by positivity) (by positivity)
  have hYZ : frobInner (verticalTraceFreePart Y) Z = frobInner Y Z := by
    rw [verticalTraceFreePart,frobInner_comm,frobInner_sub_right,pair_smul_right,frobInner_one_right,
      htr,mul_zero,sub_zero,frobInner_comm]
  refine ⟨h.1.1.1,?_⟩
  change |polynomialScale v γ _ * frobInner Y Z+nativePathScalar v γ H| ≤ _
  rw [frobInner_add_left,frobInner_smul_left,show frobInner (verticalTraceFreePart ((projPerp v) 1)) Z =
    frobInner Y Z from hYZ] at he
  exact he.trans_eq (by field_simp; ring)

theorem native_polynomial_transfer_good {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hs : ε ≤ 1/4)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let γ := aspect d (m d)
      let L := mpLongInverseCap 1280 d 0
      let H := source ε c (witness hε hu).size d
      1/8192 ≤ polynomialScale v γ L ∧
      |polynomialScale v γ L * frobInner (projPerp v (1:Mat d)) (nativeReceiver v γ H) +
        nativePathScalar v γ H| ≤ 70720/(d:ℝ)) := by
  clear hs
  exact native_polynomial_transfer_good_all_slacks hε hu fam

def NativePathPower (β ε : ℝ) (m : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
    |nativePathScalar v (aspect d (m d)) (source ε c S d)| ≤ M*(d:ℝ)^β)

/-- At every positive scalar power the signed native-tree polynomial alone suffices
for the projected-identity pairing. -/
theorem reference_pairing_of_native_path_all_slacks {ε β : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hβ : 0 < β) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    (hp : NativePathPower β ε m c (witness hε hu).size) :
    ReferencePairingPower β ε m c (witness hε hu).size := by
  obtain ⟨M,hM,hp⟩ := hp
  refine ⟨8192*(M+70720)+10^11,by positivity,?_⟩
  apply (((native_polynomial_transfer_good_all_slacks hε hu fam).and hp).and
    (native_pair_error_good_all_slacks hε hu hβ fam)).mono
  filter_upwards [eventually_ge_atTop (1:ℕ)] with d hd v h
  let γ := aspect d (m d)
  let H := source ε c (witness hε hu).size d
  let a := frobInner (projPerp v (1:Mat d)) (nativeReceiver v γ H)
  let b := nativePathScalar v γ H
  let t := frobInner (projPerp v (1:Mat d)) (collisionConvolution v γ H+(1-γ)⁻¹ • evaluateFramed v H)
  let δ := polynomialScale v γ (mpLongInverseCap 1280 d 0)
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hδ : 1/8192 ≤ δ := h.1.1.1
  have he : |δ*a+b| ≤ 70720/(d:ℝ) := h.1.1.2
  have hb : |b| ≤ M*(d:ℝ)^β := h.1.2
  have ht : |a-t| ≤ 10^11*(d:ℝ)^β := h.2
  have hh : δ*|a| ≤ 70720/(d:ℝ)+|b| := calc
    _ = |δ*a| := by rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ δ)]
    _ = |(δ*a+b)-b| := by rw [add_sub_cancel_right]
    _ ≤ _ := (abs_sub ..).trans (add_le_add he le_rfl)
  have hs' : |t| ≤ |a|+|a-t| := by simpa using (abs_sub a (a-t))
  have hd' : 70720/(d:ℝ) ≤ 70720 := div_le_self (by norm_num) hd1
  change |t| ≤ _
  nlinarith only [hs',hd',hh,hb,ht,mul_le_mul_of_nonneg_right hδ (abs_nonneg a),
    Real.one_le_rpow hd1 hβ.le]

theorem reference_pairing_of_native_path {ε β : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hs : ε ≤ 1/4)
    (hβ : 0 < β) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    (hp : NativePathPower β ε m c (witness hε hu).size) :
    ReferencePairingPower β ε m c (witness hε hu).size := by
  clear hs
  exact reference_pairing_of_native_path_all_slacks hε hu hβ fam hp

open HorizontalChainGeometry HorizontalSpaceSupport HorizontalStemExpansion HomogeneousSourceSlices
open private sum_right from roadmap.critical_chain_orthogonality

/-- Each wrapped vertical term is itself a native tree of the incremented cost. -/
theorem vertical_stem_path_mean_zero (hd : 0 < d) {τ : FramedShape} (hτ : ProperHorizontalShape τ)
    (γ : ℝ) (L l : ℕ) (hcost : L < τ.squares+l) :
    (∫ v : Fin m → Fin d → ℝ, frobInner (AngularProjection.centeredPath v γ L)
      ((FramedShape.stem l τ.wrap).toShape.matrix v) ∂gaussianSample d m) = 0 := by
  let t := horizontalStemTree l τ
  let f : DerivationTree →₀ ℝ := Finsupp.single t 1
  let w : Fin 1 → f.support := fun _ => ⟨t, by simp [f]⟩
  have hw : HorizontalPins.wordShape w = (FramedShape.stem l τ.wrap).toShape := by
    change (FramedShape.chain (List.ofFn (fun _ : Fin 1 => Cactus.encode t))).toShape = _
    rw [chain_one_eq,horizontalStemTree_encode l hτ]
  have hn : L+1 < ∑ i, (w i).val.cost := by
    rw [Fin.sum_univ_one]
    change L+1 < (horizontalStemTree l τ).cost
    rw [horizontalStemTree_cost_of_proper l hτ]; omega
  rw [←hw]
  exact word_centered_path_mean_zero hd (by decide) w γ L hn

private theorem raw_path_level_mean (hd : 0 < d) (H : FramedCombination) (γ θ : ℝ) (L N : ℕ)
    (hH : H ∈ horizontalSpace) (hcost : ∀ τ ∈ H.support, L < τ.squares) :
    (∫ v : Fin m → Fin d → ℝ, frobInner (AngularProjection.centeredPath v γ L)
      (rawVerticalLeading v θ N H) ∂gaussianSample d m) = 0 := by
  let Z := fun l τ (v : Fin m → Fin d → ℝ) => frobInner (AngularProjection.centeredPath v γ L)
    ((FramedShape.stem l (FramedShape.wrap τ)).toShape.matrix v)
  have hI (l : ℕ) (τ : FramedShape) : Integrable (Z l τ) (gaussianSample d m) := by
    apply IsPolyFn.integrable
    simp only [Z,frobInner_eq_sum]
    exact IsPolyFn.sum _ fun i _ => IsPolyFn.sum _ fun j _ => (centeredPath_poly hd γ L i j).mul
      ((FramedShape.stem l τ.wrap).toShape.matrix_isPolyFn i j)
  have he (v : Fin m → Fin d → ℝ) : frobInner (AngularProjection.centeredPath v γ L)
      (rawVerticalLeading v θ N H) =
      ∑ l ∈ Finset.range (N+1), rawPathCutMultiplier θ N l *
        (∑ τ ∈ H.support, H τ*((-1:ℝ)^l*Z l τ v)) := by
    simp only [rawVerticalLeading,LinearMap.sum_apply,LinearMap.smul_apply,sum_right,pair_smul_right,
      verticalLevel,Finsupp.linearCombination_apply,Finsupp.sum,Z]
  simp_rw [he]
  rw [integral_finsetSum _ (fun l _ => (integrable_finsetSum H.support
    (fun τ _ => ((hI l τ).const_mul _).const_mul _)).const_mul _)]
  apply Finset.sum_eq_zero
  intro l _
  rw [integral_const_mul,integral_finsetSum _ (fun τ _ => ((hI l τ).const_mul _).const_mul _)]
  suffices (∑ τ ∈ H.support, ∫ v, H τ * ((-1:ℝ)^l * Z l τ v) ∂gaussianSample d m) = 0 by rw [this,mul_zero]
  apply Finset.sum_eq_zero
  intro τ hτ
  rw [integral_const_mul,integral_const_mul]
  have hz := vertical_stem_path_mean_zero (m:=m) hd (horizontalSpace_support hH _ hτ) γ L l
    ((hcost τ hτ).trans_le (Nat.le_add_right _ _))
  change _ * (_ * ∫ v, frobInner _ _ ∂gaussianSample d m) = 0
  rw [hz,mul_zero,mul_zero]

/-- All source and wrapped-stem terms of the full native polynomial have zero mean on
a level longer than the inverse path. This holds at the actual logarithmic cap. -/
theorem native_level_path_mean_zero (hd : 0 < d) (f : DerivationTree →₀ ℝ)
    (hf : ∀ t ∈ f.support, Cactus.Proper t) (γ : ℝ) (j : ℕ)
    (hc : mpLongInverseCap 1280 d 0+1 < j) :
    (∫ v : Fin m → Fin d → ℝ, nativePathScalar v γ (properHorizontalChain f j)
      ∂gaussianSample d m) = 0 := by
  let L := mpLongInverseCap 1280 d 0
  let H := properHorizontalChain f j
  let Z := fun v : Fin m → Fin d → ℝ => AngularProjection.centeredPath v γ L
  let X := fun v : Fin m → Fin d → ℝ => evaluateFramed v H
  let R := fun v : Fin m → Fin d → ℝ => rawVerticalLeading v γ ⌈1280*Real.log (d:ℝ)⌉₊ H
  have hH : H ∈ horizontalSpace := properHorizontalChain_mem_horizontalSpace f j hf (by omega)
  have hr := raw_path_level_mean (m:=m) hd H γ γ L ⌈1280*Real.log (d:ℝ)⌉₊ hH (by
    intro τ hτ
    obtain ⟨w,rfl⟩ := properHorizontalChain_support_exists f j τ hτ
    rw [horizontalChain_squares]
    have h : j ≤ ∑ i, (w i).val.cost := by
      simpa using (Finset.sum_le_sum (s:=Finset.univ) (f:=fun _ : Fin j => 1)
        (g:=fun i => (w i).val.cost) (fun i _ => (w i).val.cost_pos))
    dsimp [L]; omega)
  have hx := source_level_centered_path_mean_zero (m:=m) hd f γ L j hc
  have hi (A : (Fin m → Fin d → ℝ) → Mat d) (hA : ∀ i b, IsPolyFn (fun v => A v i b)) :
      Integrable (fun v => frobInner (Z v) (A v)) (gaussianSample d m) := by
    apply IsPolyFn.integrable
    simp only [frobInner_eq_sum]
    exact IsPolyFn.sum _ fun i _ => IsPolyFn.sum _ fun b _ => (centeredPath_poly hd γ L i b).mul (hA i b)
  have hR : Integrable (fun v => frobInner (Z v) (R v)) (gaussianSample d m) := by
    apply hi
    intro i b
    simp only [R,rawVerticalLeading,LinearMap.sum_apply,LinearMap.smul_apply,verticalLevel,
      Finsupp.linearCombination_apply,Finsupp.sum,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    apply IsPolyFn.sum
    intro l _
    apply IsPolyFn.smul
    exact IsPolyFn.sum _ fun τ _ => (((FramedShape.stem l τ.wrap).toShape.matrix_isPolyFn i b).smul _).smul _
  have he (v : Fin m → Fin d → ℝ) : nativePathScalar v γ H = (d:ℝ)⁻¹ *
      (frobInner (Z v) (R v) + ((1-γ)⁻¹*γ)*frobInner (Z v) (X v)) := by
    rw [nativePathScalar,frobInner_smul_left,nativeReceiver,frobInner_add_right,pair_smul_right]
  change (∫ v, nativePathScalar v γ H ∂gaussianSample d m) = 0
  simp_rw [he]
  rw [integral_const_mul,integral_add hR ((hi X (evaluateFramed_isPolyFn H)).const_mul _),
    integral_const_mul,hr,hx,mul_zero,add_zero,mul_zero]

end EllipsoidFitting.Roadmap.VerticalPolynomial
