import roadmap.critical_intermediate_scalar_constant
import proof.polynomial.vertical.projected.tail

/-! The image response, the final kernel response, and the centered finite
defect of the single-coordinate source simultaneously have operator radius
at most `d^(-3/8)` at the logarithmic horizon of the 31/16 schedule. -/

open Filter Topology MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.VerticalPolynomial

open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof RemainingScaffold
  Quantitative.polynomialWitness HorizontalMPEvolution VerticalLongFiniteCoefficients
  RemainingScaffold.VerticalLong RemainingScaffold.VerticalLong.SingleHitDefect
  CompressedLiftGram VerticalRawEvaluation MPInverse WrapTelescope MPForcedRecurrence

open private near_trial_gates from roadmap.critical_window_construction

/-- The positive-spectrum image, kernel endpoint and finite defect on either
calibrated sample have operator radius at most d^(-3/8). The same event
bounds the Frobenius energy of the created source at every earlier depth. -/
theorem calibrated_single_responses_good {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hκ : exponent ε ≤ 1/45) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let H := source ε c (witness hε hu).size d
      let γ := aspect d (m d)
      let T := ⌈1280*Real.log (d:ℝ)⌉₊
      let r := (d:ℝ)^(-(3/8:ℝ))
      IsUnit (offdiagGram v).det ∧ QFBound (principalImageResponse H v γ T) r ∧
        QFBound (principalKernelEndpoint H v γ T) r ∧
        QFBound (centeredFiniteDefectResponse H v γ T) r ∧
        ∀ j ≤ T, frobInner (principalCreatedSource H v j) (principalCreatedSource H v j)
          ≤ (d:ℝ)*((15/16:ℝ)^j)^2) := by
  let C : ℝ := 45*(witnessCutoff+1)+10
  let P : ℝ := 4*C^2*2^146*C^15*15^2*5^2
  let Q := 256*primitiveFrobConstant^2*C^2+1
  have hC : 0 < C := by dsimp only [C]; linarith only [witnessCutoff_pos]
  have hQ : 0 < Q := by dsimp only [Q]; positivity
  have hlim (n : ℕ) {t : ℝ} (ht : ((n:ℝ)+3)*exponent ε < t) :=
    (pow_div_dimension hu n ht).trans_tendsto (quadraticDegree.slack_tendsto (degree_tendsto hu))
  have hroom := hlim 2 (t:=1) (by push_cast; linarith only [hκ])
  have hprob := (hlim 37 (t:=1) (by push_cast; linarith only [hκ])).const_mul P
  have hdef := hlim 8 (t:=(1/4:ℝ)) (by push_cast; linarith only [hκ])
  simp only [Real.rpow_one,mul_zero] at hroom hprob
  have ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) := by
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (witness hε hu).endpointPrimalAdmissible
    · exact (witness hε hu).endpointDualAdmissible
  let F := fun d (v : Fin (m d) → Fin d → ℝ) =>
    let H := source ε c (witness hε hu).size d
    let γ := aspect d (m d)
    let T := ⌈1280*Real.log (d:ℝ)⌉₊
    let r := (d:ℝ)^(-(3/8:ℝ))
    QFBound (principalImageResponse H v γ T) r ∧ QFBound (principalKernelEndpoint H v γ T) r ∧
      QFBound (centeredFiniteDefectResponse H v γ T) r ∧ ∀ j ≤ T, frobInner
        (principalCreatedSource H v j) (principalCreatedSource H v j) ≤ (d:ℝ)*((15/16:ℝ)^j)^2
  suffices h : GaussianSampleGood (fun d v => feedbackWindow (aspect d (m d)) v → F d v) by
    apply ((near_trial_gates ha).and h).mono
    filter_upwards [ha.aspect_range] with d hg v hv
    exact ⟨isUnit_det_of_mp_window hg.1 hg.2 hv.1.1,hv.2 hv.1.1⟩
  apply feedback_good_of_rate (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hprob)
  filter_upwards [ha.aspect_range, ProfileEscape.calibrated_profile_inputs hε hu fam,
    (degree_tendsto hu).eventually_ge_atTop 1, eventually_cap_near_optimal (κ:=1280) hu (by norm_num),
    hroom.eventually_le_const (inv_pos.mpr (show 0 < 2*C by positivity)),
    hdef.eventually_le_const (inv_pos.mpr hQ), eventually_principalImage_receiver_decay 1280 (by norm_num),
    feedback_dimensions ha] with d hg ⟨hd,_,_,hproper,hcost,hmass,_⟩ hk hcap hroom hdef hdec hdim
  let k : ℝ := degree ε d
  let T := ⌈1280*Real.log (d:ℝ)⌉₊
  let D := 12*degree ε d+2
  let S := (witness hε hu).size d
  let V := 3*(D*S)+1
  let r := (d:ℝ)^(-(3/8:ℝ))
  let f := retained (c d) (degree ε d) D S
  have hd0 : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have hd1 : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  obtain ⟨hD,hT,hV,hW⟩ := calibrated_coordinate_dimensions hε hu hk hcap.2.2
  change (D:ℝ)+1 ≤ 15*k at hD
  change (T:ℝ)+1 ≤ 2*k at hT
  change (V:ℝ)+1 ≤ C*k^2 at hV
  change (V:ℝ)+T+2 ≤ C*k^2 at hW
  have hcap' : 2*(V+T)+2 ≤ d := by
    have hh := mul_le_mul_of_nonneg_left ((div_le_iff₀ hd0).mp hroom) (show 0 ≤ 2*C by positivity)
    rw [←mul_assoc,mul_inv_cancel₀ (by positivity),one_mul] at hh
    exact_mod_cast (show 2*((V:ℝ)+T)+2 ≤ d by linarith only [hW,hh])
  have hr2 : r^2 = (d:ℝ)^(-(3/4:ℝ)) := by
    dsimp only [r]
    rw [←Real.rpow_mul_natCast hd0.le]
    norm_num
  have hI : (8000000*(T+1:ℝ)^2*(15/16:ℝ)^T)^2*d ≤ r^2 := by
    have he := hdec 0
    simp only [mpLongInverseCap,Nat.zero_max] at he
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he 2) hd0.le).trans
    rw [hr2,←Real.rpow_mul_natCast hd0.le,←Real.rpow_add_one hd0.ne']
    exact Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)
  have hDef : primitiveFrobConstant^2*(T+1:ℝ)^4*((d:ℝ)*(4*(V+T+2:ℝ)/d)^2) ≤ r^2 := by
    have hh := mul_le_mul_of_nonneg_left ((div_le_iff₀ (Real.rpow_pos_of_pos hd0 _)).mp hdef) hQ.le
    rw [←mul_assoc,mul_inv_cancel₀ hQ.ne',one_mul] at hh
    calc
      _ ≤ primitiveFrobConstant^2*(2*k)^4*((d:ℝ)*(4*(C*k^2)/d)^2) := by gcongr
      _ = (256*primitiveFrobConstant^2*C^2)*k^8/d := by field_simp; ring
      _ ≤ Q*k^8/d := by gcongr; dsimp only [Q]; linarith
      _ ≤ (d:ℝ)^(1/4:ℝ)/d := div_le_div_of_nonneg_right hh hd0.le
      _ = r^2 := by
        rw [hr2,show ((d:ℝ)^(1/4:ℝ)/d)=(d:ℝ)^(1/4-1:ℝ) by rw [Real.rpow_sub hd0,Real.rpow_one]]
        norm_num
  have hcal : (m d:ℝ)/(d:ℝ)^2 ≤ aspect d (m d)/2 := by unfold aspect; exact le_of_eq (by ring)
  have hp := single_responses_failure (D:=D) («T» := T) hd hdim.2.1 hg.1 hg.2 hcal f
    hproper hcost hmass (activationCoefficients (degree ε d)) (activationCoefficients_abs_le _)
    (Real.rpow_nonneg hd0.le _) hcap' hI hDef
  apply (measure_mono ?_).trans (hp.trans ?_)
  · intro v h
    change ¬(feedbackWindow (aspect d (m d)) v → F d v) at h
    obtain ⟨hgate,hbad⟩ := not_imp.mp h
    refine ⟨hgate,?_⟩
    by_contra! hall
    exact hbad hall
  · apply ENNReal.ofReal_le_ofReal
    change 2*(T+1:ℝ)*(V+1:ℝ)^2*(2:ℝ)^146*(V+T+2:ℝ)^15*(D+1:ℝ)^2*5^2/d ≤ _
    calc
      _ ≤ 2*(2*k)*(C*k^2)^2*2^146*(C*k^2)^15*(15*k)^2*5^2/d := by gcongr
      _ = _ := by dsimp only [P,k];ring

/-- Removing the single-coordinate image and defect from the shared remainder
leaves its kernel form with trace-free operator error at most 6 d^(-3/8). -/
theorem calibrated_shared_sub_kernel_good {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hκ : exponent ε ≤ 1/45) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let H := source ε c (witness hε hu).size d
      let γ := aspect d (m d)
      QFBound (verticalSharedRemainder v γ H - verticalKernelRemainder v γ H)
        (6*(d:ℝ)^(-(3/8:ℝ)))) := by
  have ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) := by
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (witness hε hu).endpointPrimalAdmissible
    · exact (witness hε hu).endpointDualAdmissible
  apply (calibrated_single_responses_good hε hu hκ fam).mono
  filter_upwards [ha.aspect_range,ProfileEscape.calibrated_profile_inputs hε hu fam] with
    d hg ⟨hd,_,_,hproper,_,_,_⟩ v ⟨hG,hi,he,hf,_⟩
  have hH : source ε c (witness hε hu).size d ∈ horizontalSpace :=
    properHorizontalPolynomial_mem_horizontalSpace _ _ _ hproper
  dsimp only
  rw [shared_sub_kernel_eq v (by linarith only [hg.2]) hG _ hH]
  exact (verticalTraceFreePart_qf hd ((hi.add he).add hf)).mono (by linarith)

/-- The true Gram projection of the signed created field can stop at depth
ceil(16 log d) with operator error at most 16/√d on either calibrated sample. -/
theorem calibrated_projected_source_tail_good {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hκ : exponent ε ≤ 1/45) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let H := source ε c (witness hε hu).size d
      QFBound (constraintImage v (signedCreatedField H v ⌈1280*Real.log (d:ℝ)⌉₊ -
        signedCreatedField H v (projectedSourceDepth d))) (16/Real.sqrt d)) := by
  apply (calibrated_single_responses_good hε hu hκ fam).mono
  filter_upwards [eventually_ge_atTop (1:ℕ)] with d hd v h
  have hlog := Real.log_nonneg (show 1 ≤ (d:ℝ) by exact_mod_cast hd)
  exact projected_source_tail hd le_rfl (Nat.ceil_mono (by nlinarith only [hlog])) v _ h.1 h.2.2.2.2

end EllipsoidFitting.Roadmap.VerticalPolynomial
