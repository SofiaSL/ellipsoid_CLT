import roadmap.critical_intermediate_direct_pin
import roadmap.critical_intermediate_projected_creation
import roadmap.critical_intermediate_direct_mean
import roadmap.critical_intermediate_restored_derivative

/-! Projecting the coordinate diagonal costs a logarithmic factor uniformly
over all vectors on the same sample. The mean and the radial weight estimates
control the part proportional to the identity. -/

open Filter Topology Asymptotics MeasureTheory Matrix Polynomial
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.VerticalPolynomial
open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof RemainingScaffold
  Quantitative.polynomialWitness CompressedLiftGram CompressedLiftGram.PolynomialDiagonal
  NonrootSourceSurrogate GramRankOne MPInverse VerticalLongNormalOccupied VerticalLongFiniteCoefficients
  HorizontalSpaceSupport SchurRotation ProjectedIdentityRotation HorizontalMPEvolution
  RemainingScaffold.VerticalLong.SingleHitDefect MPInsertion.GaussianIBP MPForcedRecurrence

open private radial_scalar_on_gates near_trial_gates source_energy_good_at near_projected_inverse_gate
  from roadmap.critical_window_construction

private theorem family_inputs {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    AdmissibleFamily 0 1 m (fun d => aspect d (m d)) ∧ (∀ᶠ d : ℕ in atTop,c d 1 = 0) ∧
      (∀ᶠ d : ℕ in atTop,leadingVariance (aspect d (m d)) (retainedWith ε c (witness hε hu).size d) ≤ 1) := by
  let P := witness hε hu
  rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨P.endpointPrimalAdmissible,P.eventually_primal_coefficients.mono (fun _ h => h.1),
      P.eventually_primal_variance.mono (fun _ h => h.2)⟩
  · exact ⟨P.endpointDualAdmissible,P.eventually_dual_coefficients.mono (fun _ h => h.1),
      P.eventually_dual_variance.mono (fun _ h => h.2)⟩

private theorem radial_weight_good {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hκ : exponent ε ≤ 1/45) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let H := source ε c (witness hε hu).size d
      let w := directSourceWeight H (verticalDiagonalPolynomial (d:=d) (aspect d (m d))) v
      |sourceScalar v w| ≤ 1936*(d:ℝ)^(213/500:ℝ)) := by
  obtain ⟨ha,hc,hv⟩ := family_inputs hε hu fam
  apply (((near_trial_gates ha).and (source_energy_good_at c (witness hε hu).size (degree ε) (degree_tendsto hu) hc hv)).and
    (intermediate_direct_mean_good hε hu hκ fam)).mono
  filter_upwards [ha.aspect_range,eventually_ge_atTop (1:ℕ),
    SourceSchurBudget.eventually_inverse_sub_two_norm_le_inverse_square 1280 (by norm_num)]
    with d hg hd hp v ⟨⟨hgate,hE⟩,hm⟩ H w
  let γ := aspect d (m d)
  have hP : ‖(offdiagGram v)⁻¹-aeval (offdiagGram v) (verticalDiagonalPolynomial (d:=d) γ)‖ ≤ ((d:ℝ)⁻¹)^2 := by
    simpa only [γ,verticalDiagonalPolynomial,mpLongInverseCap,Nat.zero_max] using hp (m d) 0 _ v hg.1 hg.2 hgate.1
  have hr : |sourceScalar v w - sampleAverage (d:=d) w| ≤ 404*(degree ε d:ℝ)^2 :=
    radial_scalar_on_gates hd v H hg.1 hg.2 hgate.1 hgate.2.1 hE hP
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hk := pow_le_pow_left₀ (Nat.cast_nonneg _) (degree_bounds hu hd).2 2
  rw [mul_pow,←Real.rpow_mul_natCast (Nat.cast_nonneg _)] at hk
  have he := Real.rpow_le_rpow_of_exponent_le hd1 (show exponent ε*(2:ℕ) ≤ (213/500:ℝ) by push_cast;linarith only [hκ])
  have hb := abs_add_le (sourceScalar v w - sampleAverage (d:=d) w) (sampleAverage (d:=d) w)
  rw [sub_add_cancel] at hb
  change |sampleAverage (d:=d) w| ≤ _ at hm
  have hk2 := hk.trans (mul_le_mul_of_nonneg_left he (sq_nonneg (2:ℝ)))
  linarith only [hb,hr,hm,hk2]

private theorem haar_grid_small : ∀ᶠ d : ℕ in atTop, haarGridRadius d ≤ 82*(d:ℝ)^(1/600:ℝ) := by
  have hl := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/600)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have he := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/600)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hl.bound zero_lt_one,he.eventually_ge_atTop (8*Real.log 34),eventually_ge_atTop (1:ℕ)] with d hl he hd
  have hd1 : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hlog : Real.log d ≤ (d:ℝ)^(1/600:ℝ) := by
    simpa only [Function.comp_apply,Real.norm_of_nonneg (Real.log_nonneg hd1),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),one_mul] using hl
  have hu := Real.log_le_log (show 0 < 2*(16*(d:ℝ)+1) by positivity) (show 2*(16*(d:ℝ)+1) ≤ 34*d by linarith)
  rw [Real.log_mul (by norm_num) (zero_lt_one.trans_le hd1).ne'] at hu
  change 8*Real.log 34 ≤ (d:ℝ)^(1/600:ℝ) at he
  unfold haarGridRadius
  linarith only [hu,hlog,he,Real.one_le_rpow hd1 (by norm_num : (0:ℝ) ≤ 1/600)]

private theorem combine_diagonal_powers {d : ℕ} (hd : 1 ≤ d) (C : ℝ) (hC : 0 ≤ C) :
    16*(82*(d:ℝ)^(1/600:ℝ))*(C*(d:ℝ)^(-(5/72:ℝ))) +
      (1936*(d:ℝ)^(213/500:ℝ))*(270336*(d:ℝ)^(-(1/2)+1/1000:ℝ)) ≤
      (1312*C+1936*270336)*(d:ℝ)^(-(67/1000:ℝ)) := by
  have hd1 : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd1
  calc _ = 1312*C*(d:ℝ)^(1/600+(-(5/72)):ℝ) + (1936*270336)*(d:ℝ)^(213/500+(-(1/2)+1/1000):ℝ) := by
            rw [Real.rpow_add hd0 (1/600),Real.rpow_add hd0 (213/500)];ring
       _ ≤ _ := by
            rw [add_mul]
            exact add_le_add (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)) (by positivity))
              (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)) (by norm_num))

private theorem polynomial_diagonal_of_pin {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hκ : exponent ε ≤ 1/45) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c) {C : ℝ} (hC : 0 ≤ C)
    (pin : GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ∀ i, |directTrialPin (source ε c (witness hε hu).size d) (aspect d (m d)) v i| ≤ C*(d:ℝ)^(-(5/72:ℝ)))) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let H := source ε c (witness hε hu).size d
      let p := verticalDiagonalPolynomial (d:=d) (aspect d (m d))
      QFBound (projPerp v (offdiagPolynomialLiftDiagonal v p (evaluateFramed v H)))
        ((1312*C+1936*270336)*(d:ℝ)^(-(67/1000:ℝ)))) := by
  have ha := (family_inputs hε hu fam).1
  apply (((diagonal_projection_probability ha).and pin).and
    ((radial_weight_good hε hu hκ fam).and (AngularProjection.angular_projection_rate ha (by norm_num : (0:ℝ)<1/1000)))).mono
  filter_upwards [haar_grid_small,eventually_ge_atTop (1:ℕ)] with d hgrid hd v ⟨⟨hdiag,hpin⟩,hscalar,hY⟩ H p
  let γ := aspect d (m d)
  let w := directSourceWeight H p v
  rw [projectedOffdiagPolynomialDiagonal_eq_traceFree,traceFreeDiagonalLift_eq_diagonal_transpose]
  change QFBound (projPerp v (diagonal (directTrialPin H γ v)) + sourceScalar v w • projPerp v (1:Mat d)) _
  apply ((hdiag _ _ (by positivity) hpin).add (hY.smul (sourceScalar v w))).mono
  apply le_trans _ (combine_diagonal_powers hd C hC)
  exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgrid (by norm_num)) (by positivity))
    (mul_le_mul_of_nonneg_right hscalar (by positivity))

/-- The true inverse diagonal has the required operator radius whenever the
direct trial pins satisfy their uniform column bound on the original sample. -/
theorem intermediate_inverse_diagonal_of_pin {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hκ : exponent ε ≤ 1/45) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c) {C : ℝ} (hC : 0 ≤ C)
    (pin : GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ∀ i, |directTrialPin (source ε c (witness hε hu).size d) (aspect d (m d)) v i| ≤ C*(d:ℝ)^(-(5/72:ℝ)))) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let H := source ε c (witness hε hu).size d
      QFBound (projPerp v (offdiagInverseLiftDiagonal v (evaluateFramed v H)))
        ((1312*C+1936*270336+102464)*(d:ℝ)^(-(67/1000:ℝ)))) := by
  obtain ⟨ha,hc,hv⟩ := family_inputs hε hu fam
  let H := source ε c (witness hε hu).size
  let R := fun d : ℕ => (d:ℝ)^3
  have he := source_energy_good_at c (witness hε hu).size id tendsto_id hc hv
  apply (((polynomial_diagonal_of_pin hε hu hκ fam hC pin).and he).and
    (near_projected_inverse_gate ha H R (fun d => by dsimp [R];positivity))).mono
  filter_upwards [eventually_ge_atTop (1:ℕ),hc] with d hd hc v ⟨⟨hP,hE⟩,hi⟩ Hd
  have hd1 : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd1
  have hpow : (d:ℝ)*(d:ℝ)^4 ≤ (R d)^2 := by
    dsimp only [R];rw [←pow_mul,show (3*2:ℕ)=6 by decide]
    calc _ = (d:ℝ)^5 := by ring
         _ ≤ _ := pow_le_pow_right₀ hd1 (by decide)
  have hreg : H d ∈ horizontalSpace := properHorizontalPolynomial_mem_horizontalSpace _ _ _ (retained_support_proper _ _ _ _ hc)
  have hq := hi (QFBound_of_frobInner_self_le
    (VerticalMPCollision.evaluateFramed_horizontalSpace_isSymm v (H d) hreg)
    (by dsimp only [R];positivity) (hE.trans hpow))
  have hb : 51232*(1+R d)/(d:ℝ)^4 ≤ 102464*(d:ℝ)^(-(67/1000:ℝ)) := by
    calc _ ≤ 51232*(2*(d:ℝ)^3)/(d:ℝ)^4 := div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left (by dsimp only [R]; linarith only [one_le_pow₀ hd1 (n:=3)]) (by norm_num))
                (by positivity)
         _ = 102464*(d:ℝ)^(-1:ℝ) := by rw [Real.rpow_neg_one];field_simp;ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)) (by norm_num)
  have h := hP.sub hq
  rw [sub_sub_cancel] at h
  exact h.mono ((add_le_add le_rfl hb).trans_eq (by ring))

/-- The two signed responses left in the raw convolution after restoring
its leading occupied derivative and subtracting the Gram image of the created field. -/
noncomputable def boundaryReceiverRemainder {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (H : FramedCombination) : Mat d :=
  verticalTraceFreePart (leadingDerivativeReceiver H v -
    (1-γ)⁻¹ • constraintImage v (signedCreatedField H v ⌈1280*Real.log (d:ℝ)⌉₊))

private theorem vertical_sub_boundary {d m : ℕ} (v : Fin m → Fin d → ℝ) (γ : ℝ) (H : FramedCombination) :
    verticalTraceFreeRemainder v γ H =
      ((centeredCollisionResidual v γ H + verticalTraceFreePart (derivativeInverseReceiver H v - leadingDerivativeReceiver H v)) +
        verticalTraceFreePart ((1-γ)⁻¹ • signedCreatedField H v ⌈1280*Real.log (d:ℝ)⌉₊) +
        boundaryReceiverRemainder v γ H) -
        verticalTraceFreePart ((1-γ)⁻¹ • projPerp v (offdiagInverseLiftDiagonal v (evaluateFramed v H))) := by
  have hadd (X Y : Mat d) : verticalTraceFreePart X + verticalTraceFreePart Y = verticalTraceFreePart (X+Y) := by
    simp only [verticalTraceFreePart,Matrix.trace_add,add_div,add_smul];abel
  unfold centeredCollisionResidual boundaryReceiverRemainder
  rw [hadd,hadd,hadd,←verticalTraceFreePart_sub]
  change verticalTraceFreePart _=verticalTraceFreePart _
  apply congrArg verticalTraceFreePart
  simp only [principalSignedCreatedKernel,signedCreatedField,LinearMap.sub_apply,LinearMap.id_apply,one_div,smul_sub]
  abel

/-- The remaining matrix is the signed difference of the two boundary roots
and the Gram image of the created field, at any inverse-cube-small radius. -/
def BoundaryReceiverTask (ε : ℝ) (m : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ) : Prop :=
  ∃ r : ℕ → ℝ, r =o[atTop] inverseDegreeCube (degree ε) ∧
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      QFBound (boundaryReceiverRemainder v (aspect d (m d)) (source ε c S d)) (r d))

theorem vertical_of_boundary_receiver_and_pin {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hκ : exponent ε ≤ 1/45) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c) {C : ℝ} (hC : 0 ≤ C)
    (pin : GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ∀ i, |directTrialPin (source ε c (witness hε hu).size d) (aspect d (m d)) v i| ≤ C*(d:ℝ)^(-(5/72:ℝ))))
    (bound : BoundaryReceiverTask ε m c (witness hε hu).size) :
    Nonempty (VerticalEstimate ε m c (witness hε hu).size) := by
  obtain ⟨r,hr,hcenter⟩ := intermediate_centered_collision_good hε hu hκ fam
  obtain ⟨s,hs,hbound⟩ := bound
  let B := 1312*C+1936*270336+102464
  have small {a : ℝ} (ha : 1/15 < a) := neg_power_small hε hu (show 1/2-ε < a by unfold exponent at hκ;linarith)
  have h1 := (small (by norm_num : (1/15:ℝ)<1/5)).const_mul_left 4400
  have h2 := (small (by norm_num : (1/15:ℝ)<3/40)).const_mul_left 8
  have h3 := (small (by norm_num : (1/15:ℝ)<67/1000)).const_mul_left (8*B)
  refine ⟨⟨_,((((hr.add h1).add h2).add hs).add h3),?_⟩⟩
  have hgates := (((hcenter.and (calibrated_restored_derivative_leading_good hε hu hκ fam)).and
    (calibrated_signed_created_good hε hu hκ fam)).and hbound).and
    (intermediate_inverse_diagonal_of_pin hε hu hκ fam hC pin)
  apply hgates.mono
  filter_upwards [(family_inputs hε hu fam).1.aspect_range,eventually_ge_atTop (1:ℕ)] with d hg hd v h
  obtain ⟨⟨⟨⟨hC,hD⟩,hF⟩,hB⟩,hdiag⟩ := h
  let γ := aspect d (m d)
  have hpos : 0 < 1-γ := by dsimp [γ];linarith only [hg.2]
  have hfac : |(1-γ)⁻¹| ≤ 4 := by rw [abs_of_pos (inv_pos.mpr hpos),←one_div,div_le_iff₀ hpos];dsimp only [γ];linarith only [hg.2]
  have shrink {X : Mat d} {e : ℝ} (he : 0 ≤ e) (h : QFBound X e) :
      QFBound (verticalTraceFreePart ((1-γ)⁻¹ • X)) (8*e) :=
    (verticalTraceFreePart_qf hd (h.smul _)).mono (by linarith only [mul_le_mul_of_nonneg_right hfac he])
  have hDn := (verticalTraceFreePart_qf hd hD).mono (le_of_eq (show 2*(2200*(d:ℝ)^(-(1/5:ℝ)))=4400*(d:ℝ)^(-(1/5:ℝ)) by ring))
  rw [vertical_sub_boundary]
  have hBn : 0 ≤ B := by dsimp only [B];positivity
  have hq := (((hC.add hDn).add (shrink (by positivity) hF)).add hB).sub
    (shrink (mul_nonneg hBn (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hdiag)
  apply hq.mono
  ring_nf
  exact le_rfl

/-- The projected coordinate diagonal of the true inverse on the original
sample is smaller than the required inverse-degree-cube scale. -/
theorem intermediate_inverse_diagonal_good {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hκ : exponent ε ≤ 1/45) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let H := source ε c (witness hε hu).size d
      QFBound (projPerp v (offdiagInverseLiftDiagonal v (evaluateFramed v H)))
        ((1312*308000000+1936*270336+102464)*(d:ℝ)^(-(67/1000:ℝ)))) :=
  intermediate_inverse_diagonal_of_pin hε hu hκ fam (by norm_num) (calibrated_direct_trial_pin hε hu hκ fam)

/-- Inverse transport of the two old boundary roots. -/
def LeadingReceiverTask (ε : ℝ) (m : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ) : Prop :=
  ∃ r : ℕ → ℝ, r =o[atTop] inverseDegreeCube (degree ε) ∧
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      QFBound (leadingDerivativeReceiver (source ε c S d) v) (r d))

/-- The true projected creation and the restored diagonal are already
controlled. Only inverse transport of the two boundary roots is needed. -/
theorem vertical_of_leading_receiver {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hκ : exponent ε ≤ 1/45) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c)
    (lead : LeadingReceiverTask ε m c (witness hε hu).size) :
    Nonempty (VerticalEstimate ε m c (witness hε hu).size) := by
  apply vertical_of_boundary_receiver_and_pin hε hu hκ fam (by norm_num) (calibrated_direct_trial_pin hε hu hκ fam)
  obtain ⟨r,hr,hR⟩ := lead
  have hpow := neg_power_small hε hu (show 1/2-ε < 3/40 by unfold exponent at hκ; linarith)
  refine ⟨_,(hr.const_mul_left 2).add (hpow.const_mul_left 160000),?_⟩
  apply (hR.and (intermediate_projected_created_good hε hu hκ fam)).mono
  filter_upwards [(family_inputs hε hu fam).1.aspect_range,eventually_ge_atTop (1:ℕ)] with d hg hd v ⟨hr,hY⟩
  let γ := aspect d (m d)
  have hp : 0 < 1-γ := by dsimp only [γ];linarith only [hg.2]
  have hfac : |(1-γ)⁻¹| ≤ 4 := by rw [abs_of_pos (inv_pos.mpr hp),←one_div,div_le_iff₀ hp];dsimp only [γ];linarith only [hg.2]
  apply (verticalTraceFreePart_qf hd (hr.sub (hY.smul ((1-γ)⁻¹)))).mono
  change 2*(r d + |(1-γ)⁻¹| * (20000*(d:ℝ)^(-(3/40:ℝ)))) ≤ 2*r d+160000*(d:ℝ)^(-(3/40:ℝ))
  linarith only [mul_le_mul_of_nonneg_right hfac (show 0 ≤ 20000*(d:ℝ)^(-(3/40:ℝ)) by positivity)]

end EllipsoidFitting.Roadmap.VerticalPolynomial
