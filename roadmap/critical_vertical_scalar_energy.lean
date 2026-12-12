import roadmap.critical_vertical_native_score

/-! The original reference scalar has an unconditional square-root power bound on the
two calibrated families. Its native graph receiver has Frobenius second moment O(d),
uniformly in both the source degree and the vertical cap. -/

open Filter Topology MeasureTheory Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.VerticalPolynomial
open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof RemainingScaffold
  Quantitative.polynomialWitness GramRankOne MPInverse CompressedLiftGram VerticalRawEvaluation
  VerticalLongFiniteCoefficients VerticalTailVariance

open private inverse_gates from roadmap.critical_vertical_polynomial
open private abs_pair_le from roadmap.critical_vertical_scalar_polynomial

theorem native_receiver_energy {d m K : ℕ} (hd : 0 < d) {γ : ℝ} (hγ : 0 ≤ γ) (hu : γ ≤ 3/4)
    (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (f : DerivationTree →₀ ℝ) (hf : ∀ t ∈ f.support, Cactus.Proper t)
    (hm : orderedMass γ f ≤ 1) (hc : (∑ j : Fin (12*K+2+1), activationCoefficients K j.val^2) ≤ 4) :
    let H := properHorizontalPolynomial (activationCoefficients K) (12*K+2) f
    (∫ v : Fin m → Fin d → ℝ, frobInner (nativeReceiver v γ H) (nativeReceiver v γ H)
        ∂gaussianSample d m) ≤ 600000*d := by
  intro H
  let N := ⌈1280*Real.log (d:ℝ)⌉₊
  let s := (1-γ)⁻¹*γ
  let μ := gaussianSample d m
  obtain ⟨g,hv,he⟩ := raw_graph_variance (N:=N) hγ hu f hf hm hc
  let A := fun v : Fin m → Fin d → ℝ => frobInner (evaluate v g) (evaluate v g)
  let B := fun v : Fin m → Fin d → ℝ => frobInner (evaluateFramed v H) (evaluateFramed v H)
  have hA (v : Fin m → Fin d → ℝ) : A v = (evaluate v g ^ 2).trace := by
    simp only [A,frobInner,(evaluate_isSymm g v).eq,pow_two]
  have hAI : Integrable A μ := by simpa only [funext hA] using evaluate_trace_pow_integrable (d:=d) (m:=m) g 2
  have hBI : Integrable B μ := by
    apply IsPolyFn.integrable
    simp only [B,frobInner_eq_sum]
    exact IsPolyFn.sum _ fun i _ => IsPolyFn.sum _ fun b _ =>
      (evaluateFramed_isPolyFn H i b).mul (evaluateFramed_isPolyFn H i b)
  have hAM : (∫ v, A v ∂μ) ≤ d*512^2 := by
    simp_rw [hA]
    exact (evaluate_second_trace_moment_le g d m hd hcal).trans
      (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _))
  have hBM : (∫ v, B v ∂μ) ≤ 32*d := near_source_energy hd hγ hcal f hf hm
  have hs : 0 ≤ s := mul_nonneg (inv_nonneg.mpr (by linarith)) hγ
  have hs' : s ≤ 4 := by
    rw [show s = γ/(1-γ) from inv_mul_eq_div ..,div_le_iff₀ (by linarith : 0 < 1-γ)]
    linarith
  have hU : (∫ v, frobInner (nativeReceiver v γ H) (nativeReceiver v γ H) ∂μ) ≤
      ∫ v, 2*(A v + s^2*B v) ∂μ := by
    apply integral_mono_of_nonneg (.of_forall fun _ => frobInner_self_nonneg _)
      ((hAI.add (hBI.const_mul _)).const_mul _) (.of_forall fun v => ?_)
    change frobInner (rawVerticalLeading v γ N H + s • evaluateFramed v H) _ ≤ _
    rw [←he v,show nativeReceiver v γ H = evaluate v g+s • evaluateFramed v H by rw [he v];rfl]
    exact (frob_two_add_le _ _).trans_eq (by rw [frob_smul_self];rfl)
  rw [integral_const_mul,integral_add hAI (hBI.const_mul _),integral_const_mul] at hU
  have hb := mul_le_mul (pow_le_pow_left₀ hs hs' 2) hBM
    (integral_nonneg (fun v => frobInner_self_nonneg (evaluateFramed v H))) (sq_nonneg _)
  change (∫ v, frobInner (nativeReceiver v γ H) (nativeReceiver v γ H) ∂μ) ≤ _
  linarith only [hU,hAM,hb,(Nat.cast_nonneg d : (0:ℝ) ≤ d)]

/-- The native receiver has Frobenius norm at most every power strictly above
the square-root scale with high probability on both calibrated schedules. -/
theorem native_receiver_frob_good_all_slacks {ε β : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hβ : 1/2 < β) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let Z := nativeReceiver v (aspect d (m d)) (source ε c (witness hε hu).size d)
      frobInner Z Z ≤ ((d:ℝ)^β)^2) := by
  let S := (witness hε hu).size
  have ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) := by
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (witness hε hu).endpointPrimalAdmissible
    · exact (witness hε hu).endpointDualAdmissible
  have ht := ((tendsto_rpow_neg_atTop (by linarith : 0 < 2*β-1)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (600000:ℝ)
  apply feedback_good_of_rate (by simpa only [mul_zero,ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ht)
  filter_upwards [calibrated_native_inputs hε hu fam,ha.aspect_range,
    (positiveLocalizedActivation_mass_tendsto.comp (degree_tendsto hu)).eventually_le_const
      (by norm_num : (1:ℝ)<4)] with d h hg hcoeff
  let γ := aspect d (m d)
  let H := source ε c S d
  let f := retainedWith ε c S d
  let E := fun v : Fin (m d) → Fin d → ℝ => frobInner (nativeReceiver v γ H) (nativeReceiver v γ H)
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast h.1
  have hc : (∑ j : Fin (12*degree ε d+2+1), activationCoefficients (degree ε d) j.val^2) ≤ 4 := by
    rw [←show (∑ j : Fin (12*degree ε d+2+1), primalActivationCoefficients (degree ε d) j.val^2) =
      (∑ j : Fin (12*degree ε d+2+1), activationCoefficients (degree ε d) j.val^2) by
        simp only [primalActivationCoefficients,neg_sq],primalActivationCoefficients_mass]
    exact hcoeff
  have hm := h.2.2.1
  unfold retainedWith at hm
  rw [retained_leadingVariance_eq _ _ _ _ h.2.1] at hm
  have hM : (∫ v, E v ∂gaussianSample d (m d)) ≤ 600000*d :=
    native_receiver_energy (γ:=γ) h.1 (by dsimp [γ,aspect]; positivity) hg.2 (by dsimp [γ,aspect];exact le_of_eq (by ring))
      f (retained_support_proper _ _ _ _ h.2.1) hm hc
  have hp (i j : Fin d) : IsPolyFn (fun v : Fin (m d) → Fin d → ℝ => nativeReceiver v γ H i j) := by
    simp only [nativeReceiver,rawVerticalLeading,LinearMap.sum_apply,LinearMap.smul_apply,verticalLevel,
      Finsupp.linearCombination_apply,Finsupp.sum,Matrix.sum_apply,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
    apply IsPolyFn.add _ ((evaluateFramed_isPolyFn H i j).smul _)
    apply IsPolyFn.sum
    intro l _
    apply IsPolyFn.smul
    exact IsPolyFn.sum _ fun τ _ => (((FramedShape.stem l τ.wrap).toShape.matrix_isPolyFn i j).smul _).smul _
  have hI : Integrable E (gaussianSample d (m d)) := by
    apply IsPolyFn.integrable
    simp only [E,frobInner_eq_sum]
    exact IsPolyFn.sum _ fun i _ => IsPolyFn.sum _ fun j _ => (hp i j).mul (hp i j)
  have htail := GaussianPairCollisionProbability.nonnegative_moment_tail_le (gaussianSample d (m d))
    E (fun _ => frobInner_self_nonneg _) 1 (by simpa using hI) (((d:ℝ)^β)^2) _ (by positivity) (by simpa using hM)
  simp only [not_le]
  apply htail.trans
  apply ENNReal.ofReal_le_ofReal
  rw [pow_one,←Real.rpow_natCast ((d:ℝ)^β) 2,←Real.rpow_mul hd0.le,mul_div_assoc]
  apply le_of_eq
  congr 1
  nth_rw 1 [←Real.rpow_one (d:ℝ)]
  rw [←Real.rpow_sub hd0]
  congr 1
  push_cast
  ring

theorem native_receiver_frob_good {ε β : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hs : ε ≤ 1/4)
    (hβ : 1/2 < β) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let Z := nativeReceiver v (aspect d (m d)) (source ε c (witness hε hu).size d)
      frobInner Z Z ≤ ((d:ℝ)^β)^2) := by
  clear hs
  exact native_receiver_frob_good_all_slacks hε hu hβ fam

/-- Unconditional baseline for the actual signed collision-plus-source scalar. -/
theorem reference_pairing_above_half_all_slacks {ε β : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hβ : 1/2 < β) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ReferencePairingPower β ε m c (witness hε hu).size := by
  let S := (witness hε hu).size
  have ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) := by
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (witness hε hu).endpointPrimalAdmissible
    · exact (witness hε hu).endpointDualAdmissible
  have hF := native_receiver_frob_good_all_slacks hε hu hβ fam
  refine ⟨64+10^11,by norm_num,?_⟩
  apply ((hF.and (inverse_gates ha)).and (native_pair_error_good_all_slacks hε hu (by linarith : 0 < β) fam)).mono
  filter_upwards [ha.aspect_range,feedback_dimensions ha,eventually_ge_atTop (1:ℕ)] with d hg hm hd v h
  let γ := aspect d (m d)
  let H := source ε c S d
  let Y := projPerp v (1:Mat d)
  let a := frobInner Y (nativeReceiver v γ H)
  let t := frobInner Y (collisionConvolution v γ H+(1-γ)⁻¹ • evaluateFramed v H)
  have hM := (gramMatrix_inv_eq_rankOne (by omega : d ≠ 0) v (isUnit_det_of_mp_window hg.1 hg.2 h.1.2.1)).1
  have hy := (WishartProjection.frob_projected_identity_le_wishartStatistic hm.2.2.ne' v hM).trans h.1.2.2.1
  have ha : |a| ≤ 64*(d:ℝ)^β := abs_pair_le (by norm_num) (by positivity)
    (by norm_num;exact hy) h.1.1
  have he : |a-t| ≤ 10^11*(d:ℝ)^β := h.2
  have ht : |t| ≤ |a|+|a-t| := by simpa using abs_sub a (a-t)
  change |t| ≤ _
  nlinarith only [ht,ha,he]

theorem reference_pairing_above_half {ε β : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hs : ε ≤ 1/4)
    (hβ : 1/2 < β) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ReferencePairingPower β ε m c (witness hε hu).size := by
  clear hs
  exact reference_pairing_above_half_all_slacks hε hu hβ fam

end EllipsoidFitting.Roadmap.VerticalPolynomial
