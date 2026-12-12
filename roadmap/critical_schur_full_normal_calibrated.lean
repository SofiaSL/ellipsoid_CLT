import roadmap.critical_window_construction
import roadmap.critical_schur_normal_response
import roadmap.critical_vertical_polynomial

open Matrix Filter MeasureTheory Topology
open scoped BigOperators Classical ENNReal
namespace EllipsoidFitting.Roadmap.VerticalPolynomial
open Quantitative EllipsoidFitting.Graph ProperRecursion polynomialWitness OriginalEstimatesProof
  VerticalLongFiniteCoefficients VerticalLongNormalOccupied VerticalTailVariance GramRankOne CompressedLiftGram
open private near_trial_gates calibrated_backtrack_inputs from roadmap.critical_window_construction
open private inverse_gates from roadmap.critical_vertical_polynomial

local notation "horizon" => (fun d : ℕ => ⌈1280*Real.log (d:ℝ)⌉₊)

private noncomputable def normalTailConstant : ℝ := 4*primitiveFrobConstant^2*480*300000001

private theorem normal_logn_rate {ε : ℝ} (he : 0<ε) :
    ∀ᶠ d : ℕ in atTop, let T := horizon d
      4*primitiveFrobConstant^2*((T:ℝ)+1)^5*(480*((T:ℝ)+1+300000000)/(d:ℝ))/(seedRate ε d)^2 ≤
      normalTailConstant*(d:ℝ)^(-(ε/2)) := by
  filter_upwards [horizon_fourth_rpow (show 0<ε/4 by positivity),eventually_gt_atTop (0:ℕ)] with d h hd
  intro T
  let t := (T:ℝ)+2
  have ht : 1≤ t := by dsimp only [t];linarith only [Nat.cast_nonneg (α:=ℝ) T]
  have hT0 : 0≤(T:ℝ) := Nat.cast_nonneg _
  have hd' : 0<(d:ℝ) := by exact_mod_cast hd
  have h1 : ((T:ℝ)+1)^5*((T:ℝ)+1+300000000) ≤ 300000001*t^8 := by
    have ha : (T:ℝ)+1≤ t := by dsimp only [t];linarith
    have hb : (T:ℝ)+1+300000000 ≤ 300000001*t := by dsimp only [t];linarith only [hT0]
    apply (mul_le_mul (pow_le_pow_left₀ (by positivity) ha _) hb (by positivity) (by positivity)).trans
    rw [show t^5*(300000001*t)=300000001*t^6 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by decide : 6≤8)) (by norm_num)
  have h2 : t^8≤(d:ℝ)^(ε/2) := by
    rw [show t^8=(t^4)^2 by ring]
    apply (pow_le_pow_left₀ (by positivity) h 2).trans_eq
    rw [←Real.rpow_mul_natCast hd'.le]
    congr 1;push_cast;ring
  have heq : (d:ℝ)*(seedRate ε d)^2 = (d:ℝ)^ε := by
    unfold seedRate
    rw [←Real.rpow_mul_natCast hd'.le]
    nth_rw 1 [←Real.rpow_one (d:ℝ)]
    rw [←Real.rpow_add hd']
    congr 1;push_cast;ring
  have h3 : 4*primitiveFrobConstant^2*((T:ℝ)+1)^5*(480*((T:ℝ)+1+300000000)/(d:ℝ))/(seedRate ε d)^2 =
      (4*primitiveFrobConstant^2*480)*(((T:ℝ)+1)^5*((T:ℝ)+1+300000000))/(d:ℝ)^ε := by
    rw [←heq]; ring
  rw [h3,div_eq_mul_inv]
  calc
    _ ≤ ((4*primitiveFrobConstant^2*480)*(300000001*(d:ℝ)^(ε/2)))*((d:ℝ)^ε)⁻¹ := by
      apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (Real.rpow_nonneg hd'.le ε))
      exact mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))) (by positivity)
    _ = _ := by
      rw [←Real.rpow_neg hd'.le]
      dsimp only [normalTailConstant]
      rw [show -(ε/2)=ε/2+(-ε) by ring,Real.rpow_add hd'];ring

/-- The complete normal-occupied response of the retained near-critical horizontal
source is bounded by the seed radius after the entire logarithmic MP recurrence. -/
theorem calibrated_normal_frob {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ→ℕ} {c : ℕ→ℕ→ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    let S := (witness hε hu).size
    GaussianSampleGood (fun d (v : Fin (m d)→ Fin d→ℝ) =>
      let Z := normalOccupiedRawResponse (source ε c S d) v (aspect d (m d)) (horizon d)
      frobInner Z Z ≤ (seedRate ε d)^2) := by
  intro S
  let P := witness hε hu
  have ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) := by
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact P.endpointPrimalAdmissible
    · exact P.endpointDualAdmissible
  let E := fun d (v : Fin (m d)→ Fin d→ℝ) =>
    let Z := normalOccupiedRawResponse (source ε c S d) v (aspect d (m d)) (horizon d)
    frobInner Z Z ≤ (seedRate ε d)^2
  have ht := ((tendsto_rpow_neg_atTop (show 0<ε/2 by positivity)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul normalTailConstant
  have hp : GaussianSampleGood (fun d v => feedbackWindow (aspect d (m d)) v → E d v) := by
    apply feedback_good_of_rate (r:=fun d => ENNReal.ofReal (normalTailConstant*(d:ℝ)^(-(ε/2)))) (by simpa using ENNReal.tendsto_ofReal ht)
    filter_upwards [calibrated_deleted_source_energy hε hu hs fam,calibrated_backtrack_inputs hε hu hs fam,
      normal_logn_rate hε,ha.aspect_range,feedback_dimensions ha] with d hD hdata hR hγ hm
    let f := retainedWith ε c S d
    let γ := aspect d (m d)
    have hpos := hm.2.2
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hn' : m d=n+1 := hn
    have hd : 0< d := hdata.1
    have hcal : ((n+1:ℕ):ℝ)/(d:ℝ)^2≤γ/2 := by rw [←hn'];dsimp only [γ,aspect];apply le_of_eq;ring
    have hf : ∀t∈f.support,Cactus.Proper t := retained_support_proper _ _ _ _ hdata.2.2.1
    have hv : orderedMass γ f≤1 := by
      have := hdata.2.2.2.2.1
      unfold retainedWith at this
      rwa [retained_leadingVariance_eq _ _ _ _ hdata.2.2.1] at this
    have hr : 0< seedRate ε d := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hd) _
    have htail := full_normal_response_frob_tail hd hγ.1 hγ.2 hcal (degree ε d) f hf hv (horizon d) hr (hD n hn) hdata.2.2.2.2.2
    change gaussianSample d (m d) {v | ¬(feedbackWindow γ v → frobInner
      (normalOccupiedRawResponse (source ε c S d) v γ (horizon d))
      (normalOccupiedRawResponse (source ε c S d) v γ (horizon d)) ≤ (seedRate ε d)^2)} ≤ _
    rw [hn]
    simp only [not_imp,feedbackWindow,not_le]
    exact htail.trans (ENNReal.ofReal_le_ofReal hR)
  exact ((near_trial_gates ha).and hp).mono (.of_forall fun d v h => h.2 h.1.1)

theorem calibrated_normal_response {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ→ℕ} {c : ℕ→ℕ→ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    let S := (witness hε hu).size
    GaussianSampleGood (fun d (v : Fin (m d)→ Fin d→ℝ) =>
      QFBound (normalOccupiedRawResponse (source ε c S d) v (aspect d (m d)) (horizon d)) (seedRate ε d)) := by
  intro S
  apply (calibrated_normal_frob hε hu hs fam).mono
  exact .of_forall fun d v h => QFBound_of_frobInner_self_le (normalOccupiedRawResponse_isSymm _ _ _ _)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _) h

/-- The normal-occupied part of the actual projected reference pairing already
has a vanishing magnitude on both calibrated schedules. -/
theorem calibrated_normal_projected_pair {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ→ℕ} {c : ℕ→ℕ→ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    let S := (witness hε hu).size
    GaussianSampleGood (fun d (v : Fin (m d)→ Fin d→ℝ) => |frobInner (projPerp v (1:Mat d))
      (normalOccupiedRawResponse (source ε c S d) v (aspect d (m d)) (horizon d))|≤64*seedRate ε d) := by
  intro S
  let P := witness hε hu
  have ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) := by
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact P.endpointPrimalAdmissible
    · exact P.endpointDualAdmissible
  apply ((calibrated_normal_frob hε hu hs fam).and ((near_trial_gates ha).and (inverse_gates ha))).mono
  filter_upwards [feedback_dimensions ha,ha.aspect_range] with d hm hg v h
  let Y := projPerp v (1:Mat d)
  let Z := normalOccupiedRawResponse (source ε c S d) v (aspect d (m d)) (horizon d)
  have hM := (gramMatrix_inverse_of_offdiag_window v hg.1 hg.2 h.2.1.1).1
  have hy : frobInner Y Y≤4096 :=
    (WishartProjection.frob_projected_identity_le_wishartStatistic hm.2.2.ne' v hM).trans h.2.2.2.1
  have hn : 0 ≤ seedRate ε d := Real.rpow_nonneg (Nat.cast_nonneg _) _
  change |frobInner Y Z|≤64*seedRate ε d
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs]
  apply (frobInner_sq_le_self_mul_self Y Z).trans
  exact (mul_le_mul hy h.1 (frobInner_self_nonneg Z) (by norm_num : (0:ℝ)≤4096)).trans_eq (by ring)

end EllipsoidFitting.Roadmap.VerticalPolynomial
