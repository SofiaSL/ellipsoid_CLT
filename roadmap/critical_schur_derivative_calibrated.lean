import roadmap.critical_schur_derivative_reference
import roadmap.critical_vertical_polynomial
import roadmap.critical_schur_normal_calibrated

open Filter Matrix MeasureTheory Topology
open scoped Classical BigOperators ENNReal
namespace EllipsoidFitting.Roadmap.VerticalPolynomial
open Quantitative EllipsoidFitting.Graph ProperRecursion polynomialWitness OriginalEstimatesProof
  VerticalLongFiniteCoefficients VerticalLongNormalOccupied HorizontalMPEvolution CompressedLiftGram GramRankOne
open private near_trial_gates calibrated_backtrack_inputs from roadmap.critical_window_construction
open private inverse_gates from roadmap.critical_vertical_polynomial
open private normal_horizon_factor from roadmap.critical_schur_normal_calibrated

local notation "horizon" => (fun d : ℕ => ⌈1280*Real.log (d:ℝ)⌉₊)

/-- On both calibrated sample schedules the signed initial source-derivative contribution
of the projected collision reference is at most every positive prescribed power. -/
theorem calibrated_initial_derivative_reference {ε η : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    (hη : 0<η) {m : ℕ→ℕ} {c : ℕ→ℕ→ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    let S := (witness hε hu).size
    GaussianSampleGood (fun d (v : Fin (m d)→ Fin d→ℝ) =>
      |frobInner (projPerp v (1:Mat d)) (sourceDerivativeInitialRawResponse
        (source ε c S d) v (aspect d (m d)) (horizon d))| ≤ (d:ℝ)^η) := by
  intro S
  let P := witness hε hu
  let γ (d : ℕ) := aspect d (m d)
  let G (d : ℕ) (v : Fin (m d)→ Fin d→ℝ) := feedbackWindow (γ d) v ∧
    frobInner (projPerp v (1:Mat d)) (projPerp v (1:Mat d))≤4096
  let E (d : ℕ) (v : Fin (m d)→ Fin d→ℝ) := |frobInner (projPerp v (1:Mat d))
    (sourceDerivativeInitialRawResponse (source ε c S d) v (γ d) (horizon d))|≤(d:ℝ)^η
  have ha : AdmissibleFamily 0 1 m γ := by
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact P.endpointPrimalAdmissible
    · exact P.endpointDualAdmissible
  have hG : GaussianSampleGood G := by
    apply ((near_trial_gates ha).and (inverse_gates ha)).mono
    filter_upwards [feedback_dimensions ha,ha.aspect_range] with d hm hg v h
    have hM := (gramMatrix_inverse_of_offdiag_window v hg.1 hg.2 h.1.1).1
    exact ⟨h.1.1,(WishartProjection.frob_projected_identity_le_wishartStatistic hm.2.2.ne' v hM).trans h.2.2.1⟩
  have hp : GaussianSampleGood (fun d v => G d v → E d v) := by
    let C : ℝ := 2707200000000
    have ht := ((tendsto_rpow_neg_atTop hη).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul C
    apply feedback_good_of_rate (r:=fun d => ENNReal.ofReal (C*(d:ℝ)^(-η))) (by simpa using ENNReal.tendsto_ofReal ht)
    have h64 := ((tendsto_rpow_atTop (show 0<η/4 by positivity)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 64
    filter_upwards [ha.aspect_range,feedback_dimensions ha,calibrated_deleted_source_energy hε hu hs fam,
      calibrated_backtrack_inputs hε hu hs fam,normal_horizon_factor hη,h64] with d hg hm hD hdata hN hc
    let f := retainedWith ε c S d
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hm.2.2.ne'
    have hd := hdata.1
    have hd' : 0<(d:ℝ) := by exact_mod_cast hd
    let t := (d:ℝ)^(η/2)
    have ht' : 0< t := Real.rpow_pos_of_pos hd' _
    change (64:ℝ)≤(d:ℝ)^(η/4) at hc
    have hrad : 128*primitiveFrobConstant*((horizon d:ℝ)+1)*t ≤ (d:ℝ)^η := by
      have hx : 0≤2*primitiveFrobConstant*((horizon d:ℝ)+1) := by unfold primitiveFrobConstant;positivity
      have h := mul_le_mul_of_nonneg_right (mul_le_mul hN hc (by norm_num : (0:ℝ)≤64)
        (Real.rpow_nonneg hd'.le _)) ht'.le
      calc
        _ = (2*primitiveFrobConstant*((horizon d:ℝ)+1)*64)*t := by ring
        _ ≤ _ := h
        _ = _ := by dsimp only [t];rw [←Real.rpow_add hd',←Real.rpow_add hd'];congr 1;ring
    have hf : ∀t∈f.support,Cactus.Proper t := retained_support_proper _ _ _ _ hdata.2.2.1
    have htail := initial_derivative_reference_tail hd hg.1 hg.2 (degree ε d) f hf (horizon d) ht' (hD n hn)
    change gaussianSample d (m d) {v | ¬(feedbackWindow (γ d) v ∧
      frobInner (projPerp v (1:Mat d)) (projPerp v (1:Mat d))≤4096 → |frobInner (projPerp v (1:Mat d))
        (sourceDerivativeInitialRawResponse (source ε c S d) v (γ d) (horizon d))|≤(d:ℝ)^η)} ≤ _
    rw [hn]
    refine (measure_mono ?_).trans (htail.trans ?_)
    · intro v h
      exact ⟨(not_imp.mp h).1.1,(not_imp.mp h).1.2,lt_of_le_of_lt hrad (lt_of_not_ge (not_imp.mp h).2)⟩
    · apply ENNReal.ofReal_le_ofReal
      apply le_of_eq
      dsimp only [t,C]
      rw [←Real.rpow_mul_natCast hd'.le,show (η/2)*(2:ℕ)=η by push_cast;ring,Real.rpow_neg hd'.le,div_eq_mul_inv]
  exact (hG.and hp).mono (.of_forall fun _ _ h=>h.2 h.1)

end EllipsoidFitting.Roadmap.VerticalPolynomial
