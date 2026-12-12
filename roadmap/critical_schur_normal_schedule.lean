import roadmap.critical_schur_normal_initial
import proof.polynomial.vertical.feedback

open Filter Matrix MeasureTheory Topology
open scoped BigOperators Classical ENNReal
namespace EllipsoidFitting.Roadmap.VerticalPolynomial
open Quantitative EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof
  polynomialWitness VerticalLongNormalOccupied VerticalLongFiniteCoefficients RemainingScaffold.FreshQuadraticGate

/-- Uniform asymptotic removal of the initial normal-occupied impulse on any schedule.
The propagation horizon may vary with dimension. -/
theorem initial_normal_response_good {η : ℝ} (he : 0<η) {m N : ℕ→ℕ} (γ : ℕ→ℝ) (H : ℕ→ FramedCombination)
    (hdim : ∀ᶠ d : ℕ in atTop, 0 < m d ∧ 1/4≤γ d ∧ γ d≤3/4)
    (hrow : ∀ᶠ d in atTop, ∀τ∈(H d).support,τ.DegreeFourRows)
    (hD : ∀ᶠ d in atTop, ∀ n, m d=n+1 → ∀ r : Fin (n+1),
      let Δ (v : Fin (n+1)→ Fin d→ℝ) := evaluateFramed v (H d)-evaluateFramed (deleteRow r v) (H d)
      (∫v, frobInner (Δ v) (Δ v) ∂gaussianSample d (n+1))≤4800000000*d/((n+1:ℕ):ℝ))
    (hN : ∀ᶠ d in atTop, 2*primitiveFrobConstant*((N d:ℝ)+1)≤(d:ℝ)^(η/4))
    (hG : GaussianSampleGood (m:=m) (fun d v => feedbackWindow (γ d) v)) :
    GaussianSampleGood (m:=m) (fun d v => QFBound (initialNormalResponse v (γ d) (H d) (N d))
      ((d:ℝ)^(-1/2+η/2))) := by
  let E := fun d (v : Fin (m d)→ Fin d→ℝ) => QFBound (initialNormalResponse v (γ d) (H d) (N d)) ((d:ℝ)^(-1/2+η/2))
  have ht := ((tendsto_rpow_neg_atTop (show 0<η/2 by positivity)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (144000000000:ℝ)
  have hp : GaussianSampleGood (m:=m) (fun d v => feedbackWindow (γ d) v → E d v) := by
    apply feedback_good_of_rate (r:=fun d => ENNReal.ofReal (144000000000*(d:ℝ)^(-(η/2)))) (by simpa using ENNReal.tendsto_ofReal ht)
    filter_upwards [hdim,hrow,hD,hN,eventually_gt_atTop (0:ℕ)] with d hdim hr hcost hlen hd
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hdim.1.ne'
    have hd' : 0<(d:ℝ) := by exact_mod_cast hd
    let u := (d:ℝ)^(-1/2+η/4)
    have hu : 0< u := Real.rpow_pos_of_pos hd' _
    have hrad : 2*primitiveFrobConstant*((N d:ℝ)+1)*u≤(d:ℝ)^(-1/2+η/2) := by
      apply (mul_le_mul_of_nonneg_right hlen hu.le).trans_eq
      rw [show u=(d:ℝ)^(-1/2+η/4) from rfl,←Real.rpow_add hd'];congr 1;ring
    have htail := initial_normal_response_tail hd (H d) hr (N d) hdim.2.1 hdim.2.2 hu (hcost n hn)
    change gaussianSample d (m d) {v | ¬(feedbackWindow (γ d) v → QFBound (initialNormalResponse v (γ d) (H d) (N d)) ((d:ℝ)^(-1/2+η/2)))}≤_
    rw [hn]
    refine (measure_mono (fun v h => ?_) : _≤ gaussianSample d (n+1) {v | feedbackWindow (γ d) v ∧
      ¬ QFBound (initialNormalResponse v (γ d) (H d) (N d)) (2*primitiveFrobConstant*((N d:ℝ)+1)*u)}).trans (htail.trans ?_)
    · exact ⟨(not_imp.mp h).1,fun hv => (not_imp.mp h).2 (hv.mono hrad)⟩
    · apply ENNReal.ofReal_le_ofReal
      apply le_of_eq
      have heq : (d:ℝ)*u^2 = (d:ℝ)^(η/2) := by
        dsimp only [u]
        rw [←Real.rpow_mul_natCast hd'.le]
        nth_rw 1 [← Real.rpow_one (d:ℝ)]
        rw [←Real.rpow_add hd'];congr 1;push_cast;ring
      rw [heq,Real.rpow_neg hd'.le,div_eq_mul_inv]
  exact (hG.and hp).mono (.of_forall fun d v h => h.2 h.1)

end EllipsoidFitting.Roadmap.VerticalPolynomial
