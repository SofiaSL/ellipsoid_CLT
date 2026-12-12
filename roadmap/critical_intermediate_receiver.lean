import roadmap.critical_intermediate_radial_root
import roadmap.critical_intermediate_propagated
import roadmap.critical_intermediate_derivative

/-! # Removing the centered signed collision

The finite derivative, normal, double, and single-coordinate errors and the
newest-root response together control the centered collision after subtracting
the exact derivative receiver and the projected signed creation field. -/

open Matrix Filter Topology MeasureTheory Asymptotics
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.VerticalPolynomial
open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof
  Quantitative.polynomialWitness VerticalLongFiniteCoefficients VerticalLongNormalOccupied

private theorem trial_sub_receiver {d m : ℕ} (v : Fin m → Fin d → ℝ) (γ : ℝ)
    (H : FramedCombination) :
    verticalDiagonalTrialRemainder v γ H - verticalReceiverRemainder v γ H =
      centeredCollisionResidual v γ H := by
  unfold verticalDiagonalTrialRemainder verticalReceiverRemainder centeredCollisionResidual
  rw [←verticalTraceFreePart_sub]
  congr 1
  abel

private theorem root_radius_small {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hκ : exponent ε ≤ 1/45) :
    (fun d : ℕ => (d:ℝ)^(-(3/40:ℝ)) + 1/(degree ε d:ℝ)^4) =o[atTop]
      inverseDegreeCube (degree ε) := by
  have hpow := quadraticDegree.neg_power (degree_tendsto hu) (by norm_num : (3:ℝ)<4)
  apply (neg_power_small hε hu (show 1/2-ε < 3/40 by unfold exponent at hκ;linarith)).add
  simpa only [Real.rpow_neg (Nat.cast_nonneg _),Real.rpow_ofNat,one_div] using hpow

/-- A tail estimate for the newest-root response pays the last term of the
centered collision. The remaining constants and rates are deterministic. -/
theorem intermediate_centered_collision_of_root {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hκ : exponent ε ≤ 1/45) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c) {r : ℕ → ℝ}
    (hr : r =o[atTop] inverseDegreeCube (degree ε))
    (hroot : GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      QFBound (rootSingleCombinedRawResponse (source ε c (witness hε hu).size d) v
        (aspect d (m d)) ⌈1280*Real.log (d:ℝ)⌉₊) (r d))) :
    ∃ e : ℕ → ℝ, e =o[atTop] inverseDegreeCube (degree ε) ∧
      GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
        QFBound (centeredCollisionResidual v (aspect d (m d)) (source ε c (witness hε hu).size d)) (e d)) := by
  have hbudget : 1/2-ε < 3/40 := by unfold exponent at hκ;linarith
  have hp := (neg_power_small hε hu hbudget).const_mul_left (8*primitiveFrobConstant*1282^2)
  have hq := (neg_power_small hε hu (show 1/2-ε < 3/8 by linarith)).const_mul_left 6
  have h9 : (fun d : ℕ => 2/(d:ℝ)^9) =o[atTop] inverseDegreeCube (degree ε) := by
    simpa only [Real.rpow_neg (Nat.cast_nonneg _),Real.rpow_ofNat,div_eq_mul_inv] using
      (neg_power_small hε hu (show 1/2-ε < 9 by linarith)).const_mul_left 2
  refine ⟨_,(hp.add hq).add ((h9.add hr).const_mul_left 2),?_⟩
  apply (((intermediate_trial_sub_shared hε hu hκ fam).and
    (calibrated_shared_sub_kernel_good hε hu hκ fam)).and
    (calibrated_kernel_sub_receiver_of_root hε hu hκ fam r hroot)).mono
  exact Eventually.of_forall fun d v h => by
    simpa only [sub_add_sub_cancel,trial_sub_receiver] using (h.1.1.add h.1.2).add h.2

/-- The centered collision has radius strictly below the activation slack,
including the signed newest-root term and the exact derivative receiver. -/
theorem intermediate_centered_collision_good {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hκ : exponent ε ≤ 1/45) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∃ e : ℕ → ℝ, e =o[atTop] inverseDegreeCube (degree ε) ∧
      GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
        QFBound (centeredCollisionResidual v (aspect d (m d)) (source ε c (witness hε hu).size d)) (e d)) :=
  intermediate_centered_collision_of_root hε hu hκ fam (root_radius_small hε hu hκ)
    (intermediate_signed_root_good hε hu hκ fam)

end EllipsoidFitting.Roadmap.VerticalPolynomial
