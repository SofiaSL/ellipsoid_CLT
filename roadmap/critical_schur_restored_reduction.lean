import roadmap.critical_schur_full_normal_calibrated
import graph.vertical.full.fresh

open Matrix MeasureTheory Filter Topology
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.VerticalPolynomial
open Quantitative EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof polynomialWitness
  VerticalLongNormalOccupied VerticalLongFiniteCoefficients HorizontalMPEvolution MPForcedRecurrence
  CompressedLiftGram CompressedLiftGram.PolynomialDiagonal RemainingScaffold.FreshQuadraticGate
  WrapTelescope

local notation "horizon" => (fun d : ℕ => ⌈1280*Real.log (d:ℝ)⌉₊)

/-- The restored matrix retaining the derivative, newest-root, fresh-coordinate and finite
boundary contributions together with both original diagonal trials and the identity feedback. -/
noncomputable def restoredRemainingCollision {d m : ℕ} (v : Fin m→ Fin d→ℝ)
    (γ : ℝ) (H : FramedCombination) (U : ℝ) : Mat d :=
  let p := verticalDiagonalPolynomial (d:=d) γ
  let w := directSourceWeight H p v
  verticalTraceFreePart (otherCollisionRawResponse H v γ (horizon d)+
    (1-γ)⁻¹ • (offdiagLift v (trialWeights v γ p w)-RestoredColumn.restoredDiagonal v γ H U-
      (((1:Fin m→ℝ) ⬝ᵥ w)/(d:ℝ)) • projPerp v (1:Mat d)))

private theorem raw_normal_remainder {d m : ℕ} (v : Fin m→ Fin d→ℝ) (γ : ℝ)
    (H : FramedCombination) (N : ℕ) :
    rawPrimitiveConvolution v γ (forcingPrimitive (-horizontalPositiveInitialCollision H v)
      (collisionRemainderForcing H v)) N=normalOccupiedRawResponse H v γ N+otherCollisionRawResponse H v γ N := by
  have hf : collisionRemainderForcing H v=fun n=>normalForcing H v n+otherForcing H v n :=
    funext (collisionForcing_eq_normal_add_other H v)
  rw [collisionInitial_eq_normal_add_other,hf]
  simp only [normalOccupiedRawResponse,otherCollisionRawResponse,rawPrimitiveConvolution,
    forcingPrimitive_add,map_add,smul_add,Finset.sum_add_distrib]

theorem restored_sub_remaining {d m : ℕ} (v : Fin m→ Fin d→ℝ) (γ : ℝ)
    (H : FramedCombination) (U : ℝ) :
    restoredCollisionResidual v γ H U-restoredRemainingCollision v γ H U=
      verticalTraceFreePart (normalOccupiedRawResponse H v γ (horizon d)) := by
  unfold restoredCollisionResidual restoredRemainingCollision
  rw [←verticalTraceFreePart_sub,raw_normal_remainder]
  congr 1
  abel

/-- For both calibrated witnesses the normal-occupied matrix can be excised from
the *actual restored collision* at twice the calibrated seed radius, without any
probabilistic premise on the surviving terms. The identity holds at every cutoff U. -/
theorem calibrated_restored_sub_remaining {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ→ℕ} {c : ℕ→ℕ→ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    let S := (witness hε hu).size
    GaussianSampleGood (fun d (v : Fin (m d)→ Fin d→ℝ) => ∀U : ℝ,
      QFBound (restoredCollisionResidual v (aspect d (m d)) (source ε c S d) U-
        restoredRemainingCollision v (aspect d (m d)) (source ε c S d) U) (2*seedRate ε d)) := by
  intro S
  apply (calibrated_normal_response hε hu hs fam).mono
  filter_upwards [eventually_gt_atTop (0:ℕ)] with d hd v h U
  rw [restored_sub_remaining]
  exact verticalTraceFreePart_qf hd h

/-- The residual estimate required in the critical-window construction follows by bounding
only the remaining restored matrix. The verified normal part contributes o(K⁻³). -/
theorem calibrated_restored_of_remaining {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ→ℕ} {c : ℕ→ℕ→ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    (r : ℕ→ℝ) (hr : r =o[atTop] inverseDegreeCube (degree ε))
    (hrest : GaussianSampleGood (fun d (v : Fin (m d)→ Fin d→ℝ) => QFBound
      (restoredRemainingCollision v (aspect d (m d)) (source ε c (witness hε hu).size d)
        ((d:ℝ)^(1/2+ε/16))) (r d))) :
    ∃ s : ℕ→ℝ, s =o[atTop] inverseDegreeCube (degree ε) ∧
      GaussianSampleGood (fun d (v : Fin (m d)→ Fin d→ℝ) => QFBound
        (restoredCollisionResidual v (aspect d (m d)) (source ε c (witness hε hu).size d)
          ((d:ℝ)^(1/2+ε/16))) (s d)) := by
  refine ⟨fun d=>2*seedRate ε d+r d,((seedRate_small hε hu).const_mul_left 2).add hr,?_⟩
  apply ((calibrated_restored_sub_remaining hε hu hs fam).and hrest).mono
  exact .of_forall fun d v h=>by simpa only [sub_add_cancel] using (h.1 ((d:ℝ)^(1/2+ε/16))).add h.2

end EllipsoidFitting.Roadmap.VerticalPolynomial
