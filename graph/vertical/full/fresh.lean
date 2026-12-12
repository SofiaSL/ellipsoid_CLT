import graph.vertical.actual.fresh_primitive
import graph.vertical.root.single
import graph.vertical.initial.joint.prefix_alignment
import graph.vertical.initial.derivative.terminal_eventual
import graph.vertical.other.collision_core_reduction

/-!
# Fresh

This module collects the following parts, each in its own section:

- `fresh_collision_comparison`
- `fresh_core_reduction`
-/

/-! ## `fresh_collision_comparison` -/

section

open Matrix Polynomial
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MPInsertion.GaussianIBP
open GaussianPolynomialEnergy ProperRecursion OriginalEstimatesProof
  HorizontalMPEvolution WrapTelescope FreshBoundaryCovariance FreshBoundaryPairContractions
  SeedFirstWrapContractions VerticalRepeatedRowSplit VerticalLongNormalOccupied
  VerticalLongFiniteCoefficients MPForcedRecurrence
variable {d m : ℕ}

/-- The literal finite fresh-label boundary coefficient at each actual
source. Its source-square subtraction and both orientations are retained. -/
noncomputable def boundaryPairLeadingMatrix (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  (((m-τ.squares : ℕ) : ℝ)/(d : ℝ)^2) • (τ.toShape.matrix v+(τ.toShape.matrix v)ᵀ)

noncomputable def boundaryPairLeadingRawResponse (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) : Mat d :=
  rawPrimitiveConvolution v γ (forcingPrimitive
    (boundaryInitialOf H (fun τ=>boundaryPairLeadingMatrix τ v))
    (boundaryForcingOf H (fun τ=>boundaryPairLeadingMatrix τ v))) T

private noncomputable def fullFreshSectorResponse (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) (B : FramedShape → Mat d) : Mat d :=
  rawPrimitiveConvolution v γ (forcingPrimitive (boundaryInitialOf H B) (boundaryForcingOf H B)) T

private theorem boundaryInitialOf_add_fullFresh (H : FramedCombination) (B C : FramedShape → Mat d) :
    boundaryInitialOf H (fun τ=>B τ+C τ)=boundaryInitialOf H B+boundaryInitialOf H C := by
  simp only [boundaryInitialOf,smul_add,Finset.sum_add_distrib]
  abel

private theorem boundaryForcingOf_add_fullFresh (H : FramedCombination) (B C : FramedShape → Mat d)
    (n : ℕ) :
    boundaryForcingOf H (fun τ=>B τ+C τ) n=boundaryForcingOf H B n+boundaryForcingOf H C n := by
  cases n <;> simp only [boundaryForcingOf,smul_add,Finset.sum_add_distrib] <;> abel

private theorem forcingPrimitive_add_fullFresh (i j : Mat d) (E F : ℕ → Mat d) (n : ℕ) :
    forcingPrimitive (i+j) (fun r=>E r+F r) n=forcingPrimitive i E n+forcingPrimitive j F n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [forcingPrimitive_succ,ih,forcingPrimitive_succ,forcingPrimitive_succ]
    abel

private theorem fullFreshSectorResponse_add (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) (B C : FramedShape → Mat d) :
    fullFreshSectorResponse H v γ T (fun τ=>B τ+C τ)=
      fullFreshSectorResponse H v γ T B+fullFreshSectorResponse H v γ T C := by
  have he : boundaryForcingOf H (fun τ=>B τ+C τ)=
      fun n=>boundaryForcingOf H B n+boundaryForcingOf H C n :=
    funext (boundaryForcingOf_add_fullFresh H B C)
  simp only [fullFreshSectorResponse,boundaryInitialOf_add_fullFresh,he,
    rawPrimitiveConvolution,forcingPrimitive_add_fullFresh,map_add,smul_add,Finset.sum_add_distrib]

/-- The full fresh response has exactly the original leading boundary,
pair remainder and other-fresh profiles, at the same primitive cutoff. -/
theorem actualFreshCoordinateRawResponse_eq_leading_remainder_other
    (H : FramedCombination) (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) :
    actualFreshCoordinateRawResponse H v γ T=
      boundaryPairLeadingRawResponse H v γ T+boundaryPairRawResponse H v γ T+
        otherFreshRawResponse H v γ T := by
  have he : (fun τ=>freshSampleCoordinateCollision τ v)=
      fun τ=>(boundaryPairLeadingMatrix τ v+boundaryPairRemainder τ v)+otherFreshCoordinateCollision τ v := by
    funext τ
    rw [freshCoordinateCollision_eq_pair_add_other,boundaryPairCollision_eq]
    rfl
  change fullFreshSectorResponse H v γ T (fun τ=>freshSampleCoordinateCollision τ v)=_
  rw [he,fullFreshSectorResponse_add,fullFreshSectorResponse_add]
  rfl

/-- The pair REMAINDER cancels exactly in the complete other collision.
No probability budget for that remainder is needed in this decomposition. -/
theorem otherCollisionRawResponse_eq_initial_root_fullFresh_sub_leading
    (H : FramedCombination) (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) :
    otherCollisionRawResponse H v γ T=
      sourceDerivativeInitialRawResponse H v γ T+rootSingleCombinedRawResponse H v γ T+
        actualFreshCoordinateRawResponse H v γ T-boundaryPairLeadingRawResponse H v γ T := by
  rw [otherCollisionRawResponse_eq_four_sectors,
    actualFreshCoordinateRawResponse_eq_leading_remainder_other]
  abel

/-- The direct insertion comparison retains full fresh forcing and only
its literal finite leading boundary counterterm. -/
theorem otherInsertionError_eq_fullFresh_comparison
    (H : FramedCombination) (v : Fin m → Fin d → ℝ) (γ : ℝ) (L : ℕ) :
    otherCollisionRawResponse H v γ (L+2)-
      MPInsertion.actualFeatureInsertionLift v γ L (evaluateFramed v H)=
      sourceDerivativeInitialRawResponse H v γ (L+2)+rootSingleCombinedRawResponse H v γ (L+2)+
        actualFreshCoordinateRawResponse H v γ (L+2)-boundaryPairLeadingRawResponse H v γ (L+2)-
          MPInsertion.actualFeatureInsertionLift v γ L (evaluateFramed v H) := by
  rw [otherCollisionRawResponse_eq_initial_root_fullFresh_sub_leading]

/-- Exact alignment for the remaining primary operator identification.
Both raw endpoint levels, the selected-root difference and the separate
terminal q_(L+2) multiplier remain visible. -/
theorem otherInsertionError_eq_fullFresh_aligned
    (H : FramedCombination) (v : Fin m → Fin d → ℝ) (γ : ℝ) (L : ℕ) :
    otherCollisionRawResponse H v γ (L+2)-
      MPInsertion.actualFeatureInsertionLift v γ L (evaluateFramed v H)=
      (rootSingleCombinedRawResponse H v γ (L+2)-rootSingleCombinedInitialPrefix H v γ L)+
        aeval (offdiagLiftConstraint v) (rawPrimitivePrefixPolynomial γ (L+1))
          (sourceDerivativeInitial H v+rootSingleCombinedInitial H v)+
        aeval (offdiagLiftConstraint v) (rawMPPrimitivePolynomial γ (L+2))
          (sourceDerivativeInitial H v)+actualFreshCoordinateRawResponse H v γ (L+2)-
        boundaryPairLeadingRawResponse H v γ (L+2)-
        MPInsertion.actualFeatureInsertionLift v γ L (evaluateFramed v H) := by
  have hi := initialJointPrefixAlignment H v γ L
  rw [otherInsertionError_eq_fullFresh_comparison]
  have he : sourceDerivativeInitialRawResponse H v γ (L+2)+rootSingleCombinedRawResponse H v γ (L+2)=
      (rootSingleCombinedRawResponse H v γ (L+2)-rootSingleCombinedInitialPrefix H v γ L)+
      (sourceDerivativeInitialRawResponse H v γ (L+2)+rootSingleCombinedInitialPrefix H v γ L) := by abel
  rw [he,hi]
  abel

end EllipsoidFitting.Graph.MPInsertion.GaussianIBP

end

/-! ## `fresh_core_reduction` -/

section

open Matrix Polynomial MeasureTheory Filter
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied
open ProperRecursion OriginalEstimatesProof Quantitative CompressedLiftGram HorizontalMPEvolution
  MPInverse MPForcedRecurrence WrapTelescope VerticalLongFiniteCoefficients MPInsertion.GaussianIBP
variable {d m : ℕ}

/-- The literal primary comparison retains the common initial prefix,
whole fresh forcing, finite leading boundary counterterm and insertion.
The boundary pair remainder has canceled exactly. -/
noncomputable def fullFreshCore (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (L : ℕ) : Mat d :=
  aeval (offdiagLiftConstraint v) (rawPrimitivePrefixPolynomial γ (L+1))
    (sourceDerivativeInitial H v+rootSingleCombinedInitial H v)+
    actualFreshCoordinateRawResponse H v γ (L+2)-boundaryPairLeadingRawResponse H v γ (L+2)-
      MPInsertion.actualFeatureInsertionLift v γ L (evaluateFramed v H)

theorem otherInsertionError_eq_root_terminal_fullFreshCore (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (L : ℕ) :
    otherCollisionRawResponse H v γ (L+2)-
      MPInsertion.actualFeatureInsertionLift v γ L (evaluateFramed v H)=
      (rootSingleCombinedRawResponse H v γ (L+2)-rootSingleCombinedInitialPrefix H v γ L)+
        initialDerivativeTerminal H v γ (L+2)+fullFreshCore H v γ L := by
  rw [otherInsertionError_eq_fullFresh_aligned]
  unfold fullFreshCore initialDerivativeTerminal
  abel

/-- On the same source and MP gates, only the proved root difference and
terminal mode are charged. No boundary-remainder failure is charged, and
no estimate on the literal full-fresh core is assumed. -/
theorem eventually_otherInsertionError_failure_le_fullFreshCore (ε κ : ℝ) (hκ : 1280 ≤ κ) :
    ∀ᶠ d : ℕ in atTop, ∀ (H : FramedCombination) (N Dv : ℕ) (A RH R : ℝ),
      HorizontalBudget H Dv A → 0 ≤ A →
      (rawVertexBudget N Dv : ℝ) ≤ Real.log (d : ℝ) →
      ∀ (m : ℕ) (γ : ℝ), 0 < m → 2*((m : ℝ)/(d : ℝ)^2)=γ → 1/4 ≤ γ → γ ≤ 3/4 →
      gaussianSample d m {v | QFBound (evaluateFramed v H) RH ∧
        QFBound (offdiagGram v-(1+γ) • (1 : Mat m)) (2*Real.sqrt γ*(1001/1000 : ℝ)) ∧
        ¬QFBound (otherCollisionRawResponse H v γ (mpLongInverseCap κ d N)-
          MPInsertion.actualFeatureInsertionLift v γ (mpLongInverseCap κ d N-2) (evaluateFramed v H))
          ((controlledRootSectorRadius κ+1)*
            (rawGraphNoise d (sharpenedTraceOrder ε d) N Dv A+tailEnvelope (63/64 : ℝ) N)+R)} ≤
        ENNReal.ofReal (3/(128*(d : ℝ)^2))+
        gaussianSample d m {v | QFBound (evaluateFramed v H) RH ∧
          QFBound (offdiagGram v-(1+γ) • (1 : Mat m)) (2*Real.sqrt γ*(1001/1000 : ℝ)) ∧
          ¬QFBound (fullFreshCore H v γ (mpLongInverseCap κ d N-2)) R} := by
  have hκ0 : 0 ≤ κ := by linarith only [hκ]
  filter_upwards [eventually_rootSingleCombinedRawResponse_sub_initial_failure_le ε κ hκ0,
    eventually_initialDerivativeTerminal_failure_le κ hκ,
    eventually_longCap_fits_original_source_size κ hκ,
    eventually_sharpenedTraceOrder ε,eventually_ge_atTop (1 : ℕ)]
    with d hroot hterminal hcapacity horder hd H N Dv A RH R hH hA hbudget m γ hm hcal hγ hγ1
  let T:=mpLongInverseCap κ d N
  let L:=T-2
  let B:=rawGraphNoise d (sharpenedTraceOrder ε d) N Dv A+tailEnvelope (63/64 : ℝ) N
  let RootBad : Set (Fin m → Fin d → ℝ):={v | ¬QFBound
    (rootSingleCombinedRawResponse H v γ T-rootSingleCombinedInitialPrefix H v γ L)
      (controlledRootSectorRadius κ*B)}
  let TerminalBad : Set (Fin m → Fin d → ℝ):={v |
    QFBound (offdiagGram v-(1+γ) • (1 : Mat m)) (2*Real.sqrt γ*(1001/1000 : ℝ)) ∧
    ¬QFBound (initialDerivativeTerminal H v γ T) B}
  let CoreBad : Set (Fin m → Fin d → ℝ):={v |
    QFBound (evaluateFramed v H) RH ∧
    QFBound (offdiagGram v-(1+γ) • (1 : Mat m)) (2*Real.sqrt γ*(1001/1000 : ℝ)) ∧
    ¬QFBound (fullFreshCore H v γ L) R}
  have hT : 2 ≤ T := (hcapacity N Dv hbudget m γ hcal hγ).1
  have hLT : L+2=T := by dsimp [L];omega
  have hL : L ≤ mpLongInverseCap κ d N := Nat.sub_le _ _
  have hr : gaussianSample d m RootBad ≤ ENNReal.ofReal (1/(64*(d : ℝ)^2)) := by
    have hh:=hroot H N Dv L A hH hA hbudget hL m γ hm hcal hγ hγ1
    simpa only [RootBad,controlledRootSectorRadius,hLT,B] using hh
  have htail : tailEnvelope (1/16 : ℝ) N ≤ tailEnvelope (63/64 : ℝ) N := by
    unfold tailEnvelope
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) (by norm_num : (1/16 : ℝ) ≤ 63/64) N) (by positivity)
  have ht : gaussianSample d m TerminalBad ≤ ENNReal.ofReal (1/(128*(d : ℝ)^2)) := by
    have hq : 1 ≤ sharpenedTraceOrder ε d := by have hh:=horder.2.1;omega
    have hratio : (m : ℝ)/(d : ℝ)^2=γ/2 := by linarith only [hcal]
    have hh:=hterminal H N Dv (sharpenedTraceOrder ε d) A γ hH hA hq hbudget m hratio hγ hγ1
    refine (measure_mono ?_).trans hh
    intro v hv
    exact ⟨hv.1,fun hg=>hv.2 (hg.mono (add_le_add le_rfl htail))⟩
  have hsub : {v : Fin m → Fin d → ℝ |
      QFBound (evaluateFramed v H) RH ∧
      QFBound (offdiagGram v-(1+γ) • (1 : Mat m)) (2*Real.sqrt γ*(1001/1000 : ℝ)) ∧
      ¬QFBound (otherCollisionRawResponse H v γ T-
        MPInsertion.actualFeatureInsertionLift v γ L (evaluateFramed v H))
          ((controlledRootSectorRadius κ+1)*B+R)}⊆(RootBad∪TerminalBad)∪CoreBad := by
    intro v hv
    by_cases hrGood : QFBound
        (rootSingleCombinedRawResponse H v γ T-rootSingleCombinedInitialPrefix H v γ L)
          (controlledRootSectorRadius κ*B)
    · by_cases htGood : QFBound (initialDerivativeTerminal H v γ T) B
      · by_cases hcGood : QFBound (fullFreshCore H v γ L) R
        · have he:=otherInsertionError_eq_root_terminal_fullFreshCore H v γ L
          rw [hLT] at he
          have hsum:=(hrGood.add htGood).add hcGood
          rw [←he] at hsum
          exact (hv.2.2 (hsum.mono (by ring_nf;exact le_rfl))).elim
        · exact Or.inr ⟨hv.1,hv.2.1,hcGood⟩
      · exact Or.inl (Or.inr ⟨hv.2.1,htGood⟩)
    · exact Or.inl (Or.inl hrGood)
  have hμ : gaussianSample d m (RootBad∪TerminalBad) ≤
      ENNReal.ofReal (1/(64*(d : ℝ)^2))+ENNReal.ofReal (1/(128*(d : ℝ)^2)) :=
    (measure_union_le _ _).trans (add_le_add hr ht)
  have hcost : ENNReal.ofReal (1/(64*(d : ℝ)^2))+ENNReal.ofReal (1/(128*(d : ℝ)^2))=
      ENNReal.ofReal (3/(128*(d : ℝ)^2)) := by
    rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    have hd0 : (d : ℝ)≠0 := by exact_mod_cast (by omega : d≠0)
    field_simp [hd0]
    ring
  have hh:=(measure_mono (μ:=gaussianSample d m) hsub).trans
    ((measure_union_le _ _).trans (add_le_add hμ le_rfl))
  simpa only [hcost,CoreBad,T,L,B] using hh

end EllipsoidFitting.Graph.VerticalLongNormalOccupied

end
