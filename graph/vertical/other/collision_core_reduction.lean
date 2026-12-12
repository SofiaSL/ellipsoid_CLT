import graph.vertical.root.single
import graph.vertical.fresh.boundary_eventual
import graph.vertical.long

open Matrix MeasureTheory Polynomial Filter Topology
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied
open ProperRecursion CompressedLiftGram MPInverse HorizontalMPEvolution
  FreshBoundaryCovariance VerticalRootPairGramWick.Selected
  VerticalRootPairGramWick.FixedSourceWalk OriginalEstimatesProof Quantitative
variable {d m : ℕ}

/-- Exactly the sectors which remain after the controlled later-root
and unrestricted boundary-pair responses have been removed. -/
noncomputable def collisionCore (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (L : ℕ) : Mat d :=
  sourceDerivativeInitialRawResponse H v γ (L+2) +
    rootSingleCombinedInitialPrefix H v γ L -
    usedRowsBoundaryPairRawResponse H v γ (L+2) +
    (otherFreshRawResponse H v γ (L+2) -
      MPInsertion.actualFeatureInsertionLift v γ L (evaluateFramed v H))

noncomputable def controlledRootSectorRadius (κ : ℝ) : ℝ :=
  4*rawRootPairGaussianTraceRadius*rootPrefixFundingConstant κ

/-- Literal algebraic removal of the two proved-small sectors. The
source-derivative initial term, used-row subtraction, and fresh-coordinate
minus insertion term are all retained in the displayed core. -/
 theorem otherInsertionError_eq_controlled_add_core (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (L : ℕ) :
    otherCollisionRawResponse H v γ (L+2) -
        MPInsertion.actualFeatureInsertionLift v γ L (evaluateFramed v H) =
      (rootSingleCombinedRawResponse H v γ (L+2) -
        rootSingleCombinedInitialPrefix H v γ L) +
      unrestrictedBoundaryPairRawResponse H v γ (L+2) + collisionCore H v γ L := by
  rw [otherInsertionError_eq_explicit_sectors]
  unfold collisionCore
  abel

/-- The actual unresolved bracket reduces to its literal core, on the
same source and MP gates. The two removed actual sectors together use
only 1/(32d²); no bound on the core is assumed. -/
 theorem eventually_otherInsertionError_failure_le_core (ε κ : ℝ) (hκ : 1280 ≤ κ) :
    ∀ᶠ d : ℕ in atTop, ∀ (H : FramedCombination) (N Dv : ℕ) (A RH R : ℝ),
      HorizontalBudget H Dv A → 0 ≤ A →
      (rawVertexBudget N Dv : ℝ) ≤ Real.log (d : ℝ) →
      ∀ (m : ℕ) (γ : ℝ), 0 < m → 2*((m : ℝ)/(d : ℝ)^2)=γ →
      1/4 ≤ γ → γ ≤ 3/4 →
      gaussianSample d m {v |
        QFBound (evaluateFramed v H) RH ∧
        QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
          (2*Real.sqrt γ*(1001/1000 : ℝ)) ∧
        ¬QFBound (otherCollisionRawResponse H v γ (mpLongInverseCap κ d N) -
          MPInsertion.actualFeatureInsertionLift v γ (mpLongInverseCap κ d N-2)
            (evaluateFramed v H))
          ((controlledRootSectorRadius κ+1)*
            (rawGraphNoise d (sharpenedTraceOrder ε d) N Dv A + tailEnvelope (63/64) N)+R)} ≤
        ENNReal.ofReal (1/(32*(d : ℝ)^2)) +
          gaussianSample d m {v |
            QFBound (evaluateFramed v H) RH ∧
            QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
              (2*Real.sqrt γ*(1001/1000 : ℝ)) ∧
            ¬QFBound (collisionCore H v γ (mpLongInverseCap κ d N-2)) R} := by
  have hκ0 : 0 ≤ κ := by linarith
  filter_upwards [eventually_rootSingleCombinedRawResponse_sub_initial_failure_le ε κ hκ0,
    eventually_unrestrictedBoundaryPairRawResponse_failure_le κ hκ0,
    eventually_longCap_fits_original_source_size κ hκ,
    eventually_sharpenedTraceOrder ε, eventually_ge_atTop (1 : ℕ)]
    with d hroot hboundary hcapacity horder hd H N Dv A RH R hH hA hbudget m γ hm hcal hγ hγ1
  let T := mpLongInverseCap κ d N
  let L := T-2
  let B := rawGraphNoise d (sharpenedTraceOrder ε d) N Dv A + tailEnvelope (63/64) N
  let RootBad : Set (Fin m → Fin d → ℝ) := {v | ¬QFBound
    (rootSingleCombinedRawResponse H v γ T - rootSingleCombinedInitialPrefix H v γ L)
      (controlledRootSectorRadius κ*B)}
  let BoundaryBad : Set (Fin m → Fin d → ℝ) := {v |
    QFBound (offdiagGram v-(1+γ) • (1 : Mat m)) (2*Real.sqrt γ*(1001/1000 : ℝ)) ∧
      ¬QFBound (unrestrictedBoundaryPairRawResponse H v γ T) B}
  let CoreBad : Set (Fin m → Fin d → ℝ) := {v |
    QFBound (evaluateFramed v H) RH ∧
    QFBound (offdiagGram v-(1+γ) • (1 : Mat m)) (2*Real.sqrt γ*(1001/1000 : ℝ)) ∧
      ¬QFBound (collisionCore H v γ L) R}
  have hcap := hcapacity N Dv hbudget m γ hcal hγ
  have hT : 2 ≤ T := hcap.1
  have hLT : L+2=T := by dsimp [L]; omega
  have hL : L ≤ mpLongInverseCap κ d N := Nat.sub_le _ _
  have hr : gaussianSample d m RootBad ≤ ENNReal.ofReal (1/(64*(d : ℝ)^2)) := by
    have hh := hroot H N Dv L A hH hA hbudget hL m γ hm hcal hγ hγ1
    simpa only [RootBad, controlledRootSectorRadius, hLT, B] using hh
  have htail : tailEnvelope (1/16 : ℝ) N ≤ tailEnvelope (63/64) N := by
    unfold tailEnvelope
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) (by norm_num : (1/16 : ℝ) ≤ 63/64) N) (by positivity)
  have hb : gaussianSample d m BoundaryBad ≤ ENNReal.ofReal (1/(64*(d : ℝ)^2)) := by
    have hq : 1 ≤ sharpenedTraceOrder ε d := by have hh := horder.2.1; omega
    have hratio : (m : ℝ)/(d : ℝ)^2=γ/2 := by linarith only [hcal]
    have hh := hboundary H N Dv (sharpenedTraceOrder ε d) A γ hH hA hq hbudget m hratio hγ hγ1
    refine (measure_mono ?_).trans hh
    intro v hv
    exact ⟨hv.1, fun hg => hv.2 (hg.mono (add_le_add le_rfl htail))⟩
  have hsub : {v : Fin m → Fin d → ℝ |
      QFBound (evaluateFramed v H) RH ∧
      QFBound (offdiagGram v-(1+γ) • (1 : Mat m)) (2*Real.sqrt γ*(1001/1000 : ℝ)) ∧
      ¬QFBound (otherCollisionRawResponse H v γ T -
        MPInsertion.actualFeatureInsertionLift v γ L (evaluateFramed v H))
          ((controlledRootSectorRadius κ+1)*B+R)} ⊆ (RootBad ∪ BoundaryBad) ∪ CoreBad := by
    intro v hv
    by_cases hrGood : QFBound
        (rootSingleCombinedRawResponse H v γ T - rootSingleCombinedInitialPrefix H v γ L)
          (controlledRootSectorRadius κ*B)
    · by_cases hbGood : QFBound (unrestrictedBoundaryPairRawResponse H v γ T) B
      · by_cases hcGood : QFBound (collisionCore H v γ L) R
        · have he := otherInsertionError_eq_controlled_add_core H v γ L
          rw [hLT] at he
          have hsum := (hrGood.add hbGood).add hcGood
          rw [←he] at hsum
          exact (hv.2.2 (hsum.mono (by ring_nf; exact le_rfl))).elim
        · exact Or.inr ⟨hv.1, hv.2.1, hcGood⟩
      · exact Or.inl (Or.inr ⟨hv.2.1, hbGood⟩)
    · exact Or.inl (Or.inl hrGood)
  have hμ : gaussianSample d m (RootBad ∪ BoundaryBad) ≤
      ENNReal.ofReal (1/(64*(d : ℝ)^2)) + ENNReal.ofReal (1/(64*(d : ℝ)^2)) :=
    (measure_union_le _ _).trans (add_le_add hr hb)
  have he : ENNReal.ofReal (1/(64*(d : ℝ)^2)) + ENNReal.ofReal (1/(64*(d : ℝ)^2)) =
      ENNReal.ofReal (1/(32*(d : ℝ)^2)) := by
    rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    field_simp [hd0]
    ring
  have hh := (measure_mono (μ:=gaussianSample d m) hsub).trans
    ((measure_union_le _ _).trans (add_le_add hμ le_rfl))
  simpa only [he, CoreBad, T, L, B] using hh

end EllipsoidFitting.Graph.VerticalLongNormalOccupied
