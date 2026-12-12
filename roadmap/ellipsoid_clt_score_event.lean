import roadmap.ellipsoid_clt_score_support
import roadmap.ellipsoid_clt_offset_directional
import roadmap.ellipsoid_clt_global_capacity

/-!
# Measurability of the common three-slice test

At a fixed weight the existence of a trace-one slice point with score
above a closed threshold is closed by compactness. Excluding two such
possibilities gives an open condition. The remaining projection over
weights is measurable by sigma-compactness of the locally closed set.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real Matrix
open scoped RealInnerProductSpace Topology
namespace EllipsoidFitting.CriticalCLT.Offset.Score
open TighterWindow
open private compact_trace_one from roadmap.ellipsoid_clt_global_capacity
variable {d n : ℕ} {v : Cloud d n} {s D c : ℝ}

def Reach (v : Cloud d n) (w : Fin n → ℝ) (x D b : ℝ) :=
  ∃ X, InPilotSlice v x X ∧ -(D+b) ≤ sliceScore v w x X

def Strict (v : Cloud d n) (s D c : ℝ) :=
  ∃ w, Reach v w (-s) D (3*c/2) ∧
    ¬ Reach v w 0 D (-c/2) ∧ ¬ Reach v w (2*s) D (7*c/2)

theorem Strict.test (h : Strict v s D c) : ScoreTest v s D c := by
  obtain ⟨w,⟨Y,hY,hy⟩,h₁,h₂⟩ := h
  refine ⟨w,Y,hY,hy,fun X hX => ?_,fun X hX => ?_⟩
  · have hx := lt_of_not_ge (show ¬ -(D + -c/2) ≤ sliceScore v w 0 X from fun hh =>
      h₁ ⟨X,hX,hh⟩)
    linarith only [hx]
  exact le_of_not_ge fun hh => h₂ ⟨X,hX,hh⟩

private abbrev Space (d n : ℕ) := (Cloud d n × ℝ) × (Fin n → ℝ)
private def reaches (d n : ℕ) (x b : ℝ) : Set (Space d n) :=
  {p | Reach p.1.1 p.2 x p.1.2 b}

private theorem closed_reach (d n : ℕ) (x b : ℝ) : IsClosed (reaches d n x b) := by
  let K := {X : Mat d | X.PosSemidef ∧ X.trace = 1}
  let : CompactSpace K := isCompact_iff_compactSpace.mp (compact_trace_one d)
  let B := {p : Space d n × K |
    (∀ i : Fin n, i.val < pilotCount d n →
      p.1.1.1 i ⬝ᵥ (p.2.val *ᵥ p.1.1.1 i) = 1-(4+x)/d) ∧
    -(p.1.1.2+b) ≤ sliceScore p.1.1.1 p.1.2 x p.2.val}
  have hB : IsClosed B := by
    unfold B
    simp only [Set.ofPred_and,Set.ofPred_forall]
    refine (isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq ?_
      continuous_const).inter (isClosed_le (by fun_prop) ?_)
    · exact Continuous.dotProduct (by fun_prop) (Continuous.matrix_mulVec (by fun_prop) (by fun_prop))
    · unfold sliceScore
      refine continuous_finsetSum _ fun i _ => Continuous.mul (by fun_prop) (Continuous.sub ?_ continuous_const)
      have hi : Continuous (fun p : Space d n × K => p.1.1.1 i) := by fun_prop
      have hx : Continuous (fun p : Space d n × K => p.2.val) := by fun_prop
      exact hi.dotProduct (hx.matrix_mulVec hi)
  have he : reaches d n x b = Prod.fst '' B := by
    ext p
    constructor
    · rintro ⟨X,⟨hX,ht,he⟩,hs⟩
      exact ⟨(p,⟨X,hX,ht⟩),⟨he,hs⟩,rfl⟩
    · rintro ⟨⟨p,X⟩,⟨he,hs⟩,rfl⟩
      exact ⟨X.val,⟨X.property.1,X.property.2,he⟩,hs⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ hB

theorem strict_meas (d n : ℕ) (s c : ℝ) :
    MeasurableSet {v : Cloud d n | Strict v s (-pilotSurplusRV v) c} := by
  let S := reaches d n (-s) (3*c/2) ∩
    ((reaches d n 0 (-c/2))ᶜ ∩ (reaches d n (2*s) (7*c/2))ᶜ)
  have hs : IsLocallyClosed S := (closed_reach _ _ _ _).isLocallyClosed.inter
    (((closed_reach _ _ _ _).isOpen_compl.inter
      (closed_reach _ _ _ _).isOpen_compl).isLocallyClosed)
  have : LocallyCompactSpace S := hs.locallyCompactSpace
  have hc : IsSigmaCompact S := isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
  have he : MeasurableSet (Prod.fst '' S) := by
    obtain ⟨K,hK,hU⟩ := hc.image continuous_fst
    rw [← hU]
    exact MeasurableSet.iUnion fun i => (hK i).isClosed.measurableSet
  have hm := he.preimage (measurable_id.prodMk (measurable_pilotSurplusRV d n).neg)
  refine hm.congr (Set.ext fun v => ?_)
  constructor
  · rintro ⟨⟨⟨u,D⟩,w⟩,hw,he⟩
    change (u,D) = (v,-pilotSurplusRV v) at he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact ⟨w,hw⟩
  · rintro ⟨w,hw⟩
    exact ⟨((v,-pilotSurplusRV v),w),hw,rfl⟩

def failure (d n : ℕ) (s c : ℝ) : Set (Cloud d n) :=
  {v | 400*c ≤ -pilotSurplusRV v ∧ ¬Strict v s (-pilotSurplusRV v) c}

theorem failure_meas (d n : ℕ) (s c : ℝ) : MeasurableSet (failure d n s c) :=
  (measurableSet_le measurable_const (measurable_pilotSurplusRV d n).neg).inter
    (strict_meas _ _ _ _).compl

end EllipsoidFitting.CriticalCLT.Offset.Score
