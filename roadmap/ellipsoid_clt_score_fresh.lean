import roadmap.ellipsoid_clt_score_three
import roadmap.ellipsoid_clt_support_refresh

/-!
# Conditional resampling in the score test
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real Matrix
open scoped RealInnerProductSpace Topology
namespace EllipsoidFitting.CriticalCLT.Offset.Score
open TighterWindow BlockSampling
open private SupportAlignment.refresh SupportAlignment.refresh_preserving
  from roadmap.ellipsoid_clt_refresh
variable {d n : ℕ} {s c : ℝ}

private theorem fresh_slice (v y : Cloud d n) (x : ℝ) (X : Mat d) :
    InPilotSlice (SupportAlignment.refresh (v,y)) x X ↔ InPilotSlice v x X := by
  unfold InPilotSlice
  refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun i => ?_
  by_cases hi : i.val < pilotCount d n
  · simp [SupportAlignment.refresh,block,hi.not_ge]
  · simp [hi]

private theorem fresh_deficit (v y : Cloud d n) :
    pilotSurplusRV (SupportAlignment.refresh (v,y)) = pilotSurplusRV v := by
  rw [pilotSurplusRV,pilotSurplusRV,Spectral.fresh_dimension]

private def index (hr : lastBlockSize d ≤ n) (i : Fin (lastBlockSize d)) : Fin n :=
  ⟨pilotCount d n + i.val, by unfold pilotCount; omega⟩

private theorem inj (hr : lastBlockSize d ≤ n) : Function.Injective (index hr) := by
  intro i j h
  have : pilotCount d n + i.val = pilotCount d n + j.val := congrArg Fin.val h
  exact Fin.ext (Nat.add_left_cancel this)

private theorem fresh_index (hr : lastBlockSize d ≤ n) (v y : Cloud d n)
    (i : Fin (lastBlockSize d)) : SupportAlignment.refresh (v,y) (index hr i) = y (index hr i) := by
  simp [SupportAlignment.refresh,block,index]

def pilotBad (d n : ℕ) (s ε : ℝ) : Set (Cloud d n) :=
  {v | log d < -pilotSurplusRV v} ∪ ({v | ¬Localized v (pilotCount d n)} ∪ {v | ¬Three v s ε})

attribute [local irreducible] radius tol slack ζ in
theorem score_budget (hc : 0 < c) (hcs : c = kappa/4*s^2) (hs : |s| ≤ 1/2)
    (h : Scales d (c/100)) (hr : lastBlockSize d ≤ n) :
    (pilotLawMeasure d n).real
      {v | 400*c ≤ -pilotSurplusRV v ∧ ¬ScoreTest v s (-pilotSurplusRV v) c} ≤
      (pilotLawMeasure d n).real (pilotBad d n s (c/100)) + 3*((1+cost (c/100))/log d) := by
  have hb : 0 ≤ 3*((1+cost (c/100))/log d) := by
    have := cost_pos h.eps
    have := h.pos
    positivity
  have hm := failure_meas d n s c
  have hp := SupportAlignment.refresh_preserving d n
  refine (measureReal_mono (s₁:={v : Cloud d n | 400*c ≤ -pilotSurplusRV v ∧ ¬ScoreTest v s (-pilotSurplusRV v) c})
    (s₂:=failure d n s c) (fun v hv => ⟨hv.1,fun ht => hv.2 ht.test⟩)
    (measure_ne_top _ _)).trans ?_
  rw [← hp.measureReal_preimage hm.nullMeasurableSet]
  apply sections_bound (hm.preimage hp.measurable) hb le_rfl
  intro v hv
  have hd : -pilotSurplusRV v ≤ log d := le_of_not_gt fun hh => hv (.inl hh)
  have hv' : Localized v (pilotCount d n) := Classical.byContradiction fun hh => hv (.inr (.inl hh))
  have ht : Three v s (c/100) := Classical.byContradiction fun hh => hv (.inr (.inr hh))
  change (pilotLawMeasure d n).real {y | 400*c ≤ -pilotSurplusRV (SupportAlignment.refresh (v,y))
    ∧ ¬Strict (SupportAlignment.refresh (v,y)) s (-pilotSurplusRV (SupportAlignment.refresh (v,y))) c} ≤ _
  by_cases hD : 400*c ≤ -pilotSurplusRV v
  · simp only [fresh_deficit,hD,true_and]
    exact conditional (f:=fun y => SupportAlignment.refresh (v,y)) hc hcs hs h rfl (inj hr) hv'
      (fresh_index hr v) (fresh_slice v) hD hd ht
  · simpa [fresh_deficit,hD] using hb

end EllipsoidFitting.CriticalCLT.Offset.Score
