import roadmap.ellipsoid_clt_score_free_width
import roadmap.ellipsoid_clt_score_complete

/-!
# The last-block score estimate from the fixed-level free section estimates
-/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Matrix
open scoped RealInnerProductSpace Topology
namespace EllipsoidFitting.CriticalCLT.Offset
open TighterWindow
variable {m : ℕ → ℕ} {α : ℝ}

namespace Score

attribute [local irreducible] radius tol slack ζ in
theorem FreeEstimate.width (hf : FreeEstimate m) (hm : CriticalScale m α) : Estimate m := by
  intro x hx ε he
  let η := min ε 1
  have hη : 0 < η := lt_min he zero_lt_one
  have ht := (pilot_tight hm).add ((pilot_localized hm).add (hf x hx η hη))
  simp only [add_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ ht
  filter_upwards [scales hη (min_le_right _ _),eventually_ge_atTop 1000000] with d h hd
  refine le_trans ?_ ((measureReal_union_le _ _).trans
    (add_le_add le_rfl (measureReal_union_le _ _)))
  refine measureReal_mono (fun v hv => ?_) (measure_ne_top _ _)
  by_contra hh
  have ha : |pilotSurplusRV v| ≤ log d := le_of_not_gt fun ht => hh (.inl ht)
  have hb : Localized v (pilotCount d (m d)) := Classical.byContradiction fun ht => hh (.inr (.inl ht))
  have hc : FreeBounds v x η := Classical.byContradiction fun ht => hh (.inr (.inr ht))
  obtain ⟨W,hW,hW',hT,hb'⟩ := level_of_free h hd hx ha hb hc
  exact hv ⟨W,hW,hW',hT,hb'.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))⟩

end Score

/-- The two-sided score test follows from fixed-level free statistical
dimensions and four signed shifted energies per level. -/
theorem scoreEstimate_of_free (hm : CriticalScale m α) (hf : Score.FreeEstimate m) : ScoreEstimate m :=
  scoreEstimate_of_width hm (hf.width hm)

end EllipsoidFitting.CriticalCLT.Offset
