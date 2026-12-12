import roadmap.ellipsoid_clt_level_free_mean
import roadmap.ellipsoid_clt_level_probe_paired

/-!
# Drift of the uncapped section

The rough estimate controls early stopping. In the other ranges the
signed polynomial error enters the upper bound on the increment.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
namespace EllipsoidFitting.CriticalCLT.Level.Free
open TighterWindow Spectral
open PilotWidth (inverseWidth cutoffTime log_atTop)
open PilotWidth.Shift (D)

/-- One-sided conditional comparison for the free dimension.
Paper: Removing the operator cap, equation (U8). -/
theorem driftEstimate (a : ℝ) : DriftEstimate a := by
  filter_upwards [log_atTop.eventually_ge_atTop (10^20),log_atTop.eventually_ge_atTop (|a|+4),
    log_atTop.eventually_ge_atTop (driftCost a),log_atTop.eventually_ge_atTop (2*Real.exp 2),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |drift a|),
    eventually_ge_atTop 1000000] with d hl ha hc he hda hd
  intro m j v hr hb K I
  have hD : 4 < (d:ℝ) := by exact_mod_cast (by omega : 4 < d)
  have ha' : a < d := by linarith only [ha,le_abs_self a,log_le_self (show 0 ≤ (d:ℝ) by positivity)]
  have h := widths hD ha' hl hr hb
  have hs : ∀ x ∈ K, (toMat x).PosSemidef := fun x hx => ((mem_free_inner a v j _).mp hx).1
  constructor
  · obtain ⟨E,hE,hp,hg⟩ := test_rough h hd hs
    apply rough_mean h hd hE hp
    intro g hx
    have hg' := hg g hx
    obtain ⟨w,hw,_,hh⟩ := hg'.near
    exact pairedPart_rough a ha (by omega) hl h.high hg'.hermitian hg'.directional hg'.powers
      hw hh hg'.length
  intro B hB hgap
  obtain ⟨E,hE,hp,hg⟩ := test_refined h hd hs hgap
  refine refined_mean h hd hB hc he hda hs hE hp (fun x hx => (hg x hx).1) ?_
  intro g hx
  obtain ⟨hg',hg''⟩ := hg g hx
  obtain ⟨w,hw,_,hh⟩ := hg'.near
  exact pairedPart_refined a ha (by omega) hl h.high hg'.hermitian hg'.directional hg'.powers
    hw hh hg'.length hB hg''

end EllipsoidFitting.CriticalCLT.Level.Free
