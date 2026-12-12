import roadmap.ellipsoid_clt_joint_control
import roadmap.ellipsoid_clt_level_middle
import roadmap.ellipsoid_clt_level_probe_shifted
import roadmap.ellipsoid_clt_joint_projection

/-!
# Regularity of the coupled histories

Combine simultaneous estimates before applying a stopping argument.
The angular test on the larger cone is needed only as long as both
dimension inequalities remain valid.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Matrix
open scoped RealInnerProductSpace Topology
namespace EllipsoidFitting.CriticalCLT.Level.Joint
open TighterWindow Spectral GOE.Mixed
variable {n : ℕ → ℕ} {a α : ℝ}

private lemma word_rate : Tendsto (fun d : ℕ => 1/(d:ℝ)^18) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : (18:ℕ) ≠ 0)).comp
    tendsto_natCast_atTop_atTop)

theorem routine (hm : CriticalScale n α) (hb : Shift.BandEstimate a n) :
    Tendsto (fun d => (pilotLawMeasure d (n d)).real {v | ¬Routine a v}) atTop (𝓝 0) := by
  have hx := Shift.mixedEstimate hm hb
  unfold Shift.BandEstimate at hb
  unfold Shift.MixedEstimate at hx
  have ht := hb.add (word_rate.add (word_rate.add hx))
  simp only [add_zero] at ht
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ ht
  filter_upwards [middle_simultaneous a n,late_simultaneous a n,PilotWidth.eventually_small_sample hm]
    with d h₁ h₂ hd
  refine le_trans ?_ ((measureReal_union_le _ _).trans (add_le_add le_rfl
    ((measureReal_union_le _ _).trans (add_le_add h₁
      ((measureReal_union_le _ _).trans (add_le_add h₂ le_rfl))))))
  refine measureReal_mono (fun v hv => ?_) (measure_ne_top _ _)
  by_contra hh
  have hg : history a v ∈ PilotWidth.Shift.held d (n d) (pilotCount d (n d)+1) :=
    Classical.byContradiction fun h => hh (.inl h)
  apply hv
  intro l hl
  have hu : l < n d := hl.trans_le (Nat.sub_le _ _)
  have hsq : n d ≤ d^2 := by exact_mod_cast hd.1
  refine ⟨hg l (by omega),fun hm' h => hh (.inr (.inl ⟨l,hu.le,hm',h⟩)),fun ht' => ⟨?_,?_⟩⟩
  · exact fun h => hh (.inr (.inr (.inl ⟨l,hu.le,ht',hu.trans_le hsq,h⟩)))
  exact Classical.byContradiction fun h => hh (.inr (.inr (.inr ⟨l,hl.le,ht',h⟩)))

theorem prepared (hm : CriticalScale n α) (hb : Shift.BandEstimate a n) :
    Tendsto (fun d => (pilotLawMeasure d (n d)).real {v | ¬Prepared a v}) atTop (𝓝 0) := by
  have ht := (routine hm hb).add (Free.simultaneous hm (Free.step_of_pair (Free.pairEstimate a)))
  rw [add_zero] at ht
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun d => ?_) ht
  refine le_trans (measureReal_mono (fun v hv => ?_) (measure_ne_top _ _))
    (measureReal_union_le _ _)
  by_contra hh
  apply hv
  refine ⟨Classical.byContradiction fun h => hh (.inl h),fun l hl ht' hg => ?_⟩
  exact Classical.byContradiction fun h => hh (.inr ⟨l,hl.le,ht',hg,fun hx => h hx.1⟩)

theorem together (hm : CriticalScale n α) (ha : Shift.BandEstimate a n)
    (hb : Shift.BandEstimate 4 n) :
    Tendsto (fun d => (pilotLawMeasure d (n d)).real
      {v | ¬(Routine a v ∧ Routine 4 v ∧ ∀ l < pilotCount d (n d),
        Middle d l → v ∉ Joint.rare d (n d) l)}) atTop (𝓝 0) := by
  have ht := (routine hm ha).add ((routine hm hb).add word_rate)
  simp only [add_zero] at ht
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ ht
  filter_upwards [Joint.simultaneous n] with d hd
  refine le_trans ?_ ((measureReal_union_le _ _).trans (add_le_add le_rfl
    ((measureReal_union_le _ _).trans (add_le_add le_rfl hd))))
  refine measureReal_mono (fun v hv => ?_) (measure_ne_top _ _)
  by_contra hh
  exact hv ⟨Classical.byContradiction fun h => hh (.inl h),
    Classical.byContradiction fun h => hh (.inr (.inl h)),
    fun l hl ht' hg => hh (.inr (.inr ⟨l,hl.le.trans (Nat.sub_le _ _),ht',hg⟩))⟩

end EllipsoidFitting.CriticalCLT.Level.Joint
