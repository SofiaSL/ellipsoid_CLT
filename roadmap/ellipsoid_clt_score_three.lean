import roadmap.ellipsoid_clt_score_calibration

/-!
# The common score test at three fixed levels

The test direction uses only the common reference matrix and the last
block. It is the same even though the three support estimates are applied
separately.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real Matrix
open scoped RealInnerProductSpace Topology
namespace EllipsoidFitting.CriticalCLT.Offset.Score
open TighterWindow
open private pi_map_comp_injective from model.monotone
variable {d m n : ℕ} {v : Cloud d n} {x B ε s c D : ℝ}

def Three (v : Cloud d n) (s ε : ℝ) : Prop :=
  Level v (-s) (levelDeficit v (-s)) ε ∧ Level v 0 (levelDeficit v 0) ε ∧
    Level v (2*s) (levelDeficit v (2*s)) ε

theorem strict_of_bounds {w : Fin n → ℝ} (hc : 0 < c)
    (hn : Bounds v w (-s) (D+c) (c/100))
    (hz : Bounds v w 0 D (c/100)) (hp : Bounds v w (2*s) (D+4*c) (c/100)) :
    Strict v s D c := by
  obtain ⟨X,hX,hx⟩ := hn.2
  refine ⟨w,⟨X,hX,?_⟩,?_,?_⟩
  · linarith only [hx,hc]
  · rintro ⟨Y,hY,hy⟩
    linarith only [hy,hz.1 Y hY,hc]
  · rintro ⟨Y,hY,hy⟩
    linarith only [hy,hp.1 Y hY,hc]

private theorem pull_block {e : Fin m → Fin n} (he : Function.Injective e) (S : Set (Cloud d m)) :
    (pilotLawMeasure d n).real {y | y ∘ e ∈ S} ≤ (pilotLawMeasure d m).real S := by
  let f (y : Cloud d n) := y ∘ e
  have hp : MeasurePreserving f (pilotLawMeasure d n) (pilotLawMeasure d m) :=
    ⟨Measurable.of_eval fun _ => measurable_pi_apply _,
      pi_map_comp_injective (standardPointLaw d) _ he⟩
  let T := toMeasurable (pilotLawMeasure d m) S
  have hT := measurableSet_toMeasurable (pilotLawMeasure d m) S
  have hu : {y : Cloud d n | y ∘ e ∈ S} ⊆ f ⁻¹' T :=
    fun _ hy => subset_toMeasurable (pilotLawMeasure d m) S hy
  refine (measureReal_mono hu (measure_ne_top _ _)).trans_eq ?_
  rw [Measure.real,hp.measure_preimage hT.nullMeasurableSet]
  exact congrArg ENNReal.toReal (measure_toMeasurable S)

variable {f : Cloud d n → Cloud d n} {e : Fin m → Fin n}
attribute [local irreducible] radius tol slack ζ

private theorem single (h : Scales d ε) (hm : m = lastBlockSize d) (he : Function.Injective e)
    (hr : Reference (base v)) (hv : Localized v (pilotCount d n))
    (hf : ∀ y i, f y (e i) = y (e i))
    (hfv : ∀ y X, InPilotSlice (f y) x X ↔ InPilotSlice v x X)
    (hx : |x| ≤ 1) (hB : 0 ≤ B) (hb : B ≤ 2*log d) (hl : Level v x B ε) :
    (pilotLawMeasure d n).real {y | ¬Bounds (f y) (weights (base v) (y ∘ e) e) x B ε} ≤
      (1+cost ε)/log d := by
  obtain ⟨W,hw,hW,hT,hb'⟩ := hl
  have ht := tested_tail h.toLarge hm hr
  have hs := support_tail h.toLarge hm hr (translated_small h.toLarge hr hv h.center hx)
    (zero_mem v x) hw hW hT h.eps
  rw [add_div]
  refine le_trans ?_ ((measureReal_union_le _ _).trans (add_le_add
    ((pull_block he _).trans ht) ((pull_block he _).trans hs)))
  refine measureReal_mono (fun y hy => ?_) (measure_ne_top _ _)
  by_contra h'
  apply hy
  exact score_bounds h hm hr hv (hf y) hx (hfv y) hB hb (le_of_not_gt fun ht => h' (.inl ht))
    hb' (le_of_not_gt fun hs => h' (.inr hs))

theorem conditional (hc : 0 < c) (hcs : c = kappa/4*s^2) (hs : |s| ≤ 1/2)
    (h : Scales d (c/100)) (hm : m = lastBlockSize d) (he : Function.Injective e)
    (hv : Localized v (pilotCount d n)) (hf : ∀ y i, f y (e i) = y (e i))
    (hfv : ∀ y x X, InPilotSlice (f y) x X ↔ InPilotSlice v x X)
    (hD : 400*c ≤ -pilotSurplusRV v) (hD' : -pilotSurplusRV v ≤ log d)
    (hl : Three v s (c/100)) :
    (pilotLawMeasure d n).real {y | ¬Strict (f y) s (-pilotSurplusRV v) c} ≤
      3*((1+cost (c/100))/log d) := by
  have hn : |-s| ≤ 1 := by rw [abs_neg]; linarith only [hs]
  have hp : |2*s| ≤ 1 := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]; linarith only [hs]
  have hr := base_reference h.toLarge hD'
  have hne : levelDeficit v (-s) = -pilotSurplusRV v+c := by rw [levelDeficit,hcs]; ring
  have hze : levelDeficit v 0 = -pilotSurplusRV v := by simp [levelDeficit]
  have hpe : levelDeficit v (2*s) = -pilotSurplusRV v+4*c := by rw [levelDeficit,hcs]; ring
  rw [Three,hne,hze,hpe] at hl
  have h₁ := single h hm he hr hv hf (fun y => hfv y (-s)) hn
    (by linarith only [hc,hD]) (by linarith only [hc,hD,hD']) hl.1
  have h₂ := single h hm he hr hv hf (fun y => hfv y 0) (by simp)
    (by linarith only [hc,hD]) (by linarith only [hc,hD,hD']) hl.2.1
  have h₃ := single h hm he hr hv hf (fun y => hfv y (2*s)) hp
    (by linarith only [hc,hD]) (by linarith only [hc,hD,hD']) hl.2.2
  refine le_trans ?_ (((measureReal_union_le _ _).trans
    (add_le_add h₁ ((measureReal_union_le _ _).trans (add_le_add h₂ h₃)))).trans_eq (by ring))
  refine measureReal_mono (fun y hy => ?_) (measure_ne_top _ _)
  by_contra hh
  apply hy
  exact strict_of_bounds (w:=weights (base v) (y ∘ e) e) hc
    (Classical.byContradiction fun h₁ => hh (.inl h₁)) (Classical.byContradiction fun h₂ => hh (.inr (.inl h₂)))
    (Classical.byContradiction fun h₃ => hh (.inr (.inr h₃)))

end EllipsoidFitting.CriticalCLT.Offset.Score
