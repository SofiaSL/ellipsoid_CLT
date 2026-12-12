import Ellipsoid.CLT.joint_regular

/-!
# Uniform transport through the last pilot row

Use the stopped squared difference of the two centered dimension
processes. On regular paths its drift is summable on the squared
dimension scale, including at the logarithmic boundary layers.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Matrix
open scoped RealInnerProductSpace Topology
namespace EllipsoidFitting.CriticalCLT.Level.Joint
open TighterWindow Spectral GOE.Mixed
open PilotWidth (band offset log_atTop eventually_small_sample)
open PilotWidth.Shift (D terminal_range)

def Coupled (a : ℝ) : Prop :=
  ∀ᶠ d : ℕ in atTop, ∀ {m j : ℕ} (v : Offset.Cloud d m) (i : Fin m),
    Stage d j i.val → Regular a v i.val → Regular 4 v i.val →
    |offset i.val (history ((a+4)/2) v)| ≤ band d → |changeAt a i.val v| ≤ d →
    Process.drift (fun l v => (changeAt a l v)^2) i v ≤ 2000 * (d*rate d j i.val)

variable {d m j : ℕ} {a ε : ℝ}
open private PilotWidth.upper PilotWidth.offset_bound from Ellipsoid.CLT.width_stop

theorem change_meas (a : ℝ) (l : ℕ) :
    Measurable (fun v : Offset.Cloud d m => changeAt a l v) := by
  exact (((PilotWidth.offset_measurable l).comp (Level.Shift.history_meas a)).sub
    ((PilotWidth.offset_measurable l).comp (Level.Shift.history_meas 4))).sub_const _

theorem change_zero (a : ℝ) (v : Offset.Cloud d m) : changeAt a 0 v = 0 := by
  have he : prefixCone (history a v) 0 = prefixCone (history 4 v) 0 := by
    apply SetLike.ext
    intro x
    simp [mem_prefixCone,InSectionCone]
  simp [changeAt,offset,he]

theorem change_process (a : ℝ) :
    Process (fun l (v : Offset.Cloud d m) => (changeAt a l v)^2) := by
  refine ⟨fun l => (change_meas a l).pow_const 2,?_,fun _ _ => sq_nonneg _,?_⟩
  · intro l
    have hi : MemLp (fun v : Offset.Cloud d m => changeAt a l v) 2 (pilotLawMeasure d m) := by
      refine MemLp.of_bound (change_meas a l).aestronglyMeasurable
        (PilotWidth.upper d l+PilotWidth.upper d l+|(l:ℝ)*(bias a d-bias 4 d)|)
        (.of_forall fun v => ?_)
      rw [Real.norm_eq_abs,changeAt]
      exact (abs_sub _ _).trans (add_le_add
        ((abs_sub _ _).trans (add_le_add (PilotWidth.offset_bound _ _) (PilotWidth.offset_bound _ _)))
        le_rfl)
    exact hi.integrable_sq
  intro l v i hl g
  simp only [changeAt,Level.Shift.history_update,PilotWidth.offset_update _ _ _ hl]

private theorem transport_rate (hd : Large d) (hj : (j:ℝ) ≤ (d:ℝ)^2)
    (hlog : log ((j:ℝ)+1) ≤ 3*log d) (he : 0 < ε) :
    (∑ l ∈ Finset.range j, 2000*((d:ℝ)*rate d j l))/(ε*d)^2 ≤
      (26000/ε^2)/log d := by
  have hD := hd.hd
  have hL := hd.pos
  rw [← Finset.mul_sum,← Finset.mul_sum]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (rate_sum hd hj hlog) (by positivity))
    (by norm_num)) (sq_nonneg _)).trans_eq ?_
  field_simp
  ring

/-- The two centered capped dimensions follow the same trajectory at
the final pilot index.
Paper: Coupling the pilot dimensions, transport estimate. -/
theorem transport {n : ℕ → ℕ} {α : ℝ} (hm : CriticalScale n α)
    (_ha : a ∈ Icc (3:ℝ) 5) (hc : Coupled a)
    (hb : Level.Shift.BandEstimate a n) (h4 : Level.Shift.BandEstimate 4 n) :
    Transport a n := by
  intro ε he he'
  have hl : Tendsto (fun d : ℕ => (26000/ε^2)/log d) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop log_atTop
  have ht := (together hm hb h4).add hl
  rw [add_zero] at ht
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ ht
  unfold Coupled at hc
  filter_upwards [hc,large,terminal_range hm,eventually_small_sample hm,
    log_atTop.eventually_ge_atTop (10^20)] with d hcap hd hr hsmall hL
  have hd' := hd.hd
  let j := pilotCount d (n d)
  have hj : j ≤ n d := Nat.sub_le _ _
  have hj' : (j:ℝ) ≤ n d := by exact_mod_cast hj
  have hsum := transport_rate hd (hj'.trans hsmall.1)
    ((Real.log_le_log (by positivity) (add_le_add_left hj' 1)).trans hsmall.2) he
  let E := {v : Offset.Cloud d (n d) | ¬(Routine a v ∧ Routine 4 v ∧
    history ((a+4)/2) v ∈ PilotWidth.Shift.held d (n d) (j+1))}
  have hg := (change_process (d:=d) (m:=n d) a).exit
    (fun l => 2000*((d:ℝ)*rate d j l)) ((ε*d)^2) hj (by positivity)
    (fun l _ => by have := rate_pos hd j l;positivity) E (fun v hv i hi h => by
      obtain ⟨h1,h2,h3⟩ := not_not.mp hv
      refine hcap v i ⟨hd,hL,hr.1,hi⟩ (h1 _ hi) (h2 _ hi) (h3 _ (Nat.lt_succ_of_lt hi)) ?_
      apply le_trans _ (mul_le_of_le_one_left (by positivity : 0 ≤ (d:ℝ)) he')
      apply le_of_sq_le_sq _ (by positivity)
      rw [sq_abs]
      exact h i.val le_rfl)
  simp only [change_zero,zero_pow (by decide : (2:ℕ) ≠ 0),integral_zero,zero_add] at hg
  refine le_trans (measureReal_mono (fun v hv => ?_) (measure_ne_top _ _))
    (hg.trans (add_le_add le_rfl hsum))
  refine ⟨j,le_rfl,?_⟩
  rw [← sq_abs (changeAt a j v)]
  exact pow_lt_pow_left₀ hv (by positivity) (by decide)

end EllipsoidFitting.CriticalCLT.Level.Joint
