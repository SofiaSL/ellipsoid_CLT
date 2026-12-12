import roadmap.ellipsoid_clt_joint_control
import roadmap.ellipsoid_clt_level_free_test

/-!
# Removing the cap along the entire pilot prefix

The difference of the two statistical dimensions is a nonnegative
adapted process. While this process stays below the requested threshold,
the two conditional drifts have the same leading term. The sum of their
remaining errors is negligible on the dimension scale.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Real Set Filter
open scoped RealInnerProductSpace Topology
namespace EllipsoidFitting.CriticalCLT.Level.Joint
open TighterWindow Spectral
open PilotWidth (band offset log_atTop eventually_small_sample)
open PilotWidth.Shift (D terminal_range)
open private PilotWidth.dim_bound from roadmap.ellipsoid_clt_row_tail
variable {d m j : ℕ} {a ε : ℝ} {v : Offset.Cloud d m}

def gapProcess (a : ℝ) (l : ℕ) (v : Offset.Cloud d m) := Free.gap a v l

theorem gap_process (h4 : 4 < (d:ℝ)) (ha : a < d) :
    Process (gapProcess (d:=d) (m:=m) a) := by
  refine ⟨fun l => Free.gap_meas a l,?_,fun l v => Free.gap_nonneg h4 ha v l,?_⟩
  · intro l
    refine Integrable.of_bound (Free.gap_meas a l).aestronglyMeasurable ((d:ℝ)^2) (.of_forall fun v => ?_)
    rw [gapProcess,Real.norm_of_nonneg (Free.gap_nonneg h4 ha v l)]
    exact (sub_le_self _ (integral_nonneg (cone a v l).energy_nonneg)).trans
      (PilotWidth.dim_bound (free a v l))
  intro l v i hl g
  have hf : free a (Function.update v i g) l = free a v l := by
    apply SetLike.ext
    intro u
    rw [mem_free_inner,mem_free_inner]
    refine and_congr_right fun _ => forall_congr' fun k => forall_congr' fun hk => ?_
    rw [Function.update_of_ne (by intro he;subst he;omega)]
  have he : offset l (history a (Function.update v i g)) = offset l (history a v) := by
    rw [Level.Shift.history_update,PilotWidth.offset_update _ _ _ hl]
  have hc : (cone a (Function.update v i g) l).dimension = (cone a v l).dimension :=
    by unfold offset at he;unfold cone;linarith only [he]
  rw [gapProcess,gapProcess,Free.gap,Free.gap,hf,hc]

theorem gap_drift (h4 : 4 < (d:ℝ)) (ha : a < d)
    (v : Offset.Cloud d m) (i : Fin m) :
    Process.drift (gapProcess a) i v =
      Mean a (free a v i.val) - Mean a (cone a v i.val) := by
  rw [Process.drift,Mean,Mean,← integral_sub (Free.increment_integrable _ _)
    (Free.increment_integrable _ _)]
  refine integral_congr_ae (.of_forall fun g => ?_)
  have hc : cone a (Function.update v i g) i.val = cone a v i.val := by
    unfold cone
    rw [Level.Shift.history_update,prefixCone_update]
  simp only [gapProcess,Free.gap]
  rw [free_succ,cone_succ h4 ha,free_update,
    hc,Function.update_self,increment,increment]
  ring

theorem gap_initial (h4 : 4 < (d:ℝ)) (ha : a < d)
    (h0 : ∀ {m : ℕ} (v : Fin m → Fin d → ℝ), |(prefixCone v 0).dimension-haarCenter d| ≤ 1) :
    (∫ v, gapProcess a 0 v ∂pilotLawMeasure d m) ≤ 1 := by
  have hi := (gap_process (m:=m) h4 ha).int 0
  refine (integral_mono hi (integrable_const (1:ℝ)) ?_).trans_eq (by
    rw [integral_const,probReal_univ,one_smul])
  intro v
  rw [gapProcess,Free.gap,free_dimension_zero,cone]
  linarith only [(abs_le.mp (h0 (history a v))).1]

private theorem prepared_drift (h4 : 4 < (d:ℝ)) (ha : a < d) (he : ε ≤ 1)
    (hc : ∀ {m j l : ℕ} (v : Offset.Cloud d m), Stage d j l →
      Regular a v l → |Mean a (cone a v l)-bias a d| ≤ 100*rate d j l)
    (hf : ∀ {m j l : ℕ} (v : Offset.Cloud d m), Stage d j l →
      Regular a v l → Free.Band a v l →
      (PilotWidth.Late.start d ≤ (l:ℝ) → MixedBound (free a v l) (log d^23)⁻¹) →
      Mean a (free a v l) ≤ bias a d+100*rate d j l)
    (hp : Prepared a v) (i : Fin m) (hi : Stage d (pilotCount d m) i.val)
    (hv : ∀ k ≤ i.val, gapProcess a k v ≤ ε*d) :
    Process.drift (gapProcess a) i v ≤ 200*rate d (pilotCount d m) i.val := by
  have hr := hp.1 _ hi.before
  have hb : ∀ k ≤ i.val, Free.Band a v k := by
    intro k hk
    refine ⟨(hp.1 k (hk.trans_lt hi.before)).banded,(hv k hk).trans ?_⟩
    exact (mul_le_of_le_one_left (by positivity) he).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hi.one))
  have h1 := hc v hi hr
  have h2 := hf v hi hr (hb _ le_rfl) (fun h => hp.2 _ hi.before h hb)
  rw [gap_drift h4 ha]
  linarith only [(abs_le.mp h1).1,h2]

/-- The uncapped and capped statistical dimensions are uniformly close
in probability throughout the exposed prefix.
Paper: Removing the operator cap, equation (U1). -/
theorem uncap {n : ℕ → ℕ} {α : ℝ} (hm : CriticalScale n α)
    (ha : a ∈ Icc (3:ℝ) 5) (hc : CapControl a) (hf : FreeControl a)
    (hp : Tendsto (fun d => (pilotLawMeasure d (n d)).real {v | ¬Prepared a v}) atTop (𝓝 0)) :
    Uncap a n := by
  intro ε he he'
  have hn : Tendsto (fun d : ℕ => (1/ε)/(d:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun d : ℕ => (2600/ε)/log d) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop log_atTop
  have ht := hp.add (hn.add hl)
  rw [zero_add,zero_add] at ht
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ ht
  unfold CapControl at hc
  unfold FreeControl at hf
  filter_upwards [hc,hf,large,terminal_range hm,eventually_small_sample hm,
    log_atTop.eventually_ge_atTop (10^20),eventually_ge_atTop 6,prefixCone_initial_bound]
    with d hcap hfree hd hr hsmall hL h6 h0
  have hd5 : 5 < (d:ℝ) := by exact_mod_cast (by omega : 5 < d)
  have hd4 : 4 < (d:ℝ) := by linarith
  have ha' := ha.2.trans_lt hd5
  have hd' : 0 < (d:ℝ) := by linarith
  have hL' := hd.pos
  let j := pilotCount d (n d)
  have hj : j ≤ n d := Nat.sub_le _ _
  have hj' : (j:ℝ) ≤ n d := by exact_mod_cast hj
  have hsum := rate_sum hd (hj'.trans hsmall.1)
    ((Real.log_le_log (by positivity) (add_le_add_left hj' 1)).trans hsmall.2)
  have hg := (gap_process (m:=n d) hd4 ha').exit (fun l => 200*rate d j l) (ε*d) hj
    (by positivity) (fun l _ => mul_nonneg (by norm_num) (rate_pos hd j l).le)
    {v | ¬ Prepared a v} (fun v hv i hi h => prepared_drift hd4 ha' he' hcap hfree
      (not_not.mp hv) i ⟨hd,hL,hr.1,hi⟩ h)
  refine hg.trans (add_le_add le_rfl ?_)
  rw [← Finset.mul_sum]
  refine (div_le_div_of_nonneg_right (add_le_add (gap_initial hd4 ha' h0)
    (mul_le_mul_of_nonneg_left hsum (by norm_num))) (by positivity)).trans_eq ?_
  field_simp
  ring

end EllipsoidFitting.CriticalCLT.Level.Joint
