import roadmap.ellipsoid_clt_joint_forced

/-!
# A common support bound at all nearby levels
-/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Matrix
open scoped RealInnerProductSpace Matrix.Norms.L2Operator Topology
namespace EllipsoidFitting.CriticalCLT.Level.Joint
open TighterWindow Spectral GOE.Mixed PilotWidth
variable {d j m : ℕ} {a b : ℝ}

open Offset
open private GOE.Mixed.blocked from roadmap.ellipsoid_clt_mixed_geometry
open private Offset.large_log Offset.log_eventually from roadmap.ellipsoid_clt_offset_pilot
open private Offset.large_sqrt from roadmap.ellipsoid_clt_offset_net
open private GOE.Mixed.tail_rate from roadmap.ellipsoid_clt_mixed_projection

def failure (j : ℕ) {m : ℕ} (v : Offset.Cloud d m) :=
  Prod.mk v ⁻¹' Breach j m (exceptional d (first d j) (second d j))

def rare (d m j : ℕ) :=
  {v : Offset.Cloud d m | exp (-((d:ℝ)/50000)) ≤ (stdGaussian (MatE d)).real (failure j v)}

/-- Uniform through the middle range of prefixes. The inner and outer
probabilities both decay exponentially.
Paper: Diameter of the capped cone, equation (8). -/
theorem forced_words :
    ∀ᶠ d : ℕ in atTop, ∀ (j m : ℕ), j ≤ m → Middle d j →
      (pilotLawMeasure d m).real (rare d m j) ≤ exp (-((d:ℝ)/50000)) := by
  filter_upwards [relaxed,regular_tail 1100,Offset.large_log 1000000,
    Offset.large_sqrt 1400,eventually_gt_atTop (0:ℕ)] with d hf ht hL hLD hd
  intro j m hj hm
  obtain ⟨ha,hb,hab,hal,hbj,hhi⟩ := coefficients hd (by linarith) hm
  refine hf j m hj hm.1 hhi _ _ (exceptional_closed _ _ _) (regular_meas _ _ _ _).compl
    (ht _ _ hab) ?_
  intro g y hg x hx he
  exact GOE.Mixed.blocked hd hL hLD ha hb hab hal hbj (notMem_compl_iff.mp hg) hx he

set_option maxRecDepth 16384 in
theorem failure_meas (j : ℕ) (v : Offset.Cloud d m) : MeasurableSet (failure j v) :=
  (breach_meas _ _ (exceptional_closed d _ _)).preimage (by fun_prop)

theorem failure_tail :
    ∀ᶠ d : ℕ in atTop, ∀ {j m : ℕ} (v : Offset.Cloud d m), v ∉ rare d m j →
      (stdGaussian (MatE d)).real (failure j v) ≤ 1/(d:ℝ)^18 := by
  filter_upwards [GOE.Mixed.tail_rate,eventually_gt_atTop (0:ℕ)] with d h hd
  intro j m v hv
  exact (le_of_not_ge hv).trans ((le_mul_of_one_le_left (by positivity)
    (one_le_pow₀ (by exact_mod_cast hd : 1 ≤ (d:ℝ)))).trans h)

set_option maxRecDepth 16384 in
theorem simultaneous (m : ℕ → ℕ) :
    ∀ᶠ d : ℕ in atTop,
      (pilotLawMeasure d (m d)).real
        {v | ∃ j ≤ m d, Middle d j ∧ v ∈ rare d (m d) j} ≤ 1/(d:ℝ)^18 := by
  filter_upwards [GOE.Mixed.tail_rate,forced_words,Offset.large_log 1,eventually_gt_atTop (0:ℕ)]
    with d ht hf hl hd
  classical
  let s := (Finset.range (d^2)).filter fun j => j ≤ m d ∧ Middle d j
  have hs : (s.card:ℝ) ≤ (d:ℝ)^2 := by
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
  have hu (j : ℕ) (hj : j ∈ s) := hf j (m d) (Finset.mem_filter.mp hj).2.1
    (Finset.mem_filter.mp hj).2.2
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le s (rare d (m d))).trans ((Finset.sum_le_sum hu).trans ?_))
  · rintro v ⟨j,hj,hm,hv⟩
    have hh : (j:ℝ) < (d:ℝ)^2 := by
      have hp : 0 < log d := by linarith
      linarith only [hm.2,show 0 < (d:ℝ)^2/log (d:ℝ)^200 by positivity,
        sq_nonneg (d:ℝ)]
    exact Set.mem_iUnion₂.mpr ⟨j,Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by exact_mod_cast hh),hj,hm⟩,hv⟩
  · rw [Finset.sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hs (by positivity)).trans ht

variable {v : Offset.Cloud d m} {x y g : MatE d}

lemma feasible_cone (hd : 5 < (d:ℝ)) (ha : a ∈ Icc (3:ℝ) 5)
    (hx : x ∈ cone a v j) : Feasible v j (toMat x) := by
  obtain ⟨hp,hc,hr⟩ := (mem_cone (by linarith : 4 < (d:ℝ)) (ha.2.trans_lt hd) v j x).mp hx
  exact ⟨NearPilot.level hp le_rfl ha hr,hc⟩

lemma feasible_add (hx : Feasible v j (toMat x)) (hy : Feasible v j (toMat y)) :
    Feasible v j (toMat (x+y)) := by
  change Feasible v j (toMat x+toMat y)
  refine ⟨hx.1.add hy.1,?_⟩
  rw [trace_add,mul_add,add_smul,smul_add,add_sub_add_comm]
  exact hx.2.add hy.2

lemma feasible_smul (hx : Feasible v j (toMat x)) {r : ℝ} (hr : 0 ≤ r) :
    Feasible v j (toMat (r • x)) := by
  change Feasible v j (r • toMat x)
  refine ⟨hx.1.smul hr,?_⟩
  rw [trace_smul,smul_eq_mul,mul_left_comm,← smul_smul,smul_comm (d:ℝ),← smul_sub]
  exact hx.2.smul hr

set_option maxRecDepth 16384
lemma support_bound (hg : g ∉ failure j v) (hx : Feasible v j (toMat x)) :
    ⟪g,x⟫ ≤ ((d:ℝ)*first d j/2 + d / log (d:ℝ)^600)*‖x‖ := by
  by_cases h0 : x = 0
  · simp [h0]
  have hn := norm_pos_iff.mpr h0
  apply le_of_not_gt;intro h
  have hu : (d:ℝ)*first d j/2 + d / log (d:ℝ)^600 ≤ ⟪g,‖x‖⁻¹ • x⟫ := by
    rw [real_inner_smul_right,← div_eq_inv_mul,le_div_iff₀ hn]
    exact h.le
  refine hg ⟨_,?_,feasible_smul hx (inv_nonneg.mpr hn.le),?_,Or.inl hu⟩
  · rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hn.ne']
  · unfold supportThreshold
    have hh := PilotWidth.Shift.log_nonneg d
    apply le_trans _ hu
    exact (sub_le_self _ (by positivity)).trans (le_add_of_nonneg_right (by positivity))

lemma close_sq {R : ℝ} (hx : ⟪g,x⟫ = ‖x‖^2) (hy : ⟪g,y⟫ = ‖y‖^2)
    (h : ⟪g,x+y⟫ ≤ R*‖x+y‖) :
    ‖x-y‖^2 ≤ 4*R^2 - 2*(‖x‖^2+‖y‖^2) := by
  rw [inner_add_right,hx,hy] at h
  nlinarith only [parallelogram_law_with_norm ℝ x y,h,sq_nonneg (‖x+y‖-2*R)]

end EllipsoidFitting.CriticalCLT.Level.Joint
