import roadmap.ellipsoid_clt_joint_distance
import roadmap.ellipsoid_clt_joint_translation

/-! # Simultaneous short-ray tests for coupled losses -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Matrix
open scoped RealInnerProductSpace Matrix.Norms.L2Operator Topology
namespace EllipsoidFitting.CriticalCLT.Level.Joint
open TighterWindow Spectral GOE.Mixed
open PilotWidth (pairLaw ProbePair)
variable {d j m : ℕ} {a b : ℝ}

open private PilotWidth.rowVector_tail from roadmap.ellipsoid_clt_row_shift
open private Offset.large_log Offset.log_eventually from roadmap.ellipsoid_clt_offset_pilot

structure Large (d : ℕ) : Prop where
  dim : 5 ≤ d
  high : 1000 ≤ Real.log d
  scale : Real.log d^1000 ≤ (d:ℝ)

theorem large : ∀ᶠ d : ℕ in atTop, Large d := by
  filter_upwards [eventually_ge_atTop 5,Offset.large_log 1000,Offset.log_eventually 1000] with d hd hL hp
  exact ⟨hd,hL,hp⟩

lemma Large.pos (h : Large d) : 0 < log d := by linarith [h.high]
lemma Large.one (h : Large d) : 1 ≤ log d := by linarith [h.high]
lemma Large.hd (h : Large d) : 0 < d := lt_of_lt_of_le (by decide) h.dim
lemma Large.pow (h : Large d) {k : ℕ} (hk : k ≤ 1000) : log d^k ≤ (d:ℝ) :=
  (pow_le_pow_right₀ h.one hk).trans h.scale
lemma Large.ge (h : Large d) {k : ℕ} (hk : k ≠ 0) : 1000 ≤ log d^k :=
  h.high.trans (le_self_pow₀ h.one hk)

variable (K M : SectionCone (MatE d)) {t : ℝ}

def reject (p : ProbePair d) : Prop :=
  ‖rowVector 4 p.1‖ ≤ 2 ∧ ‖K.proj p.2 - M.proj p.2‖ ≤ (d:ℝ)/log d^150 ∧
  1/log d^40 < |⟪rowVector 4 p.1,K.proj p.2-M.proj p.2⟫|

lemma reject_meas : MeasurableSet {p | reject K M p} := by
  have hc := continuous_rowVector (d:=d) 4
  have hk := K.continuous_proj
  have hm := M.continuous_proj
  simp only [reject,ofPred_and]
  exact (measurableSet_le (by fun_prop) measurable_const).inter
    ((measurableSet_le (by fun_prop) measurable_const).inter
      (measurableSet_lt measurable_const (by fun_prop)))

lemma reject_tail (h : Large d) :
    (pairLaw d).real {p | reject K M p} ≤ 2*exp (-(log d^30)) := by
  let S := {p | reject K M p}
  have hm := reject_meas K M
  have hi : Integrable (S.indicator (1 : ProbePair d → ℝ)) (pairLaw d) := (integrable_const _).indicator hm
  rw [← integral_indicator_one hm,pairLaw,integral_prod_symm _ hi]
  refine (integral_mono hi.integral_prod_right (integrable_const (2*exp (-(log d^30)))) ?_).trans_eq (by simp)
  intro x
  let E := (fun g => (g,x)) ⁻¹' S
  have he : MeasurableSet E := (by fun_prop : Measurable (fun g : Fin d → ℝ => (g,x))) hm
  change (∫ g, E.indicator (1 : (Fin d → ℝ) → ℝ) g ∂standardPointLaw d) ≤ _
  rw [integral_indicator_one he]
  by_cases hx : ‖K.proj x-M.proj x‖ ≤ (d:ℝ)/log d^150
  · refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (pairing_tail h.hd (by linarith [h.high]) _ hx)
    exact fun _ hg => hg.2.2
  rw [show E = ∅ from eq_empty_of_forall_notMem (fun _ hg => hx hg.2.1),measureReal_empty]
  positivity

lemma tiny (h : Large d) :
    exp (-(log d^20)) ≤ 1/(d:ℝ)^20 ∧ exp (-((d:ℝ)/16)) ≤ 1/(d:ℝ)^20 := by
  have hd := h.hd
  rw [one_div,← Real.exp_log (by positivity : 0 < (d:ℝ)^20),← Real.exp_neg,Real.log_pow,
    exp_le_exp,exp_le_exp]
  push_cast
  have hp := (pow_le_pow_right₀ h.one (by decide : 2 ≤ 20))
  constructor <;> nlinarith only [h.high,hp,h.pow (by decide : 2 ≤ 1000)]

lemma translate_tail (h : Large d) (ht : |t| ≤ log d^6) :
    (pairLaw d).real (shiftedPair 4 t ⁻¹' {p | reject K M p}) ≤ 3/(d:ℝ)^20 := by
  have hp := h.pos
  have hu : 2*log d^20-log d^30 ≤ -(log d^20) := by
    linarith only [mul_le_mul_of_nonneg_right (h.ge (by decide : (10:ℕ) ≠ 0))
      (show 0 ≤ log d^20 by positivity),show 0 ≤ log d^20 by positivity]
  refine (translated _ (reject_meas K M) (log d^20) ?_).trans ?_
  · intro p hv
    have hm := mul_le_mul (sq_le_sq.mpr (ht.trans (le_abs_self _)))
      (pow_le_pow_left₀ (norm_nonneg _) hv.1 2) (sq_nonneg _) (sq_nonneg _)
    exact hm.trans (by rw [← pow_mul,show 20 = 6*2 + 8 from rfl,pow_add]
                       gcongr; linarith [h.ge (by decide : (8:ℕ) ≠ 0)])
  · apply (add_le_add (mul_le_mul_of_nonneg_left (reject_tail K M h)
      (exp_pos _).le) (tiny h).1).trans
    rw [mul_left_comm,← Real.exp_add,← sub_eq_add_neg]
    linarith only [(Real.exp_le_exp.mpr hu).trans (tiny h).1,
      show 3/(d:ℝ)^20 = 3*(1/(d:ℝ)^20) by ring]

def miss (t : ℝ) : Set (ProbePair d) :=
  (Prod.fst ⁻¹' {g | 2 < ‖rowVector 4 g‖}) ∪
  (Prod.snd ⁻¹' {x | (d:ℝ)/log d^200 < ‖K.proj x-M.proj x‖}) ∪
  (shiftedPair 4 t ⁻¹' {p | reject K M p})

set_option maxRecDepth 4096
lemma miss_meas :
    MeasurableSet {p : ProbePair d × ℝ | p.1 ∈ miss K M p.2} := by
  have hc := continuous_rowVector (d:=d) 4
  have hk := K.continuous_proj
  have hm := M.continuous_proj
  have hu : Measurable (fun p : ProbePair d × ℝ => shiftedPair 4 p.2 p.1) := by
    unfold shiftedPair shift;fun_prop
  simp only [miss,mem_union,mem_preimage,mem_ofPred_eq,ofPred_or]
  refine MeasurableSet.union (MeasurableSet.union ?_ ?_) (hu (reject_meas K M))
  · exact measurableSet_lt measurable_const (by fun_prop)
  · exact measurableSet_lt measurable_const (by fun_prop)

lemma miss_tail (h : Large d) (hc : Close K M) (ht : |t| ≤ log d^6) :
    (pairLaw d).real (miss K M t) ≤ 6/(d:ℝ)^18 := by
  have hm := PilotWidth.rowVector_tail (by have := h.dim;omega : 4 ≤ d)
  have h1 := (continuous_rowVector (d:=d) 4).measurable.norm
  have h2 := (K.continuous_proj.sub M.continuous_proj).measurable.norm
  have ht1 : MeasurableSet {g : Fin d → ℝ | 2 < ‖rowVector 4 g‖} :=
    measurableSet_lt measurable_const h1
  have ht2 : MeasurableSet {x | (d:ℝ)/log d^200 < ‖K.proj x-M.proj x‖} :=
    measurableSet_lt measurable_const h2
  have hr : 1/(d:ℝ)^20 ≤ 1/(d:ℝ)^18 := one_div_le_one_div_of_le
    (by have := h.hd;positivity) (pow_le_pow_right₀ (by exact_mod_cast h.hd) (by decide))
  unfold miss
  refine (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl |>.trans ?_)
  rw [measurePreserving_fst.measureReal_preimage ht1.nullMeasurableSet,
    measurePreserving_snd.measureReal_preimage ht2.nullMeasurableSet]
  change (standardPointLaw d).real {g | 2 < ‖PilotWidth.rowVector g‖} + _ + _ ≤ _
  have he := translate_tail K M h ht
  simp only [div_eq_mul_inv] at hc he hr ⊢
  have ha := hm.trans (tiny h).2
  simp only [div_eq_mul_inv] at ha
  unfold Close at hc
  simp only [div_eq_mul_inv] at hc
  linarith only [ha,hc,hr,he]

end EllipsoidFitting.CriticalCLT.Level.Joint
