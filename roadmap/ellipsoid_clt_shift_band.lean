import model.monotone
import roadmap.ellipsoid_clt_shift_exponential
import roadmap.ellipsoid_clt_row_truncated
import roadmap.ellipsoid_clt_offset_pilot

/-!
# Pilot band including the final prefix

The first-exit estimate on a sample with one extra point covers the
terminal prefix of the original sample. Its law is unchanged by restriction.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace EllipsoidFitting.CriticalCLT.PilotWidth.Shift
open TighterWindow Spectral RowVariation
variable {d m l : ℕ} {q a b : ℝ}

open private pi_map_comp_injective from model.monotone
open private Offset.log_eventually Offset.large_log from roadmap.ellipsoid_clt_offset_pilot

lemma cast_prefix (v : Cloud d (m+1)) (hl : l ≤ m) :
    prefixCone (v ∘ Fin.castLE (Nat.le_succ m)) l = prefixCone v l := by
  apply SetLike.ext
  intro x
  simp only [mem_prefixCone,InSectionCone]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h i hi
    exact h ⟨i.val,lt_of_lt_of_le hi hl⟩ hi
  · intro h i hi
    exact h (Fin.castLE (Nat.le_succ m) i) hi

lemma cast_band (hm : lastBlockSize d ≤ m) :
    (pilotLawMeasure d m).real (held d m (pilotCount d m+1))ᶜ ≤
    (pilotLawMeasure d (m+1)).real
      {v | stop offset (pilotCount d (m+1)) (band d) v < pilotCount d (m+1)} := by
  let e (v : Cloud d (m+1)) := v ∘ Fin.castLE (Nat.le_succ m)
  have h : MeasurePreserving e (pilotLawMeasure d (m+1)) (pilotLawMeasure d m) :=
    ⟨Measurable.of_eval fun _ => measurable_pi_apply _,
      pi_map_comp_injective (standardPointLaw d) _ (Fin.castLE_injective _)⟩
  rw [← h.measureReal_preimage (held_meas _ _ _).compl.nullMeasurableSet]
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro v hv
  have he : pilotCount d (m+1) = pilotCount d m+1 := by unfold pilotCount;omega
  simp only [mem_ofPred_eq,he]
  by_contra! hn
  have ha := ((alive offset _ (band d) v _).mp hn).2
  apply hv
  intro i hi
  unfold offset e
  rw [cast_prefix _ (by unfold pilotCount at hi;omega)]
  exact ha _ (by omega)

variable {n : ℕ → ℕ} {α : ℝ}

lemma all_held (hm : CriticalScale n α) :
    Tendsto (fun d => (pilotLawMeasure d (n d)).real
      (held d (n d) (pilotCount d (n d)+1))ᶜ) atTop (𝓝 0) := by
  have hu : CriticalScale (fun d => n d+1) α := by
    have he := hm.sub tendsto_one_div_atTop_nhds_zero_nat
    rw [sub_zero] at he
    apply he.congr'
    filter_upwards with d
    push_cast
    rw [← sub_div]
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (width_control hu ((truncatedEstimate hu).moments hu))
    (.of_forall fun d => measureReal_nonneg) ?_
  filter_upwards [hm.eventually_lastBlockSize_le] with d hd
  exact cast_band hd

set_option maxRecDepth 16384 in
lemma terminal_range (hm : CriticalScale n α) :
    ∀ᶠ d : ℕ in atTop, (d:ℝ)*log d^900 ≤ D d (pilotCount d (n d)) ∧
      (d:ℝ)^2/4 - (d:ℝ)^2/log d^200 ≤ pilotCount d (n d) := by
  filter_upwards [hm.eventually_lastBlockSize_le,Offset.large_log 100,
    Offset.large_log (|α+kappa|+1), Offset.log_eventually 1201, eventually_gt_atTop (0:ℕ),
    hm.haar_slack.abs.eventually_lt_const (by linarith : |α+kappa| < |α+kappa|+1)] with
      d hlast hL hC hp hd hm'
  have hv : 0 < log d := by linarith
  have hn : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have h1 : 1 ≤ log d := by linarith
  rw [abs_div,abs_of_pos (by positivity : (0:ℝ)<d)] at hm'
  have ht := abs_le.mp ((div_le_iff₀ (by positivity : (0:ℝ)<d)).mp (hm'.le.trans hC))
  have hf : (lastBlockSize d:ℝ) ≤ d*log d^1000 := Nat.floor_le (by positivity)
  have hf' : (d:ℝ)*log d^1000 < (lastBlockSize d:ℝ)+1 := Nat.lt_floor_add_one _
  have hs := mul_le_mul_of_nonneg_left (le_self_pow₀ h1 (by decide : (900:ℕ) ≠ 0))
    (by positivity : (0:ℝ) ≤ d)
  have he : 100*log d^900 ≤ log d^1000 := by
    rw [show 1000 = 100+900 from rfl,pow_add]
    exact mul_le_mul_of_nonneg_right (by linarith [le_self_pow₀ h1 (by decide : (100:ℕ) ≠ 0)])
      (by positivity)
  have hy : 2*((d:ℝ)*log d^1000) ≤ (d:ℝ)^2/log d^200 := by
    field_simp
    apply le_trans _ hp
    rw [pow_succ (log _) 1200,mul_comm (log d^1200)]
    exact mul_le_mul_of_nonneg_right (by linarith only [hL]) (by positivity)
  rw [D,pilotCount,Nat.cast_sub hlast]
  unfold haarCenter at *
  constructor
  · linarith only [ht.1,hf',hs,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) d),
      hn,mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α:=ℝ) d)]
  · linarith only [ht.2,hf,hy,mul_le_mul_of_nonneg_left (le_self_pow₀ h1
      (by decide : (1000:ℕ) ≠ 0)) (Nat.cast_nonneg (α:=ℝ) d),hn]

end EllipsoidFitting.CriticalCLT.PilotWidth.Shift
