import roadmap.ellipsoid_clt_joint_stop
import roadmap.ellipsoid_clt_joint_limits

/-! # A common summable bound for the drift and the coupled variance -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Matrix
open scoped RealInnerProductSpace Matrix.Norms.L2Operator Topology
namespace EllipsoidFitting.CriticalCLT.Level.Joint
open TighterWindow Spectral GOE.Mixed
open PilotWidth (pairLaw ProbePair)
variable {d j m : ℕ} {a b : ℝ}

open PilotWidth (offset band cutoffTime inverseWidth)
open PilotWidth.Shift (D D_mono Regime regime)
variable {l : ℕ}


def rate (d j l : ℕ) : ℝ :=
  1/(d*log d) + (d:ℝ)/log d^2 * (1/((l:ℝ)+1) + 1/((j-l:ℕ):ℝ))

lemma rate_min (d j l : ℕ) : 1/(d*log d) ≤ rate d j l := by
  unfold rate
  exact le_add_of_nonneg_right (by positivity)

lemma rate_pos (h : Large d) (j l : ℕ) : 0 < rate d j l := by
  have := h.pos
  have := h.hd
  exact lt_of_lt_of_le (by positivity) (rate_min d j l)

lemma rate_sum (h : Large d) (hj : (j:ℝ) ≤ (d:ℝ)^2)
    (hlog : log ((j:ℝ)+1) ≤ 3*log d) :
    ∑ l ∈ Finset.range j, rate d j l ≤ 13*d/log d := by
  have he : ∑ l ∈ Finset.range j, 1/((l:ℝ)+1) =
      ∑ l ∈ Finset.range j, 1/((j-l:ℕ):ℝ) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.mp hi
    rw [show ((↑(j-1-i):ℝ)+1) = ↑(j-i:ℕ) by exact_mod_cast (by omega : j-1-i+1=j-i)]
  have hu := (PilotWidth.remaining_sum j j le_rfl).trans (mul_le_mul_of_nonneg_left hlog (by norm_num))
  have hd := h.hd
  have hp := h.pos
  simp only [rate,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul,he]
  apply (add_le_add (mul_le_mul_of_nonneg_right hj (by positivity))
    (mul_le_mul_of_nonneg_left (add_le_add hu hu) (by positivity))).trans_eq
  field_simp
  ring

structure Stage (d j l : ℕ) : Prop extends Large d where
  highLog : 10^20 ≤ log d
  wide : (d:ℝ)*log d^900 ≤ D d j
  before : l < j

namespace Stage
variable (h : Stage d j l)
include h

lemma reserve : (d:ℝ)*log d^900 ≤ D d l := h.wide.trans (D_mono h.before.le)
lemma remains : ((j-l:ℕ):ℝ) ≤ D d l := by
  have hn : 0 ≤ D d j := le_trans (by positivity) h.wide
  rw [Nat.cast_sub h.before.le]
  unfold D at *
  linarith

lemma rpos : 0 < D d l := by
  have hd := h.hd
  have hp := h.pos
  exact lt_of_lt_of_le (by positivity) h.reserve

lemma end_rate : (d:ℝ)/log d^2 * (1/D d l) ≤ rate d j l := by
  have hp := h.pos
  unfold rate
  refine le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine le_add_of_nonneg_of_le (by positivity) ?_
  have := Nat.sub_pos_of_lt h.before
  exact one_div_le_one_div_of_le (by positivity) h.remains

set_option maxRecDepth 4096 in
lemma early (he : (l:ℝ) < (d:ℝ)^2/log d^200) :
    log d^60/d ≤ rate d j l ∧ (d:ℝ)^2/8 ≤ D d l := by
  have hd := h.hd
  have hp := h.pos
  have hD : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have h1 : (l:ℝ)+1 ≤ (d:ℝ)^2/log d^62 := by
    have ho : 1 ≤ (d:ℝ)^2/log d^200 := by
      rw [le_div_iff₀ (by positivity),one_mul]
      exact (h.pow (by decide)).trans (le_self_pow₀ hD (by decide))
    apply (show (l:ℝ)+1 ≤ 2*((d:ℝ)^2/log d^200) by linarith).trans
    field_simp
    linarith [h.ge (by decide : (138:ℕ) ≠ 0)]
  constructor
  · unfold rate
    apply le_add_of_nonneg_of_le (by positivity)
    apply le_trans _ (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (by positivity)) (by positivity))
    field_simp at h1 ⊢
    exact h1
  · have h2 : (d:ℝ)^2/log d^200 ≤ (d:ℝ)^2/8 := by
      gcongr; linarith [h.ge (by decide : (200:ℕ) ≠ 0)]
    unfold D haarCenter
    linarith [Nat.cast_nonneg (α:=ℝ) d]

end Stage
end EllipsoidFitting.CriticalCLT.Level.Joint
