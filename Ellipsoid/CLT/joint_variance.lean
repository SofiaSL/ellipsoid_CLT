import Ellipsoid.CLT.joint_estimates
import Ellipsoid.CLT.level_probe_moment

/-! # The comparison of dimension increments costs o(d²) in total -/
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

variable {K M : SectionCone (MatE d)}

namespace Stage
variable (h : Stage d j l)
include h

lemma floor_rate : 1/log d^2 ≤ d * rate d j l := by
  have hp := h.pos
  have hd := h.hd
  apply le_trans _ (mul_le_mul_of_nonneg_left (rate_min d j l) (Nat.cast_nonneg d))
  field_simp
  exact h.one

set_option maxRecDepth 4096 in
lemma outside (hs : d*rate d j l < log d^2) :
    Middle d l ∧ (d:ℝ)^2/log d^4 ≤ D d l := by
  have hp := h.pos
  have hd : 0 < (d:ℝ) := by exact_mod_cast h.hd
  have hr := h.rpos
  have hu := (mul_le_mul_of_nonneg_left h.end_rate hd.le).trans hs.le
  have hh : (d:ℝ)^2/log d^4 ≤ D d l := by
    field_simp at hu ⊢
    exact hu
  refine ⟨⟨?_,?_⟩,hh⟩
  · by_contra! he
    have hv := (mul_le_mul_of_nonneg_left (h.early he).1 hd.le).trans_lt hs
    rw [mul_div_cancel₀ _ hd.ne'] at hv
    exact hv.not_ge (pow_le_pow_right₀ h.one (by decide))
  · have ht : 2*((d:ℝ)^2/log d^200) ≤ (d:ℝ)^2/log d^4 := by
      field_simp
      linarith [h.ge (by decide : (196:ℕ) ≠ 0)]
    have hm : (d:ℝ)/2 ≤ (d:ℝ)^2/log d^4 := by
      field_simp
      linarith [h.pow (by decide : 4 ≤ 1000)]
    unfold D haarCenter at hh
    linarith

lemma short_time (hs : d*rate d j l < log d^2) (hδ : D d l/2 ≤ K.dimension) :
    cutoffTime K ≤ log d^6 := by
  have hp := h.pos
  have hd : 0 < (d:ℝ) := by exact_mod_cast h.hd
  have hu := (h.outside hs).2
  have hk : 0 < K.dimension := by linarith [h.rpos]
  have h1 : (d:ℝ)^2/log d^10 ≤ (d:ℝ)^2/log d^4/2 := by
    field_simp
    linarith [h.ge (by decide : (6:ℕ) ≠ 0)]
  have h2 : (d:ℝ)/log d^5 ≤ √K.dimension := by
    rw [Real.le_sqrt (by positivity) hk.le,div_pow,← pow_mul]
    exact h1.trans ((div_le_div_of_nonneg_right hu (by norm_num)).trans hδ)
  unfold cutoffTime
  field_simp at h2 ⊢
  exact h2

lemma constant_sq (ha : |bias a d| ≤ log d/d) (hb : |bias 4 d| ≤ log d/d) :
    (bias a d - bias 4 d)^2 ≤ 4*(d*rate d j l) := by
  have hd := h.hd
  have hp := h.pos
  have ht : log d/d ≤ 1/log d := by
    field_simp
    exact h.pow (by decide)
  have hu := (abs_sub _ _).trans (add_le_add (ha.trans ht) (hb.trans ht))
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) hu 2).trans
    ((show (1/log d+1/log d)^2 = 4*(1/log d^2) by ring).le.trans
      (mul_le_mul_of_nonneg_left h.floor_rate (by norm_num)))

end Stage

def spread (a : ℝ) (K M : SectionCone (MatE d)) (g : Fin d → ℝ) :=
  increment a K g - increment 4 M g

lemma wide_second (h : Large d) (ha : a ∈ Icc (3:ℝ) 5) (hK : Sym K) (hM : Sym M)
    (hu : Tail a K) (hv : Tail 4 M) :
    (∫ g, spread a K M g ^ 2 ∂standardPointLaw d) ≤ 400*log d^2 := by
  have hi := (inc_lp a K).integrable_sq
  have hj := (inc_lp 4 M).integrable_sq
  have hk := ((inc_lp a K).sub (inc_lp 4 M)).integrable_sq
  have he := integral_mono hk ((hi.fun_add hj).const_mul 2) (fun g => by
    change (increment a K g-increment 4 M g)^2 ≤ 2*(increment a K g ^ 2 + increment 4 M g ^ 2)
    nlinarith [sq_nonneg (increment a K g + increment 4 M g)])
  rw [integral_const_mul,integral_add hi hj] at he
  unfold spread
  simp only [Pi.sub_apply] at he
  linarith only [he,inc_second h ha hK hu,inc_second h (by norm_num : (4:ℝ) ∈ Icc 3 5) hM hv]

/-- Combine the comparison for nearby projections with the tail bound outside the middle range.
Paper: Proposition 5.17. -/
theorem spread_second (ha : a ∈ Icc (3:ℝ) 5) :
    ∀ᶠ d : ℕ in atTop, ∀ {m j l : ℕ} (v : Offset.Cloud d m), Stage d j l →
      Regular a v l → Regular 4 v l → |offset l (history ((a+4)/2) v)| ≤ band d →
      (∫ g, spread a (cone a v l) (cone 4 v l) g ^ 2 ∂standardPointLaw d) ≤
        400*(d*rate d j l) := by
  filter_upwards [tail_est a,tail_est 4,close ha (by norm_num : (4:ℝ) ∈ Icc 3 5)] with d ht hs hc
  intro m j l v h hu hv he
  have hK : Sym (cone a v l) :=
    fun x hx => ((mem_prefixCone (history a v) l x).mp hx).1.isHermitian
  have hM : Sym (cone 4 v l) :=
    fun x hx => ((mem_prefixCone (history 4 v) l x).mp hx).1.isHermitian
  have h1 := h.regular hu
  have h2 := h.regular hv
  have h3 := ht (history a v) l h1.width
  have h4 := hs (history 4 v) l h2.width
  rcases le_or_gt (log d^2) (d * rate d j l) with hbig|hsmall
  · exact (wide_second h.toLarge ha hK hM h3 h4).trans (by gcongr)
  have hm := (h.outside hsmall).1
  have h5 := hc v hm hu.banded hv.banded he
  exact (second h.toLarge ha hK hM h5 h3 h4 (h.short_time hsmall h1.between.1)
    (h.short_time hsmall h2.between.1)).trans (by linarith [h.floor_rate,show 0 ≤ 1/log d^2 by positivity])

end EllipsoidFitting.CriticalCLT.Level.Joint
