import roadmap.ellipsoid_clt_joint_control
import roadmap.ellipsoid_clt_summation

/-! # Combining the early, central and terminal drift errors -/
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

open private PilotWidth.singular_bound from roadmap.ellipsoid_clt_summation
open private Offset.large_log from roadmap.ellipsoid_clt_offset_pilot

theorem bias_bound (a : ℝ) :
    ∀ᶠ d : ℕ in atTop, |bias a d| ≤ log d/d := by
  filter_upwards [Offset.large_log |-2*Level.drift a|] with d h
  rw [bias,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) d)]
  exact div_le_div_of_nonneg_right h (Nat.cast_nonneg _)

namespace Stage
variable (h : Stage d j l)
include h

lemma tiny : 4/(d:ℝ)^6 ≤ 4 * rate d j l := by
  have hd := h.hd
  have hp := h.pos
  apply le_trans _ (mul_le_mul_of_nonneg_left (rate_min d j l) (by norm_num : (0:ℝ) ≤ 4))
  field_simp
  have h1 : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  exact (by simpa using h.pow (by decide : 1 ≤ 1000) : log d ≤ (d:ℝ)).trans
    (le_self_pow₀ h1 (by decide))

lemma singular {δ : ℝ} (hδ : D d l/2 ≤ δ) (hw : (d:ℝ)*log d^126 ≤ δ) :
    log d^2*((d:ℝ)^2/(log d^18*δ))/d + log d^60*(√((d:ℝ)/δ))^3 ≤
      4 * rate d j l := by
  have hd : 0 < (d:ℝ) := by exact_mod_cast h.hd
  have hp := h.pos
  have hδ' : 0 < δ := by linarith [h.rpos]
  have hu := PilotWidth.singular_bound hd h.one h.rpos hδ hw
  apply le_trans _ (mul_le_mul_of_nonneg_left h.end_rate (by norm_num : (0:ℝ) ≤ 4))
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hu hd.le).trans_eq (by ring))
  rw [mul_add]
  refine add_le_add ?_ ?_
  · field_simp
    exact h.one
  rw [← mul_assoc,mul_div_cancel₀ _ hd.ne']
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one (by decide)) (by positivity)

set_option maxRecDepth 4096 in
lemma bound (K : SectionCone (MatE d)) (hδ : D d l/2 ≤ K.dimension)
    (hw : (d:ℝ)*log d^126 ≤ K.dimension) {X : ℝ}
    (he : X ≤ 2*log d^60*d/K.dimension + 4/(d:ℝ)^6 + log d/d)
    (hr : ∀ B : ℝ, 0 ≤ B → TypicalGap a K B →
      X ≤ 4*(log d^2*B/d + log d^60*(inverseWidth K)^3) + 4/(d:ℝ)^6)
    (hm : Middle d l → TypicalGap a K (1/log d^3))
    (hl : PilotWidth.Late.start d ≤ (l:ℝ) →
      TypicalGap a K ((d:ℝ)^2/(log d^18*K.dimension))) : X ≤ 100 * rate d j l := by
  have hd := h.hd
  have hp := h.pos
  have hδ' : 0 < K.dimension := by linarith [h.rpos]
  have hp' := rate_pos h.toLarge j l
  by_cases h0 : (l:ℝ) < (d:ℝ)^2/log d^200
  · obtain ⟨ha,hb⟩ := h.early h0
    have h1 : log d/d ≤ log d^60/d :=
      div_le_div_of_nonneg_right (le_self_pow₀ h.one (by decide)) (by positivity)
    have h2 : 2*log d^60*d/K.dimension ≤ 32*(log d^60/d) := by
      field_simp
      linarith only [hδ,hb]
    linarith only [he,h1,h2,ha,h.tiny,hp']
  have hs := h.singular hδ hw
  rcases le_total (l:ℝ) (PilotWidth.Late.start d) with h1|h1
  · have h2 := hr _ (by positivity) (hm ⟨le_of_not_gt h0,h1⟩)
    rw [show log d^2*(1/log d^3)/d = 1/(d*log d) by field_simp] at h2
    have h3 : 0 ≤ log d^2*((d:ℝ)^2/(log d^18*K.dimension))/d := by positivity
    unfold inverseWidth at h2
    linarith only [h2,h3,hs,h.tiny,rate_min d j l,hp']
  · have h2 := hr _ (by positivity) (hl h1)
    unfold inverseWidth at h2
    linarith only [h2,hs,h.tiny,hp']

end Stage
end EllipsoidFitting.CriticalCLT.Level.Joint
