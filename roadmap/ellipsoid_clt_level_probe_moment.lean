import roadmap.ellipsoid_clt_joint_tail

/-!
# Second moment of an individual rank-one increment

At the length cutoff the second moment of the truncated loss is
bounded by a constant times the squared logarithm. The integrated
escape cost suffices to recover the same estimate for the full
increment. The proof permits a zero-dimensional cone.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Real Set
namespace EllipsoidFitting.CriticalCLT.Level.Joint
open TighterWindow PilotWidth
open private PilotWidth.energy_int from roadmap.ellipsoid_clt_row_tail
variable {d : ℕ} {a : ℝ} {K : SectionCone (MatE d)}

/-! ## Truncated and full second moments -/

private theorem cutoff_second (h : Large d) (ha : a^2 ≤ 2*(d:ℝ)) (hK : Sym K) :
    Integrable (fun g => loss a K (cutoffTime K) g ^ 2) (standardPointLaw d) ∧
      (∫ g, loss a K (cutoffTime K) g ^ 2 ∂standardPointLaw d) ≤ 2*log d^2 := by
  have hd := h.hd
  have hp := h.pos
  have hT : 0 ≤ cutoffTime K := by unfold cutoffTime;positivity
  obtain ⟨hi,he⟩ := truncated_second a K hd hT hK (PilotWidth.energy_int K)
  refine ⟨hi,he.trans ?_⟩
  change _ * K.dimension ≤ _
  have hδ : 0 ≤ K.dimension := integral_nonneg K.energy_nonneg
  rcases hδ.eq_or_lt with h0|h0
  · rw [← h0,mul_zero]
    positivity
  have hc : (cutoffTime K)^2/(d:ℝ)^2 * K.dimension = log d^2 := by
    rw [cutoffTime,div_pow,div_pow,sq_sqrt hδ]
    field_simp
  have hh : 1+a^2/(2*d) ≤ 2 := by linarith only [(div_le_one (by positivity)).mpr ha]
  rw [show (cutoffTime K)^2*(1+a^2/(2*d))/(d:ℝ)^2 * K.dimension =
      (1+a^2/(2*d))*((cutoffTime K)^2/(d:ℝ)^2 * K.dimension) by ring,hc]
  exact mul_le_mul_of_nonneg_right hh (sq_nonneg _)

theorem inc_second_of_sq (h : Large d) (ha : a^2 ≤ 2*(d:ℝ)) (hK : Sym K) (ht : Tail a K) :
    (∫ g, increment a K g ^ 2 ∂standardPointLaw d) ≤ 100*log d^2 := by
  have hd := h.hd
  have hp := h.pos
  have hT : 0 ≤ cutoffTime K := by unfold cutoffTime;positivity
  have hi := (inc_lp a K).integrable_sq
  obtain ⟨hj,he⟩ := cutoff_second h ha hK
  have hk := (boundaryCost_integrable a K (cutoffTime K)).const_mul (2*(d:ℝ)^2)
  have hu := integral_mono hi (((integrable_const (1:ℝ)).add (hj.const_mul 4)).add hk)
    (increment_bound a K hT)
  simp only [Pi.add_apply] at hu
  rw [integral_add ((integrable_const _).fun_add (hj.const_mul 4)) hk,
    integral_add (integrable_const _) (hj.const_mul 4),integral_const,probReal_univ,one_smul,
    integral_const_mul,integral_const_mul] at hu
  have hb : 2*(d:ℝ)^2*(4/(d:ℝ)^6) ≤ 8 := by
    rw [show 2*(d:ℝ)^2*(4/(d:ℝ)^6) = 8/(d:ℝ)^4 by field_simp;norm_num]
    exact div_le_self (by norm_num) (one_le_pow₀ (by exact_mod_cast hd : 1 ≤ (d:ℝ)))
  unfold Tail tail at ht
  linarith only [hu,he,(mul_le_mul_of_nonneg_left ht (show 0 ≤ 2*(d:ℝ)^2 by positivity)).trans hb,
    one_le_pow₀ h.one (n := 2)]

/-- Uniform second moment at each level used in the coupling. -/
theorem inc_second (h : Large d) (ha : a ∈ Icc (3:ℝ) 5) (hK : Sym K) (ht : Tail a K) :
    (∫ g, increment a K g ^ 2 ∂standardPointLaw d) ≤ 100*log d^2 := by
  have hD := h.pow (k := 1) (by decide)
  rw [pow_one] at hD
  exact inc_second_of_sq h (by nlinarith [ha.1,ha.2,h.high]) hK ht

end EllipsoidFitting.CriticalCLT.Level.Joint
