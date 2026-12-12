import Ellipsoid.CLT.score_scale

/-! # Expected score at a fixed regular vector -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Real Matrix Finset
open scoped RealInnerProductSpace Topology
namespace EllipsoidFitting.CriticalCLT.Offset.Score
open TighterWindow Spectral SupportAlignment
variable {d m : ℕ} {w : Fin m → ℝ} {T : Set (MatE d)} {W : ℝ}

theorem Large.reduce_error (h : Large d) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ (log d^1001)⁻¹)
    (hW : W ≤ 2*√(lastBlockSize d)) : x ≤ 1/2 ∧ x*W ≤ 2*Score.tol d := by
  have hp := h.pos
  have h1 : 2 ≤ log d^1001 := by
    linarith only [h.big,le_self_pow₀ h.one (show (1001:ℕ) ≠ 0 by decide)]
  refine ⟨hx'.trans (by rw [one_div]; exact inv_anti₀ (by norm_num) h1),?_⟩
  refine (mul_le_mul_of_nonneg_left hW hx).trans ((mul_le_mul hx'
    (mul_le_mul_of_nonneg_left h.root zero_le_two) (by positivity) (by positivity)).trans_eq ?_)
  unfold Score.tol
  rw [show 1001=501+(500:ℕ) by decide,pow_add]
  field_simp

theorem Large.tol_large (h : Large d) : 10000 ≤ Score.tol d := by
  linarith only [h.big,le_self_pow₀ h.one (show (2:ℕ) ≠ 0 by decide),h.tol]

private lemma mean_error {x e G B R u : ℝ} (h₀ : 0 ≤ x) (hu : x ≤ 1/2)
    (hx : x*W ≤ 2*e) (he : 1 ≤ e) (hc : |R-B| ≤ 1)
    (hg : |G-W| ≤ e) (hs : |B-G| ≤ 2*x*G+u) (hh : u ≤ e) : |R-W| ≤ 10*e := by
  refine (abs_sub_le _ B _).trans ?_
  linarith only [hc,abs_sub_le B G W,hg,hs,he,hh,hx,
    mul_le_mul_of_nonneg_left (abs_le.mp hg).2 h₀,
    mul_le_mul_of_nonneg_right hu (zero_le_one.trans he)]

theorem mean_width (h : Large d) (hm : m = lastBlockSize d) (hw : Regular d w)
    (ht : ∀ v ∈ T, ‖v‖ ≤ radius d) (hz : 0 ∈ T)
    (hW : W ≤ 2*√(lastBlockSize d)) (hB : Width T W) :
    |rawWidth T w - W| ≤ 10*tol d := by
  have hT : ∀ v ∈ T, ‖v‖ ≤ 1 := fun v hv => (ht v hv).trans h.r1
  have hc := raw_center h.hd hw.unit hT hz
  have hg : |gaussianWidth T w - W| ≤ tol d :=
    hB _ _ hw.third (by unfold fourth; positivity) hw.fourth
  have hs := signed_width h.scales h.coupled h.rates (hm.le.trans h.hm) univ
    (by simpa using hm) (by simp) hw.unit hw.flat hT hz
  have hl := h.loss hw
  have h₀ : 0 ≤ 10^17 * spectralLoss d (log d^400)⁻¹ w := by
    have := h.pos
    unfold spectralLoss fourth
    positivity
  obtain ⟨hu,hx⟩ := h.reduce_error h₀ hl hW
  have hh : 3201/(d:ℝ)^2 ≤ tol d := by
    have hd : 1 ≤ (d:ℝ) := by exact_mod_cast h.hd
    exact (div_le_self (by norm_num) (one_le_pow₀ hd)).trans (by linarith only [h.tol_large])
  exact mean_error h₀ hu hx h.tol1 hc hg hs hh

end EllipsoidFitting.CriticalCLT.Offset.Score
