import roadmap.ellipsoid_clt_score_scale

/-!
# Expected score at a fixed regular vector
-/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real Matrix Finset
open scoped RealInnerProductSpace Topology
namespace EllipsoidFitting.CriticalCLT.Offset.Score
open TighterWindow Spectral SupportAlignment
variable {d m : ℕ} {w : Fin m → ℝ} {T : Set (MatE d)} {W : ℝ}

private theorem mean_errors {W e R B G x y : ℝ}
    (he : 1 ≤ e) (hx : 0 ≤ x) (hu : x ≤ 1/2) (hy : y ≤ 1/2) (hxW : x*W ≤ 2*e) (hyW : y*W ≤ 2*e)
    (hi : (1-x)*G ≤ B+e) (ho : (1-y)*B ≤ G+e)
    (hG : |G-W| ≤ e) (hR : |R-B| ≤ 1) : |R-W| ≤ 10*e := by
  have h1 : G ≤ W+e := by linarith only [(abs_le.mp hG).2]
  have he' : 0 ≤ e := by linarith only [he]
  have h2 := mul_le_mul_of_nonneg_left h1 hx
  have h3 := mul_le_mul_of_nonneg_right hy he'
  have h4 : B-W ≤ 8*e := by
    by_contra! hn
    linarith only [mul_lt_mul_of_pos_left hn (show 0 < 1-y by linarith only [hy]),hyW,h3,
      ho,h1]
  -- The lower comparison uses only x ≤ 1.
  have hu' : x ≤ 1 := by linarith only [hu]
  exact abs_le.mpr ⟨by linarith only [he,h2,hxW,hi,(abs_le.mp hG).1,(abs_le.mp hR).1,
      mul_le_mul_of_nonneg_right hu' he'],by linarith only [h4,he,(abs_le.mp hR).2]⟩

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

theorem mean_width (h : Large d) (hm : m = lastBlockSize d) (hw : Regular d w)
    (ht : ∀ v ∈ T, ‖v‖ ≤ radius d) (hz : 0 ∈ T)
    (hW : W ≤ 2*√(lastBlockSize d)) (hB : Width T W) :
    |rawWidth T w - W| ≤ 10*tol d := by
  have hT : ∀ v ∈ T, ‖v‖ ≤ 1 := fun v hv => (ht v hv).trans h.r1
  have hc := raw_center h.hd hw.unit hT hz
  have hg : |gaussianWidth T w - W| ≤ tol d :=
    hB _ _ hw.third (by unfold fourth; positivity) hw.fourth
  obtain ⟨x,y,hx,hx',hy,hy',hi,ho⟩ := both h.scales h.coupled h.rates
    (hm.le.trans h.hm) hm hw.unit hw.flat hT hz
  obtain ⟨hu,hxW⟩ := h.reduce_error hx (hx'.trans (h.loss hw)) hW
  obtain ⟨hv,hyW⟩ := h.reduce_error hy (hy'.trans (h.loss hw)) hW
  have hh : 3201/(d:ℝ) ≤ tol d := by
    have hd : 1 ≤ (d:ℝ) := by exact_mod_cast h.hd
    exact (div_le_self (by norm_num) hd).trans (by linarith only [h.tol_large])
  exact mean_errors h.tol1 hx hu hv hxW hyW (hi.trans (add_le_add le_rfl hh))
    (ho.trans (add_le_add le_rfl (by linarith only [h.tol_large]))) hg hc
end EllipsoidFitting.CriticalCLT.Offset.Score
