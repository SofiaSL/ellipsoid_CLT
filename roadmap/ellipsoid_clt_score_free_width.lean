import roadmap.ellipsoid_clt_score_geometry
import roadmap.ellipsoid_clt_score_location

/-!
# The width of each unrestricted score slice from four shifted energies
-/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Matrix
open scoped RealInnerProductSpace Topology
namespace EllipsoidFitting.CriticalCLT.Offset.Score
open TighterWindow Spectral
open PilotWidth.Shift (axis_estimate point poly_two_sided)
variable {d n : ℕ} {v : Cloud d n} {x ε δ D U y : ℝ}

theorem Close.energy (hc : Close d δ) (h : Large d)
    (hb : |δ-D| ≤ 2*d*log d^70) (hu : U-2*D ≤ D/log d^108) :
    U ≤ 2*δ+4*δ/log d^108 := by
  have hp := h.pos
  have hh : 4*d*log d^70 ≤ δ/log d^108 := by
    rw [le_div_iff₀ (by positivity),mul_assoc,← pow_add]
    exact hc.high h
  have ht : δ/log d^108 ≤ δ := div_le_self (hc.pos h).le (one_le_pow₀ h.one)
  have hd : D ≤ 2*δ := by linarith only [hh,ht,(abs_le.mp hb).1,hc.pos h]
  rw [mul_div_assoc]
  have hm := div_le_div_of_nonneg_right hd (show 0 ≤ log d^108 by positivity)
  rw [mul_div_assoc] at hm
  linarith only [hu,hm,hh,(abs_le.mp hb).1,show 0 ≤ δ/log d^108 by
    exact div_nonneg (hc.pos h).le (by positivity)]

private lemma energy_sqrt {L : ℝ} (hδ : 0 < δ) (hL : 0 < L) (hu : U ≤ 2*δ+4*δ/L) :
    √U ≤ √2*(√δ+√δ/L) := by
  apply sqrt_le_iff.mpr
  refine ⟨by positivity,hu.trans ?_⟩
  rw [mul_pow,sq_sqrt (by norm_num)]
  have hh : √δ*(√δ/L) = δ/L := by rw [← mul_div_assoc,mul_self_sqrt hδ.le]
  rw [mul_div_assoc (4:ℝ) δ]
  nlinarith only [sq_sqrt hδ.le,hh,sq_nonneg (√δ/L)]

theorem Close.axis (hc : Close d δ) (h : Large d)
    (hb : |δ-D| ≤ 2*d*log d^70) (hu : U-2*D ≤ D/log d^108)
    (hy : √2*y ≤ √U+4) : y ≤ √δ + 8*√d*log d^392 := by
  have hp := h.pos
  have hs := energy_sqrt (L:=log d^108) (hc.pos h) (pow_pos hp _) (hc.energy h hb hu)
  have hh : √δ/log d^108 ≤ 2*√d*log d^392 := by
    rw [div_le_iff₀ (by positivity),mul_assoc (2*√d),← pow_add,mul_assoc]
    exact (hc.upper h).trans (mul_le_mul_of_nonneg_left h.root (by norm_num))
  have hr : 1 ≤ √(2:ℝ) := one_le_sqrt.mpr (by norm_num)
  have hx : 1 ≤ √d*log d^392 := one_le_mul_of_one_le_of_one_le
    (one_le_sqrt.mpr (by exact_mod_cast h.hd)) (one_le_pow₀ h.one)
  have he : y ≤ √δ + √δ/log d^108 + 4 := by
    apply le_of_mul_le_mul_left _ (show 0 < √(2:ℝ) by positivity)
    rw [mul_add]
    linarith only [hy,hs,hr]
  linarith only [hx,he,hh]

theorem Large.budget (h : Large d) :
    5000000+(32/log d^900*(8*√d*log d^392)+4) ≤ √d/log d^501 := by
  have hp := h.pos
  have hx : 5000004 ≤ √d/log d^508 := by
    rw [le_div_iff₀ (by positivity)]
    refine le_trans ?_ ((h.huge (show (508:ℕ)<10000 by decide)).trans h.gap)
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have he : 32/log d^900*(8*√d*log d^392) = 256*(√d/log d^508) := by field_simp; ring
  have hf : 257*(√d/log d^508) ≤ √d/log d^501 := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),mul_comm (257:ℝ),
      mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine le_trans ?_ (h.huge (by decide : (501:ℕ)<508))
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  linarith only [hx,he,hf]

theorem width_of_free (h : Large d) (hd : 1000000 ≤ d)
    (hs : Reference (base v)) (ht : ∀ u ∈ translated v x, ‖u‖ ≤ 1)
    (hc : Close d (sectionAt v x).dimension)
    (hb : |(sectionAt v x).dimension-D| ≤ 2*d*log d^70)
    (hu : ∀ i s : Bool, CriticalCLT.Level.Free.U (sectionAt v x) i s 1 - 2*D ≤ D/log d^108) :
    Width (translated v x) (√(sectionAt v x).dimension) := by
  intro q p hq hp hp'
  have hp'' : |p| ≤ (log d^980)⁻¹ := by rw [abs_of_nonneg hp];exact hp'
  have hl := inv_le_one_of_one_le₀ (one_le_pow₀ h.one (n:=980))
  have hm := mean_error hd (by linarith only [h.big]) hs ht (hq.trans hl) (hp''.trans hl)
  have haxis (i s : Bool) :
      (∫ g, ‖(sectionAt v x).proj (point i s g)‖ ∂stdGaussian (MatE d)) ≤
        √(sectionAt v x).dimension + 8*√d*log d^392 :=
    hc.axis h hb (hu i s) (axis_estimate (sectionAt v x) i s (by omega) (by linarith only [h.big]))
  have hp₁ := h.pos
  have h₁ := poly_two_sided (section_sym v x) (by omega) (by linarith only [h.big])
    (by positivity) haxis hq hp''
  exact (abs_sub_le _ _ _).trans ((add_le_add hm h₁).trans h.budget)

attribute [local irreducible] radius tol slack ζ in
theorem level_of_free (h : Scales d ε) (hd : 1000000 ≤ d) (hx : |x| ≤ 1)
    (hv : |pilotSurplusRV v| ≤ log d) (hl : Localized v (pilotCount d n)) (hf : FreeBounds v x ε) :
    Level v x (levelDeficit v x) ε := by
  have hs := base_reference h.toLarge ((neg_le_abs _).trans hv)
  have ht : ∀ u ∈ translated v x, ‖u‖ ≤ 1 := fun u hu =>
    (translated_small h.toLarge hs hl h.center hx u hu).trans h.r1
  have hb := deficit_small h.toLarge hv hx
  exact Level.of_dimension h hb hf.2.2 (width_of_free h.toLarge hd hs ht
    (close_of_location h hb hf.2.2) hf.2.1 hf.1)

end EllipsoidFitting.CriticalCLT.Offset.Score
