import roadmap.ellipsoid_clt_score_pair

/-!
# Logarithmic scales for the last-block upper test
-/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real Matrix Finset
open scoped RealInnerProductSpace Topology
namespace EllipsoidFitting.CriticalCLT.Offset.Score
open TighterWindow Spectral SupportAlignment
variable {d m : ℕ}

structure Large (d : ℕ) : Prop where
  dim : 10000 ≤ d
  big : 10^22 ≤ log d
  gap : log d ^ 10000 ≤ √d
  coupled : Transport.Coupled d
  rates : Green.Rates d (Transport.rate d) (100*log d)

theorem large : ∀ᶠ d : ℕ in atTop, Large d := by
  filter_upwards [eventually_ge_atTop 10000,
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (10^22),
    Separator.eventually_log_gap 1 10000 0, Transport.coupled, Green.rates 6000] with d hd hp h hc hr
  have : 0 < d := by omega
  rw [one_mul,pow_zero,div_one,div_le_iff₀ (by positivity),one_mul] at h
  exact ⟨hd,hp,h,hc,hr⟩

variable (h : Large d)
include h

theorem Large.hd : 0 < d := lt_of_lt_of_le (by decide) h.dim
theorem Large.one : 1 ≤ log d := by linarith only [h.big]
theorem Large.pos : 0 < log d := zero_lt_one.trans_le h.one
theorem Large.ld : log d ≤ √d :=
  (le_self_pow₀ h.one (show (10000:ℕ) ≠ 0 by decide)).trans h.gap
theorem Large.sd : √d ≤ d :=
  sqrt_le_iff.mpr ⟨by positivity,le_self_pow₀ (by exact_mod_cast h.hd) (by decide)⟩

theorem Large.upper : (lastBlockSize d:ℝ) ≤ d*log d^1000 := by
  have := h.pos
  exact Nat.floor_le (by positivity)

theorem Large.lower : d*log d^1000 ≤ 2*(lastBlockSize d:ℝ) := by
  have aux (x : ℝ) (hx : 2 ≤ x) : x ≤ 2*(⌊x⌋₊:ℝ) := by linarith only [Nat.lt_floor_add_one x,hx]
  have h1 : 2 ≤ (d:ℝ)*log d^1000 :=
    (show (2:ℝ) ≤ d by exact_mod_cast (le_trans (by decide : 2 ≤ 10000) h.dim)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h.one))
  exact aux _ h1

theorem Large.hm : lastBlockSize d ≤ d^2 := by
  have he := h.upper.trans (mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ h.one
    (show 1000 ≤ (10000:ℕ) by decide)).trans (h.gap.trans h.sd)) (Nat.cast_nonneg _))
  rw [← sq] at he
  exact_mod_cast he

theorem Large.many : 100*d ≤ lastBlockSize d := by
  have hp : 200 ≤ log d ^ 1000 := by
    linarith only [h.big,le_self_pow₀ h.one (show (1000:ℕ) ≠ 0 by decide)]
  have he : 100*(d:ℝ) ≤ (lastBlockSize d:ℝ) := by
    linarith only [mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α:=ℝ) d),h.lower]
  exact_mod_cast he

theorem Large.mpos : 0 < lastBlockSize d :=
  lt_of_lt_of_le (Nat.mul_pos (by decide) h.hd) h.many

theorem Large.root : √(lastBlockSize d) ≤ √d*log d^500 := by
  have := h.pos
  apply sqrt_le_iff.mpr
  rw [mul_pow,sq_sqrt (by positivity),← pow_mul]
  exact ⟨by positivity,h.upper⟩

theorem Large.root_lower : √d*log d^500 ≤ 2*√(lastBlockSize d) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity),← pow_mul]
  norm_num
  linarith only [h.lower,Nat.cast_nonneg (α:=ℝ) (lastBlockSize d)]

theorem Large.unit : unitScale d ≤ (log d^980)⁻¹ := by
  have hp := h.pos
  have hm := h.mpos
  have h1 : 2 ≤ log d^20 := by
    linarith only [h.big,le_self_pow₀ h.one (show (20:ℕ) ≠ 0 by decide)]
  have hh := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (d:ℝ)*log d^980 by positivity)
  rw [mul_assoc _ _ (log d^20),← pow_add,show 980+20=(1000:ℕ) by decide] at hh
  rw [unitScale,div_le_iff₀ (by positivity),inv_mul_eq_div,le_div_iff₀ (by positivity)]
  linarith only [h.lower,hh]

theorem Large.scales : Transport.Scales d (log d^400)⁻¹ := by
  have hp := h.pos
  have hd := h.hd
  have hm := h.mpos
  have h1 : 10^18 ≤ log d^400 := by
    linarith only [h.big,le_self_pow₀ h.one (show (400:ℕ) ≠ 0 by decide)]
  refine ⟨le_trans (by decide) h.dim,h.one,by positivity,?_,by unfold unitScale; positivity,
    h.unit.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ h.one (by decide))),?_⟩
  · rw [one_div]
    exact inv_anti₀ (by norm_num) h1
  · rw [Transport.rate,show 6000 = (1000:ℕ)*6 by decide,pow_mul,← inv_pow]
    apply pow_le_pow_left₀ (by positivity)
    rw [unitScale,inv_le_iff_one_le_mul₀ (by positivity),div_mul_eq_mul_div,
      le_div_iff₀ (by positivity),one_mul]
    exact h.upper

def tol (d : ℕ) := √d/log d^501
def radius (d : ℕ) := (log d^3000)⁻¹

theorem Large.tol : log d^2 ≤ Score.tol d := by
  have hp := h.pos
  rw [Score.tol,le_div_iff₀ (by positivity),← pow_add]
  exact (pow_le_pow_right₀ h.one (by decide)).trans h.gap

theorem Large.tol1 : 1 ≤ Score.tol d := (one_le_pow₀ h.one).trans h.tol
theorem Large.tol' : 0 < Score.tol d := by have hp := h.pos; have hd := h.hd; unfold Score.tol; positivity

theorem Large.r0 : 0 < radius d := by have := h.pos; unfold radius; positivity
theorem Large.r1 : radius d ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ h.one)

omit h in
structure Regular (d : ℕ) (w : Fin m → ℝ) : Prop where
  unit : ∑ i, w i^2 = 1
  flat : ∀ i, |√d * w i| ≤ 8*(log d^400)⁻¹
  third : |cubic (√d) w| ≤ (log d^980)⁻¹
  fourth : SupportAlignment.fourth (√d) w ≤ (log d^980)⁻¹

theorem Large.loss {w : Fin m → ℝ} (hw : Regular d w) :
    10^17 * SupportAlignment.loss (2*(log d^400)⁻¹) (unitScale d) (√d) w ≤
      (log d^1001)⁻¹ := by
  have hp := h.pos
  have h0 (p : ℝ) (hp' : 10^22 ≤ p) :
      10^17*(2*(p^400)⁻¹*((p^980)⁻¹+(p^980)⁻¹) + 2*(2*(p^400)⁻¹)*(p^980)⁻¹
        + ((p^980)⁻¹)^2 + ((p^980)⁻¹)^2) ≤ (p^1001)⁻¹ := by
    have hp0 : 0 < p := by linarith
    have hp1 : 1 ≤ p := by linarith
    have hm : (p^980)⁻¹ ≤ (p^400)⁻¹ := inv_anti₀ (by positivity)
      (pow_le_pow_right₀ hp1 (by decide))
    have he : 10^18 * ((p^400)⁻¹ * (p^980)⁻¹) ≤ (p^1001)⁻¹ := by
      rw [← mul_inv,← pow_add]
      field_simp
      rw [show 400+980=379+(1001:ℕ) by decide,pow_add]
      exact mul_le_mul_of_nonneg_right (by linarith only [hp',le_self_pow₀ hp1 (show (379:ℕ) ≠ 0 by decide)]) (by positivity)
    linarith only [he,mul_le_mul_of_nonneg_right hm (show 0 ≤ (p^980)⁻¹ by positivity)]
  have hu := h.scales.scale
  unfold SupportAlignment.loss
  refine le_trans ?_ (h0 _ h.big)
  rw [← sq_abs (cubic _ _)]
  have hq := hw.third
  have hv := hw.fourth
  have hz := h.unit
  gcongr

end EllipsoidFitting.CriticalCLT.Offset.Score
