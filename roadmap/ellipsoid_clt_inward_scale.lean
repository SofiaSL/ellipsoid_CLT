import roadmap.ellipsoid_clt_inward_edge

/-!
# Parameters in the weighted spectral transport
-/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Finset Matrix
open scoped Topology
namespace EllipsoidFitting.CriticalCLT.Spectral.Transport
open TighterWindow SupportAlignment
variable {d m : ℕ} {a q p h : ℝ} {w : Fin m → ℝ}

def radius (q p a h : ℝ) := |q| + p + √(16*a*p) + h
def rate (d : ℕ) := (log d ^ 6000)⁻¹

structure Scales (d : ℕ) (a : ℝ) : Prop where
  dim : 1000 ≤ d
  loglarge : 1 ≤ log d
  pos : 0 < a
  small : a ≤ 1/10^18
  scale : 0 < unitScale d
  bound : unitScale d ≤ a
  fine : rate d ≤ unitScale d ^ 6

theorem scales : ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ᶠ d : ℕ in atTop, Scales d a := by
  have hs : ∀ᶠ a in 𝓝[>] (0:ℝ), a ≤ 1/10^18 :=
    eventually_nhdsWithin_of_eventually_nhds
      ((continuous_id'.tendsto 0).eventually_le_const (by norm_num))
  filter_upwards [hs,eventually_mem_nhdsWithin] with a ha' ha
  change 0 < a at ha
  have hlim : Tendsto unitScale atTop (𝓝 0) := by
    unfold unitScale
    simpa [unitScale,Pi.inv_def] using block_ratio.inv_tendsto_atTop
  filter_upwards [eventually_ge_atTop 1000,hlim.eventually_le_const ha,
    block_ratio.eventually_gt_atTop 0,
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1]
    with d hd hsmall hu hp
  change 1 ≤ log d at hp
  have hd' : 0 < d := by omega
  have hu' : 0 < unitScale d := by simpa [unitScale] using inv_pos.mpr hu
  refine ⟨hd,hp,ha,ha',hu',hsmall,?_⟩
  have hh : (lastBlockSize d:ℝ) / d ≤ log d ^ 1000 := by
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact Nat.floor_le (by positivity)
  rw [rate,show 6000 = (1000:ℕ)*6 by decide,pow_mul,← inv_pow]
  apply pow_le_pow_left₀ (by positivity)
  simpa [unitScale] using inv_anti₀ hu hh

theorem Scales.hd (hs : Scales d a) : 0 < d := lt_of_lt_of_le (by norm_num) hs.dim
theorem Scales.hp (hs : Scales d a) : 0 < rate d := by
  have : 0 < log d := by linarith only [hs.loglarge]
  unfold rate; positivity

theorem Scales.flat (hs : Scales d a) : 8*a ≤ 1/8 := by linarith only [hs.small]

def sampleModel (hs : Scales d a) (hw : ∑ i, w i^2 = 1) (ha : ∀ i, |√d*w i| ≤ 8*a) :
    Model m where
  mass i := w i ^ 2
  pole i := √d*w i
  nonneg _ := sq_nonneg _
  total := hw
  small i := (ha i).trans hs.flat

variable (hs : Scales d a) (hw : ∑ i, w i^2 = 1) (ha : ∀ i, |√d*w i| ≤ 8*a)

theorem sampleModel_q : (sampleModel hs hw ha).q = cubic (√d) w :=
  sum_congr rfl fun i _ => by simp only [sampleModel]; ring

theorem sampleModel_p : (sampleModel hs hw ha).p = fourth (√d) w :=
  sum_congr rfl fun i _ => by simp only [sampleModel]; ring

theorem sampleModel_K : (sampleModel hs hw ha).K = transform d w := by
  funext s
  simp only [Model.K,Model.part,sampleModel,Complex.ofReal_pow,transform]

def deviation (d : ℕ) (w : Fin m → ℝ) (a : ℝ) :=
  radius (cubic (√d) w) (fourth (√d) w) a (unitScale d)

private theorem radius_bounds (ha : 0 < a) (ha' : a ≤ 1/10^18) (hq : |q| ≤ 8*a)
    (_hp : 0 ≤ p) (hp' : p ≤ (8*a)^2) (hh : h ≤ a) :
    p ≤ a ∧ radius q p a h ≤ 1/10^15 := by
  have h1 : p ≤ a := by nlinarith only [hp',mul_le_mul_of_nonneg_left ha' ha.le,ha]
  have h2 : √(16*a*p) ≤ 4*a := sqrt_le_iff.mpr ⟨by positivity,
    by linarith only [mul_le_mul_of_nonneg_left h1 ha.le]⟩
  exact ⟨h1,by unfold radius; linarith only [h1,h2,ha',hq,hh]⟩

theorem radius_lower (ha : 0 < a) (hp : 0 ≤ p) (hh : 0 < h) :
    16*a*p+h^2 ≤ radius q p a h ^ 2 := by
  have h1 : √(16*a*p) + h ≤ radius q p a h := by
    unfold radius; linarith only [hp,abs_nonneg q]
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  nlinarith only [h2,sq_sqrt (show 0 ≤ 16*a*p by positivity),
    mul_nonneg (sqrt_nonneg (16*a*p)) hh.le]

theorem small_model : Small (sampleModel hs hw ha) (deviation d w a) := by
  obtain ⟨hq,hp,hp'⟩ := light_moments hw ha
  let q := cubic (√d) w
  let p := fourth (√d) w
  have he := (radius_bounds hs.pos hs.small hq hp hp' hs.bound).2
  have hl : 16*a*p + unitScale d ^2 ≤ deviation d w a ^2 := radius_lower hs.pos hp hs.scale
  refine ⟨?_,he,?_,?_,?_⟩
  · unfold deviation radius; have := hs.scale; positivity
  · rw [sampleModel_q]
    unfold deviation radius
    linarith only [hp,sqrt_nonneg (16*a*p),hs.scale]
  · rw [sampleModel_p]
    unfold deviation radius
    linarith only [abs_nonneg q,sqrt_nonneg (16*a*p),hs.scale]
  · calc
      _ ≤ ∑ i, 8*a*(√d ^ 2 * w i^4) := by
        refine sum_le_sum fun i _ => ?_
        change w i ^2 * |√d*w i|^3 ≤ _
        rw [pow_succ |√d*w i| 2, sq_abs]
        exact (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (ha i) (sq_nonneg _)) (sq_nonneg _)).trans_eq (by ring)
      _ = 8*a*p := by rw [← Finset.mul_sum]; rfl
      _ ≤ _ := by linarith only [hl,mul_nonneg hs.pos.le hp,sq_nonneg (unitScale d)]

include hs hw ha in
theorem fine_deviation : rate d ≤ deviation d w a ^6 := by
  have hp := (light_moments hw ha).2.1
  refine hs.fine.trans (pow_le_pow_left₀ hs.scale.le ?_ _)
  unfold deviation radius
  exact le_add_of_nonneg_left (by positivity)

private theorem radius_square (ha : 0 < a) (hp : 0 ≤ p) (hpa : p ≤ a) (q h : ℝ) :
    radius q p a h ^2 ≤ 4*(q^2+17*a*p+h^2) := by
  have h1 (x y : ℝ) : (x+y)^2 ≤ 2*(x^2+y^2) := by nlinarith only [sq_nonneg (x-y)]
  unfold radius
  rw [add_assoc (|q|+p)]
  have hh := h1 (|q|+p) (√(16*a*p)+h)
  have ht := h1 (√(16*a*p)) h
  rw [sq_sqrt (by positivity)] at ht
  have hu := h1 |q| p
  rw [sq_abs] at hu
  linarith only [hh,hu,ht,mul_le_mul_of_nonneg_right hpa hp]

include hs hw ha in
theorem deviation_square :
    deviation d w a ^ 2 ≤ 100 * loss (2*a) (unitScale d) (√d) w := by
  obtain ⟨hq,hp,hp'⟩ := light_moments hw ha
  have hpa := (radius_bounds hs.pos hs.small hq hp hp' hs.bound).1
  unfold deviation loss
  linarith only [radius_square hs.pos hp hpa (cubic (√d) w) (unitScale d),
    mul_nonneg hs.pos.le hp,mul_nonneg hs.pos.le (abs_nonneg (cubic (√d) w)),
    sq_nonneg (cubic (√d) w),sq_nonneg (unitScale d)]
end EllipsoidFitting.CriticalCLT.Spectral.Transport
