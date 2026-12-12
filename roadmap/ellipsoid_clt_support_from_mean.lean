import roadmap.ellipsoid_clt_support_concentration
import roadmap.ellipsoid_clt_support_refresh
import roadmap.ellipsoid_clt_support_fine

/-!
# From a mean at a fixed light direction to the uniform support gain

The test set consists of unit pilot directions translated by the reference.
The pilot is frozen before simultaneous concentration on the two meshes.
-/
noncomputable section
open Real Finset MeasureTheory Matrix Filter
open scoped Topology
namespace EllipsoidFitting.CriticalCLT.Spectral
open SupportAlignment TighterWindow BlockSampling
open private SupportAlignment.heavy_bound from roadmap.ellipsoid_clt_response
open private Separator.block_card from roadmap.ellipsoid_clt_separator_budget
variable {m d : ℕ} {ε K C a : ℝ}

private lemma scalar_error {L r D p f H : ℝ} (hd : 0 < D) (hr : 0 < r) (he : r = L*D)
    (hl : 2 ≤ L) (hp : 2 ≤ p) (hlg : 8 ≤ log L)
    (hl' : L ≤ p^1000) (hu : L^3 ≤ √D) (hf : 1/4 ≤ f)
    (hw : H/√r ≤ 1/(L*log L*√(log L)))
    (hε : 0 < ε) (hx : 384/ε ≤ p) (hy : 384/ε ≤ log L) (hz : 384/ε ≤ L) :
    H + √r / p^1500 + 1 < ε * (D/r) / 24 * (f*√r) := by
  have hL : 0 < L := by linarith
  have hP : 0 < p := by linarith
  have hlog : 0 < log L := by linarith
  have he' : D/r = 1/L := by rw [he]; field_simp
  have ha : H ≤ ε / 384 * (√r / L) := by
    have hg : 1 ≤ √(log L) := Real.one_le_sqrt.mpr (by linarith)
    have hc : 384 ≤ ε * (log L * √(log L)) :=
      ((div_le_iff₀ hε).mp hy).trans (by
        rw [mul_comm (log L) ε]
        exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hlog.le hg) hε.le)
    apply ((div_le_iff₀ (by positivity)).mp hw).trans
    field_simp
    linarith
  have hb : √r / p^1500 ≤ ε / 384 * (√r / L) := by
    have h1 : 384 * L ≤ p^1500 * ε := by
      have h2 := pow_le_pow_right₀ (by linarith : 1 ≤ p) (by decide : 1001 ≤ 1500)
      have h3 : L*p ≤ p^1500 := (mul_le_mul_of_nonneg_right hl' hP.le).trans
        (by rwa [← pow_succ])
      linarith only [mul_le_mul_of_nonneg_left ((div_le_iff₀ hε).mp hx) hL.le,
        mul_le_mul_of_nonneg_right h3 hε.le]
    field_simp
    linarith
  have hc : 1 ≤ ε / 384 * (√r / L) := by
    have h1 : L^2 ≤ √r := by
      have h2 := pow_le_pow_right₀ (by linarith : 1 ≤ L) (by decide : 2 ≤ 3)
      exact (h2.trans hu).trans (sqrt_le_sqrt (by nlinarith))
    field_simp
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp hz) hL.le,
      mul_le_mul_of_nonneg_left h1 hε.le]
  rw [he']
  have hf' := mul_le_mul_of_nonneg_left hf (show 0 ≤ ε * (√r / L) by positivity)
  generalize √r / p^1500 = y at hb ⊢
  have hlast : ε * (1/L) / 24 * (f*√r) = ε * (√r/L) * f / 24 := by ring
  rw [hlast]
  linarith only [ha,hb,hc,hf',show 0 < ε * (√r / L) by positivity]

private lemma threshold {r D f h H e c A B : ℝ}
    (hr : 0 < r) (hd : 0 ≤ D)
    (hx : H + √r / e + 1 < ε*h/24*(f*√r))
    (hy : f * √D * c ≤ A)
    (hz : A-H-√r/e ≤ B + 1) :
    (√(D/r) * c - ε*h/24) * (f*√r) < B := by
  rw [sqrt_div hd,sub_mul]
  have he : (√D/√r*c)*(f*√r) = f*√D*c := by field_simp
  rw [he]
  linarith

structure SupportScales (d : ℕ) (C a ε : ℝ) : Prop extends Scales d C a ε where
  d4 : 4 ≤ d
  p : 64 ≤ log d
  log_large : 384/ε ≤ log (ratio d)
  p_large : 384/ε ≤ log d
  L_large : 384/ε ≤ ratio d
  small_h : unitScale d ≤ 1/24
  radial : 4 * log d / √d ≤ 1

theorem support_scales (C : ℝ) (ha : 0 < a) (hε : 0 < ε) :
    ∀ᶠ d in atTop, SupportScales d C a ε := by
  have hp := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hu : Tendsto unitScale atTop (𝓝 0) := by
    unfold unitScale
    simpa [Function.comp_def,Pi.inv_def,ratio] using block_ratio.inv_tendsto_atTop
  have hr := (Separator.log_pow_div_sqrt 1).eventually_le_const (by norm_num : (0:ℝ)<1/4)
  filter_upwards [scales (C:=C) ha hε,eventually_ge_atTop 4,hp.eventually_ge_atTop 64,
    (Real.tendsto_log_atTop.comp block_ratio).eventually_ge_atTop (384/ε),
    hp.eventually_ge_atTop (384/ε),block_ratio.eventually_ge_atTop (384/ε),
    hu.eventually_le_const (by norm_num : (0:ℝ)<1/24),hr] with d hs hd hp hx hy hz hu hr
  refine ⟨hs,hd,hp,hx,hy,hz,hu,?_⟩
  rw [pow_one] at hr
  rw [mul_div_assoc]
  linarith

private lemma ratio_upper (hd : 0 < d) : ratio d ≤ log d ^ 1000 := by
  unfold ratio
  rw [div_le_iff₀ (by positivity),mul_comm]
  exact Nat.floor_le (by positivity)

private lemma scale_flat (v : Cloud m d) (h : SupportScales d C a ε)
    (hv : v ∉ wide d m) (hdim : 0 < pilotDimension v) :
    ∀ u ∈ directions v, ‖u‖ ≤ 1 := by
  intro u hu
  apply (directions_diameter hdim (not_not.mp hv) u hu).trans
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [h.p]))

private theorem gain_of_strict {x : Fin m → ℝ} {v : Cloud m d} (hr : 0 < lastBlockSize d)
    (hl : 1/4 ≤ lightLength d a x)
    (h : (√(pilotDimension v / lastBlockSize d) *
      (1-K*loss (2*a) (unitScale d) (√d) (lightDirection d a x)) - ε*unitScale d/24) *
        (lightLength d a x * √(lastBlockSize d)) <
      support (directions v) (sampleMatrix (-x) (1-4/(d:ℝ)) v)) :
    Gain v x ε K a := by
  have hp : 0 < pairingScale d a x :=
    mul_pos (by linarith : 0 < lightLength d a x) (by positivity)
  rcases (lt_support_iff _ _ _).mp h with h0|⟨X,hX,_,hh⟩
  · refine ⟨reference v,reference_mem v,(le_div_iff₀ hp).mpr ?_⟩
    rw [sub_self]; exact h0.le
  · refine ⟨X,hX,(le_div_iff₀ hp).mpr ?_⟩
    rw [response_eq,response_eq]; exact hh.le

set_option maxRecDepth 16384 in
private lemma scale_error (h : SupportScales d C a ε) (hε : 0 < ε)
    {f H : ℝ} (hl : 1/4 ≤ f)
    (hcc : H / √(lastBlockSize d) ≤ 1/(ratio d * log (ratio d) * √(log (ratio d)))) :
    H + √(lastBlockSize d) / log d ^ 1500 + 1 <
      ε * unitScale d / 24 * (f*√(lastBlockSize d)) := by
  have hd : 0 < (d:ℝ) := by exact_mod_cast h.dim
  have hr : 0 < (lastBlockSize d:ℝ) := by exact_mod_cast h.count
  have hrf : (lastBlockSize d : ℝ) = ratio d * (d:ℝ) :=
    (div_mul_cancel₀ (lastBlockSize d : ℝ) hd.ne').symm
  refine scalar_error (L:=ratio d) hd hr hrf h.large ?_ h.logs ?_ h.small hl hcc hε
    h.p_large h.log_large h.L_large
  · exact le_trans (by norm_num : (2:ℝ) ≤ 64) h.p
  · exact ratio_upper h.dim

set_option maxRecDepth 16384 in
theorem gain_of_mean (ha : 0 < a) (ha' : 8*a ≤ 1) (hε : 0 < ε) (hk : 0 ≤ K)
    (h : SupportScales d C a ε) (hm : m ≤ d^2) (hr : lastBlockSize d ≤ m)
    {v : Cloud m d} (hv : v ∈ pilotSurplus d m ε) (hdia : v ∉ wide d m)
    (hi : v ∉ irregular d m) (hu : v ∉ uniformBad d m ε)
    (hmean : MeanBound (directions v) (pilotDimension v) K a (unitScale d) (block d m))
    {x : Fin m → ℝ} (hx : RegularWeight d C a x) :
    Gain v x ε (12+128*K) a := by
  have hd : 0 < (d:ℝ) := by exact_mod_cast h.dim
  have hpos : (0:ℝ) < lastBlockSize d := by exact_mod_cast h.count
  have hdim : 0 < pilotDimension v :=
    lt_of_lt_of_le (by positivity : 0 < (lastBlockSize d:ℝ) + ε*d) hv
  have hS := scale_flat v h hdia hdim
  have hcard := Separator.block_card h.count hr
  obtain ⟨hx0,hx1,_,hx3⟩ := hx
  have hxs (i) (hi : i ∉ block d m) : x i = 0 := hx0 i (by simpa [block] using hi)
  have hh : heavy (a/√d) x / √(lastBlockSize d) ≤
      1/(ratio d * log (ratio d) * √(log (ratio d))) := hx3
  have hl : 1/4 ≤ lightLength d a x := by
    apply light_length (s := block d m) hxs (by rw [hcard];exact h.count)
    · rw [hcard]; exact hx1.1
    · rw [hcard]; exact hh.trans (SupportAlignment.heavy_bound h.large h.logs)
  obtain ⟨w,z,b,hb⟩ := rounding (le_trans (by decide) h.d4) h.count hcard hm ha ha' hxs hx1.2
  have hun : UniformGain (directions v) (block d m) (fine d) (d^10) (labels d) v :=
    of_not_not fun hu' => hu ⟨hv,hu'⟩
  have hg := hun w hb.light_grid z hb.large_grid hb.disjoint hb.flat b hb.label
  rw [hcard] at hg
  have hg' := hg.trans (support_fine h.d4 hm hS (zero_directions v) hi hb.close)
  have hx' := hb.mean hmean hS (zero_directions v) hk h.dim ha ha' h.small_h hl
  have hcc : (∑ i, |z i|) / √(lastBlockSize d) ≤
      1/(ratio d * log (ratio d) * √(log (ratio d))) :=
    (div_le_div_of_nonneg_right hb.cost (sqrt_nonneg _)).trans hh
  have hcost := scale_error h hε hl hcc
  exact gain_of_strict h.count hl (threshold hpos hdim.le hcost hx' hg')

/-- The remaining mean comparison only tests deterministic light coefficients
after freezing a pilot. No regular weights or realized last rows enter it. -/
def MeanEstimate (n : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ᶠ a in 𝓝[>] (0:ℝ),
    Tendsto (fun d => (pilotLawMeasure d (n d)).real
      {v | v ∈ pilotSurplus d (n d) ε ∧
        ¬ MeanBound (directions v) (pilotDimension v) K a (unitScale d) (block d (n d))})
      atTop (𝓝 0)

private theorem irregular_rate {n : ℕ → ℕ} {α : ℝ} (hn : CriticalScale n α) :
    Tendsto (fun d => (pilotLawMeasure d (n d)).real (irregular d (n d))) atTop (𝓝 0) := by
  have ht := (tendsto_const_nhds (x:=(2:ℝ))).div_atTop
    ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ ht
  filter_upwards [support_scales 1 zero_lt_one zero_lt_one,n_le_sq hn] with d hs hm
  exact irregular_budget hs.dim hs.p hs.radial hm

theorem gainEstimate_of_mean {n : ℕ → ℕ} {α : ℝ} (hn : CriticalScale n α)
    (hu : UniformGainEstimate) (he : MeanEstimate n) : SupportGainEstimate n := by
  intro ε hε C _
  obtain ⟨K,hK,hmean⟩ := he ε hε
  refine ⟨12+128*K,by positivity,?_⟩
  have hs : ∀ᶠ a in 𝓝[>] (0:ℝ), 8*a ≤ 1 :=
    eventually_nhdsWithin_of_eventually_nhds
      ((continuous_const.mul continuous_id').tendsto 0 |>.eventually_le_const (by norm_num))
  filter_upwards [hmean,hs,eventually_mem_nhdsWithin] with a he ha' ha
  change 0 < a at ha
  have hl := ((wide_rate hn).add (irregular_rate hn)).add ((uniform_rate hn hu hε).add he)
  simp only [zero_add] at hl
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) _ hl
  filter_upwards [support_scales C ha hε,n_le_sq hn,hn.eventually_lastBlockSize_le] with d hs hm hr
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
    (add_le_add (measureReal_union_le _ _) (measureReal_union_le _ _)))
  rintro v ⟨hv,x,hx,hg⟩
  by_contra h
  exact hg (gain_of_mean ha ha' hε hK.le hs hm hr hv (fun h' => h (.inl (.inl h')))
    (fun h' => h (.inl (.inr h'))) (fun h' => h (.inr (.inl h')))
    (of_not_not fun h' => h (.inr (.inr ⟨hv,h'⟩))) hx)

theorem gain_of_fixed_weights {n : ℕ → ℕ} {α : ℝ} (hn : CriticalScale n α) (he : MeanEstimate n) :
    SupportGainEstimate n := gainEstimate_of_mean hn uniformGainEstimate he

end EllipsoidFitting.CriticalCLT.Spectral
