import roadmap.ellipsoid_clt_level_free_probe

/-!
# Uncapped bulk correction

The additional directional error is quadratic in the trace words.
In the central range the lower bound on the width still makes this
error smaller than the original logarithmic tolerance.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Real Set Filter
open scoped RealInnerProductSpace Matrix.Norms.L2Operator Topology
namespace EllipsoidFitting.CriticalCLT.Level.Free
open TighterWindow Spectral GOE GOE.Mixed
open PilotWidth (inverseWidth probeRadius cutoffTime)
open PilotWidth.Shift (D)
open private Offset.large_log Offset.log_eventually from roadmap.ellipsoid_clt_offset_pilot
open private Offset.large_sqrt from roadmap.ellipsoid_clt_offset_net
open private GOE.Mixed.tail_rate from roadmap.ellipsoid_clt_mixed_projection
open private Level.actual_gap from roadmap.ellipsoid_clt_level_middle
variable {d m j : ℕ} {a r : ℝ} {v : Fin m → Fin d → ℝ} {K C : SectionCone (MatE d)}
  {g : MatE d}

set_option maxRecDepth 16384 in
private theorem scalar_cost {L x e : ℝ} (hL : 10^20 ≤ L) (hx : L^800 ≤ x)
    (he : 0 ≤ e) (heb : e ≤ 2*L^136/x) :
    1000*(20*e+x*e^2) ≤ (L^500)⁻¹ := by
  have hl : 1 ≤ L := by linarith
  have hl' : 0 < L := by linarith
  have hx' : 0 < x := lt_of_lt_of_le (by positivity) hx
  apply le_trans (b:=1000*(20*(2*L^136/x)+x*(2*L^136/x)^2))
  · gcongr
  field_simp
  have h1 := pow_le_pow_right₀ hl (show 636 ≤ 772 by decide)
  have h2 := pow_le_pow_right₀ hl (show 773 ≤ 800 by decide)
  linarith only [hx,h1,h2,show 0 ≤ L^772 by positivity,mul_le_mul_of_nonneg_right hL (show 0 ≤ L^772 by positivity)]

private theorem width (h : Widths C K (D d j)) (hj : Middle d j) :
    (d:ℝ)/(2*log d^100) ≤ √K.dimension := by
  have hd := h.reg.pos
  have hl := h.reg.log0
  have h₁ : 0 ≤ (d:ℝ)^2/log d^200 := by positivity
  apply Real.le_sqrt_of_sq_le
  rw [div_pow,mul_pow,← pow_mul,mul_comm ((2:ℝ)^2),← div_div]
  have he := h.between.1
  unfold D haarCenter at he
  linarith only [he,hj.2,h₁,hd]

private theorem middle_cost (h : Widths C K (D d j)) (hj : Middle d j)
    (hL : log (d:ℝ)^800 ≤ √d) :
    let e := log d^36 * inverseWidth K
    1000*(20*e+√d*e^2) ≤ (log d^500)⁻¹ := by
  intro e
  have hd := h.reg.pos
  have hl := h.reg.log0
  have hK := h.dpos
  refine scalar_cost h.reg.large hL (by unfold e inverseWidth;positivity) ?_
  unfold e inverseWidth
  rw [Real.sqrt_div hd.le]
  field_simp
  have hh := width h hj
  rw [div_le_iff₀ (by positivity)] at hh
  rw [sq_sqrt hd.le]
  linarith only [hh]

private theorem radius_cost (h : Widths C K (D d j)) (hj : Middle d j)
    (hL : log (d:ℝ)^700 ≤ d)
    (hc : |‖C.proj g‖-√C.dimension| ≤ log d+10)
    (hk : |‖K.proj g‖-√K.dimension| ≤ log d+10)
    (hr : |probeRadius C g-first d j/2| ≤ (log d^500)⁻¹) :
    |probeRadius K g-first d j/2| ≤ 2*(log d^500)⁻¹ := by
  have hd := h.reg.pos
  have hl := h.reg.log0
  have hK := h.dpos
  have hw : √K.dimension - √C.dimension ≤ 2*log d^170 := by
    refine h.deviation.trans ((div_le_div_of_nonneg_left (by positivity) (by positivity)
      (width h hj)).trans_eq ?_)
    field_simp
  have he : 2*(log d+10)+2*log d^170 ≤ (log d^500)⁻¹*(d:ℝ) := by
    rw [inv_mul_eq_div,le_div_iff₀ (by positivity)]
    have h1 : 2*(log d+10)+2*log d^170 ≤ log d^171 := by
      linarith only [mul_le_mul_of_nonneg_right h.reg.large (show 0 ≤ log d^170 by positivity),
        h.reg.large,le_self_pow₀ h.reg.log1 (show (170:ℕ) ≠ 0 by decide)]
    refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans ?_
    rw [← pow_add]
    exact (pow_le_pow_right₀ h.reg.log1 (by decide)).trans hL
  refine (abs_sub_le _ (probeRadius C g) _).trans ?_
  rw [two_mul]
  refine add_le_add ?_ hr
  rw [probeRadius,probeRadius,← sub_div,abs_div,abs_of_pos hd,div_le_iff₀ hd]
  exact le_trans (abs_le.mpr (by
    constructor <;> linarith only [hw,sqrt_le_sqrt h.order,(abs_le.mp hc).1,(abs_le.mp hc).2,
      (abs_le.mp hk).1,(abs_le.mp hk).2,show 0 ≤ log d^170 by positivity])) he

private theorem radius_close {L r a : ℝ} (hl : 20 ≤ L) (ha : |a| ≤ 1)
    (hr : |r-a/2| ≤ 2*(L^500)⁻¹) : Close L 1 a (2*r) := by
  have hp : 1 ≤ L := by linarith
  have hu : |r-a/2| ≤ 2 := hr.trans (mul_le_of_le_one_right (by norm_num)
    (inv_le_one_of_one_le₀ (one_le_pow₀ hp)))
  have he : |a-2*r| = 2*|r-a/2| := by
    rw [show a-2*r = -(2*(r-a/2)) by ring,abs_neg,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  refine ⟨hl,by rw [Complex.norm_real,Real.norm_eq_abs,pow_one];linarith,?_,?_⟩
  · rw [← Complex.ofReal_ofNat,← Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs,pow_one]
    linarith only [ha,hl,hu,he,abs_sub_abs_le_abs_sub (2*r) a,abs_sub_comm a (2*r)]
  · rw [← Complex.ofReal_ofNat,← Complex.ofReal_mul,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs,pow_one,he]
    linarith only [hr,mul_le_mul_of_nonneg_right hl (show 0 ≤ (L^500)⁻¹ by positivity),
      show 0 ≤ (L^500)⁻¹ by positivity]

private theorem measured_close {x y u : ℂ} {L : ℝ} (hl : 20 ≤ L)
    (he : ‖x-y‖ ≤ 2*(L^500)⁻¹) (h : Close L 12 y u) : Close L 13 x u := by
  have hp : 1 ≤ L := by linarith
  have hu : (L^500)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hp)
  have hx : Close L 1 (x-y) 0 := by
    refine ⟨hl,by rw [pow_one];linarith,by rw [pow_one,norm_zero];linarith,?_⟩
    rw [sub_zero,pow_one]
    exact he.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  simpa using hx.add h

set_option maxRecDepth 16384 in
private theorem transfer (h : Widths (cone a v j) K (D d j)) (hj : Middle d j)
    (hd : 0 < d) (hL : log (d:ℝ)^800 ≤ √d)
    (hc : |‖(cone a v j).proj g‖-√(cone a v j).dimension| ≤ log d+10)
    (hk : |‖K.proj g‖-√K.dimension| ≤ log d+10) (hg : g ∈ Good d)
    (hr : |probeRadius K g-first d j/2| ≤ 2*(log d^500)⁻¹)
    (hm : ∀ i ≤ 10, |value (shape i) (normalized g) (scaled (unitProj (cone a v j) g)) -
      reference (first d j) (-second d j) i| < (log (d:ℝ)^500)⁻¹)
    (n : ℕ) (hn : n ≤ 10) :
    Close (log d) 13 (measured (normalized g) (scaled (unitProj K g)) n)
      (ideal base (2*probeRadius K g) n) := by
  have hl : 20 ≤ log d := by linarith only [h.reg.large]
  obtain ⟨ha,_,hab,_⟩ := coefficients hd h.reg.log0 hj
  have ha' : |first d j| ≤ 1 := by rw [abs_of_nonneg ha.1];exact ha.2
  refine measured_close hl ?_ (ideal_close base_norm (radius_close hl ha' hr) hn)
  rw [measured,← ideal_reference hab hn,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  rw [two_mul]
  refine (abs_sub_le _ (value (shape n) (normalized g) (scaled (unitProj (cone a v j) g))) _).trans
    (add_le_add ?_ (hm n hn).le)
  obtain ⟨hy,hb⟩ := h.probe_comparison hd hc hk
  have hu := middle_cost h hj hL
  have he : 0 ≤ log d^36*inverseWidth K := by unfold inverseWidth;positivity
  have hs := hu.trans (inv_le_one_of_one_le₀ (one_le_pow₀ h.reg.log1))
  exact (middle_difference hd (normalized_norm hg) hy hb he (by linarith only [hs]) hn).trans hu

set_option maxRecDepth 16384 in
/-- The capped rare set works for the free cone in the bulk.
Paper: Removing the operator cap, bulk drift comparison after (U11). -/
theorem middle_polynomial (a : ℝ) :
    ∀ᶠ d : ℕ in atTop, ∀ {m j : ℕ}, Middle d j →
      ∀ v : Fin m → Fin d → ℝ, history a v ∉ rare d m j → Band a v j →
      (d:ℝ)*log d^900 ≤ D d j → TypicalGap a (free a v j) (1/log d^3) := by
  filter_upwards [Offset.large_log (|a|+4),GOE.Mixed.tail_rate,scale_control,
    Offset.large_log (10^20),Offset.log_eventually 700,Offset.large_sqrt 800,
    eventually_ge_atTop 100] with d ha ht hs hl hL hL' hd
  intro m j hj v hv hb hr
  have hd' : 0 < d := by omega
  have hD : 4 < (d:ℝ) := by exact_mod_cast (by omega : 4 < d)
  have ha' : a < d := by linarith only [ha,le_abs_self a,log_le_self (show 0 ≤ (d:ℝ) by positivity)]
  have h := widths hD ha' hl hr hb
  obtain ⟨E,hE,he,hg⟩ := event (cone a v j) hd hl ht (failure_meas j (history a v)) MeasurableSet.empty
    (le_of_not_ge hv) (by rw [measureReal_empty];positivity)
  refine ⟨E,hE,he,?_⟩
  intro g hx hn hp _ t ht u hu
  obtain ⟨hf,_,hg',hc⟩ := hg g hx
  obtain ⟨h1,h2,h3,h4⟩ := hs hj (history a v) hb.1 g hc
  have hm := projection_words (j:=j) (v:=history a v) (g:=g) hf h2 h1
  have hr' := radius_cost h hj hL hc hn h3
  have h5 : cutoffTime (free a v j) ≤ cutoffTime (cone a v j) := by
    have := h.reg.dpos
    have := h.reg.log0
    unfold cutoffTime
    gcongr
    exact h.order
  exact Level.actual_gap (by linarith only [ha]) hd' (by linarith only [hl]) hu ht.1.le
    (h4 t ⟨ht.1,ht.2.trans h5⟩).1 (h.time hn ht) (transfer h hj hd' hL' hc hn hg' hr' hm)
    (ordinary_close hd' (by linarith only [hl])
      ((pow_le_pow_right₀ h.reg.log1 (by decide)).trans hL) hp)

end EllipsoidFitting.CriticalCLT.Level.Free
