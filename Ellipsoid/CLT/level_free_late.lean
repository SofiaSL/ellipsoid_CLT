import Ellipsoid.CLT.level_free_probe

/-! # Uncapped late correction -/

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Real Set Filter
open scoped RealInnerProductSpace Matrix.Norms.L2Operator Topology
namespace EllipsoidFitting.CriticalCLT.Level.Free
open TighterWindow Spectral GOE GOE.Mixed PilotWidth.Late
open PilotWidth (inverseWidth)
open PilotWidth.Shift (D)
open private Offset.large_log Offset.log_eventually from Ellipsoid.CLT.offset_pilot
open private GOE.Mixed.tail_rate from Ellipsoid.CLT.mixed_projection
variable {d m j : ℕ} {a r : ℝ} {v : Fin m → Fin d → ℝ} {K C : SectionCone (MatE d)}
  {g : MatE d}

private theorem small_error (h : Widths C K r) :
    log d^36*inverseWidth K ≤ (log d^100)⁻¹ := by
  have hl := h.reg.log0
  have hd := h.reg.pos
  have hδ := h.dpos
  have he : inverseWidth K ≤ (log d^136)⁻¹ := by
    rw [← sq_le_sq₀ (by unfold inverseWidth;positivity) (by positivity),
      inverseWidth,sq_sqrt (by positivity),inv_pow,← pow_mul]
    field_simp
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.reg.log1
      (show 272 ≤ 890 by decide)) hd.le).trans h.high
  apply (mul_le_mul_of_nonneg_left he (by positivity)).trans
  field_simp
  rfl

private theorem large_cost (h : Widths C K r) (hr : √K.dimension/d ≤ (log d^80)⁻¹) :
    let e := log d^36*inverseWidth K
    10+(20*e+√d*e^2) ≤ (log d^23)⁻¹/(√K.dimension/d) := by
  intro e
  have hl := h.reg.log0
  have hd := h.reg.pos
  have hδ := h.dpos
  have h1 := h.reg.log1
  have he : e ≤ (log d^100)⁻¹ := small_error h
  have he' : e ≤ 1 := he.trans (inv_le_one_of_one_le₀ (one_le_pow₀ h1))
  have hx : √d*e*(√K.dimension/d) = log d^36 := by
    unfold e inverseWidth
    rw [sqrt_div hd.le]
    field_simp
    exact sq_sqrt hd.le
  rw [le_div_iff₀ (by positivity),show (10+(20*e+√d*e^2))*(√K.dimension/d) =
    (10+20*e)*(√K.dimension/d)+log d^36*e by rw [← hx];ring]
  refine (add_le_add (mul_le_mul (by linarith only [he'] : 10+20*e ≤ 30) hr
    (by positivity) (by norm_num)) (mul_le_mul_of_nonneg_left he (by positivity))).trans ?_
  field_simp
  linarith only [pow_le_pow_right₀ h1 (show 17 ≤ 57 by decide),
    le_self_pow₀ h1 (show (57:ℕ) ≠ 0 by decide),h.reg.large,one_le_pow₀ h1 (n:=16),
    mul_le_mul_of_nonneg_right h.reg.large (show 0 ≤ log d^16 by positivity)]

private theorem low_cost (h : Widths C K r) :
    1000*(log d^36*inverseWidth K)+(log d^50)⁻¹ ≤ (log d^49)⁻¹ := by
  have hl := h.reg.log0
  apply (add_le_add (mul_le_mul_of_nonneg_left (small_error h) (by norm_num : (0:ℝ) ≤ 1000)) le_rfl).trans
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h.reg.large (show 0 ≤ log d^50 by positivity),
    one_le_pow₀ (n:=50) h.reg.log1]

private theorem late_control (h : Widths (cone a v j) K r) (hd : 0 < d)
    (hr : √K.dimension/d ≤ (log d^80)⁻¹)
    (hc : |‖(cone a v j).proj g‖-√(cone a v j).dimension| ≤ log d+10)
    (hk : |‖K.proj g‖-√K.dimension| ≤ log d+10) (hg : g ∈ Good d)
    (hf : g ∉ PilotWidth.Late.failure j (history a v))
    (hm : ∀ b, g ∉ miss K b) (hp : PurePowers g) :
    Control (measured (normalized g) (scaled (unitProj K g))) (ordinary (normalized g))
      (√K.dimension/d) (log d) := by
  have hK := h.dpos
  have hl := h.reg.log0
  have hx := normalized_norm hg
  obtain ⟨hy,hb⟩ := h.probe_comparison hd hc hk
  obtain ⟨h5,h8⟩ := high_bounds hd hx hy hb (large_cost h hr)
  have hs := from_scores hd K g hm
  refine control h.reg.large (by positivity) (hr.trans (inv_anti₀ (by positivity)
    (pow_le_pow_right₀ h.reg.log1 (by decide)))) ?_ ?_ ?_
    (ordinary_late hd h.reg.large h.wide.width hp) hs.1 hs.2
  · intro n hn hn5 hn6 hn8
    have hi : Low n := ⟨hn5,hn6,hn8⟩
    rw [measured,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    have hc' := unitProj_norm (cone a v j) g
      (by rw [SectionCone.energy_eq];exact (pow_pos (h.capped_pos hc) 2).ne')
    have hv := outside hf ((mem_prefixCone (history a v) j _).mp (unitProj_mem _ g)) hc' n hn
    exact (abs_sub_le _ _ _).trans ((add_le_add
      (low_difference hd hx hy (by unfold inverseWidth;positivity) hn hi) hv).trans (low_cost h))
  · rw [measured,Complex.norm_real,Real.norm_eq_abs,mul_comm]
    have h5' := (le_div_iff₀ (by positivity)).mp h5
    exact h5'.trans (by linarith [show 0 ≤ (log d^23)⁻¹ by positivity])
  rw [measured,Complex.norm_real,Real.norm_eq_abs,mul_comm]
  rw [← mul_div_assoc] at h8
  exact (le_div_iff₀ (by positivity)).mp h8

/-- The uncapped section supplies the same scaled moments by comparison
with a nearby capped direction. Paper: Removing the cap with the same estimates. -/
theorem late_scalar (a : ℝ) :
    ∀ᶠ d : ℕ in atTop, ∀ {m j : ℕ}, start d ≤ j →
      ∀ v : Fin m → Fin d → ℝ, history a v ∉ PilotWidth.Late.rare d m j → Band a v j →
      (d:ℝ)*log d^900 ≤ D d j →
      let K := free a v j
      MixedBound K (log d^23)⁻¹ → TypicalWindow a K ((d:ℝ)^2/(log d^18*K.dimension)) := by
  filter_upwards [Offset.large_log (|a|+4),GOE.Mixed.tail_rate,miss_prob,Offset.large_log (10^20),
    Offset.log_eventually 240,eventually_ge_atTop 1000000] with d ha ht hm hl hL hd
  intro m j hj v hv hb hr K hmixed
  have hd' : 0 < d := by omega
  have hD : 4 < (d:ℝ) := by exact_mod_cast (by omega : 4 < d)
  have ha' : a < d := by linarith only [ha,le_abs_self a,log_le_self (show 0 ≤ (d:ℝ) by positivity)]
  have h := widths hD ha' hl hr hb
  have hu := PilotWidth.Radial.dim_upper (K:=K) hd' (fun x hx => ((mem_free_inner a v j x).mp hx).1)
  have he := hm K hu h.wide.width hmixed
  have hb' : (stdGaussian (MatE d)).real (miss K false ∪ miss K true) ≤ 20/(d:ℝ)^40 :=
    (measureReal_union_le _ _).trans ((add_le_add (he false) (he true)).trans_eq (by ring))
  obtain ⟨E,hE,hp,hg⟩ := event (cone a v j) (by omega) hl ht (PilotWidth.Late.failure_meas j (history a v))
    ((miss_meas _ _).union (miss_meas _ _)) (le_of_not_ge hv) hb'
  refine ⟨E,hE,hp,?_⟩
  intro g hx hn hp _ hdata
  obtain ⟨hf,hb,hh,hc⟩ := hg g hx
  have hu' := width_upper h.reg.pos hl hL h.dpos.le hj (abs_le.mp h.change).2
  have hb'' : ∀ b, g ∉ miss K b := by
    rintro (_|_) hh'
    · exact hb (.inl hh')
    · exact hb (.inr hh')
  exact window_of_control ha hd hdata hu' (late_control h hd' hu' hc hn hh hf hb'' hp)

end EllipsoidFitting.CriticalCLT.Level.Free
