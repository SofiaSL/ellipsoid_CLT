import Ellipsoid.CLT.level_probe_average
import Ellipsoid.CLT.late_rescale
import Ellipsoid.CLT.level_middle

/-! # The late correction from the signed scalar test -/

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Real Set Filter
open scoped RealInnerProductSpace Topology
namespace EllipsoidFitting.CriticalCLT.Level
open TighterWindow Spectral GOE GOE.Mixed PilotWidth.Late
open PilotWidth (offset band cutoffTime probeRadius)
open private Offset.large_log Offset.log_eventually from Ellipsoid.CLT.offset_pilot
open private GOE.Mixed.tail_rate from Ellipsoid.CLT.mixed_projection
variable {d m j : ℕ} {a L r : ℝ} {K : SectionCone (MatE d)} {g : MatE d}

private lemma late_allowance {D B : ℝ} (hd : 1 ≤ D) (hl : 1 ≤ L) (hb : 1 ≤ B) :
    1/D^4 + B/D ≤ Real.exp 2 * (B/D) * (2*L) := by
  have hp : 0 < D := by linarith
  have hm : 1/D^4 ≤ B/D := by
    exact (one_div_le_one_div_of_le hp (le_self_pow₀ hd (by decide))).trans
      (div_le_div_of_nonneg_right hb hp.le)
  have he : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  rw [mul_right_comm]
  exact (show 1/D^4 + B/D ≤ 2*(B/D) by linarith).trans
    (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity))

private lemma probe_bounds (h : ContourData K g) :
    let r := √K.dimension/d
    r/2 ≤ probeRadius K g ∧ probeRadius K g ≤ 2*r := by
  intro r
  obtain ⟨hδ,_,_,_,hl,hu⟩ := h.parameters
  have hd : 0 < d := by have := h.dpos; omega
  have hr : 0 < r := by unfold r; positivity
  have hL : 0 < log d := by linarith [h.large]
  change 3*log d/4 ≤ probeRadius K g * (log d/r) at hl
  change probeRadius K g * (log d/r) ≤ 2*log d at hu
  rw [← mul_div_assoc,le_div_iff₀ hr] at hl
  rw [← mul_div_assoc,div_le_iff₀ hr] at hu
  constructor <;> apply le_of_mul_le_mul_right _ hL <;> linarith

private lemma trace_window (ha : |a|+4 ≤ log d) (hd : 1000000 ≤ d)
    (h : ContourData K g) (hr : √K.dimension/d ≤ (log d^80)⁻¹)
    (ht : ‖traceGap a K g‖ ≤ 1/(log d^18*(√K.dimension/d)^2)) :
    ‖scalarGap a K g‖ ≤ Real.exp 2 * (((d:ℝ)^2/(log d^18*K.dimension))/d) * (2*log d) := by
  let r := √K.dimension/d
  have hδ := h.parameters.1
  have hD : 1 ≤ (d:ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have hL : 1 ≤ log d := by linarith [h.large]
  have hL' : 0 < log d := by linarith
  have hp : 0 < r := by unfold r; positivity
  have hb : 1 ≤ 1/(log d^18*r^2) := by
    rw [le_div_iff₀ (by positivity),one_mul,show log d^18 = (log d^9)^2 by rw [← pow_mul],← mul_pow]
    apply pow_le_one₀ (by positivity)
    rw [mul_comm,← le_div_iff₀ (by positivity),one_div]
    exact hr.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ hL (by decide)))
  have he : (d:ℝ)^2/(log d^18*K.dimension) = 1/(log d^18*r^2) := by
    unfold r
    rw [div_pow,sq_sqrt hδ.le]
    field_simp
  rw [he]
  refine (norm_le_norm_sub_add _ (traceGap a K g/d)).trans
    ((add_le_add (scalarGap_trace hd ha h) ?_).trans (late_allowance hD hL hb))
  rw [norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right ht (by positivity)

/-- A single late-row argument for both choices of section. The geometric
estimates enter only through the scaled moments in `Control`.
Paper: Which traces can matter near the end, equations (8)–(9). -/
theorem window_of_control (ha : |a|+4 ≤ log d) (hd : 1000000 ≤ d)
    (h : ContourData K g) (hr : √K.dimension/d ≤ (log d^80)⁻¹)
    (hc : Control (measured (normalized g) (scaled (unitProj K g))) (ordinary (normalized g))
      (√K.dimension/d) (log d)) :
    ‖scalarGap a K g‖ ≤ Real.exp 2 * (((d:ℝ)^2/(log d^18*K.dimension))/d) * (2*log d) := by
  apply trace_window ha hd h hr
  obtain ⟨hM,hP,h1,h4⟩ := trace_rescale h
  obtain ⟨hlow,hup⟩ := probe_bounds h
  unfold traceGap
  dsimp only
  rw [hM,hP]
  exact hc.scalar_bound hr hlow hup (a := a) (by linarith) h1 h4

private lemma capped_control (hd : 0 < d) (hl : 10^20 ≤ log d)
    (hδ : (d:ℝ)*log d^126 ≤ K.dimension) (hr : √K.dimension/d ≤ (log d^80)⁻¹)
    (hg : ∀ b, g ∉ miss K b)
    (hp : PurePowers g)
    (hw : ∀ i ≤ 10, |value (shape i) (normalized g) (scaled (unitProj K g)) -
      GOE.Mixed.reference 0 (-1) i| ≤ (log (d:ℝ)^50)⁻¹) :
    Control (measured (normalized g) (scaled (unitProj K g))) (ordinary (normalized g))
      (√K.dimension/d) (log d) := by
  let r := √K.dimension/d
  have hL : 1 ≤ log d := by linarith
  have hL' : 0 < log d := by linarith
  have hK : 0 < K.dimension := lt_of_lt_of_le (by positivity) hδ
  have hD : 0 < (d:ℝ) := by positivity
  have hr' : 0 < r := by unfold r;positivity
  have hh := from_scores hd K g hg
  exact control_capped hl hr' (hr.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ hL (by decide)))) hr
    (M:=measured (normalized g) (scaled (unitProj K g))) (P:=ordinary (normalized g))
    (fun n h => by rw [measured,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs];exact hw n h)
    (ordinary_late hd hl hδ hp) hh.1 hh.2

/-- In the last capped rows only the signed scalar trace estimate is needed.
Paper: Which traces can matter near the end, equations (8)–(9). -/
theorem late_scalar (a : ℝ) :
    ∀ᶠ d : ℕ in atTop, ∀ {m j : ℕ}, start d ≤ j →
      ∀ v : Fin m → Fin d → ℝ, history a v ∉ PilotWidth.Late.rare d m j → |offset j (history a v)| ≤ band d →
      let K := cone a v j
      (d:ℝ)*log d^126 ≤ K.dimension → MixedBound K (log d^23)⁻¹ →
      TypicalWindow a K ((d:ℝ)^2/(log d^18*K.dimension)) := by
  filter_upwards [Offset.large_log (|a|+4),GOE.Mixed.tail_rate,miss_prob,Offset.large_log (10^20),Offset.log_eventually 240,
    eventually_ge_atTop 1000000] with d ha ht hm hl hL hd
  intro m j hj v hv ho K hδ hmixed
  have hd' : 0 < d := by omega
  have hu := PilotWidth.Radial.dim_upper (K:=K) hd' (fun x hx => ((mem_prefixCone (history a v) j x).mp hx).1)
  have he := score_set (by omega) hv ht (hm K hu hδ hmixed)
  refine ⟨(PilotWidth.Late.failure j (history a v) ∪ (miss K false ∪ miss K true))ᶜ,
    ((PilotWidth.Late.failure_meas j (history a v)).union ((miss_meas _ _).union (miss_meas _ _))).compl,by
      rw [compl_compl];exact he,?_⟩
  intro g hg _ hp _ h
  have hK : 0 ≤ K.dimension := by have : 0 < log d := by linarith
                                  exact le_trans (by positivity) hδ
  have hr := width_upper (by positivity : 0 < (d:ℝ)) hl hL hK hj
    ((abs_le.mp ho).2.trans (le_mul_of_one_le_left (by unfold band; positivity) (by norm_num)))
  have hb : ∀ b, g ∉ miss K b := by
    rintro (_|_) h
    · exact hg (Or.inr (Or.inl h))
    · exact hg (Or.inr (Or.inr h))
  refine window_of_control ha hd h hr (capped_control hd' hl hδ hr hb hp ?_)
  have hx : ‖K.proj g‖ ≠ 0 := h.parameters.2.2.2.1.ne'
  have hn' : K.energy g ≠ 0 := by rw [K.energy_eq];exact pow_ne_zero _ hx
  exact outside (j:=j) (v:=history a v) (fun h => hg (Or.inl h))
    ((mem_prefixCone (history a v) j _).mp (unitProj_mem K g)) (unitProj_norm _ _ hn')

end EllipsoidFitting.CriticalCLT.Level
