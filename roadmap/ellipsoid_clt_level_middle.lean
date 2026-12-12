import roadmap.ellipsoid_clt_level_forced
import roadmap.ellipsoid_clt_mixed_polynomial

/-!
# Fixed-level bulk correction

The fixed level changes the coefficient of the linear term in the cubic
correction. The same moment estimates apply at the rescaled history,
and the enlarged escape threshold keeps the exceptional probability
uniform over all prefixes.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Real Set Filter
open scoped RealInnerProductSpace Matrix.Norms.L2Operator Topology
namespace EllipsoidFitting.CriticalCLT.Level
open TighterWindow Spectral GOE GOE.Mixed Graph.OriginalEstimatesProof
open RowVariation (line signedPolynomial tau CMat angularR line_norm_sq)
open PilotWidth (offset band cutoffTime probeRadius)
open private Offset.large_log Offset.log_eventually from roadmap.ellipsoid_clt_offset_pilot
open private Offset.large_sqrt from roadmap.ellipsoid_clt_offset_net
open private GOE.Mixed.blocked from roadmap.ellipsoid_clt_mixed_geometry
open private GOE.Mixed.tail_rate from roadmap.ellipsoid_clt_mixed_projection
open private GOE.Mixed.cancel_cubic GOE.Mixed.close_sum from roadmap.ellipsoid_clt_mixed_cancellation
open private GOE.Mixed.line_size from roadmap.ellipsoid_clt_mixed_polynomial
variable {d : ℕ} {a L : ℝ} {K : SectionCone (MatE d)} {g : MatE d}

/-! ## Exclusion for all histories -/

private theorem middle_words (a : ℝ) :
    ∀ᶠ d : ℕ in atTop, ∀ (j m : ℕ), j ≤ m → Middle d j →
      (pilotLawMeasure d m).real (history a ⁻¹' rare d m j) ≤ exp (-((d:ℝ)/50000)) := by
  filter_upwards [Level.forced a,regular_tail 1100,Offset.large_log 1000000,
    Offset.large_sqrt 1400,eventually_gt_atTop (0:ℕ)] with d hf ht hL hLD hd
  intro j m hj hm
  obtain ⟨ha,hb,hab,hal,hbj,hhi⟩ := coefficients hd (by linarith) hm
  refine hf j m hj hm.1 hhi _ _ (exceptional_closed _ _ _) (regular_meas _ _ _ _).compl
    (ht _ _ hab) ?_
  intro g y hg x hx he
  exact GOE.Mixed.blocked hd hL hLD ha hb hab hal hbj (notMem_compl_iff.mp hg) hx he

set_option maxRecDepth 16384 in
theorem middle_simultaneous (a : ℝ) (m : ℕ → ℕ) :
    ∀ᶠ d : ℕ in atTop,
      (pilotLawMeasure d (m d)).real
        {v | ∃ j ≤ m d, Middle d j ∧ history a v ∈ rare d (m d) j} ≤ 1/(d:ℝ)^18 := by
  filter_upwards [GOE.Mixed.tail_rate,middle_words a,Offset.large_log 1,eventually_gt_atTop (0:ℕ)]
    with d ht hf hl hd
  classical
  let s := (Finset.range (d^2)).filter fun j => j ≤ m d ∧ Middle d j
  have hs : (s.card:ℝ) ≤ (d:ℝ)^2 := by
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
  have hu (j : ℕ) (hj : j ∈ s) := hf j (m d) (Finset.mem_filter.mp hj).2.1
    (Finset.mem_filter.mp hj).2.2
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le s (fun j => history a ⁻¹' rare d (m d) j)).trans ((Finset.sum_le_sum hu).trans ?_))
  · rintro v ⟨j,hj,hm,hv⟩
    have hh : (j:ℝ) < (d:ℝ)^2 := by
      have hp : 0 < log d := by linarith
      linarith only [hm.2,show 0 < (d:ℝ)^2/log (d:ℝ)^200 by positivity,
        sq_nonneg (d:ℝ)]
    exact Set.mem_iUnion₂.mpr ⟨j,Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by exact_mod_cast hh),hj,hm⟩,hv⟩
  · rw [Finset.sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hs (by positivity)).trans ht

private theorem late_words (a : ℝ) :
    ∀ᶠ d : ℕ in atTop, ∀ (j m : ℕ), j ≤ m → PilotWidth.Late.start d ≤ j → j < d^2 →
      (pilotLawMeasure d m).real (history a ⁻¹' PilotWidth.Late.rare d m j) ≤ exp (-((d:ℝ)/50000)) := by
  filter_upwards [Level.forced a,regular_tail 120,Offset.large_log 1000000,
    eventually_gt_atTop (0:ℕ)] with d hf ht hL hd
  intro j m hj hm hhi
  refine hf j m hj (PilotWidth.Late.near_end (by positivity : (0:ℝ) < d) hL hm).1
    (by exact_mod_cast hhi.le) _ _ (PilotWidth.Late.closed _) (regular_meas _ 0 1 _).compl
    (ht _ _ (by norm_num)) ?_
  exact fun g y hg x => PilotWidth.Late.blocked hd hL hm (notMem_compl_iff.mp hg)

theorem late_simultaneous (a : ℝ) (m : ℕ → ℕ) :
    ∀ᶠ d : ℕ in atTop,
      (pilotLawMeasure d (m d)).real
        {v | ∃ j ≤ m d, PilotWidth.Late.start d ≤ j ∧ j < d^2 ∧ history a v ∈ PilotWidth.Late.rare d (m d) j} ≤ 1/(d:ℝ)^18 := by
  filter_upwards [GOE.Mixed.tail_rate,late_words a] with d ht hf
  classical
  let s := (Finset.range (d^2)).filter fun j => j ≤ m d ∧ PilotWidth.Late.start d ≤ j
  have hs : (s.card:ℝ) ≤ (d:ℝ)^2 := by
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
  have hu (j : ℕ) (hj : j ∈ s) := hf j (m d) (Finset.mem_filter.mp hj).2.1
    (Finset.mem_filter.mp hj).2.2 (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le s (fun j => history a ⁻¹' PilotWidth.Late.rare d (m d) j)).trans ((Finset.sum_le_sum hu).trans ?_))
  · rintro v ⟨j,hj,hm,hhi,hv⟩
    exact Set.mem_iUnion₂.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hhi,hj,hm⟩,hv⟩
  · rw [Finset.sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hs (by positivity)).trans ht


/-! ## Evaluation of the limiting correction -/

def levelCubic (a : ℝ) (w b z s : ℂ) :=
  w*b*((a:ℂ)*z + 32/15*z^3 - 32/5*z^2*s + 12/5*z*s^2)

private theorem cancel_level (a : ℝ) (w b z t r : ℂ) (hw : w^2=2) :
    let M := ideal (w*b) (2*r)
    let q := blend1 (w*z) (-(w/2*t)) M law
    let u := blend3 (w*z) (-(w/2*t)) M law
    2*w*q + w*u/3 - t^2*q/w + ((a:ℂ)-4)*w*q/2 = levelCubic a w b z (t*r) := by
  intro M q u
  have he : q = 2*z*b := by
    simp only [q,M,blend1,ideal,law,semicircle_first,Complex.ofReal_zero,mul_zero,add_zero]
    linear_combination z*b*hw
  rw [GOE.Mixed.cancel_cubic _ _ _ _ _ hw,he]
  unfold cubic levelCubic
  ring

theorem levelCubic_bound (ha : |a| ≤ L) (hl : 20 ≤ L) {z s : ℂ} (hz : ‖z‖ ≤ L^2) (hs : ‖s‖ ≤ L^2) :
    ‖levelCubic a (√2:ℂ) beta z s‖ ≤ L^20 := by
  have h4 := Close.same (k:=1) (x:=(a:ℂ)) hl (by simpa only [pow_one,Complex.norm_real,Real.norm_eq_abs] using ha)
  have h5 := Close.const (x:=(32:ℂ)/15) hl (by rw [norm_div];norm_num)
  have h6 := Close.const (x:=(32:ℂ)/5) hl (by rw [norm_div];norm_num)
  have h7 := Close.const (x:=(12:ℂ)/5) hl (by rw [norm_div];norm_num)
  have hw := (Close.const hl root_norm).mul (Close.const hl beta_norm)
  have hu := Close.same hl hz
  have ht := Close.same hl hs
  have h1 := (h4.mul hu).add (h5.mul hu.cube)
  have h2 := h1.sub ((h6.mul hu.sq).mul ht)
  have h3 := h2.add ((h7.mul hu).mul ht.sq)
  exact ((hw.mul h3).weaken (j:=20) (by decide)).right

variable {z t r : ℂ}

theorem levelCubic_close (ha : |a| ≤ L) (hl : 20 ≤ L) (ht : ‖t‖ ≤ L^102) {X Y : ℂ}
    (hx : Close L 125 X (blend1 ((√2:ℂ)*z) (-((√2:ℂ)/2*t)) (ideal base (2*r)) law))
    (hy : Close L 345 Y (blend3 ((√2:ℂ)*z) (-((√2:ℂ)/2*t)) (ideal base (2*r)) law)) :
    Close L 350 (2*(√2:ℂ)*X + (√2:ℂ)*Y/3 - t^2*X/(√2:ℂ) + ((a:ℂ)-4)*(√2:ℂ)*X/2) (levelCubic a (√2:ℂ) beta z (t*r)) := by
  have hw := Close.const hl root_norm
  have h2 := Close.const (x:=2) hl (by norm_num)
  have h1 := ((h2.mul hw).mul hx).add ((hw.mul hy).div 3 (by norm_num))
  have h3 := ((Close.same hl ht).sq.mul hx).div (√2:ℂ) root_one
  have h4 := Close.same (k:=1) (x:=(a:ℂ)) hl (by simpa only [pow_one,Complex.norm_real,Real.norm_eq_abs] using ha)
  have h5 := (((h4.sub (Close.const (x:=4) hl (by norm_num))).mul hw).mul hx).div 2 (by norm_num)
  have h := ((h1.sub h3).add h5).weaken (j:=350) (by decide)
  rw [base_eq] at h
  rw [← cancel_level a _ _ _ _ _ root_sq]
  exact h

theorem levelPolynomial_close (ha : |a| ≤ L) (hl : 20 ≤ L) (hz : ‖z‖ ≤ L^2) (hs : ‖t*r‖ ≤ L^2)
    {P R : ℂ} (hp : Close L 350 P (levelCubic a (√2:ℂ) beta z (t*r)))
    (hr : Close L 460 R (quartic beta z (t*r))) :
    ‖R + P^2/2 - signedPolynomial beta a z (t*r)‖ ≤ 1/L^3 := by
  have he : signedPolynomial beta a z (t*r) =
      quartic beta z (t*r) + (levelCubic a (√2:ℂ) beta z (t*r))^2/2 := by
    unfold signedPolynomial quartic levelCubic
    rfl
  rw [he,add_sub_add_comm,← sub_div]
  refine (norm_add_le _ _).trans ((add_le_add hr.err ?_).trans (GOE.Mixed.close_sum hl))
  rw [norm_div]
  exact (div_le_self (norm_nonneg _) (by norm_num : 1 ≤ ‖(2:ℂ)‖)).trans
    (hp.square_error (by decide) (levelCubic_bound ha hl hz hs))

private theorem blend_gap (ha : |a| ≤ L) {X Y : Mat d} {A : CMat d} {z t r : ℂ}
    (hl : 20 ≤ L) (hz : ‖z‖ ≤ L^2) (ht : ‖t‖ ≤ L^102) (hu : ‖t*r‖ ≤ L^2)
    (hm : ∀ n ≤ 10, Close L 13 (measured X Y n) (ideal base (2*r) n))
    (hp : ∀ n ≤ 4, Close L 13 (ordinary X n) (law n))
    (he : A = ((√2:ℂ)*z) • Complex.ofRealHom.mapMatrix Y +
      (-((√2:ℂ)/2*t)) • Complex.ofRealHom.mapMatrix X) :
    let P := 2*(√2:ℂ)*tau A + (√2:ℂ)*tau (A^3)/3 - t^2*tau A/(√2:ℂ) + ((a:ℂ)-4)*(√2:ℂ)*tau A/2
    let R := tau (A^4)/2 - t^2*tau (A^2) + t^4/4 - t^2*(tau A)^2/2
    ‖R + P^2/2 - signedPolynomial beta a z (t*r)‖ ≤ 1/L^3 := by
  have hw := Close.const hl root_norm
  have hs := hw.mul (Close.same hl hz)
  have hT := (((hw.div 2 (by norm_num)).mul (Close.same hl ht)).neg).weaken (j:=105) (by decide)
  obtain ⟨h1,h2,h3,h4⟩ := blend_close hs hT hm hp
  rw [← blend1_eq,pow_one,← he] at h1
  rw [← blend2_eq,← he] at h2
  rw [← blend3_eq,← he] at h3
  rw [← blend4_eq,← he] at h4
  exact levelPolynomial_close ha hl hz hu (levelCubic_close ha hl ht h1 h3) (quartic_close hl ht h1 h2 h4)

private theorem actual_gap {L u t : ℝ} (ha : |a| ≤ L)
    (hd : 0 < d) (hl : 20 ≤ L) (hu : |u| ≤ L) (ht : 0 ≤ t)
    (ht' : t ≤ L^102) (hr : t*probeRadius K g ≤ L^2)
    (hm : ∀ n ≤ 10, Close L 13 (measured (normalized g) (scaled (unitProj K g)) n)
      (ideal base (2*probeRadius K g) n))
    (hp : ∀ n ≤ 4, Close L 13 (ordinary (normalized g) n) (law n)) :
    polynomialGap a K g t u ≤ 1/L^3 := by
  have htC : ‖(t:ℂ)‖ ≤ L^102 := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht];exact ht'
  have huC : ‖(t:ℂ)*probeRadius K g‖ ≤ L^2 := by
    rw [← Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
      (by unfold probeRadius;positivity)]
    exact hr
  unfold polynomialGap evenCorrection limitPoly angularP linearTerm RowVariation.angularP angularR
  rw [Complex.ofReal_mul t (probeRadius K g)]
  exact blend_gap ha hl (GOE.Mixed.line_size hl hu) htC huC hm hp (mixed_argument hd K g t (line u))

set_option maxRecDepth 16384 in
/-- The mixed trace calculation bounds the whole signed correction on
typical probes, uniformly until the late range.
Paper: Successive sections, equation (15). -/
theorem middle_polynomial (a : ℝ) :
    ∀ᶠ d : ℕ in atTop, ∀ {m j : ℕ}, Middle d j →
      ∀ v : Fin m → Fin d → ℝ, history a v ∉ rare d m j → |offset j (history a v)| ≤ band d →
      TypicalGap a (cone a v j) (1 / log d ^ 3) := by
  filter_upwards [Offset.large_log |a|,failure_tail,scale_control,Offset.large_log 10000000000,
    Offset.log_eventually 502,eventually_gt_atTop (0:ℕ)] with d haL hf hs hl hL hd
  intro m j hj v hv ho
  refine ⟨(failure j (history a v))ᶜ,(failure_meas _ _).compl,by rw [compl_compl];exact hf _ hv,?_⟩
  intro g hg hn hp _ t ht u hu
  obtain ⟨h1,h2,h3,h4⟩ := hs hj (history a v) ho g hn
  obtain ⟨ha,_,hab,_⟩ := coefficients hd (by linarith) hj
  have ha' : |first d j| ≤ 1 := by rw [abs_of_nonneg ha.1];exact ha.2
  have hm := projection_words (j:=j) (v:=history a v) (g:=g) hg h2 h1
  have h : 20 ≤ log d := by linarith
  exact actual_gap haL hd h hu ht.1.le (h4 t ht).1 (h4 t ht).2 (mixed_close h ha' hab h3 hm)
    (ordinary_close hd hl hL hp)

end EllipsoidFitting.CriticalCLT.Level
