import roadmap.ellipsoid_clt_mixed_cancellation

/-!
# The signed correction on the middle range of sections

Projection lengths in the width band supply the support lower bound.
The joint mixed moment estimate then applies uniformly to the entire
tilted Fourier segment. The only random exception beyond the standard
power and length conditions is the exceptional set for the forced words.
-/

noncomputable section
open Matrix Real Filter Set MeasureTheory ProbabilityTheory
namespace EllipsoidFitting.CriticalCLT.GOE.Mixed
open RowVariation PilotWidth TighterWindow Spectral Graph.OriginalEstimatesProof
open private Offset.large_log Offset.log_eventually from roadmap.ellipsoid_clt_offset_pilot

variable {d : ℕ} {K : SectionCone (MatE d)} {g : MatE d}

private theorem line_size {u L : ℝ} (hl : 20 ≤ L) (hu : |u| ≤ L) : ‖line u‖ ≤ L^2 := by
  have hp : 2 ≤ L := by linarith
  have hs := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs] at hs
  apply le_of_sq_le_sq _ (by positivity)
  rw [line_norm_sq]
  nlinarith only [hs,show 2 ≤ L^2 by nlinarith only [hp]]

private theorem blend_gap {X Y : Mat d} {A : CMat d} {L : ℝ} {z t r : ℂ}
    (hl : 20 ≤ L) (hz : ‖z‖ ≤ L^2) (ht : ‖t‖ ≤ L^102) (hu : ‖t*r‖ ≤ L^2)
    (hm : ∀ n ≤ 10, Close L 13 (measured X Y n) (ideal base (2*r) n))
    (hp : ∀ n ≤ 4, Close L 13 (ordinary X n) (law n))
    (he : A = ((√2:ℂ)*z) • Complex.ofRealHom.mapMatrix Y +
      (-((√2:ℂ)/2*t)) • Complex.ofRealHom.mapMatrix X) :
    let P := 2*(√2:ℂ)*tau A + (√2:ℂ)*tau (A^3)/3 - t^2*tau A/(√2:ℂ)
    let R := tau (A^4)/2 - t^2*tau (A^2) + t^4/4 - t^2*(tau A)^2/2
    ‖R + P^2/2 - signedPolynomial beta 4 z (t*r)‖ ≤ 1/L^3 := by
  have hw := Close.const hl root_norm
  have hs := hw.mul (Close.same hl hz)
  have hT := (((hw.div 2 (by norm_num)).mul (Close.same hl ht)).neg).weaken (j:=105) (by decide)
  obtain ⟨h1,h2,h3,h4⟩ := blend_close hs hT hm hp
  rw [← blend1_eq,pow_one,← he] at h1
  rw [← blend2_eq,← he] at h2
  rw [← blend3_eq,← he] at h3
  rw [← blend4_eq,← he] at h4
  exact polynomial_close hl hz hu (cubic_close hl ht h1 h3) (quartic_close hl ht h1 h2 h4)

private theorem actual_gap {L u t : ℝ}
    (hd : 0 < d) (hl : 20 ≤ L) (hu : |u| ≤ L) (ht : 0 ≤ t)
    (ht' : t ≤ L^102) (hr : t*probeRadius K g ≤ L^2)
    (hm : ∀ n ≤ 10, Close L 13 (measured (normalized g) (scaled (unitProj K g)) n)
      (ideal base (2*probeRadius K g) n))
    (hp : ∀ n ≤ 4, Close L 13 (ordinary (normalized g) n) (law n)) :
    polynomialGap K g t u ≤ 1/L^3 := by
  have htC : ‖(t:ℂ)‖ ≤ L^102 := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht];exact ht'
  have huC : ‖(t:ℂ)*probeRadius K g‖ ≤ L^2 := by
    rw [← Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
      (by unfold probeRadius;positivity)]
    exact hr
  unfold polynomialGap angularP angularR
  rw [Complex.ofReal_mul t (probeRadius K g)]
  exact blend_gap hl (line_size hl hu) htC huC hm hp (mixed_argument hd K g t (line u))

set_option maxRecDepth 16384 in
/-- The mixed trace calculation bounds the whole signed correction on
typical probes, uniformly until the late range.
Paper: Successive sections, equation (15). -/
theorem middle_polynomial :
    ∀ᶠ d : ℕ in atTop, ∀ {m j : ℕ}, Middle d j →
      ∀ v : Fin m → Fin d → ℝ, v ∉ rare d m j → |offset j v| ≤ band d →
      TypicalGap (prefixCone v j) (1 / log d ^ 3) := by
  filter_upwards [failure_tail,scale_control,Offset.large_log 10000000000,
    Offset.log_eventually 502,eventually_gt_atTop (0:ℕ)] with d hf hs hl hL hd
  intro m j hj v hv ho
  refine ⟨(failure j v)ᶜ,(failure_meas _ _).compl,by rw [compl_compl];exact hf v hv,?_⟩
  intro g hg hn hp _ t ht u hu
  obtain ⟨h1,h2,h3,h4⟩ := hs hj v ho g hn
  obtain ⟨ha,_,hab,_⟩ := coefficients hd (by linarith) hj
  have ha' : |first d j| ≤ 1 := by rw [abs_of_nonneg ha.1];exact ha.2
  have hm := projection_words (j:=j) (v:=v) (g:=g) hg h2 h1
  have h : 20 ≤ log d := by linarith
  exact actual_gap hd h hu ht.1.le (h4 t ht).1 (h4 t ht).2 (mixed_close h ha' hab h3 hm)
    (ordinary_close hd hl hL hp)

end EllipsoidFitting.CriticalCLT.GOE.Mixed
