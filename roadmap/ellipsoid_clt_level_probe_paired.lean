import roadmap.ellipsoid_clt_level_probe_shifted
import roadmap.ellipsoid_clt_level_inversion

/-!
# Integrating the uncapped transform in the ordinary direction

A projection at distance at most p³⁶η from the capped slice has
interpolated scale at most 2p¹²η. The scalar profile and the
polynomial correction are unchanged. We also obtain a direct
coarse bound by canceling only the odd term.
-/

noncomputable section
open Real Matrix Set
open scoped Matrix Matrix.Norms.L2Operator
namespace EllipsoidFitting.CriticalCLT.Level.Free
open TighterWindow Spectral

variable {d : ℕ} {K : SectionCone (MatE d)} {g v : MatE d} {X : Mat d}
variable {η b r t s a T : ℝ} {z : ℂ}

open MeasureTheory
open RowVariation (line leading varianceGap)
open PilotWidth (cutoffTime endpointMatrix inverseWidth probeRadius probeDeviation
  endpoint_norm endpoint_inner tilt_bound lengthWindow)
open PilotWidth.Shift (velocity)
open private Level.modelKernel Level.oddKernel Level.kernel_error Level.odd_replace
  from roadmap.ellipsoid_clt_level_inversion
open private PilotWidth.length_range from roadmap.ellipsoid_clt_row_shift
open private PilotWidth.segment_tail PilotWidth.truncated_tail from roadmap.ellipsoid_clt_row_typical

variable {B : ℝ} {w : MatE d} (θ : ℝ)

/-! ## Inversion with a nearby direction -/

theorem invert_even (ha : |θ|+4 ≤ log d) (h : Direction K g v X η b r t) (hp : 64000 ≤ log d)
    (hdp : log d^2 ≤ d) (ht : 0 < T) (hs : 0 ≤ s) (hx : ‖ofMat X‖ = d)
    (hv : T*frobInner X (symPart (toMat g))/(d:ℝ)^2 = s)
    (ht' : ∀ σ : ℝ, σ^2 = 1 → |Spectral.tilt d (σ*T)| ≤ log d*η)
    (hB : 0 ≤ B) {w : ℝ} (hw : T^2/2*varianceGap (symPart (toMat g)) = w*s^2/2)
    (hg : ∀ u : ℝ, |u| ≤ log d →
      ‖evenCorrection θ X (symPart (toMat g)) T (line u)-limitPoly θ s u‖ ≤ B) :
    let G := symPart (toMat g)
    ‖rowPart θ X G T + rowPart θ (-X) G (-T) - profile θ d w s‖ ≤ inversionError θ d t B := by
  intro G
  have ht0 := ht' 1 (by norm_num)
  rw [one_mul] at ht0
  have hL := h.ppos
  have hC := profileSize_pos θ
  have he := h.pos
  have hu : |T^2/2*varianceGap G| ≤ 1 := (h.variance_small ht0).trans
    ((pow_le_pow_left₀ (by positivity) h.small_six 2).trans (by norm_num))
  have hboth (u : ℝ) :
      ‖rowTilt θ X G T (line u) - (profileKernel θ d w s u+Level.oddKernel θ X G T s u)‖ ≤ inversionError θ d t B ∧
      ‖rowTilt θ X G (-T) (-line u) - (profileKernel θ d w s u-Level.oddKernel θ X G T s u)‖ ≤
        inversionError θ d t B := by
    have h1 := even_segment h ha (σ := 1) (by norm_num) hs hx hv hp hdp
      (ht' _ (by norm_num)) u
    have h2 := even_segment h ha (σ := -1) (by norm_num) hs hx hv hp hdp
      (ht' _ (by norm_num)) u
    simp only [one_mul,Complex.ofReal_one,mul_add _ (_ + _ + _)] at h1
    simp only [neg_one_mul,Complex.ofReal_neg,Complex.ofReal_one,firstCorrection_neg,
      evenCorrection_neg,← sub_eq_add_neg,mul_sub] at h2
    apply Level.odd_replace _ _ (Level.kernel_error θ h.bound hp hB hs hw hu hg u)
    · unfold Level.modelKernel Level.oddKernel
      split_ifs at h1 ⊢ <;> simpa only [add_zero] using h1
    unfold Level.modelKernel Level.oddKernel
    split_ifs at h2 ⊢ <;> simpa only [sub_zero] using h2
  rw [← (profileKernel_integral θ d w s).2]
  exact signed_estimate θ X G ht.ne' (profileKernel θ d w s) (Level.oddKernel θ X G T s)
    (profileKernel_integral θ _ _ _).1 (fun u => (hboth u).1) (fun u => (hboth u).2)


/-! ## Parameters of a projection in the length window -/

private theorem parameters (h : ProbeScale d (log d) (inverseWidth K))
    (hl : (d:ℝ)*log d^890 ≤ K.dimension) (hx : g ∈ lengthWindow K) :
    0 < K.dimension ∧ log d^2 ≤ d ∧ 0 < cutoffTime K ∧ 0 < ‖K.proj g‖ ∧
    3*log d/4 ≤ probeRadius K g*cutoffTime K ∧ probeRadius K g*cutoffTime K ≤ 2*log d := by
  have hd := h.dim
  have hp := h.ppos
  have hδ := lt_of_lt_of_le (by positivity : 0 < (d:ℝ)*log d^890) hl
  obtain ⟨hn,hu,hh⟩ := PilotWidth.length_range K hd hp hδ hx
  refine ⟨hδ,log_sq_le h,by unfold cutoffTime;positivity,hn,?_,hh⟩
  rw [probeRadius,div_mul_eq_mul_div,le_div_iff₀ hd]
  linarith

private theorem deviation_le (hv : Direction K g v (endpointMatrix K g) (inverseWidth K) b r t)
    (hl : (d:ℝ)*log d^890 ≤ K.dimension) (hx : g ∈ lengthWindow K) :
    |probeDeviation K g| ≤ 1 := by
  obtain ⟨hδ,_,ht,hn,hb,_⟩ := parameters hv.toProbeScale hl hx
  have h0 := tilt_bound hv.hd (by norm_num : (1:ℝ)^2=1) hδ ht.le le_rfl
  rw [one_mul] at h0
  have hu := hv.variance_small h0
  have he := hv.pos
  have hp := hv.ppos
  have hd := hv.dim
  have hr : 0 < probeRadius K g := by unfold probeRadius;positivity
  have hj := hu.trans (pow_le_pow_left₀ (by positivity) hv.small_six 2)
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ cutoffTime K^2/2)] at hj
  rw [probeDeviation,abs_div,abs_of_pos (by positivity : 0 < (probeRadius K g)^2),
    div_le_one (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < cutoffTime K^2)
  have hh : 1 ≤ probeRadius K g*cutoffTime K := by linarith [hv.large]
  linarith only [hj,one_le_pow₀ (n := 2) hh]


private theorem narrow {p η t : ℝ} (h : ProbeScale d p η) (hη : p^445*η ≤ 1) :
    p^36*η ≤ (p^38)⁻¹ ∧ η+(p^36*η)^2 ≤ 2*η ∧
    (t^3 = (η+(p^36*η)^2)^2*(η+p^36*η) → t ≤ 2*p^12*η) := by
  have hp := h.ppos
  have he := h.pos
  have h1 (k : ℕ) (hk : k ≤ 445) := (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ h.hp hk) he.le).trans hη
  have h2 : η+(p^36*η)^2 ≤ 2*η := by
    linarith only [mul_le_mul_of_nonneg_right (h1 72 (by decide)) he.le]
  refine ⟨?_,h2,fun ht => ?_⟩
  · rw [← one_div,le_div_iff₀ (by positivity)]
    linarith only [h1 74 (by decide)]
  have h3 : η+p^36*η ≤ 2*p^36*η := by
    linarith only [mul_le_mul_of_nonneg_right (one_le_pow₀ h.hp (n := 36)) he.le]
  refine le_of_not_gt fun h4 => ?_
  have h5 := pow_lt_pow_left₀ h4 (by positivity) (show (3:ℕ) ≠ 0 by decide)
  rw [ht] at h5
  exact (not_le.mpr h5) ((mul_le_mul (pow_le_pow_left₀ (by positivity) h2 2) h3
    (by positivity) (by positivity)).trans_eq (by ring))

private theorem inversion_mono {η t : ℝ} (hp : 0 < log d) (hη : 0 < η) (ht : η ≤ t) :
    inversionError θ d η B ≤ inversionError θ d t B := by
  have hc := profileSize_pos θ
  unfold inversionError
  gcongr

private theorem inverted (ha : |θ|+4 ≤ log d) (hp : 10^20 ≤ log d)
    (hl : (d:ℝ)*log d^890 ≤ K.dimension) (hk : (toMat (K.proj g)).IsHermitian)
    (hx : g ∈ lengthWindow K)
    (hv : Direction K g v (endpointMatrix K g) (inverseWidth K) b r t)
    (hB : 0 ≤ B) (hb : GapBound θ K g B)
    (hs : s ∈ Ioc 0 (probeRadius K g*cutoffTime K)) :
    let T := s/probeRadius K g
    let X := endpointMatrix K g
    let G := symPart (toMat g)
    ‖rowPart θ X G T + rowPart θ (-X) G (-T) - profile θ d (probeDeviation K g) s‖ ≤
      inversionError θ d t B := by
  obtain ⟨hδ,h2,_,hn,_⟩ := parameters hv.toProbeScale hl hx
  have hd := hv.dim
  have hr : 0 < probeRadius K g := by unfold PilotWidth.probeRadius;positivity
  have ht : 0 < s/probeRadius K g := div_pos hs.1 hr
  have ht' : s/probeRadius K g ≤ cutoffTime K := (div_le_iff₀ hr).mpr
    (by rw [mul_comm];exact hs.2)
  refine invert_even θ ha hv (by linarith) h2 ht hs.1.le (endpoint_norm K g hn) ?_
    (fun _ hσ => tilt_bound hv.hd hσ hδ ht.le ht') hB ?_ ?_
  · rw [endpoint_inner K g (isHermitian_iff_isSymm.mp hk),PilotWidth.probeRadius]
    field_simp
  · rw [PilotWidth.probeDeviation]
    ring
  intro u hu
  have hh := hb _ ⟨ht,ht'⟩ u hu
  rw [polynomialGap,div_mul_cancel₀ _ hr.ne'] at hh
  exact hh


/-! ## The two estimates on the ordinary ray -/

/-- The signed inversion with the variance and polynomial drift retained.
Paper: Uncapping, equation (U8). -/
theorem pairedPart_refined (ha : |θ|+4 ≤ log d) (hd : 4 ≤ d) (hp : 10^20 ≤ log d)
    (hl : (d:ℝ)*log d^890 ≤ K.dimension) (hk : (toMat (K.proj g)).IsHermitian)
    (hg : DirectionalPowers K g) (hpg : PurePowers g) (hw : Offset.CappedUnit w)
    (he : ‖unitProj K g-w‖ ≤ log d^36*inverseWidth K) (hx : g ∈ lengthWindow K)
    (hB : 0 ≤ B) (hb : GapBound θ K g B) :
    ‖((∫ t in Ioc 0 (cutoffTime K), pairedPart θ K g t:ℝ):ℂ) -
      (1/2 + (probeDeviation K g:ℂ)/8 + drift θ/d)‖ ≤
      inversionError θ d (2*log d^12*inverseWidth K) B*(2*log d) +
        (3*Real.exp 32+2*profileSize θ)*(inverseWidth K)^3 := by
  obtain ⟨h,hη⟩ := large_width hd hp hl
  obtain ⟨he',_,hh⟩ := narrow (t := 0) h hη
  obtain ⟨t,hv,ht'⟩ := nearby hd hp hl hk hg hpg hw he he'
  have htb := (narrow h hη).2.2 ht'
  obtain ⟨_,_,ht,hn,hlo,hu⟩ := parameters h hl hx
  have hL := h.ppos
  have hC := profileSize_pos θ
  have hte := hv.bound.pos
  have hD := hv.dim
  have hr : 0 < probeRadius K g := by unfold PilotWidth.probeRadius;positivity
  rw [pairedPart_rescale θ K hv.hd g hn ht]
  exact (integrated_inversion θ hr (mul_pos hr ht) hlo (deviation_le hv hl hx) h
    (fun _ hs => inverted θ ha hp hl hk hx hv hB hb hs)).trans
      (add_le_add (mul_le_mul (inversion_mono θ hL hte htb) hu (mul_pos hr ht).le
        (by have := h.pos;unfold inversionError;positivity)) le_rfl)

private theorem rough_arithmetic {p η b u : ℝ} (hp : 10^20 ≤ p) (hb : 0 < b)
    (hb' : b ≤ 2*η) (hu : 0 ≤ u) (hu' : u ≤ 2*p) :
    Real.exp 2 * (2000*p^18*b^2)*u + 2*η^2 ≤ p^40*η^2 := by
  have hp' : 1 ≤ p := by linarith
  have he : Real.exp 2 ≤ 9 := by
    rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add,← sq]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le (show Real.exp 1 ≤ 3 by
      linarith [Real.exp_one_lt_d9]) 2).trans (by norm_num)
  have h2 : 150000*p^19 ≤ p^40 := by
    refine (mul_le_mul_of_nonneg_right (show (150000:ℝ) ≤ p by linarith)
      (show 0 ≤ p^19 by positivity)).trans ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ hp' (by decide)
  have h3 : Real.exp 2 * (2000*p^18*b^2)*u ≤ 9*(2000*p^18*(2*η)^2)*(2*p) := by gcongr
  linarith only [h3,mul_le_mul_of_nonneg_right h2 (sq_nonneg η),
    mul_le_mul_of_nonneg_right (one_le_pow₀ hp' (n := 19)) (sq_nonneg η),sq_nonneg η]

/-- Coarse drift estimate before inserting typical polynomial gaps. -/
theorem pairedPart_rough (ha : |θ|+4 ≤ log d) (hd : 4 ≤ d) (hp : 10^20 ≤ log d)
    (hl : (d:ℝ)*log d^890 ≤ K.dimension) (hk : (toMat (K.proj g)).IsHermitian)
    (hg : DirectionalPowers K g) (hpg : PurePowers g) (hw : Offset.CappedUnit w)
    (he : ‖unitProj K g-w‖ ≤ log d^36*inverseWidth K) (hx : g ∈ lengthWindow K) :
    |(∫ t in Ioc 0 (cutoffTime K), pairedPart θ K g t) - 1/2| ≤
      log d^40*inverseWidth K^2 := by
  obtain ⟨h,hη⟩ := large_width hd hp hl
  obtain ⟨he',hb,_⟩ := narrow (t := 0) h hη
  obtain ⟨t,hv,ht'⟩ := nearby hd hp hl hk hg hpg hw he he'
  obtain ⟨hδ,h2,ht,hn,hlo,hu⟩ := parameters h hl hx
  have hD := h.dim
  have hr : 0 < probeRadius K g := by unfold probeRadius;positivity
  have hh : velocity K g g = probeRadius K g := by
    rw [PilotWidth.Shift.velocity,probeRadius,K.inner_proj]
    field_simp
  have hh' : 0 < velocity K g g := hh ▸ hr
  have hu' := paired_segment θ K g g ha (by linarith) h2 ht hδ hn hv ht' hh'
  dsimp only at hu'
  rw [hh,div_self hr.ne',one_mul,one_mul] at hu'
  have hlow : 1/(d:ℝ) ≤ inverseWidth K^2 := by
    rw [div_le_iff₀ hD,mul_comm,← sq_sqrt hD.le,← mul_pow]
    exact one_le_pow₀ h.lower
  exact hu'.trans ((add_le_add le_rfl (PilotWidth.truncated_tail (by linarith) hlo
    ((PilotWidth.segment_tail hD h.large).trans hlow))).trans
      (rough_arithmetic hp hv.inner_scale.pos hb (mul_pos hr ht).le hu))


end EllipsoidFitting.CriticalCLT.Level.Free
