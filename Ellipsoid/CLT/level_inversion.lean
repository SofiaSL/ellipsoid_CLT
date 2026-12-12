import Ellipsoid.CLT.level_average
import Ellipsoid.CLT.level_scalar_test
import Ellipsoid.CLT.level_velocity
import Ellipsoid.CLT.row_inversion
import Ellipsoid.CLT.row_radial_moment

/-! # Integrating the fixed-level correction over the truncated rays -/

noncomputable section
open Real Set MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator
namespace EllipsoidFitting.CriticalCLT.Level
open TighterWindow Spectral
open RowVariation (line leading leading_norm varianceGap)
open PilotWidth (SampleData cutoffTime endpointMatrix inverseWidth probeRadius probeDeviation
  endpoint_norm endpoint_inner tilt_bound)
variable {d : ℕ} {K : SectionCone (MatE d)} {g v : MatE d} {X G : Mat d}
variable {η s T r B : ℝ}
variable (θ : ℝ)

theorem angularP_neg (A : RowVariation.CMat d) (T : ℝ) :
    angularP θ (-A) (-T) = -angularP θ A T := by
  simp only [angularP,RowVariation.angularP_neg,linearTerm,RowVariation.tau,trace_neg]
  ring

theorem evenCorrection_neg (X G : Mat d) (T : ℝ) (z : ℂ) :
    evenCorrection θ X G (-T) (-z) = evenCorrection θ X G T z := by
  have h : RowVariation.argument X G (-T) (-z) = -RowVariation.argument X G T z := by
    unfold RowVariation.argument
    rw [Complex.ofReal_neg,neg_smul,neg_smul,neg_sub_neg,← neg_sub,smul_neg]
  simp only [evenCorrection,h,RowVariation.angularR_neg,angularP_neg,neg_sq]

private def modelKernel (X G : Mat d) (T s u : ℝ) :=
  if |u| ≤ log d then leading s u *
    (1+(T^2/2*varianceGap G:ℝ)+evenCorrection θ X G T (line u)/d) else 0

private def oddKernel (X G : Mat d) (T s u : ℝ) :=
  if |u| ≤ log d then leading s u * firstCorrection θ X G T (line u) else 0

private theorem kernel_error (h : ProbeScale d (log d) η) (hp : 64000 ≤ log d)
    (hs : 0 ≤ s) {w : ℝ}
    (hw : T^2/2*varianceGap G = w*s^2/2) (hv : |T^2/2*varianceGap G| ≤ 1) (u : ℝ) :
    ‖modelKernel θ X G T s u - (profileKernel θ d w s u + cutKernel θ X G T s u)‖ ≤
      Real.exp 2*((0:ℝ)/d) + (2*Real.exp 2+profileSize θ)*(log d^6*η)^3 := by
  have hC := profileSize_pos θ
  have he := h.pos
  have hL := h.ppos
  have hd := h.dim
  have heq : (w:ℂ)*s^2/2 = ((T^2/2*varianceGap G:ℝ):ℂ) := by
    rw [hw];push_cast;rfl
  rw [modelKernel,profileKernel,cutKernel,heq,zero_div,mul_zero,zero_add]
  split_ifs with hu
  · unfold windowKernel
    rw [show leading s u * (1+((T^2/2*varianceGap G:ℝ):ℂ)+
        evenCorrection θ X G T (line u)/d) -
        (leading s u*(1+((T^2/2*varianceGap G:ℝ):ℂ)+limitPoly θ s u/d) +
         leading s u*((evenCorrection θ X G T (line u)-limitPoly θ s u)/d)) = 0 by ring,
      norm_zero]
    positivity
  rw [add_zero]
  have hl : log d^2 ≤ u^2 := by
    simpa using pow_le_pow_left₀ hL.le (not_le.mp hu).le 2
  have ha : ‖leading s u‖ ≤ Real.exp 2*(log d^6*η)^3 := by
    rw [leading_norm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.tail hp) (Real.exp_pos _).le)
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith [sq_nonneg (log d)]
  have hb : ‖leading s u*limitPoly θ s u‖ ≤ profileSize θ*(log d^6*η)^3 := by
    refine (limitPoly_envelope θ hs u).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact (Real.exp_le_exp.mpr (by linarith [sq_nonneg (log d)])).trans (h.tail hp)
  rw [zero_sub,norm_neg,mul_add,← mul_div_assoc]
  refine (norm_add_le _ _).trans ((add_le_add (norm_mul_le _ _) le_rfl).trans ?_)
  rw [norm_div,Complex.norm_natCast]
  have hc : ‖1+((T^2/2*varianceGap G:ℝ):ℂ)‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one,Complex.norm_real,Real.norm_eq_abs]
    linarith
  exact (add_le_add (mul_le_mul ha hc (norm_nonneg _) (by positivity))
    ((div_le_self (norm_nonneg _) (by exact_mod_cast h.hd : 1 ≤ (d:ℝ))).trans hb)).trans
      (by linarith only)

private theorem odd_replace {a b c m z : ℂ} {e f : ℝ} (ha : ‖a-(m+z)‖ ≤ e)
    (hb : ‖b-(m-z)‖ ≤ e) (hm : ‖m-c‖ ≤ f) :
    ‖a-(c+z)‖ ≤ e+f ∧ ‖b-(c-z)‖ ≤ e+f := by
  exact ⟨(norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add ha
    (by rw [add_sub_add_right_eq_sub];exact hm)),
    (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hb
      (by rw [sub_sub_sub_cancel_right];exact hm))⟩

def inversionError (d : ℕ) (η B : ℝ) :=
  Real.exp 2*(1000*(log d^6*η)^3) +
    (Real.exp 2*(B/d) + (2*Real.exp 2+profileSize θ)*(log d^6*η)^3)

/-- The two signs of the same ray have a common even part and opposite
odd parts. The only input from the choice of cap is this local expansion.
Paper: Integrating the signed expansion, page 11. -/
def SegmentEstimate (X G : Mat d) (T s η : ℝ) : Prop :=
  ∀ σ : ℝ, σ^2 = 1 → ∀ u : ℝ,
    let z := (σ:ℂ)*line u
    ‖rowTilt θ X G (σ*T) z - (if |u| ≤ log d then leading s u *
      (1+(T^2/2*varianceGap G:ℝ)+evenCorrection θ X G (σ*T) z/d +
        firstCorrection θ X G (σ*T) z) else 0)‖ ≤ Real.exp 2*(1000*(log d^6*η)^3)

private theorem window_integral (X G : Mat d) (T s w : ℝ) :
    let F := fun u => profileKernel θ d w s u + cutKernel θ X G T s u
    Integrable (fun u => F u / (line u)^2) ∧
    (π:ℝ)⁻¹ • (∫ u, F u / (line u)^2) = profile θ d w s + windowMean θ X G T s := by
  obtain ⟨ha,he⟩ := profileKernel_integral θ d w s
  obtain ⟨hb,hf⟩ := cutKernel_integral θ X G T s
  simp only [add_div,integral_add ha hb,smul_add,he,hf]
  exact ⟨ha.add hb,trivial⟩

/-- Invert both signed transforms and retain the integrated polynomial error.
No coefficient bound or pointwise approximation is needed.
Paper: A single scalar test for all mixed traces, page 12. -/
theorem invert_window (h : ProbeScale d (log d) η) (hp : 64000 ≤ log d)
    (ht : 0 < T) (hs : 0 ≤ s) {w : ℝ} (hw : T^2/2*varianceGap G = w*s^2/2)
    (hu : |T^2/2*varianceGap G| ≤ 1) (seg : SegmentEstimate θ X G T s η) :
    ‖rowPart θ X G T + rowPart θ (-X) G (-T) -
      (profile θ d w s + windowMean θ X G T s)‖ ≤ inversionError θ d η 0 := by
  let F := fun u => profileKernel θ d w s u + cutKernel θ X G T s u
  have hboth (u : ℝ) :
      ‖rowTilt θ X G T (line u) - (F u + oddKernel θ X G T s u)‖ ≤ inversionError θ d η 0 ∧
      ‖rowTilt θ X G (-T) (-line u) - (F u - oddKernel θ X G T s u)‖ ≤ inversionError θ d η 0 := by
    have h1 := seg 1 (by norm_num) u
    have h2 := seg (-1) (by norm_num) u
    simp only [one_mul,Complex.ofReal_one,mul_add _ (_ + _ + _)] at h1
    simp only [neg_one_mul,Complex.ofReal_neg,Complex.ofReal_one,firstCorrection_neg,
      evenCorrection_neg,← sub_eq_add_neg,mul_sub] at h2
    apply odd_replace _ _ (kernel_error θ h hp hs hw hu u)
    · unfold modelKernel oddKernel
      split_ifs at h1 ⊢ <;> simpa only [add_zero] using h1
    unfold modelKernel oddKernel
    split_ifs at h2 ⊢ <;> simpa only [sub_zero] using h2
  obtain ⟨hi,he⟩ := window_integral θ X G T s w
  rw [← he]
  exact signed_estimate θ X G ht.ne' F (oddKernel θ X G T s)
    hi (fun u => (hboth u).1) (fun u => (hboth u).2)

theorem integrated_inversion {w b E : ℝ} (_hr : 0 < r) (hb : 0 < b)
    (hb' : 3*log d/4 ≤ b) (hw : |w| ≤ 1) (h : ProbeScale d (log d) η)
    (P : ℝ → ℂ) (hP : IntegrableOn P (Ioc 0 b))
    (hh : ∀ s ∈ Ioc 0 b, ‖rowPart θ X G (s/r) + rowPart θ (-X) G (-(s/r)) -
      (profile θ d w s + P s)‖ ≤ E) :
    ‖(∫ s in Ioc 0 b, rowPart θ X G (s/r) + rowPart θ (-X) G (-(s/r))) -
      (1/2 + (w:ℂ)/8 + drift θ/d + ∫ s in Ioc 0 b, P s)‖ ≤ E*b + (3*Real.exp 32+2*profileSize θ)*η^3 := by
  let f := fun s => rowPart θ X G (s/r) + rowPart θ (-X) G (-(s/r))
  have hg := (profile_integral θ d w).1.mono_set (s := Ioc 0 b) Ioc_subset_Ioi_self
  have hm : Measurable f := ((rowPart_meas θ X G).comp (by fun_prop :
    Measurable (fun s : ℝ => s/r))).add ((rowPart_meas θ (-X) G).comp
      (by fun_prop : Measurable (fun s : ℝ => -(s/r))))
  have hg' := hg.fun_add hP
  have hi : IntegrableOn (fun s => f s - (profile θ d w s + P s)) (Ioc 0 b) :=
    IntegrableOn.of_bound measure_Ioc_lt_top
      (hm.aestronglyMeasurable.sub hg'.aestronglyMeasurable) E
      ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall hh))
  have hf : IntegrableOn f (Ioc 0 b) := by
    simpa only [sub_add_cancel] using hi.fun_add hg'
  have ht := norm_setIntegral_le_of_norm_le_const (μ := volume) measure_Ioc_lt_top hh
  rw [integral_sub hf hg', integral_add hg hP, volume_real_Ioc,sub_zero,max_eq_left hb.le] at ht
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add ht ?_)
  rw [add_sub_add_right_eq_sub]
  exact profile_cutoff θ hw hb hb' h

theorem pairedPart_rescale (K : SectionCone (MatE d)) (hd : 0 < d) (x : MatE d)
    (hn : 0 < ‖K.proj x‖) {T : ℝ} (hT : 0 < T) :
    let r := probeRadius K x
    let X := endpointMatrix K x
    let G := symPart (toMat x)
    ((∫ t in Ioc 0 T, pairedPart θ K x t : ℝ):ℂ) =
      ∫ s in Ioc 0 (r*T), rowPart θ X G (s/r) + rowPart θ (-X) G (-(s/r)) := by
  have hr : 0 < probeRadius K x := by unfold PilotWidth.probeRadius;positivity
  have h := Shift.paired_rescale θ K hd x x hn hT hr
  dsimp only at h
  rw [div_self hr.ne',one_smul] at h
  exact h

variable (ha : |θ|+4 ≤ log d) (h : SampleData K g)
include ha h

theorem inverted {s : ℝ} (hs : s ∈ Ioc 0 (probeRadius K g*cutoffTime K)) :
    let T := s/probeRadius K g
    let X := endpointMatrix K g
    let G := symPart (toMat g)
    ‖rowPart θ X G T + rowPart θ (-X) G (-T) -
      (profile θ d (probeDeviation K g) s + windowMean θ X G T s)‖ ≤
      inversionError θ d (inverseWidth K) 0 := by
  obtain ⟨v,hv⟩ := h.test
  obtain ⟨hδ,h2,_,hn,_⟩ := h.parameters
  have hd := hv.dim
  have hr : 0 < probeRadius K g := by unfold PilotWidth.probeRadius;positivity
  have ht : 0 < s/probeRadius K g := div_pos hs.1 hr
  have ht' : s/probeRadius K g ≤ cutoffTime K := (div_le_iff₀ hr).mpr
    (by rw [mul_comm];exact hs.2)
  have tilt (σ : ℝ) (hσ : σ^2 = 1) := tilt_bound hv.hd hσ hδ ht.le ht'
  have ht0 := tilt 1 (by norm_num)
  rw [one_mul] at ht0
  refine invert_window θ hv.toProbeScale h.large ht hs.1.le ?_ ?_ ?_
  · rw [PilotWidth.probeDeviation]; ring
  · exact (hv.variance_small ht0).trans
      ((pow_le_pow_left₀ (by have := hv.pos; have := hv.ppos; positivity) hv.small_six 2).trans
        (by norm_num))
  intro σ hσ u
  refine even_segment hv ha hσ hs.1.le (endpoint_norm K g hn) ?_ h.large h2 (tilt σ hσ) u
  rw [endpoint_inner K g h.symmetric,PilotWidth.probeRadius]
  field_simp

/-- The integrated error is signed and can still cancel when averaging over probes.
Paper: A single scalar test for all mixed traces, page 12. -/
theorem pairedPart_refined :
    ‖((∫ t in Ioc 0 (cutoffTime K), pairedPart θ K g t:ℝ):ℂ) -
      (1/2 + (probeDeviation K g:ℂ)/8 + drift θ/d + scalarGap θ K g)‖ ≤
      inversionError θ d (inverseWidth K) 0*(2*log d) +
        (3*Real.exp 32+2*profileSize θ)*(inverseWidth K)^3 := by
  obtain ⟨v,hv⟩ := h.test
  obtain ⟨_,_,ht,hn,hl,hu⟩ := h.parameters
  have hp := hv.ppos
  have hC := profileSize_pos θ
  have he := hv.pos
  have hd := hv.dim
  have hr : 0 < probeRadius K g := by unfold PilotWidth.probeRadius;positivity
  rw [pairedPart_rescale θ K hv.hd g hn ht]
  exact (integrated_inversion θ hr (mul_pos hr ht) hl h.deviation_le hv.toProbeScale
    _ (windowMean_int θ (endpointMatrix K g) (symPart (toMat g)) (probeRadius K g) _)
    (fun _ hs => inverted θ ha h hs)).trans
      (add_le_add (mul_le_mul_of_nonneg_left hu (by unfold inversionError;positivity)) le_rfl)

end EllipsoidFitting.CriticalCLT.Level
