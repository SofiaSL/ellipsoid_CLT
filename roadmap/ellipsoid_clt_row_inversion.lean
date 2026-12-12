import roadmap.ellipsoid_clt_row_profile

/-!
# Fourier inversion with a deterministic polynomial tolerance

Compare the signed transform with a common profile on both signs.
The odd term drops out. A pointwise tolerance on the polynomial over
the finite central line suffices to integrate the full Fourier line.
-/

noncomputable section
open Real Set MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator
namespace EllipsoidFitting.CriticalCLT
open TighterWindow RowVariation Spectral

variable {d : ℕ} {K : SectionCone (MatE d)} {g v : MatE d} {X G : Mat d}
variable {η s T r B : ℝ}

namespace RowVariation

/-! ## Uniform control of the Fourier kernel -/

private def modelKernel (X G : Mat d) (T s u : ℝ) :=
  if |u| ≤ log d then leading s u *
    (1+(T^2/2*varianceGap G:ℝ)+evenCorrection X G T (line u)/d) else 0

private def oddKernel (X G : Mat d) (T s u : ℝ) :=
  if |u| ≤ log d then leading s u * firstCorrection X G T (line u) else 0

private theorem kernel_error (h : ProbeScale d (log d) η) (hp : 64000 ≤ log d)
    (hB : 0 ≤ B) (hs : 0 ≤ s) {w : ℝ}
    (hw : T^2/2*varianceGap G = w*s^2/2) (hv : |T^2/2*varianceGap G| ≤ 1)
    (hg : ∀ u : ℝ, |u| ≤ log d → ‖evenCorrection X G T (line u)-limitPoly s u‖ ≤ B)
    (u : ℝ) :
    ‖modelKernel X G T s u - profileKernel d w s u‖ ≤
      Real.exp 2*(B/d) + (2*Real.exp 2+10000000000000)*(log d^6*η)^3 := by
  have he := h.pos
  have hL := h.ppos
  have hd := h.dim
  have heq : (w:ℂ)*s^2/2 = ((T^2/2*varianceGap G:ℝ):ℂ) := by
    rw [hw];push_cast;rfl
  rw [modelKernel,profileKernel,heq]
  split_ifs with hu
  · rw [← mul_sub,add_sub_add_left_eq_sub,← sub_div,norm_mul,norm_div,Complex.norm_natCast]
    refine (mul_le_mul ?_ (div_le_div_of_nonneg_right (hg u hu) hd.le)
      (by positivity) (Real.exp_pos 2).le).trans (le_add_of_nonneg_right (by positivity))
    rw [leading_norm,Real.exp_le_exp]
    linarith [sq_nonneg u]
  have hl : log d^2 ≤ u^2 := by
    simpa using pow_le_pow_left₀ hL.le (not_le.mp hu).le 2
  have ha : ‖leading s u‖ ≤ Real.exp 2*(log d^6*η)^3 := by
    rw [leading_norm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.tail hp) (Real.exp_pos _).le)
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith [sq_nonneg (log d)]
  have hb : ‖leading s u*limitPoly s u‖ ≤ 10000000000000*(log d^6*η)^3 := by
    refine (limitPoly_envelope hs u).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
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
      (by linarith only [show 0 ≤ Real.exp 2*(B/d) by positivity])

private theorem odd_replace {a b c m z : ℂ} {e f : ℝ} (ha : ‖a-(m+z)‖ ≤ e)
    (hb : ‖b-(m-z)‖ ≤ e) (hm : ‖m-c‖ ≤ f) :
    ‖a-(c+z)‖ ≤ e+f ∧ ‖b-(c-z)‖ ≤ e+f := by
  exact ⟨(norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add ha
    (by rw [add_sub_add_right_eq_sub];exact hm)),
    (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hb
      (by rw [sub_sub_sub_cancel_right];exact hm))⟩

def inversionError (d : ℕ) (η B : ℝ) :=
  Real.exp 2*(100*(log d^6*η)^3) +
    (Real.exp 2*(B/d) + (2*Real.exp 2+10000000000000)*(log d^6*η)^3)

theorem invert_even (h : DirectionData K g v X η) (hp : 64000 ≤ log d)
    (hdp : log d^2 ≤ d) (ht : 0 < T) (hs : 0 ≤ s) (hx : ‖ofMat X‖ = d)
    (hv : T*frobInner X (symPart (toMat g))/(d:ℝ)^2 = s)
    (ht' : ∀ σ : ℝ, σ^2 = 1 → |Spectral.tilt d (σ*T)| ≤ log d*η)
    (hB : 0 ≤ B) {w : ℝ} (hw : T^2/2*varianceGap (symPart (toMat g)) = w*s^2/2)
    (hg : ∀ u : ℝ, |u| ≤ log d →
      ‖evenCorrection X (symPart (toMat g)) T (line u)-limitPoly s u‖ ≤ B) :
    let G := symPart (toMat g)
    ‖rowPart X G T + rowPart (-X) G (-T) - profile d w s‖ ≤ inversionError d η B := by
  intro G
  have ht0 := ht' 1 (by norm_num)
  rw [one_mul] at ht0
  have hL := h.ppos
  have he := h.pos
  have hu : |T^2/2*varianceGap G| ≤ 1 := (h.variance_small ht0).trans
    ((pow_le_pow_left₀ (by positivity) h.small_six 2).trans (by norm_num))
  have hboth (u : ℝ) :
      ‖rowTilt X G T (line u) - (profileKernel d w s u+oddKernel X G T s u)‖ ≤ inversionError d η B ∧
      ‖rowTilt X G (-T) (-line u) - (profileKernel d w s u-oddKernel X G T s u)‖ ≤
        inversionError d η B := by
    have h1 := h.even_segment (σ := 1) (by norm_num) hs hx hv hp hdp
      (ht' _ (by norm_num)) u
    have h2 := h.even_segment (σ := -1) (by norm_num) hs hx hv hp hdp
      (ht' _ (by norm_num)) u
    simp only [one_mul,Complex.ofReal_one,mul_add _ (_ + _ + _)] at h1
    simp only [neg_one_mul,Complex.ofReal_neg,Complex.ofReal_one,firstCorrection_neg,
      evenCorrection_neg,← sub_eq_add_neg,mul_sub] at h2
    apply odd_replace _ _ (kernel_error h.toProbeScale hp hB hs hw hu hg u)
    · unfold modelKernel oddKernel
      split_ifs at h1 ⊢ <;> simpa only [add_zero] using h1
    unfold modelKernel oddKernel
    split_ifs at h2 ⊢ <;> simpa only [sub_zero] using h2
  rw [← (profileKernel_integral d w s).2]
  exact signed_estimate X G ht.ne' (profileKernel d w s) (oddKernel X G T s)
    (profileKernel_integral _ _ _).1 (fun u => (hboth u).1) (fun u => (hboth u).2)

theorem integrated_inversion {w b E : ℝ} (_hr : 0 < r) (hb : 0 < b)
    (hb' : 3*log d/4 ≤ b) (hw : |w| ≤ 1) (h : ProbeScale d (log d) η)
    (hh : ∀ s ∈ Ioc 0 b, ‖rowPart X G (s/r) + rowPart (-X) G (-(s/r)) -
      profile d w s‖ ≤ E) :
    ‖(∫ s in Ioc 0 b, rowPart X G (s/r) + rowPart (-X) G (-(s/r))) -
      (1/2 + (w:ℂ)/8 + angularDrift/d)‖ ≤ E*b + (3*Real.exp 32+20000000000000)*η^3 := by
  let f := fun s => rowPart X G (s/r) + rowPart (-X) G (-(s/r))
  have hg := (profile_integral d w).1.mono_set (s := Ioc 0 b) Ioc_subset_Ioi_self
  have hm : Measurable f := ((rowPart_meas X G).comp (by fun_prop :
    Measurable (fun s : ℝ => s/r))).add ((rowPart_meas (-X) G).comp
      (by fun_prop : Measurable (fun s : ℝ => -(s/r))))
  have hi : IntegrableOn (fun s => f s - profile d w s) (Ioc 0 b) :=
    IntegrableOn.of_bound measure_Ioc_lt_top
      (hm.aestronglyMeasurable.sub hg.aestronglyMeasurable) E
      ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall hh))
  have hf : IntegrableOn f (Ioc 0 b) := by
    simpa only [sub_add_cancel] using hi.fun_add hg
  have ht := norm_setIntegral_le_of_norm_le_const (μ := volume) measure_Ioc_lt_top hh
  rw [integral_sub hf hg, volume_real_Ioc,sub_zero,max_eq_left hb.le] at ht
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add ht (profile_cutoff hw hb hb' h))

end RowVariation

namespace PilotWidth

/-! ## Specialization to a cone projection -/

open private PilotWidth.length_range from roadmap.ellipsoid_clt_row_shift
open private PilotWidth.cutoff_size from roadmap.ellipsoid_clt_row_typical
open private PilotWidth.dim_bound from roadmap.ellipsoid_clt_row_tail

structure SampleData (K : SectionCone (MatE d)) (g : MatE d) : Prop where
  dim : (d:ℝ)*log d^126 ≤ K.dimension
  large : 64000 ≤ log d
  dpos : 4 ≤ d
  length : g ∈ lengthWindow K
  symmetric : (toMat (K.proj g)).IsSymm
  test : ∃ v, DirectionData K g v (endpointMatrix K g) (inverseWidth K)

theorem sample_of_powers {m : ℕ} (v : Fin m → Fin d → ℝ) (l : ℕ)
    (hd : 4 ≤ d) (hp : 64000 ≤ log d) (hl : (d:ℝ)*log d^126 ≤ (prefixCone v l).dimension)
    (hx : g ∈ lengthWindow (prefixCone v l))
    (hg : DirectionalPowers (prefixCone v l) g) (hpw : PurePowers g) :
    SampleData (prefixCone v l) g := by
  let C := prefixCone v l
  let w := ‖C.proj g‖⁻¹ • C.proj g
  let X := endpointMatrix C g
  have hD : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hL : 0 < log d := by linarith
  have hδ : 0 < C.dimension := lt_of_lt_of_le (by positivity) hl
  have hn : 0 < ‖C.proj g‖ := (PilotWidth.length_range C hD hL hδ hx).1
  have hw : w ∈ coneDirections C := by
    refine ⟨C.smul_mem _ (C.proj_mem g) _ (by positivity),?_⟩
    rw [show w = _ from rfl,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hn.ne']
  have hX : X = (d:ℝ) • toMat w := by
    change _ = (d:ℝ) • ‖C.proj g‖⁻¹ • toMat (C.proj g)
    rw [smul_smul,← div_eq_mul_inv]
    rfl
  have hs := ((mem_prefixCone v l _).mp (C.proj_mem g)).1.isHermitian
  exact ⟨hl,hp,hd,hx,isHermitian_iff_isSymm.mp hs,w,
    scaled_direction hd (by linarith) hl hg hpw hw hX (hs.smul (IsSelfAdjoint.all _))
      (prefix_endpoint_op v l g hn)⟩

namespace SampleData
variable (h : SampleData K g)
include h

theorem parameters :
    0 < K.dimension ∧ log d^2 ≤ d ∧ 0 < cutoffTime K ∧ 0 < ‖K.proj g‖ ∧
    3*log d/4 ≤ probeRadius K g*cutoffTime K ∧ probeRadius K g*cutoffTime K ≤ 2*log d := by
  obtain ⟨v,hv⟩ := h.test
  have hd := hv.dim
  have hp := hv.ppos
  have hδ := lt_of_lt_of_le (by positivity : 0 < (d:ℝ)*log d^126) h.dim
  obtain ⟨hn,hu,hl⟩ := PilotWidth.length_range K hd hp hδ h.length
  obtain ⟨h2,ht,_⟩ := PilotWidth.cutoff_size (by exact_mod_cast hv.hd : 1 ≤ (d:ℝ))
    (by linarith [h.large] : 4 ≤ log d) h.dim (PilotWidth.dim_bound K)
  refine ⟨hδ,h2,ht,hn,?_,hl⟩
  rw [probeRadius,div_mul_eq_mul_div,le_div_iff₀ hd]
  linarith

theorem deviation_le : |probeDeviation K g| ≤ 1 := by
  obtain ⟨v,hv⟩ := h.test
  obtain ⟨hδ,_,ht,hn,hb,_⟩ := h.parameters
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
  have hh : 1 ≤ probeRadius K g*cutoffTime K := by linarith [h.large]
  linarith only [hj,one_le_pow₀ (n := 2) hh]

theorem inverted {s : ℝ} (hB : 0 ≤ B) (hb : GapBound K g B)
    (hs : s ∈ Ioc 0 (probeRadius K g*cutoffTime K)) :
    let T := s/probeRadius K g
    let X := endpointMatrix K g
    let G := symPart (toMat g)
    ‖rowPart X G T + rowPart (-X) G (-T) - RowVariation.profile d (probeDeviation K g) s‖ ≤
      inversionError d (inverseWidth K) B := by
  obtain ⟨v,hv⟩ := h.test
  obtain ⟨hδ,h2,_,hn,_⟩ := h.parameters
  have hd := hv.dim
  have hr : 0 < probeRadius K g := by unfold probeRadius;positivity
  have ht : 0 < s/probeRadius K g := div_pos hs.1 hr
  have ht' : s/probeRadius K g ≤ cutoffTime K := (div_le_iff₀ hr).mpr
    (by rw [mul_comm];exact hs.2)
  refine invert_even hv h.large h2 ht hs.1.le (endpoint_norm K g hn) ?_
    (fun _ hσ => tilt_bound hv.hd hσ hδ ht.le ht') hB ?_ ?_
  · rw [endpoint_inner K g h.symmetric,probeRadius]
    field_simp
  · rw [probeDeviation]
    ring
  intro u hu
  have hh := hb _ ⟨ht,ht'⟩ u hu
  rw [polynomialGap,div_mul_cancel₀ _ hr.ne'] at hh
  exact hh

/-- Fixed-probe mean of the two signed row tests after integration in
the ray variable, preserving the variance fluctuation and the drift.
Paper: Successive sections, Section 4, equations (8)–(9). -/
theorem pairedPart_refined (hB : 0 ≤ B) (hb : GapBound K g B) :
    ‖((∫ t in Ioc 0 (cutoffTime K), pairedPart K g t:ℝ):ℂ) -
      (1/2 + (probeDeviation K g:ℂ)/8 + angularDrift/d)‖ ≤
      inversionError d (inverseWidth K) B*(2*log d) +
        (3*Real.exp 32+20000000000000)*(inverseWidth K)^3 := by
  obtain ⟨v,hv⟩ := h.test
  obtain ⟨_,_,ht,hn,hl,hu⟩ := h.parameters
  have hp := hv.ppos
  have he := hv.pos
  have hd := hv.dim
  have hr : 0 < probeRadius K g := by unfold probeRadius;positivity
  rw [pairedPart_rescale K hv.hd g hn ht]
  exact (integrated_inversion hr (mul_pos hr ht) hl h.deviation_le hv.toProbeScale
    (fun _ hs => h.inverted hB hb hs)).trans
      (add_le_add (mul_le_mul_of_nonneg_left hu (by unfold inversionError;positivity)) le_rfl)

end SampleData
end PilotWidth
end EllipsoidFitting.CriticalCLT
