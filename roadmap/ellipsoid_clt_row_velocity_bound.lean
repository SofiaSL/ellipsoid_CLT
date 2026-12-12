import roadmap.ellipsoid_clt_row_velocity

/-!
# Signed loss for a shifted projection

For a positive velocity change the ray variable by s = t v.
The speed coefficient remains the radius of the shifted projection,
so the normal profile acquires the ratio r/v.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Real Set Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT.PilotWidth.Shift
open TighterWindow RowVariation

variable {d : ℕ} (K : SectionCone (MatE d))

open private PilotWidth.rowPart_smul from roadmap.ellipsoid_clt_row_average

private theorem real_part (X G : Mat d) (t : ℝ) :
    ((rowPart X G t).re:ℂ) = rowPart X G t := by
  have he : rowPart X G t =
      ((∫ g, Real.exp (rowWeight G t g)*max (rowPair X g) 0 ∂standardPointLaw d : ℝ):ℂ) := by
    rw [rowPart,weightedPart,← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun g => ?_)
    simp only [Complex.ofReal_mul,Complex.ofReal_exp]
  rw [he,Complex.ofReal_re]

theorem paired_coe (z x : MatE d) (t : ℝ) :
    (paired K z x t : ℂ) = rowPart (toMat (K.proj z)) (symPart (toMat x)) t +
      rowPart (-(toMat (K.proj z))) (symPart (toMat x)) (-t) := by
  rw [paired,Complex.add_re,Complex.ofReal_add,real_part,real_part]

theorem paired_rescale (hd : 0 < d) (z x : MatE d) (hn : 0 < ‖K.proj z‖)
    {T v : ℝ} (hT : 0 < T) (hv : 0 < v) :
    let r := probeRadius K z
    let X := endpointMatrix K z
    let G := symPart (toMat x)
    ((∫ t in Ioc 0 T, paired K z x t : ℝ):ℂ) =
      (r/v) • ∫ s in Ioc 0 (v*T), rowPart X G (s/v) + rowPart (-X) G (-(s/v)) := by
  intro r X G
  have hr : 0 < r := by unfold r probeRadius; positivity
  have he : toMat (K.proj z) = r • X := by
    unfold X endpointMatrix r probeRadius
    rw [smul_smul,show ‖K.proj z‖ / (d:ℝ) * (d / ‖K.proj z‖) = 1 by field_simp,one_smul]
  let f := fun s => rowPart X G (s/v) + rowPart (-X) G (-(s/v))
  have hh (t) : (paired K z x t:ℂ) = (r/v) • v • f (v*t) := by
    rw [paired_coe,he,← smul_neg,PilotWidth.rowPart_smul _ _ hr.le,
      PilotWidth.rowPart_smul _ _ hr.le,← smul_add,smul_smul,div_mul_cancel₀ _ hv.ne']
    unfold f
    rw [mul_div_cancel_left₀ _ hv.ne']
  rw [← integral_complex_ofReal]
  simp_rw [hh]
  rw [integral_smul,integral_smul,← intervalIntegral.integral_of_le hT.le,
    intervalIntegral.smul_integral_comp_mul_left f v,mul_zero,
    intervalIntegral.integral_of_le (mul_pos hv hT).le]

theorem paired_drift (hd : 0 < d) (z x : MatE d) (hn : 0 < ‖K.proj z‖)
    {T v ε : ℝ} (hT : 0 < T) (hv : 0 < v) (P : ℝ → ℝ → ℂ) :
    let r := probeRadius K z
    let X := endpointMatrix K z
    let G := symPart (toMat x)
    (∀ s ∈ Ioc (0:ℝ) (v*T), ∀ u, ‖rowTilt X G (s/v) (line u) - (leading s u + P s u)‖ ≤ ε) →
    (∀ s ∈ Ioc (0:ℝ) (v*T), ∀ u, ‖rowTilt X G (-(s/v)) (-line u) - (leading s u - P s u)‖ ≤ ε) →
    |(∫ t in Ioc 0 T, paired K z x t) - (r/v)*(1/2)| ≤
      ε*(r*T) + (r/v)*(2*Real.exp (-(v*T)^2/2)/(v*T)^2) := by
  intro r X G h1 h2
  have hr : 0 < r := by unfold r probeRadius;positivity
  have hh := truncated_drift X G (mul_pos hv hT) hv P h1 h2
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,
    paired_rescale K hd z x hn hT hv,Complex.ofReal_mul,← Complex.real_smul,
    ← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity),Complex.ofReal_div,
    Complex.ofReal_one,Complex.ofReal_ofNat]
  exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ r/v)).trans_eq (by field_simp)

theorem paired_segment (hd : 0 < d) (z x : MatE d)
    (hk : (toMat (K.proj z)).IsSymm) {T p e : ℝ}
    (hp : 0 ≤ p) (hdp : p^2 ≤ d) (hT : 0 < T) (ht : 2*T ≤ Real.sqrt d)
    (htail : Real.exp (-(p^2/32000)) ≤ e^2) (h : Segment K z x T p e) (hv : 0 < velocity K z x) :
    let r := probeRadius K z
    let v := velocity K z x
    |(∫ t in Ioc 0 T, paired K z x t) - (r/v)*(1/2)| ≤
      Real.exp 2 * (62*e^2)*(r*T) + (r/v)*(2*Real.exp (-(v*T)^2/2)/(v*T)^2) := by
  intro r v
  let X := endpointMatrix K z
  let G := symPart (toMat x)
  let P := fun (s u : ℝ) => if |u| ≤ p then leading s u * firstCorrection X G (s/v) (line u) else 0
  obtain ⟨hn,hop,ha⟩ := h
  have hD : 0 < (d:ℝ) := by exact_mod_cast hd
  have hG := isHermitian_iff_isSymm.mp (symPart_isHermitian (toMat x))
  have hb (s) (hs : s ∈ Ioc (0:ℝ) (v*T)) :
      s/v ∈ Ioc (0:ℝ) T ∧ 2*|s/v| * p ≤ p*Real.sqrt d ∧ s/v*frobInner X G/(d:ℝ)^2 = s := by
    have hu := div_pos hs.1 hv
    have hl : s/v ≤ T := (div_le_iff₀ hv).mpr (by rw [mul_comm]; exact hs.2)
    refine ⟨⟨hu,hl⟩,?_,?_⟩
    · rw [abs_of_pos hu,mul_comm _ p]
      exact mul_le_mul_of_nonneg_left (by linarith) hp
    have he : frobInner X G = v*(d:ℝ)^2 := by
      unfold X G v velocity
      rw [endpointMatrix,frobInner_smul_left,frobInner_comm,frobInner_symPart _ hk,
        ← inner_ofMat,ofMat_toMat]
      field_simp
    rw [he]
    have : 0 < v := hv
    field_simp
  apply paired_drift K hd z x hn hT hv P
  · intro s hs u
    obtain ⟨hu,hl,hv⟩ := hb s hs
    have hc := signed_segment hd X G (hk.smul _) hG (endpoint_norm K z hn) hop
      (by norm_num : (1:ℝ)^2=1) hs.1.le hv hp hdp hl htail (ha _ hu).1 u
    simp only [one_mul,Complex.ofReal_one] at hc
    exact hc
  intro s hs u
  obtain ⟨hu,hl,hv⟩ := hb s hs
  have hc := signed_segment hd X G (hk.smul _) hG (endpoint_norm K z hn) hop
    (by norm_num : (-1:ℝ)^2=1) hs.1.le hv hp hdp hl htail (ha _ hu).2 u
  simp only [neg_one_mul,Complex.ofReal_neg,Complex.ofReal_one,firstCorrection_neg,mul_neg] at hc
  unfold P
  split_ifs at hc ⊢ <;> simpa only [sub_eq_add_neg,neg_zero] using hc

end EllipsoidFitting.CriticalCLT.PilotWidth.Shift
