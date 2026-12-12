import roadmap.ellipsoid_clt_row_exception

/-!
# Signed approximation on the whole Fourier line

The trace estimates on a bounded segment imply a uniform first-order
approximation for each sign. The estimate at the real point of the
segment controls the normalizing constant also for the tail. The first
correction cancels when the two incoming row tests are paired.
-/

noncomputable section
open Matrix MeasureTheory ProbabilityTheory Set
open scoped Matrix Matrix.Norms.L2Operator
namespace EllipsoidFitting.CriticalCLT
open TighterWindow
namespace RowVariation

variable {d : ℕ}

/-! ## The leading exponent and its first correction -/

open private RowVariation.coe_trace from roadmap.ellipsoid_clt_row_expansion

def varianceGap (G : Mat d) :=
  frobInner G G/d^2-((d:ℝ)+1)/(2*d)

theorem angularJ_complex (hd : 0 < d) (X G : Mat d) (T : ℝ) (z : ℂ)
    (hX : X.IsSymm) (hG : G.IsSymm) (hx : ‖ofMat X‖ = d) :
    angularJ (argument X G T z) T =
      z^2/2-z*T*(frobInner X G:ℂ)/d^2 + (T^2/2*varianceGap G:ℝ) := by
  have hs : (Real.sqrt d:ℂ)^2 = d := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by positivity)];norm_cast
  have hn : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hu : (X*X).trace = (d:ℝ)^2 := by
    rw [← hx, norm_sq_ofMat, frobInner,hX.eq]
  simp only [angularJ,argument,tau,smul_pow,trace_smul,inv_pow,hs,smul_eq_mul]
  rw [sq,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,trace_sub,trace_sub,trace_sub]
  simp only [Matrix.smul_mul, Matrix.mul_smul, trace_smul,smul_eq_mul,
      ← map_mul,RowVariation.coe_trace,trace_mul_comm G X,hu,varianceGap,frobInner,hX.eq,hG.eq]
  push_cast
  field_simp
  ring

private def gaussianLog (s u : ℝ) : ℂ := line u*↑(-s) + (line u)^2/2

private theorem gaussianLog_le {s : ℝ} (hs : 0 ≤ s) (u : ℝ) :
    (gaussianLog s u).re ≤ 1/2 := by
  have he : ‖Complex.exp (gaussianLog s u)‖ = _ := leading_norm s u
  rw [Complex.norm_exp,Real.exp_eq_exp] at he
  nlinarith [sq_nonneg u]

private theorem angularJ_signed (hd : 0 < d) (X G : Mat d) (T s u σ : ℝ)
    (hX : X.IsSymm) (hG : G.IsSymm) (hx : ‖ofMat X‖ = d)
    (hs : T*frobInner X G/(d:ℝ)^2 = s) (hσ : σ^2 = 1) :
    angularJ (argument X G (σ*T) (σ*line u)) (σ*T) =
      gaussianLog s u + ((σ*T)^2/2*varianceGap G:ℝ) := by
  have hσ' : (σ:ℂ)^2 = 1 := by rw [← Complex.ofReal_pow,hσ,Complex.ofReal_one]
  rw [angularJ_complex hd X G _ _ hX hG hx,gaussianLog,← hs]
  push_cast
  rw [mul_pow (σ:ℂ),hσ',show (σ:ℂ)*line u*(σ*T) = line u*T by
    rw [mul_mul_mul_comm,← sq,hσ',one_mul]]
  ring

def firstCorrection (X G : Mat d) (T : ℝ) (z : ℂ) :=
  angularP (argument X G T z) T / (Real.sqrt d:ℂ)

theorem firstCorrection_neg (X G : Mat d) (T : ℝ) (z : ℂ) :
    firstCorrection X G (-T) (-z) = -firstCorrection X G T z := by
  have h : argument X G (-T) (-z) = -argument X G T z := by
    unfold argument
    rw [Complex.ofReal_neg,neg_smul,neg_smul,neg_sub_neg,← neg_sub,smul_neg]
  rw [firstCorrection,h,angularP_neg,neg_div,firstCorrection]

/-! ## Deterministic trace conditions on the segment -/

/-- The direction, probe and covariance trace tests needed at one
point of the segment. The cubic correction is retained explicitly. -/
def CenterData (X G : Mat d) (T : ℝ) (z : ℂ) (p e : ℝ) : Prop :=
  let A := argument X G T z
  let W := precision (realPrecision X G T z) (imagPrecision X z)
  (realPrecision X G T z).PosDef ∧
  ‖firstCorrection X G T z‖ ≤ e ∧
  ∃ (S H Y : CMat d) (r a b : ℝ), W*S = 1 ∧
    ScalarBounds S (rowScale d*T) (radialCenter d) p e ∧
    TraceBounds A H Y T r a b ∧
    |T^2/2*varianceGap G| +
      ‖(quarticLog A T + radialShift d T) - angularJ A T - firstCorrection X G T z‖ +
      (a+b+16*((d:ℝ)*r^3*‖Y‖^2))/2 ≤ e^2

private theorem CenterData.exponent {X G : Mat d} {T p e : ℝ} {z w : ℂ}
    (h : CenterData X G T z p e) (hd : 0 < d)
    (hw : angularJ (argument X G T z) T = w + (T^2/2*varianceGap G:ℝ)) :
    ‖baseExponent X G T z - w - firstCorrection X G T z‖ ≤ e^2 ∧
    ‖1 - precision (realPrecision X G T z) (imagPrecision X z)‖ < 1/2 := by
  obtain ⟨_,_,S,H,Y,r,a,b,_,_,ht,hb⟩ := h
  refine ⟨le_trans ?_ hb,?_⟩
  · let A := argument X G T z
    let L := quarticLog A T + radialShift d T
    let P := firstCorrection X G T z
    have hh : baseExponent X G T z - w - P =
        (((T^2/2*varianceGap G:ℝ):ℂ) + (L-angularJ A T-P)) + (baseExponent X G T z-L) := by
      unfold A; rw [hw]; ring
    rw [hh]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) (baseExponent_bound hd ht))
    rw [Complex.norm_real,Real.norm_eq_abs]
  rw [argument_precision hd,ht.argument_eq,add_sub_right_comm]
  exact ht.total.trans_lt ht.small

private theorem exp_linear_bound {v w P : ℂ} {e : ℝ}
    (hw : w.re ≤ 1/2) (hp : ‖P‖ ≤ e) (he : e ≤ 1/3) (hu : ‖v-w-P‖ ≤ e^2) :
    Real.exp v.re ≤ Real.exp 2 ∧
    ‖Complex.exp v - Complex.exp w * (1+P)‖ ≤ Real.exp 2 * (5*e^2) := by
  have he0 := (norm_nonneg _).trans hp
  have hs : ‖v-w‖ ≤ 2*e := (norm_le_norm_sub_add _ P).trans ((add_le_add hu hp).trans
    (by nlinarith))
  have hr := (Complex.re_le_norm _).trans hs
  rw [Complex.sub_re] at hr
  refine ⟨Real.exp_le_exp.mpr (by linarith),?_⟩
  rw [show Complex.exp v = Complex.exp w * Complex.exp (v-w) by
    rw [← Complex.exp_add,add_sub_cancel],← mul_sub,norm_mul,Complex.norm_exp]
  refine mul_le_mul (Real.exp_le_exp.mpr (by linarith)) ?_ (norm_nonneg _) (Real.exp_pos _).le
  rw [show Complex.exp (v-w) - (1+P) = Complex.exp (v-w)-1-(v-w)+(v-w-P) by ring]
  have ht := Complex.norm_exp_sub_one_sub_id_le (show ‖v-w‖ ≤ 1 by linarith)
  exact (norm_add_le _ _).trans ((add_le_add (ht.trans (pow_le_pow_left₀
    (norm_nonneg _) hs 2)) hu).trans_eq (by ring))

private theorem CenterData.normalizer {X G : Mat d} {T p e : ℝ} {z w : ℂ}
    (h : CenterData X G T z p e) (hd : 0 < d)
    (hw : angularJ (argument X G T z) T = w + (T^2/2*varianceGap G:ℝ))
    (hle : w.re ≤ 1/2) (hz : z.im = 0) :
    rowNormalizer X G T z.re ≤ Real.exp 2 := by
  obtain ⟨hi,hn⟩ := h.exponent hd hw
  obtain ⟨hA,hp,S,H,Y,r,a,b,_,hc,_⟩ := h
  have h0 : imagPrecision X z = 0 := by simp [imagPrecision,hz]
  rw [rowNormalizer_eq,← Complex.norm_exp (tiltConstant _ _ _ _)]
  have hu := (exp_linear_bound hle hp hc.small hi).1
  rw [← Complex.norm_exp,baseExponent,Complex.exp_add,norm_mul,
    ← gaussianTransform_traceSeries hA (show (imagPrecision X z).IsHermitian by
      rw [h0]; exact Matrix.isHermitian_zero) hn,h0] at hu
  exact hu

private theorem CenterData.center {X G : Mat d} {T p e : ℝ} {z w : ℂ}
    (h : CenterData X G T z p e) (hd : 0 < d) (hX : X.IsHermitian)
    (hw : angularJ (argument X G T z) T = w + (T^2/2*varianceGap G:ℝ))
    (hle : w.re ≤ 1/2) (hnorm : rowNormalizer X G T z.re ≤ Real.exp 2)
    (htail : Real.exp (-(p^2/32000)) ≤ e^2) :
    ‖rowTilt X G T z - Complex.exp w * (1+firstCorrection X G T z)‖ ≤
      Real.exp 2 * (62*e^2) := by
  obtain ⟨hi,hn⟩ := h.exponent hd hw
  obtain ⟨hA,hp,S,H,Y,r,a,b,hs,hc,_⟩ := h
  obtain ⟨hv,h1⟩ := exp_linear_bound hle hp hc.small hi
  let v := baseExponent X G T z
  let c := radialCoefficient S (rowScale d*T) (radialCenter d)
  have ht2 : Real.exp (-p^2/2) ≤ e^2 := (Real.exp_le_exp.mpr (by linarith [sq_nonneg p])).trans htail
  have ht4 : Real.exp (-p^2/4) ≤ e^2 := (Real.exp_le_exp.mpr (by linarith [sq_nonneg p])).trans htail
  have hu : e^3 ≤ e^2 := by nlinarith [mul_le_mul_of_nonneg_right hc.small (sq_nonneg e)]
  have he := (norm_nonneg _).trans hp
  have h2 : ‖Complex.exp v * (1+c) - Complex.exp v‖ ≤ Real.exp 2 * (2*e^2) := by
    rw [mul_add,mul_one,add_sub_cancel_left,norm_mul,Complex.norm_exp]
    exact mul_le_mul hv (radialCoefficient_bound hc) (norm_nonneg _) (Real.exp_pos _).le
  have h3 : ‖rowTilt X G T z - Complex.exp v * (1+c)‖ ≤ Real.exp 2 * (55*e^2) := by
    have h := rowTilt_corrected hd X G T z hX hA hn hs hc
    rw [← rowNormalizer_eq] at h
    exact h.trans ((add_le_add
      (mul_le_mul hnorm (show 2*Real.exp (-p^2/2) ≤ 2*e^2 by linarith) (by positivity)
        (Real.exp_pos _).le)
      (mul_le_mul hv (show 32*e^3 + 21*Real.exp (-p^2/4) ≤ 53*e^2 by linarith)
        (by positivity) (Real.exp_pos _).le)).trans_eq (by ring))
  exact (norm_sub_le_norm_sub_add_norm_sub _ (Complex.exp v * (1+c)) _).trans
    ((add_le_add h3 ((norm_sub_le_norm_sub_add_norm_sub _ (Complex.exp v) _).trans
      (add_le_add h2 h1))).trans_eq (by ring))

/-! ## Uniform approximation including the high frequencies -/

/-- Segment hypotheses for a fixed time and choice of sign. The
imaginary part of the Fourier variable only ranges from −p to p. -/
structure SegmentData (X G : Mat d) (T p e σ : ℝ) : Prop where
  real_norm : ‖1-realPrecision X G (σ*T) σ‖ ≤ 1/2
  center : ∀ u : ℝ, |u| ≤ p → CenterData X G (σ*T) (σ*line u) p e

private theorem signed_tail {s u p e : ℝ} (hs : 0 ≤ s) (hu : p ≤ |u|) (hp : 0 ≤ p)
    (ht : Real.exp (-(p^2/32000)) ≤ e^2) :
    ‖leading s u‖ ≤ Real.exp 2 * e^2 := by
  rw [leading_norm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (Real.exp_pos 2).le)
  rw [← Real.exp_add,Real.exp_le_exp]
  have h := pow_le_pow_left₀ hp hu 2
  rw [sq_abs] at h
  linarith [sq_nonneg p]

/-- The error is uniform for every real frequency, so no estimates
on a Fourier inversion integral are needed beyond this step.
Paper: Successive sections, Section 4, odd cancellation before (7). -/
theorem signed_segment (hd : 0 < d) (X G : Mat d)
    (hX : X.IsSymm) (hG : G.IsSymm) (hx : ‖ofMat X‖ = d)
    (hop : ‖X‖ ≤ 10*Real.sqrt d) {T s p e σ : ℝ}
    (hσ : σ^2 = 1) (hs : 0 ≤ s) (hv : T*frobInner X G/(d:ℝ)^2 = s)
    (hp : 0 ≤ p) (hdp : p^2 ≤ d) (hT : 2*|T| * p ≤ p*Real.sqrt d)
    (ht : Real.exp (-(p^2/32000)) ≤ e^2) (h : SegmentData X G T p e σ)
    (u : ℝ) :
    ‖rowTilt X G (σ*T) (σ*line u) -
      (leading s u + if |u| ≤ p then leading s u * firstCorrection X G (σ*T) (σ*line u)
        else 0)‖ ≤ Real.exp 2 * (62*e^2) := by
  let z := fun y => (σ:ℂ)*line y
  have hre (y : ℝ) : (z y).re = σ := by simp [z,line]
  have him (y : ℝ) : (z y).im = σ*y := by simp [z,line]
  have h0 := h.center 0 (by simpa using hp)
  have hw := angularJ_signed hd X G T s 0 σ hX hG hx hv hσ
  have hn := h0.normalizer hd hw (gaussianLog_le hs 0) (by rw [him,mul_zero])
  rw [show (z 0).re = (z u).re by rw [hre,hre]] at hn
  have hX' := isHermitian_iff_isSymm.mpr hX
  split_ifs with hu
  · have hj := angularJ_signed hd X G T s u σ hX hG hx hv hσ
    have ha := (h.center u hu).center hd hX' hj (gaussianLog_le hs u) hn ht
    rw [mul_add,mul_one] at ha
    exact ha
  have he (t : ℝ) : realPrecision X G (σ*T) (z t) = realPrecision X G (σ*T) σ := by
    rw [realPrecision,hre,realPrecision,Complex.ofReal_re]
  have hA := h0.1
  rw [he 0,← he u] at hA
  have hσ' : |σ| = 1 := (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs,hσ,one_pow])
  have hf := rowTilt_frequency hd X G (σ*T) (z u) hX' hx hop hA (by rw [he]; exact h.real_norm)
    hp hdp (by rw [him,abs_mul,hσ',one_mul]; exact (not_le.mp hu).le) hp
    (by rw [abs_mul,hσ',one_mul];exact hT)
  have htail : Real.exp (-p^2/2) ≤ e^2 := (Real.exp_le_exp.mpr (by linarith [sq_nonneg p])).trans ht
  have h2 := hf.trans (mul_le_mul hn
    (show Real.exp (-(p^2/32000)) + 2*Real.exp (-p^2/2) ≤ 3*e^2 by linarith)
    (by positivity) (Real.exp_pos _).le)
  rw [add_zero]
  refine (norm_sub_le _ _).trans ((add_le_add h2
    (signed_tail hs (not_le.mp hu).le hp ht)).trans ?_)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith [sq_nonneg e]) (Real.exp_pos _).le

end RowVariation

namespace PilotWidth
open RowVariation

variable {d : ℕ} (K : SectionCone (MatE d))

/-! ## Cancellation in the pair of projection tests -/

/-- Deterministic tests for a probe retained during Fourier inversion. -/
def GoodSegment (x : MatE d) (T p e : ℝ) : Prop :=
  let X := endpointMatrix K x
  let G := symPart (toMat x)
  0 < ‖K.proj x‖ ∧ ‖X‖ ≤ 10*Real.sqrt d ∧
    ∀ t ∈ Ioc (0:ℝ) T, SegmentData X G t p e 1 ∧ SegmentData X G t p e (-1)

theorem pairedPart_segment (hd : 0 < d) (x : MatE d)
    (hk : (toMat (K.proj x)).IsSymm) {T p e : ℝ}
    (hp : 0 ≤ p) (hdp : p^2 ≤ d) (hT : 0 < T) (ht : 2*T ≤ Real.sqrt d)
    (htail : Real.exp (-(p^2/32000)) ≤ e^2) (h : GoodSegment K x T p e) :
    let r := probeRadius K x
    |(∫ t in Ioc 0 T, pairedPart K x t) - 1/2| ≤
      Real.exp 2 * (62*e^2)*(r*T) + 2*Real.exp (-(r*T)^2/2)/(r*T)^2 := by
  intro r
  let X := endpointMatrix K x
  let G := symPart (toMat x)
  let P := fun (s u : ℝ) => if |u| ≤ p then leading s u * firstCorrection X G (s/r) (line u) else 0
  obtain ⟨hn,hop,ha⟩ := h
  have hD : 0 < (d:ℝ) := by exact_mod_cast hd
  have hr : 0 < r := by unfold r probeRadius;positivity
  have hG := isHermitian_iff_isSymm.mp (symPart_isHermitian (toMat x))
  have hb (s) (hs : s ∈ Ioc (0:ℝ) (r*T)) :
      s/r ∈ Ioc (0:ℝ) T ∧ 2*|s/r| * p ≤ p*Real.sqrt d ∧ s/r*frobInner X G/(d:ℝ)^2 = s := by
    have hu := div_pos hs.1 hr
    have hl : s/r ≤ T := (div_le_iff₀ hr).mpr (by rw [mul_comm]; exact hs.2)
    refine ⟨⟨hu,hl⟩,?_,?_⟩
    · rw [abs_of_pos hu,mul_comm _ p]
      exact mul_le_mul_of_nonneg_left (by linarith) hp
    unfold X G r probeRadius
    rw [endpoint_inner K x hk]
    field_simp
  apply pairedPart_drift K hd x hn hT P
  · intro s hs u
    obtain ⟨hu,hl,hv⟩ := hb s hs
    have hc := signed_segment hd X G (hk.smul _) hG (endpoint_norm K x hn) hop
      (by norm_num : (1:ℝ)^2=1) hs.1.le hv hp hdp hl htail (ha _ hu).1 u
    simp only [one_mul,Complex.ofReal_one] at hc
    exact hc
  intro s hs u
  obtain ⟨hu,hl,hv⟩ := hb s hs
  have hc := signed_segment hd X G (hk.smul _) hG (endpoint_norm K x hn) hop
    (by norm_num : (-1:ℝ)^2=1) hs.1.le hv hp hdp hl htail (ha _ hu).2 u
  simp only [neg_one_mul,Complex.ofReal_neg,Complex.ofReal_one,firstCorrection_neg,mul_neg] at hc
  unfold P
  split_ifs at hc ⊢ <;> simpa only [sub_eq_add_neg,neg_zero] using hc

end PilotWidth
end EllipsoidFitting.CriticalCLT
