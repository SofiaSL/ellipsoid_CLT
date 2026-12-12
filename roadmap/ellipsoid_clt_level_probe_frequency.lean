import roadmap.ellipsoid_clt_level_probe_direction

/-!
# Fourier tails when the operator cap is relaxed

It suffices to bound the operator norm of the direction by a constant
times the reciprocal cutoff. The Frobenius lower bound for the
imaginary part still applies at the same threshold. This yields a
uniform cubic approximation on the full Fourier line.
-/

noncomputable section
open Real Matrix Set
open scoped Matrix Matrix.Norms.L2Operator
namespace EllipsoidFitting.CriticalCLT.Level.Free
open TighterWindow Spectral RowVariation

variable {d : ℕ} {K : SectionCone (MatE d)} {g v : MatE d} {X : Mat d}
variable {η b r t s a T : ℝ} {z : ℂ}

open MeasureTheory ProbabilityTheory
open private RowVariation.imaginary_frob RowVariation.op_one RowVariation.rowScale_sq
  RowVariation.decay_arithmetic from roadmap.ellipsoid_clt_row_frequency

/-! ## High frequency damping -/

private theorem imaginary {p : ℝ} (hd : 0 < d) (hp : 0 < p) (hdp : p^2 ≤ d)
    (hx : ‖X‖ ≤ 10*d/p) (ht : 2 * |T| * |s| ≤ |z.im| * Real.sqrt d) :
    ‖imagPrecision X z - (2*(RowVariation.rowScale d*T)*s) • (1:Mat d)‖^2 ≤ 242*z.im^2/p^2 := by
  have hq : 0 ≤ RowVariation.rowScale d := by unfold RowVariation.rowScale;positivity
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hD : √d*p ≤ d := (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hdp)
    (Real.sqrt_nonneg _)).trans_eq (by rw [← sq,sq_sqrt hd'.le])
  have hu : ‖imagPrecision X z - (2*(RowVariation.rowScale d*T)*s) • (1:Mat d)‖ * p ≤
      22 * RowVariation.rowScale d * |z.im| * d := by
    refine (mul_le_mul_of_nonneg_right (norm_sub_le _ _) hp.le).trans ?_
    rw [imagPrecision,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
    simp only [abs_mul,abs_neg,abs_of_nonneg hq,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have h1 := mul_le_mul_of_nonneg_left ((le_div_iff₀ hp).mp hx)
      (by positivity : 0 ≤ 2*RowVariation.rowScale d * |z.im|)
    have h2 := mul_le_mul_of_nonneg_left (RowVariation.op_one (d := d))
      (by positivity : 0 ≤ 2*(RowVariation.rowScale d * |T|) * |s| *p)
    linarith only [h1,h2,mul_le_mul_of_nonneg_left ht (show 0 ≤ RowVariation.rowScale d*p by positivity),
      mul_le_mul_of_nonneg_left hD (show 0 ≤ RowVariation.rowScale d*|z.im| by positivity),
      show 0 ≤ RowVariation.rowScale d * |z.im| * d by positivity]
  rw [le_div_iff₀ (by positivity),← mul_pow]
  refine (pow_le_pow_left₀ (by positivity) hu 2).trans ?_
  have h := RowVariation.rowScale_sq hd
  rw [mul_pow] at h
  rw [mul_pow,mul_pow,mul_pow,sq_abs]
  exact le_of_eq (by linear_combination 484*z.im^2*h)

private theorem damping (hd : 0 < d) {A : Mat d} (hA : A.PosDef)
    (ha : ‖1-A‖ ≤ 1/2) (hX : X.IsHermitian) (hf : ‖ofMat X‖ = d)
    {p : ℝ} (hx : ‖X‖ ≤ 10*d/p) (hp : 0 < p) (hdp : p^2 ≤ d) (hu : p ≤ |z.im|)
    (ht : 2 * |T| * |s| ≤ |z.im| * Real.sqrt d) :
    ‖gaussianTransform A (imagPrecision X z - (2*(RowVariation.rowScale d*T)*s) • (1:Mat d))‖ ≤
      ‖gaussianTransform A 0‖ * Real.exp (-(p^2/32000)) := by
  refine (gaussianTransform_decay hA (shifted_imaginary_hermitian hX z _) ha).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (RowVariation.decay_arithmetic
    hp.le hu (by positivity : 0 < p^2) le_rfl (RowVariation.imaginary_frob hd hf ht)
      (imaginary hd hp hdp hx ht)))) (norm_nonneg _)

private theorem frequency {p : ℝ} (hd : 0 < d) (X G : Mat d) (T : ℝ) (z : ℂ)
    (hX : X.IsHermitian) (hf : ‖ofMat X‖ = d) (hx : ‖X‖ ≤ 10*d/p)
    (hA : (realPrecision X G T z).PosDef) (ha : ‖1-realPrecision X G T z‖ ≤ 1/2)
    {R : ℝ} (hp : 0 < p) (hdp : p^2 ≤ d) (hu : p ≤ |z.im|) (hR : 0 ≤ R)
    (ht : 2 * |T| * R ≤ p * Real.sqrt d) :
    ‖RowVariation.rowTilt X G T z‖ ≤ rowNormalizer X G T z.re *
      (Real.exp (-(p^2/32000)) + 2*Real.exp (-R^2/2)) := by
  let A := realPrecision X G T z
  let q := RowVariation.rowScale d*T
  let f := fun s : ℝ => Complex.exp (-Complex.I * (q*RowVariation.radialCenter d*s:ℝ)) *
        gaussianTransform A (imagPrecision X z - (2*q*s) • (1:Mat d))
  let M := ‖gaussianTransform A 0‖
  let μ := gaussianReal 0 1
  have hc (s) (hs : s ∈ Icc (-R) R) : ‖f s‖ ≤ M * Real.exp (-(p^2/32000)) := by
    have hu' : 2 * |T| * |s| ≤ |z.im| * Real.sqrt d :=
      (mul_le_mul_of_nonneg_left (abs_le.mpr hs) (by positivity : 0 ≤ 2 * |T|)).trans
        (ht.trans (mul_le_mul_of_nonneg_right hu (by positivity)))
    simp only [f,norm_mul,Complex.norm_exp,Complex.mul_re,Complex.neg_re,Complex.I_re,
      neg_zero,zero_mul,Complex.ofReal_im,mul_zero,sub_zero,Real.exp_zero,one_mul]
    exact damping hd hA ha hX hf hx hp hdp hu hu'
  have hm : ‖∫ s in Icc (-R) R, f s ∂μ‖ ≤ M * Real.exp (-(p^2/32000)) := by
    refine (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) hc).trans ?_
    exact mul_le_of_le_one_right (by unfold M;positivity)
      ((measureReal_mono (subset_univ _)).trans_eq probReal_univ)
  have hh := scalar_transform_tail hA (imagPrecision X z) q (RowVariation.radialCenter d) hR
  rw [RowVariation.rowTilt_scalar hd X G T z hA,norm_mul,Complex.norm_exp,rowNormalizer_eq]
  change _ * ‖∫ s, f s ∂μ‖ ≤ _ * M * _
  rw [mul_assoc, mul_add M, add_comm (M * _)]
  exact mul_le_mul_of_nonneg_left ((norm_le_norm_sub_add _ _).trans (add_le_add hh hm))
    (Real.exp_pos _).le


/-! ## Collecting the signed corrections -/

open private RowVariation.CenterData.normalizer RowVariation.gaussianLog_le
  RowVariation.angularJ_signed RowVariation.CenterData.exponent RowVariation.exp_linear_bound
  from roadmap.ellipsoid_clt_row_signed
open private RowVariation.linearize_exp from roadmap.ellipsoid_clt_row_even

namespace Direction

variable (h : Direction K g v X η b r t)
include h

theorem correction_inner (ht : |tilt d T| ≤ log d*η) (hz : ‖z‖ ≤ 2*log d) :
    ‖RowVariation.evenCorrection X (symPart (toMat g)) T z/d‖ ≤ 2*(log d^6*b)^2 := by
  obtain ⟨hp,hr⟩ := h.angular_inner ht hz
  rw [correction_eq h.hd]
  refine (norm_add_le _ _).trans ((add_le_add hr ?_).trans
    (show (log d^6*b)^2+(log d^6*b)^2 ≤ 2*(log d^6*b)^2 by ring_nf;exact le_rfl))
  rw [norm_div,norm_pow,Complex.norm_ofNat]
  exact (div_le_self (by positivity) (by norm_num)).trans (pow_le_pow_left₀ (norm_nonneg _) hp 2)

theorem correction_bound (ht : |tilt d T| ≤ log d*η) (hz : ‖z‖ ≤ 2*log d) :
    ‖RowVariation.evenCorrection X (symPart (toMat g)) T z/d‖ ≤ 2*(log d^6*t)^2 := by
  obtain ⟨hp,hr⟩ := h.angular_small ht hz
  rw [correction_eq h.hd]
  refine (norm_add_le _ _).trans ((add_le_add hr ?_).trans
    (show (log d^6*t)^2+(log d^6*t)^2 ≤ 2*(log d^6*t)^2 by ring_nf;exact le_rfl))
  rw [norm_div,norm_pow,Complex.norm_ofNat]
  exact (div_le_self (by positivity) (by norm_num)).trans (pow_le_pow_left₀ (norm_nonneg _) hp 2)

private theorem central_error {w : ℂ} (ht : |tilt d T| ≤ log d*η) (hz : ‖z‖ ≤ 2*log d)
    (hp : 64000 ≤ log d)
    (hw : angularJ (argument X (symPart (toMat g)) T z) T =
      w + (T^2/2*varianceGap (symPart (toMat g)):ℝ)) (hle : w.re ≤ 1/2)
    (hnorm : rowNormalizer X (symPart (toMat g)) T z.re ≤ Real.exp 2) :
    let G := symPart (toMat g)
    let e := log d^6*t
    ‖RowVariation.rowTilt X G T z - Complex.exp w*(1+(T^2/2*varianceGap G:ℝ)+
      RowVariation.evenCorrection X G T z/d + RowVariation.firstCorrection X G T z)‖ ≤ Real.exp 2*(100*e^3) := by
  intro G e
  let A := argument X G T z
  let b := ((T^2/2*varianceGap G:ℝ):ℂ)
  have hi := (RowVariation.CenterData.exponent (h.center ht hz) h.hd hw).1
  have hu := (RowVariation.exp_linear_bound hle (h.center ht hz).2.1 h.bound.small hi).1
  have hb : ‖b‖ ≤ e^2 := by
    rw [show b = _ from rfl,Complex.norm_real,Real.norm_eq_abs]
    exact h.variance ht
  have hP := (h.angular_small ht hz).1
  have he : 0 ≤ e := (norm_nonneg _).trans hP
  have hm : e ≤ 1/3 := h.bound.small_six
  have hj : Real.exp (angularJ A T).re ≤ Real.exp 2 := by
    have h1 : angularJ A T = w + b := hw
    rw [h1,Complex.add_re,Real.exp_le_exp]
    nlinarith [(Complex.re_le_norm b).trans hb]
  have hx : Real.exp (-(log d^2/32000)) ≤ e^3 := h.bound.tail hp
  have h2 : Real.exp (-log d^2/2) ≤ e^3 :=
    (Real.exp_le_exp.mpr (by linarith [sq_nonneg (log d)])).trans hx
  have h4 : Real.exp (-log d^2/4) ≤ e^3 :=
    (Real.exp_le_exp.mpr (by linarith [sq_nonneg (log d)])).trans hx
  have hc : ‖RowVariation.rowTilt X G T z-centralApprox A T‖ ≤ Real.exp 2*(91*e^3) := by
    have h0 := h.expansion ht hz
    dsimp only at h0
    rw [← rowNormalizer_eq] at h0
    exact h0.trans ((add_le_add (add_le_add
      (mul_le_mul hnorm (show 2*Real.exp (-log d^2/2) ≤ 2*e^3 by linarith) (by positivity)
        (Real.exp_pos _).le)
      (mul_le_mul hu (show 34*e^3 + 21*Real.exp (-log d^2/4) ≤ 55*e^3 by linarith)
        (by positivity) (Real.exp_pos _).le))
      (mul_le_mul_of_nonneg_right hj (show 0 ≤ 32*e^3 by positivity))).trans
      (by linarith only [show 0 ≤ Real.exp 2*e^3 by positivity]))
  have hf := RowVariation.linearize_exp hle hm hb hP (h.correction_bound ht hz)
  have heq : centralApprox A T = Complex.exp (w+b) *
      (1+RowVariation.firstCorrection X G T z + RowVariation.evenCorrection X G T z/d) := by
    rw [centralApprox,show angularJ A T = w+b from hw]
    rfl
  rw [heq] at hc
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add hc hf).trans
    (by linarith only [show 0 ≤ Real.exp 2*e^3 by positivity]))

/-! ## One estimate over the entire Fourier line -/

theorem even_segment {σ : ℝ} (hσ : σ^2 = 1) (hs : 0 ≤ s)
    (hx : ‖ofMat X‖ = d) (hv : T*frobInner X (symPart (toMat g))/(d:ℝ)^2 = s)
    (hp : 64000 ≤ log d) (hdp : log d^2 ≤ d) (ht : |tilt d (σ*T)| ≤ log d*η)
    (u : ℝ) :
    let G := symPart (toMat g)
    let z := (σ:ℂ)*line u
    let e := log d^6*t
    ‖RowVariation.rowTilt X G (σ*T) z - (if |u| ≤ log d then leading s u *
      (1+(T^2/2*varianceGap G:ℝ)+RowVariation.evenCorrection X G (σ*T) z/d +
        RowVariation.firstCorrection X G (σ*T) z) else 0)‖ ≤ Real.exp 2*(100*e^3) := by
  intro G z e
  let f := fun u => (σ:ℂ)*line u
  have hre (v : ℝ) : (f v).re = σ := by simp [f,line]
  have him : z.im = σ*u := by simp [z,line]
  have hσ' : |σ| = 1 := (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs,hσ,one_pow])
  have hz (a : ℝ) (ha : |a| ≤ log d) : ‖f a‖ ≤ 2*log d := by
    rw [show f a = _ from rfl,norm_mul,Complex.norm_real,Real.norm_eq_abs,hσ',one_mul]
    refine (norm_add_le (1:ℂ) (a*Complex.I)).trans ?_
    rw [norm_one,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    linarith
  have hG := isHermitian_iff_isSymm.mp (symPart_isHermitian (toMat g))
  have hX := isHermitian_iff_isSymm.mp h.hermitian
  have hw (a : ℝ) := RowVariation.angularJ_signed h.hd X G T s a σ hX hG hx hv hσ
  have hz0 := hz 0 (by rw [abs_zero];linarith)
  have hn := RowVariation.CenterData.normalizer (h.center ht hz0) h.hd (hw 0)
    (RowVariation.gaussianLog_le hs _) (by simp [f,line])
  rw [show (f 0).re = (f u).re by rw [hre,hre]] at hn
  split_ifs with hu
  · have hi := h.central_error ht (hz u hu) hp (hw u) (RowVariation.gaussianLog_le hs _) hn
    rw [mul_pow σ,hσ,one_mul] at hi
    exact hi
  have hr : realPrecision X G (σ*T) z = realPrecision X G (σ*T) (f 0) := by
    rw [realPrecision,show z.re = σ from hre u,realPrecision,hre]
  obtain ⟨h1,h2⟩ := h.real_bound ht hz0
  have ht' : 2*|σ*T| *log d ≤ log d*√d := by
    have hd := h.dim
    unfold Spectral.tilt at ht
    rw [abs_div,abs_neg,abs_of_pos (by positivity : 0 < √d),div_le_iff₀ (by positivity)] at ht
    rw [mul_comm _ (log d)]
    exact mul_le_mul_of_nonneg_left (by
      linarith only [ht,mul_le_mul_of_nonneg_right h.tiny (Real.sqrt_nonneg d),Real.sqrt_nonneg d]) h.ppos.le
  have hf := frequency h.hd X G (σ*T) z h.hermitian hx h.cap (hr.symm ▸ h2)
    (by rw [hr];exact h1) h.ppos hdp (by rw [him,abs_mul,hσ',one_mul];exact (not_le.mp hu).le)
    h.ppos.le ht'
  have hh : Real.exp (-(log d^2/32000)) ≤ e^3 := h.bound.tail hp
  have ha : Real.exp (-log d^2/2) ≤ e^3 :=
    (Real.exp_le_exp.mpr (by linarith [sq_nonneg (log d)])).trans hh
  rw [sub_zero]
  exact hf.trans (mul_le_mul hn (by linarith [Real.exp_pos (-(log d^2/32000))])
    (by positivity) (Real.exp_pos _).le)

end Direction

end EllipsoidFitting.CriticalCLT.Level.Free
