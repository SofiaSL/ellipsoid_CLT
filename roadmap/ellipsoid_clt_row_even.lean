import roadmap.ellipsoid_clt_row_sharp

/-!
# The even signed transform to third-order accuracy

The quadratic fluctuation of the probe norm is kept explicitly.
Extracting it from the leading exponential leaves the angular correction
polynomial and an odd term canceled by the opposite row sign.
-/

noncomputable section
open Real Matrix Set
open scoped Matrix Matrix.Norms.L2Operator
namespace EllipsoidFitting.CriticalCLT
open TighterWindow RowVariation

namespace RowVariation

variable {d : ℕ}

/-! ## Removing the fluctuation from the leading exponential -/

def evenCorrection (X G : Mat d) (T : ℝ) (z : ℂ) :=
  let A := argument X G T z
  angularR A T + (angularP A T)^2/2

theorem evenCorrection_neg (X G : Mat d) (T : ℝ) (z : ℂ) :
    evenCorrection X G (-T) (-z) = evenCorrection X G T z := by
  have h : argument X G (-T) (-z) = -argument X G T z := by
    unfold argument
    rw [Complex.ofReal_neg,neg_smul,neg_smul,neg_sub_neg,← neg_sub,smul_neg]
  simp only [evenCorrection,h,angularR_neg,angularP_neg,neg_sq]

theorem correction_eq (hd : 0 < d) (X G : Mat d) (T : ℝ) (z : ℂ) :
    evenCorrection X G T z/d = angularR (argument X G T z) T/d +
      (firstCorrection X G T z)^2/2 := by
  have hs : (√d:ℂ)^2 = d := by rw [← Complex.ofReal_pow,sq_sqrt (by positivity)];norm_cast
  have hn : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [evenCorrection,firstCorrection,div_pow,hs]
  ring

private theorem linearize_exp {w v P C : ℂ} {e : ℝ} (hw : w.re ≤ 1/2)
    (he : e ≤ 1/3) (hv : ‖v‖ ≤ e^2) (hp : ‖P‖ ≤ e) (hc : ‖C‖ ≤ 2*e^2) :
    ‖Complex.exp (w+v)*(1+P+C) - Complex.exp w*(1+v+C+P)‖ ≤ Real.exp 2*(6*e^3) := by
  have h0 := (norm_nonneg _).trans hp
  have ha : ‖1+P+C‖ ≤ 2 := (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add (le_of_eq norm_one) hp)) hc).trans (by nlinarith))
  have hb : ‖P+C‖ ≤ 2*e := (norm_add_le _ _).trans ((add_le_add hp hc).trans (by nlinarith))
  have hi := Complex.norm_exp_sub_one_sub_id_le (hv.trans (by nlinarith : e^2 ≤ 1))
  rw [Complex.exp_add,mul_assoc,← mul_sub,norm_mul,Complex.norm_exp]
  refine mul_le_mul (Real.exp_le_exp.mpr (by linarith)) ?_ (norm_nonneg _) (Real.exp_pos _).le
  rw [show Complex.exp v*(1+P+C)-(1+v+C+P) =
      (Complex.exp v-1-v)*(1+P+C)+v*(P+C) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  refine (add_le_add (mul_le_mul (hi.trans (pow_le_pow_left₀ (norm_nonneg _) hv 2)) ha
    (norm_nonneg _) (by positivity)) (mul_le_mul hv hb (norm_nonneg _) (by positivity))).trans ?_
  linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ e^3 by positivity),
    show 0 ≤ e^3 by positivity]

end RowVariation

namespace Spectral

variable {d : ℕ} {K : SectionCone (MatE d)} {g v : MatE d} {X : Mat d} {η T s u : ℝ} {z : ℂ}

open private RowVariation.gaussianLog RowVariation.gaussianLog_le RowVariation.angularJ_signed
  RowVariation.CenterData.exponent RowVariation.CenterData.normalizer RowVariation.exp_linear_bound
  from roadmap.ellipsoid_clt_row_signed

theorem ProbeScale.tail (h : ProbeScale d (log d) η) (hp : 64000 ≤ log d) :
    Real.exp (-(log d^2/32000)) ≤ (log d^6*η)^3 := by
  have hd := h.dim
  have hv := h.pos
  have h1 : Real.exp (-(log d^2/32000)) ≤ 1/(d:ℝ)^2 := by
    rw [one_div,← Real.exp_log (by positivity : 0 < (d:ℝ)^2),← Real.exp_neg,Real.log_pow,
      Real.exp_le_exp]
    norm_num
    nlinarith
  have h2 := mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 6) h.hp) hv.le
  have h3 : 1 ≤ (log d^6*η)*√d := by
    linarith only [h.lower,mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg (d:ℝ))]
  refine h1.trans ((div_le_iff₀ (by positivity)).mpr ?_)
  have hh := one_le_pow₀ (n := 3) h3
  rw [mul_pow,pow_succ (√d) 2,sq_sqrt hd.le] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (by
    rw [sq]
    exact mul_le_mul_of_nonneg_left
      (by rw [sqrt_le_iff];exact ⟨hd.le,by nlinarith [show 1 ≤ (d:ℝ) by exact_mod_cast h.hd]⟩) hd.le) (by positivity))

namespace DirectionData

variable (h : DirectionData K g v X η)
include h

theorem correction_bound (ht : |tilt d T| ≤ log d*η) (hz : ‖z‖ ≤ 2*log d) :
    ‖evenCorrection X (symPart (toMat g)) T z/d‖ ≤ 2*(log d^6*η)^2 := by
  obtain ⟨hp,hr⟩ := h.angular_small ht hz
  rw [correction_eq h.hd]
  refine (norm_add_le _ _).trans ((add_le_add hr ?_).trans
    (show (log d^6*η)^2+(log d^6*η)^2 ≤ 2*(log d^6*η)^2 by ring_nf;exact le_rfl))
  rw [norm_div,norm_pow,Complex.norm_ofNat]
  exact (div_le_self (by positivity) (by norm_num)).trans (pow_le_pow_left₀ (norm_nonneg _) hp 2)

private theorem central_error {w : ℂ} (ht : |tilt d T| ≤ log d*η) (hz : ‖z‖ ≤ 2*log d)
    (hp : 64000 ≤ log d)
    (hw : angularJ (argument X (symPart (toMat g)) T z) T =
      w + (T^2/2*varianceGap (symPart (toMat g)):ℝ)) (hle : w.re ≤ 1/2)
    (hnorm : rowNormalizer X (symPart (toMat g)) T z.re ≤ Real.exp 2) :
    let G := symPart (toMat g)
    let e := log d^6*η
    ‖rowTilt X G T z - Complex.exp w*(1+(T^2/2*varianceGap G:ℝ)+
      evenCorrection X G T z/d + firstCorrection X G T z)‖ ≤ Real.exp 2*(100*e^3) := by
  intro G e
  let A := argument X G T z
  let b := ((T^2/2*varianceGap G:ℝ):ℂ)
  have hi := (RowVariation.CenterData.exponent (h.center ht hz) h.hd hw).1
  have hu := (RowVariation.exp_linear_bound hle (h.center ht hz).2.1 h.small hi).1
  have hb : ‖b‖ ≤ e^2 := by
    rw [show b = _ from rfl,Complex.norm_real,Real.norm_eq_abs]
    exact h.variance_small ht
  have hP := (h.angular_small ht hz).1
  have he : 0 ≤ e := (norm_nonneg _).trans hP
  have hm : e ≤ 1/3 := h.small_six
  have hj : Real.exp (angularJ A T).re ≤ Real.exp 2 := by
    have h1 : angularJ A T = w + b := hw
    rw [h1,Complex.add_re,Real.exp_le_exp]
    nlinarith [(Complex.re_le_norm b).trans hb]
  have hx : Real.exp (-(log d^2/32000)) ≤ e^3 := h.tail hp
  have h2 : Real.exp (-log d^2/2) ≤ e^3 :=
    (Real.exp_le_exp.mpr (by linarith [sq_nonneg (log d)])).trans hx
  have h4 : Real.exp (-log d^2/4) ≤ e^3 :=
    (Real.exp_le_exp.mpr (by linarith [sq_nonneg (log d)])).trans hx
  have hc : ‖rowTilt X G T z-centralApprox A T‖ ≤ Real.exp 2*(91*e^3) := by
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
      (1+firstCorrection X G T z + evenCorrection X G T z/d) := by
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
    let e := log d^6*η
    ‖rowTilt X G (σ*T) z - (if |u| ≤ log d then leading s u *
      (1+(T^2/2*varianceGap G:ℝ)+evenCorrection X G (σ*T) z/d +
        firstCorrection X G (σ*T) z) else 0)‖ ≤ Real.exp 2*(100*e^3) := by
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
  have hf := rowTilt_frequency h.hd X G (σ*T) z h.hermitian hx h.cap (hr.symm ▸ h2)
    (by rw [hr];exact h1) h.ppos.le hdp (by rw [him,abs_mul,hσ',one_mul];exact (not_le.mp hu).le)
    h.ppos.le ht'
  have hh : Real.exp (-(log d^2/32000)) ≤ e^3 := h.tail hp
  have ha : Real.exp (-log d^2/2) ≤ e^3 :=
    (Real.exp_le_exp.mpr (by linarith [sq_nonneg (log d)])).trans hh
  rw [sub_zero]
  exact hf.trans (mul_le_mul hn (by linarith [Real.exp_pos (-(log d^2/32000))])
    (by positivity) (Real.exp_pos _).le)

end DirectionData
end Spectral
end EllipsoidFitting.CriticalCLT
