import roadmap.ellipsoid_clt_level_probe_remainder

/-!
# Uniform central expansion for a direction near the cap

We use the full matrix trace certificate with the mixed remainder
already absorbed. The central and scalar estimates then use the same
uniform expansion as the capped analysis.
-/

noncomputable section
open Real Matrix Set
open scoped Matrix Matrix.Norms.L2Operator
namespace EllipsoidFitting.CriticalCLT.Level.Free
open TighterWindow Spectral RowVariation

variable {d : ℕ} {U Y A : CMat d} {y p η b r t : ℝ}

namespace Data

variable (h : Data U Y y p η b r t)
include h


theorem center_error :
    20000*p*|y|^2 + (‖fourthPart ((y:ℂ) • U + Y) ((y:ℂ)^2)‖ + 10*|y|^2) +
    (3000000000000*p^5*t^3 + 0 + 16*((d:ℝ)*(50*p*r)^3*‖(0:CMat d)‖^2))/2 ≤ (p^20*t)^2 := by
  have hp := h.ppos
  have ht := h.bound.pos
  have hy := pow_le_pow_left₀ (abs_nonneg _) (h.tilt.trans (mul_le_mul_of_nonneg_left h.start hp.le)) 2
  have hu : 3000000000000*p^5 ≤ p^40 := by
    rw [show (40:ℕ) = 35+5 by decide,pow_add]
    exact mul_le_mul_of_nonneg_right
      ((by norm_num : (3000000000000:ℝ) ≤ 32000^35).trans
        (pow_le_pow_left₀ (by norm_num) h.large _)) (by positivity)
  have hh (k : ℕ) (hk : k ≤ 5) := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ h.hp hk) (sq_nonneg t)
  rw [norm_zero]
  linarith only [h.fourth_bound,hy,mul_le_mul_of_nonneg_left hy hp.le,
    mul_le_mul_of_nonneg_right hu (sq_nonneg t),hh 2 (by decide),hh 3 (by decide),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.inner_scale.pos.le h.inner 2)
      (show 0 ≤ p^5 by positivity),
    mul_le_mul_of_nonneg_left h.bound.upper (show 0 ≤ p^5*t^2 by positivity),
    show 0 ≤ p^5*t^2 by positivity]

end Data

/-! ## The test and the covariance -/

variable {d : ℕ} {K : SectionCone (MatE d)} {g v : MatE d} {X : Mat d}
variable {η b r t s a T : ℝ} {z : ℂ}

structure Direction (K : SectionCone (MatE d)) (g v : MatE d) (X : Mat d)
    (η b r t : ℝ) : Prop extends Scales d (log d) η b r t where
  pure : PurePowers g
  normalized : X = (d:ℝ) • toMat v
  hermitian : X.IsHermitian
  cap : ‖X‖ ≤ 10*d/log d
  probe : ∀ {T : ℝ} {z : ℂ}, |tilt d T| ≤ log d*η → ‖z‖ ≤ 2*log d →
    Data (complexProbe g) (complexTest v z) (tilt d T) (log d) η b r t

namespace Direction

variable (h : Direction K g v X η b r t)
include h

theorem precision_eq (T : ℝ) (z : ℂ) :
    1 - precision (realPrecision X (symPart (toMat g)) T z) (imagPrecision X z) =
      probeShift (complexProbe g) (tilt d T) + complexTest v z := by
  rw [argument_precision h.hd,precision_argument h.hd h.normalized,precisionShift_tilt,probeShift]
  abel

theorem real_bound (ht : |tilt d T| ≤ log d*η) (hz : ‖z‖ ≤ 2*log d) :
    ‖1-realPrecision X (symPart (toMat g)) T z‖ ≤ 1/2 ∧
      (realPrecision X (symPart (toMat g)) T z).PosDef := by
  have ha : (realPrecision X (symPart (toMat g)) T z).IsHermitian :=
    (isHermitian_one.smul (IsSelfAdjoint.all _)).sub
      (((h.hermitian.smul (IsSelfAdjoint.all _)).sub
        ((symPart_isHermitian _).smul (IsSelfAdjoint.all _))).smul (IsSelfAdjoint.all _))
  have hb : ‖(z.re:ℂ)‖ ≤ 2*log d := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans hz
  have hu := ((h.probe ht hb).total_bound.trans h.outer.radius.le)
  rw [← h.precision_eq,precision,imagPrecision,Complex.ofReal_im,mul_zero,
    zero_smul,map_zero,smul_zero,add_zero,← map_one Complex.ofRealHom.mapMatrix,← map_sub,
    realPrecision,Complex.ofReal_re,← realPrecision,coe_norm_matrix (isHermitian_one.sub ha)] at hu
  exact ⟨hu,posDef_close ha hu⟩

/-! ## Central transform estimate -/


private theorem center_error (ht : |tilt d T| ≤ log d*η) (hz : ‖z‖ ≤ 2*log d) :
    let G := symPart (toMat g)
    let A := argument X G T z
    |T^2/2*varianceGap G| +
      ‖(quarticLog A T + radialShift d T) - angularJ A T - RowVariation.firstCorrection X G T z‖ +
      (3000000000000*log d^5*t^3 + 0 +
        16*((d:ℝ)*(50*log d*r)^3*‖(0:CMat d)‖^2))/2 ≤ (log d^20*t)^2 := by
  dsimp only
  rw [RowVariation.firstCorrection,add_sub_right_comm,add_sub_right_comm,fourthPart_eq h.hd,
    precision_argument h.hd h.normalized,precisionShift_tilt]
  exact (add_le_add (add_le_add (varianceGap_bound h.hd h.hp h.pure T)
    ((norm_add_le _ _).trans (add_le_add le_rfl (radialShift_bound h.dimension T)))) le_rfl).trans
    (h.probe ht hz).center_error

theorem center (ht : |tilt d T| ≤ log d*η) (hz : ‖z‖ ≤ 2*log d) :
    CenterData X (symPart (toMat g)) T z (log d) (log d^20*t) := by
  have hb := h.probe ht hz
  let M := probeShift (complexProbe g) (tilt d T) + complexTest v z
  refine ⟨(h.real_bound ht hz).2,?_,neumann M,_,0,50*log d*r,3000000000000*log d^5*t^3,0,?_,?_,
    hb.traces_sharp (precision_argument h.hd h.normalized _ _ _) (precisionShift_tilt _),
    h.center_error ht hz⟩
  · rw [RowVariation.firstCorrection,cubicPart_eq h.hd,precision_argument h.hd h.normalized,precisionShift_tilt]
    exact hb.cubic_sharp.trans (mul_le_mul (pow_le_pow_right₀ h.hp (by decide)) h.inner
      h.inner_scale.pos.le (by positivity))
  · have he := h.precision_eq T z
    rw [← show 1-M = precision (realPrecision X (symPart (toMat g)) T z) (imagPrecision X z) by
      unfold M
      rw [← he,sub_sub_cancel]]
    exact mul_neg_geom_series _ (hb.total_bound.trans_lt (h.outer.radius.trans (by norm_num)))
  exact scalar_bounds_of_trace h.bound hb.inverse_bound hb.inverse_mean
    ((scale_tilt h.hd T).trans (ht.trans (mul_le_mul_of_nonneg_left h.start h.ppos.le)))

/-! ## Uniform control of the even expansion -/

theorem angular_inner (ht : |tilt d T| ≤ log d*η) (hz : ‖z‖ ≤ 2*log d) :
    ‖RowVariation.firstCorrection X (symPart (toMat g)) T z‖ ≤ log d^6*b ∧
    ‖angularR (argument X (symPart (toMat g)) T z) T/d‖ ≤ (log d^6*b)^2 := by
  have hb := h.probe ht hz
  refine ⟨?_,hb.angular_sharp rfl (precision_argument h.hd h.normalized _ _ _)⟩
  rw [RowVariation.firstCorrection,cubicPart_eq h.hd,precision_argument h.hd h.normalized,precisionShift_tilt]
  exact hb.cubic_sharp


theorem angular_small (ht : |tilt d T| ≤ log d*η) (hz : ‖z‖ ≤ 2*log d) :
    ‖RowVariation.firstCorrection X (symPart (toMat g)) T z‖ ≤ log d^6*t ∧
    ‖angularR (argument X (symPart (toMat g)) T z) T/d‖ ≤ (log d^6*t)^2 := by
  obtain ⟨h1,h2⟩ := h.angular_inner ht hz
  have h3 := mul_le_mul_of_nonneg_left h.inner (show 0 ≤ log d^6 by positivity)
  exact ⟨h1.trans h3,h2.trans (pow_le_pow_left₀ ((norm_nonneg _).trans h1) h3 2)⟩

theorem variance_small (ht : |tilt d T| ≤ log d*η) :
    |T^2/2*varianceGap (symPart (toMat g))| ≤ (log d^6*η)^2 := by
  have hp := h.ppos
  have hu : 20000*log d^3 ≤ log d^12 := by
    rw [show (12:ℕ) = 9+3 by decide,pow_add]
    exact mul_le_mul_of_nonneg_right
      ((by norm_num : (20000:ℝ) ≤ 32000^9).trans
        (pow_le_pow_left₀ (by norm_num) h.large _)) (by positivity)
  refine (varianceGap_bound h.hd h.hp h.pure T).trans
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ht 2) (by positivity)).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg η)]


theorem variance_inner (ht : |tilt d T| ≤ log d*η) :
    |T^2/2*varianceGap (symPart (toMat g))| ≤ (log d^6*b)^2 := by
  have := h.pos
  exact (h.variance_small ht).trans (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left h.base (by positivity)) _)

theorem variance (ht : |tilt d T| ≤ log d*η) :
    |T^2/2*varianceGap (symPart (toMat g))| ≤ (log d^6*t)^2 := by
  have := h.pos
  exact (h.variance_small ht).trans (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left h.start (by positivity)) _)

theorem expansion (ht : |tilt d T| ≤ log d*η) (hz : ‖z‖ ≤ 2*log d) :
    let G := symPart (toMat g)
    let A := argument X G T z
    let p := log d
    let e := p^6*t
    ‖RowVariation.rowTilt X G T z - centralApprox A T‖ ≤
      Real.exp (RowVariation.tiltConstant X G T z).re * ‖gaussianTransform (realPrecision X G T z) 0‖ *
        (2*Real.exp (-p^2/2)) + Real.exp (baseExponent X G T z).re *
          (34*e^3 + 21*Real.exp (-p^2/4)) + Real.exp (angularJ A T).re * (32*e^3) := by
  have hb := h.probe ht hz
  have ha := precision_argument h.hd h.normalized g T z
  have hs := scalar_sharp h.bound hb.inverse_bound hb.inverse_mean
    ((scale_tilt h.hd T).trans (ht.trans (mul_le_mul_of_nonneg_left h.start h.ppos.le)))
  obtain ⟨h1,h2⟩ := h.angular_small ht hz
  refine rowTilt_expansion h.hd X _ T z h.hermitian (h.real_bound ht hz).2 ?_
    (hb.traces_sharp ha (precisionShift_tilt _)) hs h1 h2 (hb.error_sharp rfl ha)
  rw [← show 1-(probeShift (complexProbe g) (tilt d T)+complexTest v z) =
      precision (realPrecision X (symPart (toMat g)) T z) (imagPrecision X z) by
    rw [← h.precision_eq,sub_sub_cancel]]
  exact mul_neg_geom_series _ (hb.total_bound.trans_lt (h.outer.radius.trans (by norm_num)))


end Direction

end EllipsoidFitting.CriticalCLT.Level.Free
