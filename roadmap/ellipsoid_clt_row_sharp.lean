import roadmap.ellipsoid_clt_row_radial_error

/-!
# Uniform third-order expansion parameters

The order of the one-step comparison requires sharper constants than
the width estimate. Both the scalar expansion and the angular exponent
can use an error parameter of p⁶η. Its cube still absorbs the radial
and determinant remainders.
-/

noncomputable section
open Real Matrix Set
open scoped Matrix Matrix.Norms.L2Operator
namespace EllipsoidFitting.CriticalCLT.Spectral
open TighterWindow RowVariation

variable {d : ℕ} {U Y A S : CMat d} {y p η q : ℝ}

theorem ProbeScale.small_six (h : ProbeScale d p η) : p^6*η ≤ 1/3 :=
  (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.hp (by decide)) h.pos.le).trans h.small

/-! ## Tightening the expansion parameter -/

theorem scalar_sharp (h : ProbeScale d p η) (hs : ‖S‖ ≤ 2)
    (ht : ‖S.trace-radialCenter d‖ ≤ 200*p*√d) (hq : |q| *√d ≤ p*η) :
    ScalarBounds S q (radialCenter d) p (p^6*η) := by
  have hp := h.ppos
  have he := h.pos
  have hd := h.dim
  have hu : 200*p^2*|q| *√d ≤ p^6*η := by
    have hb : 200*p^3 ≤ p^6 := by
      rw [show (6:ℕ) = 3+3 by decide,pow_add]
      exact mul_le_mul_of_nonneg_right ((by norm_num : (200:ℝ) ≤ 32000^3).trans
        (pow_le_pow_left₀ (by norm_num) h.large _)) (by positivity)
    linarith only [mul_le_mul_of_nonneg_left hq (sq_nonneg p),
      mul_le_mul_of_nonneg_right hb he.le]
  have hv : 4*p*|q| *√d ≤ p^6*η := by
    linarith only [hu,mul_le_mul_of_nonneg_right h.hp (show 0 ≤ p*|q| *√d by positivity),
      show 0 ≤ p*|q| *√d by positivity]
  have ha (s : ℝ) (hs' : s ∈ Icc (-p) p) : ‖scalarArg S q s‖*√d ≤ p^6*η := by
    rw [scalarArg,norm_smul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul
      (mul_le_mul_of_nonneg_left (abs_le.mpr hs') (by positivity : 0 ≤ 2*|q|))
      hs (norm_nonneg _) (by positivity)) (Real.sqrt_nonneg _)).trans (by linarith only [hv])
  refine ⟨h.hp,h.small_six,?_,?_,?_,?_⟩
  · rw [scalarFirst,norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (abs_nonneg _)) hp.le).trans
      (by linarith only [hu])
  · rw [scalarSecond,norm_mul,norm_neg,norm_pow,Complex.norm_real,Real.norm_eq_abs]
    have ht' := (norm_trace_le (S^2)).trans (mul_le_mul_of_nonneg_left
      ((norm_pow_le' S (by decide : 0 < (2:ℕ))).trans
        (pow_le_pow_left₀ (norm_nonneg _) hs 2)) hd.le)
    have hh := pow_le_pow_left₀ (by positivity) hv 2
    rw [mul_pow,sq_sqrt hd.le] at hh
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht' (sq_nonneg _))
      (sq_nonneg _)).trans ?_
    linarith only [hh,show 0 ≤ p^2*|q|^2*d by positivity]
  · intro s hs'
    exact (le_mul_of_one_le_right (norm_nonneg _) h.root).trans_lt
      ((ha s hs').trans_lt (h.small_six.trans_lt (by norm_num)))
  intro s hs'
  have hh := pow_le_pow_left₀ (by positivity) (ha s hs') 3
  rw [mul_pow,pow_succ (√d) 2,sq_sqrt hd.le] at hh
  refine le_trans ?_ hh
  rw [mul_comm (d:ℝ)]
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hd.le h.root) (by positivity)

namespace ProbeData

open private Spectral.cubic_split Spectral.nonlinear ProbeData.pure_cubic
  ProbeData.test_cubic ProbeData.nonlinear_bound from roadmap.ellipsoid_clt_row_polynomial

variable (h : ProbeData U Y y p η)
include h

theorem cubic_sharp : ‖cubicPart ((y:ℂ) • U + Y) ((y:ℂ)^2)‖ ≤ p^6*η := by
  have hp := h.ppos
  have he := h.pos
  rw [Spectral.cubic_split]
  refine (norm_add_le _ _).trans (add_le_add h.norm_trace_linear
    (le_refl _ ) |>.trans ?_)
  rw [norm_div,Complex.norm_ofNat]
  refine (add_le_add le_rfl (div_le_div_of_nonneg_right
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add (ProbeData.nonlinear_bound h 1) (ProbeData.pure_cubic h))) (ProbeData.test_cubic h))) (by norm_num : (0:ℝ) ≤ 2))).trans ?_
  have hu : 100000000*p^4 ≤ p^6 := by
    rw [show (6:ℕ) = 2+4 by decide,pow_add]
    exact mul_le_mul_of_nonneg_right
      ((by norm_num : (100000000:ℝ) ≤ 32000^2).trans
        (pow_le_pow_left₀ (by norm_num) h.large _)) (by positivity)
  norm_num only [Nat.cast_one,pow_one]
  linarith only [mul_le_mul_of_nonneg_right hu he.le,
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.hp (show 3 ≤ (4:ℕ) by decide)) he.le,
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.hp (show 1 ≤ (4:ℕ) by decide)) he.le,
    show 0 ≤ p^4*η by positivity]

/-! ## Tightening the Taylor remainders -/

theorem pure_sharp : ‖pureTail ((y:ℂ) • U) ((y:ℂ)^2)‖ ≤ 1200000000*p^4*η^3 := by
  have hp := h.ppos
  exact (pureTail_cubic h.hermitian h.op h.tiny_tilt h.pure).trans
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h.tilt 3)
      (by positivity)).trans_eq (by ring))

theorem linear_sharp :
    ‖(Y*resolventRemainder ((y:ℂ) • U) ((y:ℂ)^2)).trace‖ ≤ 2800000000000*p^5*η^3 := by
  have hp := h.ppos
  have he := h.pos
  exact (resolventRemainder_fourth Y h.op h.tiny_tilt h.directional).trans
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h.tilt 4)
      (by positivity)).trans_eq (by field_simp;ring))

theorem traces_sharp {A : CMat d} {T : ℝ}
    (ha : precisionScale d • A = (y:ℂ) • U+Y) (ht : precisionShift d T = (y:ℂ)^2) :
    TraceBounds A ((y:ℂ) • U) Y T (50*p*η) (1200000000*p^4*η^3) (2800000000000*p^5*η^3) := by
  have hp := (mul_pos h.ppos h.pos).le
  refine ⟨ha,h.probe_bound.trans (by linarith),h.test_bound.trans (by linarith),?_,?_,?_,
    h.radius,?_,?_⟩
  · rw [ht,norm_pow,Complex.norm_real,Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (by linarith [h.tilt]) _
  · rw [ht]
    exact h.shifted_bound.trans (by linarith)
  · rw [ht]
    exact h.total_bound
  · rw [ht]
    exact h.pure_sharp
  · rw [ht]
    exact h.linear_sharp

theorem angular_sharp {T : ℝ} (ht : y = Spectral.tilt d T)
    (ha : precisionScale d • A = (y:ℂ) • U+Y) :
    ‖angularR A T/d‖ ≤ (p^6*η)^2 := by
  have hp := h.ppos
  refine (h.angular_bound ht ha).trans ?_
  rw [mul_pow,sq (p^6)]
  have hh : 11000000000 ≤ p^6 := (by norm_num : (11000000000:ℝ) ≤ 32000^6).trans
    (pow_le_pow_left₀ (by norm_num) h.large _)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (by positivity)) (sq_nonneg _)

private theorem mixed_sharp :
    16*((d:ℝ)*(50*p*η)^3*‖Y‖^2) ≤ 3200000000*p^5*η^3 := by
  have hp := h.ppos
  have he := h.pos
  rw [mul_right_comm (d:ℝ),← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.test_variance
    (by norm_num : (0:ℝ) ≤ 16)) (by positivity)).trans_eq (by ring)

theorem error_sharp {T : ℝ} (ht : y = Spectral.tilt d T)
    (ha : precisionScale d • A = (y:ℂ) • U+Y) :
    (1200000000*p^4*η^3+2800000000000*p^5*η^3+16*((d:ℝ)*(50*p*η)^3*‖Y‖^2))/2 +
      ‖radialError A (covariance U Y y) T‖ ≤ (p^6*η)^3 := by
  have hp := h.ppos
  have he := h.pos
  have hu : 3000000000000*p^6 ≤ p^18 := by
    rw [show (18:ℕ) = 12+6 by decide,pow_add]
    exact mul_le_mul_of_nonneg_right
      ((by norm_num : (3000000000000:ℝ) ≤ 32000^12).trans
        (pow_le_pow_left₀ (by norm_num) h.large _)) (by positivity)
  have hh (k : ℕ) (hk : k ≤ 6) := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ h.hp hk) (show 0 ≤ η^3 by positivity)
  linarith only [h.radial_bound ht ha,h.mixed_sharp,
    mul_le_mul_of_nonneg_right hu (show 0 ≤ η^3 by positivity),
    hh 4 (by decide),hh 5 (by decide),show 0 ≤ p^6*η^3 by positivity]

end ProbeData

namespace DirectionData

variable {K : SectionCone (MatE d)} {g v : MatE d} {X : Mat d} {T : ℝ} {z : ℂ}
variable (h : DirectionData K g v X η)
include h

theorem angular_small (ht : |tilt d T| ≤ log d*η) (hz : ‖z‖ ≤ 2*log d) :
    ‖firstCorrection X (symPart (toMat g)) T z‖ ≤ log d^6*η ∧
    ‖angularR (argument X (symPart (toMat g)) T z) T/d‖ ≤ (log d^6*η)^2 := by
  have hb := h.probe ht hz
  refine ⟨?_,hb.angular_sharp rfl (precision_argument h.hd h.normalized _ _ _)⟩
  rw [firstCorrection,cubicPart_eq h.hd,precision_argument h.hd h.normalized,precisionShift_tilt]
  exact hb.cubic_sharp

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

theorem expansion (ht : |tilt d T| ≤ log d*η) (hz : ‖z‖ ≤ 2*log d) :
    let G := symPart (toMat g)
    let A := argument X G T z
    let p := log d
    let e := p^6*η
    ‖rowTilt X G T z - centralApprox A T‖ ≤
      Real.exp (tiltConstant X G T z).re * ‖gaussianTransform (realPrecision X G T z) 0‖ *
        (2*Real.exp (-p^2/2)) + Real.exp (baseExponent X G T z).re *
          (34*e^3 + 21*Real.exp (-p^2/4)) + Real.exp (angularJ A T).re * (32*e^3) := by
  have hb := h.probe ht hz
  have ha := precision_argument h.hd h.normalized g T z
  have hs := scalar_sharp h.toProbeScale hb.inverse_bound hb.inverse_mean
    ((scale_tilt h.hd T).trans ht)
  obtain ⟨h1,h2⟩ := h.angular_small ht hz
  refine rowTilt_expansion h.hd X _ T z h.hermitian (h.real_bound ht hz).2 ?_
    (hb.traces_sharp ha (precisionShift_tilt _)) hs h1 h2 (hb.error_sharp rfl ha)
  rw [← show 1-(probeShift (complexProbe g) (tilt d T)+complexTest v z) =
      precision (realPrecision X (symPart (toMat g)) T z) (imagPrecision X z) by
    rw [← h.precision_eq,sub_sub_cancel]]
  exact mul_neg_geom_series _ (hb.total_bound.trans_lt (h.radius.trans (by norm_num)))

end DirectionData
end EllipsoidFitting.CriticalCLT.Spectral
