import roadmap.ellipsoid_clt_level_transfer
import roadmap.ellipsoid_clt_row_even

/-!
# Signed transform at a fixed level

The auxiliary scalar phase costs a cubic error. The new linear
exponent changes the odd term and adds exactly its cross term and
half-square to the even term.
-/

noncomputable section
open Real Matrix
open scoped Matrix Matrix.Norms.L2Operator
namespace EllipsoidFitting.CriticalCLT.Level
open TighterWindow Spectral
open RowVariation (rowScale rowNormalizer realPrecision line varianceGap leading)

variable {d : ℕ} {K : SectionCone (MatE d)} {g v : MatE d} {X : Mat d}
variable {η p a T s : ℝ} {z : ℂ}

/-! ## The two radial errors -/

private theorem radial_algebra {D p a q η : ℝ} (hd : 1 ≤ D) (hp : 4 ≤ p)
    (hpd : p ≤ D) (ha : |a|+4 ≤ p) (he : 0 < η) (he' : η ≤ 1)
    (hD : 1/D ≤ η^2) (hq : |q| ≤ p*η^2) :
    let r := D+(1-a/D)
    let t := D+(1-4/D)
    let b := q^2*(r^2-D*(1-a/D)^2)/2 - q^2*(t^2-D*(1-4/D)^2)/2
    |b| ≤ (p^6*η)^3 ∧ |q| * |r-t| ≤ (p^6*η)^3 := by
  intro r t b
  have hd' : 0 < D := by linarith
  have hp' : 1 ≤ p := by linarith
  have h1 : |1-a/D| ≤ 2 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_one,abs_div,abs_of_pos hd']
    linarith only [(div_le_one hd').mpr (show |a| ≤ D by linarith)]
  have h2 : |1-4/D| ≤ 2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_one hd').mpr (by linarith)))]
    linarith [show 0 ≤ 4/D by positivity]
  have h3 : |2*D + (1-D)*((1-a/D)+(1-4/D))| ≤ 6*D := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (show 0 ≤ 2*D by positivity),abs_mul,abs_of_nonpos (sub_nonpos.mpr hd)]
    have hh := (abs_add_le _ _).trans (add_le_add h1 h2)
    linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ -(1-D) by linarith)]
  have h4 : |r-t| ≤ p/D := by
    rw [show r-t = (4-a)/D by unfold r t;ring,abs_div,abs_of_pos hd']
    refine div_le_div_of_nonneg_right ((abs_sub _ _).trans ?_) hd'.le
    rw [abs_of_pos (by norm_num : (0:ℝ) < 4)]
    linarith
  have h5 : 3*p^3*η^4 ≤ (p^6*η)^3 := by
    have h6 : 3*p^3 ≤ p^18 := calc
      _ ≤ p*p^3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = p^4 := by ring
      _ ≤ _ := pow_le_pow_right₀ hp' (by decide)
    rw [mul_pow,← pow_mul]
    exact mul_le_mul h6 (pow_le_pow_of_le_one he.le he' (by decide)) (by positivity) (by positivity)
  constructor
  · rw [show b = q^2*(r-t)*(2*D+(1-D)*((1-a/D)+(1-4/D)))/2 by unfold b r t;ring,
      abs_div,abs_mul,abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have hi := mul_le_mul (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hq 2) h4
      (abs_nonneg _) (by positivity)) h3 (abs_nonneg _) (by positivity)
    refine (div_le_div_of_nonneg_right hi (by norm_num : (0:ℝ) ≤ 2)).trans (le_trans ?_ h5)
    field_simp
    norm_num
  have h6 : |r-t| ≤ p*η^2 := h4.trans
    ((show p/D = p*(1/D) by ring).le.trans (mul_le_mul_of_nonneg_left hD (by linarith)))
  refine (mul_le_mul hq h6 (abs_nonneg _) (by positivity)).trans (le_trans ?_ h5)
  linarith only [mul_le_mul_of_nonneg_right hp' (show 0 ≤ p^2*η^4 by positivity),
    show 0 ≤ p^2*η^4 by positivity]

theorem radial_estimate (h : ProbeScale d p η) (ha : |a|+4 ≤ p)
    (hdp : p^2 ≤ d) (ht : |tilt d T| ≤ p*η) :
    |radialDiff a d T| ≤ (p^6*η)^3 ∧
      |rowScale d*T| * |radialCenter a d-radialCenter 4 d| ≤ (p^6*η)^3 := by
  have hd := h.dim
  have hp := h.large
  have h1 : 1/(d:ℝ) ≤ η^2 := by
    have hi := pow_le_pow_left₀ zero_le_one h.lower 2
    rw [one_pow,mul_pow,sq_sqrt hd.le] at hi
    rw [div_le_iff₀ hd,mul_comm]
    exact hi
  have h2 : |rowScale d*T| ≤ p*η^2 := by
    have hh := mul_le_mul_of_nonneg_left h.lower (abs_nonneg (rowScale d*T))
    have hi := mul_le_mul_of_nonneg_right ((scale_tilt h.hd T).trans ht) h.pos.le
    linarith only [hh,hi]
  exact radial_algebra (by exact_mod_cast h.hd) (by linarith)
    ((le_self_pow₀ h.hp (by decide : (2:ℕ) ≠ 0)).trans hdp) ha h.pos h.upper h1 h2

theorem logCorrection_bound (h : DirectionData K g v X η) (ha : |a|+4 ≤ log d)
    (ht : |tilt d T| ≤ log d*η) (hz : ‖z‖ ≤ 2*log d) :
    ‖logCorrection a X (symPart (toMat g)) T z‖ ≤ log d^6*η := by
  have hw := (h.probe ht hz).tau_bound (precision_argument h.hd h.normalized _ _ _)
  have h1 : ‖(a:ℂ)-4‖ ≤ log d := (norm_sub_le _ _).trans
    (by rw [Complex.norm_real,Real.norm_eq_abs,Complex.norm_ofNat];exact ha)
  have h2 : ‖(√2:ℂ)‖ ≤ 2 := by
    rw [Complex.norm_real,Real.norm_of_nonneg (by positivity),Real.sqrt_le_iff];norm_num
  have hp := h.ppos
  have hD := h.dim
  have he := h.pos
  rw [logCorrection,linearTerm,norm_div,norm_div,norm_mul,norm_mul,Complex.norm_ofNat,
    Complex.norm_real (√d),Real.norm_of_nonneg (Real.sqrt_nonneg _),div_le_iff₀ (Real.sqrt_pos.mpr hD)]
  have h3 : 11000*log d^3 ≤ log d^6 := calc
    _ ≤ log d*log d^3 := mul_le_mul_of_nonneg_right (by linarith [h.large]) (by positivity)
    _ = log d^4 := by ring
    _ ≤ _ := pow_le_pow_right₀ h.hp (by decide)
  have hh := mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) hp.le) hw (norm_nonneg _) (by positivity)
  linarith only [hh,h3,mul_le_mul_of_nonneg_left h.lower (show 0 ≤ log d^6 by positivity)]

/-! ## Collecting the even and odd coefficients -/

def firstCorrection (a : ℝ) (X G : Mat d) (T : ℝ) (z : ℂ) :=
  angularP a (RowVariation.argument X G T z) T/(√d:ℂ)

theorem firstCorrection_eq (a : ℝ) (X G : Mat d) (T : ℝ) (z : ℂ) :
    firstCorrection a X G T z =
      RowVariation.firstCorrection X G T z + logCorrection a X G T z := by
  unfold firstCorrection angularP RowVariation.firstCorrection logCorrection
  ring

theorem evenCorrection_eq (hd : 0 < d) (a : ℝ) (X G : Mat d) (T : ℝ) (z : ℂ) :
    evenCorrection a X G T z/d = RowVariation.evenCorrection X G T z/d +
      RowVariation.firstCorrection X G T z * logCorrection a X G T z +
        (logCorrection a X G T z)^2/2 := by
  have hs : (√d:ℂ)^2 = d := by rw [← Complex.ofReal_pow,sq_sqrt (by positivity)];norm_cast
  have hn : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  unfold evenCorrection RowVariation.evenCorrection angularP RowVariation.firstCorrection logCorrection
  rw [div_pow,hs,div_mul_div_comm,← sq (√d:ℂ),hs]
  ring

open private RowVariation.exp_cubic from roadmap.ellipsoid_clt_row_correction

private theorem exponential_shift {L b c f z : ℂ} {e : ℝ} (he : e ≤ 1/3)
    (hL : ‖L‖ ≤ Real.exp 2) (hb : ‖b‖ ≤ e^2) (hc : ‖c‖ ≤ 2*e^2)
    (hf : ‖f‖ ≤ e) (hz : ‖z‖ ≤ e) :
    ‖Complex.exp z*(L*(1+b+c+f)) -
      L*(1+b+(c+f*z+z^2/2)+(f+z))‖ ≤ Real.exp 2*(10*e^3) := by
  have h0 := (norm_nonneg _).trans hz
  have h1 : ‖b+c‖ ≤ 3*e^2 := (norm_add_le _ _).trans (by linarith)
  have h2 : ‖b+c+f‖ ≤ 2*e := (norm_add_le _ _).trans (by nlinarith)
  have h3 : ‖1+b+c+f‖ ≤ 2 := by
    rw [add_assoc,add_assoc]
    exact (norm_add_le _ _).trans (by rw [norm_one,← add_assoc];linarith)
  have h4 := (RowVariation.exp_cubic (hz.trans (by linarith))).trans
    (pow_le_pow_left₀ (norm_nonneg _) hz 3)
  have h5 : ‖z^2/2‖ ≤ e^2 := by
    rw [norm_div,norm_pow,Complex.norm_ofNat]
    exact (div_le_self (by positivity) (by norm_num)).trans (pow_le_pow_left₀ (norm_nonneg _) hz 2)
  rw [mul_left_comm,← mul_sub,norm_mul]
  refine mul_le_mul hL ?_ (norm_nonneg _) (Real.exp_pos _).le
  rw [show Complex.exp z*(1+b+c+f) - (1+b+(c+f*z+z^2/2)+(f+z)) =
      (Complex.exp z - (1+z+z^2/2))*(1+b+c+f) + z*(b+c) + (z^2/2)*(b+c+f) by ring]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  simp only [norm_mul]
  exact (add_le_add (add_le_add (mul_le_mul h4 h3 (norm_nonneg _) (by positivity))
    (mul_le_mul hz h1 (norm_nonneg _) h0)) (mul_le_mul h5 h2 (norm_nonneg _) (by positivity))).trans
    (by linarith only [show 0 ≤ e^3 by positivity])

private theorem transform_bound {e : ℝ} {L z b Y W : ℂ} (he : e ≤ 1/3)
    (he' : 0 ≤ e) (hz : z.re ≤ e)
    (hY : ‖Y-Complex.exp z*W‖ ≤ Real.exp z.re * Real.exp 2 * (4*e^3))
    (hW : ‖W-L‖ ≤ Real.exp 2*(100*e^3))
    (hL : ‖Complex.exp z*L-b‖ ≤ Real.exp 2*(10*e^3)) :
    ‖Y-b‖ ≤ Real.exp 2*(1000*e^3) := by
  have h1 : Real.exp z.re ≤ 3 := by
    refine (Real.exp_le_exp.mpr (by linarith : z.re ≤ 1)).trans ?_
    linarith [Real.exp_one_lt_d9]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Complex.exp z*W) _).trans ?_
  refine (add_le_add hY ((norm_sub_le_norm_sub_add_norm_sub _ (Complex.exp z*L) _).trans
    (add_le_add le_rfl hL))).trans ?_
  rw [← mul_sub,norm_mul,Complex.norm_exp]
  have h2 := mul_le_mul h1 hW (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 3)
  linarith only [h2,mul_le_mul_of_nonneg_right h1
    (show 0 ≤ Real.exp 2*e^3 by positivity),show 0 ≤ Real.exp 2*e^3 by positivity]

/-! ## Uniform estimate on the Fourier line -/

open private RowVariation.CenterData.normalizer RowVariation.gaussianLog_le
  RowVariation.angularJ_signed from roadmap.ellipsoid_clt_row_signed

theorem signed_bound {u σ : ℝ} (hp : 64000 ≤ log d)
    (hσ : σ^2 = 1) (hu : |u| ≤ log d) :
    ‖(σ:ℂ)*line u‖ ≤ 2*log d := by
  have hh : |σ| = 1 := (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs,hσ,one_pow])
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,hh,one_mul]
  refine (norm_add_le (1:ℂ) (u*Complex.I)).trans ?_
  rw [norm_one,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  linarith

theorem leading_bound {s : ℝ} (hs : 0 ≤ s) (u : ℝ) : ‖leading s u‖ ≤ Real.exp 2 := by
  rw [RowVariation.leading_norm,Real.exp_le_exp]
  linarith [sq_nonneg u]

/-- Both signs of the Fourier transform have a cubic uniform error
after the change of level. Paper: Coupling the pilot dimensions,
Section 2, equation (5). -/
theorem even_segment (h : DirectionData K g v X η) (ha : |a|+4 ≤ log d)
    {σ : ℝ} (hσ : σ^2 = 1) (hs : 0 ≤ s)
    (hx : ‖ofMat X‖ = d) (hv : T*frobInner X (symPart (toMat g))/(d:ℝ)^2 = s)
    (hp : 64000 ≤ log d) (hdp : log d^2 ≤ d) (ht : |tilt d (σ*T)| ≤ log d*η)
    (u : ℝ) :
    let G := symPart (toMat g)
    let z := (σ:ℂ)*line u
    let e := log d^6*η
    ‖rowTilt a X G (σ*T) z - (if |u| ≤ log d then leading s u *
      (1+(T^2/2*varianceGap G:ℝ)+evenCorrection a X G (σ*T) z/d +
        firstCorrection a X G (σ*T) z) else 0)‖ ≤ Real.exp 2*(1000*e^3) := by
  intro G z e
  let w := (σ:ℂ)*line 0
  have hz : z.re = σ := by simp [z,RowVariation.line]
  have hw : w.re = σ := by simp [w,RowVariation.line]
  have hw0 : ‖w‖ ≤ 2*log d := signed_bound hp hσ (by rw [abs_zero];linarith)
  have hG := isHermitian_iff_isSymm.mp (symPart_isHermitian (toMat g))
  have hX := isHermitian_iff_isSymm.mp h.hermitian
  have hf := RowVariation.angularJ_signed h.hd X G T s 0 σ hX hG hx hv hσ
  have hn := RowVariation.CenterData.normalizer (h.center ht hw0) h.hd hf
    (RowVariation.gaussianLog_le hs _) (by simp [w,RowVariation.line])
  have hr : realPrecision X G (σ*T) z = realPrecision X G (σ*T) w := by
    rw [RowVariation.realPrecision,hz,RowVariation.realPrecision,hw]
  have hA : (realPrecision X G (σ*T) z).PosDef := by rw [hr];exact (h.real_bound ht hw0).2
  have hL : (logCorrection a X G (σ*T) z).re ≤ e := by
    rw [logCorrection_re a h.hd,hz.trans hw.symm,← logCorrection_re a h.hd]
    exact (Complex.re_le_norm _).trans (logCorrection_bound h ha ht hw0)
  obtain ⟨h1,h2⟩ := radial_estimate h.toProbeScale ha hdp ht
  have he : e ≤ 1/3 := h.toProbeScale.small_six
  have he' : 0 ≤ e := mul_nonneg (by positivity) h.pos.le
  have ht' := rowTilt_transfer a h.hd X G (σ*T) z hA
    (h1.trans (show e^3 ≤ 1 by exact pow_le_one₀ he' (by linarith)))
  refine transform_bound he he' hL (ht'.trans ?_) (h.even_segment hσ hs hx hv hp hdp ht u) ?_
  · rw [hz.trans hw.symm]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hn (Real.exp_pos _).le)
      (by unfold e;linarith only [h1,h2]) (by positivity) (by positivity)
  split_ifs with hu
  · have h3 : ‖((T^2/2*varianceGap G:ℝ):ℂ)‖ ≤ e^2 := by
      have h4 := h.variance_small ht
      rw [mul_pow σ,hσ,one_mul] at h4
      rw [Complex.norm_real,Real.norm_eq_abs]
      exact h4
    have h4 := signed_bound hp hσ hu
    rw [evenCorrection_eq h.hd,firstCorrection_eq]
    exact exponential_shift he (leading_bound hs _) h3 (h.correction_bound ht h4)
      (h.angular_small ht h4).1 (logCorrection_bound h ha ht h4)
  simp only [mul_zero,sub_zero,norm_zero]
  positivity

end EllipsoidFitting.CriticalCLT.Level
