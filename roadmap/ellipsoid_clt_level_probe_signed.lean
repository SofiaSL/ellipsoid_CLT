import roadmap.ellipsoid_clt_level_probe_frequency

/-!
# Signed transform for perturbations of capped directions

The odd correction cancels at both levels of accuracy. The first
estimate retains the even polynomial. The second estimate uses a
sharper Frobenius bound on that polynomial to discard it before
integration against a shifted probe.
-/

noncomputable section
open Real Matrix Set
open scoped Matrix Matrix.Norms.L2Operator
namespace EllipsoidFitting.CriticalCLT.Level.Free
open TighterWindow Spectral
open RowVariation (line leading varianceGap realPrecision rowScale)

variable {d : ℕ} {K : SectionCone (MatE d)} {g v : MatE d} {X : Mat d}
variable {η b r t s a T : ℝ} {z : ℂ}

/-! ## Addition of the linear term for a general level -/

open private Level.exponential_shift Level.transform_bound from roadmap.ellipsoid_clt_level_even
open private RowVariation.CenterData.normalizer RowVariation.gaussianLog_le
  RowVariation.angularJ_signed from roadmap.ellipsoid_clt_row_signed

theorem logCorrection_bound (h : Direction K g v X η b r t) (ha : |a|+4 ≤ log d)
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


theorem log_adjust (h : Direction K g v X η b r t) (ha : |a|+4 ≤ log d)
    (ht : |tilt d T| ≤ log d*η) (hz : ‖z‖ ≤ 2*log d) :
    ‖logCorrection a X (symPart (toMat g)) T z‖ ≤ log d^6*t :=
  (logCorrection_bound h ha ht hz).trans (mul_le_mul_of_nonneg_left h.start (by positivity))

theorem even_segment (h : Direction K g v X η b r t) (ha : |a|+4 ≤ log d)
    {σ : ℝ} (hσ : σ^2 = 1) (hs : 0 ≤ s)
    (hx : ‖ofMat X‖ = d) (hv : T*frobInner X (symPart (toMat g))/(d:ℝ)^2 = s)
    (hp : 64000 ≤ log d) (hdp : log d^2 ≤ d) (ht : |tilt d (σ*T)| ≤ log d*η)
    (u : ℝ) :
    let G := symPart (toMat g)
    let z := (σ:ℂ)*line u
    let e := log d^6*t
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
    exact (Complex.re_le_norm _).trans (log_adjust h ha ht hw0)
  obtain ⟨h1,h2⟩ := radial_estimate h.bound ha hdp
    (ht.trans (mul_le_mul_of_nonneg_left h.start h.ppos.le))
  have he : e ≤ 1/3 := h.bound.small_six
  have he' : 0 ≤ e := mul_nonneg (by positivity) h.bound.pos.le
  have ht' := rowTilt_transfer a h.hd X G (σ*T) z hA
    (h1.trans (show e^3 ≤ 1 by exact pow_le_one₀ he' (by linarith)))
  refine Level.transform_bound he he' hL (ht'.trans ?_) (h.even_segment hσ hs hx hv hp hdp ht u) ?_
  · rw [hz.trans hw.symm]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hn (Real.exp_pos _).le)
      (by unfold e;linarith only [h1,h2]) (by positivity) (by positivity)
  split_ifs with hu
  · have h3 : ‖((T^2/2*varianceGap G:ℝ):ℂ)‖ ≤ e^2 := by
      have h4 := h.variance ht
      rw [mul_pow σ,hσ,one_mul] at h4
      rw [Complex.norm_real,Real.norm_eq_abs]
      exact h4
    have h4 := signed_bound hp hσ hu
    rw [evenCorrection_eq h.hd,firstCorrection_eq]
    exact Level.exponential_shift he (leading_bound hs _) h3 (h.correction_bound ht h4)
      (h.angular_small ht h4).1 (log_adjust h ha ht h4)
  simp only [mul_zero,sub_zero,norm_zero]
  positivity


/-! ## Signed leading term for the shifted probe -/

theorem correction_bound (h : Direction K g v X η b r t)
    (ha : |a|+4 ≤ log d) (ht : |tilt d T| ≤ log d*η) (hz : ‖z‖ ≤ 2*log d) :
    ‖evenCorrection a X (symPart (toMat g)) T z/d‖ ≤ 4*(log d^6*b)^2 := by
  have h1 := (logCorrection_bound h ha ht hz).trans
    (mul_le_mul_of_nonneg_left h.base (by positivity))
  have h2 := (h.angular_inner ht hz).1
  rw [evenCorrection_eq h.hd]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [norm_mul,norm_div _ (2:ℂ),norm_pow,Complex.norm_ofNat]
  linarith only [h.correction_inner ht hz,mul_le_mul h2 h1 (norm_nonneg _)
    ((norm_nonneg _).trans h2),pow_le_pow_left₀ (norm_nonneg _) h1 2,sq_nonneg (log d^6*b)]


private theorem coarse {p η b r t : ℝ} (h : Scales d p η b r t) (ht : t^3 = b^2*r) :
    Real.exp 2*(1000*(p^6*t)^3) + Real.exp 2*(5*(p^6*b)^2) ≤
      Real.exp 2*(2000*p^18*b^2) := by
  rw [← mul_add,mul_pow,mul_pow,← pow_mul,← pow_mul,ht]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos 2).le
  have hp := h.ppos
  norm_num only [show (6:ℕ)*3=18 by norm_num,show (6:ℕ)*2=12 by norm_num]
  linarith only [mul_le_mul_of_nonneg_left h.outer.upper (show 0 ≤ p^18*b^2 by positivity),
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.hp (show 12 ≤ (18:ℕ) by decide)) (sq_nonneg b),
    show 0 ≤ p^18*b^2 by positivity]

theorem signed_segment (h : Direction K g v X η b r t) (hb : t^3 = b^2*r)
    (ha : |a|+4 ≤ log d)
    {σ : ℝ} (hσ : σ^2 = 1) (hs : 0 ≤ s)
    (hx : ‖ofMat X‖ = d) (hv : T*frobInner X (symPart (toMat g))/(d:ℝ)^2 = s)
    (hp : 64000 ≤ log d) (hdp : log d^2 ≤ d) (ht : |tilt d (σ*T)| ≤ log d*η)
    (u : ℝ) :
    let G := symPart (toMat g)
    let z := (σ:ℂ)*line u
    ‖rowTilt a X G (σ*T) z - (leading s u +
      (if |u| ≤ log d then leading s u*firstCorrection a X G (σ*T) z else 0))‖ ≤
      Real.exp 2*(2000*log d^18*b^2) := by
  intro G z
  have hw := even_segment h ha hσ hs hx hv hp hdp ht u
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add hw ?_).trans (coarse h.toScales hb))
  split_ifs with hu
  · have h1 : ‖((T^2/2*varianceGap G:ℝ):ℂ)‖ ≤ (log d^6*b)^2 := by
      have h2 := h.variance_inner ht
      rw [mul_pow σ,hσ,one_mul] at h2
      rw [Complex.norm_real,Real.norm_eq_abs]
      exact h2
    have h2 := correction_bound h ha ht (signed_bound hp hσ hu)
    have he (b c f L : ℂ) : L*(1+b+c+f)-(L+L*f) = L*(b+c) := by ring
    rw [he,norm_mul]
    exact mul_le_mul (leading_bound hs _) ((norm_add_le _ _).trans
      (by change ‖((T^2/2*varianceGap G:ℝ):ℂ)‖ + ‖evenCorrection a X G (σ*T) z/d‖ ≤ _
          exact (add_le_add h1 h2).trans_eq (by ring))) (norm_nonneg _) (by positivity)
  rw [add_zero,zero_sub,norm_neg,RowVariation.leading_norm]
  have he' : 0 ≤ log d^6*b := mul_nonneg (by positivity) h.inner_scale.pos.le
  have hu' : log d^2 ≤ u^2 := by
    simpa using pow_le_pow_left₀ h.ppos.le (not_le.mp hu).le 2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (h.inner_scale.tail hp |>.trans ?_) (Real.exp_pos 2).le)
  · rw [← Real.exp_add,Real.exp_le_exp]
    linarith [sq_nonneg (log d)]
  linarith only [mul_le_mul_of_nonneg_right h.inner_scale.small_six (sq_nonneg (log d^6*b)),
    sq_nonneg (log d^6*b)]


end EllipsoidFitting.CriticalCLT.Level.Free
