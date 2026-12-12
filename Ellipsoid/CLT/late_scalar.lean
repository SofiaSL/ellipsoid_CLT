import Ellipsoid.CLT.mixed_scalar
import Ellipsoid.CLT.late_polynomial
import Ellipsoid.CLT.level_profile

/-! # The late-row bound for the signed scalar test -/

noncomputable section
open Real
namespace EllipsoidFitting.CriticalCLT.PilotWidth.Late
open GOE.Mixed

/-- Undo the rescaling of the two matrix letters. A true letter is the probe. -/
def scaledWords (M : ℕ → ℂ) (n : ℕ) :=
  (√2 : ℂ)^((GOE.Mixed.shape n).count false) * M n / (√2 : ℂ)^((GOE.Mixed.shape n).count true)

def scaledPure (P : ℕ → ℂ) (n : ℕ) := P n / (√2 : ℂ)^n

/-! ## Cancellations after the scalar test -/

private def cubicPair (h e c m b f : ℂ) :=
  3*(b-m)^2 - m^2 + h^2 + 2*h*(b-m) + 4*c*b +
    e*(h+2*c-2*m+3/2*b) + f*(3/2*h+6*c-6*m+5*b) + e^2/4 + e*f + 15/8*f^2

private def signedFourth (p : ℂ) (M P : ℕ → ℂ) :=
  2*M 9 + M 10 - 2*M 4 - M 0^2 - 4*p*M 8 -
    3/4*((M 3-2*M 1-M 0*P 1)/p) + (P 4/2-2*P 2+1-P 1^2)/(8*p^2)

private theorem signed_eq (a p : ℂ) (M P : ℕ → ℂ) (h1 : M 1 = p) (h4 : M 4 = 1/2) :
    scalarMain a p (scaledWords M) + scalarRemainder a p (scaledWords M) (scaledPure P) =
      signedFourth p M P + 2*cubicPair (a*p*M 0/2) (-a*P 1/4) (2*p*M 5/3)
        (M 7) ((M 2-M 0)/(2*p)) (-(P 3/3-P 1)/(4*p^2)) := by
  have hi : (√2 : ℂ)⁻¹ = (√2 : ℂ)/2 := by
    have hn : (√2 : ℂ) ≠ 0 := by intro h; simpa [h] using root_sq
    field_simp
    rw [root_sq]
  have h3 : (√2 : ℂ)^3 = 2*(√2 : ℂ) := by rw [pow_succ,root_sq]
  have h5 : (√2 : ℂ)^4 = 4 := by rw [show (4:ℕ) = 2*2 by decide,pow_mul,root_sq];norm_num
  norm_num [scalarMain,scalarRemainder,traceJ,traceN,traceH2,traceH3,
    signedFourth,scaledWords,scaledPure,shape,List.count_cons,h1,h4,h3,h5,root_sq,
    div_eq_mul_inv,mul_inv,hi,cubicPair]
  ring_nf
  simp only [root_sq]
  ring

private theorem cubicPair_le {D : ℝ} {h e c m b f : ℂ} (hh : ‖h‖ ≤ D) (he : ‖e‖ ≤ D)
    (hc : ‖c‖ ≤ D) (hm : ‖m‖ ≤ D) (hb : ‖b‖ ≤ D) (hf : ‖f‖ ≤ D) :
    ‖cubicPair h e c m b f‖ ≤ 100*D^2 := by
  have hd := (norm_nonneg h).trans hh
  unfold cubicPair
  have hx : ‖h+2*c-2*m+3/2*b‖ ≤ 7*D := by
    refine (norm_add_le_of_le (norm_sub_le_of_le (norm_add_le_of_le hh le_rfl) le_rfl) le_rfl).trans ?_
    simp only [norm_mul,norm_div,Complex.norm_ofNat]
    linarith
  have hy : ‖3/2*h+6*c-6*m+5*b‖ ≤ 19*D := by
    refine (norm_add_le_of_le (norm_sub_le_of_le (norm_add_le _ _) le_rfl) le_rfl).trans ?_
    simp only [norm_mul,norm_div,Complex.norm_ofNat]
    linarith
  have hz := norm_sub_le_of_le hb hm
  refine (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le
    (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le
    (norm_add_le_of_le (norm_sub_le _ _) le_rfl) le_rfl) le_rfl)
    (norm_mul_le_of_le he hx)) (norm_mul_le_of_le hf hy)) le_rfl) le_rfl) le_rfl).trans ?_
  simp only [norm_mul,norm_div,norm_pow,Complex.norm_ofNat]
  calc
    _ ≤ 3*(D+D)^2 + D^2 + D^2 + 2*D*(D+D) + 4*D*D +
        D*(7*D) + D*(19*D) + D^2/4 + D*D + 15/8*D^2 := by gcongr
    _ ≤ _ := by linarith only [sq_nonneg D]

/-! ## Bounds from the late-row trace estimates -/

namespace Control
variable {M P : ℕ → ℂ} {L r p a : ℝ} (h : Control M P r L)
include h

private theorem signedFourth_le (hp : r/2 ≤ p) (hu : p ≤ 2*r) :
    ‖signedFourth p M P‖ ≤ 300*(L^23)⁻¹ := by
  have hr := h.pos
  have hl : 0 < L := by linarith only [h.one]
  have hp' : 0 < p := by linarith
  have h8 : 4*p*‖M 8‖ ≤ 32*(L^23)⁻¹ := by
    linarith only [h.m8, mul_le_mul_of_nonneg_right hu (norm_nonneg (M 8))]
  have h3 := h.third
  have h4 := h.p4
  unfold signedFourth
  refine (norm_add_le_of_le (norm_sub_le_of_le (norm_sub_le_of_le h.pair le_rfl)
    le_rfl) le_rfl).trans ?_
  simp only [norm_mul,norm_div,norm_pow,Complex.norm_ofNat,Complex.norm_real,
    Real.norm_of_nonneg hp'.le]
  calc
    _ ≤ (L^23)⁻¹ + 32*(L^23)⁻¹ + 3/4*(40*r*(L^23)⁻¹/(r/2)) +
        5*r^2*(L^23)⁻¹/(8*(r/2)^2) := by gcongr
    _ ≤ _ := by field_simp;norm_num

private theorem cubic_le (hp : r/2 ≤ p) (hu : p ≤ 2*r) (ha : |a| ≤ L) :
    ‖cubicPair (a*(p:ℂ)*M 0/2) (-(a:ℂ)*P 1/4) (2*(p:ℂ)*M 5/3)
        (M 7) ((M 2-M 0)/(2*(p:ℂ))) (-(P 3/3-P 1)/(4*(p:ℂ)^2))‖ ≤
      100*(40*L*(L^23)⁻¹)^2 := by
  have hr := h.pos
  have hl : 0 < L := by linarith only [h.one]
  have hp' : 0 < p := by linarith
  have hε := hu.trans (mul_le_mul_of_nonneg_left h.small (by norm_num : (0:ℝ) ≤ 2))
  have hunit : 40*(L^23)⁻¹ ≤ 40*L*(L^23)⁻¹ :=
    mul_le_mul_of_nonneg_right (by linarith only [h.one]) (by positivity)
  have ha' : ‖(a:ℂ)‖ ≤ L := by simpa using ha
  have hb : ‖(p:ℂ)‖ = p := by rw [Complex.norm_real,Real.norm_of_nonneg hp'.le]
  have h0 := h.m0
  have h2 := h.second
  have h1 := h.p1
  have h3 := h.p3
  have hr2 : r^2 ≤ 1 := by simpa using pow_le_pow_left₀ hr.le h.le_one 2
  apply cubicPair_le
  · simp only [norm_div,norm_mul,Complex.norm_ofNat,hb]
    refine le_trans (b := L*(2*(L^23)⁻¹)*20/2) (by gcongr) ?_
    field_simp;norm_num
  · simp only [norm_div,norm_mul,norm_neg,Complex.norm_ofNat]
    refine le_trans (b := L*(r^2*(L^23)⁻¹)/4) (by gcongr) ?_
    field_simp;linarith
  · simp only [norm_div,norm_mul,Complex.norm_ofNat,hb]
    apply le_trans _ hunit
    linarith only [h.m5, mul_le_mul_of_nonneg_right hu (norm_nonneg (M 5)),
      show 0 ≤ (L^23)⁻¹ by positivity]
  · exact h.m7.trans ((by linarith only [show 0 ≤ (L^23)⁻¹ by positivity] :
      (L^23)⁻¹ ≤ 40*(L^23)⁻¹).trans hunit)
  · simp only [norm_div,norm_mul,Complex.norm_ofNat,hb]
    refine le_trans (b := 10*r*(L^23)⁻¹/(2*(r/2))) (by gcongr) (le_trans ?_ hunit)
    field_simp;norm_num
  · simp only [norm_div,norm_mul,norm_neg,norm_pow,Complex.norm_ofNat,hb]
    refine le_trans (b := 2*r^2*(L^23)⁻¹/(4*(r/2)^2)) (by gcongr) (le_trans ?_ hunit)
    field_simp;norm_num

private theorem drift_le (ha : |a| ≤ L) : ‖(Level.drift a : ℂ)‖ ≤ L^44 := by
  have hβ : |2*√2/(3*π)| ≤ 20 := by
    simpa only [beta,Complex.norm_real,Real.norm_eq_abs] using beta_norm
  have hθ : |a-4| ≤ 2*L := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
    linarith only [ha,h.large]
  rw [Complex.norm_real,Level.drift,AngularCoefficient.drift_eq,
    Real.norm_of_nonneg (by positivity),← sq_abs,← sq_abs (a-4)]
  calc
    _ ≤ 20^2 * (88/25 + (2*L)^2) := by gcongr
    _ ≤ 10^4 * L^2 := by nlinarith only [h.one]
    _ ≤ L^42 * L^2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      linarith only [h.large,le_self_pow₀ h.one (show (42:ℕ) ≠ 0 by decide)]
    _ = _ := by ring

private theorem scalar_le (hp : r/2 ≤ p) (hu : p ≤ 2*r) (ha : |a| ≤ L)
    (h1 : M 1 = (p:ℂ)) (h4 : M 4 = 1/2) :
    ‖(scalarMain a p (scaledWords M) + scalarRemainder a p (scaledWords M) (scaledPure P))/
      (p:ℂ)^2‖ ≤ 10^9*L^4*(L^23)⁻¹/r^2 := by
  have hr := h.pos
  have hl : 0 < L := by linarith only [h.one]
  have hp' : 0 < p := by linarith
  have he : (L^23)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ h.one)
  have hsq : ((L^23)⁻¹)^2 ≤ (L^23)⁻¹ := by
    rw [sq]
    exact mul_le_of_le_one_right (by positivity) he
  have hn : ‖(2:ℂ)‖ ≤ 2 := by norm_num
  rw [signed_eq _ _ _ _ h1 h4,norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg hp'.le]
  have hx := norm_add_le_of_le (h.signedFourth_le hp hu) (norm_mul_le_of_le hn (h.cubic_le hp hu ha))
  calc
    _ ≤ (300*(L^23)⁻¹ + 2*(100*(40*L*(L^23)⁻¹)^2))/(r/2)^2 := by gcongr
    _ ≤ (300*(L^4*(L^23)⁻¹) + 2*(100*(40^2*L^4*(L^23)⁻¹)))/(r/2)^2 := by
      rw [mul_pow (40*L),mul_pow]
      have h2 : L^2 ≤ L^4 := pow_le_pow_right₀ h.one (by decide)
      have h4' : (L^23)⁻¹ ≤ L^4*(L^23)⁻¹ :=
        le_mul_of_one_le_left (by positivity) (one_le_pow₀ h.one)
      gcongr
    _ ≤ _ := by field_simp;norm_num

/-- The late-row scalar test needs only the mixed discrepancies and the pure
probe residuals. The term containing the fourth moment of the cut vanishes.
Paper: Which traces can matter near the end, equation (9). -/
theorem scalar_bound (hr : r ≤ (L^80)⁻¹) (hp : r/2 ≤ p) (hu : p ≤ 2*r)
    (ha : |a| ≤ L) (h1 : M 1 = (p:ℂ)) (h4 : M 4 = 1/2) :
    let U := scaledWords M
    let V := scaledPure P
    ‖(scalarMain a p U + scalarRemainder a p U V)/(p:ℂ)^2 - Level.drift a‖ ≤
      1/(L^18*r^2) := by
  refine (norm_sub_le_of_le (h.scalar_le hp hu ha h1 h4) (h.drift_le ha)).trans ?_
  exact sum_cost h.large h.pos hr

end Control
end EllipsoidFitting.CriticalCLT.PilotWidth.Late
