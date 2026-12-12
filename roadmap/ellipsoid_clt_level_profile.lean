import roadmap.ellipsoid_clt_level_pair
import roadmap.ellipsoid_clt_row_profile

/-!
# The integral of the limiting polynomial for any level

All dependence on the fixed level is retained in the drift and in a
constant controlling the integrable tails.
-/

noncomputable section
open Real Set MeasureTheory ProbabilityTheory
namespace EllipsoidFitting.CriticalCLT.Level
open RowVariation (signedPolynomial leading leading_norm line line_norm_sq line_ne
  normalPart_integral normalProfile normalProfile_integral normalProfile_tail tilt_int)

variable (θ : ℝ)

def drift (θ : ℝ) := AngularCoefficient.drift (2*√2/(3*π)) θ

def profileSize (θ : ℝ) := 10000000000000*(1+|θ|)^6

theorem profileSize_pos : 0 < profileSize θ := by unfold profileSize;positivity

/-! ## An integrable envelope -/

private theorem cubic_norm {z t : ℂ} {M : ℝ} (ha' : |θ| ≤ M) (hm : 1 ≤ M) (hz : ‖z‖ ≤ M) (ht : ‖t‖ ≤ M) :
    ‖(θ:ℂ)*z + 32/15*z^3 - 32/5*z^2*t + 12/5*z*t^2‖ ≤ 20*M^3 := by
  have hM : 0 ≤ M := by linarith
  refine (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
    (add_le_add (norm_add_le _ _) le_rfl)) le_rfl).trans ?_)
  simp only [norm_mul,norm_div,norm_pow,Complex.norm_ofNat]
  have ha : ‖(θ:ℂ)‖ ≤ M := by simpa using ha'
  refine le_trans (b := M*M + 32/15*M^3 + 32/5*M^2*M + 12/5*M*M^2) (by gcongr) ?_
  linarith only [pow_le_pow_right₀ hm (show 2 ≤ (3:ℕ) by decide),show 0 ≤ M^3 by positivity]

theorem limitPoly_bound {s u M : ℝ} (ha' : |θ| ≤ M) (hm : 1 ≤ M) (hz : ‖line u‖ ≤ M) (ht : |s| ≤ M) :
    ‖limitPoly θ s u‖ ≤ 1000*M^6 := by
  have hb : ‖((2*√2/(3*π):ℝ):ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_of_nonneg (by positivity),div_le_one (by positivity)]
    linarith [Real.pi_gt_three,show √2 ≤ 2 by rw [Real.sqrt_le_iff];norm_num]
  have hs : ‖(s:ℂ)‖ ≤ M := by rw [Complex.norm_real,Real.norm_eq_abs];exact ht
  have hr : ‖(√2:ℂ)‖ ≤ 2 := by
    rw [Complex.norm_real,Real.norm_of_nonneg (by positivity),Real.sqrt_le_iff];norm_num
  have hM : 0 ≤ M := by linarith
  have ha : ‖line u-2*(s:ℂ)‖ ≤ 3*M := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,Complex.norm_ofNat]
    linarith
  rw [limitPoly,RowVariation.signedPolynomial]
  refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
  simp only [norm_mul,norm_pow,norm_div,Complex.norm_ofNat]
  have hc := cubic_norm θ ha' hm hz hs
  refine le_trans (b := 2*M^2*(3*M)^2 + 8*1^2*M^2*M^2 + (2*1*(20*M^3))^2/2)
    (by gcongr) ?_
  linarith only [pow_le_pow_right₀ hm (show 4 ≤ (6:ℕ) by decide),show 0 ≤ M^6 by positivity]

private theorem line_bound (u : ℝ) : ‖line u‖ ≤ 1+|u| := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_one,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]

theorem limitPoly_envelope {s : ℝ} (hs : 0 ≤ s) (u : ℝ) :
    ‖leading s u*limitPoly θ s u‖ ≤ profileSize θ*Real.exp (-7/8*s - u^2/4) := by
  let x := 1+s/8+u^2/4
  have hx : 0 ≤ x := by unfold x;positivity
  have hu : ‖line u‖ ≤ 8*x := by
    refine (line_bound _).trans ?_
    unfold x
    nlinarith [sq_nonneg (|u|-1),sq_abs u]
  have h0 : 1 ≤ 8*x := by unfold x;linarith [sq_nonneg u]
  have hM : 8*x ≤ (1+|θ|)*(8*x) := le_mul_of_one_le_left (by positivity) (by simp)
  have hN : |θ| ≤ (1+|θ|)*(8*x) := (show |θ| ≤ 1+|θ| by linarith).trans
    (le_mul_of_one_le_right (by positivity) h0)
  have ht := limitPoly_bound θ hN (h0.trans hM) (hu.trans hM)
    ((show |s| ≤ 8*x by rw [abs_of_nonneg hs];unfold x;linarith [sq_nonneg u]).trans hM)
  have h1 := Real.pow_div_factorial_le_exp x hx 6
  norm_num [Nat.factorial] at h1
  have h2 : 1000*(8*x)^6 ≤ 200000000000*Real.exp x := by
    linarith only [h1,Real.exp_pos x]
  have h3 : 1000*((1+|θ|)*(8*x))^6 ≤ (1+|θ|)^6*(200000000000*Real.exp x) := by
    rw [mul_pow,mul_left_comm]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  rw [norm_mul,leading_norm]
  refine (mul_le_mul_of_nonneg_left (ht.trans h3) (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm,mul_left_comm (Real.exp _) _,← Real.exp_add,
    show -s+(1-u^2)/2+x = 3/2+(-7/8*s-u^2/4) by unfold x;ring,Real.exp_add,← mul_assoc]
  have he : Real.exp (3/2) ≤ 9 := by
    refine (Real.exp_le_exp.mpr (by norm_num : (3:ℝ)/2 ≤ 1+1)).trans ?_
    rw [Real.exp_add]
    nlinarith [Real.exp_one_lt_d9,Real.exp_pos 1]
  unfold profileSize
  have hi := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (show 0 ≤ 200000000000*(1+|θ|)^6 by positivity))
    (Real.exp_pos (-7/8*s-u^2/4)).le
  linarith only [hi,show 0 ≤ (1+|θ|)^6 * Real.exp (-7/8*s-u^2/4) by positivity]

/-! ## Inversion and the ray integral -/

def angularProfile (s : ℝ) : ℂ := 2 * ((2*(π:ℂ))⁻¹ *
    ∫ u, leading s u * limitPoly θ s u / (line u)^2)

open private RowVariation.poly_int RowVariation.series_int RowVariation.polynomial_eq
  from roadmap.ellipsoid_clt_fourier_correction

theorem angularProfile_integrable (s : ℝ) :
    Integrable fun u => leading s u * limitPoly θ s u / (line u)^2 := by
  simp_rw [mul_div_assoc,limitPoly,fun u => RowVariation.polynomial_eq (2*√2/(3*π)) θ (line u) (s:ℂ) (line_ne u)]
  exact (RowVariation.poly_int _ s).1

theorem angularProfile_integral : Integrable (angularProfile θ) ∧
    (∫ s in Ioi (0:ℝ), angularProfile θ s) = ↑(drift θ) := by
  constructor
  · unfold angularProfile
    simp_rw [mul_div_assoc,limitPoly,fun u s => RowVariation.polynomial_eq (2*√2/(3*π)) θ (line u) (s:ℂ) (line_ne u),
      fun s => (RowVariation.poly_int (AngularCoefficient.terms (2*√2/(3*π)) θ) s).2]
    apply Integrable.const_mul
    apply (RowVariation.series_int _ _).1
    simp only [AngularCoefficient.terms,List.mem_cons,List.not_mem_nil,or_false]
    rintro x (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> dsimp only <;> decide
  unfold angularProfile
  rw [integral_const_mul]
  exact RowVariation.signedPolynomial_integral _ _

theorem angularProfile_bound {s : ℝ} (hs : 0 ≤ s) :
    ‖angularProfile θ s‖ ≤ profileSize θ*Real.exp (-7/8*s) := by
  have hC := profileSize_pos θ
  let B := profileSize θ*Real.exp (-7/8*s)
  have hb : 0 ≤ B := by unfold B;positivity
  have h (u : ℝ) : ‖leading s u * limitPoly θ s u / (line u)^2‖ ≤ B*(1+u^2)⁻¹ := by
    rw [norm_div,norm_pow,line_norm_sq,div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ((limitPoly_envelope θ hs u).trans ?_) (by positivity)
    unfold B
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [sq_nonneg u])) (by positivity)
  have hu := norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul B) (.of_forall h)
  rw [integral_const_mul,integral_univ_inv_one_add_sq] at hu
  rw [angularProfile,norm_mul,norm_mul,norm_inv,norm_mul,Complex.norm_ofNat,Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu
    (by positivity : 0 ≤ (2*π)⁻¹)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  unfold B
  field_simp

/-! ## Combined profile for the fixed probe -/

def profile (d : ℕ) (w s : ℝ) := normalProfile w s + angularProfile θ s / d

def profileKernel (d : ℕ) (w s u : ℝ) : ℂ :=
  leading s u * (1 + (w:ℂ)*s^2/2 + limitPoly θ s u / d)

open private RowVariation.normal_int RowVariation.normal_tilt from roadmap.ellipsoid_clt_row_fourier

theorem profileKernel_integral (d : ℕ) (w s : ℝ) :
    Integrable (fun u => profileKernel θ d w s u / (line u)^2) ∧
    (π:ℝ)⁻¹ • (∫ u, profileKernel θ d w s u / (line u)^2) = profile θ d w s := by
  have hi := tilt_int measurable_id measurable_const (RowVariation.normal_int (-s))
  simp_rw [RowVariation.normal_tilt] at hi
  have hj := angularProfile_integrable θ s
  let a := (1 + (w:ℂ)*s^2/2)
  have he (u : ℝ) : profileKernel θ d w s u / (line u)^2 =
      a*(leading s u / (line u)^2) + (leading s u * limitPoly θ s u / (line u)^2)/d := by
    unfold profileKernel a
    ring
  have hf : Integrable fun u => leading s u / (line u)^2 := hi
  have h1 := hf.const_mul a
  have h2 := hj.div_const (d:ℂ)
  refine ⟨?_,?_⟩
  · simp_rw [he]
    exact h1.fun_add h2
  simp_rw [he]
  rw [integral_add h1 h2,integral_const_mul,integral_div,profile,RowVariation.normalProfile,
    angularProfile,normalPart_integral]
  simp only [Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_mul,Complex.ofReal_ofNat]
  unfold RowVariation.leading a
  ring

theorem profile_integral (d : ℕ) (w : ℝ) : IntegrableOn (profile θ d w) (Ioi 0) ∧
    (∫ s in Ioi (0:ℝ), profile θ d w s) = 1/2 + (w:ℂ)/8 + (drift θ)/d := by
  have hi := (normalProfile_integral w).1
  have hj := ((angularProfile_integral θ).1.div_const (d:ℂ)).integrableOn (s := Ioi 0)
  refine ⟨hi.fun_add hj,?_⟩
  unfold profile
  rw [integral_add hi hj,integral_div,(normalProfile_integral w).2,(angularProfile_integral θ).2]

theorem profile_cutoff {d : ℕ} {w b η : ℝ} (hw : |w| ≤ 1) (hb : 0 < b)
    (hb' : 3*log d/4 ≤ b) (h : Spectral.ProbeScale d (log d) η) :
    ‖(∫ s in Ioc (0:ℝ) b, profile θ d w s) - (1/2 + (w:ℂ)/8 + (drift θ)/d)‖ ≤
      (3*Real.exp 32+2*profileSize θ)*η^3 := by
  have hC := profileSize_pos θ
  have hd := h.dim
  have h0 := h.pos
  have h1 := (profile_integral θ d w).1.mono_set (s := Ioc 0 b) Ioc_subset_Ioi_self
  have h2 := (profile_integral θ d w).1.mono_set (Ioi_subset_Ioi hb.le)
  have hu := setIntegral_union (Ioc_disjoint_Ioi (le_refl b)) measurableSet_Ioi h1 h2
  rw [Ioc_union_Ioi_eq_Ioi hb.le,(profile_integral θ d w).2] at hu
  rw [hu,sub_add_cancel_left,norm_neg]
  let a := 3*Real.exp 32
  let c := profileSize θ/(d:ℝ)
  have hn := (integrableOn_exp_mul_Ioi (by norm_num : (-7:ℝ) < 0) b).const_mul a
  have ha := (integrableOn_exp_mul_Ioi (by norm_num : (-7:ℝ)/8 < 0) b).const_mul c
  refine (norm_integral_le_of_norm_le (hn.fun_add ha) ?_).trans ?_
  · rw [ae_restrict_iff' measurableSet_Ioi]
    refine .of_forall fun s hs => ?_
    have hs' := hb.le.trans (mem_Ioi.mp hs).le
    refine (norm_add_le _ _).trans (add_le_add (normalProfile_tail hw hs') ?_)
    rw [norm_div,Complex.norm_natCast,show c = _ from rfl,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (angularProfile_bound θ hs') hd.le
  rw [integral_add hn ha,integral_const_mul,integral_const_mul,
    integral_exp_mul_Ioi (by norm_num : (-7:ℝ) < 0),
    integral_exp_mul_Ioi (by norm_num : (-7:ℝ)/8 < 0)]
  have hh : 1/(d:ℝ)^3 ≤ (η^3)^2 := by
    rw [div_le_iff₀ (by positivity)]
    have he := one_le_pow₀ (n := 6) h.lower
    rw [mul_pow,show (6:ℕ) = 2*3 by decide,pow_mul (√d),sq_sqrt hd.le] at he
    rw [show (2*3:ℕ) = 6 by decide] at he
    linarith only [he]
  have hs : Real.exp (-7*b) ≤ η^3 := by
    rw [← sq_le_sq₀ (by positivity) (by positivity)]
    refine le_trans ?_ hh
    rw [sq,← Real.exp_add,one_div,← Real.exp_log (by positivity : 0 < (d:ℝ)^3),
      ← Real.exp_neg,Real.log_pow,Real.exp_le_exp]
    norm_num
    linarith
  have ht : Real.exp (-7/8*b)/d ≤ η^3 := by
    rw [← sq_le_sq₀ (by positivity) (by positivity)]
    refine le_trans ?_ hh
    rw [div_pow,div_le_iff₀ (by positivity),
      show 1/(d:ℝ)^3*(d:ℝ)^2 = (d:ℝ)⁻¹ by field_simp,sq,← Real.exp_add]
    exact (Real.exp_le_exp.mpr (show -7/8*b+-7/8*b ≤ -log d by linarith)).trans_eq
      (by rw [Real.exp_neg,Real.exp_log hd])
  unfold a c
  rw [show profileSize θ/(d:ℝ) * (-Real.exp (-7/8*b) / (-7/8)) =
      (8*profileSize θ/7)*(Real.exp (-7/8*b)/d) by ring]
  linarith only [mul_le_mul_of_nonneg_left hs (Real.exp_pos 32).le,
    mul_le_mul_of_nonneg_left ht (profileSize_pos θ).le,show 0 ≤ profileSize θ*η^3 by positivity,
    show 0 ≤ Real.exp 32*η^3 by positivity,show 0 ≤ η^3 by positivity]


end EllipsoidFitting.CriticalCLT.Level
