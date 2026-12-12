import roadmap.ellipsoid_clt_row_radial_moment
import roadmap.ellipsoid_clt_gaussian_covariance

/-!
# A quadratic Stein identity for the regularized reciprocal of the energy
-/
noncomputable section
open Matrix MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT.PilotWidth
open TighterWindow RowVariation Spectral GaussianPath
variable {d : ℕ} {K : SectionCone (MatE d)} {u : ℝ}
namespace Radial


def f (u e : ℝ) := wave u e / ((1+e:ℝ):ℂ)
def coeff (u e : ℝ) := 2 * ((u:ℂ)*Complex.I*f u e - f u e / ((1+e:ℝ):ℂ))

lemma norm_f {e : ℝ} (he : 0 ≤ e) (u : ℝ) : ‖f u e‖ = 1/(1+e) := by
  rw [f,norm_div,wave_norm,Complex.norm_real,Real.norm_of_nonneg (by linarith)]

lemma norm_coeff {e : ℝ} (he : 0 ≤ e) (u : ℝ) : ‖coeff u e‖ ≤ 2*(|u|+1) := by
  have h : ‖f u e‖ ≤ 1 := by rw [norm_f he];exact div_le_self zero_le_one (by linarith)
  unfold coeff
  rw [norm_mul,Complex.norm_ofNat]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    norm_div,Complex.norm_real,Real.norm_of_nonneg (by linarith : 0 ≤ 1+e)]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) h)
    ((div_le_self (norm_nonneg _) (by linarith)).trans h)

lemma chain {γ : ℝ → MatE d} {w : MatE d} {s : ℝ} (K : SectionCone (MatE d)) (u : ℝ)
    (h : HasDerivAt γ w s) :
    HasDerivAt (fun t => f u (K.energy (γ t)))
      (⟪K.proj (γ s),w⟫ • coeff u (K.energy (γ s))) s := by
  have he : HasDerivAt (fun t => K.energy (γ t)) (2*⟪K.proj (γ s),w⟫) s :=
    (K.energy_hasFDeriv _).comp_hasDerivAt _ h
  have hn : ((1+K.energy (γ s):ℝ):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by linarith [K.energy_nonneg (γ s)])
  have hh := (wave_deriv u he).div (he.const_add 1).ofReal_comp hn
  convert hh using 1
  · rfl
  unfold coeff f
  rw [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_ofNat]
  field_simp

lemma cont_f (K : SectionCone (MatE d)) (u : ℝ) : Continuous (fun g => f u (K.energy g)) := by
  have he := K.continuous_energy
  unfold f wave
  have hw : Continuous (fun g => Complex.exp (↑(u * K.energy g) * Complex.I)) := by fun_prop
  have hd : Continuous (fun g => ((1+K.energy g:ℝ):ℂ)) := by fun_prop
  exact hw.div hd (fun g => Complex.ofReal_ne_zero.mpr (by linarith [K.energy_nonneg g]))

lemma cont_coeff (K : SectionCone (MatE d)) (u : ℝ) :
    Continuous (fun g => coeff u (K.energy g)) := by
  have he := K.continuous_energy
  have hf := cont_f K u
  unfold coeff
  exact continuous_const.mul ((continuous_const.mul hf).sub (hf.div (by fun_prop)
    (fun g => Complex.ofReal_ne_zero.mpr (by linarith [K.energy_nonneg g]))))

lemma test (K : SectionCone (MatE d)) (u : ℝ) (L : ℂ →L[ℝ] ℝ) :
    Offset.Test (fun g => L (f u (K.energy g)))
      (fun g => L (coeff u (K.energy g)) • K.proj g) (‖L‖ * (2*(|u|+1))) := by
  refine ⟨L.continuous.comp (cont_f K u),(L.continuous.comp (cont_coeff K u)).smul K.continuous_proj,
    by positivity,fun g => ?_,fun g => ?_,?_⟩
  · apply (L.le_opNorm _).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [norm_f (K.energy_nonneg g)]
    apply (div_le_self zero_le_one (by linarith [K.energy_nonneg g])).trans
    linarith [abs_nonneg u]
  · rw [norm_smul]
    exact mul_le_mul ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (norm_coeff (K.energy_nonneg g) u) (norm_nonneg _))) (by linarith [K.proj_norm_le g])
        (norm_nonneg _) (by positivity)
  · intro γ w s h
    rw [real_inner_smul_left,mul_comm,← smul_eq_mul,← map_smul]
    exact L.hasFDerivAt.comp_hasDerivAt s (chain K u h)

def left (K : SectionCone (MatE d)) (u : ℝ) (g : MatE d) :=
  noise g • f u (K.energy g)
def right (K : SectionCone (MatE d)) (u : ℝ) (g : MatE d) :=
  K.energy g • coeff u (K.energy g)

theorem left_int (hd : 0 < d) (K : SectionCone (MatE d)) (u : ℝ) :
    Integrable (left K u) (stdGaussian (MatE d)) := by
  have hf := cont_f K u
  refine (noise_integrable hd).norm.mono' (by unfold left noise; fun_prop) ?_
  exact .of_forall fun g => by
    rw [left,norm_smul,norm_f (K.energy_nonneg g)]
    exact mul_le_of_le_one_right (norm_nonneg _) (div_le_self zero_le_one
      (by linarith [K.energy_nonneg g]))

theorem right_int (K : SectionCone (MatE d)) (u : ℝ) :
    Integrable (right K u) (stdGaussian (MatE d)) := by
  have hf := cont_coeff K u
  have he := K.continuous_energy
  have hi : Integrable (fun g => ‖g‖^2) (stdGaussian (MatE d)) :=
    IsGaussian.memLp_two_id.norm.integrable_sq
  refine (hi.mul_const (2*(|u|+1))).mono' (by unfold right; fun_prop) ?_
  exact .of_forall fun g => by
    rw [right,norm_smul,Real.norm_of_nonneg (K.energy_nonneg _)]
    exact mul_le_mul (K.energy_le _) (norm_coeff (K.energy_nonneg _) u) (norm_nonneg _) (by positivity)

theorem stein_sym (hd : 0 < d) (hs : ∀ x ∈ K, (toMat x).PosSemidef) (u : ℝ) :
    (∫ g, left K u g ∂stdGaussian (MatE d)) = ∫ g, right K u g ∂stdGaussian (MatE d) := by
  have he (L : ℂ →L[ℝ] ℝ) :
      L (∫ g, left K u g ∂stdGaussian (MatE d)) =
      L (∫ g, right K u g ∂stdGaussian (MatE d)) := by
    rw [← L.integral_comp_comm (left_int hd K u),← L.integral_comp_comm (right_int K u)]
    have hi := Offset.quadratic_stein (sym d) (test K u L)
    rw [sym_mean hd] at hi
    have hh (x : MatE d) : ⟪K.proj x,sym d x⟫ = K.energy x := by
      rw [real_inner_comm,sym_pair x _ (hs _ (K.proj_mem x)).isHermitian.isSymm,K.inner_proj,K.energy_eq]
    simp only [real_inner_smul_left,hh] at hi
    simp only [left,right,map_smul,smul_eq_mul,noise]
    simpa only [mul_comm] using hi
  exact Complex.ext (he Complex.reCLM) (he Complex.imCLM)

end Radial
end EllipsoidFitting.CriticalCLT.PilotWidth
