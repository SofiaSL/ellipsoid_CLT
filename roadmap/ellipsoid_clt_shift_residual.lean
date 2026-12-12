import roadmap.ellipsoid_clt_shift_conditional

/-!
# Integrated cost of the finite-size contractions
-/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Matrix
open scoped RealInnerProductSpace Matrix.Norms.L2Operator Topology
namespace EllipsoidFitting.CriticalCLT.PilotWidth.Shift
open TighterWindow Spectral RowVariation GOE GOE.Mixed
variable {d : ℕ} {q a b : ℝ}

def charge (g : MatE d) : ℝ := ‖g‖^2/(d:ℝ) + d + ⟪ofMat (1 : Mat d),g⟫^2

lemma charge_cost (hd : 0 < d) : Integrable charge (stdGaussian (MatE d)) ∧
    (∫ g, charge g ∂stdGaussian (MatE d)) = 3*d := by
  have h1 : MemLp id 2 (stdGaussian (MatE d)) := IsGaussian.memLp_two_id
  have hi := (h1.const_inner (𝕜:=ℝ) (ofMat (1 : Mat d))).integrable_sq
  simp only [id_eq] at hi
  have hj := (integrable_norm_sq_matE (d:=d)).div_const (d:ℝ)
  have hk := hj.fun_add (integrable_const (d:ℝ))
  refine ⟨hk.add hi,?_⟩
  unfold charge
  rw [integral_add hk hi,integral_add hj (integrable_const _),integral_div,integral_norm_sq_matE,
    integral_const,probReal_univ,one_smul]
  simp_rw [sq (⟪_,_⟫ : ℝ)]
  rw [GaussianPath.std_inner,real_inner_self_eq_norm_sq,identity_norm,Real.sq_sqrt (by positivity)]
  field_simp
  ring

lemma scale_trace (hd : 0 < d) (g : MatE d) :
    √((d:ℝ)/2)*(normalized g).trace = ⟪ofMat (1 : Mat d),g⟫ := by
  rw [real_inner_comm,inner_ofMat,frobInner_one_right,normalized,trace_smul,smul_eq_mul,
    trace_symPart,sqrt_div (by positivity)]
  field_simp

lemma scale_pair (hd : 0 < d) (g v : MatE d) :
    |√((d:ℝ)/2)*(toMat v * normalized g).trace| ≤ ‖v‖*‖g‖ := by
  have h : √((d:ℝ)/2) • normalized g = symPart (toMat g) := by
    rw [normalized,smul_smul,sqrt_div (by positivity),show (√d/√2)*(√2/√d) = (1:ℝ) by field_simp,
      one_smul]
  have h' := test_pair _ (symPart_isHermitian (toMat g)) v
  rw [← h,mul_smul_comm,trace_smul,smul_eq_mul,h] at h'
  rw [← h',← Real.norm_eq_abs,mul_comm]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (symPart_norm g) (norm_nonneg _))

private lemma charge_pair {D x z : ℝ} (hD : 0 < D) (_hx : 0 ≤ x) :
    (3*x*x+√D*x*|z|)/4*D⁻¹ ≤ x^2/D + D + z^2 := by
  field_simp
  nlinarith only [sq_nonneg (x-√D*|z|),sq_nonneg D,
    show (√D*|z|)^2 = D*z^2 by rw [mul_pow,sq_sqrt hD.le,sq_abs],
    mul_nonneg hD.le (sq_nonneg z)]

lemma residual_control (hd : 0 < d) (hab : a^2+b^2=1) (i : Bool)
    (K : SectionCone (MatE d)) (g : MatE d) :
    |residual i a b g (K.proj g)| ≤ charge g := by
  have hD : 0 < (d:ℝ) := by positivity
  have hv : |(toMat (K.proj g)).trace| ≤ √d*‖g‖ := by
    apply (trace_frob_bound _).trans
    rw [ofMat_toMat]
    exact mul_le_mul_of_nonneg_left (K.proj_norm_le _) (by positivity)
  have hb : b^2 ≤ 1 := by linarith [sq_nonneg a]
  have ha : |a| ≤ 1 := abs_le.mpr (by constructor <;> nlinarith [sq_nonneg b])
  cases i
  · simp only [residual,Bool.false_eq_true,↓reduceIte,abs_mul,abs_of_nonneg (sq_nonneg b),
      abs_of_nonneg (by positivity : 0 ≤ √((d:ℝ)/2)/3),abs_of_nonneg (by positivity : 0 ≤ (d:ℝ)⁻¹)]
    refine (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul
      (div_le_div_of_nonneg_right (sqrt_le_sqrt (by linarith : (d:ℝ)/2 ≤ d))
        (by norm_num)) hb (sq_nonneg _) (by positivity)) (by positivity)) hv
          (abs_nonneg _) (by positivity)).trans ?_
    rw [show √d/3 * 1 * (d:ℝ)⁻¹ * (√d*‖g‖) = ‖g‖/3 by
      field_simp;rw [Real.sq_sqrt (by positivity)]]
    unfold charge
    field_simp
    nlinarith [sq_nonneg (‖g‖-(d:ℝ)),mul_nonneg hD.le (sq_nonneg ⟪ofMat (1 : Mat d),g⟫)]
  · let v := K.proj g
    have hh : |√((d:ℝ)/2)*(3*(toMat v * normalized g).trace +
        (toMat v).trace*(normalized g).trace)| ≤
        3*‖g‖*‖g‖+√d*‖g‖*|⟪ofMat (1 : Mat d),g⟫| := by
      rw [mul_add,mul_left_comm _ (3:ℝ),mul_left_comm _ (toMat v).trace,scale_trace hd]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3),abs_mul (toMat v).trace,mul_assoc (3:ℝ)]
      exact add_le_add (mul_le_mul_of_nonneg_left ((scale_pair hd g v).trans
        (mul_le_mul_of_nonneg_right (K.proj_norm_le _) (norm_nonneg _))) (by norm_num))
        (mul_le_mul_of_nonneg_right hv (abs_nonneg _))
    simp only [residual,↓reduceIte]
    rw [show ∀ x : ℝ, √((d:ℝ)/2)/4*(a*b^2)*(d:ℝ)⁻¹*x =
      a*b^2*(√((d:ℝ)/2)*x/4*(d:ℝ)⁻¹) from fun x => by ring,abs_mul]
    have hh1 : |a*b^2| ≤ 1 := by
      rw [abs_mul,abs_of_nonneg (sq_nonneg b)]
      exact (mul_le_of_le_one_left (sq_nonneg b) ha).trans hb
    apply (mul_le_of_le_one_left (abs_nonneg _) hh1).trans
    rw [abs_mul,abs_div,abs_of_nonneg (by positivity : 0 ≤ (d:ℝ)⁻¹),abs_of_pos (by norm_num : (0:ℝ)<4)]
    exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hh (by norm_num))
      (by positivity)).trans (charge_pair hD (norm_nonneg _))

end EllipsoidFitting.CriticalCLT.PilotWidth.Shift
