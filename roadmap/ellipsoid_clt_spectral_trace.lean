import roadmap.ellipsoid_clt_spectral_support
import roadmap.ellipsoid_clt_goe_semicircle

/-!
# Centering the polynomially corrected Gaussian matrix

Low-degree two-trace recursions give dimension-free second moments
for the first three unnormalized trace errors.
-/
noncomputable section
open Matrix MeasureTheory ProbabilityTheory Real MvPolynomial
namespace EllipsoidFitting.CriticalCLT
open TighterWindow Graph.MPInsertion.GaussianIBP Graph.GaussianLinearHilbertMoment
namespace GOE
variable {d : ℕ}

private theorem Eone (d : ℕ) : expect d 1 = 1 := by
  change (∫ z, MvPolynomial.eval z (1 : Poly d) ∂stdGaussianOn (Idx d)) = 1
  simp [stdGaussianOn]

theorem E2 (hd : 0 < d) : expect d (T d 2) = 1 + (d:ℝ)⁻¹ := by
  simpa [T_zero hd,Eone] using single_recursion d 1

theorem E11 (hd : 0 < d) : expect d (T d 1 * T d 1) = 2 * (d:ℝ)⁻¹ ^ 2 := by
  simpa [T_zero hd,Eone,mul_comm] using pair_recursion d 0 1

theorem E13 (hd : 0 < d) : expect d (T d 1 * T d 3) =
    6 * (d:ℝ)⁻¹ ^ 2 * (1+(d:ℝ)⁻¹) := by
  have h := pair_recursion d 0 3
  norm_num [E2 hd] at h
  rw [h]; ring

theorem E4 (hd : 0 < d) : expect d (T d 4) =
    2 + 5*(d:ℝ)⁻¹ + 5*(d:ℝ)⁻¹ ^ 2 := by
  have h := single_recursion d 3
  norm_num [Finset.sum_range_succ,T_zero hd,E11 hd,E2 hd] at h
  rw [h]; ring

theorem E22 (hd : 0 < d) : expect d ((T d 2 - 1)^2) =
    (d:ℝ)⁻¹ ^ 2 * (5+4*(d:ℝ)⁻¹) := by
  have h := pair_recursion d 1 2
  norm_num [T_zero hd,E2 hd] at h
  rw [sq,sub_mul,mul_sub,one_mul,mul_one,map_sub,map_sub,map_sub,h,E2 hd,Eone]
  rw [inv_pow]; ring

theorem E33 (hd : 0 < d) : expect d (T d 3 * T d 3) =
    (d:ℝ)⁻¹ ^ 2 * (24 + 54*(d:ℝ)⁻¹ + 42*(d:ℝ)⁻¹ ^ 2) := by
  have h := pair_recursion d 2 3
  norm_num [Finset.sum_range_succ,T_zero hd,E13 hd,E4 hd] at h
  rw [h]; ring

private theorem eval_error (hd : 0 < d) (n : ℕ) (a : ℝ) (z : Idx d → ℝ) :
    (d:ℝ) * MvPolynomial.eval z (T d n - C a) =
      (normalized (WithLp.toLp 2 z) ^ n).trace - d*a := by
  rw [map_sub,T,map_mul,eval_C,eval_C]
  have he : MvPolynomial.eval z (H d ^ n).trace = (normalized (WithLp.toLp 2 z) ^ n).trace := by
    rw [← eval_H, ← map_pow]
    simp only [Matrix.trace, Matrix.diag_apply, map_sum, evalPolyMatrix_apply]
  rw [he,mul_sub,← mul_assoc,mul_inv_cancel₀ (by positivity : (d:ℝ) ≠ 0),one_mul]

def traceErr (n : ℕ) (a : ℝ) (g : MatE d) := (normalized g ^ n).trace - d*a

theorem error_expectation (hd : 0 < d) {n : ℕ} {a B : ℝ}
    (h : expect d ((T d n - C a)^2) ≤ (d:ℝ)⁻¹ ^ 2 * B) :
    Integrable (fun g => |traceErr n a g|) (stdGaussian (MatE d)) ∧
    (∫ g, |traceErr n a g| ∂stdGaussian (MatE d)) ≤ 1+B := by
  let P := (T d n - C a)^2
  let μ := iidGaussian (Idx d) 1
  have hm : MeasurePreserving (WithLp.toLp 2) μ (stdGaussian (MatE d)) :=
    ⟨by fun_prop,map_pi_eq_stdGaussian⟩
  have hf : Continuous (fun g : MatE d => |traceErr n a g|) := by
    have ht := continuous_toMat (d:=d)
    unfold traceErr normalized symPart
    fun_prop
  rw [← hm.map_eq,integrable_map_measure (by rw [hm.map_eq]; exact hf.aestronglyMeasurable)
    hm.measurable.aemeasurable,integral_map hm.measurable.aemeasurable
      (by rw [hm.map_eq]; exact hf.aestronglyMeasurable)]
  have he (z : Idx d → ℝ) :
      |traceErr n a (WithLp.toLp 2 z)| ≤ 1+(d:ℝ)^2 * MvPolynomial.eval z P := by
    unfold P traceErr
    rw [← eval_error hd,map_pow,← mul_pow]
    generalize (d:ℝ)*_ = x
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (x+1)],by nlinarith [sq_nonneg (x-1)]⟩
  have hi : Integrable (fun z => 1 + (d:ℝ)^2 * MvPolynomial.eval z P) μ :=
    (integrable_const 1).add ((integrable_iid_polynomial_eval 1 P).const_mul _)
  have ha : Integrable (fun z => |traceErr n a (WithLp.toLp 2 z)|) μ :=
    hi.mono' (hf.measurable.comp hm.measurable).aestronglyMeasurable
      (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (abs_nonneg _)]; exact he z)
  refine ⟨ha,(integral_mono ha hi he).trans ?_⟩
  rw [integral_add (integrable_const _) ((integrable_iid_polynomial_eval 1 P).const_mul _),
    integral_const,probReal_univ,one_smul,integral_const_mul]
  change 1 + (d:ℝ)^2 * expect d P ≤ _
  apply add_le_add le_rfl
  apply (mul_le_mul_of_nonneg_left h (sq_nonneg (d:ℝ))).trans
  rw [← mul_assoc,← mul_pow,mul_inv_cancel₀ (by positivity : (d:ℝ) ≠ 0),one_pow,one_mul]

theorem error_bounds (hd : 0 < d) :
    (Integrable (fun g => |traceErr 1 0 g|) (stdGaussian (MatE d)) ∧
      (∫ g, |traceErr 1 0 g| ∂stdGaussian (MatE d)) ≤ 3) ∧
    (Integrable (fun g => |traceErr 2 1 g|) (stdGaussian (MatE d)) ∧
      (∫ g, |traceErr 2 1 g| ∂stdGaussian (MatE d)) ≤ 10) ∧
    (Integrable (fun g => |traceErr 3 0 g|) (stdGaussian (MatE d)) ∧
      (∫ g, |traceErr 3 0 g| ∂stdGaussian (MatE d)) ≤ 121) := by
  have hr : (d:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hd)
  have hr' : (d:ℝ)⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hr
  rw [show (3:ℝ) = 1+2 by norm_num,show (10:ℝ) = 1+9 by norm_num,
    show (121:ℝ) = 1+120 by norm_num]
  refine ⟨error_expectation hd ?_,error_expectation hd ?_,error_expectation hd ?_⟩
  · rw [map_zero,sub_zero,sq,E11 hd,mul_comm]
  · rw [map_one,E22 hd]
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  · rw [map_zero,sub_zero,sq,E33 hd]
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
end GOE

namespace Spectral
open GOE
variable {d : ℕ}

/-- Frobenius cost of subtracting the scalar matrix. -/
def cost (X : Mat d) := |X.trace| / √d

abbrev polyGOE (q p : ℝ) (g : MatE d) := corrected q p (symPart (toMat g))

theorem poly_trace (hd : 0 < d) (q p : ℝ) (g : MatE d) :
    (polyGOE q p g).trace = √((d:ℝ)/2) *
      (traceErr 1 0 g + q/3 * traceErr 2 1 g + p/4*(traceErr 3 0 g - 2*traceErr 1 0 g)) := by
  have he : √(2/(d:ℝ)) • symPart (toMat g) = normalized g := by
    rw [normalized,sqrt_div (by norm_num)]
  have h1 : (symPart (toMat g)).trace = √((d:ℝ)/2) * (normalized g).trace := by
    rw [normalized,trace_smul,smul_eq_mul,sqrt_div (by positivity)]
    field_simp
  unfold polyGOE corrected traceErr
  dsimp only
  rw [he,trace_add,trace_add,h1,trace_smul,trace_smul,smul_eq_mul,smul_eq_mul,
    trace_sub,trace_sub,trace_one,Fintype.card_fin,trace_smul,smul_eq_mul,pow_one,pow_succ _ 2,sq]
  ring

theorem cost_poly_le {q p : ℝ} (hd : 0 < d) (hq : |q| ≤ 1) (hp : |p| ≤ 1) (g : MatE d) :
    cost (polyGOE q p g) ≤ 3 * |traceErr 1 0 g| + |traceErr 2 1 g| + |traceErr 3 0 g| := by
  unfold cost
  rw [poly_trace hd, abs_mul,abs_of_nonneg (sqrt_nonneg _),mul_div_right_comm]
  apply (mul_le_of_le_one_left (abs_nonneg _) (show √((d:ℝ)/2)/√d ≤ 1 from
    (div_le_one (by positivity)).mpr (sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α:=ℝ) d])))).trans
  have ha (x : ℝ) (hx : |x| ≤ 1) (t : ℝ) (ht : 1 ≤ t) (y : ℝ) : |x/t*y| ≤ |y| := by
    rw [abs_mul,abs_div,abs_of_pos (by linarith : 0 < t)]
    exact mul_le_of_le_one_left (abs_nonneg _) ((div_le_self (abs_nonneg _) ht).trans hx)
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) (ha p hp 4 (by norm_num) _)).trans
  have h := abs_sub (traceErr 3 0 g) (2 * traceErr 1 0 g)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
  linarith [ha q hq 3 (by norm_num) (traceErr 2 1 g)]

theorem cost_poly {q p : ℝ} (hd : 0 < d) (hq : |q| ≤ 1) (hp : |p| ≤ 1) :
    Integrable (fun g => cost (polyGOE q p g)) (stdGaussian (MatE d)) ∧
    (∫ g, cost (polyGOE q p g) ∂stdGaussian (MatE d)) ≤ 140 := by
  obtain ⟨⟨h1,h1'⟩,⟨h2,h2'⟩,⟨h3,h3'⟩⟩ := error_bounds hd
  have hi := ((h1.const_mul 3).add h2).add h3
  have hc : Continuous (fun g : MatE d => cost (polyGOE q p g)) := by
    have hh := continuous_toMat (d:=d)
    unfold cost polyGOE corrected symPart
    fun_prop
  have h : Integrable (fun g => cost (polyGOE q p g)) (stdGaussian (MatE d)) :=
    hi.mono' hc.aestronglyMeasurable (ae_of_all _ fun g => by
      rw [Real.norm_of_nonneg (by unfold cost; positivity)]; exact cost_poly_le hd hq hp g)
  refine ⟨h,(integral_mono h hi (cost_poly_le hd hq hp)).trans ?_⟩
  rw [integral_add' ((h1.const_mul 3).add h2) h3,integral_add' (h1.const_mul 3) h2,integral_const_mul]
  linarith

end Spectral
end EllipsoidFitting.CriticalCLT
