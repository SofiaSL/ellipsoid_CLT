import Ellipsoid.CLT.level_scalar
import Ellipsoid.CLT.residual

/-! # Moments of a quadratic form in one Gaussian row

The centered form divided by √2 has variance equal to the squared
Frobenius norm. Its fourth cumulant is twelve times the sum of fourth
powers of the eigenvalues. Keeping a separate deterministic shift allows
linear combinations of tests at different levels.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Real Finset Matrix
open scoped RealInnerProductSpace Matrix.Norms.L2Operator
namespace EllipsoidFitting.CriticalCLT.CovarianceCut
open TighterWindow

variable {d : ℕ}

/-! ## Normalization and linearity -/

/-- A quadratic statistic with the matrix coefficient and the mean separated.
Paper: Companion Proposition 8.3, equation (8.4). -/
def quadratic (P : MatE d) (m : ℝ) (g : Fin d → ℝ) :=
  (g ⬝ᵥ (toMat P *ᵥ g) - (toMat P).trace) / √2 + m

lemma quadratic_add (P Q : MatE d) (m n : ℝ) (g : Fin d → ℝ) :
    quadratic (P + Q) (m + n) g = quadratic P m g + quadratic Q n g := by
  rw [quadratic, show toMat (P + Q) = toMat P + toMat Q from rfl, add_mulVec,
    dotProduct_add, trace_add, quadratic, quadratic]
  ring

lemma quadratic_sub (P Q : MatE d) (m n : ℝ) (g : Fin d → ℝ) :
    quadratic (P - Q) (m - n) g = quadratic P m g - quadratic Q n g := by
  rw [quadratic, show toMat (P - Q) = toMat P - toMat Q from rfl, sub_mulVec,
    dotProduct_sub, trace_sub, quadratic, quadratic]
  ring

lemma quadratic_smul (t : ℝ) (P : MatE d) (m : ℝ) (g : Fin d → ℝ) :
    quadratic (t • P) (t * m) g = t * quadratic P m g := by
  rw [quadratic, show toMat (t • P) = t • toMat P from rfl, smul_mulVec,
    dotProduct_smul, trace_smul, smul_eq_mul, smul_eq_mul, quadratic]
  ring

theorem row_quadratic (a p : ℝ) (P : MatE d) (g : Fin d → ℝ) :
    ⟪Level.rowVector a g, P⟫ / p =
      quadratic (((d:ℝ)*p)⁻¹ • P) (a * (toMat P).trace / (√2 * d^2 * p)) g := by
  rw [Level.rowVector, real_inner_comm, inner_ofMat, frobInner_comm, Level.row_inner,
    quadratic, show toMat (((d:ℝ)*p)⁻¹ • P) = ((d:ℝ)*p)⁻¹ • toMat P from rfl,
    smul_mulVec, dotProduct_smul, trace_smul, smul_eq_mul, smul_eq_mul]
  simp only [div_eq_mul_inv, mul_inv, ← inv_pow]
  ring

lemma quadratic_pow_integrable (P : MatE d) (m : ℝ) (j : ℕ) :
    Integrable (fun g => quadratic P m g ^ j) (standardPointLaw d) := by
  simp_rw [quadratic, add_pow]
  exact integrable_finsetSum _ fun k _ =>
    ((SupportAlignment.residual_int (toMat P) k).mul_const _).mul_const _

lemma quadratic_fourth_integrable (P : MatE d) (m : ℝ) :
    Integrable (fun g => quadratic P m g ^ 4) (standardPointLaw d) :=
  quadratic_pow_integrable P m 4

lemma row_mean_le (a : ℝ) (P : MatE d) {p : ℝ} (hd : 0 < d) (hp : 0 < p) :
    |a * (toMat P).trace / (√2 * d^2 * p)| ≤ |a| * ‖((d:ℝ)*p)⁻¹ • P‖ / √d := by
  have ht : |(toMat P).trace| ≤ √d * ‖P‖ := by
    rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs, mul_pow,
      sq_sqrt (Nat.cast_nonneg _)]
    have h := trace_sq_le_frob (toMat P)
    rwa [← norm_sq_ofMat, ofMat_toMat] at h
  rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < √2 * d^2 * p),
    norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ ((d:ℝ)*p)⁻¹)]
  calc
    _ ≤ |a| * (√d * ‖P‖) / ((d:ℝ)^2 * p) :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left ht (abs_nonneg _)) (by positivity)
        (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity)
          (one_le_sqrt.mpr (by norm_num : (1:ℝ) ≤ 2))) hp.le)
    _ = _ := by field_simp; rw [sq_sqrt (by positivity)]; ring

/-! ## Shifted moments -/

open SupportAlignment (residual residual_int quadratic_cube)

private lemma shifted_moment (P : MatE d) (m : ℝ) (j : ℕ) :
    (∫ g, quadratic P m g ^ j ∂standardPointLaw d) =
      ∑ k ∈ range (j+1), (∫ g, residual (toMat P) g ^ k ∂standardPointLaw d) *
        m^(j-k) * (j.choose k : ℝ) := by
  change (∫ g, (residual (toMat P) g + m)^j ∂standardPointLaw d) = _
  simp_rw [add_pow]
  rw [integral_finsetSum _ (fun k _ => ((residual_int (toMat P) k).mul_const _).mul_const _)]
  simp only [integral_mul_const]

private lemma residual_one (P : MatE d) (hs : (toMat P).IsHermitian) :
    (∫ g, residual (toMat P) g ∂standardPointLaw d) = 0 := by
  simp only [SupportAlignment.residual, integral_div]
  erw [(quadForm_centered_moments hs).1, zero_div]

private lemma residual_second (P : MatE d) (hs : (toMat P).IsHermitian) :
    (∫ g, residual (toMat P) g ^ 2 ∂standardPointLaw d) = ‖P‖^2 := by
  have hn : ∑ i, ∑ j, toMat P i j ^ 2 = ‖P‖^2 := by
    rw [← ofMat_toMat P, norm_sq_ofMat, frobInner_eq_sum]
    simp only [toMat_ofMat, sq]
  simp only [SupportAlignment.residual, div_pow, integral_div]
  erw [(quadForm_centered_moments hs).2, hn, sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

/-- The shift contributes its square to the second moment.
Paper: Companion Proposition 8.3, equation (8.4). -/
theorem quadratic_second (P : MatE d) (m : ℝ) (hs : (toMat P).IsHermitian) :
    (∫ g, quadratic P m g ^ 2 ∂standardPointLaw d) = ‖P‖^2 + m^2 := by
  rw [shifted_moment]
  simp [sum_range_succ, residual_one P hs, residual_second P hs, add_comm]

/-! ## The fourth cumulant in the eigenbasis -/

private lemma cumulant_sum {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ι → Ω → ℝ}
    (hind : iIndepFun X μ) (hmeas : ∀ i, Measurable (X i))
    (hint : ∀ i j, j ≤ 4 → Integrable (fun ω => X i ω ^ j) μ)
    (hz : ∀ i, (∫ ω, X i ω ∂μ) = 0) (s : Finset ι) :
    (∀ j ≤ 4, Integrable (fun ω => (∑ i ∈ s, X i ω) ^ j) μ) ∧
    (∫ ω, (∑ i ∈ s, X i ω) ∂μ) = 0 ∧
    (∫ ω, (∑ i ∈ s, X i ω) ^ 4 ∂μ) - 3*(∫ ω, (∑ i ∈ s, X i ω) ^ 2 ∂μ)^2 =
      ∑ i ∈ s, ((∫ ω, X i ω ^ 4 ∂μ) - 3*(∫ ω, X i ω ^ 2 ∂μ)^2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    obtain ⟨hI, hZ, hC⟩ := ih
    have h : IndepFun (fun ω => ∑ j ∈ s, X j ω) (X i) μ := by
      simpa only [← Finset.sum_apply] using hind.indepFun_finsetSum_of_notMem hmeas hi
    have hm : Measurable (fun ω => ∑ j ∈ s, X j ω) :=
      Finset.measurable_sum _ fun j _ => hmeas j
    obtain ⟨h₂, h₄⟩ := moments_add_of_indep h hm (hmeas i) hI (hint i) hZ (hz i)
    simp only [sum_insert hi, show ∀ ω, X i ω + ∑ j ∈ s, X j ω =
      (∑ j ∈ s, X j ω) + X i ω from fun _ => add_comm _ _]
    refine ⟨fun j hj => integrable_pow_add_of_indep h hI (hint i) hj, ?_, ?_⟩
    · rw [integral_add (by simpa using hI 1 (by decide))
        (by simpa using hint i 1 (by decide)), hZ, hz, add_zero]
    · rw [h₂, h₄, ← hC]
      ring

private lemma weighted_fourth (w : Fin d → ℝ) :
    (∫ g, (∑ i, w i * (g i ^ 2 - 1)) ^ 4 ∂stdGaussianPi d) =
      3 * (2 * ∑ i, w i ^ 2)^2 + 48 * ∑ i, w i ^ 4 := by
  let X := fun (i : Fin d) (g : Fin d → ℝ) => w i * (g i^2 - 1)
  have hi : iIndepFun X (stdGaussianPi d) :=
    iIndepFun_pi (μ := fun _ : Fin d => gaussianReal 0 1)
      (X := fun i (z : ℝ) => w i * (z ^ 2 - 1)) (fun _ => by fun_prop)
  have hp (i : Fin d) : MeasurePreserving (Function.eval i) (stdGaussianPi d)
      (gaussianReal 0 1) := measurePreserving_eval (fun _ => gaussianReal 0 1) i
  have hj (i : Fin d) (j : ℕ) : Integrable (fun g => X i g ^ j) (stdGaussianPi d) := by
    simp only [X, mul_pow]
    exact ((hp i).integrable_comp_of_integrable (integrable_sqsub_pow j)).const_mul _
  have hm (i : Fin d) (j : ℕ) : (∫ g, X i g ^ j ∂stdGaussianPi d) =
      w i ^ j * ∫ z, (z^2-1)^j ∂gaussianReal 0 1 := by
    simp only [X, mul_pow]
    rw [integral_const_mul, ← (hp i).map_eq,
      integral_map (hp i).measurable.aemeasurable (by fun_prop)]
  have hz (i : Fin d) : (∫ g, X i g ∂stdGaussianPi d) = 0 := by
    simpa [integral_sqsub_one] using hm i 1
  have hc := (cumulant_sum hi (fun _ => by unfold X; fun_prop)
    (fun i j _ => hj i j) hz univ).2.2
  have he : (∫ g, (∑ i, X i g)^2 ∂stdGaussianPi d) = 2 * ∑ i, w i ^ 2 :=
    (weighted_chisq_moments w).2.2.1
  rw [he] at hc
  change (∫ g, (∑ i, X i g)^4 ∂stdGaussianPi d) = _
  rw [add_comm, ← sub_eq_iff_eq_add, hc, Finset.mul_sum]
  exact sum_congr rfl fun i _ => by
    rw [hm i 4, hm i 2, integral_sqsub_four, integral_sqsub_two]
    ring

private lemma residual_third (P : MatE d) (hs : (toMat P).IsHermitian) :
    (∫ g, residual (toMat P) g ^ 3 ∂standardPointLaw d) =
      2 * √2 * ∑ i, hs.eigenvalues i ^ 3 := by
  simp only [SupportAlignment.residual, div_pow]
  rw [integral_div, quadratic_cube hs]
  field_simp
  rw [show √2 ^ 4 = 4 by rw [show (4:ℕ) = 2*2 by decide, pow_mul, sq_sqrt (by norm_num)]; norm_num]
  ring

private lemma residual_fourth (P : MatE d) (hs : (toMat P).IsHermitian) :
    (∫ g, residual (toMat P) g ^ 4 ∂standardPointLaw d) =
      3 * (‖P‖^2)^2 + 12 * ∑ i, hs.eigenvalues i ^ 4 := by
  let O := (eigU hs)ᵀ
  have hO : Oᵀ * O = 1 := by
    simp only [O, transpose_transpose]
    exact eigU_mul_transpose hs
  have he (g : Fin d → ℝ) : g ⬝ᵥ (toMat P *ᵥ g) - (toMat P).trace =
      ∑ i, hs.eigenvalues i * ((O *ᵥ g) i ^ 2 - 1) := by
    conv_lhs => rw [eq_specMat_eigenvalues hs]
    rw [quadForm_specMat, trace_specMat, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by unfold O; ring
  have hm : Measurable fun g : Fin d → ℝ => O *ᵥ g :=
    (Continuous.matrix_mulVec continuous_const continuous_id).measurable
  have h := weighted_fourth hs.eigenvalues
  rw [← stdGaussianPi_map_mulVec O hO, integral_map hm.aemeasurable
    (by apply Measurable.aestronglyMeasurable; fun_prop),
    ← frobInner_self_eq_sum_eigenvalues_sq hs, ← norm_sq_ofMat, ofMat_toMat] at h
  simp only [SupportAlignment.residual, div_pow, he]
  rw [integral_div]
  erw [h]
  rw [show √2 ^ 4 = 4 by rw [show (4:ℕ) = 2*2 by decide, pow_mul, sq_sqrt (by norm_num)]; norm_num]
  ring

/-- The exact fourth moment, with its third- and fourth-cumulant corrections.
Paper: Companion Proposition 8.3, equation (8.4). -/
theorem quadratic_fourth_eq (P : MatE d) (m : ℝ) (hs : (toMat P).IsHermitian) :
    (∫ g, quadratic P m g ^ 4 ∂standardPointLaw d) =
      3*(‖P‖^2)^2 + 12 * (∑ i, hs.eigenvalues i ^ 4) +
        8*√2*m*(∑ i, hs.eigenvalues i ^ 3) + 6*m^2*‖P‖^2 + m^4 := by
  rw [shifted_moment]
  simp [sum_range_succ, residual_one P hs, residual_second P hs,
    residual_third P hs, residual_fourth P hs, Nat.choose]
  ring

private lemma eigenvalue_sum (P : MatE d) (hs : (toMat P).IsHermitian) (j : ℕ) :
    |∑ i, hs.eigenvalues i ^ (j + 2)| ≤ ‖toMat P‖ ^ j * ‖P‖^2 := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hn : ‖P‖^2 = ∑ i, hs.eigenvalues i ^ 2 := by
    rw [← frobInner_self_eq_sum_eigenvalues_sq, ← norm_sq_ofMat, ofMat_toMat]
  rw [hn, Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  have : Nonempty (Fin d) := ⟨i⟩
  have hi : |hs.eigenvalues i| ≤ ‖toMat P‖ := by
    rw [← Real.norm_eq_abs]
    exact spectrum.norm_le_norm_of_mem (hs.eigenvalues_mem_spectrum_real i)
  rw [pow_add, abs_mul, abs_of_nonneg (sq_nonneg (hs.eigenvalues i)), abs_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hi j) (sq_nonneg _)

/-- Uniform control of the fourth moment error by the operator norm
and the mean shift, also valid for indefinite tests.
Paper: Companion Proposition 8.3, equation (8.4). -/
theorem quadratic_fourth (P : MatE d) (m : ℝ) (hs : (toMat P).IsHermitian) :
    |(∫ g, quadratic P m g ^ 4 ∂standardPointLaw d) - 3*(‖P‖^2)^2| ≤
      12 * ‖toMat P‖^2 * ‖P‖^2 + 8*√2 * |m| * ‖toMat P‖*‖P‖^2 +
        6*m^2*‖P‖^2 + m^4 := by
  rw [quadratic_fourth_eq P m hs,
    show ∀ a b c d e : ℝ, a + b + c + d + e - a = b + c + d + e from
      fun _ _ _ _ _ => by ring]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)
  · rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 12), mul_assoc]
    exact mul_le_mul_of_nonneg_left (eigenvalue_sum P hs 2) (by norm_num)
  · rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 8 * √2),
      mul_assoc (8 * √2 * |m|)]
    have h := eigenvalue_sum P hs 1
    rw [pow_one] at h
    exact mul_le_mul_of_nonneg_left h (by positivity)
  · exact (abs_of_nonneg (by positivity)).le
  · exact (abs_of_nonneg (by positivity)).le

end EllipsoidFitting.CriticalCLT.CovarianceCut
