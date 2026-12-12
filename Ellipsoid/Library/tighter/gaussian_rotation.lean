import Mathlib

/-! # Rotation invariance of an i.i.d. standard Gaussian design -/

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped RealInnerProductSpace

namespace EllipsoidFitting.TighterWindow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

variable (E) in
/-- The law of `n` i.i.d. `stdGaussian E` rows. -/
noncomputable def designMeasure (n : ℕ) : Measure (Fin n → E) :=
  Measure.pi fun _ : Fin n => stdGaussian E

/-- The rotated design `(O X)ⱼ = ∑ᵢ Oⱼᵢ Xᵢ`. -/
def rotate {n : ℕ} (O : Matrix (Fin n) (Fin n) ℝ) (X : Fin n → E) : Fin n → E :=
  fun j => ∑ i, O j i • X i

theorem measurable_rotate {n : ℕ} (O : Matrix (Fin n) (Fin n) ℝ) :
    Measurable (rotate (E := E) O) := by
  apply Measurable.of_eval
  intro j
  exact Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).const_smul _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem inner_rotate {n : ℕ} (O : Matrix (Fin n) (Fin n) ℝ) (X t : Fin n → E) :
    ∑ j, ⟪rotate O X j, t j⟫ = ∑ i, ⟪X i, rotate Oᵀ t i⟫ := by
  simp only [rotate, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    transpose_apply]
  rw [Finset.sum_comm]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem sum_norm_sq_rotate {n : ℕ} (O : Matrix (Fin n) (Fin n) ℝ) (hO : O * Oᵀ = 1)
    (t : Fin n → E) : ∑ i, ‖rotate Oᵀ t i‖ ^ 2 = ∑ j, ‖t j‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, rotate, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right, transpose_apply]
  have hO' : ∀ j l, ∑ i, O j i * O l i = if j = l then 1 else 0 := by
    intro j l
    have := congrFun (congrFun hO j) l
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  calc ∑ i, ∑ l, ∑ j, O l i * (O j i * ⟪t j, t l⟫)
      = ∑ l, ∑ j, (∑ i, O j i * O l i) * ⟪t j, t l⟫ := by
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro l _
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; ring
    _ = ∑ j, ⟪t j, t j⟫ := by
        simp_rw [hO', ite_mul, one_mul, zero_mul]
        rw [Finset.sum_comm]
        simp

/-- **Rotation invariance of the i.i.d. Gaussian design.** -/
theorem designMeasure_map_rotate {n : ℕ} (O : Matrix (Fin n) (Fin n) ℝ) (hO : Oᵀ * O = 1) :
    (designMeasure E n).map (rotate O) = designMeasure E n := by
  have hO' : O * Oᵀ = 1 := mul_eq_one_comm.mp hO
  unfold designMeasure
  refine (charFun_eq_pi_iff (μ := fun _ : Fin n => stdGaussian E)).mp fun t => ?_
  rw [Measure.map_map (measurable_toLp 2 _) (measurable_rotate O)]
  set s : PiLp 2 (fun _ : Fin n => E) := toLp 2 (rotate Oᵀ (ofLp t))
  have hcf : charFun ((Measure.pi fun _ : Fin n => stdGaussian E).map (toLp 2 ∘ rotate O)) t =
      charFun ((Measure.pi fun _ : Fin n => stdGaussian E).map (toLp 2)) s := by
    rw [charFun_apply, charFun_apply,
      integral_map ((measurable_toLp 2 _).comp (measurable_rotate O)).aemeasurable
        (by fun_prop),
      integral_map (measurable_toLp 2 _).aemeasurable (by fun_prop)]
    congr 1; funext X
    congr 3
    simp only [Function.comp_apply, PiLp.inner_apply, s]
    exact inner_rotate O X (ofLp t)
  rw [hcf, charFun_pi]
  simp only [charFun_stdGaussian]
  rw [← Complex.exp_sum, ← Complex.exp_sum]
  congr 1
  have h := sum_norm_sq_rotate O hO' (ofLp t)
  have h' : ∑ i, ‖s i‖ ^ 2 = ∑ i, ‖t i‖ ^ 2 := h
  simp only [neg_div, Finset.sum_neg_distrib, ← Finset.sum_div]
  congr 2
  exact_mod_cast h'

end EllipsoidFitting.TighterWindow
