import graph.vertical.gaussian.gradient_smoothing
import graph.vertical.original_source_ibp
import graph.hermite_geometry

open Polynomial Matrix MeasureTheory
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.GaussianGraphEnergy
open GaussianPolynomialEnergy MPInsertion.GaussianIBP

theorem numberOperator_mul {d m : ℕ} (P Q : SamplePoly d m) :
    numberOperator (P * Q) = numberOperator P * Q + P * numberOperator Q -
      (2 * (d : ℝ)⁻¹) • ∑i : Fin m × Fin d,
        MvPolynomial.pderiv i P * MvPolynomial.pderiv i Q := by
  unfold numberOperator
  rw [Finset.sum_mul, Finset.mul_sum, Finset.smul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [MvPolynomial.pderiv_mul, map_add, MvPolynomial.smul_eq_C_mul, map_mul, map_ofNat]
  ring

theorem numberOperator_mul_of_disjoint_derivatives {d m : ℕ} (P Q : SamplePoly d m)
    (h : ∀i, MvPolynomial.pderiv i P * MvPolynomial.pderiv i Q = 0) :
    numberOperator (P * Q) = numberOperator P * Q + P * numberOperator Q := by
  rw [numberOperator_mul]
  simp only [h, Finset.sum_const_zero, smul_zero, sub_zero]

theorem numberOperator_C {d m : ℕ} (c : ℝ) :
    numberOperator (MvPolynomial.C c : SamplePoly d m) = 0 := by
  simp only [numberOperator, MvPolynomial.pderiv_C, map_zero, mul_zero,
    smul_zero, sub_zero, Finset.sum_const_zero]

theorem sampleHermite_numberOperator (d n : ℕ) :
    X * (sampleHermite d n).derivative -
      C ((d : ℝ)⁻¹) * (sampleHermite d n).derivative.derivative =
      C (n : ℝ) * sampleHermite d n := by
  cases n with
  | zero => simp only [sampleHermite_zero, derivative_one, mul_zero, derivative_zero,
      sub_zero, Nat.cast_zero, C_0, zero_mul]
  | succ n =>
    rw [sampleHermite_derivative]
    simp only [Nat.add_one_sub_one, derivative_mul, derivative_C, zero_mul, zero_add]
    calc
      _ = C (n + 1 : ℝ) * (X * sampleHermite d n -
          C ((d : ℝ)⁻¹) * (sampleHermite d n).derivative) := by
        push_cast
        ring
      _ = _ := by rw [← sampleHermite_raising]; simp only [Nat.cast_add, Nat.cast_one]

theorem pderiv_aeval_X {d m : ℕ} (i j : Fin m × Fin d) (p : ℝ[X]) :
    MvPolynomial.pderiv j (aeval (MvPolynomial.X i : SamplePoly d m) p) =
      if j = i then aeval (MvPolynomial.X i : SamplePoly d m) p.derivative else 0 := by
  rw [Derivation.map_aeval]
  by_cases h : j = i
  · subst j
    simp only [MvPolynomial.pderiv_X_self, smul_eq_mul, mul_one, ite_true]
  · have hi : i ≠ j := Ne.symm h
    simp only [MvPolynomial.pderiv_X_of_ne hi, smul_zero, ite_eq_right h]

theorem numberOperator_aeval_X {d m : ℕ} (i : Fin m × Fin d) (p : ℝ[X]) :
    numberOperator (aeval (MvPolynomial.X i : SamplePoly d m) p) =
      aeval (MvPolynomial.X i : SamplePoly d m)
        (X * p.derivative - C ((d : ℝ)⁻¹) * p.derivative.derivative) := by
  unfold numberOperator
  rw [Finset.sum_eq_single i]
  · simp only [pderiv_aeval_X, ite_true, map_sub, map_mul, aeval_X, aeval_C,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  · intro j _ hji
    simp only [pderiv_aeval_X, ite_eq_right hji, mul_zero, map_zero, smul_zero, sub_zero]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- Every actual Hermite factor is a Gaussian number-operator eigenvector
at the original variance, including the compensated h2 factor. -/
theorem numberOperator_sampleHermite {d m : ℕ} (i : Fin m × Fin d) (n : ℕ) :
    numberOperator (aeval (MvPolynomial.X i : SamplePoly d m) (sampleHermite d n)) =
      (n : ℝ) • aeval (MvPolynomial.X i : SamplePoly d m) (sampleHermite d n) := by
  rw [numberOperator_aeval_X, sampleHermite_numberOperator]
  simp only [map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

theorem pderiv_prod_eq_zero {d m : ℕ} {I : Type*} (s : Finset I)
    (f : I → SamplePoly d m) (i : Fin m × Fin d)
    (h : ∀a∈s, MvPolynomial.pderiv i (f a) = 0) :
    MvPolynomial.pderiv i (∏a∈s, f a) = 0 := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, MvPolynomial.pderiv_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, MvPolynomial.pderiv_mul,
      h a (Finset.mem_insert_self a s), ih (fun b hb => h b (Finset.mem_insert_of_mem hb))]
    simp only [zero_mul, mul_zero, add_zero]

theorem numberOperator_prod_of_separate {d m : ℕ} {I : Type*}
    (label : I ↪ Fin m × Fin d) (f : I → SamplePoly d m) (degree : I → ℝ)
    (hdegree : ∀a, numberOperator (f a) = degree a • f a)
    (hvars : ∀a i, i ≠ label a → MvPolynomial.pderiv i (f a) = 0)
    (s : Finset I) :
    numberOperator (∏a∈s, f a) = (∑a∈s, degree a) • (∏a∈s, f a) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty, Finset.sum_empty, zero_smul, map_one] using
      numberOperator_C (d := d) (m := m) 1
  | @insert a s ha ih =>
    have hcross (i : Fin m × Fin d) :
        MvPolynomial.pderiv i (f a) * MvPolynomial.pderiv i (∏b∈s, f b) = 0 := by
      by_cases hi : i = label a
      · subst i
        have hz : MvPolynomial.pderiv (label a) (∏b∈s, f b) = 0 := by
          apply pderiv_prod_eq_zero
          intro b hb
          apply hvars
          intro he
          have hab : a = b := label.injective he
          exact ha (hab ▸ hb)
        rw [hz, mul_zero]
      · rw [hvars a i hi, zero_mul]
    rw [Finset.prod_insert ha, numberOperator_mul_of_disjoint_derivatives _ _ hcross,
      hdegree, ih, Finset.sum_insert ha]
    simp only [smul_mul_assoc, mul_smul_comm, add_smul]

/-- Injectivity of the original coordinate labels is exactly what makes
the degree add across the original Hermite factors. -/
theorem numberOperator_hermite_product {d m : ℕ} {I : Type*}
    (label : I ↪ Fin m × Fin d) (degree : I → ℕ) (s : Finset I) :
    numberOperator (∏a∈s,
      aeval (MvPolynomial.X (label a) : SamplePoly d m) (sampleHermite d (degree a))) =
      (∑a∈s, (degree a : ℝ)) • (∏a∈s,
        aeval (MvPolynomial.X (label a) : SamplePoly d m) (sampleHermite d (degree a))) := by
  apply numberOperator_prod_of_separate label _ _
  · intro a
    exact numberOperator_sampleHermite (label a) (degree a)
  · intro a i hi
    simp only [pderiv_aeval_X, ite_eq_right hi]

theorem numberOperator_add {d m : ℕ} (P Q : SamplePoly d m) :
    numberOperator (P + Q) = numberOperator P + numberOperator Q := by
  unfold numberOperator
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [map_add, mul_add, smul_add]
  abel

theorem numberOperator_smul {d m : ℕ} (c : ℝ) (P : SamplePoly d m) :
    numberOperator (c • P) = c • numberOperator P := by
  unfold numberOperator
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Derivation.map_smul, mul_smul_comm, smul_sub, smul_smul]
  rw [mul_comm (d : ℝ)⁻¹ c]

theorem numberOperator_zero {d m : ℕ} : numberOperator (0 : SamplePoly d m) = 0 := by
  simpa only [map_zero] using numberOperator_C (d := d) (m := m) 0

theorem numberOperator_sum {d m : ℕ} {I : Type*} (s : Finset I)
    (f : I → SamplePoly d m) :
    numberOperator (∑a∈s, f a) = ∑a∈s, numberOperator (f a) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, numberOperator_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, numberOperator_add, ih, Finset.sum_insert ha]

noncomputable def fourierDegree (τ : BipartiteShape) : ℝ :=
  ∑a : Fin τ.squares, ∑b : Fin τ.circles, (τ.index a b : ℝ)

theorem labelingPolynomial_numberOperator (τ : BipartiteShape) {d m : ℕ}
    (s : Fin τ.squares ↪ Fin m) (c : Fin τ.circles ↪ Fin d) :
    numberOperator (∏a : Fin τ.squares, ∏b : Fin τ.circles,
      aeval (MvPolynomial.X (s a, c b) : SamplePoly d m) (sampleHermite d (τ.index a b))) =
      fourierDegree τ • (∏a : Fin τ.squares, ∏b : Fin τ.circles,
        aeval (MvPolynomial.X (s a, c b) : SamplePoly d m) (sampleHermite d (τ.index a b))) := by
  let label : (Fin τ.squares × Fin τ.circles) ↪ (Fin m × Fin d) :=
    ⟨fun x => (s x.1, c x.2), fun x y h =>
      Prod.ext (s.injective (congrArg Prod.fst h)) (c.injective (congrArg Prod.snd h))⟩
  have h := numberOperator_hermite_product label (fun x => τ.index x.1 x.2) Finset.univ
  simp only [Fintype.prod_prod_type, Fintype.sum_prod_type] at h
  exact h

/-- The ACTUAL injective Hermite graph polynomial has its literal total
Fourier degree. No proper-source or independent-source premise is used. -/
theorem matrixPolynomial_numberOperator (τ : BipartiteShape) (d m : ℕ) (i j : Fin d) :
    numberOperator (τ.matrixPolynomial d m i j) =
      fourierDegree τ • τ.matrixPolynomial d m i j := by
  unfold BipartiteShape.matrixPolynomial
  rw [numberOperator_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [numberOperator_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro c _
  split_ifs
  · exact labelingPolynomial_numberOperator τ s c
  · simp only [numberOperator_zero, smul_zero]

/-- Gradient energy of every original matrix entry is computed from the
original graph degree and its genuine Gaussian second moment. -/
theorem matrixPolynomial_gradient_energy (τ : BipartiteShape) (d m : ℕ) (i j : Fin d) :
    (d : ℝ)⁻¹ * ∑a : Fin m × Fin d,
      expectation d m ((MvPolynomial.pderiv a (τ.matrixPolynomial d m i j)) ^ 2) =
      fourierDegree τ * expectation d m ((τ.matrixPolynomial d m i j) ^ 2) :=
  gradient_energy_of_number_eigenvector _ _ (matrixPolynomial_numberOperator τ d m i j)

/-- The complete mixed-coordinate Hessian belongs to the same actual
source; no source derivative is dropped during Gaussian integration. -/
theorem matrixPolynomial_hessian_energy (τ : BipartiteShape) (d m : ℕ) (i j : Fin d) :
    ((d : ℝ)⁻¹) ^ 2 * ∑a : Fin m × Fin d, ∑b : Fin m × Fin d,
      expectation d m ((MvPolynomial.pderiv b
        (MvPolynomial.pderiv a (τ.matrixPolynomial d m i j))) ^ 2) =
      fourierDegree τ * (fourierDegree τ - 1) *
        expectation d m ((τ.matrixPolynomial d m i j) ^ 2) :=
  hessian_energy_of_number_eigenvector _ _ (matrixPolynomial_numberOperator τ d m i j)

end EllipsoidFitting.Graph.GaussianGraphEnergy
