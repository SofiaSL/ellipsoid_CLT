import graph.labeling_isomorphism
import graph.hermite_geometry
import graph.truncation_variance
import random_matrix.gaussian
import Mathlib.Data.Fintype.CardEmbedding


/-!
# Exact Gaussian squared mass of finite Fourier expansions

This is a Parseval identity for actual polynomials of the Gaussian sample.
Graph-labeling coefficients may be collected by their coordinate Fourier array
and substituted into this identity without assuming probabilistic orthogonality.
-/

open MeasureTheory Polynomial
open scoped BigOperators

namespace EllipsoidFitting.Graph

abbrev FourierIndex (d m : ℕ) := Fin m → Fin d → Fin 3

noncomputable def fourierWeight {d m : ℕ} (f : FourierIndex d m) : ℝ :=
  ∏ i, ∏ a, ((f i a).val.factorial : ℝ) * (1 / (d : ℝ)) ^ (f i a).val

theorem fourierWeight_nonneg {d m : ℕ} (f : FourierIndex d m) : 0 ≤ fourierWeight f := by
  unfold fourierWeight
  positivity

theorem coordinateHermite_isPolyFn {d m : ℕ} (f : FourierIndex d m) :
    IsPolyFn (coordinateHermite f) := by
  unfold coordinateHermite
  apply IsPolyFn.prod
  intro i _
  apply IsPolyFn.prod
  intro a _
  simp_rw [Polynomial.eval_eq_sum_range]
  apply IsPolyFn.sum
  intro k _
  exact ((IsPolyFn.coord i a).pow k).smul _

noncomputable def fourierEval {d m : ℕ} (v : Fin m → Fin d → ℝ) :
    (FourierIndex d m →₀ ℝ) →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ (fun f => coordinateHermite f v)

theorem fourierEval_apply {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (c : FourierIndex d m →₀ ℝ) :
    fourierEval v c = ∑ f ∈ c.support, c f * coordinateHermite f v := by
  simp [fourierEval, Finsupp.linearCombination_apply, Finsupp.sum]

theorem fourierEval_isPolyFn {d m : ℕ} (c : FourierIndex d m →₀ ℝ) :
    IsPolyFn (fun v => fourierEval v c) := by
  simp only [fourierEval_apply]
  exact IsPolyFn.sum _ (fun f _ => (coordinateHermite_isPolyFn f).smul (c f))

private theorem integral_weighted_coordinateHermite_mul {d m : ℕ}
    (f g : FourierIndex d m) (a b : ℝ) :
    ∫ v, (a * coordinateHermite f v) * (b * coordinateHermite g v) ∂gaussianSample d m =
      if f = g then a * b * fourierWeight f else 0 := by
  have he : (fun v => (a * coordinateHermite f v) * (b * coordinateHermite g v)) =
      fun v => (a * b) * (coordinateHermite f v * coordinateHermite g v) := by
    funext v
    ring
  rw [he, integral_const_mul]
  by_cases h : f = g
  · subst g
    rw [ite_eq_left rfl]
    simpa only [pow_two, fourierWeight] using congrArg (fun x : ℝ => a * b * x)
      (integral_coordinateHermite_sq f)
  · rw [coordinateHermite_orthogonal h, mul_zero, ite_eq_right h]

/-- The exact Gaussian squared norm, including all Hermite factorial weights. -/
theorem integral_fourierEval_sq {d m : ℕ} (c : FourierIndex d m →₀ ℝ) :
    ∫ v, fourierEval v c ^ 2 ∂gaussianSample d m =
      ∑ f ∈ c.support, c f ^ 2 * fourierWeight f := by
  classical
  simp only [fourierEval_apply, pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro f hf
    rw [integral_finsetSum]
    · simp only [integral_weighted_coordinateHermite_mul]
      rw [Finset.sum_eq_single f]
      · simp
      · intro g hg hgf
        exact ite_eq_right hgf
      · intro hnot
        exact (hnot hf).elim
    · intro g _
      exact (((coordinateHermite_isPolyFn g).smul (c g)).mul
        ((coordinateHermite_isPolyFn f).smul (c f))).integrable
  · intro f _
    apply integrable_finsetSum
    intro g _
    exact (((coordinateHermite_isPolyFn g).smul (c g)).mul
      ((coordinateHermite_isPolyFn f).smul (c f))).integrable

end EllipsoidFitting.Graph

/-!
# The actual Fourier coefficient vector of a graph-matrix entry

Every injective graph labeling contributes one coordinate Hermite monomial.
The finite coefficient vector collects identical monomials before taking its
squared norm. The resulting Parseval identity is an equality of actual Gaussian
integrals, with all repeated labelings counted.
-/

open MeasureTheory
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.BipartiteShape

abbrev Labeling (τ : BipartiteShape) (d m : ℕ) :=
  (Fin τ.squares ↪ Fin m) × (Fin τ.circles ↪ Fin d)

noncomputable def matrixFourier (τ : BipartiteShape) (hτ : ∀ a b, τ.index a b ≤ 2)
    {d m : ℕ} (i j : Fin d) : FourierIndex d m →₀ ℝ :=
  ∑ l : τ.Labeling d m, if l.2 τ.left = i ∧ l.2 τ.right = j then
    Finsupp.single (τ.placedIndex hτ l.1 l.2) 1 else 0

/-- The multiplicity of an actual coordinate monomial, with the two matrix
boundary labels fixed. -/
noncomputable def matchingLabelings (τ : BipartiteShape) (hτ : ∀ a b, τ.index a b ≤ 2)
    {d m : ℕ} (i j : Fin d) (f : FourierIndex d m) : Finset (τ.Labeling d m) :=
  Finset.univ.filter (fun l => l.2 τ.left = i ∧ l.2 τ.right = j ∧ τ.placedIndex hτ l.1 l.2 = f)

theorem matrixFourier_coeff (τ : BipartiteShape) (hτ : ∀ a b, τ.index a b ≤ 2)
    {d m : ℕ} (i j : Fin d) (f : FourierIndex d m) :
    τ.matrixFourier hτ i j f = ((τ.matchingLabelings hτ i j f).card : ℝ) := by
  simp only [matrixFourier, Finsupp.finsetSum_apply, matchingLabelings, Finset.card_filter,
    Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  apply Finset.sum_congr rfl
  intro l _
  by_cases h : l.2 τ.left = i ∧ l.2 τ.right = j
  · simp [h, Finsupp.single_apply]
  · have hn : ¬ (l.2 τ.left = i ∧ l.2 τ.right = j ∧ τ.placedIndex hτ l.1 l.2 = f) := by
      tauto
    simp [h, hn]

theorem matrixFourier_nonneg (τ : BipartiteShape) (hτ : ∀ a b, τ.index a b ≤ 2)
    {d m : ℕ} (i j : Fin d) (f : FourierIndex d m) : 0 ≤ τ.matrixFourier hτ i j f := by
  rw [matrixFourier_coeff]
  positivity

/-- Evaluation of the collected Fourier vector gives the concrete graph
matrix entry exactly. -/
theorem fourierEval_matrixFourier (τ : BipartiteShape) (hτ : ∀ a b, τ.index a b ≤ 2)
    {d m : ℕ} (v : Fin m → Fin d → ℝ) (i j : Fin d) :
    fourierEval v (τ.matrixFourier hτ i j) = τ.matrix v i j := by
  simp only [matrixFourier, map_sum, Fintype.sum_prod_type, matrix]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro c _
  by_cases h : c τ.left = i ∧ c τ.right = j
  · simp only [h, and_self, ite_true, fourierEval, Finsupp.linearCombination_single, one_smul]
    exact (τ.labelingWeight_eq_coordinateHermite hτ v s c).symm
  · simp only [h, ite_false, map_zero]

/-- Exact entrywise second moment, with graph-labeling collisions collected
before squaring their coefficients. -/
theorem integral_matrix_entry_sq (τ : BipartiteShape) (hτ : ∀ a b, τ.index a b ≤ 2)
    {d m : ℕ} (i j : Fin d) :
    ∫ v : Fin m → Fin d → ℝ, τ.matrix v i j ^ 2 ∂gaussianSample d m =
      ∑ f ∈ (τ.matrixFourier (m := m) hτ i j).support,
        (τ.matrixFourier hτ i j f) ^ 2 * fourierWeight f := by
  simpa only [fourierEval_matrixFourier] using integral_fourierEval_sq (τ.matrixFourier hτ i j)

end EllipsoidFitting.Graph.BipartiteShape

/-!
# Exact second moments of concrete graph matrices

The graph automorphism factor is obtained by counting matching injective
labelings. All expectations below are taken under the actual Gaussian sample
law. In particular, orthogonality is only asserted for genuinely
nonisomorphic Fourier graphs.
-/

open MeasureTheory
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph

noncomputable def fourierPairing {d m : ℕ} (b : FourierIndex d m →₀ ℝ) :
    (FourierIndex d m →₀ ℝ) →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ (fun f => b f * fourierWeight f)

theorem integral_fourierEval_mul {d m : ℕ} (a b : FourierIndex d m →₀ ℝ) :
    ∫ v, fourierEval v a * fourierEval v b ∂gaussianSample d m =
      fourierPairing b a := by
  have hid (v : Fin m → Fin d → ℝ) :
      fourierEval v a * fourierEval v b =
        (fourierEval v (a + b) ^ 2 - fourierEval v a ^ 2 - fourierEval v b ^ 2) / 2 := by
    rw [map_add]
    ring
  simp_rw [hid]
  rw [integral_div, integral_sub, integral_sub]
  · rw [integral_fourierEval_sq, integral_fourierEval_sq, integral_fourierEval_sq]
    have hs (c : FourierIndex d m →₀ ℝ) :
        (∑ f ∈ c.support, c f ^ 2 * fourierWeight f) =
          ∑ f : FourierIndex d m, c f ^ 2 * fourierWeight f :=
      Finsupp.sum_fintype c (fun f x => x ^ 2 * fourierWeight f) (by intro f; simp)
    simp_rw [hs]
    unfold fourierPairing
    rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by intro f; simp)]
    simp only [Finsupp.add_apply, smul_eq_mul]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro f _
    ring
  · exact ((fourierEval_isPolyFn (a + b)).pow 2).integrable
  · exact ((fourierEval_isPolyFn a).pow 2).integrable
  · exact (((fourierEval_isPolyFn (a + b)).pow 2).integrable).sub
      (((fourierEval_isPolyFn a).pow 2).integrable)
  · exact ((fourierEval_isPolyFn b).pow 2).integrable

namespace BipartiteShape

theorem fourierWeight_placedIndex (τ : BipartiteShape) (hτ : ∀ a b, τ.index a b ≤ 2)
    {d m : ℕ} (s : Fin τ.squares ↪ Fin m) (c : Fin τ.circles ↪ Fin d) :
    fourierWeight (τ.placedIndex hτ s c) = τ.hermiteNorm d := by
  exact τ.prod_placedIndex hτ s c
    (fun _ _ k => (k.val.factorial : ℝ) * (1 / (d : ℝ)) ^ k.val) (by intro i a; simp)

theorem matrixFourier_coeff_of_labeling (τ σ : BipartiteShape)
    (hτ : ∀ a b, τ.index a b ≤ 2) (hσ : ∀ a b, σ.index a b ≤ 2)
    (hsτ : ∀ u, ∃ w, τ.index u w ≠ 0) (hcτ : ∀ w, ∃ u, τ.index u w ≠ 0)
    (hsσ : ∀ u, ∃ w, σ.index u w ≠ 0) (hcσ : ∀ w, ∃ u, σ.index u w ≠ 0)
    {d m : ℕ} (s : Fin τ.squares ↪ Fin m) (c : Fin τ.circles ↪ Fin d) :
    σ.matrixFourier hσ (c τ.left) (c τ.right) (τ.placedIndex hτ s c) =
      (Fintype.card (Iso τ σ) : ℝ) := by
  rw [matrixFourier_coeff]
  congr 1
  rw [← τ.card_matchingLabelings σ hτ hσ hsτ hcτ hsσ hcσ s c]
  rw [← Fintype.card_coe]
  apply Fintype.card_congr
  refine {
    toFun := fun l => ⟨l.val, ?_⟩
    invFun := fun l => ⟨l.val, ?_⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  · have hl := (Finset.mem_filter.mp l.property).2
    exact ⟨hl.2.2.symm, hl.1.symm, hl.2.1.symm⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      l.property.2.1.symm, l.property.2.2.symm, l.property.1.symm⟩

/-- The exact covariance of two entries, including all automorphisms. -/
theorem integral_matrix_entry_mul (τ σ : BipartiteShape)
    (hτ : ∀ a b, τ.index a b ≤ 2) (hσ : ∀ a b, σ.index a b ≤ 2)
    (hsτ : ∀ u, ∃ w, τ.index u w ≠ 0) (hcτ : ∀ w, ∃ u, τ.index u w ≠ 0)
    (hsσ : ∀ u, ∃ w, σ.index u w ≠ 0) (hcσ : ∀ w, ∃ u, σ.index u w ≠ 0)
    {d m : ℕ} (i j : Fin d) :
    ∫ v : Fin m → Fin d → ℝ, τ.matrix v i j * σ.matrix v i j ∂gaussianSample d m =
      ∑ l : τ.Labeling d m, if l.2 τ.left = i ∧ l.2 τ.right = j then
        (Fintype.card (Iso τ σ) : ℝ) * τ.hermiteNorm d else 0 := by
  simp_rw [← fourierEval_matrixFourier τ hτ, ← fourierEval_matrixFourier σ hσ]
  rw [integral_fourierEval_mul]
  unfold matrixFourier
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro l _
  by_cases h : l.2 τ.left = i ∧ l.2 τ.right = j
  · simp only [h, and_self, ite_true, fourierPairing, Finsupp.linearCombination_single,
      one_smul]
    rw [← h.1, ← h.2]
    change σ.matrixFourier hσ (l.2 τ.left) (l.2 τ.right) (τ.placedIndex hτ l.1 l.2) *
      fourierWeight (τ.placedIndex hτ l.1 l.2) = _
    rw [matrixFourier_coeff_of_labeling τ σ hτ hσ hsτ hcτ hsσ hcσ,
      fourierWeight_placedIndex]
  · simp only [h, ite_false, map_zero]

/-- Summing all matrix entries removes the boundary-label restrictions. -/
theorem sum_integral_matrix_entry_mul (τ σ : BipartiteShape)
    (hτ : ∀ a b, τ.index a b ≤ 2) (hσ : ∀ a b, σ.index a b ≤ 2)
    (hsτ : ∀ u, ∃ w, τ.index u w ≠ 0) (hcτ : ∀ w, ∃ u, τ.index u w ≠ 0)
    (hsσ : ∀ u, ∃ w, σ.index u w ≠ 0) (hcσ : ∀ w, ∃ u, σ.index u w ≠ 0)
    (d m : ℕ) :
    (∑ i : Fin d, ∑ j : Fin d,
      ∫ v : Fin m → Fin d → ℝ, τ.matrix v i j * σ.matrix v i j ∂gaussianSample d m) =
      (Fintype.card (τ.Labeling d m) : ℝ) *
        (Fintype.card (Iso τ σ) : ℝ) * τ.hermiteNorm d := by
  simp_rw [integral_matrix_entry_mul τ σ hτ hσ hsτ hcτ hsσ hcσ]
  have hex (i : Fin d) :
      (∑ j : Fin d, ∑ l : τ.Labeling d m,
        if l.2 τ.left = i ∧ l.2 τ.right = j then
          (Fintype.card (Iso τ σ) : ℝ) * τ.hermiteNorm d else 0) =
      ∑ l : τ.Labeling d m, ∑ j : Fin d,
        if l.2 τ.left = i ∧ l.2 τ.right = j then
          (Fintype.card (Iso τ σ) : ℝ) * τ.hermiteNorm d else 0 := Finset.sum_comm
  simp_rw [hex]
  rw [Finset.sum_comm]
  simp [ite_and, mul_assoc]

theorem card_labeling (τ : BipartiteShape) (d m : ℕ) :
    Fintype.card (τ.Labeling d m) =
      m.descFactorial τ.squares * d.descFactorial τ.circles := by
  simp [Labeling, Fintype.card_embedding_eq]

theorem card_labeling_le (τ : BipartiteShape) (d m : ℕ) :
    Fintype.card (τ.Labeling d m) ≤ m ^ τ.squares * d ^ τ.circles := by
  rw [card_labeling]
  exact Nat.mul_le_mul (Nat.descFactorial_le_pow _ _) (Nat.descFactorial_le_pow _ _)

theorem hermiteNorm_nonneg (τ : BipartiteShape) (d : ℕ) : 0 ≤ τ.hermiteNorm d := by
  unfold hermiteNorm
  positivity

/-- The finite-dimensional variance is bounded by the leading graph weight;
the falling-factorial correction can only decrease it. -/
theorem normalized_second_moment_le (τ : BipartiteShape)
    (hτ : ∀ a b, τ.index a b ≤ 2)
    (hsτ : ∀ u, ∃ w, τ.index u w ≠ 0) (hcτ : ∀ w, ∃ u, τ.index u w ≠ 0)
    (d m : ℕ) :
    (∑ i : Fin d, ∑ j : Fin d,
      ∫ v : Fin m → Fin d → ℝ, τ.matrix v i j ^ 2 ∂gaussianSample d m) / d ≤
      ((m : ℝ) ^ τ.squares * (d : ℝ) ^ τ.circles / d) *
        (Fintype.card (Iso τ τ) : ℝ) * τ.hermiteNorm d := by
  simp_rw [pow_two]
  rw [sum_integral_matrix_entry_mul τ τ hτ hτ hsτ hcτ hsτ hcτ]
  have hcard : (Fintype.card (τ.Labeling d m) : ℝ) ≤
      (m : ℝ) ^ τ.squares * (d : ℝ) ^ τ.circles := by
    exact_mod_cast τ.card_labeling_le d m
  calc
    _ ≤ ((m : ℝ) ^ τ.squares * (d : ℝ) ^ τ.circles *
        (Fintype.card (Iso τ τ) : ℝ) * τ.hermiteNorm d) / d := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg _))
          (τ.hermiteNorm_nonneg d)) (Nat.cast_nonneg _)
    _ = _ := by ring

/-- Different actual graph-isomorphism classes have zero entry covariance. -/
theorem integral_matrix_entry_mul_eq_zero (τ σ : BipartiteShape)
    (hτ : ∀ a b, τ.index a b ≤ 2) (hσ : ∀ a b, σ.index a b ≤ 2)
    (hsτ : ∀ u, ∃ w, τ.index u w ≠ 0) (hcτ : ∀ w, ∃ u, τ.index u w ≠ 0)
    (hsσ : ∀ u, ∃ w, σ.index u w ≠ 0) (hcσ : ∀ w, ∃ u, σ.index u w ≠ 0)
    (hne : ¬ Nonempty (Iso τ σ)) {d m : ℕ} (i j : Fin d) :
    (∫ v : Fin m → Fin d → ℝ, τ.matrix v i j * σ.matrix v i j ∂gaussianSample d m) = 0 := by
  have : IsEmpty (Iso τ σ) := ⟨fun e => hne ⟨e⟩⟩
  rw [integral_matrix_entry_mul τ σ hτ hσ hsτ hcτ hsσ hcσ]
  simp

end BipartiteShape
end EllipsoidFitting.Graph

/-!
# Squared mass of finite graph combinations

The covariance kernel is computed under the actual Gaussian sample law.
A nonnegative symmetric kernel is bounded by its row sums, with no assumption
that coefficients are constant on graph-isomorphism classes.
-/

open MeasureTheory
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph

theorem integral_weighted_sum_sq {α : Type*} {d m : ℕ} (s : Finset α)
    (c : α → ℝ) (f : α → (Fin m → Fin d → ℝ) → ℝ)
    (hf : ∀ a ∈ s, IsPolyFn (f a)) :
    (∫ v, (∑ a ∈ s, c a * f a v) ^ 2 ∂gaussianSample d m) =
      ∑ a ∈ s, ∑ b ∈ s, c a * c b *
        ∫ v, f a v * f b v ∂gaussianSample d m := by
  have hex (v : Fin m → Fin d → ℝ) :
      (∑ a ∈ s, c a * f a v) ^ 2 =
        ∑ a ∈ s, ∑ b ∈ s, (c a * c b) * (f a v * f b v) := by
    rw [pow_two, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  simp_rw [hex]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro a ha
    rw [integral_finsetSum]
    · simp only [integral_const_mul]
    · intro b hb
      exact (((hf a ha).mul (hf b hb)).smul _).integrable
  · intro a ha
    apply integrable_finsetSum
    intro b hb
    exact (((hf a ha).mul (hf b hb)).smul _).integrable

noncomputable def covarianceKernel (τ σ : BipartiteShape) (d m : ℕ) : ℝ :=
  (∑ i : Fin d, ∑ j : Fin d,
    ∫ v : Fin m → Fin d → ℝ, τ.matrix v i j * σ.matrix v i j ∂gaussianSample d m) / d

theorem covarianceKernel_symm (τ σ : BipartiteShape) (d m : ℕ) :
    covarianceKernel τ σ d m = covarianceKernel σ τ d m := by
  simp only [covarianceKernel, mul_comm]

theorem covarianceKernel_eq (τ σ : BipartiteShape)
    (hτ : ∀ a b, τ.index a b ≤ 2) (hσ : ∀ a b, σ.index a b ≤ 2)
    (hsτ : ∀ u, ∃ w, τ.index u w ≠ 0) (hcτ : ∀ w, ∃ u, τ.index u w ≠ 0)
    (hsσ : ∀ u, ∃ w, σ.index u w ≠ 0) (hcσ : ∀ w, ∃ u, σ.index u w ≠ 0)
    (d m : ℕ) :
    covarianceKernel τ σ d m =
      (Fintype.card (τ.Labeling d m) : ℝ) * (Fintype.card (BipartiteShape.Iso τ σ) : ℝ) *
        τ.hermiteNorm d / d := by
  rw [covarianceKernel, τ.sum_integral_matrix_entry_mul σ hτ hσ hsτ hcτ hsσ hcσ]

theorem covarianceKernel_nonneg (τ σ : BipartiteShape)
    (hτ : ∀ a b, τ.index a b ≤ 2) (hσ : ∀ a b, σ.index a b ≤ 2)
    (hsτ : ∀ u, ∃ w, τ.index u w ≠ 0) (hcτ : ∀ w, ∃ u, τ.index u w ≠ 0)
    (hsσ : ∀ u, ∃ w, σ.index u w ≠ 0) (hcσ : ∀ w, ∃ u, σ.index u w ≠ 0)
    (d m : ℕ) : 0 ≤ covarianceKernel τ σ d m := by
  rw [covarianceKernel_eq τ σ hτ hσ hsτ hcτ hsσ hcσ]
  exact div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (τ.hermiteNorm_nonneg d)) (Nat.cast_nonneg _)

/-- Exact covariance expansion for a finite family, including repetitions of
the same actual graph. -/
theorem combination_second_moment {α : Type*} (s : Finset α) (c : α → ℝ)
    (shape : α → BipartiteShape) (d m : ℕ) :
    (∑ i : Fin d, ∑ j : Fin d,
      ∫ v : Fin m → Fin d → ℝ, (∑ a ∈ s, c a * (shape a).matrix v i j) ^ 2
        ∂gaussianSample d m) / d =
      ∑ a ∈ s, ∑ b ∈ s, c a * c b * covarianceKernel (shape a) (shape b) d m := by
  simp_rw [integral_weighted_sum_sq s c _ (fun a _ => (shape a).matrix_isPolyFn _ _)]
  unfold covarianceKernel
  simp only [Finset.sum_div, Finset.mul_sum, mul_div_assoc]
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

/-- Row-sum control of the actual covariance kernel transfers directly to the
ordered squared-coefficient mass. -/
theorem combination_second_moment_le {α : Type*} (s : Finset α) (c : α → ℝ)
    (shape : α → BipartiteShape) (d m : ℕ) (w : α → ℝ)
    (hindex : ∀ a ∈ s, ∀ u v, (shape a).index u v ≤ 2)
    (hsquare : ∀ a ∈ s, ∀ u, ∃ v, (shape a).index u v ≠ 0)
    (hcircle : ∀ a ∈ s, ∀ v, ∃ u, (shape a).index u v ≠ 0)
    (hrow : ∀ a ∈ s, (∑ b ∈ s, covarianceKernel (shape a) (shape b) d m) ≤ w a) :
    (∑ i : Fin d, ∑ j : Fin d,
      ∫ v : Fin m → Fin d → ℝ, (∑ a ∈ s, c a * (shape a).matrix v i j) ^ 2
        ∂gaussianSample d m) / d ≤ ∑ a ∈ s, c a ^ 2 * w a := by
  rw [combination_second_moment]
  apply (sum_mul_kernel_le s c (fun a b => covarianceKernel (shape a) (shape b) d m)
    (fun a ha b hb => covarianceKernel_nonneg _ _ (hindex a ha) (hindex b hb)
      (hsquare a ha) (hcircle a ha) (hsquare b hb) (hcircle b hb) d m)
    (fun a _ b _ => covarianceKernel_symm _ _ d m)).trans
  exact Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (hrow a ha) (sq_nonneg _)

end EllipsoidFitting.Graph
namespace EllipsoidFitting.Graph
open Quantitative

namespace Cactus

/-- Exact covariance of two encoded derivations, including falling-factorial
labeling corrections and all genuine graph isomorphisms. -/
theorem covarianceKernel_encode_eq (t u : DerivationTree) (d m : ℕ) :
    covarianceKernel (encode t).toShape (encode u).toShape d m =
      (m.descFactorial t.cost : ℝ) * (d.descFactorial (2 * t.cost + 1) : ℝ) *
        (Fintype.card (BipartiteShape.Iso (encode t).toShape (encode u).toShape) : ℝ) *
        (2 : ℝ) ^ t.leafCount / (d : ℝ) ^ (4 * t.cost + 1) := by
  rw [covarianceKernel_eq _ _ (encode_index_le_two t) (encode_index_le_two u)
    (encode_square_not_isolated t) (encode_circle_not_isolated t)
    (encode_square_not_isolated u) (encode_circle_not_isolated u),
    BipartiteShape.card_labeling, FramedShape.toShape_squares, encode_squares,
    encode_circles, encode_hermiteNorm_div]
  simp only [Nat.cast_mul, pow_succ, div_eq_mul_inv, mul_inv_rev]
  ring

/-- The leading variance bound for an actual pair of encoded graph matrices. -/
theorem covarianceKernel_encode_le (t u : DerivationTree) (d m : ℕ) (hd : 0 < d) :
    covarianceKernel (encode t).toShape (encode u).toShape d m ≤
      (Fintype.card (BipartiteShape.Iso (encode t).toShape (encode u).toShape) : ℝ) *
        (2 : ℝ) ^ t.leafCount * ((m : ℝ) / (d : ℝ) ^ 2) ^ t.cost := by
  rw [covarianceKernel_eq _ _ (encode_index_le_two t) (encode_index_le_two u)
    (encode_square_not_isolated t) (encode_circle_not_isolated t)
    (encode_square_not_isolated u) (encode_circle_not_isolated u)]
  have hcard : (Fintype.card ((encode t).toShape.Labeling d m) : ℝ) ≤
      (m : ℝ) ^ t.cost * (d : ℝ) ^ (2 * t.cost + 1) := by
    have h := (encode t).toShape.card_labeling_le d m
    calc
      _ ≤ (m : ℝ) ^ (encode t).toShape.squares *
          (d : ℝ) ^ (encode t).toShape.circles := by exact_mod_cast h
      _ = _ := by rw [FramedShape.toShape_squares, encode_squares, encode_circles]
  calc
    _ ≤ ((m : ℝ) ^ t.cost * (d : ℝ) ^ (2 * t.cost + 1) *
        (Fintype.card (BipartiteShape.Iso (encode t).toShape (encode u).toShape) : ℝ) *
        (encode t).toShape.hermiteNorm d) / d := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg _))
          ((encode t).toShape.hermiteNorm_nonneg d)) (Nat.cast_nonneg _)
    _ = (Fintype.card (BipartiteShape.Iso (encode t).toShape (encode u).toShape) : ℝ) *
        (((m : ℝ) ^ t.cost * (d : ℝ) ^ (2 * t.cost + 1) *
          (encode t).toShape.hermiteNorm d) / d) := by ring
    _ = _ := by rw [encode_leading_normalization t d m hd]; ring

theorem covarianceKernel_encode_le_aspect (t u : DerivationTree) (d m : ℕ)
    (hd : 0 < d) {γ : ℝ} (hratio : (m : ℝ) / (d : ℝ) ^ 2 ≤ γ / 2) :
    covarianceKernel (encode t).toShape (encode u).toShape d m ≤
      (Fintype.card (BipartiteShape.Iso (encode t).toShape (encode u).toShape) : ℝ) *
        (2 : ℝ) ^ t.leafCount * (γ / 2) ^ t.cost := by
  apply (covarianceKernel_encode_le t u d m hd).trans
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (m : ℝ) / (d : ℝ) ^ 2) hratio _)
    (by positivity)

/-- An exact finite graph-isomorphism count controls a row of the actual
Gaussian covariance kernel. -/
theorem covarianceKernel_encode_row_le {α : Type*} (s : Finset α)
    (tree : α → DerivationTree) (a : α) (d m : ℕ) (hd : 0 < d)
    {γ : ℝ} (hγ : 0 ≤ γ) (hratio : (m : ℝ) / (d : ℝ) ^ 2 ≤ γ / 2)
    (hcount : (∑ b ∈ s,
      Fintype.card (BipartiteShape.Iso (encode (tree a)).toShape (encode (tree b)).toShape) *
        2 ^ (tree a).leafCount) ≤ 2 ^ (tree a).cost) :
    (∑ b ∈ s, covarianceKernel (encode (tree a)).toShape (encode (tree b)).toShape d m) ≤
      γ ^ (tree a).cost := by
  have hcountR : (∑ b ∈ s,
      (Fintype.card (BipartiteShape.Iso (encode (tree a)).toShape (encode (tree b)).toShape) : ℝ) *
        (2 : ℝ) ^ (tree a).leafCount) ≤ (2 : ℝ) ^ (tree a).cost := by
    exact_mod_cast hcount
  calc
    _ ≤ ∑ b ∈ s,
        ((Fintype.card (BipartiteShape.Iso (encode (tree a)).toShape (encode (tree b)).toShape) : ℝ) *
          (2 : ℝ) ^ (tree a).leafCount) * (γ / 2) ^ (tree a).cost :=
      Finset.sum_le_sum (fun b _ => covarianceKernel_encode_le_aspect (tree a) (tree b) d m hd hratio)
    _ = (∑ b ∈ s,
        (Fintype.card (BipartiteShape.Iso (encode (tree a)).toShape (encode (tree b)).toShape) : ℝ) *
          (2 : ℝ) ^ (tree a).leafCount) * (γ / 2) ^ (tree a).cost := by
      rw [Finset.sum_mul]
    _ ≤ (2 : ℝ) ^ (tree a).cost * (γ / 2) ^ (tree a).cost :=
      mul_le_mul_of_nonneg_right hcountR (pow_nonneg (by positivity) _)
    _ = _ := by rw [← mul_pow]; congr 1; ring

/-- A finite combinatorial count is the only remaining input: the normalized
second moment here is taken under the actual Gaussian law of the encoded matrices. -/
theorem family_second_moment_le {α : Type*} (s : Finset α) (c : α → ℝ)
    (tree : α → DerivationTree) (d m : ℕ) (hd : 0 < d) {γ : ℝ} (hγ : 0 ≤ γ)
    (hratio : (m : ℝ) / (d : ℝ) ^ 2 ≤ γ / 2)
    (hcount : ∀ a ∈ s, (∑ b ∈ s,
      Fintype.card (BipartiteShape.Iso (encode (tree a)).toShape (encode (tree b)).toShape) *
        2 ^ (tree a).leafCount) ≤ 2 ^ (tree a).cost) :
    (∑ i : Fin d, ∑ j : Fin d,
      ∫ v : Fin m → Fin d → ℝ,
        (∑ a ∈ s, c a * (encode (tree a)).toShape.matrix v i j) ^ 2
          ∂gaussianSample d m) / d ≤ ∑ a ∈ s, c a ^ 2 * γ ^ (tree a).cost := by
  apply combination_second_moment_le s c (fun a => (encode (tree a)).toShape) d m
    (fun a => γ ^ (tree a).cost)
    (fun a _ => encode_index_le_two (tree a))
    (fun a _ => encode_square_not_isolated (tree a))
    (fun a _ => encode_circle_not_isolated (tree a))
  intro a ha
  exact covarianceKernel_encode_row_le s tree a d m hd hγ hratio (hcount a ha)

/-- Specialization to a finite set of actual ordered derivations. -/
theorem combination_second_moment_le (s : Finset DerivationTree) (c : DerivationTree → ℝ)
    (d m : ℕ) (hd : 0 < d) {γ : ℝ} (hγ : 0 ≤ γ)
    (hratio : (m : ℝ) / (d : ℝ) ^ 2 ≤ γ / 2)
    (hcount : ∀ t ∈ s, (∑ u ∈ s,
      Fintype.card (BipartiteShape.Iso (encode t).toShape (encode u).toShape) *
        2 ^ t.leafCount) ≤ 2 ^ t.cost) :
    (∑ i : Fin d, ∑ j : Fin d,
      ∫ v : Fin m → Fin d → ℝ,
        (∑ t ∈ s, c t * (encode t).toShape.matrix v i j) ^ 2
          ∂gaussianSample d m) / d ≤ ∑ t ∈ s, c t ^ 2 * γ ^ t.cost :=
  family_second_moment_le s c id d m hd hγ hratio hcount

end Cactus

namespace ProperRecursion

open Quantitative

/-- Entrywise evaluation of the actual signed coefficient vector. -/
theorem evaluate_entry {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (f : DerivationTree →₀ ℝ) (i j : Fin d) :
    evaluate v f i j = ∑ t ∈ f.support, f t * (Cactus.encode t).toShape.matrix v i j := by
  simp [evaluate, Finsupp.linearCombination_apply, Finsupp.sum, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]

/-- Exact second moment before bounding any signed coefficient products. -/
theorem evaluate_second_moment (f : DerivationTree →₀ ℝ) (d m : ℕ) :
    (∑ i : Fin d, ∑ j : Fin d,
      ∫ v : Fin m → Fin d → ℝ, (evaluate v f i j) ^ 2 ∂gaussianSample d m) / d =
      ∑ t ∈ f.support, ∑ u ∈ f.support,
        f t * f u * covarianceKernel (Cactus.encode t).toShape (Cactus.encode u).toShape d m := by
  simp_rw [evaluate_entry]
  exact combination_second_moment f.support f (fun t => (Cactus.encode t).toShape) d m

/-- Proper support discharges the finite isomorphism count in the actual
Gaussian second-moment estimate. -/
theorem evaluate_second_moment_le_orderedMass (f : DerivationTree →₀ ℝ)
    (hf : ∀ t ∈ f.support, Cactus.Proper t) (d m : ℕ) (hd : 0 < d)
    {γ : ℝ} (hγ : 0 ≤ γ) (hratio : (m : ℝ) / (d : ℝ) ^ 2 ≤ γ / 2) :
    (∑ i : Fin d, ∑ j : Fin d,
      ∫ v : Fin m → Fin d → ℝ, (evaluate v f i j) ^ 2 ∂gaussianSample d m) / d ≤
        ∑ t ∈ f.support, γ ^ t.cost * (f t) ^ 2 := by
  simp_rw [evaluate_entry]
  simpa only [mul_comm] using
    Cactus.combination_second_moment_le f.support f d m hd hγ hratio
      (fun t _ => Cactus.proper_finset_iso_row_bound t f.support hf)

end ProperRecursion
end EllipsoidFitting.Graph
