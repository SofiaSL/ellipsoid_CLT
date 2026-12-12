import graph.vertical.gaussian.chaos_gradient_moment

open Polynomial MeasureTheory
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.GaussianCreationMoment
open GaussianMehler GaussianPolynomialEnergy

variable {d m : ℕ}

/-- Restrict a global creation input to its literal output row. The mask is
on labels, so it does not differentiate or discard any source term. -/
noncomputable def rowField {B : Type*}
    (F : Fin m → Fin d → B → SamplePoly d m) :
    (Fin m × Fin d) → (Fin m × B) → SamplePoly d m :=
  fun p rb => if p.1 = rb.1 then F rb.1 p.2 rb.2 else 0

theorem rowField_mem_chaos {B : Type*} (D : ℕ)
    (F : Fin m → Fin d → B → SamplePoly d m)
    (hF : ∀ r a b, F r a b ∈ chaosSubmodule d D)
    (p : Fin m × Fin d) (rb : Fin m × B) :
    rowField F p rb ∈ chaosSubmodule d D := by
  unfold rowField
  split_ifs
  · exact hF _ _ _
  · exact Submodule.zero_mem _

theorem divergence_mem_chaos {σ B : Type*} [Fintype σ]
    (d D : ℕ) (H : σ → B → MvPolynomial σ ℝ)
    (hH : ∀ i b, H i b ∈ chaosSubmodule d D) (b : B) :
    divergencePolynomial d H b ∈ chaosSubmodule d (D + 1) := by
  apply Submodule.sum_mem
  intro i _
  exact creation_mem_chaosSubmodule d D (H i b) (hH i b) i

theorem rowField_divergence {B : Type*}
    (F : Fin m → Fin d → B → SamplePoly d m) (r : Fin m) (b : B) :
    divergencePolynomial d (rowField F) (r, b) =
      ∑ a : Fin d, creationOperator d (r, a) (F r a b) := by
  simp only [divergencePolynomial, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  have ht (r' : Fin m) : creationOperator d (r', a) (rowField F (r', a) (r, b)) =
      if r' = r then creationOperator d (r, a) (F r a b) else 0 := by
    by_cases h : r' = r
    · subst r'
      simp only [rowField, ite_true]
    · simp only [rowField, h, ite_false, map_zero]
  simp only [ht, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem rowField_energy {B : Type*} [Fintype B]
    (F : Fin m → Fin d → B → SamplePoly d m) :
    fieldEnergyPolynomial (rowField F) = ∑ r : Fin m, ∑ b : B, ∑ a : Fin d, F r a b ^ 2 := by
  unfold fieldEnergyPolynomial
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro b _
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp [rowField]

noncomputable def rowGradientField (K : Fin d × Fin d → SamplePoly d m) :
    (Fin m × Fin d) → (Fin m × (Fin d × Fin d)) → SamplePoly d m :=
  rowField (fun r a ij => MvPolynomial.pderiv (r, a) (K ij))

noncomputable def rowSecondField (K : Fin d × Fin d → SamplePoly d m) :
    (Fin m × Fin d) → (Fin m × Fin d) → SamplePoly d m :=
  rowField (fun r j i => divergencePolynomial d (rowGradientField K) (r, (i, j)))

noncomputable def rowThirdField (K : Fin d × Fin d → SamplePoly d m) :
    (Fin m × Fin d) → (Fin m × PUnit.{1}) → SamplePoly d m :=
  rowField (fun r i _ => divergencePolynomial d (rowSecondField K) (r, i))

theorem rowGradientField_energy (K : Fin d × Fin d → SamplePoly d m) :
    fieldEnergyPolynomial (rowGradientField K) = gradientEnergyPolynomial K := by
  rw [rowGradientField, rowField_energy, Finset.sum_comm]
  simp only [gradientEnergyPolynomial, Fintype.sum_prod_type]

theorem rowSecondField_energy (K : Fin d × Fin d → SamplePoly d m) :
    fieldEnergyPolynomial (rowSecondField K) = divergenceEnergyPolynomial d (rowGradientField K) := by
  rw [rowSecondField, rowField_energy]
  simp only [divergenceEnergyPolynomial, Fintype.sum_prod_type]

theorem rowThirdField_energy (K : Fin d × Fin d → SamplePoly d m) :
    fieldEnergyPolynomial (rowThirdField K) = divergenceEnergyPolynomial d (rowSecondField K) := by
  rw [rowThirdField, rowField_energy]
  simp only [divergenceEnergyPolynomial, Fintype.sum_prod_type, Fintype.sum_unique]

theorem rowThirdField_divergence (K : Fin d × Fin d → SamplePoly d m)
    (r : Fin m) (u : PUnit.{1}) :
    divergencePolynomial d (rowThirdField K) (r, u) =
      ∑ i : Fin d, ∑ j : Fin d, ∑ a : Fin d,
        creationOperator d (r, i) (creationOperator d (r, j) (creationOperator d (r, a)
          (MvPolynomial.pderiv (r, a) (K (i, j))))) := by
  simp only [rowThirdField, rowSecondField, rowGradientField, rowField_divergence, map_sum]

/-- Three global creation contractions with literal same-row masks have no
sample-count loss. Their starting energy is exactly the source gradient. -/
theorem rowTripleCreation_gradient_moment_le (hd : 0 < d)
    (D : ℕ) (K : Fin d × Fin d → SamplePoly d m)
    (hK : ∀ ij, K ij ∈ chaosSubmodule d D) (q : ℕ) :
    expectation d m (divergenceEnergyPolynomial d (rowThirdField K) ^ q) ≤
      (2048 * (q : ℝ) ^ 3 * (D + 3 : ℝ) ^ 4 / (d : ℝ) ^ 2) ^ q *
        expectation d m (hilbertEnergyPolynomial K ^ q) := by
  let L0 := D - 1
  let L1 := L0 + 1
  let L2 := L1 + 1
  let C : ℝ := 8 * (q : ℝ) * (D + 3 : ℝ) / d
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hG0 : ∀ p b, rowGradientField K p b ∈ chaosSubmodule d L0 := by
    apply rowField_mem_chaos
    intro r a ij
    exact pderiv_mem_chaosSubmodule d D (K ij) (hK ij) (r, a)
  have hG1 : ∀ p b, rowSecondField K p b ∈ chaosSubmodule d L1 := by
    apply rowField_mem_chaos
    intro r j i
    exact divergence_mem_chaos d L0 (rowGradientField K) hG0 (r, (i, j))
  have hG2 : ∀ p b, rowThirdField K p b ∈ chaosSubmodule d L2 := by
    apply rowField_mem_chaos
    intro r i u
    exact divergence_mem_chaos d L1 (rowSecondField K) hG1 (r, i)
  have hcap (L : ℕ) (hL : L + 1 ≤ D + 3) :
      (8 * (q : ℝ) * (L + 1 : ℝ) / d) ^ q ≤ C ^ q := by
    apply pow_le_pow_left₀ (by positivity)
    dsimp [C]
    have hr : (L + 1 : ℝ) ≤ (D + 3 : ℝ) := by exact_mod_cast hL
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hr (by positivity : (0 : ℝ) ≤ 8 * (q : ℝ)))
      (Nat.cast_nonneg d)
  have hn (P : (Fin m × Fin d) → (Fin m × (Fin d × Fin d)) → SamplePoly d m) :
      0 ≤ expectation d m (fieldEnergyPolynomial P ^ q) := by
    apply expectation_nonneg
    intro v
    simp only [map_pow, eval_fieldEnergyPolynomial]
    positivity
  have h0 := divergence_chaos_moment_le L0 (rowGradientField K) hG0 q
  have h1 := divergence_chaos_moment_le L1 (rowSecondField K) hG1 q
  have h2 := divergence_chaos_moment_le L2 (rowThirdField K) hG2 q
  have h0' : expectation d m (divergenceEnergyPolynomial d (rowGradientField K) ^ q) ≤
      C ^ q * expectation d m (gradientEnergyPolynomial K ^ q) := by
    rw [← rowGradientField_energy]
    exact h0.trans (mul_le_mul_of_nonneg_right (hcap L0 (by dsimp [L0]; omega)) (hn _))
  have h1' : expectation d m (divergenceEnergyPolynomial d (rowSecondField K) ^ q) ≤
      C ^ q * expectation d m (divergenceEnergyPolynomial d (rowGradientField K) ^ q) := by
    rw [← rowSecondField_energy]
    apply h1.trans
    apply mul_le_mul_of_nonneg_right (hcap L1 (by dsimp [L1, L0]; omega))
    apply expectation_nonneg
    intro v
    simp only [map_pow, eval_fieldEnergyPolynomial]
    positivity
  have h2' : expectation d m (divergenceEnergyPolynomial d (rowThirdField K) ^ q) ≤
      C ^ q * expectation d m (divergenceEnergyPolynomial d (rowSecondField K) ^ q) := by
    rw [← rowThirdField_energy]
    apply h2.trans
    apply mul_le_mul_of_nonneg_right (hcap L2 (by dsimp [L2, L1, L0]; omega))
    apply expectation_nonneg
    intro v
    simp only [map_pow, eval_fieldEnergyPolynomial]
    positivity
  have hg := gradient_chaos_moment_le hd D K hK q
  have hg' : expectation d m (gradientEnergyPolynomial K ^ q) ≤
      (4 * (d : ℝ) * (D + 3 : ℝ)) ^ q * expectation d m (hilbertEnergyPolynomial K ^ q) := by
    apply hg.trans
    apply mul_le_mul_of_nonneg_right
    · gcongr
      norm_num
    · apply expectation_nonneg
      intro v
      simp only [hilbertEnergyPolynomial, map_pow, map_sum]
      positivity
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hcoef : C * C * C * (4 * (d : ℝ) * (D + 3 : ℝ)) =
      2048 * (q : ℝ) ^ 3 * (D + 3 : ℝ) ^ 4 / (d : ℝ) ^ 2 := by
    dsimp [C]
    field_simp [hdR.ne']
    ring
  calc
    _ ≤ C ^ q * (C ^ q * (C ^ q * ((4 * (d : ℝ) * (D + 3 : ℝ)) ^ q *
        expectation d m (hilbertEnergyPolynomial K ^ q)))) :=
      h2'.trans (mul_le_mul_of_nonneg_left
        (h1'.trans (mul_le_mul_of_nonneg_left
          (h0'.trans (mul_le_mul_of_nonneg_left hg' (pow_nonneg hC q)))
          (pow_nonneg hC q))) (pow_nonneg hC q))
    _ = (C * C * C * (4 * (d : ℝ) * (D + 3 : ℝ))) ^ q *
        expectation d m (hilbertEnergyPolynomial K ^ q) := by simp only [mul_pow, mul_assoc]
    _ = _ := by rw [hcoef]

end EllipsoidFitting.Graph.GaussianCreationMoment
