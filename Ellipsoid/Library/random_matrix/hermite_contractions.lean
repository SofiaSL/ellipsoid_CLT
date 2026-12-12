import Mathlib
import Ellipsoid.Library.random_matrix.poly_null
import Ellipsoid.Library.random_matrix.gaussian

/-! # Hermite contractions -/

section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace EllipsoidFitting

variable {d m : ℕ}

/-- `|Sym2 (Fin d)| = d(d+1)/2`, the dimension of the space of symmetric `d × d` matrices. -/
theorem card_sym2_fin (d : ℕ) : Fintype.card (Sym2 (Fin d)) = d * (d + 1) / 2 := by
  rw [Sym2.card, Fintype.card_fin, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

/-- The witness point `p_z`: the indicator vector of the (one or two) elements of `z`. -/
private noncomputable def symPt (z : Sym2 (Fin d)) : Fin d → ℝ := fun c => if c ∈ z then 1 else 0

/-- The forms `p_z p_zᵀ`, for distinct `z`, are linearly independent. -/
private theorem linearIndependent_symPt {n : ℕ} (f : Fin n → Sym2 (Fin d))
    (hf : Function.Injective f) :
    LinearIndependent ℝ (fun i => vecMulVec (symPt (f i)) (symPt (f i))) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hent : ∀ a b, ∑ i, g i * (if a ∈ f i ∧ b ∈ f i then 1 else 0) = 0 := by
    intro a b
    have := congrFun (congrFun hg a) b
    simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, symPt, smul_eq_mul,
      Matrix.zero_apply] at this
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) this
    by_cases ha : a ∈ f i <;> by_cases hb : b ∈ f i <;> simp [ha, hb]
  have hmk : ∀ z : Sym2 (Fin d), ∃ a b, z = s(a, b) := Sym2.ind fun a b => ⟨a, b, rfl⟩
  have hoff : ∀ i, ¬ (f i).IsDiag → g i = 0 := by
    intro i hi
    obtain ⟨a, b, hab⟩ := hmk (f i)
    have hne : a ≠ b := fun h => hi (by rw [hab, Sym2.mk_isDiag_iff]; exact h)
    have := hent a b
    simp only [Sym2.mem_and_mem_iff hne, ← hab, hf.eq_iff, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
    exact this
  intro i
  by_cases hi : (f i).IsDiag
  · obtain ⟨a, b, hab⟩ := hmk (f i)
    have hab' : a = b := by rw [hab, Sym2.mk_isDiag_iff] at hi; exact hi
    subst hab'
    have := hent a a
    rw [← this]
    symm
    rw [Finset.sum_eq_single i]
    · simp [hab]
    · intro j _ hji
      by_cases haj : a ∈ f j
      · have hj : ¬ (f j).IsDiag := by
          intro hdiag
          apply hji
          apply hf
          rw [hab, ← Sym2.other_spec haj]
          rw [← Sym2.other_spec haj, Sym2.mk_isDiag_iff] at hdiag
          rw [← hdiag]
        simp [hoff j hj]
      · simp [haj]
    · simp
  · exact hoff i hi

/-- For `d > 0`, the zero set of a nonzero polynomial in the coordinates of the sample is
`gaussianSample`-null: uncurrying identifies the sample with an i.i.d. product of `𝒩(0, 1/d)`
(`gaussianSample_eq_map_curry`), which has no atoms. -/
private theorem gaussianSample_zeroSet (hd : 0 < d) (P : MvPolynomial (Fin m × Fin d) ℝ)
    (hP : P ≠ 0) :
    gaussianSample d m {v | MvPolynomial.eval (fun p : Fin m × Fin d => v p.1 p.2) P = 0} = 0 := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := (d : ℝ≥0)⁻¹) (by simpa using hd.ne')
  rw [← gaussianSample_eq_map_curry, MeasurableEquiv.map_apply]
  exact MvPolynomial.measure_pi_zeroSet_eq_zero _ P hP

end EllipsoidFitting

end

section

open MeasureTheory ProbabilityTheory Polynomial
open scoped BigOperators Classical NNReal ENNReal

namespace EllipsoidFitting.Graph

end EllipsoidFitting.Graph

end
