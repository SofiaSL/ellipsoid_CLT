import tighter.ks_row_input_wiring_conditional

/-!
# `KSRowInput`: the leverage as A02's `ellZ` (worker A10)

`levH_eq_ellZ`: for symmetric `H`, `a(z)ᵀ H⁻¹ a(z) = ellZ dirE (blockQ H⁻¹) (blockV H⁻¹) (blockC H⁻¹) z`.
-/

open MeasureTheory Finset Matrix

namespace EllipsoidFitting.TighterWindow.KSRowInputA10

open EllipsoidFitting EllipsoidFitting.TighterWindow EllipsoidFitting.TighterWindow.KSMeanGen
open EllipsoidFitting.TighterWindow.KS214 EllipsoidFitting.TighterWindow.KS216

variable {d : ℕ}

theorem levH_eq_ellZ {H : Matrix (Fin (dirDim d) ⊕ Unit) (Fin (dirDim d) ⊕ Unit) ℝ}
    (hH : H.IsSymm) (z : SqMat d) :
    levH H z = ellZ dirE (blockQ H⁻¹) (blockV H⁻¹) (blockC H⁻¹) z := by
  have hP : ∀ a b, H⁻¹ a b = H⁻¹ b a := by
    intro a b
    have h : (H⁻¹)ᵀ = H⁻¹ := by rw [Matrix.transpose_nonsing_inv, hH.eq]
    have := congrFun (congrFun h b) a
    rw [Matrix.transpose_apply] at this
    exact this
  unfold levH ellZ ell quadY linY coordZ alphaZ blockQ blockV blockC
  simp only [dotProduct, mulVec, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Fintype.univ_unit, Finset.sum_singleton]
  simp only [mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_neg, neg_mul, neg_neg,
    mul_one, one_mul, Finset.sum_neg_distrib]
  set y : Fin (dirDim d) → ℝ := fun j => TighterWindow.frobPair z (dirE j)
  have e1 : ∑ x, ∑ x_1, y x * (H⁻¹ (Sum.inl x) (Sum.inl x_1) * y x_1) =
      ∑ x, ∑ k, H⁻¹ (Sum.inl x) (Sum.inl k) * y x * y k :=
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have e2 : ∑ x, H⁻¹ (Sum.inr ()) (Sum.inl x) * y x = ∑ x, H⁻¹ (Sum.inl x) (Sum.inr ()) * y x :=
    Finset.sum_congr rfl fun k _ => by rw [hP]
  have e3 : ∑ x, y x * H⁻¹ (Sum.inl x) (Sum.inr ()) = ∑ x, H⁻¹ (Sum.inl x) (Sum.inr ()) * y x :=
    Finset.sum_congr rfl fun k _ => by ring
  have e4 : ∑ i, 2 * (H⁻¹ (Sum.inl i) (Sum.inr ()) * y i) =
      2 * ∑ i, H⁻¹ (Sum.inl i) (Sum.inr ()) * y i := by rw [Finset.mul_sum]
  simp only [y] at e1 e2 e3 e4 ⊢
  first
  | (rw [e2, e3]; linarith [e1, e4])
  | (rw [e1, e2, e3, e4]; ring)
  | skip

end EllipsoidFitting.TighterWindow.KSRowInputA10
