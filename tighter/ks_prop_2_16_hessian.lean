import tighter.ks_prop_2_16_inputs
import tighter.ks_prop_2_14_hessian

/-!
# KS Proposition 2.16 with the leave-one-out Hessian (worker A02)

Combines A05's Lemma 4.1 (`tighter/ks_prop_2_14_hessian.lean`: block bounds of `H⁻¹` from the
ridge lower bound `(63)`) with `prop_2_16_actual` / `prop_2_16_gauss`. The leverage is
`ℓ(y) = yᵀ Q y - 2 v·y + c` with `Q, v, c` the blocks of `H⁻¹` on `V ⊕ ℝ` (`Fin N ⊕ Unit`).
-/

open MeasureTheory ProbabilityTheory Matrix

namespace EllipsoidFitting.TighterWindow.KS216

open EllipsoidFitting.TighterWindow KS214

variable {k N d : ℕ}

/-- **KS Prop. 2.16 (actual features, Hessian form).** Only (F2) for `W` is assumed. -/
theorem prop_2_16_actual_hessian (hd : 0 < d) {τ β : ℝ} (hβ : 0 < β) (hτ : 0 ≤ τ) (hN : 1 ≤ N)
    (b : Fin N → Mat d) (hsym : ∀ j, (b j).IsHermitian)
    (hb : ∀ j l, ∑ a, ∑ c, b j a c * b l a c = if j = l then 1 else 0)
    (hF2W : ∀ T : Fin N → Fin N → ℝ, (∀ j l, T j l = T l j) →
      variance (quadY (actualY b) T) (stdGaussianPi d) ≤ τ ^ 2 * ∑ j, ∑ l, T j l ^ 2)
    (H : Matrix (Fin N ⊕ Unit) (Fin N ⊕ Unit) ℝ) (hHs : H.IsSymm)
    (hH : ∀ x, ridgeForm β (2 / d) x ≤ x ⬝ᵥ (H *ᵥ x)) :
    variance (ell (actualY b) (blockQ H⁻¹) (blockV H⁻¹) (blockC H⁻¹)) (stdGaussianPi d) ≤
      2 * (β ^ 2)⁻¹ * N * (τ / (2 / d) + 1) ^ 2 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hl : (0 : ℝ) < 2 / d := by positivity
  have hQs := blockQ_isSymm hHs
  exact prop_2_16_actual hd hβ hτ hN b hsym hb hF2W (blockQ H⁻¹)
    (fun j l => by have := congrFun (congrFun hQs.eq l) j; simpa [Matrix.transpose_apply] using this)
    (blockV H⁻¹) (blockC H⁻¹) (sum_blockQ_sq_le hβ hl hHs hH) (sum_blockV_sq_le hβ hl hHs hH)

/-- **KS Prop. 2.16 (Gaussian features, Hessian form)**, unconditional. -/
theorem prop_2_16_gauss_hessian {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (hN : 1 ≤ N)
    (B : Matrix (Fin N) (Fin k) ℝ) (hB : B * Bᵀ = 1)
    (H : Matrix (Fin N ⊕ Unit) (Fin N ⊕ Unit) ℝ) (hHs : H.IsSymm)
    (hH : ∀ x, ridgeForm β (σ ^ 2) x ≤ x ⬝ᵥ (H *ᵥ x)) :
    variance (ell (gaussY σ B) (blockQ H⁻¹) (blockV H⁻¹) (blockC H⁻¹)) (stdGaussianPi k) ≤
      2 * (β ^ 2)⁻¹ * N * (Real.sqrt 2 + 1) ^ 2 := by
  have hl : (0 : ℝ) < σ ^ 2 := by positivity
  have hQs := blockQ_isSymm hHs
  exact prop_2_16_gauss hσ hβ hN B hB (blockQ H⁻¹)
    (fun j l => by have := congrFun (congrFun hQs.eq l) j; simpa [Matrix.transpose_apply] using this)
    (blockV H⁻¹) (blockC H⁻¹) (sum_blockQ_sq_le hβ hl hHs hH) (sum_blockV_sq_le hβ hl hHs hH)

end EllipsoidFitting.TighterWindow.KS216
