import tighter.ks_prop_2_16_hessian
import tighter.features_F2

/-!
# KS Proposition 2.16, unconditional for both feature families (worker A02)

`prop_2_16_actual_final`: A06's `actual_feature_F2_for_prop_2_16` (τ = √(30000/d)) discharges
the (F2) hypothesis of `prop_2_16_actual_hessian`; `prop_2_16_gauss_hessian` was already
unconditional. Bound: `Var ℓ(W) ≤ 2 β⁻² N (√(30000/d)/(2/d) + 1)²`.
-/

open MeasureTheory ProbabilityTheory Matrix

namespace EllipsoidFitting.TighterWindow.KS216

open EllipsoidFitting.TighterWindow KS214

variable {N d : ℕ}

theorem prop_2_16_actual_final (hd : 0 < d) {β : ℝ} (hβ : 0 < β) (hN : 1 ≤ N)
    (b : Fin N → Mat d) (hsym : ∀ j, (b j).IsHermitian)
    (hb : ∀ j l, ∑ a, ∑ c, b j a c * b l a c = if j = l then 1 else 0)
    (H : Matrix (Fin N ⊕ Unit) (Fin N ⊕ Unit) ℝ) (hHs : H.IsSymm)
    (hH : ∀ x, ridgeForm β (2 / d) x ≤ x ⬝ᵥ (H *ᵥ x)) :
    variance (ell (actualY b) (blockQ H⁻¹) (blockV H⁻¹) (blockC H⁻¹)) (stdGaussianPi d) ≤
      2 * (β ^ 2)⁻¹ * N * (Real.sqrt (30000 / d) / (2 / d) + 1) ^ 2 :=
  prop_2_16_actual_hessian hd hβ (Real.sqrt_nonneg _) hN b hsym hb
    (actual_feature_F2_for_prop_2_16 b hd hsym hb) H hHs hH

end EllipsoidFitting.TighterWindow.KS216
