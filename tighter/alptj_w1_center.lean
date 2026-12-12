import tighter.alptj_w1_bernstein

/-!
# Adapter: coordinatewise centering ⇒ W1's `hcent` (worker W1)

A16's `ALPTJ51c` assumes `∀ i k, ∫ x, x k ∂ν i = 0`; W1's Bernstein lemmas take
`hcent : ∀ i y, ∫ x, ∑ k, x k * y k ∂ν i = 0`. Integrability of `x ↦ x k` comes from H1 at
`y = Pi.single k 1`.
-/

open MeasureTheory Real

namespace EllipsoidFitting.TighterWindow

/-- `‖Y‖_{ψ₁} ≤ ψ` implies `Y` is integrable (when `Y` is measurable). -/
theorem integrable_of_psi1 {α : Type*} [MeasurableSpace α] {μ : Measure α} {Y : α → ℝ}
    {ψ : ℝ} (hY : Measurable Y) (h : Psi1Le μ Y ψ) : Integrable Y μ := by
  obtain ⟨hψ, hint, -⟩ := h
  refine (hint.const_mul ψ).mono' hY.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs]
  have := add_one_le_exp (|Y x| / ψ)
  have h2 : |Y x| / ψ ≤ exp (|Y x| / ψ) := by linarith
  rwa [div_le_iff₀ hψ, mul_comm] at h2

/-- Coordinates are integrable under H1. -/
theorem integrable_coord_of_H1 {n : ℕ} {ν : Measure (Fin n → ℝ)} {ψ : ℝ}
    (hH1 : ∀ y : Fin n → ℝ, ∑ k, y k ^ 2 = 1 → Psi1Le ν (fun x => ∑ k, x k * y k) ψ)
    (k : Fin n) : Integrable (fun x : Fin n → ℝ => x k) ν := by
  have h := hH1 (Pi.single k (1 : ℝ)) (by simp [Pi.single_apply])
  have e : (fun x : Fin n → ℝ => ∑ l, x l * (Pi.single k (1 : ℝ) : Fin n → ℝ) l) =
      fun x => x k := by
    funext x; simp [Pi.single_apply]
  rw [e] at h
  exact integrable_of_psi1 (measurable_pi_apply k) h

/-- **Adapter.** Coordinatewise centering plus H1 gives centering of every linear form. -/
theorem hcent_of_coord {n N : ℕ} {ν : Fin N → Measure (Fin n → ℝ)} {ψ : ℝ}
    (hH1 : ∀ i (y : Fin n → ℝ), ∑ k, y k ^ 2 = 1 → Psi1Le (ν i) (fun x => ∑ k, x k * y k) ψ)
    (h0 : ∀ i k, ∫ x, x k ∂(ν i) = 0) :
    ∀ i (y : Fin n → ℝ), ∫ x, ∑ k, x k * y k ∂ν i = 0 := by
  intro i y
  rw [integral_finsetSum _ fun k _ => (integrable_coord_of_H1 (hH1 i) k).mul_const (y k)]
  exact Finset.sum_eq_zero fun k _ => by rw [integral_mul_const, h0 i k, zero_mul]

end EllipsoidFitting.TighterWindow
