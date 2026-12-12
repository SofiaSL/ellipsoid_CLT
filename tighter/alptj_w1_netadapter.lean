import tighter.alptj_w1_net
import tighter.alptj_w3_approx

/-!
# Adapter: W1's `alptj_exists_net` produces W3's `IsNetFor` nets (worker W1)
-/

namespace EllipsoidFitting.TighterWindow

/-- For `0 < ε ≤ 1`, every `E` has a finite `ε`-net of `B₂ ∩ αB∞ ∩ ℝ^E` (W3's `IsNetFor`), for
every `α`, with at most `(3/ε)^{|E|}` points, all supported in `E` and in the unit ball. -/
theorem exists_isNetFor {N : ℕ} (E : Finset (Fin N)) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ T : Finset (Fin N → ℝ), (∀ y ∈ T, (∀ i, i ∉ E → y i = 0) ∧ ∑ i, y i ^ 2 ≤ 1) ∧
      (T.card : ℝ) ≤ (3 / ε) ^ E.card ∧ ∀ α : ℝ, IsNetFor (↑T : Set (Fin N → ℝ)) E ε α := by
  obtain ⟨T, h1, h2, h3⟩ := alptj_exists_net E hε hε1 zero_le_one
  refine ⟨T, fun y hy => by simpa using h1 y hy, h2, fun α y hyE hy1 _ => ?_⟩
  obtain ⟨x, hx, hd⟩ := h3 y hyE (by simpa using hy1)
  exact ⟨x, hx, (h1 x hx).1, by simpa using hd⟩

end EllipsoidFitting.TighterWindow
