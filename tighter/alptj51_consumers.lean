import tighter.alptj51

/-!
# The centered form `ALPTJ51c` of ALPTJ Theorem 5.1 (worker A16)

ALPTJ (arXiv:0904.4723) Def. 2.2: a `ψ₁` vector is **centered**. The proof of Thm 5.1 uses
Bernstein bounds for zero-mean sums (Lemma 2.3, inside Lemmas 5.2/5.3). A04's `ALPTJ51` omits the
centering hypothesis. `ALPTJ51c` adds it: `∀ i k, ∫ x, x k ∂(ν i) = 0`.
The conclusion is the same as in `ALPTJ51`.

`ALPTJ51 → ALPTJ51c` is immediate (`alptj51c_of_alptj51`).
-/

open MeasureTheory ProbabilityTheory Real

namespace EllipsoidFitting.TighterWindow

/-- **ALPTJ, arXiv:0904.4723, Theorem 5.1, (5.1), r = 1, for centered rows.** -/
def ALPTJ51c : Prop :=
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (n N m : ℕ) (ν : Fin N → Measure (Fin n → ℝ))
    [∀ i, IsProbabilityMeasure (ν i)] (ψ θ K : ℝ), 1 ≤ m → m ≤ N → 0 < θ → θ < 1 / 4 → 1 ≤ K →
    (∀ i k, ∫ x, x k ∂(ν i) = 0) →
    (∀ i (y : Fin n → ℝ), ∑ k, y k ^ 2 = 1 → Psi1Le (ν i) (fun x => ∑ k, x k * y k) ψ) →
    ∀ c : ℝ, 0 ≤ c →
      Measure.pi ν {X | (∀ i, Real.sqrt (∑ k, X i k ^ 2) ≤ c) ∧
        ¬ BmLe X m (Real.sqrt (max ((C₀ * ψ * K * Real.sqrt m * Real.log (2 * N / (θ * m))) ^ 2)
          (max (c * (C₀ * ψ * K * Real.sqrt m * Real.log (2 * N / (θ * m)))) (24 * θ * c ^ 2))))} ≤
      ENNReal.ofReal ((1 + 3 * Real.log m) *
        Real.exp (-(2 * K * Real.sqrt m * Real.log (2 * N / (θ * m)))))

theorem alptj51c_of_alptj51 (h : ALPTJ51) : ALPTJ51c := by
  obtain ⟨C₀, hC₀, h⟩ := h
  exact ⟨C₀, hC₀, fun n N m ν _ ψ θ K hm hmN hθ hθ' hK _ hψ c hc =>
    h n N m ν ψ θ K hm hmN hθ hθ' hK hψ c hc⟩

end EllipsoidFitting.TighterWindow
