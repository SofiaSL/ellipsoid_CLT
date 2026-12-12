import tighter.alptj_defs

/-!
# W3 interface: the (5.2) statement and the net-existence input (ALPTJ plan L8)

ALPTJ, arXiv:0904.4723, Remark after Theorem 5.1, inequality (5.2), r = 1, in the form proved
by W3 (constants differ from the paper; they are absolute).

* `alptjR m N θ k = (m/2^k) log(12 e N 4^k/(θ m))`.
* `alptjGamma m N ψ θ K ℓ = 96 ψ K (R_ℓ + 2 ∑_{k=1}^ℓ √(2^{k+1}/m) R_k)`.
* `ALPTJ52`: for `2^ℓ ≤ m`, with `γ = alptjGamma`,
  `P(‖Xᵢ‖ ≤ c ∀i ∧ ¬ B_m² ≤ max{(6γ)², c·6γ, 24θc²}) ≤ (1 + 2ℓ) exp(-2K R_ℓ)`.
* `ALPTJNetExists`: `ε`-nets of `B₂ ∩ αB∞ ∩ ℝ^E` inside that set with `≤ (3/ε)^{|E|}` points
  (ALPTJ §2, the nets `N(E, ε, α)`).
-/

open MeasureTheory ProbabilityTheory Real Finset

namespace EllipsoidFitting.TighterWindow

/-- `R_k = (m/2^k) log(12 e N 4^k/(θ m))`. -/
noncomputable def alptjR (m N : ℕ) (θ : ℝ) (k : ℕ) : ℝ :=
  (m : ℝ) / 2 ^ k * Real.log (12 * Real.exp 1 * N * 4 ^ k / (θ * m))

/-- The rate `γ = 96 ψ K (R_ℓ + 2 ∑_{k=1}^ℓ √(2^{k+1}/m) R_k)` of (5.2). -/
noncomputable def alptjGamma (m N : ℕ) (ψ θ K : ℝ) (ℓ : ℕ) : ℝ :=
  96 * ψ * K * (alptjR m N θ ℓ +
    2 * ∑ k ∈ Finset.Icc 1 ℓ, Real.sqrt ((2 : ℝ) ^ (k + 1) / m) * alptjR m N θ k)

/-- **ALPTJ (5.2), r = 1** (W3's form). -/
def ALPTJ52 : Prop :=
  ∀ (n N m ℓ : ℕ) (ν : Fin N → Measure (Fin n → ℝ)) [∀ i, IsProbabilityMeasure (ν i)]
    (ψ θ K : ℝ), 1 ≤ m → m ≤ N → 2 ^ ℓ ≤ m → 0 < θ → θ < 1 / 4 → 1 ≤ K →
    (∀ i (y : Fin n → ℝ), ∑ k, y k ^ 2 = 1 → Psi1Le (ν i) (fun x => ∑ k, x k * y k) ψ) →
    ∀ c : ℝ, 0 ≤ c →
      Measure.pi ν {X | (∀ i, Real.sqrt (∑ k, X i k ^ 2) ≤ c) ∧
        ¬ BmLe X m (Real.sqrt (max ((6 * alptjGamma m N ψ θ K ℓ) ^ 2)
          (max (c * (6 * alptjGamma m N ψ θ K ℓ)) (24 * θ * c ^ 2))))} ≤
      ENNReal.ofReal ((1 + 2 * ℓ) * Real.exp (-(2 * K * alptjR m N θ ℓ)))

/-- Nets `N(E, ε, α)` of `B₂ ∩ αB∞ ∩ ℝ^E` (ALPTJ §2), with `≤ (3/ε)^{|E|}` points. -/
def ALPTJNetExists : Prop :=
  ∀ (N : ℕ) (E : Finset (Fin N)) (ε α : ℝ), 0 < ε → ε ≤ 1 → 0 < α →
    ∃ T : Finset (Fin N → ℝ),
      (∀ u ∈ T, (∀ i, i ∉ E → u i = 0) ∧ ∑ i, u i ^ 2 ≤ 1 ∧ ∀ i, |u i| ≤ α) ∧
      (T.card : ℝ) ≤ (3 / ε) ^ E.card ∧
      ∀ y : Fin N → ℝ, (∀ i, i ∉ E → y i = 0) → ∑ i, y i ^ 2 ≤ 1 → (∀ i, |y i| ≤ α) →
        ∃ u ∈ T, Real.sqrt (∑ i, (y i - u i) ^ 2) ≤ ε

end EllipsoidFitting.TighterWindow
