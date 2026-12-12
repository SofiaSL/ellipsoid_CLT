import Mathlib
import tighter.comparison
import tighter.comparison_probability

/-!
# Ridge removal (KS Lemma 2.12): the deterministic localization step

KS (arXiv:2608.27372, Section 4.3) remove the ridge on an event where

* (small ball, KS (76)) `(1/n) ∑ᵢ (⟨Zᵢ, R⟩ - b)² ≥ c_sb σ²_{R,b}` for every `(R, b)` in the domain
  with `σ²_{R,b} ≥ T` (`T = A log d`), and
* (anchor, Chebyshev) `(1/n) ∑ᵢ ⟨Zᵢ, I⟩² ≤ B_I`,

with `c_sb T > B_I`. Here `σ²_{R,b} = C_κ(R, R) + b²` is the population affine scale; for `κ = 3`,
`C₃(R, R) = (2/d) ‖R‖_F²`, so `λ ‖R‖_F² + b² = σ²_{R,b}` exactly (KS (75) with `K = 1`).

On that event the near-minimizers of the unregularized objective have `σ² < T`, hence ridge cost
at most `K T`, and `0 ≤ Φ_Z(D; β) - Φ_Z(D; 0) ≤ β K T` for every `β ≥ 0`. This file proves that
deterministic implication (without passing to the closure: near-minimizers inside `D` suffice),
the monotonicity in `β`, and the probability bookkeeping. The small-ball event itself (Rademacher
complexity via matrix Bernstein, Koltchinskii-Mendelson, KS Lemma 4.3) is NOT formalized; it is
the named hypothesis `KSRidgeSmallBall` of `tighter/comparison_conditional.lean`.
-/

open Finset MeasureTheory
open scoped ENNReal

namespace EllipsoidFitting.TighterWindow

variable {X E : Type*} [AddCommGroup E] [Module ℝ E]
variable {n : ℕ} {pair : X → E →ₗ[ℝ] ℝ} {ρ : E → ℝ} {Z : Fin n → X}

/-- Ridge monotonicity: `Φ_Z(D; β) ≤ Φ_Z(D; β')` for `0 ≤ β ≤ β'`. -/
theorem ridgePhi_mono {D : Set E} (hD : D.Nonempty) {β β' : ℝ} (hβ : 0 ≤ β) (hββ' : β ≤ β')
    (hρ : ∀ θ, 0 ≤ ρ θ) : ridgePhi D pair ρ Z β ≤ ridgePhi D pair ρ Z β' := by
  have : Nonempty (D × ℝ) := ⟨(⟨hD.some, hD.some_mem⟩, 0)⟩
  unfold ridgePhi
  refine le_ciInf fun p => (ciInf_le (bddBelow_ridge hβ hρ) p).trans ?_
  unfold objF
  have : 0 ≤ ρ p.1 + p.2 ^ 2 := add_nonneg (hρ _) (sq_nonneg _)
  nlinarith

/-- The unregularized objective equals half the empirical squared loss. -/
theorem objF_zero_eq (θ : E) (b : ℝ) :
    2 * objF pair ρ Z 0 θ b = (1 / n) * ∑ i, (b - pair (Z i) θ) ^ 2 := by
  unfold objF
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  · have : (n : ℝ) ≠ 0 := by positivity
    field_simp
    ring

/-- Deterministic core of KS Lemma 2.12. Assume (small ball) `c σ(θ, b) ≤ (1/n) ∑ (b - ⟨Zᵢ, θ⟩)²`
whenever `θ ∈ D` and `σ(θ, b) ≥ T`; (anchor) `(1/n) ∑ (b₀ - ⟨Zᵢ, θ₀⟩)² ≤ B₀` at some
`θ₀ ∈ D`; (gap) `B₀ < c T`; (scale) `ρ θ + b² ≤ K σ(θ, b)`. Then for every `β ≥ 0`,
`Φ_Z(D; β) ≤ Φ_Z(D; 0) + β K T`. -/
theorem ridgePhi_le_ridgePhi_zero_add {D : Set E} {β : ℝ} (hβ : 0 ≤ β) (hρ : ∀ θ, 0 ≤ ρ θ)
    (σ : E → ℝ → ℝ) {c T K B₀ : ℝ} (hc : 0 ≤ c) (hK : 0 ≤ K)
    (hsb : ∀ θ ∈ D, ∀ b, T ≤ σ θ b → c * σ θ b ≤ (1 / n) * ∑ i, (b - pair (Z i) θ) ^ 2)
    {θ₀ : E} (hθ₀ : θ₀ ∈ D) (b₀ : ℝ)
    (hanchor : (1 / n) * ∑ i, (b₀ - pair (Z i) θ₀) ^ 2 ≤ B₀) (hgap : B₀ < c * T)
    (hscale : ∀ θ b, ρ θ + b ^ 2 ≤ K * σ θ b) :
    ridgePhi D pair ρ Z β ≤ ridgePhi D pair ρ Z 0 + β * K * T := by
  have hne : Nonempty (D × ℝ) := ⟨(⟨θ₀, hθ₀⟩, 0)⟩
  set η₀ := (c * T - B₀) / 2 with hη₀
  have hη₀pos : 0 < η₀ := by rw [hη₀]; linarith
  have hΦ0 : ridgePhi D pair ρ Z 0 ≤ B₀ / 2 := by
    have := ridgePhi_le_objF (pair := pair) (Z := Z) le_rfl hρ hθ₀ b₀
    have e := objF_zero_eq (pair := pair) (ρ := ρ) (Z := Z) θ₀ b₀
    linarith
  apply le_of_forall_small_mul (c := η₀)
  intro ε hε0 hε1
  -- a near-minimizer of the unregularized problem
  have hlt : ridgePhi D pair ρ Z 0 < ridgePhi D pair ρ Z 0 + ε * η₀ := by
    have := mul_pos hε0 hη₀pos; linarith
  obtain ⟨p, hp⟩ := exists_lt_of_ciInf_lt hlt
  obtain ⟨⟨θ, hθ⟩, b⟩ := p
  simp only at hp
  have hloss := objF_zero_eq (pair := pair) (ρ := ρ) (Z := Z) θ b
  -- its scale is below the threshold
  have hσ : σ θ b < T := by
    by_contra hge
    push Not at hge
    have h1 := hsb θ hθ b hge
    have h2 : c * T ≤ c * σ θ b := mul_le_mul_of_nonneg_left hge hc
    have h3 : ε * η₀ < η₀ := by nlinarith
    linarith
  have hridge : ρ θ + b ^ 2 ≤ K * T :=
    (hscale θ b).trans (mul_le_mul_of_nonneg_left hσ.le hK)
  have hFβ : objF pair ρ Z β θ b = objF pair ρ Z 0 θ b + β * (ρ θ + b ^ 2) := by
    unfold objF; ring
  have := ridgePhi_le_objF (pair := pair) (Z := Z) hβ hρ hθ b
  have := mul_le_mul_of_nonneg_left hridge hβ
  nlinarith

/-- Both sides of KS Lemma 2.12 on the good event: `0 ≤ Φ_Z(D; β) - Φ_Z(D; 0) ≤ β K T`. -/
theorem ridge_removal_two_sided {D : Set E} {β : ℝ} (hβ : 0 ≤ β) (hρ : ∀ θ, 0 ≤ ρ θ)
    (σ : E → ℝ → ℝ) {c T K B₀ : ℝ} (hc : 0 ≤ c) (hK : 0 ≤ K)
    (hsb : ∀ θ ∈ D, ∀ b, T ≤ σ θ b → c * σ θ b ≤ (1 / n) * ∑ i, (b - pair (Z i) θ) ^ 2)
    {θ₀ : E} (hθ₀ : θ₀ ∈ D) (b₀ : ℝ)
    (hanchor : (1 / n) * ∑ i, (b₀ - pair (Z i) θ₀) ^ 2 ≤ B₀) (hgap : B₀ < c * T)
    (hscale : ∀ θ b, ρ θ + b ^ 2 ≤ K * σ θ b) :
    0 ≤ ridgePhi D pair ρ Z β - ridgePhi D pair ρ Z 0 ∧
      ridgePhi D pair ρ Z β - ridgePhi D pair ρ Z 0 ≤ β * K * T := by
  constructor
  · have := ridgePhi_mono (pair := pair) (Z := Z) ⟨θ₀, hθ₀⟩ le_rfl hβ hρ
    linarith
  · have := ridgePhi_le_ridgePhi_zero_add hβ hρ σ hc hK hsb hθ₀ b₀ hanchor hgap hscale
    linarith

/-- Probability form: if the small-ball property fails with probability at most `p_sb` and the
anchor bound fails with probability at most `p_anc`, then the ridge-removal bound
`Φ_Z(D; β) ≤ Φ_Z(D; 0) + β K T` (simultaneously for all `β ≥ 0`) fails with probability at most
`p_sb + p_anc`. -/
theorem prob_ridge_removal {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {D : Set E}
    (hρ : ∀ θ, 0 ≤ ρ θ) (Zω : Ω → Fin n → X) (σ : E → ℝ → ℝ) {c T K B₀ : ℝ} (hc : 0 ≤ c)
    (hK : 0 ≤ K) {θ₀ : E} (hθ₀ : θ₀ ∈ D) (b₀ : ℝ) (hgap : B₀ < c * T)
    (hscale : ∀ θ b, ρ θ + b ^ 2 ≤ K * σ θ b) (p_sb p_anc : ℝ≥0∞)
    (hsb : μ {ω | ¬ ∀ θ ∈ D, ∀ b, T ≤ σ θ b →
      c * σ θ b ≤ (1 / n) * ∑ i, (b - pair (Zω ω i) θ) ^ 2} ≤ p_sb)
    (hanc : μ {ω | ¬ (1 / n) * ∑ i, (b₀ - pair (Zω ω i) θ₀) ^ 2 ≤ B₀} ≤ p_anc) :
    μ {ω | ¬ ∀ β : ℝ, 0 ≤ β →
      ridgePhi D pair ρ (Zω ω) β ≤ ridgePhi D pair ρ (Zω ω) 0 + β * K * T} ≤ p_sb + p_anc := by
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add hsb hanc))
  intro ω hω
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
  by_contra hcon
  push Not at hcon
  exact hω fun β hβ => ridgePhi_le_ridgePhi_zero_add hβ hρ σ hc hK hcon.1 hθ₀ b₀ hcon.2 hgap
    hscale

end EllipsoidFitting.TighterWindow
