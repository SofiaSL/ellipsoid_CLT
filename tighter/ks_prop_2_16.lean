import Mathlib

/-!
# KS Proposition 2.16: fluctuation of the leverage `ℓᵢ` (worker A02)

Koehler-Sohn (arXiv:2608.27372), Proposition 2.16 (p.25; proof p.46-47). Conditionally on the
shared randomness `F^(i)`, the inverse Hessian `(H^(i))⁻¹` of the leave-one-out objective has the
block form `[[Q, v], [vᵀ, c]]` and the leverage of an inserted feature `z` is

  `ℓ(z) = ⟨P_V z, Q P_V z⟩ - 2 ⟨P_V z, v⟩ + c`.

In Euclidean coordinates `y = P_V z ∈ ℝ^N` (`N = dim V`) this is a deterministic quadratic
polynomial `ℓ(y) = ∑ⱼₖ Qⱼₖ yⱼ yₖ - 2 ∑ⱼ vⱼ yⱼ + c`, and the proposition is a statement about
one random vector `Y` (the inserted row, independent of `F^(i)`):

* `variance_ell_le`: (F2) `Var(YᵀTY) ≤ τ² ‖T‖_F²` and the covariance bound
  `E(u·Y)² ≤ λ |u|²` give `Var ℓ(Y) ≤ 2 τ² ‖Q‖_F² + 8 λ |v|²`;
* `variance_ell_le_beta`: with the Lemma 4.1 block bounds `‖Q‖_F² ≤ N/(2βλ)²`,
  `|v|² ≤ 1/(4β²λ)`, `Var ℓ(Y) ≤ β⁻² (N (τ/λ)²/2 + 2)`, i.e. KS's
  `C β⁻² dim V (τ/λ + 1)²` (`variance_ell_le_ks`, `C = 2`).

Covariance matching `E ℓ(W) = E ℓ(G)` (the other half of Prop. 2.16) is A06's
`integral_quadratic_eq_of_moments` in `tighter/comparison_lindeberg.lean`.

All statements are unconditional (no named hypotheses); the inputs (F2), the covariance bound
and the block bounds are ordinary theorem hypotheses supplied by Prop. 2.6 / (18) and Lemma 4.1.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace EllipsoidFitting.TighterWindow.KS216

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N : ℕ}

/-- `yᵀ T y` along a random vector. -/
noncomputable def quadY (Y : Ω → Fin N → ℝ) (T : Fin N → Fin N → ℝ) (ω : Ω) : ℝ :=
  ∑ j, ∑ k, T j k * Y ω j * Y ω k

/-- `v · y` along a random vector. -/
noncomputable def linY (Y : Ω → Fin N → ℝ) (v : Fin N → ℝ) (ω : Ω) : ℝ := ∑ j, v j * Y ω j

/-- The leverage `ℓ(y) = yᵀ Q y - 2 v·y + c`. -/
noncomputable def ell (Y : Ω → Fin N → ℝ) (Q : Fin N → Fin N → ℝ) (v : Fin N → ℝ) (c : ℝ)
    (ω : Ω) : ℝ := quadY Y Q ω - 2 * linY Y v ω + c

/-- `Var(X - Y) ≤ 2 Var X + 2 Var Y`. -/
theorem variance_sub_le [IsProbabilityMeasure μ] {X Z : Ω → ℝ} (hX : MemLp X 2 μ)
    (hZ : MemLp Z 2 μ) : variance (X - Z) μ ≤ 2 * variance X μ + 2 * variance Z μ := by
  have h1 := variance_add hX hZ
  have h2 := variance_sub hX hZ
  have h3 := variance_nonneg (X + Z) μ
  linarith

instance holderTriple_four_four_two : ENNReal.HolderTriple 4 4 2 := ⟨by
  rw [show (2 : ℝ≥0∞)⁻¹ = 4⁻¹ + 4⁻¹ from ?_]
  rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp),
    ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]⟩

theorem memLp_quadY [IsProbabilityMeasure μ] {Y : Ω → Fin N → ℝ}
    (hY : ∀ j, MemLp (fun ω => Y ω j) 4 μ) (T : Fin N → Fin N → ℝ) :
    MemLp (quadY Y T) 2 μ := by
  unfold quadY
  refine memLp_finsetSum _ fun j _ => memLp_finsetSum _ fun k _ => ?_
  have h := (hY k).mul (hY j) (r := 2)
  have e : (fun ω => T j k * Y ω j * Y ω k) = fun ω => T j k * ((fun ω => Y ω k) * fun ω => Y ω j) ω := by
    funext ω; simp only [Pi.mul_apply]; ring
  rw [e]
  exact h.const_mul _

theorem memLp_linY [IsProbabilityMeasure μ] {Y : Ω → Fin N → ℝ}
    (hY : ∀ j, MemLp (fun ω => Y ω j) 4 μ) (v : Fin N → ℝ) :
    MemLp (linY Y v) 2 μ := by
  unfold linY
  refine memLp_finsetSum _ fun j _ => ?_
  exact ((hY j).mono_exponent (by norm_num)).const_mul _

/-- **KS Proposition 2.16, variance part (coordinate form).** -/
theorem variance_ell_le [IsProbabilityMeasure μ] {Y : Ω → Fin N → ℝ}
    (hY : ∀ j, MemLp (fun ω => Y ω j) 4 μ) {τ lam : ℝ}
    (hF2 : ∀ T : Fin N → Fin N → ℝ, (∀ j k, T j k = T k j) →
      variance (quadY Y T) μ ≤ τ ^ 2 * ∑ j, ∑ k, T j k ^ 2)
    (hcov : ∀ u : Fin N → ℝ, ∫ ω, linY Y u ω ^ 2 ∂μ ≤ lam * ∑ j, u j ^ 2)
    (Q : Fin N → Fin N → ℝ) (hQ : ∀ j k, Q j k = Q k j) (v : Fin N → ℝ) (c : ℝ) :
    variance (ell Y Q v c) μ ≤ 2 * τ ^ 2 * (∑ j, ∑ k, Q j k ^ 2) + 8 * lam * ∑ j, v j ^ 2 := by
  have hq := memLp_quadY hY Q
  have hl := memLp_linY hY v
  have hl2 : MemLp (fun ω => 2 * linY Y v ω) 2 μ := hl.const_mul 2
  have e : ell Y Q v c = fun ω => (quadY Y Q - fun ω => 2 * linY Y v ω) ω + c := by
    funext ω; simp [ell]
  rw [e, variance_add_const (hq.sub hl2).aestronglyMeasurable]
  have h1 := variance_sub_le hq hl2
  have h2 : variance (fun ω => 2 * linY Y v ω) μ = 4 * variance (linY Y v) μ := by
    rw [show (fun ω => 2 * linY Y v ω) = fun ω => (2 : ℝ) * linY Y v ω from rfl,
      variance_const_mul]; norm_num
  have h3 : variance (linY Y v) μ ≤ lam * ∑ j, v j ^ 2 := by
    refine (variance_le_expectation_sq hl.aestronglyMeasurable).trans ?_
    simpa [Pi.pow_apply] using hcov v
  have h4 := hF2 Q hQ
  nlinarith

/-- Prop. 2.16 with the Lemma 4.1 block bounds `‖Q‖_F² ≤ N/(2βλ)²`, `|v|² ≤ 1/(4β²λ)`. -/
theorem variance_ell_le_beta [IsProbabilityMeasure μ] {Y : Ω → Fin N → ℝ}
    (hY : ∀ j, MemLp (fun ω => Y ω j) 4 μ) {τ lam β : ℝ} (hlam : 0 < lam) (hβ : 0 < β)
    (hF2 : ∀ T : Fin N → Fin N → ℝ, (∀ j k, T j k = T k j) →
      variance (quadY Y T) μ ≤ τ ^ 2 * ∑ j, ∑ k, T j k ^ 2)
    (hcov : ∀ u : Fin N → ℝ, ∫ ω, linY Y u ω ^ 2 ∂μ ≤ lam * ∑ j, u j ^ 2)
    (Q : Fin N → Fin N → ℝ) (hQ : ∀ j k, Q j k = Q k j) (v : Fin N → ℝ) (c : ℝ)
    (hQF : ∑ j, ∑ k, Q j k ^ 2 ≤ N / (2 * β * lam) ^ 2)
    (hv : ∑ j, v j ^ 2 ≤ 1 / (4 * β ^ 2 * lam)) :
    variance (ell Y Q v c) μ ≤ (β ^ 2)⁻¹ * (N * (τ / lam) ^ 2 / 2 + 2) := by
  have h := variance_ell_le hY hF2 hcov Q hQ v c
  have ht : 0 ≤ 2 * τ ^ 2 := by positivity
  have hl8 : 0 ≤ 8 * lam := by positivity
  have a1 := mul_le_mul_of_nonneg_left hQF ht
  have a2 := mul_le_mul_of_nonneg_left hv hl8
  have e1 : 2 * τ ^ 2 * (N / (2 * β * lam) ^ 2) = (β ^ 2)⁻¹ * (N * (τ / lam) ^ 2 / 2) := by
    field_simp
  have e2 : 8 * lam * (1 / (4 * β ^ 2 * lam)) = (β ^ 2)⁻¹ * 2 := by
    field_simp; norm_num
  nlinarith

/-- KS's form: `Var ℓ ≤ 2 β⁻² N (τ/λ + 1)²` (for `N ≥ 1`, `τ ≥ 0`). -/
theorem variance_ell_le_ks [IsProbabilityMeasure μ] {Y : Ω → Fin N → ℝ}
    (hY : ∀ j, MemLp (fun ω => Y ω j) 4 μ) {τ lam β : ℝ} (hlam : 0 < lam) (hβ : 0 < β)
    (hτ : 0 ≤ τ) (hN : 1 ≤ N)
    (hF2 : ∀ T : Fin N → Fin N → ℝ, (∀ j k, T j k = T k j) →
      variance (quadY Y T) μ ≤ τ ^ 2 * ∑ j, ∑ k, T j k ^ 2)
    (hcov : ∀ u : Fin N → ℝ, ∫ ω, linY Y u ω ^ 2 ∂μ ≤ lam * ∑ j, u j ^ 2)
    (Q : Fin N → Fin N → ℝ) (hQ : ∀ j k, Q j k = Q k j) (v : Fin N → ℝ) (c : ℝ)
    (hQF : ∑ j, ∑ k, Q j k ^ 2 ≤ N / (2 * β * lam) ^ 2)
    (hv : ∑ j, v j ^ 2 ≤ 1 / (4 * β ^ 2 * lam)) :
    variance (ell Y Q v c) μ ≤ 2 * (β ^ 2)⁻¹ * N * (τ / lam + 1) ^ 2 := by
  have h := variance_ell_le_beta hY hlam hβ hF2 hcov Q hQ v c hQF hv
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hr : 0 ≤ τ / lam := div_nonneg hτ hlam.le
  have hb : 0 ≤ (β ^ 2)⁻¹ := by positivity
  have : N * (τ / lam) ^ 2 / 2 + 2 ≤ 2 * N * (τ / lam + 1) ^ 2 := by nlinarith
  calc variance (ell Y Q v c) μ ≤ (β ^ 2)⁻¹ * (N * (τ / lam) ^ 2 / 2 + 2) := h
    _ ≤ (β ^ 2)⁻¹ * (2 * N * (τ / lam + 1) ^ 2) := mul_le_mul_of_nonneg_left this hb
    _ = _ := by ring

end EllipsoidFitting.TighterWindow.KS216
