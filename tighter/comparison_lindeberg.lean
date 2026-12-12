import Mathlib
import tighter.comparison

/-!
# The Lindeberg replacement skeleton of KS Theorem 2.9 (deterministic and moment parts)

Koehler-Sohn (arXiv:2608.27372), Section 2.2.3. This file formalizes the parts of the Lindeberg
argument that need no analytic estimate:

* hybrid arrays `Z^[i] = (W₁, …, Wᵢ, G_{i+1}, …, Gₙ)` and the telescoping identity (35), both
  pointwise and in expectation, together with the summation of per-row bounds;
* the leave-one-out decomposition `Φᵢ = m⁽ⁱ⁾ + Δᵢ(Wᵢ)`, `Φ_{i-1} = m⁽ⁱ⁾ + Δᵢ(Gᵢ)` and the
  insertion-cost bounds (36), `0 ≤ Δᵢ(z) ≤ rᵢ(z)²/2n` at a leave-one-out minimizer;
* the quadratic minimization (42),
  `inf_u ½‖u‖² + (r + ⟪w, u⟫)²/2n = r²/(2(n + ‖w‖²))` in any real inner product space
  (`H`-inner product, `w = H⁻¹a`, `ℓ = ‖w‖_H² = ⟨a, H⁻¹ a⟩`);
* covariance matching (KS before Proposition 2.16): expectations of quadratic polynomials of the
  feature coincide for `W` and `G` when the first two moments coincide;
* the resolvent comparison `|r²/(2(n+ℓ)) - r²/(2(n+ℓ̄))| ≤ r² |ℓ - ℓ̄| / (2n²)` used in the proof
  of Theorem 2.9.

The analytic inputs (Proposition 2.14: self-concordant Taylor control (39) and the moment bounds
(37)-(38); Proposition 2.16: the conditional variance of `ℓᵢ`) are NOT formalized; they appear as
named hypotheses in `tighter/comparison_conditional.lean`.
-/

open Finset MeasureTheory

namespace EllipsoidFitting.TighterWindow

variable {X : Type*} {n : ℕ}

/-! ### Hybrid arrays and telescoping -/

/-- KS `Z^[i] = (W₁, …, Wᵢ, G_{i+1}, …, Gₙ)` (0-indexed: coordinates `j < i` come from `W`). -/
def hybrid (W G : Fin n → X) (i : ℕ) : Fin n → X := fun j => if (j : ℕ) < i then W j else G j

@[simp] theorem hybrid_zero (W G : Fin n → X) : hybrid W G 0 = G := by
  funext j; simp [hybrid]

theorem hybrid_of_le (W G : Fin n → X) {i : ℕ} (h : n ≤ i) : hybrid W G i = W := by
  funext j; simp [hybrid, lt_of_lt_of_le j.2 h]

@[simp] theorem hybrid_n (W G : Fin n → X) : hybrid W G n = W := hybrid_of_le W G le_rfl

/-- Replacing the `i`-th coordinate: `Z^[i+1] = Z^[i]` with `Gᵢ` replaced by `Wᵢ`. -/
theorem hybrid_succ_eq_update (W G : Fin n → X) (i : Fin n) :
    hybrid W G (i + 1) = Function.update (hybrid W G i) i (W i) := by
  funext j
  by_cases h : j = i
  · subst h; simp [hybrid]
  · rw [Function.update_of_ne h]
    have : (j : ℕ) ≠ i := fun e => h (Fin.ext e)
    simp only [hybrid]
    by_cases hj : (j : ℕ) < i
    · simp [hj, Nat.lt_succ_of_lt hj]
    · have : ¬ (j : ℕ) < i + 1 := by omega
      simp [hj, this]

theorem hybrid_eq_update (W G : Fin n → X) (i : Fin n) :
    hybrid W G i = Function.update (hybrid W G i) i (G i) := by
  funext j
  by_cases h : j = i
  · subst h; simp [hybrid]
  · rw [Function.update_of_ne h]

/-- KS (35), pointwise: `Ψ(W) - Ψ(G) = ∑ᵢ (Ψ(Z^[i+1]) - Ψ(Z^[i]))`. -/
theorem telescope (Ψ : (Fin n → X) → ℝ) (W G : Fin n → X) :
    Ψ W - Ψ G = ∑ i ∈ range n, (Ψ (hybrid W G (i + 1)) - Ψ (hybrid W G i)) := by
  rw [sum_range_sub (fun i => Ψ (hybrid W G i)), hybrid_n, hybrid_zero]

/-- KS (35), in expectation. -/
theorem integral_telescope {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (Ψ : (Fin n → X) → ℝ) (W G : Ω → Fin n → X)
    (_hint : ∀ i ≤ n, Integrable (fun ω => Ψ (hybrid (W ω) (G ω) i)) μ) :
    ∫ ω, Ψ (W ω) ∂μ - ∫ ω, Ψ (G ω) ∂μ =
      ∑ i ∈ range n, (∫ ω, Ψ (hybrid (W ω) (G ω) (i + 1)) ∂μ -
        ∫ ω, Ψ (hybrid (W ω) (G ω) i) ∂μ) := by
  rw [sum_range_sub (fun i => ∫ ω, Ψ (hybrid (W ω) (G ω) i) ∂μ)]
  simp

/-- Summation of per-row Lindeberg bounds: `|EΨ(W) - EΨ(G)| ≤ ∑ᵢ eᵢ`. -/
theorem abs_integral_sub_le_sum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (Ψ : (Fin n → X) → ℝ) (W G : Ω → Fin n → X)
    (hint : ∀ i ≤ n, Integrable (fun ω => Ψ (hybrid (W ω) (G ω) i)) μ) (e : ℕ → ℝ)
    (hstep : ∀ i < n, |∫ ω, Ψ (hybrid (W ω) (G ω) (i + 1)) ∂μ -
      ∫ ω, Ψ (hybrid (W ω) (G ω) i) ∂μ| ≤ e i) :
    |∫ ω, Ψ (W ω) ∂μ - ∫ ω, Ψ (G ω) ∂μ| ≤ ∑ i ∈ range n, e i := by
  rw [integral_telescope Ψ W G hint]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => hstep i (mem_range.1 hi))

/-- Uniform per-row bound: `|EΨ(W) - EΨ(G)| ≤ n e`. -/
theorem abs_integral_sub_le_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (Ψ : (Fin n → X) → ℝ) (W G : Ω → Fin n → X)
    (hint : ∀ i ≤ n, Integrable (fun ω => Ψ (hybrid (W ω) (G ω) i)) μ) (e : ℝ)
    (hstep : ∀ i < n, |∫ ω, Ψ (hybrid (W ω) (G ω) (i + 1)) ∂μ -
      ∫ ω, Ψ (hybrid (W ω) (G ω) i) ∂μ| ≤ e) :
    |∫ ω, Ψ (W ω) ∂μ - ∫ ω, Ψ (G ω) ∂μ| ≤ n * e := by
  have := abs_integral_sub_le_sum Ψ W G hint (fun _ => e) hstep
  simpa using this

/-! ### Leave-one-out objective and insertion cost -/

section LeaveOneOut

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- KS (33): the leave-one-out objective `F⁽ⁱ⁾(θ, b)` (the barrier term is added separately). -/
noncomputable def looF (pair : X → E →ₗ[ℝ] ℝ) (ρ : E → ℝ) (Z : Fin n → X) (i : Fin n) (β : ℝ)
    (θ : E) (b : ℝ) : ℝ :=
  (1 / (2 * n)) * ∑ j ∈ univ.erase i, (b - pair (Z j) θ) ^ 2 + β * (ρ θ + b ^ 2)

theorem objF_update (pair : X → E →ₗ[ℝ] ℝ) (ρ : E → ℝ) (Z : Fin n → X)
    (i : Fin n) (z : X) (β : ℝ) (θ : E) (b : ℝ) :
    objF pair ρ (Function.update Z i z) β θ b =
      looF pair ρ Z i β θ b + (b - pair z θ) ^ 2 / (2 * n) := by
  unfold objF looF
  rw [← add_sum_erase _ _ (mem_univ i)]
  have : ∑ j ∈ univ.erase i, (b - pair (Function.update Z i z j) θ) ^ 2 =
      ∑ j ∈ univ.erase i, (b - pair (Z j) θ) ^ 2 := by
    apply sum_congr rfl; intro j hj
    rw [Function.update_of_ne (ne_of_mem_erase hj)]
  rw [this, Function.update_self]
  ring

/-- `m⁽ⁱ⁾ = inf_{θ ∈ D, b} F⁽ⁱ⁾ + γ B`. -/
noncomputable def looValue (D : Set E) (pair : X → E →ₗ[ℝ] ℝ) (ρ B : E → ℝ) (Z : Fin n → X)
    (i : Fin n) (β γ : ℝ) : ℝ :=
  ⨅ p : D × ℝ, looF pair ρ Z i β p.1 p.2 + γ * B p.1

/-- KS insertion cost `Δᵢ(z) = Φ(Z with z at i) - m⁽ⁱ⁾`. -/
noncomputable def insertionCost (D : Set E) (pair : X → E →ₗ[ℝ] ℝ)
    (ρ B : E → ℝ) (Z : Fin n → X) (i : Fin n) (β γ : ℝ) (z : X) : ℝ :=
  barrierPhi D pair ρ B (Function.update Z i z) β γ - looValue D pair ρ B Z i β γ

theorem looF_nonneg (pair : X → E →ₗ[ℝ] ℝ) {ρ : E → ℝ} (Z : Fin n → X) (i : Fin n) {β : ℝ}
    (hβ : 0 ≤ β) (hρ : ∀ θ, 0 ≤ ρ θ) (θ : E) (b : ℝ) : 0 ≤ looF pair ρ Z i β θ b := by
  unfold looF
  have h2 : 0 ≤ ∑ j ∈ univ.erase i, (b - pair (Z j) θ) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have h3 : 0 ≤ ρ θ + b ^ 2 := add_nonneg (hρ θ) (sq_nonneg _)
  positivity

/-- Pointwise identity behind `Φᵢ = m⁽ⁱ⁾ + Δᵢ(Wᵢ)`, `Φ_{i-1} = m⁽ⁱ⁾ + Δᵢ(Gᵢ)`. -/
theorem barrierPhi_hybrid_sub (D : Set E) (pair : X → E →ₗ[ℝ] ℝ)
    (ρ B : E → ℝ) (W G : Fin n → X) (i : Fin n) (β γ : ℝ) :
    barrierPhi D pair ρ B (hybrid W G (i + 1)) β γ - barrierPhi D pair ρ B (hybrid W G i) β γ =
      insertionCost D pair ρ B (hybrid W G i) i β γ (W i) -
        insertionCost D pair ρ B (hybrid W G i) i β γ (G i) := by
  unfold insertionCost
  rw [hybrid_succ_eq_update, ← hybrid_eq_update]
  ring

/-- KS (36), lower bound: `0 ≤ Δᵢ(z)`. -/
theorem insertionCost_nonneg {D : Set E} (hD : D.Nonempty)
    (pair : X → E →ₗ[ℝ] ℝ) {ρ B : E → ℝ} (Z : Fin n → X) (i : Fin n) {β γ : ℝ} (hβ : 0 ≤ β)
    (hγ : 0 ≤ γ) (hρ : ∀ θ, 0 ≤ ρ θ) (hB : ∀ θ ∈ D, 0 ≤ B θ) (z : X) :
    0 ≤ insertionCost D pair ρ B Z i β γ z := by
  have : Nonempty (D × ℝ) := ⟨(⟨hD.some, hD.some_mem⟩, 0)⟩
  unfold insertionCost barrierPhi looValue
  rw [sub_nonneg]
  have hbdd : BddBelow (Set.range fun p : D × ℝ => looF pair ρ Z i β p.1 p.2 + γ * B p.1) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨p, rfl⟩
    exact add_nonneg (looF_nonneg pair Z i hβ hρ _ _) (mul_nonneg hγ (hB _ p.1.2))
  refine le_ciInf fun p => ?_
  rw [objF_update]
  have := ciInf_le hbdd p
  have : 0 ≤ (p.2 - pair z p.1) ^ 2 / (2 * n) := by positivity
  linarith

/-- KS (36), upper bound, at any comparison point `p`: `Δᵢ(z) ≤ (F⁽ⁱ⁾(p) + γB(p) - m⁽ⁱ⁾) + rₚ(z)²/2n`.
At a leave-one-out minimizer the first bracket vanishes and this is `rᵢ(z)²/2n`. -/
theorem insertionCost_le {D : Set E} (pair : X → E →ₗ[ℝ] ℝ)
    {ρ B : E → ℝ} (Z : Fin n → X) (i : Fin n) {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hρ : ∀ θ, 0 ≤ ρ θ) (hB : ∀ θ ∈ D, 0 ≤ B θ) (z : X) {θ : E} (hθ : θ ∈ D) (b : ℝ) :
    insertionCost D pair ρ B Z i β γ z ≤
      (looF pair ρ Z i β θ b + γ * B θ - looValue D pair ρ B Z i β γ) +
        (b - pair z θ) ^ 2 / (2 * n) := by
  unfold insertionCost
  have := barrierPhi_le (pair := pair) (Z := Function.update Z i z) hβ hγ hρ hB hθ b
  rw [objF_update] at this
  linarith

end LeaveOneOut

/-! ### The quadratic minimization (42) -/

section Quadratic

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Scalar core of (42): if `q ℓ ≥ s²`, `q, ℓ ≥ 0`, `N > 0`, then
`½ q + (r + s)²/(2N) ≥ r²/(2(N + ℓ))`. -/
theorem quad_scalar_lower {N ℓ q s r : ℝ} (hN : 0 < N) (hℓ : 0 ≤ ℓ) (hq : 0 ≤ q)
    (hqs : s ^ 2 ≤ q * ℓ) : r ^ 2 / (2 * (N + ℓ)) ≤ q / 2 + (r + s) ^ 2 / (2 * N) := by
  have hNl : 0 < N + ℓ := by linarith
  -- reduce to `X := (q N + (r+s)²)(N+ℓ) - r² N ≥ 0`
  suffices hX : 0 ≤ (q * N + (r + s) ^ 2) * (N + ℓ) - r ^ 2 * N by
    rw [div_add_div _ _ (by norm_num : (2 : ℝ) ≠ 0) (by positivity),
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  rcases hℓ.lt_or_eq with hl | hl
  · -- `ℓ X ≥ (N s + ℓ (r + s))² ≥ 0`
    have key : ℓ * ((q * N + (r + s) ^ 2) * (N + ℓ) - r ^ 2 * N) ≥ (N * s + ℓ * (r + s)) ^ 2 := by
      have : (s ^ 2 * N + ℓ * (r + s) ^ 2) * (N + ℓ) - ℓ * r ^ 2 * N =
          (N * s + ℓ * (r + s)) ^ 2 := by ring
      nlinarith [mul_le_mul_of_nonneg_right hqs (le_of_lt (mul_pos hN hNl))]
    by_contra hneg
    push Not at hneg
    nlinarith [sq_nonneg (N * s + ℓ * (r + s)), mul_neg_of_pos_of_neg hl hneg]
  · subst hl
    have : s = 0 := by nlinarith [sq_nonneg s]
    subst this
    nlinarith [mul_nonneg hq (mul_nonneg hN.le hN.le)]

/-- KS (42), lower bound: `½‖u‖² + (r + ⟪w, u⟫)²/(2N) ≥ r²/(2(N + ‖w‖²))` for every `u`. -/
theorem quad_lower (N r : ℝ) (hN : 0 < N) (w u : F) :
    r ^ 2 / (2 * (N + ‖w‖ ^ 2)) ≤ ‖u‖ ^ 2 / 2 + (r + inner ℝ w u) ^ 2 / (2 * N) := by
  apply quad_scalar_lower hN (by positivity) (by positivity)
  have := abs_real_inner_le_norm w u
  have h2 : (inner ℝ w u) ^ 2 ≤ (‖w‖ * ‖u‖) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
  nlinarith

/-- KS (42), attainment: the value `r²/(2(N + ‖w‖²))` is attained at `u = -(r/(N + ‖w‖²)) w`. -/
theorem quad_attained (N r : ℝ) (hN : 0 < N) (w : F) :
    ‖-(r / (N + ‖w‖ ^ 2)) • w‖ ^ 2 / 2 + (r + inner ℝ w (-(r / (N + ‖w‖ ^ 2)) • w)) ^ 2 / (2 * N) =
      r ^ 2 / (2 * (N + ‖w‖ ^ 2)) := by
  have hNl : 0 < N + ‖w‖ ^ 2 := by positivity
  rw [norm_smul, inner_smul_right, real_inner_self_eq_norm_sq, mul_pow, Real.norm_eq_abs, sq_abs]
  field_simp
  ring

end Quadratic

/-! ### Covariance matching -/

/-- Covariance matching: if two random vectors in `ℝ^N` have the same first and second moments,
every quadratic polynomial has the same expectation under both (KS: `Eᵢ rᵢ(Wᵢ)² = Eᵢ rᵢ(Gᵢ)²`
and `Eᵢ ℓᵢ(Wᵢ) = Eᵢ ℓᵢ(Gᵢ)`, conditionally on the shared randomness). -/
theorem integral_quadratic_eq_of_moments {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {N : ℕ}
    (Y : Ω → Fin N → ℝ) (Y' : Ω' → Fin N → ℝ)
    (h1 : ∀ j, Integrable (fun ω => Y ω j) μ) (h1' : ∀ j, Integrable (fun ω => Y' ω j) ν)
    (h2 : ∀ j k, Integrable (fun ω => Y ω j * Y ω k) μ)
    (h2' : ∀ j k, Integrable (fun ω => Y' ω j * Y' ω k) ν)
    (hm1 : ∀ j, ∫ ω, Y ω j ∂μ = ∫ ω, Y' ω j ∂ν)
    (hm2 : ∀ j k, ∫ ω, Y ω j * Y ω k ∂μ = ∫ ω, Y' ω j * Y' ω k ∂ν)
    (Q : Fin N → Fin N → ℝ) (L : Fin N → ℝ) (c : ℝ) :
    ∫ ω, (∑ j, ∑ k, Q j k * (Y ω j * Y ω k) + ∑ j, L j * Y ω j + c) ∂μ =
      ∫ ω, (∑ j, ∑ k, Q j k * (Y' ω j * Y' ω k) + ∑ j, L j * Y' ω j + c) ∂ν := by
  have iQ : Integrable (fun ω => ∑ j, ∑ k, Q j k * (Y ω j * Y ω k)) μ :=
    integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => (h2 j k).const_mul _
  have iQ' : Integrable (fun ω => ∑ j, ∑ k, Q j k * (Y' ω j * Y' ω k)) ν :=
    integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => (h2' j k).const_mul _
  have iL : Integrable (fun ω => ∑ j, L j * Y ω j) μ :=
    integrable_finsetSum _ fun j _ => (h1 j).const_mul _
  have iL' : Integrable (fun ω => ∑ j, L j * Y' ω j) ν :=
    integrable_finsetSum _ fun j _ => (h1' j).const_mul _
  rw [integral_add (f := fun ω => ∑ j, ∑ k, Q j k * (Y ω j * Y ω k) + ∑ j, L j * Y ω j)
      (g := fun _ => c) (iQ.add iL) (integrable_const c),
    integral_add (f := fun ω => ∑ j, ∑ k, Q j k * (Y' ω j * Y' ω k) + ∑ j, L j * Y' ω j)
      (g := fun _ => c) (iQ'.add iL') (integrable_const c),
    integral_add iQ iL, integral_add iQ' iL']
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => (h2 j k).const_mul _,
    integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => (h2' j k).const_mul _,
    integral_finsetSum _ fun j _ => (h1 j).const_mul _,
    integral_finsetSum _ fun j _ => (h1' j).const_mul _]
  have eQ : ∀ j, ∫ ω, ∑ k, Q j k * (Y ω j * Y ω k) ∂μ = ∫ ω, ∑ k, Q j k * (Y' ω j * Y' ω k) ∂ν := by
    intro j
    rw [integral_finsetSum _ fun k _ => (h2 j k).const_mul _,
      integral_finsetSum _ fun k _ => (h2' j k).const_mul _]
    apply sum_congr rfl; intro k _
    rw [integral_const_mul, integral_const_mul, hm2]
  have eL : ∀ j, ∫ ω, L j * Y ω j ∂μ = ∫ ω, L j * Y' ω j ∂ν := by
    intro j; rw [integral_const_mul, integral_const_mul, hm1]
  simp only [eQ, eL, integral_const, probReal_univ, one_smul]

/-! ### Resolvent comparison -/

/-- `|r²/(2(N+ℓ)) - r²/(2(N+ℓ'))| ≤ r² |ℓ - ℓ'| / (2N²)` for `ℓ, ℓ' ≥ 0`, `N > 0`. -/
theorem abs_resolvent_sub_le {N ℓ ℓ' r : ℝ} (hN : 0 < N) (hℓ : 0 ≤ ℓ) (hℓ' : 0 ≤ ℓ') :
    |r ^ 2 / (2 * (N + ℓ)) - r ^ 2 / (2 * (N + ℓ'))| ≤ r ^ 2 * |ℓ - ℓ'| / (2 * N ^ 2) := by
  have h1 : 0 < N + ℓ := by linarith
  have h2 : 0 < N + ℓ' := by linarith
  have e : r ^ 2 / (2 * (N + ℓ)) - r ^ 2 / (2 * (N + ℓ')) =
      r ^ 2 * (ℓ' - ℓ) / (2 * ((N + ℓ) * (N + ℓ'))) := by field_simp; ring
  have hden : 0 < 2 * ((N + ℓ) * (N + ℓ')) := by positivity
  rw [e, abs_div, abs_of_pos hden, abs_mul, abs_of_nonneg (sq_nonneg r), abs_sub_comm]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  nlinarith [mul_nonneg hℓ hℓ', mul_nonneg hN.le hℓ, mul_nonneg hN.le hℓ']

end EllipsoidFitting.TighterWindow
