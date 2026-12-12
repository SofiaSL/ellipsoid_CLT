import Mathlib

/-!
# The ridge/barrier-regularized least-squares objective and barrier removal (KS Lemma 2.11)

Abstract setting of Koehler-Sohn (arXiv:2608.27372), Section 2.2. Features `Z i : X`, parameters
`θ : E` (a real vector space), a pairing `pair z : E →ₗ[ℝ] ℝ` (for matrices: the Frobenius pairing
`⟨z, θ⟩`), and a ridge penalty `ρ : E → ℝ` (for matrices: `λ ‖θ‖_F²`, `λ = 2/d`). For a domain
`D ⊆ E`, a barrier `B` and `β, γ ≥ 0`:

* `objF pair ρ Z β θ b = (1/2n) ∑ᵢ (b - ⟨Zᵢ, θ⟩)² + β (ρ θ + b²)` (KS `F_Z(θ, b; β)`);
* `barrierPhi D pair ρ B Z β γ = inf_{θ ∈ D, b} objF + γ B θ` (KS (19), `Φ_Z(D, B; β, γ)`);
* `ridgePhi D pair ρ Z β = inf_{θ ∈ D, b} objF` (KS `Φ_Z(D; β)`).

Everything here is deterministic: it holds for every realization of the features.

## Main statements

* `objF_contract_le`: convexity of `F` along the contraction toward a reference pair.
* `ridgePhi_le_barrierPhi`, `barrierPhi_le_ridgePhi_add`: KS Lemma 2.11, (28).
* `abs_ridgePhi_sub_le`: KS (29), the barrier-removal triangle inequality.
* `ridgePhi_le_objF_of_contract`: the value over a relatively open domain is at most the value at
  any point whose contraction toward the reference lies in the domain (closure/density step used in
  KS (16)).
* `lambdaRef_le`: the reference scale `Λ_ref` evaluated at the reference point.
-/

open Finset

namespace EllipsoidFitting.TighterWindow

variable {X E : Type*} [AddCommGroup E] [Module ℝ E]

/-- KS `F_Z(θ, b; β) = (1/2n) ∑ᵢ (b - ⟨Zᵢ, θ⟩)² + β (ρ(θ) + b²)`. -/
noncomputable def objF {n : ℕ} (pair : X → E →ₗ[ℝ] ℝ) (ρ : E → ℝ) (Z : Fin n → X) (β : ℝ)
    (θ : E) (b : ℝ) : ℝ :=
  (1 / (2 * n)) * ∑ i, (b - pair (Z i) θ) ^ 2 + β * (ρ θ + b ^ 2)

/-- KS (19): `Φ_Z(D, B; β, γ) = inf_{θ ∈ D, b ∈ ℝ} F_Z(θ, b; β) + γ B(θ)`. -/
noncomputable def barrierPhi {n : ℕ} (D : Set E) (pair : X → E →ₗ[ℝ] ℝ) (ρ : E → ℝ)
    (B : E → ℝ) (Z : Fin n → X) (β γ : ℝ) : ℝ :=
  ⨅ p : D × ℝ, objF pair ρ Z β p.1 p.2 + γ * B p.1

/-- KS `Φ_Z(D; β) = inf_{θ ∈ D, b ∈ ℝ} F_Z(θ, b; β)`. -/
noncomputable def ridgePhi {n : ℕ} (D : Set E) (pair : X → E →ₗ[ℝ] ℝ) (ρ : E → ℝ)
    (Z : Fin n → X) (β : ℝ) : ℝ :=
  ⨅ p : D × ℝ, objF pair ρ Z β p.1 p.2

variable {n : ℕ} {pair : X → E →ₗ[ℝ] ℝ} {ρ : E → ℝ} {Z : Fin n → X}

theorem objF_nonneg {β : ℝ} (hβ : 0 ≤ β) (hρ : ∀ θ, 0 ≤ ρ θ) (θ : E) (b : ℝ) :
    0 ≤ objF pair ρ Z β θ b := by
  unfold objF
  have : 0 ≤ (1 / (2 * (n : ℝ))) := by positivity
  have h2 : 0 ≤ ∑ i, (b - pair (Z i) θ) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have h3 : 0 ≤ ρ θ + b ^ 2 := add_nonneg (hρ θ) (sq_nonneg _)
  positivity

/-- Scalar convexity of the square along a segment. -/
theorem sq_segment_le (x y : ℝ) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    ((1 - ε) * x + ε * y) ^ 2 ≤ (1 - ε) * x ^ 2 + ε * y ^ 2 := by
  nlinarith [sq_nonneg (x - y), mul_nonneg h0 (sub_nonneg.2 h1)]

/-- Convexity of `F` along a segment, given convexity of `ρ` along it (`β ≥ 0`). -/
theorem objF_segment_le {β : ℝ} (hβ : 0 ≤ β) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (θ θ' : E)
    (b b' : ℝ) (hρc : ρ ((1 - ε) • θ + ε • θ') ≤ (1 - ε) * ρ θ + ε * ρ θ') :
    objF pair ρ Z β ((1 - ε) • θ + ε • θ') ((1 - ε) * b + ε * b') ≤
      (1 - ε) * objF pair ρ Z β θ b + ε * objF pair ρ Z β θ' b' := by
  unfold objF
  have hsum : ∑ i, ((1 - ε) * b + ε * b' - pair (Z i) ((1 - ε) • θ + ε • θ')) ^ 2 ≤
      (1 - ε) * ∑ i, (b - pair (Z i) θ) ^ 2 + ε * ∑ i, (b' - pair (Z i) θ') ^ 2 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum; intro i _
    have e : (1 - ε) * b + ε * b' - pair (Z i) ((1 - ε) • θ + ε • θ') =
        (1 - ε) * (b - pair (Z i) θ) + ε * (b' - pair (Z i) θ') := by
      simp only [map_add, map_smul, smul_eq_mul]; ring
    rw [e]; exact sq_segment_le _ _ h0 h1
  have hb := sq_segment_le b b' h0 h1
  have hc : 0 ≤ (1 / (2 * (n : ℝ))) := by positivity
  have k1 := mul_le_mul_of_nonneg_left hsum hc
  have k2 : β * (ρ ((1 - ε) • θ + ε • θ') + ((1 - ε) * b + ε * b') ^ 2) ≤
      β * ((1 - ε) * ρ θ + ε * ρ θ' + ((1 - ε) * b ^ 2 + ε * b' ^ 2)) :=
    mul_le_mul_of_nonneg_left (add_le_add hρc hb) hβ
  nlinarith

/-- Contraction bound used in KS Lemma 2.11: `F(θ_ε, b_ε) ≤ F(θ, b) + ε F(θ_ref, b_ref)`. -/
theorem objF_contract_le {β : ℝ} (hβ : 0 ≤ β) (hρ : ∀ θ, 0 ≤ ρ θ) {ε : ℝ} (h0 : 0 ≤ ε)
    (h1 : ε ≤ 1) (θ θr : E) (b br : ℝ)
    (hρc : ρ ((1 - ε) • θ + ε • θr) ≤ (1 - ε) * ρ θ + ε * ρ θr) :
    objF pair ρ Z β ((1 - ε) • θ + ε • θr) ((1 - ε) * b + ε * br) ≤
      objF pair ρ Z β θ b + ε * objF pair ρ Z β θr br := by
  have := objF_segment_le (pair := pair) (Z := Z) hβ h0 h1 θ θr b br hρc
  have hF := objF_nonneg (pair := pair) (Z := Z) hβ hρ θ b
  nlinarith

theorem bddBelow_barrier {D : Set E} {B : E → ℝ} {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hρ : ∀ θ, 0 ≤ ρ θ) (hB : ∀ θ ∈ D, 0 ≤ B θ) :
    BddBelow (Set.range fun p : D × ℝ => objF pair ρ Z β p.1 p.2 + γ * B p.1) :=
  ⟨0, by
    rintro _ ⟨p, rfl⟩
    exact add_nonneg (objF_nonneg hβ hρ _ _) (mul_nonneg hγ (hB _ p.1.2))⟩

theorem bddBelow_ridge {D : Set E} {β : ℝ} (hβ : 0 ≤ β) (hρ : ∀ θ, 0 ≤ ρ θ) :
    BddBelow (Set.range fun p : D × ℝ => objF pair ρ Z β p.1 p.2) :=
  ⟨0, by rintro _ ⟨p, rfl⟩; exact objF_nonneg hβ hρ _ _⟩

theorem ridgePhi_nonneg {D : Set E} {β : ℝ} (hβ : 0 ≤ β) (hρ : ∀ θ, 0 ≤ ρ θ) :
    0 ≤ ridgePhi D pair ρ Z β := by
  unfold ridgePhi
  rcases isEmpty_or_nonempty (D × ℝ) with h | h
  · simp
  · exact le_ciInf fun p => objF_nonneg hβ hρ _ _

theorem ridgePhi_le_objF {D : Set E} {β : ℝ} (hβ : 0 ≤ β) (hρ : ∀ θ, 0 ≤ ρ θ) {θ : E}
    (hθ : θ ∈ D) (b : ℝ) : ridgePhi D pair ρ Z β ≤ objF pair ρ Z β θ b :=
  ciInf_le (bddBelow_ridge hβ hρ) (⟨θ, hθ⟩, b)

theorem barrierPhi_le {D : Set E} {B : E → ℝ} {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hρ : ∀ θ, 0 ≤ ρ θ) (hB : ∀ θ ∈ D, 0 ≤ B θ) {θ : E} (hθ : θ ∈ D) (b : ℝ) :
    barrierPhi D pair ρ B Z β γ ≤ objF pair ρ Z β θ b + γ * B θ :=
  ciInf_le (bddBelow_barrier hβ hγ hρ hB) (⟨θ, hθ⟩, b)

/-- KS Lemma 2.11, left inequality of (28): `Φ_Z(D; β) ≤ Φ_Z(D, B; β, γ)`. -/
theorem ridgePhi_le_barrierPhi {D : Set E} (hD : D.Nonempty) {B : E → ℝ} {β γ : ℝ}
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hρ : ∀ θ, 0 ≤ ρ θ) (hB : ∀ θ ∈ D, 0 ≤ B θ) :
    ridgePhi D pair ρ Z β ≤ barrierPhi D pair ρ B Z β γ := by
  have : Nonempty (D × ℝ) := ⟨(⟨hD.some, hD.some_mem⟩, 0)⟩
  unfold barrierPhi
  refine le_ciInf fun p => ?_
  calc ridgePhi D pair ρ Z β ≤ objF pair ρ Z β p.1 p.2 := ridgePhi_le_objF hβ hρ p.1.2 _
    _ ≤ _ := le_add_of_nonneg_right (mul_nonneg hγ (hB _ p.1.2))

/-- KS Lemma 2.11, right inequality of (28), with the barrier-parameter input isolated as the
contraction bound `hBc` (proved for the concrete barriers in `tighter/barriers.lean` with `ϑ = d`
and `ϑ = 2d`):
`Φ_Z(D, B; β, γ) ≤ Φ_Z(D; β) + ε F_Z(θ_ref, b_ref; β) + γ B(θ_ref) + γ ϑ log(1/ε)`. -/
theorem barrierPhi_le_ridgePhi_add {D : Set E} (hD : D.Nonempty) {B : E → ℝ} {β γ ε ϑ : ℝ}
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hρ : ∀ θ, 0 ≤ ρ θ) (hB : ∀ θ ∈ D, 0 ≤ B θ)
    (hε0 : 0 < ε) (hε1 : ε < 1) {θr : E} (br : ℝ)
    (hmem : ∀ θ ∈ D, (1 - ε) • θ + ε • θr ∈ D)
    (hρc : ∀ θ ∈ D, ρ ((1 - ε) • θ + ε • θr) ≤ (1 - ε) * ρ θ + ε * ρ θr)
    (hBc : ∀ θ ∈ D, B ((1 - ε) • θ + ε • θr) ≤ B θr + ϑ * Real.log (1 / ε)) :
    barrierPhi D pair ρ B Z β γ ≤ ridgePhi D pair ρ Z β +
      (ε * objF pair ρ Z β θr br + γ * B θr + γ * ϑ * Real.log (1 / ε)) := by
  have : Nonempty (D × ℝ) := ⟨(⟨hD.some, hD.some_mem⟩, 0)⟩
  rw [← sub_le_iff_le_add]
  unfold ridgePhi
  refine le_ciInf fun p => ?_
  rw [sub_le_iff_le_add]
  obtain ⟨⟨θ, hθ⟩, b⟩ := p
  have h1 := barrierPhi_le (pair := pair) (Z := Z) hβ hγ hρ hB (hmem θ hθ) ((1 - ε) * b + ε * br)
  have h2 := objF_contract_le (pair := pair) (Z := Z) hβ hρ hε0.le hε1.le θ θr b br (hρc θ hθ)
  have h3 := mul_le_mul_of_nonneg_left (hBc θ hθ) hγ
  simp only at *
  nlinarith

/-- KS (29): barrier removal for two feature arrays, via the triangle inequality. -/
theorem abs_ridgePhi_sub_le {D : Set E} (hD : D.Nonempty) {B : E → ℝ} {β γ ε ϑ : ℝ}
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hρ : ∀ θ, 0 ≤ ρ θ) (hB : ∀ θ ∈ D, 0 ≤ B θ)
    (hε0 : 0 < ε) (hε1 : ε < 1) {θr : E} (br : ℝ)
    (hmem : ∀ θ ∈ D, (1 - ε) • θ + ε • θr ∈ D)
    (hρc : ∀ θ ∈ D, ρ ((1 - ε) • θ + ε • θr) ≤ (1 - ε) * ρ θ + ε * ρ θr)
    (hBc : ∀ θ ∈ D, B ((1 - ε) • θ + ε • θr) ≤ B θr + ϑ * Real.log (1 / ε))
    (W G : Fin n → X) :
    |ridgePhi D pair ρ W β - ridgePhi D pair ρ G β| ≤
      |barrierPhi D pair ρ B W β γ - barrierPhi D pair ρ B G β γ| +
        ε * (objF pair ρ W β θr br + objF pair ρ G β θr br) + 2 * γ * B θr +
          2 * γ * ϑ * Real.log (1 / ε) := by
  have aW := ridgePhi_le_barrierPhi (pair := pair) (Z := W) hD hβ hγ hρ hB
  have aG := ridgePhi_le_barrierPhi (pair := pair) (Z := G) hD hβ hγ hρ hB
  have bW := barrierPhi_le_ridgePhi_add (pair := pair) (Z := W) hD hβ hγ hρ hB hε0 hε1 br
    hmem hρc hBc
  have bG := barrierPhi_le_ridgePhi_add (pair := pair) (Z := G) hD hβ hγ hρ hB hε0 hε1 br
    hmem hρc hBc
  rw [abs_le]
  constructor
  · have := neg_abs_le (barrierPhi D pair ρ B W β γ - barrierPhi D pair ρ B G β γ)
    linarith
  · have := le_abs_self (barrierPhi D pair ρ B W β γ - barrierPhi D pair ρ B G β γ)
    linarith

/-- Elementary limit: if `a ≤ b + ε c` for all `ε ∈ (0, 1)`, then `a ≤ b`. -/
theorem le_of_forall_small_mul {a b c : ℝ} (h : ∀ ε : ℝ, 0 < ε → ε < 1 → a ≤ b + ε * c) :
    a ≤ b := by
  by_contra hab
  replace hab := lt_of_not_ge hab
  set ε := min (1 / 2) ((a - b) / (2 * (|c| + 1))) with hε
  have hc1 : 0 < |c| + 1 := by positivity
  have hε0 : 0 < ε := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have h1 := h ε hε0 hε1
  have h2 : ε * c ≤ ε * |c| := mul_le_mul_of_nonneg_left (le_abs_self c) hε0.le
  have h3 : ε ≤ (a - b) / (2 * (|c| + 1)) := min_le_right _ _
  have h4 : ε * (2 * (|c| + 1)) ≤ a - b := by
    rwa [le_div_iff₀ (by positivity)] at h3
  nlinarith [abs_nonneg c]

/-- Closure step (KS (16)): if every contraction `(1-ε) θ + ε θ_ref`, `ε ∈ (0,1)`, lies in `D`, then
`Φ_Z(D; β) ≤ F_Z(θ, b; β)`. With `θ` a PSD fit and `D = R_d°` this gives `Φ_Z(R_d°) = 0`. -/
theorem ridgePhi_le_objF_of_contract {D : Set E} {β : ℝ} (hβ : 0 ≤ β) (hρ : ∀ θ, 0 ≤ ρ θ)
    {θ θr : E} (b br : ℝ) (hmem : ∀ ε : ℝ, 0 < ε → ε < 1 → (1 - ε) • θ + ε • θr ∈ D)
    (hρc : ∀ ε : ℝ, 0 < ε → ε < 1 → ρ ((1 - ε) • θ + ε • θr) ≤ (1 - ε) * ρ θ + ε * ρ θr) :
    ridgePhi D pair ρ Z β ≤ objF pair ρ Z β θ b := by
  apply le_of_forall_small_mul (c := objF pair ρ Z β θr br)
  intro ε h0 h1
  exact (ridgePhi_le_objF hβ hρ (hmem ε h0 h1) _).trans
    (objF_contract_le hβ hρ h0.le h1.le θ θr b br (hρc ε h0 h1))

/-- KS (24): the reference scale `Λ_ref = 1 + (1/β)(1 + inf_{θ ∈ D} (ρ θ + γ B θ))`. -/
noncomputable def lambdaRef (D : Set E) (ρ B : E → ℝ) (β γ : ℝ) : ℝ :=
  1 + (1 / β) * (1 + ⨅ θ : D, (ρ θ + γ * B θ))

omit [AddCommGroup E] [Module ℝ E] in
/-- `Λ_ref ≤ 1 + (1/β)(1 + ρ θ + γ B θ)` at any `θ ∈ D`; with `θ = I`, `ρ I = (2/d)‖I‖² = 2`,
`B(I) = 0` this is `Λ_ref ≤ 1 + 3/β`. -/
theorem lambdaRef_le {D : Set E} {B : E → ℝ} {β γ : ℝ} (hβ : 0 < β) (hγ : 0 ≤ γ)
    (hρ : ∀ θ, 0 ≤ ρ θ) (hB : ∀ θ ∈ D, 0 ≤ B θ) {θ : E} (hθ : θ ∈ D) :
    lambdaRef D ρ B β γ ≤ 1 + (1 / β) * (1 + (ρ θ + γ * B θ)) := by
  unfold lambdaRef
  have hbdd : BddBelow (Set.range fun t : D => ρ t + γ * B t) :=
    ⟨0, by rintro _ ⟨t, rfl⟩; exact add_nonneg (hρ _) (mul_nonneg hγ (hB _ t.2))⟩
  have := ciInf_le hbdd (⟨θ, hθ⟩ : D)
  have hb : 0 ≤ 1 / β := by positivity
  gcongr

omit [AddCommGroup E] [Module ℝ E] in
/-- Scalar form used in the specialization: with `β ≤ 1`, `ρ I = 2`, `B I = 0`, `Λ_ref ≤ 4/β`. -/
theorem lambdaRef_le_four_div {D : Set E} {B : E → ℝ} {β γ : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hγ : 0 ≤ γ) (hρ : ∀ θ, 0 ≤ ρ θ) (hB : ∀ θ ∈ D, 0 ≤ B θ) {θ : E} (hθ : θ ∈ D)
    (hρθ : ρ θ = 2) (hBθ : B θ = 0) : lambdaRef D ρ B β γ ≤ 4 / β := by
  have := lambdaRef_le hβ hγ hρ hB hθ
  rw [hρθ, hBθ] at this
  have : 1 + 1 / β * (1 + (2 + γ * 0)) = 1 + 3 / β := by ring
  have h1 : 1 ≤ 1 / β := by rw [le_div_iff₀ hβ]; linarith
  calc lambdaRef D ρ B β γ ≤ 1 + 3 / β := by linarith
    _ ≤ 4 / β := by rw [show (4 : ℝ) / β = 1 / β + 3 / β by ring]; linarith

end EllipsoidFitting.TighterWindow
