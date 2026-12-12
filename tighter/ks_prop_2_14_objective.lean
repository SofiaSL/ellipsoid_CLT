import tighter.ks_prop_2_14
import tighter.ks_prop_2_14_hessian
import tighter.comparison_lindeberg

/-!
# Linking KS Proposition 2.14 to the leave-one-out objective (worker A05)

Coordinates as in `tighter.ks_prop_2_14_hessian`: `p : Fin m ⊕ Unit → ℝ`, `pV = (p (inl j))ⱼ`
(the coordinates of `θ` in an orthonormal basis of the direction space `V`) and `p (inr ())`
(the intercept `b`). The leave-one-out objective is

  `G(p) = ½ pᵀ A p + gᵀ p + c₀ + γ B(pV)`,   feasible iff `pV ∈ Dc`,

with `A` symmetric and `A ⪰ 2β diag(λ, …, λ, 1)` (least squares + ridge), and `B` a barrier on
the convex set `Dc`. Its minimizer `p⋆` is a hypothesis (`hmin`). Inserting a row with residual
`r` and direction `a = (-P_V z, 1)` adds `(r + aᵀ(p - p⋆))²/(2n)`, and

  `Δ = inf_{p feasible} [G(p) + (r + aᵀ(p - p⋆))²/(2n) - G(p⋆)]`.

`BarrierLineData B Dc c K` records KS Definition 2.7 along every line through `c`:
derivatives up to order three, convexity, (SC), blow-up at the boundary, and
`D²B(c)[v, v] = vᵀ K v`.

Main results:

* `taylor_identity` (KS (40)–(41)): for feasible `p⋆ + u`,
  `G(p⋆+u) - G(p⋆) = ½ uᵀ H u + γ R(u)` with `H = A + γ K̃`.
* `quad_ge` / `quad_hat` (KS (42)): `½uᵀHu + (r + aᵀu)²/(2n) ≥ r²/(2(n+ℓ))`, with equality
  at `û = -(r/(n+ℓ)) H⁻¹ a`, where `ℓ = aᵀ H⁻¹ a`.
* `insertion_quadratic_approx` (KS (39) pointwise, the hypothesis `hloc` of A02's
  `row_step_of_loc`): if `nγ ≥ 64` and `r⁴ ≤ nγ`, then
  `|Δ - r²/(2(n+ℓ))| ≤ 2|r|³/(√γ n √n)`.
* `insertion_nonneg`, `insertion_le`: `0 ≤ Δ ≤ r²/(2n)` (KS (36)).
-/

open Matrix Real Set Filter Topology

namespace EllipsoidFitting.TighterWindow.KS214

variable {m : ℕ}

local notation "Ix" m => Fin m ⊕ Unit

/-- The `V`-coordinates of `p`. -/
def pV (p : (Ix m) → ℝ) : Fin m → ℝ := fun j => p (Sum.inl j)

/-- `K` extended by zero to `V ⊕ ℝ`. -/
def liftK (K : Matrix (Fin m) (Fin m) ℝ) : Matrix (Ix m) (Ix m) ℝ :=
  Matrix.fromBlocks K 0 0 0

theorem quad_liftK (K : Matrix (Fin m) (Fin m) ℝ) (u : (Ix m) → ℝ) :
    u ⬝ᵥ (liftK K *ᵥ u) = pV u ⬝ᵥ (K *ᵥ pV u) := by
  simp [liftK, dotProduct, mulVec, Fintype.sum_sum_type, Matrix.fromBlocks, pV]

theorem pV_add (p u : (Ix m) → ℝ) : pV (p + u) = pV p + pV u := rfl
theorem pV_smul (t : ℝ) (u : (Ix m) → ℝ) : pV (t • u) = t • pV u := rfl

/-- KS Definition 2.7 along every line through `c`, with `D²B(c)[v,v] = vᵀ K v`. -/
def BarrierLineData (B : (Fin m → ℝ) → ℝ) (Dc : Set (Fin m → ℝ)) (c : Fin m → ℝ)
    (K : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ∀ v : Fin m → ℝ, ∃ φ1 φ2 φ3 : ℝ → ℝ,
    IsOpen {t : ℝ | c + t • v ∈ Dc} ∧
    (∀ t, c + t • v ∈ Dc →
      HasDerivAt (fun s : ℝ => B (c + s • v)) (φ1 t) t ∧ HasDerivAt φ1 (φ2 t) t ∧
      HasDerivAt φ2 (φ3 t) t ∧ 0 ≤ φ2 t ∧ |φ3 t| ≤ 2 * (φ2 t * √(φ2 t))) ∧
    (∀ t₀ : ℝ, 0 < t₀ → Ico 0 t₀ ⊆ {t : ℝ | c + t • v ∈ Dc} → c + t₀ • v ∉ Dc →
      Tendsto (fun s : ℝ => B (c + s • v)) (𝓝[<] t₀) atTop) ∧
    φ2 0 = v ⬝ᵥ (K *ᵥ v)

theorem ridgeForm_nonneg {β lam : ℝ} (hβ : 0 < β) (hl : 0 < lam) (x : (Ix m) → ℝ) :
    0 ≤ ridgeForm β lam x := by
  rw [ridgeForm_eq_sum]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (weight_pos hβ hl k).le (sq_nonneg _)

/-- The quadratic part `½ pᵀ A p + gᵀ p + c₀`. -/
noncomputable def quadPart (A : Matrix (Ix m) (Ix m) ℝ) (g : (Ix m) → ℝ) (c₀ : ℝ)
    (p : (Ix m) → ℝ) : ℝ :=
  p ⬝ᵥ (A *ᵥ p) / 2 + g ⬝ᵥ p + c₀

/-- The leave-one-out objective `G = quadPart + γ B(pV)`. -/
noncomputable def looObj (A : Matrix (Ix m) (Ix m) ℝ) (g : (Ix m) → ℝ) (c₀ γ : ℝ)
    (B : (Fin m → ℝ) → ℝ) (p : (Ix m) → ℝ) : ℝ :=
  quadPart A g c₀ p + γ * B (pV p)

/-- The insertion cost `Δ = inf_{pV ∈ Dc} [G(p) + (r + aᵀ(p - p⋆))²/(2n)] - G(p⋆)`. -/
noncomputable def insertion (A : Matrix (Ix m) (Ix m) ℝ) (g : (Ix m) → ℝ) (c₀ γ : ℝ)
    (B : (Fin m → ℝ) → ℝ) (Dc : Set (Fin m → ℝ)) (pstar a : (Ix m) → ℝ) (r n : ℝ) : ℝ :=
  ⨅ p : {p : (Ix m) → ℝ // pV p ∈ Dc},
    looObj A g c₀ γ B p.1 + (r + a ⬝ᵥ (p.1 - pstar)) ^ 2 / (2 * n) - looObj A g c₀ γ B pstar

theorem dot_mulVec_symm {A : Matrix (Ix m) (Ix m) ℝ} (hA : A.IsSymm) (u p : (Ix m) → ℝ) :
    u ⬝ᵥ (A *ᵥ p) = p ⬝ᵥ (A *ᵥ u) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hA.eq, dotProduct_comm]

theorem quadPart_line {A : Matrix (Ix m) (Ix m) ℝ} (hA : A.IsSymm) (g : (Ix m) → ℝ) (c₀ : ℝ)
    (p u : (Ix m) → ℝ) (t : ℝ) :
    quadPart A g c₀ (p + t • u) = quadPart A g c₀ p + t * ((A *ᵥ p) ⬝ᵥ u + g ⬝ᵥ u) +
      t ^ 2 / 2 * (u ⬝ᵥ (A *ᵥ u)) := by
  have hsym : p ⬝ᵥ (A *ᵥ u) = u ⬝ᵥ (A *ᵥ p) := dot_mulVec_symm hA p u
  unfold quadPart
  simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm (A *ᵥ p) u]
  simp only [hsym]
  ring

section Main

variable {A : Matrix (Ix m) (Ix m) ℝ} {g : (Ix m) → ℝ} {c₀ γ β lam : ℝ}
  {B : (Fin m → ℝ) → ℝ} {Dc : Set (Fin m → ℝ)} {K : Matrix (Fin m) (Fin m) ℝ}
  {pstar : (Ix m) → ℝ}

/-- First-order optimality along a line and the Bregman identity: for feasible `p⋆ + u`,
`G(p⋆+u) - G(p⋆) = ½uᵀAu + γ (φ 1 - φ 0 - φ1 0)`, `φ(t) = B(p⋆_V + t u_V)`. -/
theorem bregman_identity (hA : A.IsSymm) (_hγ : 0 ≤ γ)
    (hmin : ∀ p, pV p ∈ Dc → looObj A g c₀ γ B pstar ≤ looObj A g c₀ γ B p)
    (u : (Ix m) → ℝ) {φ1 : ℝ → ℝ} (hopen : IsOpen {t : ℝ | pV pstar + t • pV u ∈ Dc})
    (h0 : pV pstar ∈ Dc)
    (hd1 : HasDerivAt (fun s : ℝ => B (pV pstar + s • pV u)) (φ1 0) 0) :
    (A *ᵥ pstar) ⬝ᵥ u + g ⬝ᵥ u + γ * φ1 0 = 0 := by
  let ψ : ℝ → ℝ := fun t => quadPart A g c₀ pstar + t * ((A *ᵥ pstar) ⬝ᵥ u + g ⬝ᵥ u) +
    t ^ 2 / 2 * (u ⬝ᵥ (A *ᵥ u)) + γ * B (pV pstar + t • pV u)
  have hψ : ∀ t, pV pstar + t • pV u ∈ Dc → ψ t = looObj A g c₀ γ B (pstar + t • u) := by
    intro t _
    simp only [ψ, looObj, quadPart_line hA, pV_add, pV_smul]
  have hloc : IsLocalMin ψ 0 := by
    have hmem : {t : ℝ | pV pstar + t • pV u ∈ Dc} ∈ 𝓝 (0 : ℝ) :=
      hopen.mem_nhds (by simpa using h0)
    filter_upwards [hmem] with t ht
    have h0' : pV pstar + (0 : ℝ) • pV u ∈ Dc := by simpa using h0
    rw [hψ 0 h0', hψ t ht]
    simp only [zero_smul, add_zero]
    exact hmin _ (by rw [pV_add, pV_smul]; exact ht)
  have hder : HasDerivAt ψ ((A *ᵥ pstar) ⬝ᵥ u + g ⬝ᵥ u + γ * φ1 0) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t * ((A *ᵥ pstar) ⬝ᵥ u + g ⬝ᵥ u))
        ((A *ᵥ pstar) ⬝ᵥ u + g ⬝ᵥ u) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const ((A *ᵥ pstar) ⬝ᵥ u + g ⬝ᵥ u)
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2 / 2 * (u ⬝ᵥ (A *ᵥ u))) 0 0 := by
      have := ((hasDerivAt_pow 2 (0 : ℝ)).div_const 2).mul_const (u ⬝ᵥ (A *ᵥ u))
      simpa using this
    have := (((h1.const_add (quadPart A g c₀ pstar)).add h2).add (hd1.const_mul γ))
    exact this.congr_deriv (by ring)
  exact hloc.hasDerivAt_eq_zero hder

/-- **KS (40)–(41)** along the segment: if `p⋆` and `p⋆ + u` are feasible,
`G(p⋆+u) - G(p⋆) = ½uᵀAu + γ (φ 1 - φ 0 - φ1 0)`. -/
theorem looObj_sub_eq (hA : A.IsSymm) (hγ : 0 ≤ γ)
    (hmin : ∀ p, pV p ∈ Dc → looObj A g c₀ γ B pstar ≤ looObj A g c₀ γ B p)
    (u : (Ix m) → ℝ) {φ1 : ℝ → ℝ} (hopen : IsOpen {t : ℝ | pV pstar + t • pV u ∈ Dc})
    (h0 : pV pstar ∈ Dc)
    (hd1 : HasDerivAt (fun s : ℝ => B (pV pstar + s • pV u)) (φ1 0) 0) :
    looObj A g c₀ γ B (pstar + u) - looObj A g c₀ γ B pstar =
      u ⬝ᵥ (A *ᵥ u) / 2 + γ * (B (pV pstar + pV u) - B (pV pstar) - φ1 0) := by
  have hfo := bregman_identity hA hγ hmin u hopen h0 hd1
  have e := quadPart_line hA g c₀ pstar u 1
  simp only [one_smul, one_mul, one_pow] at e
  unfold looObj
  rw [e, pV_add]
  linarith

/-- Cauchy–Schwarz for the inverse form: `(aᵀu)² ≤ (uᵀHu)(aᵀH⁻¹a)`. -/
theorem sq_dot_le {H : Matrix (Ix m) (Ix m) ℝ} (hβ : 0 < β) (hl : 0 < lam) (hHs : H.IsSymm)
    (hH : ∀ x, ridgeForm β lam x ≤ x ⬝ᵥ (H *ᵥ x)) (a u : (Ix m) → ℝ) :
    (a ⬝ᵥ u) ^ 2 ≤ (u ⬝ᵥ (H *ᵥ u)) * (a ⬝ᵥ (H⁻¹ *ᵥ a)) := by
  have hHH := mul_inv_eq_one hβ hl hH
  set w := H⁻¹ *ᵥ a
  have hHw : H *ᵥ w = a := by rw [mulVec_mulVec, hHH, one_mulVec]
  have hpsd : ∀ x, 0 ≤ x ⬝ᵥ (H *ᵥ x) := fun x => (ridgeForm_nonneg hβ hl x).trans (hH x)
  have hw : w ⬝ᵥ (H *ᵥ w) = a ⬝ᵥ w := by rw [hHw, dotProduct_comm]
  have hwu : w ⬝ᵥ (H *ᵥ u) = a ⬝ᵥ u := by
    rw [dot_mulVec_symm hHs w u, hHw, dotProduct_comm]
  have := sq_le_mul_of_quadratic_nonneg (A := a ⬝ᵥ w) (B := a ⬝ᵥ u) (C := u ⬝ᵥ (H *ᵥ u))
    (by rw [← hw]; exact hpsd w) (hpsd u) fun t => by
      have h := hpsd (w + t • u)
      simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, smul_dotProduct,
        dotProduct_smul, smul_eq_mul] at h
      rw [dot_mulVec_symm hHs u w, hwu, hw] at h
      nlinarith
  linarith [mul_comm (u ⬝ᵥ (H *ᵥ u)) (a ⬝ᵥ w)]

/-- **KS (42), lower bound.** -/
theorem quad_ge {H : Matrix (Ix m) (Ix m) ℝ} (hβ : 0 < β) (hl : 0 < lam) (hHs : H.IsSymm)
    (hH : ∀ x, ridgeForm β lam x ≤ x ⬝ᵥ (H *ᵥ x)) {n r : ℝ} (hn : 0 < n)
    (a u : (Ix m) → ℝ) :
    r ^ 2 / (2 * (n + a ⬝ᵥ (H⁻¹ *ᵥ a))) ≤ u ⬝ᵥ (H *ᵥ u) / 2 + (r + a ⬝ᵥ u) ^ 2 / (2 * n) := by
  have hpsd : 0 ≤ u ⬝ᵥ (H *ᵥ u) := (ridgeForm_nonneg hβ hl u).trans (hH u)
  exact quad_scalar_lower hn (inv_quad_nonneg hβ hl hHs hH a) hpsd (sq_dot_le hβ hl hHs hH a u)

/-- **KS (42), attainment** at `û = -(r/(n+ℓ)) H⁻¹ a`, and `ûᵀHû = ℓ r²/(n+ℓ)²`. -/
theorem quad_hat {H : Matrix (Ix m) (Ix m) ℝ} (hβ : 0 < β) (hl : 0 < lam) (hHs : H.IsSymm)
    (hH : ∀ x, ridgeForm β lam x ≤ x ⬝ᵥ (H *ᵥ x)) {n r : ℝ} (hn : 0 < n) (a : (Ix m) → ℝ) :
    let ℓ := a ⬝ᵥ (H⁻¹ *ᵥ a)
    let uh := (-(r / (n + ℓ))) • (H⁻¹ *ᵥ a)
    uh ⬝ᵥ (H *ᵥ uh) = ℓ * r ^ 2 / (n + ℓ) ^ 2 ∧
      uh ⬝ᵥ (H *ᵥ uh) / 2 + (r + a ⬝ᵥ uh) ^ 2 / (2 * n) = r ^ 2 / (2 * (n + ℓ)) := by
  intro ℓ uh
  have hHH := mul_inv_eq_one hβ hl hH
  have hℓ : 0 ≤ ℓ := inv_quad_nonneg hβ hl hHs hH a
  have hnl : 0 < n + ℓ := by linarith
  have hHw : H *ᵥ (H⁻¹ *ᵥ a) = a := by rw [mulVec_mulVec, hHH, one_mulVec]
  have hq : uh ⬝ᵥ (H *ᵥ uh) = ℓ * r ^ 2 / (n + ℓ) ^ 2 := by
    simp only [uh, mulVec_smul, hHw, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm (H⁻¹ *ᵥ a) a]
    change (-(r / (n + ℓ))) * ((-(r / (n + ℓ))) * ℓ) = _
    field_simp
  refine ⟨hq, ?_⟩
  have ha : a ⬝ᵥ uh = -(r / (n + ℓ)) * ℓ := by
    simp only [uh, dotProduct_smul, smul_eq_mul]
    rfl
  rw [hq, ha]
  field_simp
  ring

/-- The `V`-part of the Hessian is dominated: `γ u_Vᵀ K u_V ≤ uᵀ H u` for `H = A + γ K̃`,
`A ⪰ ridge ⪰ 0`. -/
theorem barrier_part_le (hAr : ∀ x, ridgeForm β lam x ≤ x ⬝ᵥ (A *ᵥ x)) (hβ : 0 < β)
    (hl : 0 < lam) (u : (Ix m) → ℝ) :
    γ * (pV u ⬝ᵥ (K *ᵥ pV u)) ≤ u ⬝ᵥ ((A + γ • liftK K) *ᵥ u) := by
  rw [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul, quad_liftK]
  have := (ridgeForm_nonneg hβ hl u).trans (hAr u)
  linarith

/-- The Hessian `H = A + γ K̃` inherits the ridge lower bound (63). -/
theorem hess_lower (hAr : ∀ x, ridgeForm β lam x ≤ x ⬝ᵥ (A *ᵥ x)) (hγ : 0 ≤ γ)
    (hK : ∀ v, 0 ≤ v ⬝ᵥ (K *ᵥ v)) (x : (Ix m) → ℝ) :
    ridgeForm β lam x ≤ x ⬝ᵥ ((A + γ • liftK K) *ᵥ x) := by
  rw [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul, quad_liftK]
  have := hAr x
  have := mul_nonneg hγ (hK (pV x))
  linarith

theorem hess_isSymm (hA : A.IsSymm) (hKs : K.IsSymm) : (A + γ • liftK K).IsSymm := by
  unfold Matrix.IsSymm
  rw [transpose_add, transpose_smul, hA.eq]
  congr 2
  unfold liftK
  rw [Matrix.fromBlocks_transpose, hKs.eq]
  simp only [Matrix.transpose_zero]

/-- **KS (36)** for `insertion`: `0 ≤ Δ`. -/
theorem insertion_nonneg (hmin : ∀ p, pV p ∈ Dc → looObj A g c₀ γ B pstar ≤ looObj A g c₀ γ B p)
    (hfeas : pV pstar ∈ Dc) {a : (Ix m) → ℝ} {r n : ℝ} (hn : 0 < n) :
    0 ≤ insertion A g c₀ γ B Dc pstar a r n := by
  have : Nonempty {p : (Ix m) → ℝ // pV p ∈ Dc} := ⟨⟨pstar, hfeas⟩⟩
  refine le_ciInf fun p => ?_
  have := hmin p.1 p.2
  have : 0 ≤ (r + a ⬝ᵥ (p.1 - pstar)) ^ 2 / (2 * n) := by positivity
  linarith

theorem insertion_bddBelow (hmin : ∀ p, pV p ∈ Dc → looObj A g c₀ γ B pstar ≤ looObj A g c₀ γ B p)
    {a : (Ix m) → ℝ} {r n : ℝ} (hn : 0 < n) :
    BddBelow (Set.range fun p : {p : (Ix m) → ℝ // pV p ∈ Dc} =>
      looObj A g c₀ γ B p.1 + (r + a ⬝ᵥ (p.1 - pstar)) ^ 2 / (2 * n) -
        looObj A g c₀ γ B pstar) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨p, rfl⟩
  have := hmin p.1 p.2
  have : 0 ≤ (r + a ⬝ᵥ (p.1 - pstar)) ^ 2 / (2 * n) := by positivity
  simp only
  linarith

/-- **KS (36)** for `insertion`: `Δ ≤ r²/(2n)` (test at `p⋆`). -/
theorem insertion_le (hmin : ∀ p, pV p ∈ Dc → looObj A g c₀ γ B pstar ≤ looObj A g c₀ γ B p)
    (hfeas : pV pstar ∈ Dc) {a : (Ix m) → ℝ} {r n : ℝ} (hn : 0 < n) :
    insertion A g c₀ γ B Dc pstar a r n ≤ r ^ 2 / (2 * n) := by
  have := ciInf_le (insertion_bddBelow hmin (a := a) (r := r) hn) ⟨pstar, hfeas⟩
  simp only [sub_self, dotProduct_zero, add_zero] at this
  unfold insertion
  linarith

/-- **KS (39), pointwise: the hypothesis `hloc`.** For the leave-one-out objective with
minimizer `p⋆`, Hessian `H = A + γ K̃` (`K = D²B(p⋆_V)`) and `ℓ = aᵀH⁻¹a`: if `nγ ≥ 64` and
`r⁴ ≤ nγ`, then `|Δ - r²/(2(n+ℓ))| ≤ 2|r|³/(√γ n √n)`. -/
theorem insertion_quadratic_approx (hA : A.IsSymm) (hKs : K.IsSymm)
    (hK : ∀ v, 0 ≤ v ⬝ᵥ (K *ᵥ v))
    (hAr : ∀ x, ridgeForm β lam x ≤ x ⬝ᵥ (A *ᵥ x)) (hβ : 0 < β) (hl : 0 < lam)
    (hDc : Convex ℝ Dc) (hfeas : pV pstar ∈ Dc)
    (hmin : ∀ p, pV p ∈ Dc → looObj A g c₀ γ B pstar ≤ looObj A g c₀ γ B p)
    (hB : BarrierLineData B Dc (pV pstar) K) {n : ℝ} (hn : 0 < n)
    (hγ : 0 < γ) (hnγ : 64 ≤ n * γ) (a : (Ix m) → ℝ) {r : ℝ} (hr : r ^ 4 ≤ n * γ) :
    |insertion A g c₀ γ B Dc pstar a r n -
        r ^ 2 / (2 * (n + a ⬝ᵥ ((A + γ • liftK K)⁻¹ *ᵥ a)))| ≤
      2 * |r| ^ 3 / (√γ * n * √n) := by
  set H := A + γ • liftK K with hHdef
  have hHs : H.IsSymm := hess_isSymm hA hKs
  have hH : ∀ x, ridgeForm β lam x ≤ x ⬝ᵥ (H *ᵥ x) := hess_lower hAr hγ.le hK
  set ℓ := a ⬝ᵥ (H⁻¹ *ᵥ a) with hℓdef
  set q := r ^ 2 / (2 * (n + ℓ)) with hqdef
  set E := 2 * |r| ^ 3 / (√γ * n * √n) with hE
  have hℓ0 : 0 ≤ ℓ := inv_quad_nonneg hβ hl hHs hH a
  have hq1 : q ≤ r ^ 2 / (2 * n) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
  have hE0 : 0 ≤ E := by positivity
  -- common facts along a feasible segment
  have hseg : ∀ u : (Ix m) → ℝ, pV (pstar + u) ∈ Dc →
      ∀ t ∈ Icc (0 : ℝ) 1, pV pstar + t • pV u ∈ Dc := by
    intro u hu t ht
    have := hDc hfeas hu (by linarith [ht.2] : (0 : ℝ) ≤ 1 - t) ht.1 (by ring)
    convert this using 1
    rw [pV_add]; funext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  -- value of the inserted objective at `p⋆ + u`, via (40)
  have hval : ∀ u : (Ix m) → ℝ, pV (pstar + u) ∈ Dc → ∀ φ1 : ℝ → ℝ,
      IsOpen {t : ℝ | pV pstar + t • pV u ∈ Dc} →
      HasDerivAt (fun s : ℝ => B (pV pstar + s • pV u)) (φ1 0) 0 →
      looObj A g c₀ γ B (pstar + u) + (r + a ⬝ᵥ u) ^ 2 / (2 * n) -
          looObj A g c₀ γ B pstar =
        (u ⬝ᵥ (H *ᵥ u) / 2 + (r + a ⬝ᵥ u) ^ 2 / (2 * n)) +
          γ * (B (pV pstar + pV u) - B (pV pstar) - φ1 0 - pV u ⬝ᵥ (K *ᵥ pV u) / 2) := by
    intro u _ φ1 hopen hd1
    have e := looObj_sub_eq hA hγ.le hmin u hopen hfeas hd1
    have hHu : u ⬝ᵥ (H *ᵥ u) = u ⬝ᵥ (A *ᵥ u) + γ * (pV u ⬝ᵥ (K *ᵥ pV u)) := by
      rw [hHdef, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul,
        quad_liftK]
    linear_combination e + (-1 / 2 : ℝ) * hHu
  rw [abs_le]
  constructor
  · -- lower bound: every feasible competitor has value `≥ q - E`
    have hlow : q - E ≤ insertion A g c₀ γ B Dc pstar a r n := by
      have : Nonempty {p : (Ix m) → ℝ // pV p ∈ Dc} := ⟨⟨pstar, hfeas⟩⟩
      refine le_ciInf fun p => ?_
      set u := p.1 - pstar with hu
      have hpu : p.1 = pstar + u := by rw [hu]; abel
      have hpV : pV (pstar + u) ∈ Dc := hpu ▸ p.2
      by_cases hbig : r ^ 2 / (2 * n) < looObj A g c₀ γ B p.1 +
          (r + a ⬝ᵥ (p.1 - pstar)) ^ 2 / (2 * n) - looObj A g c₀ γ B pstar
      · linarith
      push Not at hbig
      obtain ⟨φ1, φ2, φ3, hopen, hder, _, hφ20⟩ := hB (pV u)
      have hd := fun t (ht : t ∈ Icc (0 : ℝ) 1) => hder t (hseg u hpV t ht)
      have hd0 := (hd 0 (left_mem_Icc.mpr zero_le_one)).1
      have hv := hval u hpV φ1 hopen hd0
      rw [hpu, add_sub_cancel_left] at hbig
      -- the Bregman input `γ D_B ≤ r²/(2n)`
      have hbreg : γ * (B (pV pstar + (1:ℝ) • pV u) - B (pV pstar + (0:ℝ) • pV u) - φ1 0) ≤
          r ^ 2 / (2 * n) := by
        have e := looObj_sub_eq hA hγ.le hmin u hopen hfeas hd0
        have hAu : 0 ≤ u ⬝ᵥ (A *ᵥ u) := (ridgeForm_nonneg hβ hl u).trans (hAr u)
        have hsq : 0 ≤ (r + a ⬝ᵥ u) ^ 2 / (2 * n) := by positivity
        simp only [one_smul, zero_smul, add_zero]
        linarith
      obtain ⟨_, hR⟩ := lemma_4_2_loo (φ := fun s : ℝ => B (pV pstar + s • pV u)) (φ1 := φ1)
        (φ2 := φ2) (φ3 := φ3) hn hγ hnγ hr (fun t ht => (hd t ht).1) (fun t ht => (hd t ht).2.1)
        (fun t ht => (hd t ht).2.2.1) (fun t ht => (hd t ht).2.2.2.1)
        (fun t ht => (hd t ht).2.2.2.2) hbreg
      simp only [one_smul, zero_smul, add_zero] at hR
      rw [hφ20] at hR
      have hQ := quad_ge (r := r) hβ hl hHs hH hn a u
      rw [hpu, hv]
      have hRabs := neg_abs_le (B (pV pstar + pV u) - B (pV pstar) - φ1 0 -
        pV u ⬝ᵥ (K *ᵥ pV u) / 2)
      have : -E ≤ γ * (B (pV pstar + pV u) - B (pV pstar) - φ1 0 - pV u ⬝ᵥ (K *ᵥ pV u) / 2) := by
        have := mul_le_mul_of_nonneg_left hRabs hγ.le
        rw [hE]; nlinarith
      linarith
    linarith
  · -- upper bound: the competitor `û`
    obtain ⟨hqH, hQh⟩ := quad_hat (r := r) hβ hl hHs hH hn a
    set uh := (-(r / (n + ℓ))) • (H⁻¹ *ᵥ a) with huh
    obtain ⟨φ1, φ2, φ3, hopen, hder, hblow, hφ20⟩ := hB (pV uh)
    have hS0 : pV pstar + (0 : ℝ) • pV uh ∈ Dc := by simpa using hfeas
    have hquad : γ * φ2 0 ≤ r ^ 2 / (4 * n) := by
      rw [hφ20]
      have h1 := barrier_part_le (γ := γ) (K := K) hAr hβ hl uh
      rw [← hHdef] at h1
      rw [hqH] at h1
      have h2 : ℓ * r ^ 2 / (n + ℓ) ^ 2 ≤ r ^ 2 / (4 * n) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : 4 * n * ℓ ≤ (n + ℓ) ^ 2 := by nlinarith [sq_nonneg (n - ℓ)]
        nlinarith [sq_nonneg r]
      linarith
    obtain ⟨hfeas01, _, hR⟩ := lemma_4_2_hat (φ := fun s : ℝ => B (pV pstar + s • pV uh))
      (φ1 := φ1) (φ2 := φ2) (φ3 := φ3) (S := {t : ℝ | pV pstar + t • pV uh ∈ Dc}) hn hγ hnγ hr
      hopen hS0 (fun t ht => (hder t ht).1) (fun t ht => (hder t ht).2.1)
      (fun t ht => (hder t ht).2.2.1) (fun t ht => (hder t ht).2.2.2.1)
      (fun t ht => (hder t ht).2.2.2.2) hblow hquad
    have h1mem : pV (pstar + uh) ∈ Dc := by
      have := hfeas01 (right_mem_Icc.mpr zero_le_one)
      simp only [Set.mem_ofPred_eq, one_smul] at this
      rw [pV_add]; exact this
    have hd0 := (hder 0 hS0).1
    have hv := hval uh h1mem φ1 hopen hd0
    simp only [one_smul, zero_smul, add_zero] at hR
    rw [hφ20] at hR
    have hle := ciInf_le (insertion_bddBelow hmin (a := a) (r := r) hn) ⟨pstar + uh, h1mem⟩
    simp only [add_sub_cancel_left] at hle
    rw [hv, hQh] at hle
    have hRabs := le_abs_self (B (pV pstar + pV uh) - B (pV pstar) - φ1 0 -
      pV uh ⬝ᵥ (K *ᵥ pV uh) / 2)
    have : γ * (B (pV pstar + pV uh) - B (pV pstar) - φ1 0 - pV uh ⬝ᵥ (K *ᵥ pV uh) / 2) ≤ E := by
      have := mul_le_mul_of_nonneg_left hRabs hγ.le
      rw [hE]; linarith
    unfold insertion
    linarith

end Main

end EllipsoidFitting.TighterWindow.KS214
