import tighter.quadratic_form_matrix

/-!
# KS Lemma 4.1: inverse-Hessian block bounds (worker A05)

Koehler–Sohn (arXiv:2608.27372), Lemma 4.1, eqs. (63)–(64). Coordinates: `V ≅ Fin m → ℝ`
(an orthonormal basis of the direction space) and the intercept coordinate `Unit`, so
`V ⊕ ℝ ≅ Fin m ⊕ Unit → ℝ`.

* `hessian_lower_of_decomp` ((63)): if `H = H_ls + 2β·diag(λ, …, λ, 1) + γ·K` with `H_ls ⪰ 0`
  and `K ⪰ 0`, then `x ⬝ H x ≥ 2β(λ‖x_V‖² + x_b²)`.
* From the lower bound alone (any symmetric `H`):
  - `inv_quad_le` : `x ⬝ H⁻¹ x ≤ (∑ x_j²/λ + x_b²)/(2β)` (`(H)⁻¹ ⪯ (2β)⁻¹ diag(λ⁻¹, 1)`);
  - `blockQ_quad_le` / `blockQ_quad_nonneg` : `0 ≤ u ⬝ Q u ≤ ‖u‖²/(2βλ)`;
  - `blockC_nonneg`, `blockC_le` : `0 ≤ c ≤ 1/(2β)`;
  - `sum_blockV_sq_le` : `∑ vⱼ² ≤ 1/(4β²λ)`;
  - `sum_blockQ_sq_le` : `∑ⱼ∑ₖ Qⱼₖ² ≤ m/(2βλ)²`.
-/

open Matrix

namespace EllipsoidFitting.TighterWindow.KS214

variable {m : ℕ}

local notation "Ix" m => Fin m ⊕ Unit

/-- `V`-part squared norm plus intercept: the weight form `2β(λ‖x_V‖² + x_b²)`. -/
noncomputable def ridgeForm (β lam : ℝ) (x : (Ix m) → ℝ) : ℝ :=
  2 * β * (lam * ∑ j, x (Sum.inl j) ^ 2 + x (Sum.inr ()) ^ 2)

/-- The diagonal weights `w = 2β(λ, …, λ, 1)`. -/
noncomputable def weight (β lam : ℝ) : (Ix m) → ℝ
  | Sum.inl _ => 2 * β * lam
  | Sum.inr _ => 2 * β

theorem ridgeForm_eq_sum (β lam : ℝ) (x : (Ix m) → ℝ) :
    ridgeForm β lam x = ∑ k, weight β lam k * x k ^ 2 := by
  rw [ridgeForm, Fintype.sum_sum_type]
  simp only [weight, Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => by ring

theorem weight_pos {β lam : ℝ} (hβ : 0 < β) (hl : 0 < lam) (k : Ix m) : 0 < weight β lam k := by
  cases k <;> simp only [weight] <;> positivity

/-- **(63)** from the decomposition of the Hessian. -/
theorem hessian_lower_of_decomp {H Hls K : Matrix (Ix m) (Ix m) ℝ} {β lam γ : ℝ} (_hγ : 0 ≤ γ)
    (hdec : H = Hls + Matrix.diagonal (weight β lam) + γ • K)
    (hls : ∀ x, 0 ≤ x ⬝ᵥ (Hls *ᵥ x)) (_hK : ∀ x, 0 ≤ x ⬝ᵥ (K *ᵥ x)) (x : (Ix m) → ℝ) :
    ridgeForm β lam x + γ * (x ⬝ᵥ (K *ᵥ x)) ≤ x ⬝ᵥ (H *ᵥ x) := by
  have hs : x ⬝ᵥ ((γ • K) *ᵥ x) = γ * (x ⬝ᵥ (K *ᵥ x)) := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [hdec, add_mulVec, add_mulVec, dotProduct_add, dotProduct_add, hs, ridgeForm_eq_sum]
  have hd : x ⬝ᵥ (Matrix.diagonal (weight β lam) *ᵥ x) = ∑ k, weight β lam k * x k ^ 2 := by
    simp only [mulVec_diagonal, dotProduct]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hd]
  linarith [hls x]

section Inverse

variable {H : Matrix (Ix m) (Ix m) ℝ} {β lam : ℝ}

theorem det_ne_zero_of_lower (hβ : 0 < β) (hl : 0 < lam)
    (hH : ∀ x, ridgeForm β lam x ≤ x ⬝ᵥ (H *ᵥ x)) : H.det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv0, hv⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr hdet
  have h := hH v
  rw [hv, dotProduct_zero, ridgeForm_eq_sum] at h
  apply hv0
  funext k
  have hterm : ∀ k, 0 ≤ weight β lam k * v k ^ 2 := fun k =>
    mul_nonneg (weight_pos hβ hl k).le (sq_nonneg _)
  have hsum0 : ∑ k, weight β lam k * v k ^ 2 = 0 :=
    le_antisymm h (Finset.sum_nonneg fun k _ => hterm k)
  have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hterm k).mp hsum0 k (Finset.mem_univ _)
  have hw := (weight_pos hβ hl k).ne'
  simpa [hw] using this

theorem mul_inv_eq_one (hβ : 0 < β) (hl : 0 < lam)
    (hH : ∀ x, ridgeForm β lam x ≤ x ⬝ᵥ (H *ᵥ x)) : H * H⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (det_ne_zero_of_lower hβ hl hH))

theorem inv_isSymm (hHs : H.IsSymm) : (H⁻¹).IsSymm := by
  unfold Matrix.IsSymm
  rw [Matrix.transpose_nonsing_inv, hHs.eq]

/-- `x ⬝ H⁻¹ x = y ⬝ H y` with `y = H⁻¹ x`. -/
theorem inv_quad_eq (hβ : 0 < β) (hl : 0 < lam) (_hHs : H.IsSymm)
    (hH : ∀ x, ridgeForm β lam x ≤ x ⬝ᵥ (H *ᵥ x)) (x : (Ix m) → ℝ) :
    x ⬝ᵥ (H⁻¹ *ᵥ x) = (H⁻¹ *ᵥ x) ⬝ᵥ (H *ᵥ (H⁻¹ *ᵥ x)) := by
  rw [mulVec_mulVec, mul_inv_eq_one hβ hl hH, one_mulVec, dotProduct_comm]

theorem inv_quad_nonneg (hβ : 0 < β) (hl : 0 < lam) (hHs : H.IsSymm)
    (hH : ∀ x, ridgeForm β lam x ≤ x ⬝ᵥ (H *ᵥ x)) (x : (Ix m) → ℝ) :
    0 ≤ x ⬝ᵥ (H⁻¹ *ᵥ x) := by
  rw [inv_quad_eq hβ hl hHs hH]
  refine le_trans ?_ (hH _)
  rw [ridgeForm_eq_sum]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (weight_pos hβ hl k).le (sq_nonneg _)

/-- `H⁻¹ ⪯ diag(w)⁻¹`: `x ⬝ H⁻¹ x ≤ ∑ x_k²/w_k`. -/
theorem inv_quad_le_weighted (hβ : 0 < β) (hl : 0 < lam) (_hHs : H.IsSymm)
    (hH : ∀ x, ridgeForm β lam x ≤ x ⬝ᵥ (H *ᵥ x)) (x : (Ix m) → ℝ) :
    x ⬝ᵥ (H⁻¹ *ᵥ x) ≤ ∑ k, x k ^ 2 / weight β lam k := by
  set y := H⁻¹ *ᵥ x with hy
  have hHy : H *ᵥ y = x := by rw [hy, mulVec_mulVec, mul_inv_eq_one hβ hl hH, one_mulVec]
  have h1 : x ⬝ᵥ y = y ⬝ᵥ (H *ᵥ y) := by rw [hHy, dotProduct_comm]
  have h2 := hH y
  rw [ridgeForm_eq_sum] at h2
  have h3 : 2 * (x ⬝ᵥ y) - ∑ k, weight β lam k * y k ^ 2 ≤ ∑ k, x k ^ 2 / weight β lam k := by
    rw [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    have hw := weight_pos hβ hl k
    rw [le_div_iff₀ hw]
    nlinarith [sq_nonneg (x k - weight β lam k * y k)]
  linarith

/-- `x ⬝ H⁻¹ x ≤ (∑ x_j²/λ + x_b²)/(2β)`. -/
theorem inv_quad_le (hβ : 0 < β) (hl : 0 < lam) (hHs : H.IsSymm)
    (hH : ∀ x, ridgeForm β lam x ≤ x ⬝ᵥ (H *ᵥ x)) (x : (Ix m) → ℝ) :
    x ⬝ᵥ (H⁻¹ *ᵥ x) ≤ (∑ j, x (Sum.inl j) ^ 2 / lam + x (Sum.inr ()) ^ 2) / (2 * β) := by
  refine (inv_quad_le_weighted hβ hl hHs hH x).trans (le_of_eq ?_)
  rw [Fintype.sum_sum_type]
  simp only [weight, Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit]
  rw [add_div, Finset.sum_div]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    field_simp

end Inverse

/-! ## Blocks of the inverse -/

/-- The `V ⊕ V` block `Q` of a matrix on `V ⊕ ℝ`. -/
def blockQ (P : Matrix (Ix m) (Ix m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  fun j k => P (Sum.inl j) (Sum.inl k)
/-- The `V ⊕ ℝ` column `v`. -/
def blockV (P : Matrix (Ix m) (Ix m) ℝ) : Fin m → ℝ := fun j => P (Sum.inl j) (Sum.inr ())
/-- The `ℝ ⊕ ℝ` corner `c`. -/
def blockC (P : Matrix (Ix m) (Ix m) ℝ) : ℝ := P (Sum.inr ()) (Sum.inr ())

/-- Quadratic form of a symmetric `P` at `(u, t)`. -/
theorem quad_sumElim {P : Matrix (Ix m) (Ix m) ℝ} (hP : P.IsSymm) (u : Fin m → ℝ) (t : ℝ) :
    (Sum.elim u (fun _ => t)) ⬝ᵥ (P *ᵥ Sum.elim u (fun _ => t)) =
      u ⬝ᵥ (blockQ P *ᵥ u) + 2 * t * (u ⬝ᵥ blockV P) + t ^ 2 * blockC P := by
  have hsym : ∀ j, P (Sum.inr ()) (Sum.inl j) = P (Sum.inl j) (Sum.inr ()) := fun j => by
    have := congrFun (congrFun hP.eq (Sum.inl j)) (Sum.inr ())
    simpa [Matrix.transpose_apply] using this
  simp only [dotProduct, mulVec, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Finset.univ_unique, Finset.sum_singleton, blockQ, blockV, blockC, hsym]
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  have hd : (default : Unit) = () := rfl
  simp only [hd]
  have e2 : ∑ i, 2 * t * (u i * P (Sum.inl i) (Sum.inr ())) =
      ∑ x, u x * (P (Sum.inl x) (Sum.inr ()) * t) + ∑ i, t * (P (Sum.inl i) (Sum.inr ()) * u i) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [e2]
  ring

variable {H : Matrix (Ix m) (Ix m) ℝ} {β lam : ℝ}

theorem blockQ_quad_nonneg (hβ : 0 < β) (hl : 0 < lam) (hHs : H.IsSymm)
    (hH : ∀ x, ridgeForm β lam x ≤ x ⬝ᵥ (H *ᵥ x)) (u : Fin m → ℝ) :
    0 ≤ u ⬝ᵥ (blockQ H⁻¹ *ᵥ u) := by
  have := inv_quad_nonneg hβ hl hHs hH (Sum.elim u (fun _ => 0))
  rw [quad_sumElim (inv_isSymm hHs)] at this
  simpa using this

theorem blockQ_quad_le (hβ : 0 < β) (hl : 0 < lam) (hHs : H.IsSymm)
    (hH : ∀ x, ridgeForm β lam x ≤ x ⬝ᵥ (H *ᵥ x)) (u : Fin m → ℝ) :
    u ⬝ᵥ (blockQ H⁻¹ *ᵥ u) ≤ (∑ j, u j ^ 2) / (2 * β * lam) := by
  have := inv_quad_le hβ hl hHs hH (Sum.elim u (fun _ => 0))
  rw [quad_sumElim (inv_isSymm hHs)] at this
  simp only [Sum.elim_inl, Sum.elim_inr, mul_zero, zero_mul, add_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
  refine this.trans (le_of_eq ?_)
  rw [← Finset.sum_div, div_div]
  ring

theorem blockC_nonneg (hβ : 0 < β) (hl : 0 < lam) (hHs : H.IsSymm)
    (hH : ∀ x, ridgeForm β lam x ≤ x ⬝ᵥ (H *ᵥ x)) : 0 ≤ blockC H⁻¹ := by
  have := inv_quad_nonneg hβ hl hHs hH (Sum.elim 0 (fun _ => 1))
  rw [quad_sumElim (inv_isSymm hHs)] at this
  simpa using this

theorem blockC_le (hβ : 0 < β) (hl : 0 < lam) (hHs : H.IsSymm)
    (hH : ∀ x, ridgeForm β lam x ≤ x ⬝ᵥ (H *ᵥ x)) : blockC H⁻¹ ≤ 1 / (2 * β) := by
  have := inv_quad_le hβ hl hHs hH (Sum.elim 0 (fun _ => 1))
  rw [quad_sumElim (inv_isSymm hHs)] at this
  simpa using this

/-- Discriminant: `∀ t, 0 ≤ A + 2tB + t²C` implies `B² ≤ A C`. -/
theorem sq_le_mul_of_quadratic_nonneg {A B C : ℝ} (_hA : 0 ≤ A) (hC : 0 ≤ C)
    (h : ∀ t : ℝ, 0 ≤ A + 2 * t * B + t ^ 2 * C) : B ^ 2 ≤ A * C := by
  rcases hC.eq_or_lt with hC0 | hC0
  · subst hC0
    by_contra hB
    have hB0 : B ≠ 0 := by rintro rfl; simp at hB
    have := h (-(A + 1) / (2 * B))
    have e : A + 2 * (-(A + 1) / (2 * B)) * B + (-(A + 1) / (2 * B)) ^ 2 * 0 = -1 := by
      field_simp; ring
    linarith
  · have := h (-B / C)
    have e : A + 2 * (-B / C) * B + (-B / C) ^ 2 * C = A - B ^ 2 / C := by
      field_simp; ring
    rw [e, sub_nonneg, div_le_iff₀ hC0] at this
    linarith

/-- `∑ vⱼ² ≤ 1/(4β²λ)`. -/
theorem sum_blockV_sq_le (hβ : 0 < β) (hl : 0 < lam) (hHs : H.IsSymm)
    (hH : ∀ x, ridgeForm β lam x ≤ x ⬝ᵥ (H *ᵥ x)) :
    ∑ j, blockV H⁻¹ j ^ 2 ≤ 1 / (4 * β ^ 2 * lam) := by
  set v := blockV H⁻¹
  set s := ∑ j, v j ^ 2 with hs
  have hdisc : (v ⬝ᵥ v) ^ 2 ≤ (v ⬝ᵥ (blockQ H⁻¹ *ᵥ v)) * blockC H⁻¹ :=
    sq_le_mul_of_quadratic_nonneg (blockQ_quad_nonneg hβ hl hHs hH v)
      (blockC_nonneg hβ hl hHs hH) fun t => by
        have := inv_quad_nonneg hβ hl hHs hH (Sum.elim v (fun _ => t))
        rwa [quad_sumElim (inv_isSymm hHs)] at this
  have hvv : v ⬝ᵥ v = s := by rw [hs, dotProduct]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [hvv] at hdisc
  have hQ := blockQ_quad_le hβ hl hHs hH v
  have hc := blockC_le hβ hl hHs hH
  have hQ0 := blockQ_quad_nonneg hβ hl hHs hH v
  have hc0 := blockC_nonneg hβ hl hHs hH
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hprod : (v ⬝ᵥ (blockQ H⁻¹ *ᵥ v)) * blockC H⁻¹ ≤ s / (2 * β * lam) * (1 / (2 * β)) :=
    mul_le_mul hQ hc hc0 (by positivity)
  have key : s ^ 2 ≤ s * (1 / (4 * β ^ 2 * lam)) := by
    refine hdisc.trans (hprod.trans (le_of_eq ?_))
    field_simp; ring
  rcases hs0.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · nlinarith

theorem blockQ_isSymm (hHs : H.IsSymm) : (blockQ H⁻¹).IsSymm := by
  have h := (inv_isSymm hHs).eq
  unfold Matrix.IsSymm
  funext j k
  have := congrFun (congrFun h (Sum.inl k)) (Sum.inl j)
  simpa [blockQ, Matrix.transpose_apply] using this.symm

/-- `∑ⱼ∑ₖ Qⱼₖ² ≤ m/(2βλ)²`. -/
theorem sum_blockQ_sq_le (hβ : 0 < β) (hl : 0 < lam) (hHs : H.IsSymm)
    (hH : ∀ x, ridgeForm β lam x ≤ x ⬝ᵥ (H *ᵥ x)) :
    ∑ j, ∑ k, blockQ H⁻¹ j k ^ 2 ≤ m / (2 * β * lam) ^ 2 := by
  set Q : Mat m := blockQ H⁻¹
  have hQH : Q.IsHermitian := isHermitian_of_isSymm' (blockQ_isSymm hHs)
  have hfrob : frobInner Q Q = ∑ j, ∑ k, Q j k ^ 2 := by
    unfold frobInner
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  rw [← hfrob, frobInner_self_eq_sum_eigenvalues_sq hQH]
  have hα : ∀ j, hQH.eigenvalues j ^ 2 ≤ (1 / (2 * β * lam)) ^ 2 := by
    intro j
    have hb1 : ∑ i, (⇑(hQH.eigenvectorBasis j) i) ^ 2 = 1 := by
      have := eigenvectorBasis_dot hQH j j
      rw [ite_eq_left rfl, dotProduct] at this
      rw [← this]; exact Finset.sum_congr rfl fun i _ => by ring
    have h0 := blockQ_quad_nonneg hβ hl hHs hH (⇑(hQH.eigenvectorBasis j))
    have h1 := blockQ_quad_le hβ hl hHs hH (⇑(hQH.eigenvectorBasis j))
    rw [← qf_eigenvalue_eq_quad hQH j] at h0 h1
    rw [hb1] at h1
    exact pow_le_pow_left₀ h0 h1 2
  calc ∑ j, hQH.eigenvalues j ^ 2 ≤ ∑ _j : Fin m, (1 / (2 * β * lam)) ^ 2 :=
        Finset.sum_le_sum fun j _ => hα j
    _ = m / (2 * β * lam) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end EllipsoidFitting.TighterWindow.KS214
