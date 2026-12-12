import Mathlib
import tighter.exact_lighttail
import tighter.exact_upper_uniform_conditional

/-!
# KS Lemma 3.12: effective rank of the light-tail covariance (worker A11)

Deterministic form. If the samples `zᵢ ∈ ℝ^p` satisfy the Frobenius form of KS Proposition 3.1
in dimension `p` (`FrobUpperGood C₁ z`: `∑ᵢ (zᵢᵀAzᵢ - tr A)² ≤ C₁² p² ‖A‖_F²` for symmetric `A`,
i.e. KS's `Λ ≤ C₁ p`), then for every unit `t` with `‖t‖_∞² ≤ 1/(Kd)`, `K ≥ 8C₁²/ε`, `p ≤ d`,
and every orthonormal family `e₁, …, e_k` with `k ≥ εp`, the covariance
`Σ_t = ∑ᵢ tᵢ² zᵢzᵢᵀ` satisfies `∑ⱼ eⱼᵀ Σ_t eⱼ ≥ k/4`
(`lemma312_trace_ge`). Hence `Σ_t` has fewer than `k` eigenvalues below `1/4`
(`card_eigenvalues_lt_le`).

The proof is a weighted Chebyshev bound and needs no Markov count:
`tᵢ² qᵢ ≥ tᵢ² k/2 - (2/k) tᵢ² (qᵢ - k)²`.
-/

open Matrix Finset

namespace EllipsoidFitting.TighterWindow

open EllipsoidFitting

variable {n p : ℕ}

-- `FrobUpperGood` (KS Proposition 3.1 in dimension `p`, Frobenius form) is A04's definition in
-- tighter/exact_upper_uniform_conditional.lean.

/-- `Σ_t = ∑ᵢ tᵢ² zᵢ zᵢᵀ`. -/
noncomputable def covT (z : Fin n → Fin p → ℝ) (t : Fin n → ℝ) : Mat p :=
  ∑ i, (t i ^ 2) • vecMulVec (z i) (z i)

theorem dot_vecMulVec_mulVec (u w : Fin p → ℝ) : w ⬝ᵥ (vecMulVec u u *ᵥ w) = (u ⬝ᵥ w) ^ 2 := by
  rw [vecMulVec_mulVec, dotProduct_smul, op_smul_eq_mul, dotProduct_comm w u, sq]

theorem dot_covT (z : Fin n → Fin p → ℝ) (t : Fin n → ℝ) (w : Fin p → ℝ) :
    w ⬝ᵥ (covT z t *ᵥ w) = ∑ i, t i ^ 2 * (z i ⬝ᵥ w) ^ 2 := by
  unfold covT
  rw [sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul, dot_vecMulVec_mulVec]

/-- `P_H = ∑ⱼ eⱼ eⱼᵀ`. -/
noncomputable def projSum {k : ℕ} (e : Fin k → Fin p → ℝ) : Mat p := ∑ j, vecMulVec (e j) (e j)

theorem projSum_isSymm {k : ℕ} (e : Fin k → Fin p → ℝ) : (projSum e).IsSymm := by
  unfold projSum Matrix.IsSymm
  rw [transpose_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ext a b; simp [vecMulVec_apply, mul_comm]

/-- Orthonormal family. -/
def OrthoFam {k : ℕ} (e : Fin k → Fin p → ℝ) : Prop :=
  ∀ j j', e j ⬝ᵥ e j' = if j = j' then 1 else 0

theorem dot_projSum {k : ℕ} (e : Fin k → Fin p → ℝ) (w : Fin p → ℝ) :
    w ⬝ᵥ (projSum e *ᵥ w) = ∑ j, (e j ⬝ᵥ w) ^ 2 := by
  unfold projSum
  rw [sum_mulVec, dotProduct_sum]
  exact Finset.sum_congr rfl fun j _ => dot_vecMulVec_mulVec _ _

theorem trace_projSum {k : ℕ} {e : Fin k → Fin p → ℝ} (he : OrthoFam e) :
    (projSum e).trace = k := by
  unfold projSum
  rw [trace_sum]
  have h1 : ∀ j, e j ⬝ᵥ e j = 1 := fun j => by simpa using he j j
  simp [trace_vecMulVec, h1]

theorem frobInner_projSum {k : ℕ} {e : Fin k → Fin p → ℝ} (he : OrthoFam e) :
    frobInner (projSum e) (projSum e) = k := by
  have h1 : frobInner (projSum e) (projSum e) =
      ∑ j, frobInner (vecMulVec (e j) (e j)) (projSum e) := by
    have := frobInner_sum_smul_left (Finset.univ : Finset (Fin k)) (fun _ => (1 : ℝ))
      (fun j => vecMulVec (e j) (e j)) (projSum e)
    simpa [projSum] using this
  rw [h1]
  have h2 : ∀ j, frobInner (vecMulVec (e j) (e j)) (projSum e) = 1 := by
    intro j
    rw [frobInner_vecMulVec_self, dot_projSum]
    have : ∀ j', (e j' ⬝ᵥ e j) ^ 2 = if j' = j then 1 else 0 := by
      intro j'; rw [he j' j]; split_ifs <;> norm_num
    simp only [this]
    simp
  simp [h2]

/-- **KS Lemma 3.12 (deterministic core).** -/
theorem lemma312_trace_ge {d : ℕ} (hd : 0 < d) {C K ε : ℝ} (hK : 0 < K)
    (hKε : 8 * C ^ 2 ≤ ε * K) {z : Fin n → Fin p → ℝ} (hz : FrobUpperGood C z)
    (hpd : p ≤ d) {t : Fin n → ℝ} (ht1 : sqSum t = 1)
    (hlight : ∀ i, t i ^ 2 ≤ 1 / (K * d)) {k : ℕ} (hk1 : 0 < k) (hk : ε * p ≤ k)
    {e : Fin k → Fin p → ℝ} (he : OrthoFam e) :
    (k : ℝ) / 4 ≤ ∑ j, e j ⬝ᵥ (covT z t *ᵥ e j) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk1
  set q : Fin n → ℝ := fun i => ∑ j, (e j ⬝ᵥ z i) ^ 2 with hq
  have hq0 : ∀ i, 0 ≤ q i := fun i => Finset.sum_nonneg fun j _ => sq_nonneg _
  -- the trace as a weighted sum
  have hsum : ∑ j, e j ⬝ᵥ (covT z t *ᵥ e j) = ∑ i, t i ^ 2 * q i := by
    simp only [dot_covT, hq, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [dotProduct_comm]
  -- the Frobenius hypothesis at `P_H`
  have hF := hz (projSum e) (projSum_isSymm e)
  rw [trace_projSum he, frobInner_projSum he] at hF
  simp only [dot_projSum] at hF
  change ∑ i, (q i - k) ^ 2 ≤ C ^ 2 * (p : ℝ) ^ 2 * k at hF
  -- pointwise weighted Chebyshev
  have hpt : ∀ i, t i ^ 2 * (k / 2) - 2 / k * (t i ^ 2 * (q i - k) ^ 2) ≤ t i ^ 2 * q i := by
    intro i
    have ht0 := sq_nonneg (t i)
    by_cases hqi : (k : ℝ) / 2 ≤ q i
    · have : 0 ≤ 2 / k * (t i ^ 2 * (q i - k) ^ 2) := by positivity
      nlinarith
    · push_neg at hqi
      have h1 : (k : ℝ) ^ 2 / 4 ≤ (q i - k) ^ 2 := by nlinarith [hq0 i]
      have h2 : t i ^ 2 * (k / 2) ≤ 2 / k * (t i ^ 2 * (q i - k) ^ 2) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hkr]
        nlinarith [mul_le_mul_of_nonneg_left h1 ht0]
      nlinarith [mul_nonneg ht0 (hq0 i)]
  have hlow := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at hlow
  unfold sqSum at ht1
  rw [ht1, one_mul] at hlow
  -- the error term
  have herr : ∑ i, t i ^ 2 * (q i - k) ^ 2 ≤ 1 / (K * d) * (C ^ 2 * (p : ℝ) ^ 2 * k) := by
    calc ∑ i, t i ^ 2 * (q i - k) ^ 2 ≤ ∑ i, 1 / (K * d) * (q i - k) ^ 2 :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hlight i) (sq_nonneg _)
      _ = 1 / (K * d) * ∑ i, (q i - k) ^ 2 := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hF (by positivity)
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have hpd' : (p : ℝ) ≤ d := by exact_mod_cast hpd
  have hsmall : 2 / k * (1 / (K * d) * (C ^ 2 * (p : ℝ) ^ 2 * k)) ≤ k / 4 := by
    have e1 : 2 / k * (1 / (K * d) * (C ^ 2 * (p : ℝ) ^ 2 * k)) =
        2 * C ^ 2 * p ^ 2 / (K * d) := by field_simp
    rw [e1, div_le_iff₀ (by positivity)]
    have h1 : 2 * C ^ 2 * (p : ℝ) ^ 2 ≤ 2 * C ^ 2 * p * d := by
      have : (p : ℝ) ^ 2 ≤ p * d := by nlinarith
      nlinarith [sq_nonneg C]
    have h2 : 8 * C ^ 2 * (p : ℝ) * d ≤ ε * K * p * d := by
      have := mul_le_mul_of_nonneg_right hKε (mul_nonneg hp0 hd0.le)
      linarith
    have h3 : ε * K * (p : ℝ) * d ≤ k * K * d := by
      have := mul_le_mul_of_nonneg_right hk (mul_nonneg hK.le hd0.le)
      linarith
    nlinarith
  have := mul_le_mul_of_nonneg_left herr (show (0 : ℝ) ≤ 2 / k by positivity)
  rw [hsum]
  linarith

/-! ### From the trace bound to orthonormal rows (eigenvalue count) -/

/-- **Spectral step.** If every orthonormal `k`-family has `∑ⱼ eⱼᵀAeⱼ ≥ kμ` (`k ≥ 1`), then there
are `m > p - k` orthonormal rows `E` with `E A Eᵀ ⪰ μ` (the eigenvectors with eigenvalue `≥ μ`). -/
theorem exists_rows_loewner {A : Mat p} (hA : A.IsSymm) {μ : ℝ} {k : ℕ} (hk : 0 < k)
    (htr : ∀ e : Fin k → Fin p → ℝ, OrthoFam e → (k : ℝ) * μ ≤ ∑ j, e j ⬝ᵥ (A *ᵥ e j)) :
    ∃ m : ℕ, p < m + k ∧ ∃ E : Matrix (Fin m) (Fin p) ℝ, E * Eᵀ = 1 ∧ LoewnerLB (E * A * Eᵀ) μ := by
  classical
  have hH := isHermitian_of_isSymm' hA
  set ev := hH.eigenvalues
  set b : Fin p → Fin p → ℝ := fun j => ⇑(hH.eigenvectorBasis j)
  have hb : ∀ i j, b i ⬝ᵥ b j = if i = j then 1 else 0 := eigenvectorBasis_dot hH
  have hAb : ∀ j, A *ᵥ b j = ev j • b j := fun j => hH.mulVec_eigenvectorBasis j
  set T := Finset.univ.filter fun j => ev j < μ
  set S := Finset.univ.filter fun j => ¬ ev j < μ
  have hST : S.card + T.card = p := by
    rw [add_comm]
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin p)))
      (fun j => ev j < μ)
    simpa [T, S] using this
  have hT : T.card < k := by
    by_contra hcon
    push_neg at hcon
    set f : Fin k → Fin p := fun j => T.orderEmbOfFin rfl (Fin.castLE hcon j)
    have hf : Function.Injective f := fun a b h =>
      Fin.castLE_injective hcon ((T.orderEmbOfFin rfl).injective h)
    have hfT : ∀ j, f j ∈ T := fun j => T.orderEmbOfFin_mem rfl _
    have hO : OrthoFam (fun j => b (f j)) := by
      intro j j'; rw [hb]; simp [hf.eq_iff]
    have h1 := htr _ hO
    have h2 : ∑ j, b (f j) ⬝ᵥ (A *ᵥ b (f j)) < (k : ℝ) * μ := by
      have : ∀ j, b (f j) ⬝ᵥ (A *ᵥ b (f j)) = ev (f j) := by
        intro j; rw [hAb, dotProduct_smul, hb]; simp
      simp only [this]
      calc ∑ j, ev (f j) < ∑ _j : Fin k, μ := by
            apply Finset.sum_lt_sum_of_nonempty ⟨⟨0, hk⟩, Finset.mem_univ _⟩
            intro j _
            have := hfT j
            simp only [T, Finset.mem_filter] at this
            exact this.2
        _ = k * μ := by simp
    linarith
  refine ⟨S.card, by omega, ?_⟩
  set g : Fin S.card → Fin p := fun a => S.orderEmbOfFin rfl a
  have hg : Function.Injective g := (S.orderEmbOfFin rfl).injective
  have hgS : ∀ a, g a ∈ S := fun a => S.orderEmbOfFin_mem rfl _
  set E : Matrix (Fin S.card) (Fin p) ℝ := Matrix.of fun a i => b (g a) i
  refine ⟨E, ?_, ?_, ?_⟩
  · ext a a'
    have := hb (g a) (g a')
    simp only [dotProduct] at this
    simp only [Matrix.mul_apply, Matrix.transpose_apply, E, Matrix.of_apply, this, hg.eq_iff,
      Matrix.one_apply]
  · unfold Matrix.IsSymm
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hA.eq,
      Matrix.mul_assoc]
  · intro x
    set y : Fin p → ℝ := fun j => ∑ a, if g a = j then x a else 0
    have hEx : Eᵀ *ᵥ x = eigenCombo hH y := by
      ext i
      simp only [eigenCombo, y, Matrix.mulVec, dotProduct, Matrix.transpose_apply, E,
        Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [ite_mul, b, mul_comm]
    have hq : x ⬝ᵥ ((E * A * Eᵀ) *ᵥ x) = (Eᵀ *ᵥ x) ⬝ᵥ (A *ᵥ (Eᵀ *ᵥ x)) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose]
    rw [hq, hEx, quadForm_eigenCombo]
    have hy2 : ∑ j, y j ^ 2 = x ⬝ᵥ x := by
      have : ∀ j, y j ^ 2 = ∑ a, if g a = j then x a ^ 2 else 0 := by
        intro j
        by_cases hj : ∃ a, g a = j
        · obtain ⟨a, rfl⟩ := hj
          simp [y, hg.eq_iff]
        · push_neg at hj
          simp [y, hj]
      simp only [this]
      rw [Finset.sum_comm]
      simp [dotProduct, sq]
    have hy0 : ∀ j, j ∉ S → y j = 0 := by
      intro j hj
      simp only [y]
      refine Finset.sum_eq_zero fun a _ => ?_
      have : g a ≠ j := fun h => hj (h ▸ hgS a)
      simp [this]
    rw [← hy2, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : j ∈ S
    · have : μ ≤ ev j := by simpa [S] using hj
      exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
    · rw [hy0 j hj]; simp

theorem covT_isSymm (z : Fin n → Fin p → ℝ) (t : Fin n → ℝ) : (covT z t).IsSymm := by
  unfold covT Matrix.IsSymm
  rw [transpose_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [transpose_smul]
  congr 1
  ext a b; simp [vecMulVec_apply, mul_comm]

/-- **KS Lemma 3.12 / Corollary 3.13 (deterministic), row form.** On `FrobUpperGood C z` with
`8C² ≤ εK`, `p ≤ d`, every unit `t` with `tᵢ² ≤ 1/(Kd)` admits `m ≥ (1-ε)p` orthonormal rows `E`
with `E Σ_t Eᵀ ⪰ 1/4`. -/
theorem cor313_rows {d : ℕ} (hd : 0 < d) {C K ε : ℝ} (hK : 0 < K) (hε : 0 < ε)
    (hKε : 8 * C ^ 2 ≤ ε * K) {z : Fin n → Fin p → ℝ} (hz : FrobUpperGood C z)
    (hpd : p ≤ d) {t : Fin n → ℝ} (ht1 : sqSum t = 1) (hlight : ∀ i, t i ^ 2 ≤ 1 / (K * d)) :
    ∃ m : ℕ, (1 - ε) * p ≤ m ∧ ∃ E : Matrix (Fin m) (Fin p) ℝ, E * Eᵀ = 1 ∧
      LoewnerLB (E * covT z t * Eᵀ) (1 / 4) := by
  set k := ⌊ε * p⌋₊ + 1
  have hk : ε * p ≤ k := by
    have := Nat.lt_floor_add_one (ε * p); push_cast [k]; linarith
  obtain ⟨m, hm, E, hE⟩ := exists_rows_loewner (covT_isSymm z t) (μ := 1 / 4) (k := k)
    (by omega) fun e he => by
      have := lemma312_trace_ge hd hK hKε hz hpd ht1 hlight (by omega) hk he
      linarith
  refine ⟨m, ?_, E, hE⟩
  have h1 : (⌊ε * p⌋₊ : ℝ) ≤ ε * p := Nat.floor_le (by positivity)
  have h2 : (p : ℝ) < m + k := by exact_mod_cast hm
  have h3 : (p : ℝ) ≤ m + ⌊ε * p⌋₊ := by
    have : p ≤ m + ⌊ε * p⌋₊ := by omega
    exact_mod_cast this
  linarith

end EllipsoidFitting.TighterWindow
