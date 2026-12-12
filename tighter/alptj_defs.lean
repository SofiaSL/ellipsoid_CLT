import tighter.exact_upper_conditional

/-!
# Shared definitions for the ALPTJ Theorem 3.3 formalization (plan: round_parallel_lean/geometry/ALPTJ_PLAN.md)

* `AmLe`, `BmLe`, `ALPTJThm32`: the quantities and statement of ALPTJ (arXiv:0904.4723) Thm 3.2, r = 1.
* L1 `decouple_sum` (ALPTJ Lemma 5.4) and L6 `bootstrap_sq`, `am_sq_le` (the start and end of the
  proof of ALPTJ Thm 5.1) are proved here.
-/

open MeasureTheory ProbabilityTheory Real Finset

namespace EllipsoidFitting.TighterWindow

/-- `A_m ≤ a`: `‖∑ zᵢ Xᵢ‖ ≤ a` for every `m`-sparse unit `z`. -/
def AmLe {n N : ℕ} (X : Fin N → Fin n → ℝ) (m : ℕ) (a : ℝ) : Prop :=
  ∀ z : Fin N → ℝ, (Finset.univ.filter fun i => z i ≠ 0).card ≤ m → ∑ i, z i ^ 2 = 1 →
    Real.sqrt (∑ k, (∑ i, z i * X i k) ^ 2) ≤ a

/-- `B_m ≤ b`: `|‖∑ zᵢ Xᵢ‖² − ∑ zᵢ²‖Xᵢ‖²| ≤ b²` for every `m`-sparse unit `z`. -/
def BmLe {n N : ℕ} (X : Fin N → Fin n → ℝ) (m : ℕ) (b : ℝ) : Prop :=
  ∀ z : Fin N → ℝ, (Finset.univ.filter fun i => z i ≠ 0).card ≤ m → ∑ i, z i ^ 2 = 1 →
    |∑ k, (∑ i, z i * X i k) ^ 2 - ∑ i, z i ^ 2 * ∑ k, X i k ^ 2| ≤ b ^ 2

/-- **ALPTJ, arXiv:0904.4723, Theorem 3.2 (r = 1).** -/
def ALPTJThm32 : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (n N m : ℕ) (ν : Fin N → Measure (Fin n → ℝ))
    [∀ i, IsProbabilityMeasure (ν i)] (ψ θ K K' : ℝ), 1 ≤ m → m ≤ N → 0 < θ → θ < 1 / 4 →
    1 ≤ K → 1 ≤ K' → (m : ℝ) * Real.log (2 * N / (θ * m)) ^ 2 ≤ θ ^ 2 * n →
    (∀ i (y : Fin n → ℝ), ∑ k, y k ^ 2 = 1 → Psi1Le (ν i) (fun x => ∑ k, x k * y k) ψ) →
    Measure.pi ν {X | ¬ BmLe X m (Real.sqrt (C * (ψ * K + K') ^ 2 * θ * n))} ≤
      ENNReal.ofReal (Real.exp (-(c * K * Real.sqrt m * Real.log (2 * N / (θ * m))))) +
      Measure.pi ν {X | ∃ i, K' * Real.sqrt n ≤ Real.sqrt (∑ k, X i k ^ 2)}

/-! ## L6: the bootstrap -/

/-- `A_m² ≤ B_m² + C_m²` pointwise: `‖∑ zᵢXᵢ‖² ≤ b² + c²` for an `m`-sparse unit `z`. -/
theorem am_sq_le {n N m : ℕ} {X : Fin N → Fin n → ℝ} {b c : ℝ} (hB : BmLe X m b)
    (hC : ∀ i, ∑ k, X i k ^ 2 ≤ c ^ 2) {z : Fin N → ℝ}
    (hz : (Finset.univ.filter fun i => z i ≠ 0).card ≤ m) (hz1 : ∑ i, z i ^ 2 = 1) :
    ∑ k, (∑ i, z i * X i k) ^ 2 ≤ b ^ 2 + c ^ 2 := by
  have h1 := (abs_le.mp (hB z hz hz1)).2
  have h2 : ∑ i, z i ^ 2 * ∑ k, X i k ^ 2 ≤ c ^ 2 := by
    calc ∑ i, z i ^ 2 * ∑ k, X i k ^ 2 ≤ ∑ i, z i ^ 2 * c ^ 2 :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hC i) (sq_nonneg _)
      _ = c ^ 2 := by rw [← Finset.sum_mul, hz1, one_mul]
  linarith

/-- **Bootstrap** (end of the proof of ALPTJ Thm 5.1): from `a² ≤ b² + c²` and `b² ≤ Λ a`,
`b² ≤ Λ (Λ + c)`. -/
theorem bootstrap_sq {a b c Λ : ℝ} (_ha : 0 ≤ a) (hΛ : 0 ≤ Λ) (hc : 0 ≤ c)
    (h1 : a ^ 2 ≤ b ^ 2 + c ^ 2) (h2 : b ^ 2 ≤ Λ * a) : b ^ 2 ≤ Λ * (Λ + c) := by
  have h3 : a ≤ Λ + c := by
    by_contra h
    push Not at h
    have : (Λ + c) * a < a * a := mul_lt_mul_of_pos_right h (by linarith)
    nlinarith
  calc b ^ 2 ≤ Λ * a := h2
    _ ≤ Λ * (Λ + c) := mul_le_mul_of_nonneg_left h3 hΛ

/-! ## L1: the decoupling identity (ALPTJ Lemma 5.4) -/

theorem card_filter_mem_not_mem {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    (Finset.univ.filter fun E : Finset (Fin N) => i ∈ E ∧ j ∉ E).card = 2 ^ (N - 2) := by
  classical
  set R := (Finset.univ : Finset (Fin N)) \ {i, j}
  have hR : R.card = N - 2 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      Finset.card_pair hij]
  rw [← hR, ← Finset.card_powerset]
  refine Finset.card_bij (fun E _ => E \ {i}) ?_ ?_ ?_
  · intro E hE
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hE
    simp only [Finset.mem_powerset, R]
    intro x hx
    simp only [Finset.mem_sdiff, Finset.mem_singleton] at hx
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_and]
    rintro (rfl | rfl)
    · exact hx.2 rfl
    · exact hE.2 hx.1
  · intro E₁ h₁ E₂ h₂ he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    ext x
    by_cases hx : x = i
    · subst hx; simp [h₁.1, h₂.1]
    · have := congrArg (fun S => x ∈ S) he
      simpa [hx] using this
  · intro S hS
    simp only [Finset.mem_powerset, R] at hS
    refine ⟨insert i S, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      refine ⟨by simp, ?_⟩
      rintro (h | h)
      · exact hij h.symm
      · have := hS h; simp at this
    · ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h | h, hx⟩
        · exact absurd h hx
        · exact h
      · intro hx
        refine ⟨Or.inr hx, ?_⟩
        rintro rfl
        have := hS hx; simp at this

/-- **ALPTJ Lemma 5.4**: `∑_{i≠j} f i j = 4 · 2^{-N} ∑_E ∑_{i∈E} ∑_{j∉E} f i j` (for `N ≥ 2`). -/
theorem decouple_sum {N : ℕ} (hN : 2 ≤ N) (f : Fin N → Fin N → ℝ) :
    ∑ i, ∑ j, (if i = j then 0 else f i j) =
      4 * (2 : ℝ)⁻¹ ^ N * ∑ E : Finset (Fin N), ∑ i ∈ E, ∑ j ∈ Eᶜ, f i j := by
  classical
  have h1 : ∀ E : Finset (Fin N), ∑ i ∈ E, ∑ j ∈ Eᶜ, f i j =
      ∑ i, ∑ j, if i ∈ E ∧ j ∉ E then f i j else 0 := by
    intro E
    rw [show E = Finset.univ.filter (· ∈ E) by ext; simp, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro i _
    rw [show (Finset.univ.filter (· ∈ E))ᶜ = Finset.univ.filter (· ∉ E) by ext; simp,
      Finset.sum_filter]
    split_ifs with hi
    · apply Finset.sum_congr rfl; intro j _
      by_cases hj : j ∈ E <;> simp [hi, hj]
    · simp [hi]
  have h2 : ∑ E : Finset (Fin N), ∑ i ∈ E, ∑ j ∈ Eᶜ, f i j =
      ∑ i, ∑ j, (Finset.univ.filter fun E : Finset (Fin N) => i ∈ E ∧ j ∉ E).card * f i j := by
    simp_rw [h1]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [h2, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  by_cases hij : i = j
  · subst hij; simp
  · rw [show (if i = j then (0 : ℝ) else f i j) = f i j by simp [hij], card_filter_mem_not_mem hij]
    have hpow : (4 : ℝ) * (2 : ℝ)⁻¹ ^ N * (2 : ℝ) ^ (N - 2) = 1 := by
      obtain ⟨k, rfl⟩ : ∃ k, N = k + 2 := ⟨N - 2, by omega⟩
      simp only [Nat.add_sub_cancel, pow_add, inv_pow]
      field_simp; norm_num
    push_cast
    rw [← mul_assoc, hpow, one_mul]

end EllipsoidFitting.TighterWindow
