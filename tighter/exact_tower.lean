import Mathlib

/-!
# Sequential block revealing: the abstract tower inequality (KS (61)) (worker A12)

Product probability space `∀ i, X i` (finite index type `δ`) with the product measure
`Measure.pi μ`. A family of events `E 0, …, E (n-1)` and pairwise "fresh" coordinate blocks
`F 0, …, F (n-1)` such that

* `E ℓ` does not depend on the coordinates in `F r` for `r > ℓ` (later blocks are fresh), and
* for every point `x`, resampling only the block `F ℓ` gives probability at most `ρ ℓ` of
  landing in `E ℓ` (the conditional small-ball bound of KS Lemma 3.14, uniformly over the
  revealed coordinates).

Then `P(⋂_{ℓ < n} E ℓ) ≤ ∏_{ℓ < n} ρ ℓ` (`tower_bound`). This is the tower-property argument of
KS (61), phrased with `lmarginal` instead of conditional expectations.
-/

open MeasureTheory Finset Function
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace EllipsoidFitting.TighterWindow

variable {δ : Type*} [Fintype δ] [DecidableEq δ] {X : δ → Type*} [∀ i, MeasurableSpace (X i)]

/-- `A` does not depend on the coordinates in `F`. -/
def IndepOfBlock (F : Finset δ) (A : Set (∀ i, X i)) : Prop :=
  ∀ x y : ∀ i, X i, (∀ i, i ∉ F → x i = y i) → (x ∈ A ↔ y ∈ A)

/-- Resampling the block `F` at the point `x`: probability of landing in `E`. -/
noncomputable def blockProb (μ : ∀ i, Measure (X i)) (F : Finset δ) (E : Set (∀ i, X i))
    (x : ∀ i, X i) : ℝ≥0∞ :=
  (Measure.pi fun i : F => μ i) {y | updateFinset x F y ∈ E}

theorem indepOfBlock_inter {F : Finset δ} {A B : Set (∀ i, X i)} (hA : IndepOfBlock F A)
    (hB : IndepOfBlock F B) : IndepOfBlock F (A ∩ B) := fun x y h =>
  and_congr (hA x y h) (hB x y h)

theorem indepOfBlock_univ (F : Finset δ) : IndepOfBlock F (Set.univ : Set (∀ i, X i)) :=
  fun _ _ _ => Iff.rfl

theorem updateFinset_agree (x : ∀ i, X i) (F : Finset δ) (y : ∀ i : F, X i) :
    ∀ i, i ∉ F → updateFinset x F y i = x i := by
  intro i hi
  simp [updateFinset_def, hi]

variable {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]

/-- **One step of the tower.** -/
theorem tower_step {F : Finset δ} {A E : Set (∀ i, X i)} (hAm : MeasurableSet A)
    (hEm : MeasurableSet E) (hA : IndepOfBlock F A) {ρ : ℝ≥0∞}
    (hE : ∀ x, blockProb μ F E x ≤ ρ) :
    Measure.pi μ (A ∩ E) ≤ ρ * Measure.pi μ A := by
  have hAE : MeasurableSet (A ∩ E) := hAm.inter hEm
  have key : ∫⋯∫⁻_F, (A ∩ E).indicator (1 : (∀ i, X i) → ℝ≥0∞) ∂μ ≤
      ∫⋯∫⁻_F, (fun x => ρ * A.indicator (1 : (∀ i, X i) → ℝ≥0∞) x) ∂μ := by
    intro x
    simp only [lmarginal]
    have hmeas : Measurable fun y : (∀ i : F, X i) => updateFinset x F y :=
      measurable_updateFinset
    by_cases hx : x ∈ A
    · have hA' : ∀ y : (∀ i : F, X i), updateFinset x F y ∈ A :=
        fun y => (hA _ _ (updateFinset_agree x F y)).2 hx
      have h1 : (fun y : (∀ i : F, X i) => (A ∩ E).indicator (1 : (∀ i, X i) → ℝ≥0∞)
          (updateFinset x F y)) = {y | updateFinset x F y ∈ E}.indicator 1 := by
        funext y
        by_cases hy : updateFinset x F y ∈ E
        · simp [Set.indicator, hA' y, hy]
        · simp [Set.indicator, hy]
      have h2 : (fun y : (∀ i : F, X i) => ρ * A.indicator (1 : (∀ i, X i) → ℝ≥0∞)
          (updateFinset x F y)) = fun _ => ρ := by
        funext y; simp [Set.indicator, hA' y]
      rw [h1, h2, lintegral_indicator_one
        (show MeasurableSet {y : (∀ i : F, X i) | updateFinset x F y ∈ E} from hmeas hEm),
        lintegral_const]
      simpa [measure_univ, blockProb] using hE x
    · have hA' : ∀ y : (∀ i : F, X i), updateFinset x F y ∉ A :=
        fun y h => hx ((hA _ _ (updateFinset_agree x F y)).1 h)
      have h1 : (fun y : (∀ i : F, X i) => (A ∩ E).indicator (1 : (∀ i, X i) → ℝ≥0∞)
          (updateFinset x F y)) = fun _ => 0 := by
        funext y; simp [Set.indicator, hA' y]
      rw [h1, lintegral_zero]
      exact zero_le
  have hle := lintegral_le_of_lmarginal_le F (measurable_one.indicator hAE)
    ((measurable_one.indicator hAm).const_mul ρ) key
  rw [lintegral_indicator_one hAE, lintegral_const_mul ρ (measurable_one.indicator hAm),
    lintegral_indicator_one hAm] at hle
  exact hle

/-- **The tower inequality (KS (61)).** -/
theorem tower_bound (n : ℕ) (F : ℕ → Finset δ) (E : ℕ → Set (∀ i, X i)) (ρ : ℕ → ℝ≥0∞)
    (hEm : ∀ ℓ, ℓ < n → MeasurableSet (E ℓ))
    (hfresh : ∀ ℓ r, ℓ < r → r < n → IndepOfBlock (F r) (E ℓ))
    (hblock : ∀ ℓ, ℓ < n → ∀ x, blockProb μ (F ℓ) (E ℓ) x ≤ ρ ℓ) :
    Measure.pi μ (⋂ ℓ ∈ Finset.range n, E ℓ) ≤ ∏ ℓ ∈ Finset.range n, ρ ℓ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hset : (⋂ ℓ ∈ Finset.range (n + 1), E ℓ) = (⋂ ℓ ∈ Finset.range n, E ℓ) ∩ E n := by
      ext x
      simp only [Set.mem_iInter, Set.mem_inter_iff, Finset.mem_range]
      exact ⟨fun h => ⟨fun ℓ hℓ => h ℓ (by omega), h n (by omega)⟩,
        fun h ℓ hℓ => (Nat.lt_succ_iff_lt_or_eq.mp hℓ).elim (h.1 ℓ) (fun e => e ▸ h.2)⟩
    have hAm : MeasurableSet (⋂ ℓ ∈ Finset.range n, E ℓ) :=
      Finset.measurableSet_biInter _ fun ℓ hℓ => hEm ℓ (by simp at hℓ; omega)
    have hA : IndepOfBlock (F n) (⋂ ℓ ∈ Finset.range n, E ℓ) := by
      intro x y hxy
      simp only [Set.mem_iInter, Finset.mem_range]
      exact forall_congr' fun ℓ => forall_congr' fun hℓ =>
        hfresh ℓ n hℓ (by omega) x y hxy
    rw [hset, Finset.prod_range_succ, mul_comm (∏ ℓ ∈ Finset.range n, ρ ℓ)]
    calc Measure.pi μ ((⋂ ℓ ∈ Finset.range n, E ℓ) ∩ E n)
        ≤ ρ n * Measure.pi μ (⋂ ℓ ∈ Finset.range n, E ℓ) :=
          tower_step hAm (hEm n (by omega)) hA (hblock n (by omega))
      _ ≤ ρ n * ∏ ℓ ∈ Finset.range n, ρ ℓ := by
          gcongr
          exact ih (fun ℓ hℓ => hEm ℓ (by omega)) (fun ℓ r h1 h2 => hfresh ℓ r h1 (by omega))
            (fun ℓ hℓ => hblock ℓ (by omega))

end EllipsoidFitting.TighterWindow
