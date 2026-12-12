import Mathlib
import Ellipsoid.Library.linalg.operators

/-! # Deterministic linear algebra for the Gaussian gap and fit -/

open Matrix

namespace EllipsoidFitting.TighterWindow

open EllipsoidFitting

variable {d : ℕ}

theorem frobInner_eq_sum (A B : Mat d) : frobInner A B = ∑ i, ∑ j, A i j * B i j := by
  simp only [frobInner, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]

theorem frobInner_self_nonneg (A : Mat d) : 0 ≤ frobInner A A := by
  rw [frobInner_eq_sum]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _

theorem frobInner_comm (A B : Mat d) : frobInner A B = frobInner B A := by
  simp only [frobInner_eq_sum, mul_comm]

/-- `(Tr R)² ≤ d · ‖R‖_F²` (Cauchy–Schwarz on the diagonal). -/
theorem trace_sq_le_frob (R : Mat d) : R.trace ^ 2 ≤ d * frobInner R R := by
  have h1 : R.trace ^ 2 ≤ (d : ℝ) * ∑ i, R i i ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin d => (1 : ℝ)) (fun i => R i i)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at this
    simpa [Matrix.trace, Matrix.diag] using this
  have h2 : ∑ i, R i i ^ 2 ≤ frobInner R R := by
    rw [frobInner_eq_sum]
    apply Finset.sum_le_sum
    intro i _
    have : R i i * R i i ≤ ∑ j, R i j * R i j :=
      Finset.single_le_sum (f := fun j => R i j * R i j) (fun j _ => mul_self_nonneg _)
        (Finset.mem_univ i)
    nlinarith
  nlinarith [Nat.cast_nonneg (α := ℝ) d]

/-- **Convex separation step (FIT_G).** Let `A : E → ℝⁿ` be continuous linear and `K ⊆ E` compact,
convex and nonempty. If for every nonzero `z ∈ ℝⁿ` some `R ∈ K` satisfies `0 ≤ ∑ zᵢ (A R)ᵢ`, then
`A R = 0` for some `R ∈ K`. (In FIT_G the hypothesis is supplied by the positive Gordon min-max
margin `inf_{‖z‖=1} sup_{R ∈ T} ∑ zᵢ ⟨Γᵢ, R⟩ > 0` and `T ⊆ K`.) -/
theorem exists_common_zero_of_forall_exists_nonneg {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {n : ℕ} (A : E →ₗ[ℝ] (Fin n → ℝ)) (hA : Continuous A) {K : Set E}
    (hKc : IsCompact K) (hKv : Convex ℝ K) (hKn : K.Nonempty)
    (h : ∀ z : Fin n → ℝ, z ≠ 0 → ∃ R ∈ K, 0 ≤ ∑ i, z i * A R i) :
    ∃ R ∈ K, A R = 0 := by
  by_contra hno
  push Not at hno
  have hdisj : Disjoint (A '' K) {0} := by
    rw [Set.disjoint_singleton_right]
    rintro ⟨R, hR, h0⟩
    exact hno R hR h0
  obtain ⟨f, u, v, hfu, huv, hfv⟩ := geometric_hahn_banach_compact_closed
    (hKv.linear_image A) (hKc.image hA) (convex_singleton 0) isClosed_singleton hdisj
  have hf0 : f 0 = 0 := map_zero f
  have hv := hfv 0 rfl
  rw [hf0] at hv
  set z : Fin n → ℝ := fun i => f (Pi.single i 1) with hz
  have hfz : ∀ y : Fin n → ℝ, f y = ∑ i, z i * y i := by
    intro y
    conv_lhs => rw [show y = ∑ i, y i • Pi.single i (1 : ℝ) by
      ext j; simp [Finset.sum_apply, Pi.single_apply]]
    rw [map_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [map_smul, smul_eq_mul, mul_comm]
  obtain ⟨R0, hR0⟩ := hKn
  have hzne : z ≠ 0 := by
    intro hz0
    have := hfu (A R0) ⟨R0, hR0, rfl⟩
    rw [hfz] at this
    simp [hz0] at this
    linarith
  obtain ⟨R, hR, hnn⟩ := h z hzne
  have := hfu (A R) ⟨R, hR, rfl⟩
  rw [hfz] at this
  linarith

theorem quadForm_eq_sum (R : Mat d) (x : Fin d → ℝ) :
    x ⬝ᵥ (R *ᵥ x) = ∑ i, ∑ j, R i j * (x i * x j) := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _; ring

theorem frobInner_smul_smul (c : ℝ) (R : Mat d) :
    frobInner (c • R) (c • R) = c ^ 2 * frobInner R R := by
  simp only [frobInner_eq_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
  rw [Matrix.smul_apply, smul_eq_mul]; ring

end EllipsoidFitting.TighterWindow
