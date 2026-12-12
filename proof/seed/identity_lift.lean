import proof.ridge.high_moment
import proof.ridge.diagonal_moment

/-!
# The inverse lift of the identity, `‖offdiagInverseProjection v 1‖ ≤ C d^(6/7)`

Write `Y = projPerp v 1` for the part of the identity orthogonal to the lifted span, and
`τ = Tr Y / d`. The off-diagonal part of `Y` lies in the off-diagonal lifted span and has the
constraints of minus the diagonal part, so the off-diagonal inverse lift of `diag Y` is
`-offdiag Y`. Splitting `diag Y = τ I + diag y` with `y` trace free gives the exact identity

  `offdiagInverseProjection v 1 = -(1/τ) (offdiag Y + offdiagInverseProjection v (diag y))`.

On the windows `Tr Y` is of order one, so `1/τ = O(d)`. The second lift is bounded by the length
of `y`. Both `Y` and `y` are compared with the capped ridge residual at `λ = d^(-1/7)`, whose
operator norm and diagonal fluctuation are at most `d^(-1/7)` except with probability
`O(d^(-17/7))` and `O(d^(-15/7))`, by the sixteenth trace moment and the rotation-invariant
diagonal moment. The row-norm gate costs `d^(-2)/64`.
-/

open Matrix MeasureTheory Filter Topology ProbabilityTheory
open scoped BigOperators Classical Matrix.Norms.L2Operator ENNReal

namespace EllipsoidFitting.Graph.RemainingScaffold
open OriginalEstimatesProof Quantitative CompressedLiftGram GramRankOne MPInverse
open ProductVariance ProjectedIdentityRotation

variable {ε : ℝ} {a : ℕ} {m : ℕ → ℕ} {γ : ℕ → ℝ}

/-! ## The exact identity -/

/-- The off-diagonal inverse lift of the diagonal of the projected identity is minus its
off-diagonal part. -/
theorem offdiagInverseProjection_diagonalPart_projPerp_one {d s : ℕ} (v : Fin s → Fin d → ℝ)
    (hG : IsUnit (offdiagGram v).det) (hM : IsUnit (gramMatrix v).det) :
    offdiagInverseProjection v (diagonalPart (projPerp v (1 : Mat d))) =
      -offdiagProjection d (projPerp v (1 : Mat d)) := by
  set c := (gramMatrix v)⁻¹ *ᵥ constraintMap v (1 : Mat d) with hc
  have hY : projPerp v (1 : Mat d) = 1 - liftMap v c := by
    rw [projPerp_apply, projS_apply]
  have hoff1 : offdiagProjection d (1 : Mat d) = 0 := by
    ext i j
    by_cases h : i = j <;> simp [SeedAlgebra.seedOffDiag, h]
  have hoffY : offdiagProjection d (projPerp v (1 : Mat d)) = -offdiagLift v c := by
    rw [hY, map_sub, hoff1, zero_sub]
    rfl
  have hconY : constraintMap v (projPerp v (1 : Mat d)) = 0 := by
    rw [hY, map_sub, constraintMap_liftMap, hc, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hM, Matrix.one_mulVec, sub_self]
  have hdiag : constraintMap v (diagonalPart (projPerp v (1 : Mat d))) =
      offdiagGram v *ᵥ c := by
    rw [diagonalPart, map_sub, hconY, hoffY, map_neg, constraintMap_offdiagLift, zero_sub,
      neg_neg]
  change offdiagLift v ((offdiagGram v)⁻¹ *ᵥ
    constraintMap v (diagonalPart (projPerp v (1 : Mat d)))) = _
  rw [hdiag, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hG, Matrix.one_mulVec, hoffY,
    neg_neg]

/-- **The identity lift through the projected identity.** -/
theorem offdiagInverseProjection_one_eq {d s : ℕ} (v : Fin s → Fin d → ℝ)
    (hG : IsUnit (offdiagGram v).det) (hM : IsUnit (gramMatrix v).det)
    (htr : (projPerp v (1 : Mat d)).trace ≠ 0) :
    offdiagInverseProjection v (1 : Mat d) =
      -((d : ℝ) / (projPerp v (1 : Mat d)).trace) •
        (offdiagProjection d (projPerp v (1 : Mat d)) +
          offdiagInverseProjection v (Matrix.diagonal fun i =>
            projPerp v (1 : Mat d) i i - (projPerp v (1 : Mat d)).trace / d)) := by
  have h1 := offdiagInverseProjection_diagonalPart_projPerp_one v hG hM
  set Y := projPerp v (1 : Mat d) with hYdef
  have hsplit : (Matrix.diagonal fun i => Y i i - Y.trace / d) =
      diagonalPart Y - (Y.trace / d) • (1 : Mat d) := by
    ext i j
    rw [Matrix.sub_apply, diagonalPart_apply, Matrix.smul_apply, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h
      simp
    · simp [h, Matrix.one_apply_ne h]
  rw [hsplit, map_sub, map_smul, h1]
  rcases Nat.eq_zero_or_pos d with hd0 | hd
  · subst hd0
    ext i
    exact i.elim0
  · have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    have hk : (d : ℝ) / Y.trace * (Y.trace / d) = 1 := by field_simp
    rw [show offdiagProjection d Y + (-offdiagProjection d Y -
        (Y.trace / d) • offdiagInverseProjection v (1 : Mat d)) =
        -((Y.trace / d) • offdiagInverseProjection v (1 : Mat d)) by abel,
      neg_smul_neg, smul_smul, hk, one_smul]

/-! ## Deterministic bounds on the windows -/

/-! ## Deterministic bounds on the windows -/

/-! ### Helpers (t10) for the deterministic window bounds -/

/-- Cauchy–Schwarz for real vectors. -/
theorem t10_cs {n : ℕ} (a b : Fin n → ℝ) : (a ⬝ᵥ b) ^ 2 ≤ (a ⬝ᵥ a) * (b ⬝ᵥ b) := by
  simpa only [dotProduct, pow_two] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b

private theorem t10_dot_self_nonneg {n : ℕ} (a : Fin n → ℝ) : 0 ≤ a ⬝ᵥ a := by
  simpa using dotProduct_star_self_nonneg a

/-- Both sides of the quadratic form of a matrix on the window. -/
theorem t10_window_qf {s : ℕ} {A : Mat s} {z : ℝ}
    (hA : QFBound (A - (1 + z) • (1 : Mat s)) (2 * Real.sqrt z * (1001 / 1000 : ℝ)))
    (x : Fin s → ℝ) :
    (1 + z - 2 * Real.sqrt z * (1001 / 1000 : ℝ)) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x) ∧
      x ⬝ᵥ (A *ᵥ x) ≤ (1 + z + 2 * Real.sqrt z * (1001 / 1000 : ℝ)) * (x ⬝ᵥ x) := by
  have h := abs_le.mp (hA.2 x)
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul] at h
  constructor <;> linarith [h.1, h.2]

/-- The window gap `1 + z - 2.002 √z ≥ 1/100`. -/
private theorem t10_window_gap {z : ℝ} (hz : 1 / 4 ≤ z) (hz1 : z ≤ 3 / 4) :
    (1 / 100 : ℝ) ≤ 1 + z - 2 * Real.sqrt z * (1001 / 1000 : ℝ) := by
  have hR : 0 ≤ 2 * Real.sqrt z * (1001 / 1000 : ℝ) := by positivity
  exact mp_window_lower_bound hz hz1 (by
    rw [show 1 + z - 2 * Real.sqrt z * (1001 / 1000 : ℝ) - (1 + z) =
      -(2 * Real.sqrt z * (1001 / 1000 : ℝ)) by ring, abs_neg, abs_of_nonneg hR])

/-- On the window, `|A x|² ≤ (7/2) xᵀ A x`. -/
private theorem t10_window_sq_le {s : ℕ} {A : Mat s} {z : ℝ} (hz : 1 / 4 ≤ z)
    (hz1 : z ≤ 3 / 4)
    (hA : QFBound (A - (1 + z) • (1 : Mat s)) (2 * Real.sqrt z * (1001 / 1000 : ℝ)))
    (x : Fin s → ℝ) :
    (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ 7 / 2 * (x ⬝ᵥ (A *ᵥ x)) := by
  have hR : 0 ≤ 2 * Real.sqrt z * (1001 / 1000 : ℝ) := by positivity
  have hgap := t10_window_gap hz hz1
  have hx := t10_dot_self_nonneg x
  have hnorm := MiddleTailSourceVariance.norm_le_of_qfBound hA hR
  have hn2 : ‖A - (1 + z) • (1 : Mat s)‖ ^ 2 ≤ (2 * Real.sqrt z * (1001 / 1000 : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hE := (dotProduct_mulVec_self_le_l2_opNorm (A - (1 + z) • (1 : Mat s)) x).trans
    (mul_le_mul_of_nonneg_right hn2 hx)
  have hexp : ((A - (1 + z) • (1 : Mat s)) *ᵥ x) ⬝ᵥ ((A - (1 + z) • (1 : Mat s)) *ᵥ x) =
      (A *ᵥ x) ⬝ᵥ (A *ᵥ x) - 2 * (1 + z) * (x ⬝ᵥ (A *ᵥ x)) + (1 + z) ^ 2 * (x ⬝ᵥ x) := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm x (A *ᵥ x)]
    ring
  rw [hexp] at hE
  have hlow := (t10_window_qf hA x).1
  have hAx : 0 ≤ x ⬝ᵥ (A *ᵥ x) := le_trans (mul_nonneg (by linarith) hx) hlow
  have h1 : 0 ≤ ((1 + z) - 2 * Real.sqrt z * (1001 / 1000 : ℝ)) *
      ((1 + z) + 2 * Real.sqrt z * (1001 / 1000 : ℝ)) * (x ⬝ᵥ x) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) hx
  have h2 : 2 * (1 + z) * (x ⬝ᵥ (A *ᵥ x)) ≤ 7 / 2 * (x ⬝ᵥ (A *ᵥ x)) :=
    mul_le_mul_of_nonneg_right (by linarith) hAx
  nlinarith [hE, h1, h2]

/-- The scalar inequalities behind the trace bounds. -/
private theorem t10_scalar_core {d p C U : ℝ} (hd : 1 ≤ d) (hC : 0 ≤ C)
    (h1 : C / 100 * d ≤ (d - p) * p)
    (h2 : (d - p) ^ 2 * U ≤ 7 / 2 * ((d - p) * p) * d)
    (h3 : p ^ 2 ≤ U * C)
    (hU1 : d ^ 2 / 32 ≤ U) (hU2 : U ≤ 9 / 4 * d ^ 2) :
    1 / 226 ≤ d - p ∧ d - p ≤ 128 := by
  have hd0 : 0 < d := by linarith
  have hd2 : 0 < d ^ 2 := by positivity
  have hU0 : 0 < U := lt_of_lt_of_le (by positivity) hU1
  have hCd : 0 ≤ C / 100 * d := by positivity
  have hp0 : p ≠ 0 := by
    intro hp
    rw [hp] at h2
    have h2' : d ^ 2 * U ≤ 0 := by linarith [h2]
    linarith [mul_pos hd2 hU0]
  have hprod : 0 ≤ (d - p) * p := le_trans hCd h1
  have hp : 0 < p := by
    rcases lt_or_gt_of_ne hp0 with hneg | hpos
    · exfalso
      have hdp : 0 < d - p := by linarith
      have : (d - p) * p < 0 := mul_neg_of_pos_of_neg hdp hneg
      linarith
    · exact hpos
  have hdp : 0 < d - p := by
    by_contra hle
    have hle' : d - p ≤ 0 := not_lt.mp hle
    have h0 : (d - p) * p ≤ 0 := by nlinarith
    have hC0 : C / 100 * d ≤ 0 := le_trans h1 h0
    have hC0' : C ≤ 0 := by
      by_contra hc
      have hc' : 0 < C := not_le.mp hc
      have : 0 < C / 100 * d := by positivity
      linarith
    have hUC : U * C ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hU0.le hC0'
    have : 0 < p ^ 2 := by positivity
    linarith
  constructor
  · have hC' : C * d ≤ 100 * ((d - p) * p) := by linarith
    have h4 : p ^ 2 * d ≤ U * (100 * ((d - p) * p)) := by
      calc p ^ 2 * d ≤ U * C * d := mul_le_mul_of_nonneg_right h3 hd0.le
        _ = U * (C * d) := by ring
        _ ≤ U * (100 * ((d - p) * p)) := mul_le_mul_of_nonneg_left hC' hU0.le
    have h5 : p * d ≤ 100 * U * (d - p) := by
      have : p * (p * d) ≤ p * (100 * U * (d - p)) := by nlinarith [h4]
      exact le_of_mul_le_mul_left this hp
    have h6 : p * d ≤ 225 * d ^ 2 * (d - p) := by
      have : 100 * U * (d - p) ≤ 225 * d ^ 2 * (d - p) := by
        apply mul_le_mul_of_nonneg_right _ hdp.le
        linarith
      linarith
    have h7 : p ≤ 225 * d * (d - p) := by
      have : d * p ≤ d * (225 * d * (d - p)) := by nlinarith [h6]
      exact le_of_mul_le_mul_left this hd0
    by_contra hlt
    have hlt' : d - p < 1 / 226 := not_le.mp hlt
    have h8 : (d - p) * d ≤ 1 / 226 * d := mul_le_mul_of_nonneg_right hlt'.le hd0.le
    nlinarith [h7, h8, hlt', hd]
  · have h4 : (d - p) * U ≤ 7 / 2 * p * d := by
      have : (d - p) * ((d - p) * U) ≤ (d - p) * (7 / 2 * p * d) := by nlinarith [h2]
      exact le_of_mul_le_mul_left this hdp
    have h5 : (d - p) * (d ^ 2 / 32) ≤ 7 / 2 * d * d := by
      calc (d - p) * (d ^ 2 / 32) ≤ (d - p) * U := mul_le_mul_of_nonneg_left hU1 hdp.le
        _ ≤ 7 / 2 * p * d := h4
        _ ≤ 7 / 2 * d * d := by nlinarith
    have h6 : (d - p) * d ^ 2 ≤ 112 * d ^ 2 := by nlinarith [h5]
    have h7 : d - p ≤ 112 := le_of_mul_le_mul_right h6 hd2
    linarith

/-- The trace bounds from the coefficient equation `d T c = (d - u⬝c) u`. -/
private theorem t10_vector_core {s : ℕ} (T : Mat s) (u c : Fin s → ℝ) {d : ℝ} (hd : 1 ≤ d)
    (hTc : d • (T *ᵥ c) = (d - u ⬝ᵥ c) • u)
    (hlb : (1 / 100 : ℝ) * (c ⬝ᵥ c) ≤ c ⬝ᵥ (T *ᵥ c))
    (hsq : (T *ᵥ c) ⬝ᵥ (T *ᵥ c) ≤ 7 / 2 * (c ⬝ᵥ (T *ᵥ c)))
    (hU1 : d ^ 2 / 32 ≤ u ⬝ᵥ u) (hU2 : u ⬝ᵥ u ≤ 9 / 4 * d ^ 2) :
    1 / 226 ≤ d - u ⬝ᵥ c ∧ d - u ⬝ᵥ c ≤ 128 := by
  have hcT : d * (c ⬝ᵥ (T *ᵥ c)) = (d - u ⬝ᵥ c) * (u ⬝ᵥ c) := by
    have h := congrArg (fun x => c ⬝ᵥ x) hTc
    simp only [dotProduct_smul, smul_eq_mul] at h
    rw [h, dotProduct_comm c u]
  have hTT : d ^ 2 * ((T *ᵥ c) ⬝ᵥ (T *ᵥ c)) = (d - u ⬝ᵥ c) ^ 2 * (u ⬝ᵥ u) := by
    have h := congrArg (fun x => x ⬝ᵥ x) hTc
    simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul] at h
    linear_combination h
  have hcs : (u ⬝ᵥ c) ^ 2 ≤ (u ⬝ᵥ u) * (c ⬝ᵥ c) := t10_cs u c
  have hC : 0 ≤ c ⬝ᵥ c := t10_dot_self_nonneg c
  have hd0 : 0 < d := by linarith
  refine t10_scalar_core hd hC ?_ ?_ hcs hU1 hU2
  · have h := mul_le_mul_of_nonneg_left hlb hd0.le
    linarith [hcT]
  · have h := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ d ^ 2)
    have hcT' : d ^ 2 * (c ⬝ᵥ (T *ᵥ c)) = d * ((d - u ⬝ᵥ c) * (u ⬝ᵥ c)) := by
      rw [← hcT]; ring
    linarith [hTT, hcT']

/-- On the trace-free window and the row-norm gate, the projected identity has trace between
`1/226` and `128`. -/
theorem trace_projPerp_one_bounds {d s : ℕ} (hd : 0 < d) (v : Fin s → Fin d → ℝ) {z : ℝ}
    (hz : 1 / 4 ≤ z) (hz1 : z ≤ 3 / 4) (hs : (d : ℝ) ^ 2 / 8 ≤ s) (hs1 : (s : ℝ) ≤ (d : ℝ) ^ 2)
    (hT : QFBound (traceFreeGram v - (1 + z) • (1 : Mat s)) (2 * Real.sqrt z * (1001 / 1000 : ℝ)))
    (hη : ∀ a, |v a ⬝ᵥ v a - 1| ≤ 1 / 2) :
    1 / 226 ≤ (projPerp v (1 : Mat d)).trace ∧ (projPerp v (1 : Mat d)).trace ≤ 128 := by
  have hd0 : d ≠ 0 := hd.ne'
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hMlb := ridge_fullGram_loewnerLB_of_traceFree_window hd0 v hz hz1 hT
  have hM := isUnit_det_of_LoewnerLB hMlb (by norm_num)
  have htr : (projPerp v (1 : Mat d)).trace =
      (d : ℝ) - sampleNormVector v ⬝ᵥ ((gramMatrix v)⁻¹ *ᵥ sampleNormVector v) := by
    rw [projPerp_apply, projS_apply, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin,
      ← frobInner_one_left, frobInner_comm, frobInner_liftMap_left,
      ← sampleNormVector_eq_constraint_one,
      dotProduct_comm ((gramMatrix v)⁻¹ *ᵥ sampleNormVector v)]
  have hMc : gramMatrix v *ᵥ ((gramMatrix v)⁻¹ *ᵥ sampleNormVector v) = sampleNormVector v := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM, Matrix.one_mulVec]
  rw [htr]
  generalize (gramMatrix v)⁻¹ *ᵥ sampleNormVector v = c at hMc ⊢
  -- the row-norm gate bounds `|u|²`
  have hua : ∀ a, sampleNormVector v a = v a ⬝ᵥ v a := by
    intro a
    rw [sampleNormVector_eq_constraint_one, constraintMap_apply, Matrix.one_mulVec]
  have hterm : ∀ a ∈ (Finset.univ : Finset (Fin s)),
      (1 / 4 : ℝ) ≤ sampleNormVector v a * sampleNormVector v a ∧
        sampleNormVector v a * sampleNormVector v a ≤ 9 / 4 := by
    intro a _
    rw [hua a]
    have h := abs_le.mp (hη a)
    constructor <;> nlinarith [h.1, h.2]
  have hsum1 := Finset.sum_le_sum (fun a ha => (hterm a ha).1)
  have hsum2 := Finset.sum_le_sum (fun a ha => (hterm a ha).2)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum1 hsum2
  have hUdef : sampleNormVector v ⬝ᵥ sampleNormVector v =
      ∑ a, sampleNormVector v a * sampleNormVector v a := rfl
  have hU1 : (d : ℝ) ^ 2 / 32 ≤ sampleNormVector v ⬝ᵥ sampleNormVector v := by
    rw [hUdef]; linarith
  have hU2 : sampleNormVector v ⬝ᵥ sampleNormVector v ≤ 9 / 4 * (d : ℝ) ^ 2 := by
    rw [hUdef]; linarith
  -- the coefficient equation through the rank-one decomposition
  have hTc : (d : ℝ) • (traceFreeGram v *ᵥ c) =
      ((d : ℝ) - sampleNormVector v ⬝ᵥ c) • sampleNormVector v := by
    have h := hMc
    rw [gramMatrix_eq_traceFreeGram_add_rankOne hd0, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.vecMulVec_mulVec, op_smul_eq_smul] at h
    have hdd : (d : ℝ) * (d : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hdR.ne'
    ext i
    have hi := congrFun h i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    linear_combination (d : ℝ) * hi - (sampleNormVector v ⬝ᵥ c * sampleNormVector v i) * hdd
  have hlb : (1 / 100 : ℝ) * (c ⬝ᵥ c) ≤ c ⬝ᵥ (traceFreeGram v *ᵥ c) :=
    le_trans (mul_le_mul_of_nonneg_right (t10_window_gap hz hz1) (t10_dot_self_nonneg c))
      (t10_window_qf hT c).1
  have hsq := t10_window_sq_le hz hz1 hT c
  exact t10_vector_core (traceFreeGram v) (sampleNormVector v) c hd1 hTc hlb hsq hU1 hU2

/-- The constraints of a diagonal matrix with trace-free diagonal are the trace-free diagonal
coordinates applied to the diagonal. -/
theorem t10_constraint_diagonal {d s : ℕ} (v : Fin s → Fin d → ℝ) (y : Fin d → ℝ)
    (hy : ∑ i, y i = 0) :
    constraintMap v (Matrix.diagonal y) =
      (Matrix.of fun i a => traceFreeDiagonalCoordinate v i a) *ᵥ y := by
  ext i
  have hR : ((Matrix.of fun i a => traceFreeDiagonalCoordinate v i a) *ᵥ y) i =
      ∑ a, traceFreeDiagonalCoordinate v i a * y a := rfl
  rw [hR, constraintMap_apply]
  simp only [traceFreeDiagonalCoordinate, sub_mul, Finset.sum_sub_distrib]
  rw [← Finset.mul_sum, hy, mul_zero, sub_zero]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- The trace-free diagonal feature Gram is `P Pᵀ`. -/
theorem t10_diagGram_eq {d s : ℕ} (v : Fin s → Fin d → ℝ) :
    traceFreeDiagonalFeatureGram v =
      (Matrix.of fun i a => traceFreeDiagonalCoordinate v i a) *
        (Matrix.of fun i a => traceFreeDiagonalCoordinate v i a)ᵀ := by
  ext i j
  simp only [traceFreeDiagonalFeatureGram, Matrix.of_apply, Matrix.mul_apply,
    Matrix.transpose_apply]

/-- On both windows the constraints of a trace-free diagonal matrix have squared length at most
`4.004 √z` times the squared length of the diagonal. -/
theorem t10_diag_constraint_sq_le {d s : ℕ} (hd : d ≠ 0) (v : Fin s → Fin d → ℝ)
    {z : ℝ}
    (hT : QFBound (traceFreeGram v - (1 + z) • (1 : Mat s)) (2 * Real.sqrt z * (1001 / 1000 : ℝ)))
    (hG : QFBound (offdiagGram v - (1 + z) • (1 : Mat s)) (2 * Real.sqrt z * (1001 / 1000 : ℝ)))
    (y : Fin d → ℝ) (hy : ∑ i, y i = 0) :
    constraintMap v (Matrix.diagonal y) ⬝ᵥ constraintMap v (Matrix.diagonal y) ≤
      2 * (2 * Real.sqrt z * (1001 / 1000 : ℝ)) * (y ⬝ᵥ y) := by
  obtain ⟨P, hP⟩ : ∃ P : Matrix (Fin s) (Fin d) ℝ,
      P = Matrix.of fun i a => traceFreeDiagonalCoordinate v i a := ⟨_, rfl⟩
  have hw : constraintMap v (Matrix.diagonal y) = P *ᵥ y := by
    rw [hP]; exact t10_constraint_diagonal v y hy
  have hDg : traceFreeDiagonalFeatureGram v = P * Pᵀ := by
    rw [hP]; exact t10_diagGram_eq v
  have hy0 := t10_dot_self_nonneg y
  have hD : ∀ x : Fin s → ℝ, (Pᵀ *ᵥ x) ⬝ᵥ (Pᵀ *ᵥ x) ≤
      2 * (2 * Real.sqrt z * (1001 / 1000 : ℝ)) * (x ⬝ᵥ x) := by
    intro x
    have hT1 := (t10_window_qf hT x).2
    have hG1 := (t10_window_qf hG x).1
    have hsplit : x ⬝ᵥ (traceFreeGram v *ᵥ x) =
        x ⬝ᵥ (offdiagGram v *ᵥ x) + (Pᵀ *ᵥ x) ⬝ᵥ (Pᵀ *ᵥ x) := by
      rw [traceFreeGram_eq_offdiag_add_diagonal hd, Matrix.add_mulVec, dotProduct_add, hDg,
        ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x P (Pᵀ *ᵥ x),
        ← Matrix.mulVec_transpose]
    linarith
  rw [hw]
  have he : (P *ᵥ y) ⬝ᵥ (P *ᵥ y) = (Pᵀ *ᵥ (P *ᵥ y)) ⬝ᵥ y := by
    rw [Matrix.dotProduct_mulVec (P *ᵥ y) P y, ← Matrix.mulVec_transpose]
  have hcs := t10_cs (Pᵀ *ᵥ (P *ᵥ y)) y
  rw [← he] at hcs
  have hq := hD (P *ᵥ y)
  have hw0 := t10_dot_self_nonneg (P *ᵥ y)
  rcases hw0.lt_or_eq with hpos | hzero
  · have h1 : ((P *ᵥ y) ⬝ᵥ (P *ᵥ y)) * ((P *ᵥ y) ⬝ᵥ (P *ᵥ y)) ≤
        ((P *ᵥ y) ⬝ᵥ (P *ᵥ y)) * (2 * (2 * Real.sqrt z * (1001 / 1000 : ℝ)) * (y ⬝ᵥ y)) := by
      nlinarith [mul_le_mul_of_nonneg_right hq hy0]
    exact le_of_mul_le_mul_left h1 hpos
  · rw [← hzero]
    exact mul_nonneg (by positivity) hy0

/-- The Frobenius square of the off-diagonal lift of `G⁻¹ w` is at most `100 |w|²`. -/
theorem t10_lift_frob_le {d s : ℕ} (v : Fin s → Fin d → ℝ)
    (hGlb : LoewnerLB (offdiagGram v) (1 / 100)) (w : Fin s → ℝ) :
    frobInner (offdiagLift v ((offdiagGram v)⁻¹ *ᵥ w))
        (offdiagLift v ((offdiagGram v)⁻¹ *ᵥ w)) ≤ 100 * (w ⬝ᵥ w) := by
  have hGu := isUnit_det_of_LoewnerLB hGlb (by norm_num)
  have hGc : offdiagGram v *ᵥ ((offdiagGram v)⁻¹ *ᵥ w) = w := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hGu, Matrix.one_mulVec]
  have hlb := hGlb.2 ((offdiagGram v)⁻¹ *ᵥ w)
  rw [frobInner_offdiagLift_self, hGc]
  rw [hGc] at hlb
  generalize (offdiagGram v)⁻¹ *ᵥ w = c at hlb ⊢
  have hcs := t10_cs c w
  have hw0 := t10_dot_self_nonneg w
  rcases le_or_gt (c ⬝ᵥ w) 0 with h | h
  · linarith
  · have h' : (c ⬝ᵥ w) * (c ⬝ᵥ w) ≤ (c ⬝ᵥ w) * (100 * (w ⬝ᵥ w)) := by
      nlinarith [mul_le_mul_of_nonneg_right hlb hw0]
    exact le_of_mul_le_mul_left h' h

/-- On both windows, the off-diagonal inverse lift of a trace-free diagonal matrix is bounded by
the length of its diagonal. -/
theorem offdiagInverseProjection_diagonal_qfBound {d s : ℕ} (v : Fin s → Fin d → ℝ) {z : ℝ}
    (hz : 1 / 4 ≤ z) (hz1 : z ≤ 3 / 4)
    (hT : QFBound (traceFreeGram v - (1 + z) • (1 : Mat s)) (2 * Real.sqrt z * (1001 / 1000 : ℝ)))
    (hG : QFBound (offdiagGram v - (1 + z) • (1 : Mat s)) (2 * Real.sqrt z * (1001 / 1000 : ℝ)))
    (y : Fin d → ℝ) (hy : ∑ i, y i = 0) :
    QFBound (offdiagInverseProjection v (Matrix.diagonal y)) (19 * Real.sqrt (y ⬝ᵥ y)) := by
  rcases Nat.eq_zero_or_pos d with hd0 | hd
  · subst hd0
    refine ⟨Matrix.IsSymm.ext (fun i => i.elim0), fun x => ?_⟩
    simp [dotProduct]
  have hsz : Real.sqrt z ≤ 7 / 8 := sqrt_aspect_le_seven_eighths hz1
  have hy0 := t10_dot_self_nonneg y
  have hGlb := offdiagGram_loewnerLB_of_mp_window v hz hz1 hG
  have hww := t10_diag_constraint_sq_le hd.ne' v hT hG y hy
  have hL : offdiagInverseProjection v (Matrix.diagonal y) =
      offdiagLift v ((offdiagGram v)⁻¹ *ᵥ constraintMap v (Matrix.diagonal y)) := rfl
  rw [hL]
  apply QFBound_of_frobInner_self_le (offdiagLift_isSymm v _) (by positivity)
  refine le_trans (t10_lift_frob_le v hGlb _) ?_
  have hsq : (19 * Real.sqrt (y ⬝ᵥ y)) ^ 2 = 361 * (y ⬝ᵥ y) := by
    rw [mul_pow, Real.sq_sqrt hy0]; norm_num
  rw [hsq]
  have hz' : Real.sqrt z * (y ⬝ᵥ y) ≤ 7 / 8 * (y ⬝ᵥ y) := mul_le_mul_of_nonneg_right hsz hy0
  nlinarith [hww, hz', hy0]

/-- A symmetric matrix gives a symmetric bilinear form. -/
private theorem t11_dot_mulVec_comm {n : ℕ} {A : Mat n} (hA : A.IsSymm) (x y : Fin n → ℝ) :
    x ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ (A *ᵥ x) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.eq, dotProduct_comm]

/-- The scalar core of the spike bound for the ridge coefficients. -/
private theorem t11_coeff_arith {d p U C a b e lam : ℝ} (hd : 0 < d) (hU : d ^ 2 / 32 ≤ U)
    (hlam : 0 < lam) (hlam1 : lam ≤ 1)
    (h1 : a + d⁻¹ * p * p + lam * C = p) (h2 : b + d⁻¹ * p * U + lam * p = U)
    (hQ : ∀ t : ℝ, 0 ≤ (a - 2 * t * b + t ^ 2 * e) + lam * (C - 2 * t * p + t ^ 2 * U))
    (he : e ≤ 4 * U) (ha : 1 / 100 * C ≤ a) (hC : 0 ≤ C) : C ≤ 16000 := by
  have hU0 : 0 < U := lt_of_lt_of_le (by positivity) hU
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = 1 - p / d := ⟨_, rfl⟩
  have hA : a + lam * C = p * w := by
    have : p * w = p - d⁻¹ * p * p := by rw [hw]; ring
    linarith
  have hB : b + lam * p = U * w := by
    have : U * w = U - d⁻¹ * p * U := by rw [hw]; ring
    linarith
  have hK2 : w ^ 2 * U ≤ 5 * (p * w) := by
    have ht := hQ (w / 5)
    have hrw : (a - 2 * (w / 5) * b + (w / 5) ^ 2 * e) +
        lam * (C - 2 * (w / 5) * p + (w / 5) ^ 2 * U) =
        (a + lam * C) - 2 * (w / 5) * (b + lam * p) + (w / 5) ^ 2 * (e + lam * U) := by ring
    rw [hrw, hA, hB] at ht
    have hlU : lam * U ≤ U := by nlinarith
    have hE : (w / 5) ^ 2 * (e + lam * U) ≤ (w / 5) ^ 2 * (5 * U) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    nlinarith
  have hlC : 0 ≤ lam * C := mul_nonneg hlam.le hC
  have hA0 : 0 ≤ p * w := by rw [← hA]; nlinarith
  have hK1 : C ≤ 100 * (p * w) := by rw [← hA]; nlinarith
  have h3 : p * w * d = p * d - p * p := by
    rw [hw]
    have : d * d⁻¹ = 1 := mul_inv_cancel₀ hd.ne'
    rw [div_eq_mul_inv]
    linear_combination (-(p * p)) * this
  have h4 : 0 ≤ p * d - p * p := by rw [← h3]; exact mul_nonneg hA0 hd.le
  have hp0 : 0 ≤ p := by nlinarith
  have hpd : p ≤ d := by nlinarith
  have hp2 : p ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ hp0 hpd 2
  rcases hA0.lt_or_eq with hpos | hzero
  · have h5 : (p * w) * U ≤ 5 * p ^ 2 := by
      have h6 := mul_le_mul_of_nonneg_left hK2 (sq_nonneg p)
      have h7 : (p * w) * ((p * w) * U) ≤ (p * w) * (5 * p ^ 2) := by nlinarith
      exact le_of_mul_le_mul_left h7 hpos
    have h8 : C * U ≤ 500 * d ^ 2 := by
      have := mul_le_mul_of_nonneg_right hK1 hU0.le
      nlinarith
    have h9 : C * (d ^ 2 / 32) ≤ C * U := mul_le_mul_of_nonneg_left hU hC
    have hd2 : 0 < d ^ 2 := by positivity
    nlinarith
  · rw [← hzero] at hK1
    linarith

/-- The spike bound for a vector solving `T c + (⟨u, c⟩/d) u + λ c = u`. -/
private theorem t11_coeff_bound_generic {s : ℕ} {T : Mat s} (hTs : T.IsSymm)
    {u c : Fin s → ℝ} {dR lam : ℝ} (hd : 0 < dR) (hlam : 0 < lam) (hlam1 : lam ≤ 1)
    (heq : T *ᵥ c + (dR⁻¹ * (u ⬝ᵥ c)) • u + lam • c = u)
    (hTlow : ∀ x, 1 / 100 * (x ⬝ᵥ x) ≤ x ⬝ᵥ (T *ᵥ x))
    (hTup : ∀ x, x ⬝ᵥ (T *ᵥ x) ≤ 4 * (x ⬝ᵥ x))
    (hU : dR ^ 2 / 32 ≤ u ⬝ᵥ u) : c ⬝ᵥ c ≤ 16000 := by
  have h1 : c ⬝ᵥ (T *ᵥ c) + dR⁻¹ * (u ⬝ᵥ c) * (u ⬝ᵥ c) + lam * (c ⬝ᵥ c) = u ⬝ᵥ c := by
    have := congrArg (fun x => c ⬝ᵥ x) heq
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at this
    rw [dotProduct_comm c u] at this
    linarith
  have h2 : u ⬝ᵥ (T *ᵥ c) + dR⁻¹ * (u ⬝ᵥ c) * (u ⬝ᵥ u) + lam * (u ⬝ᵥ c) = u ⬝ᵥ u := by
    have := congrArg (fun x => u ⬝ᵥ x) heq
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at this
    linarith
  have hQ (t : ℝ) : 0 ≤ (c ⬝ᵥ (T *ᵥ c) - 2 * t * (u ⬝ᵥ (T *ᵥ c)) +
      t ^ 2 * (u ⬝ᵥ (T *ᵥ u))) + lam * (c ⬝ᵥ c - 2 * t * (u ⬝ᵥ c) + t ^ 2 * (u ⬝ᵥ u)) := by
    have hx1 := hTlow (c - t • u)
    have hx0 : 0 ≤ (c - t • u) ⬝ᵥ (c - t • u) := by
      simpa using dotProduct_star_self_nonneg (c - t • u)
    have e1 : (c - t • u) ⬝ᵥ (T *ᵥ (c - t • u)) = c ⬝ᵥ (T *ᵥ c) -
        2 * t * (u ⬝ᵥ (T *ᵥ c)) + t ^ 2 * (u ⬝ᵥ (T *ᵥ u)) := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul]
      simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      rw [t11_dot_mulVec_comm hTs c u]
      ring
    have e2 : (c - t • u) ⬝ᵥ (c - t • u) = c ⬝ᵥ c - 2 * t * (u ⬝ᵥ c) + t ^ 2 * (u ⬝ᵥ u) := by
      simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      rw [dotProduct_comm c u]
      ring
    rw [e1, e2] at hx1
    rw [e2] at hx0
    nlinarith [mul_nonneg hlam.le hx0]
  have hC : 0 ≤ c ⬝ᵥ c := by simpa using dotProduct_star_self_nonneg c
  exact t11_coeff_arith hd hU hlam hlam1 h1 h2 hQ (hTup u) (hTlow c) hC

/-- On the trace-free window and the row-norm gate the ridge coefficients have squared length at
most `16000`. -/
private theorem t11_coeff_sq_le {d s : ℕ} (hd : 0 < d) (v : Fin s → Fin d → ℝ)
    {z : ℝ} (hz : 1 / 4 ≤ z) (hz1 : z ≤ 3 / 4) (hs : (d : ℝ) ^ 2 / 8 ≤ s)
    (hT : QFBound (traceFreeGram v - (1 + z) • (1 : Mat s)) (2 * Real.sqrt z * (1001 / 1000 : ℝ)))
    (hη : ∀ a, |v a ⬝ᵥ v a - 1| ≤ 1 / 2) {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1) :
    ridgeCoefficients v lam ⬝ᵥ ridgeCoefficients v lam ≤ 16000 := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hR0 : 0 ≤ 2 * Real.sqrt z * (1001 / 1000 : ℝ) := by positivity
  have hgap : (1 / 100 : ℝ) ≤ 1 + z - 2 * Real.sqrt z * (1001 / 1000 : ℝ) :=
    mp_window_lower_bound hz hz1 (by
      rw [show 1 + z - 2 * Real.sqrt z * (1001 / 1000 : ℝ) - (1 + z) =
        -(2 * Real.sqrt z * (1001 / 1000 : ℝ)) by ring, abs_neg, abs_of_nonneg hR0])
  have hsq : Real.sqrt z ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hquad (x : Fin s → ℝ) : x ⬝ᵥ ((traceFreeGram v - (1 + z) • (1 : Mat s)) *ᵥ x) =
      x ⬝ᵥ (traceFreeGram v *ᵥ x) - (1 + z) * (x ⬝ᵥ x) := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]
  have hTlow (x : Fin s → ℝ) : 1 / 100 * (x ⬝ᵥ x) ≤ x ⬝ᵥ (traceFreeGram v *ᵥ x) := by
    have h1 := (abs_le.mp (hT.2 x)).1
    rw [hquad] at h1
    have hx : 0 ≤ x ⬝ᵥ x := by simpa using dotProduct_star_self_nonneg x
    nlinarith [mul_le_mul_of_nonneg_right hgap hx]
  have hTup (x : Fin s → ℝ) : x ⬝ᵥ (traceFreeGram v *ᵥ x) ≤ 4 * (x ⬝ᵥ x) := by
    have h1 := (abs_le.mp (hT.2 x)).2
    rw [hquad] at h1
    have hx : 0 ≤ x ⬝ᵥ x := by simpa using dotProduct_star_self_nonneg x
    have hR : 2 * Real.sqrt z * (1001 / 1000 : ℝ) ≤ 2002 / 1000 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hR hx, mul_le_mul_of_nonneg_right hz1 hx]
  have heq := ridgeCoefficients_equation v hlam
  rw [gramMatrix_eq_traceFreeGram_add_rankOne hd.ne' v, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.vecMulVec_mulVec, op_smul_eq_smul, smul_smul] at heq
  have hui (i : Fin s) : 1 / 2 ≤ sampleNormVector v i := by
    have h := (abs_le.mp (hη i)).1
    have : sampleNormVector v i = v i ⬝ᵥ v i := by
      rw [sampleNormVector_eq_constraint_one, constraintMap_apply, Matrix.one_mulVec]
    rw [this]
    linarith
  have hU : (d : ℝ) ^ 2 / 32 ≤ sampleNormVector v ⬝ᵥ sampleNormVector v := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      (by nlinarith [hui i] : (1 / 4 : ℝ) ≤ sampleNormVector v i * sampleNormVector v i))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    change (d : ℝ) ^ 2 / 32 ≤ ∑ i, sampleNormVector v i * sampleNormVector v i
    linarith
  exact t11_coeff_bound_generic (traceFreeGram_isSymm v) hdR hlam hlam1 heq hTlow hTup hU

/-- The quadratic form of a matrix of operator norm at most `100`. -/
private theorem t11_inverse_quadratic_le {m : ℕ} (M : Mat m) (w : Fin m → ℝ)
    (hnorm : ‖M‖ ≤ 100) : w ⬝ᵥ (M *ᵥ w) ≤ 100 * (w ⬝ᵥ w) := by
  have hw : 0 ≤ w ⬝ᵥ w := by simpa using dotProduct_star_self_nonneg w
  have hcs : (w ⬝ᵥ (M *ᵥ w)) ^ 2 ≤ (w ⬝ᵥ w) * ((M *ᵥ w) ⬝ᵥ (M *ᵥ w)) := by
    simpa only [dotProduct, pow_two] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m)) w (M *ᵥ w)
  have hn2 : ‖M‖ ^ 2 ≤ 10000 := by nlinarith only [hnorm, norm_nonneg M]
  have hm := (dotProduct_mulVec_self_le_l2_opNorm M w).trans
    (mul_le_mul_of_nonneg_right hn2 hw)
  have hh := hcs.trans (mul_le_mul_of_nonneg_left hm hw)
  have hab : |w ⬝ᵥ (M *ᵥ w)| ≤ 100 * (w ⬝ᵥ w) := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ 100 * (w ⬝ᵥ w))).mp
    rw [sq_abs]
    nlinarith only [hh]
  exact (le_abs_self _).trans hab

/-- The projected identity is an orthogonal projection of the identity, so its squared Frobenius
norm is its trace. -/
theorem t11_frob_projPerp_one {d s : ℕ} (v : Fin s → Fin d → ℝ)
    (hM : IsUnit (gramMatrix v).det) :
    frobInner (projPerp v (1 : Mat d)) (projPerp v (1 : Mat d)) =
      (projPerp v (1 : Mat d)).trace := by
  have h := projS_add_projPerp v (1 : Mat d)
  calc frobInner (projPerp v (1 : Mat d)) (projPerp v (1 : Mat d))
      = frobInner (projS v (1 : Mat d)) (projPerp v (1 : Mat d)) +
          frobInner (projPerp v (1 : Mat d)) (projPerp v (1 : Mat d)) := by
        rw [frobInner_projS_projPerp v hM, zero_add]
    _ = frobInner (projS v (1 : Mat d) + projPerp v (1 : Mat d)) (projPerp v (1 : Mat d)) :=
        (frobInner_add_left _ _ _).symm
    _ = frobInner (1 : Mat d) (projPerp v (1 : Mat d)) := by rw [h]
    _ = (projPerp v (1 : Mat d)).trace := frobInner_one_left _

/-- On the trace-free window and the row-norm gate, the ridge residual is within `10⁵ λ` of the
projected identity in Frobenius norm, and its trace is at most `10⁹`. -/
theorem ridgeResidual_projPerp_one_bounds {d s : ℕ} (hd : 0 < d) (v : Fin s → Fin d → ℝ)
    {z : ℝ} (hz : 1 / 4 ≤ z) (hz1 : z ≤ 3 / 4) (hs : (d : ℝ) ^ 2 / 8 ≤ s)
    (hs1 : (s : ℝ) ≤ (d : ℝ) ^ 2)
    (hT : QFBound (traceFreeGram v - (1 + z) • (1 : Mat s)) (2 * Real.sqrt z * (1001 / 1000 : ℝ)))
    (hη : ∀ a, |v a ⬝ᵥ v a - 1| ≤ 1 / 2) {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1) :
    frobInner (ridgeResidual v lam - projPerp v (1 : Mat d))
        (ridgeResidual v lam - projPerp v (1 : Mat d)) ≤ (10 ^ 5 * lam) ^ 2 ∧
      ridgeTrace v lam ≤ 10 ^ 9 := by
  have hMLB := ridge_fullGram_loewnerLB_of_traceFree_window hd.ne' v hz hz1 hT
  have hunit := isUnit_det_of_LoewnerLB hMLB (by norm_num)
  have hn : ‖(gramMatrix v)⁻¹‖ ≤ 100 := by
    simpa using norm_inverse_le_of_LoewnerLB hMLB (by norm_num)
  have hC := t11_coeff_sq_le hd v hz hz1 hs hT hη hlam hlam1
  have hfrob : frobInner (ridgeResidual v lam - projPerp v (1 : Mat d))
      (ridgeResidual v lam - projPerp v (1 : Mat d)) ≤ 1600000 * lam ^ 2 := by
    have he : frobInner (liftMap v ((gramMatrix v)⁻¹ *ᵥ ridgeCoefficients v lam))
        (liftMap v ((gramMatrix v)⁻¹ *ᵥ ridgeCoefficients v lam)) =
        ridgeCoefficients v lam ⬝ᵥ ((gramMatrix v)⁻¹ *ᵥ ridgeCoefficients v lam) := by
      rw [frobInner_liftMap_liftMap, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit,
        Matrix.one_mulVec, dotProduct_comm]
    have hq := t11_inverse_quadratic_le ((gramMatrix v)⁻¹) (ridgeCoefficients v lam) hn
    rw [ridgeResidual_sub_projected_identity v hunit hlam, frobInner_smul_left, frobInner_comm,
      frobInner_smul_left, frobInner_comm, he]
    have hl2 : 0 ≤ lam * lam := mul_nonneg hlam.le hlam.le
    nlinarith [mul_le_mul_of_nonneg_left hq hl2, mul_le_mul_of_nonneg_left hC hl2]
  refine ⟨hfrob.trans (by nlinarith), ?_⟩
  obtain ⟨-, htr⟩ := trace_projPerp_one_bounds hd v hz hz1 hs hs1 hT hη
  have hY := t11_frob_projPerp_one v hunit
  have hYl : frobInner (ridgeResidual v lam) (ridgeResidual v lam) ≤
      2 * 128 + 2 * (1600000 * lam ^ 2) := by
    calc frobInner (ridgeResidual v lam) (ridgeResidual v lam)
        = frobInner (projPerp v (1 : Mat d) + (ridgeResidual v lam - projPerp v (1 : Mat d)))
            (projPerp v (1 : Mat d) + (ridgeResidual v lam - projPerp v (1 : Mat d))) := by
          rw [add_sub_cancel]
      _ ≤ 2 * frobInner (projPerp v (1 : Mat d)) (projPerp v (1 : Mat d)) +
            2 * frobInner (ridgeResidual v lam - projPerp v (1 : Mat d))
              (ridgeResidual v lam - projPerp v (1 : Mat d)) := t3_frob_add_le_two _ _
      _ ≤ 2 * 128 + 2 * (1600000 * lam ^ 2) := by rw [hY]; linarith
  rw [ridgeTrace_objective_identity v hlam]
  have hlC : lam * (ridgeCoefficients v lam ⬝ᵥ ridgeCoefficients v lam) ≤ 1 * 16000 :=
    mul_le_mul hlam1 hC (by simpa using dotProduct_star_self_nonneg (ridgeCoefficients v lam))
      zero_le_one
  have hl2 : lam ^ 2 ≤ 1 := by nlinarith
  nlinarith

/-- The trace-free diagonal of a matrix sums to zero. -/
private theorem t11_diag_sub_sum {d : ℕ} (hd : 0 < d) (X : Mat d) :
    ∑ i, (X i i - X.trace / d) = 0 := by
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_div_cancel₀ _ hdR]
  exact sub_self _

/-- The squared length of the trace-free diagonal is at most the squared Frobenius norm. -/
private theorem t11_diag_sub_sq_le {d : ℕ} (X : Mat d) :
    (fun i => X i i - X.trace / d) ⬝ᵥ (fun i => X i i - X.trace / d) ≤ frobInner X X := by
  have h2 : ∑ i, X i i * X i i ≤ frobInner X X := by
    rw [frobInner_eq_sum]
    exact Finset.sum_le_sum fun i _ =>
      Finset.single_le_sum (f := fun j => X i j * X i j) (fun j _ => mul_self_nonneg _)
        (Finset.mem_univ i)
  rcases Nat.eq_zero_or_pos d with h0 | hd
  · subst h0
    simp [dotProduct, frobInner_eq_sum]
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hsum : ∑ i, X i i = d * (X.trace / d) := by rw [mul_div_cancel₀ _ hdR]; rfl
  have h1 : (fun i => X i i - X.trace / d) ⬝ᵥ (fun i => X i i - X.trace / d) =
      ∑ i, X i i * X i i - d * (X.trace / d) ^ 2 := by
    simp only [dotProduct]
    have hexp : ∀ i, (X i i - X.trace / d) * (X i i - X.trace / d) =
        X i i * X i i - 2 * (X.trace / d) * X i i + (X.trace / d) ^ 2 := fun i => by ring
    simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum]
    ring
  rw [h1]
  have : 0 ≤ (d : ℝ) * (X.trace / d) ^ 2 := by positivity
  linarith

/-- The trace-free diagonal is linear. -/
private theorem t11_diagonal_sub_mean {d : ℕ} (κ : ℝ) (A B : Mat d) :
    Matrix.diagonal (fun i => (κ • A - B) i i - (κ • A - B).trace / d) =
      κ • Matrix.diagonal (fun i => A i i - A.trace / d) -
        Matrix.diagonal (fun i => B i i - B.trace / d) := by
  ext i j
  by_cases h : i = j
  · subst h
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul,
      Matrix.trace_sub, Matrix.trace_smul]
    ring
  · simp [h]

/-- **The identity lift from the capped ridge residual.** On both windows and the row-norm gate,
an operator bound `r₁` for the capped ridge residual and a bound `r₂` for the length of its
trace-free diagonal give `‖offdiagInverseProjection v 1‖ ≤ 10⁹ d (r₁ + r₂ + λ)`. -/
theorem offdiagInverseProjection_one_qfBound_of_ridge {d s : ℕ} (hd : 0 < d)
    (v : Fin s → Fin d → ℝ) {z : ℝ} (hz : 1 / 4 ≤ z) (hz1 : z ≤ 3 / 4)
    (hs : (d : ℝ) ^ 2 / 8 ≤ s) (hs1 : (s : ℝ) ≤ (d : ℝ) ^ 2)
    (hT : QFBound (traceFreeGram v - (1 + z) • (1 : Mat s)) (2 * Real.sqrt z * (1001 / 1000 : ℝ)))
    (hG : QFBound (offdiagGram v - (1 + z) • (1 : Mat s)) (2 * Real.sqrt z * (1001 / 1000 : ℝ)))
    (hη : ∀ a, |v a ⬝ᵥ v a - 1| ≤ 1 / 2) {lam r₁ r₂ : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1)
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (h₁ : QFBound (cappedRidgeResidual v lam) r₁)
    (h₂ : ridgeDiagonalFluctuation v lam ≤ r₂ ^ 2) :
    QFBound (offdiagInverseProjection v (1 : Mat d)) (10 ^ 9 * d * (r₁ + r₂ + lam)) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hMLB := ridge_fullGram_loewnerLB_of_traceFree_window hd.ne' v hz hz1 hT
  have hM : IsUnit (gramMatrix v).det := isUnit_det_of_LoewnerLB hMLB (by norm_num)
  have hGu : IsUnit (offdiagGram v).det :=
    isUnit_det_of_LoewnerLB (offdiagGram_loewnerLB_of_mp_window v hz hz1 hG) (by norm_num)
  obtain ⟨htr1, -⟩ := trace_projPerp_one_bounds hd v hz hz1 hs hs1 hT hη
  have htrpos : 0 < (projPerp v (1 : Mat d)).trace := lt_of_lt_of_le (by norm_num) htr1
  obtain ⟨hfrob, hridge⟩ :=
    ridgeResidual_projPerp_one_bounds hd v hz hz1 hs hs1 hT hη hlam hlam1
  rw [offdiagInverseProjection_one_eq v hGu hM htrpos.ne']
  -- the capped residual is `κ⁻¹ Y_λ`
  have hrt0 := ridgeTrace_nonneg v hlam
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (8192 + ridgeTrace v lam) / 8192 := ⟨_, rfl⟩
  have hκ1 : 1 ≤ κ := by rw [hκ, le_div_iff₀ (by norm_num)]; linarith
  have hκ2 : κ ≤ 122072 := by rw [hκ, div_le_iff₀ (by norm_num)]; linarith
  have hκ0 : 0 < κ := by linarith
  have hYl : ridgeResidual v lam = κ • cappedRidgeResidual v lam := by
    have hpos : (8192 + ridgeTrace v lam) ≠ 0 := (by linarith : (0 : ℝ) < 8192 + _).ne'
    rw [cappedRidgeResidual, smul_smul, hκ,
      show (8192 + ridgeTrace v lam) / 8192 * (8192 / (8192 + ridgeTrace v lam)) = 1 by
        field_simp, one_smul]
  obtain ⟨E, hE⟩ : ∃ E : Mat d, E = ridgeResidual v lam - projPerp v (1 : Mat d) := ⟨_, rfl⟩
  have hYdec : projPerp v (1 : Mat d) = κ • cappedRidgeResidual v lam - E := by
    rw [hE, ← hYl]
    abel
  have hEfrob : frobInner E E ≤ (10 ^ 5 * lam) ^ 2 := by rw [hE]; exact hfrob
  have hYsymm : (projPerp v (1 : Mat d)).IsSymm := by
    rw [projPerp_apply, projS_apply]
    exact Matrix.isSymm_one.sub (EllipsoidFitting.liftMap_isSymm v _)
  have hEsymm : E.IsSymm := by rw [hE]; exact (ridgeResidual_isSymm v lam).sub hYsymm
  have hEqf : QFBound E (10 ^ 5 * lam) :=
    QFBound_of_frobInner_self_le hEsymm (by positivity) hEfrob
  -- the off-diagonal parts
  have hA1 : QFBound (offdiagProjection d (cappedRidgeResidual v lam)) (2 * r₁) :=
    qfBound_seedOffDiag h₁
  have hA2 : QFBound (offdiagProjection d E) (2 * (10 ^ 5 * lam)) := qfBound_seedOffDiag hEqf
  -- the trace-free diagonal parts
  have hB1 := offdiagInverseProjection_diagonal_qfBound v hz hz1 hT hG
    (fun i => cappedRidgeResidual v lam i i - (cappedRidgeResidual v lam).trace / d)
    (t11_diag_sub_sum hd (cappedRidgeResidual v lam))
  have hB2 := offdiagInverseProjection_diagonal_qfBound v hz hz1 hT hG
    (fun i => E i i - E.trace / d) (t11_diag_sub_sum hd E)
  have hsq1 : Real.sqrt
      ((fun i => cappedRidgeResidual v lam i i - (cappedRidgeResidual v lam).trace / d) ⬝ᵥ
        (fun i => cappedRidgeResidual v lam i i - (cappedRidgeResidual v lam).trace / d)) ≤
      r₂ := by
    rw [Real.sqrt_le_left hr₂]
    have hfl : (fun i => cappedRidgeResidual v lam i i -
        (cappedRidgeResidual v lam).trace / d) ⬝ᵥ (fun i => cappedRidgeResidual v lam i i -
        (cappedRidgeResidual v lam).trace / d) = ridgeDiagonalFluctuation v lam := by
      simp only [ridgeDiagonalFluctuation, dotProduct, sq]
    rw [hfl]
    exact h₂
  have hsq2 : Real.sqrt ((fun i => E i i - E.trace / d) ⬝ᵥ (fun i => E i i - E.trace / d)) ≤
      10 ^ 5 * lam := by
    rw [Real.sqrt_le_left (by positivity)]
    exact (t11_diag_sub_sq_le E).trans hEfrob
  -- the bracket
  have hbr : QFBound (offdiagProjection d (projPerp v (1 : Mat d)) +
      offdiagInverseProjection v (Matrix.diagonal fun i =>
        projPerp v (1 : Mat d) i i - (projPerp v (1 : Mat d)).trace / d))
      (κ * (2 * r₁) + 2 * (10 ^ 5 * lam) + (κ * (19 * r₂) + 19 * (10 ^ 5 * lam))) := by
    rw [hYdec, map_sub, map_smul, t11_diagonal_sub_mean, map_sub, map_smul]
    have h := ((hA1.smul κ).sub hA2).add ((hB1.smul κ).sub hB2)
    rw [abs_of_pos hκ0] at h
    refine h.mono ?_
    have := mul_le_mul_of_nonneg_left hsq1 (by positivity : (0 : ℝ) ≤ κ * 19)
    nlinarith
  have h := hbr.smul (-((d : ℝ) / (projPerp v (1 : Mat d)).trace))
  rw [abs_neg, abs_of_pos (div_pos hdR htrpos)] at h
  refine h.mono ?_
  -- the constants
  have h226 : (d : ℝ) / (projPerp v (1 : Mat d)).trace ≤ 226 * d := by
    rw [div_le_iff₀ htrpos]
    nlinarith
  have hbb0 : 0 ≤ κ * (2 * r₁) + 2 * (10 ^ 5 * lam) + (κ * (19 * r₂) + 19 * (10 ^ 5 * lam)) := by
    positivity
  have hbb : κ * (2 * r₁) + 2 * (10 ^ 5 * lam) + (κ * (19 * r₂) + 19 * (10 ^ 5 * lam)) ≤
      244144 * r₁ + 2319368 * r₂ + 2100000 * lam := by
    nlinarith [mul_le_mul_of_nonneg_right hκ2 hr₁, mul_le_mul_of_nonneg_right hκ2 hr₂]
  calc (d : ℝ) / (projPerp v (1 : Mat d)).trace *
        (κ * (2 * r₁) + 2 * (10 ^ 5 * lam) + (κ * (19 * r₂) + 19 * (10 ^ 5 * lam)))
      ≤ 226 * d * (244144 * r₁ + 2319368 * r₂ + 2100000 * lam) :=
        mul_le_mul h226 hbb hbb0 (by positivity)
    _ ≤ 10 ^ 9 * d * (r₁ + r₂ + lam) := by
        nlinarith [mul_nonneg hdR.le hr₁, mul_nonneg hdR.le hr₂, mul_nonneg hdR.le hlam.le]

/-! ## The probability estimate -/

/-- **The identity lift bound (step 03).** On the seed and off-diagonal windows,
`‖offdiagInverseProjection v 1‖ ≤ C d^(6/7)` except with probability `d^(-2)/32`. -/
theorem seed_identity_lift_bound (h : AdmissibleFamily ε a m γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop,
      gaussianSample d (m d) {v | SeedWindowGood (γ d) v ∧ OffdiagWindowGood (γ d) v ∧
        ¬QFBound (offdiagInverseProjection v (1 : Mat d))
          (C * (d : ℝ) ^ (6 / 7 : ℝ))} ≤ (1 / 32 : ℝ≥0∞) * smallFailure d := by
  obtain ⟨C16, hC16, hmom⟩ := integral_cappedRidgeResidual_sixteenth_le
  refine ⟨3 * 10 ^ 9, by norm_num, ?_⟩
  -- the two Markov tails are eventually below `d^(-2)/128`
  have hlim (c p : ℝ) (hp : 0 < p) :
      ∀ᶠ d : ℕ in atTop, c * (d : ℝ) ^ (-p) ≤ 1 / 128 := by
    have ht : Tendsto (fun d : ℕ => c * (d : ℝ) ^ (-p)) atTop (𝓝 0) := by
      have h0 := ((tendsto_rpow_neg_atTop hp).comp tendsto_natCast_atTop_atTop).const_mul c
      simpa using h0
    exact (ht.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 128))).mono
      (fun d hd => hd)
  filter_upwards [h.calibrated, h.aspect_range, eventually_rowNorm_gate_failure_le,
    eventually_ge_atTop (2 ^ 15 : ℕ), hlim C16 (3 / 7) (by norm_num),
    hlim (2 * (26 * 91 : ℝ) ^ 6) (1 / 7) (by norm_num)] with d hcal hwindow hgate hd hA hB
  have hd1 : 1 ≤ d := le_trans (by norm_num) hd
  have hdR : (2 ^ 15 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hd2 : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
  -- calibration: `d²/8 ≤ m d ≤ d²`
  have hcal' : 2 * ((m d : ℝ) / (d : ℝ) ^ 2) = γ d := by
    rw [hcal, aspect]
    ring
  have hsl : (d : ℝ) ^ 2 / 8 ≤ m d := by
    have h1 : (1 : ℝ) / 8 ≤ (m d : ℝ) / (d : ℝ) ^ 2 := by linarith [hwindow.1]
    rw [le_div_iff₀ hd2] at h1
    linarith
  have hsu : (m d : ℝ) ≤ (d : ℝ) ^ 2 := by
    have h1 : (m d : ℝ) / (d : ℝ) ^ 2 ≤ 3 / 8 := by linarith [hwindow.2]
    rw [div_le_iff₀ hd2] at h1
    linarith
  have hsN : m d ≤ d ^ 2 := by exact_mod_cast hsu
  -- the row-norm gate radius is at most `1/2`
  have h2le : (2 : ℝ) ≤ (d : ℝ) ^ (15 / 32 : ℝ) := by
    have h16 : (2 : ℝ) ^ (4 : ℝ) = 16 := by norm_num
    calc (2 : ℝ) = ((2 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_mul (by norm_num)]
          norm_num
      _ ≤ (d : ℝ) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (by positivity) (by rw [h16]; linarith) (by norm_num)
      _ ≤ (d : ℝ) ^ (15 / 32 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hhalf : (d : ℝ) ^ (-15 / 32 : ℝ) ≤ 1 / 2 := by
    rw [show (-15 / 32 : ℝ) = -(15 / 32) by norm_num, Real.rpow_neg hdpos.le, one_div]
    exact inv_anti₀ (by norm_num) h2le
  -- the ridge parameter `λ = d^(-1/7)`, written through `x = d^(1/7)`
  set x : ℝ := (d : ℝ) ^ (1 / 7 : ℝ) with hx_def
  have hx : 0 < x := Real.rpow_pos_of_pos hdpos _
  have hxpow (q : ℝ) (k : ℕ) (hq : q = (k : ℝ) / 7) : (d : ℝ) ^ q = x ^ k := by
    rw [hx_def, ← Real.rpow_natCast, ← Real.rpow_mul hdpos.le, hq]
    congr 1
    ring
  have hxneg (q : ℝ) (k : ℕ) (hq : q = (k : ℝ) / 7) : (d : ℝ) ^ (-q) = (x ^ k)⁻¹ := by
    rw [Real.rpow_neg hdpos.le, hxpow q k hq]
  have hx7 : (d : ℝ) = x ^ 7 := by
    rw [← hxpow 1 7 (by norm_num), Real.rpow_one]
  set lam : ℝ := x⁻¹ with hlam_def
  have hlam : 0 < lam := inv_pos.mpr hx
  have hx1 : 1 ≤ x := Real.one_le_rpow (by exact_mod_cast hd1) (by norm_num)
  have hlam1 : lam ≤ 1 := inv_le_one_of_one_le₀ hx1
  have hd2inv : (d : ℝ) ^ (-2 : ℝ) = (x ^ 14)⁻¹ := hxneg 2 14 (by norm_num)
  have hrad : (10 : ℝ) ^ 9 * d * (lam + lam + lam) = 3 * 10 ^ 9 * (d : ℝ) ^ (6 / 7 : ℝ) := by
    rw [hxpow (6 / 7) 6 (by norm_num), hx7, hlam_def]
    field_simp
    ring
  have hA' : C16 * (x ^ 3)⁻¹ ≤ 1 / 128 := by rwa [hxneg (3 / 7) 3 (by norm_num)] at hA
  have hB' : 2 * (26 * 91 : ℝ) ^ 6 * (x ^ 1)⁻¹ ≤ 1 / 128 := by
    rwa [hxneg (1 / 7) 1 (by norm_num)] at hB
  -- the events
  let G : Set (Fin (m d) → Fin d → ℝ) :=
    {v | ∃ a, (d : ℝ) ^ (-15 / 32 : ℝ) < |v a ⬝ᵥ v a - 1|}
  let A : Set (Fin (m d) → Fin d → ℝ) := {v | ¬QFBound (cappedRidgeResidual v lam) lam}
  let B : Set (Fin (m d) → Fin d → ℝ) := {v | lam ^ 2 < ridgeDiagonalFluctuation v lam}
  have hsub : {v : Fin (m d) → Fin d → ℝ | SeedWindowGood (γ d) v ∧
      OffdiagWindowGood (γ d) v ∧ ¬QFBound (offdiagInverseProjection v (1 : Mat d))
        (3 * 10 ^ 9 * (d : ℝ) ^ (6 / 7 : ℝ))} ⊆ G ∪ A ∪ B := by
    rintro v ⟨hg, hoff, hbad⟩
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    obtain ⟨⟨hG, hAv⟩, hBv⟩ := hnot
    have hη : ∀ a, |v a ⬝ᵥ v a - 1| ≤ 1 / 2 := by
      intro a
      by_contra hlt
      exact hG ⟨a, lt_of_le_of_lt hhalf (not_le.mp hlt)⟩
    have h₁ : QFBound (cappedRidgeResidual v lam) lam := not_not.mp hAv
    have h₂ : ridgeDiagonalFluctuation v lam ≤ lam ^ 2 := not_lt.mp hBv
    have hZ := offdiagInverseProjection_one_qfBound_of_ridge hd1 v hwindow.1 hwindow.2
      hsl hsu hg.1 hoff hη hlam hlam1 hlam.le hlam.le h₁ h₂
    rw [hrad] at hZ
    exact hbad hZ
  have hGμ : gaussianSample d (m d) G ≤ (1 / 64 : ℝ≥0∞) * smallFailure d := hgate (m d) hsN
  have hAμ : gaussianSample d (m d) A ≤ ENNReal.ofReal ((d : ℝ) ^ (-2 : ℝ) / 128) := by
    refine (cappedRidgeResidual_failure_le_trace_sixteen hlam hlam).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hm := hmom d (m d) hd1 hsN lam hlam hlam1
    have hpos : (0 : ℝ) < lam ^ 16 := by positivity
    have he : C16 / (lam ^ 16 * (d : ℝ) ^ 7) / lam ^ 16 = C16 * (x ^ 3)⁻¹ * (x ^ 14)⁻¹ := by
      rw [hx7, hlam_def]
      field_simp
    calc (∫ v, (cappedRidgeResidual v lam ^ 16).trace ∂gaussianSample d (m d)) / lam ^ 16
        ≤ C16 / (lam ^ 16 * (d : ℝ) ^ 7) / lam ^ 16 := div_le_div_of_nonneg_right hm hpos.le
      _ = C16 * (x ^ 3)⁻¹ * (x ^ 14)⁻¹ := he
      _ ≤ 1 / 128 * (x ^ 14)⁻¹ := mul_le_mul_of_nonneg_right hA' (by positivity)
      _ = (d : ℝ) ^ (-2 : ℝ) / 128 := by rw [hd2inv]; ring
  have hBμ : gaussianSample d (m d) B ≤ ENNReal.ofReal ((d : ℝ) ^ (-2 : ℝ) / 128) := by
    refine (ridgeDiagonalFluctuation_failure_le hd1 hlam hlam).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have he : 2 * (26 * 91 : ℝ) ^ 6 / ((d : ℝ) ^ 3 * lam ^ 6) =
        2 * (26 * 91 : ℝ) ^ 6 * (x ^ 1)⁻¹ * (x ^ 14)⁻¹ := by
      rw [hx7, hlam_def]
      field_simp
    calc 2 * (26 * 91 : ℝ) ^ 6 / ((d : ℝ) ^ 3 * lam ^ 6)
        = 2 * (26 * 91 : ℝ) ^ 6 * (x ^ 1)⁻¹ * (x ^ 14)⁻¹ := he
      _ ≤ 1 / 128 * (x ^ 14)⁻¹ := mul_le_mul_of_nonneg_right hB' (by positivity)
      _ = (d : ℝ) ^ (-2 : ℝ) / 128 := by rw [hd2inv]; ring
  have hfail : (1 / 64 : ℝ≥0∞) * smallFailure d + ENNReal.ofReal ((d : ℝ) ^ (-2 : ℝ) / 128) +
      ENNReal.ofReal ((d : ℝ) ^ (-2 : ℝ) / 128) = (1 / 32 : ℝ≥0∞) * smallFailure d := by
    have h64 : (1 / 64 : ℝ≥0∞) = ENNReal.ofReal (1 / 64 : ℝ) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num
    have h32 : (1 / 32 : ℝ≥0∞) = ENNReal.ofReal (1 / 32 : ℝ) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num
    unfold smallFailure
    rw [h64, h32, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  calc gaussianSample d (m d) {v | SeedWindowGood (γ d) v ∧ OffdiagWindowGood (γ d) v ∧
        ¬QFBound (offdiagInverseProjection v (1 : Mat d)) (3 * 10 ^ 9 * (d : ℝ) ^ (6 / 7 : ℝ))}
      ≤ gaussianSample d (m d) (G ∪ A ∪ B) := measure_mono hsub
    _ ≤ gaussianSample d (m d) G + gaussianSample d (m d) A + gaussianSample d (m d) B :=
        (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ (1 / 64 : ℝ≥0∞) * smallFailure d + ENNReal.ofReal ((d : ℝ) ^ (-2 : ℝ) / 128) +
        ENNReal.ofReal ((d : ℝ) ^ (-2 : ℝ) / 128) := add_le_add (add_le_add hGμ hAμ) hBμ
    _ = (1 / 32 : ℝ≥0∞) * smallFailure d := hfail

end EllipsoidFitting.Graph.RemainingScaffold
