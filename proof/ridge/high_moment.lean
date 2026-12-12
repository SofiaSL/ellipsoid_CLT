import proof.ridge.fourth_moment
import graph.vertical.receiver_leave_one_row

/-!
# Eighth and sixteenth trace moments of the capped ridge residual

For sample counts at most `d²` the capped ridge residual `Ŷ_λ` has
`E Tr Ŷ_λ⁸ ≤ C/(λ⁸ d³)` and `E Tr Ŷ_λ¹⁶ ≤ C/(λ¹⁶ d⁷)`, the scaling of a matrix whose operator
norm is of order `λ⁻¹ d^(-1/2)`.

Both estimates come from the fourth-moment estimate by one doubling step each. The Efron–Stein
inequality for the matrix `Ŷⁿ`, whose mean is a multiple of the identity by rotation invariance,
gives `E Tr Ŷ²ⁿ ≤ (E Tr Ŷⁿ)²/d + Σᵢ E ‖Ŷⁿ - Ŷ₍ᵢ₎ⁿ‖²_F`, where `Ŷ₍ᵢ₎` is the residual with row `i`
zeroed (`integral_trace_pow_double_le`). The row delta `D = Ŷ - Ŷ₍ᵢ₎` controls each summand:
the one-delta part through the directional second moment of `D` and a log-convexity estimate
(`trace_sandwich_le`), the remaining part through the Frobenius moments of `D`
(`integral_ridgeRowDelta_frob_pow_le`). A zeroed row does not change the residual
(`cappedRidgeResidual_removeNth_of_zero`), so the estimate closes by induction on the number of
rows.
-/

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators Classical Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold
open ProductVariance GramRankOne CompressedLiftGram ProjectedIdentityRotation MPInverse

/-! ## Zero rows -/

/-- The normal operator term `𝓛*𝓛` ignores a zero row. -/
theorem t1_liftMap_constraintMap_removeNth {d m : ℕ} (v : Fin (m + 1) → Fin d → ℝ)
    (i : Fin (m + 1)) (hzero : v i = 0) (X : Mat d) :
    liftMap v (constraintMap v X) =
      liftMap (Fin.removeNth i v) (constraintMap (Fin.removeNth i v) X) := by
  rw [liftMap_apply, liftMap_apply, Fin.sum_univ_succAbove _ i, hzero, zero_vecMulVec,
    smul_zero, zero_add]
  rfl

/-- A zero row does not change the capped ridge residual. -/
theorem cappedRidgeResidual_removeNth_of_zero {d m : ℕ} (v : Fin (m + 1) → Fin d → ℝ)
    (i : Fin (m + 1)) (hzero : v i = 0) {lam : ℝ} (hlam : 0 < lam) :
    cappedRidgeResidual v lam = cappedRidgeResidual (Fin.removeNth i v) lam := by
  have hres : ridgeResidual v lam = ridgeResidual (Fin.removeNth i v) lam := by
    rw [← ridgeMap_one v lam]
    symm
    apply ridgeMap_unique v hlam
    rw [ridgeNormal_apply, t1_liftMap_constraintMap_removeNth v i hzero, ← ridgeNormal_apply,
      ← ridgeMap_one]
    exact ridgeMap_normal _ hlam _
  simp only [cappedRidgeResidual, ridgeTrace, hres]

/-- Removing one row of a Gaussian sample leaves a Gaussian sample. -/
theorem integral_removeNth_gaussianSample {d m : ℕ} (i : Fin (m + 1))
    (f : (Fin m → Fin d → ℝ) → ℝ) (hf : Measurable f) {B : ℝ} (hB : ∀ w, |f w| ≤ B) :
    ∫ v, f (Fin.removeNth i v) ∂gaussianSample d (m + 1) = ∫ w, f w ∂gaussianSample d m := by
  have : IsProbabilityMeasure (gaussianPoint d) := by unfold gaussianPoint; infer_instance
  have hm : Measurable (fun v : Fin (m + 1) → Fin d → ℝ => Fin.removeNth i v) :=
    Measurable.of_eval fun j => measurable_pi_apply (i.succAbove j)
  have h := integral_pi_insertNth (μ := gaussianPoint d) (fun v => f (Fin.removeNth i v))
    (hf.comp hm) (fun v => hB _) i
  simp only [Fin.removeNth_insertNth, integral_const, probReal_univ, one_smul] at h
  exact h

/-! ## Deterministic trace inequalities -/

/-! ## Deterministic trace inequalities -/

/-- Ratio monotonicity of a nonnegative log-convex sequence, in multiplicative form:
`a_(i+1) a_j ≤ a_i a_(j+1)` for `i ≤ j < n`. -/
private theorem t2_ratio_mono {n : ℕ} (a : ℕ → ℝ) (h0 : ∀ k, 0 ≤ a k)
    (hconv : ∀ k, 0 < k → k < n → a k ^ 2 ≤ a (k - 1) * a (k + 1)) {i j : ℕ} (hij : i ≤ j) :
    j + 1 ≤ n → a (i + 1) * a j ≤ a i * a (j + 1) := by
  induction j, hij using Nat.le_induction with
  | base => intro _; exact le_of_eq (mul_comm _ _)
  | succ j hij ih =>
    intro hj
    have h1 := ih (by omega)
    have h2 := hconv (j + 1) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at h2
    rcases (h0 (j + 1)).eq_or_lt with hz | hpos
    · rw [← hz, mul_zero]
      exact mul_nonneg (h0 _) (h0 _)
    · have e1 : a (i + 1) * a (j + 1) ^ 2 ≤ a (i + 1) * (a j * a (j + 1 + 1)) :=
        mul_le_mul_of_nonneg_left h2 (h0 _)
      have e2 : a (i + 1) * a j * a (j + 1 + 1) ≤ a i * a (j + 1) * a (j + 1 + 1) :=
        mul_le_mul_of_nonneg_right h1 (h0 _)
      have key : a (j + 1) * (a (i + 1) * a (j + 1)) ≤ a (j + 1) * (a i * a (j + 1 + 1)) :=
        calc a (j + 1) * (a (i + 1) * a (j + 1)) = a (i + 1) * a (j + 1) ^ 2 := by ring
          _ ≤ a (i + 1) * (a j * a (j + 1 + 1)) := e1
          _ = a (i + 1) * a j * a (j + 1 + 1) := by ring
          _ ≤ a i * a (j + 1) * a (j + 1 + 1) := e2
          _ = a (j + 1) * (a i * a (j + 1 + 1)) := by ring
      exact le_of_mul_le_mul_left key hpos

/-- The final combination in the chord inequality: from `x^(r+1) ≤ y^r z` and
`y^(j+1) ≤ w x^j` follows `x^(j+1+r) ≤ w^r z^(j+1)`. -/
private theorem t2_chord_combine {x y z w : ℝ} {j r : ℕ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hw : 0 ≤ w) (hr : 0 < r)
    (hR : x ^ (r + 1) ≤ y ^ r * z) (hL : y ^ (j + 1) ≤ w * x ^ j) :
    x ^ (j + 1 + r) ≤ w ^ r * z ^ (j + 1) := by
  have e1 : x ^ ((r + 1) * (j + 1)) ≤ y ^ (r * (j + 1)) * z ^ (j + 1) := by
    rw [pow_mul, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (pow_nonneg hx _) hR _
  have e2 : y ^ (r * (j + 1)) ≤ w ^ r * x ^ (j * r) := by
    rw [show r * (j + 1) = (j + 1) * r by ring, pow_mul y (j + 1) r, pow_mul x j r, ← mul_pow]
    exact pow_le_pow_left₀ (pow_nonneg hy _) hL _
  have e3 : x ^ (j * r) * x ^ (j + 1 + r) ≤ x ^ (j * r) * (w ^ r * z ^ (j + 1)) :=
    calc x ^ (j * r) * x ^ (j + 1 + r) = x ^ ((r + 1) * (j + 1)) := by
          rw [← pow_add]; congr 1; ring
      _ ≤ y ^ (r * (j + 1)) * z ^ (j + 1) := e1
      _ ≤ (w ^ r * x ^ (j * r)) * z ^ (j + 1) := mul_le_mul_of_nonneg_right e2 (pow_nonneg hz _)
      _ = x ^ (j * r) * (w ^ r * z ^ (j + 1)) := by ring
  rcases hx.eq_or_lt with hx0 | hxpos
  · rw [← hx0, zero_pow (by omega)]
    exact mul_nonneg (pow_nonneg hw _) (pow_nonneg hz _)
  · exact le_of_mul_le_mul_left e3 (pow_pos hxpos _)

/-- A nonnegative log-convex sequence lies below its chord: `a_k^n ≤ a_0^(n-k) a_n^k`. -/
theorem pow_le_of_logConvex {n : ℕ} (a : ℕ → ℝ) (h0 : ∀ k, 0 ≤ a k)
    (hconv : ∀ k, 0 < k → k < n → a k ^ 2 ≤ a (k - 1) * a (k + 1)) {k : ℕ} (hk : k ≤ n) :
    a k ^ n ≤ a 0 ^ (n - k) * a n ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp
  rcases hk.lt_or_eq with hkn | rfl
  swap
  · simp
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r, n = j + 1 + r := ⟨n - (j + 1), by omega⟩
  have hR : ∀ i, j + 1 + i ≤ j + 1 + r → a (j + 1) ^ (i + 1) ≤ a j ^ i * a (j + 1 + i) := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have h2 := t2_ratio_mono a h0 hconv (show j ≤ j + 1 + i by omega) (by omega)
      calc a (j + 1) ^ (i + 1 + 1) = a (j + 1) * a (j + 1) ^ (i + 1) := by ring
        _ ≤ a (j + 1) * (a j ^ i * a (j + 1 + i)) := mul_le_mul_of_nonneg_left h1 (h0 _)
        _ = a j ^ i * (a (j + 1) * a (j + 1 + i)) := by ring
        _ ≤ a j ^ i * (a j * a (j + 1 + i + 1)) :=
          mul_le_mul_of_nonneg_left h2 (pow_nonneg (h0 _) _)
        _ = a j ^ (i + 1) * a (j + 1 + (i + 1)) := by
          rw [show j + 1 + (i + 1) = j + 1 + i + 1 by omega]; ring
  have hL : ∀ i t, t + i = j → a j ^ (i + 1) ≤ a t * a (j + 1) ^ i := by
    intro i
    induction i with
    | zero =>
      intro t ht
      rw [add_zero] at ht
      subst ht
      simp
    | succ i ih =>
      intro t ht
      have h1 := ih (t + 1) (by omega)
      have h2 := t2_ratio_mono a h0 hconv (show t ≤ j by omega) (by omega)
      calc a j ^ (i + 1 + 1) = a j * a j ^ (i + 1) := by ring
        _ ≤ a j * (a (t + 1) * a (j + 1) ^ i) := mul_le_mul_of_nonneg_left h1 (h0 _)
        _ = (a (t + 1) * a j) * a (j + 1) ^ i := by ring
        _ ≤ (a t * a (j + 1)) * a (j + 1) ^ i :=
          mul_le_mul_of_nonneg_right h2 (pow_nonneg (h0 _) _)
        _ = a t * a (j + 1) ^ (i + 1) := by ring
  rw [show j + 1 + r - (j + 1) = r by omega]
  exact t2_chord_combine (h0 _) (h0 _) (h0 _) (h0 _) (by omega) (hR r le_rfl)
    (hL j 0 (by omega))

/-- `⟨G^p D G^q, G^p' D G^q'⟩ = Tr(G^(p+p') D G^(q+q') D)` for symmetric `G`, `D`. -/
private theorem t2_frobInner_sandwich {d : ℕ} {G D : Mat d} (hG : G.IsSymm) (hD : D.IsSymm)
    (p q p' q' : ℕ) :
    frobInner (G ^ p * D * G ^ q) (G ^ p' * D * G ^ q') =
      (G ^ (p + p') * D * G ^ (q + q') * D).trace := by
  have hGt : ∀ k : ℕ, (G ^ k)ᵀ = G ^ k := fun k => by rw [Matrix.transpose_pow, hG.eq]
  calc frobInner (G ^ p * D * G ^ q) (G ^ p' * D * G ^ q')
      = (G ^ q * (D * G ^ p * G ^ p' * D * G ^ q')).trace := by
        rw [frobInner, Matrix.transpose_mul, Matrix.transpose_mul, hGt, hGt, hD.eq]
        simp only [Matrix.mul_assoc]
    _ = (D * G ^ p * G ^ p' * D * G ^ q' * G ^ q).trace := Matrix.trace_mul_comm _ _
    _ = (D * (G ^ (p + p') * D * G ^ (q + q'))).trace := by
        rw [pow_add G p p', add_comm q q', pow_add G q' q]
        simp only [Matrix.mul_assoc]
    _ = (G ^ (p + p') * D * G ^ (q + q') * D).trace := Matrix.trace_mul_comm _ _

/-- Moving powers of `G` across `D` does not increase the trace: for `a ≤ m`,
`Tr(G^(2(m-a)) D G^(2a) D) ≤ Tr(G^(2m) D²)`. -/
theorem trace_sandwich_le {d : ℕ} {G D : Mat d} (hG : G.IsSymm) (hD : D.IsSymm) {a m : ℕ}
    (ha : a ≤ m) :
    (G ^ (2 * (m - a)) * D * G ^ (2 * a) * D).trace ≤ (G ^ (2 * m) * D ^ 2).trace := by
  obtain ⟨φ, hφ⟩ : ∃ φ : ℕ → ℝ, ∀ t, φ t = (G ^ (2 * (m - t)) * D * G ^ (2 * t) * D).trace :=
    ⟨_, fun t => rfl⟩
  have hφX : ∀ t, φ t = frobInner (G ^ (m - t) * D * G ^ t) (G ^ (m - t) * D * G ^ t) := by
    intro t
    rw [hφ, t2_frobInner_sandwich hG hD, show m - t + (m - t) = 2 * (m - t) by omega,
      show t + t = 2 * t by omega]
  have h0 : ∀ t, 0 ≤ φ t := fun t => by rw [hφX]; exact frobInner_self_nonneg _
  have hconv : ∀ t, 0 < t → t < m → φ t ^ 2 ≤ φ (t - 1) * φ (t + 1) := by
    intro t ht htm
    have e : φ t = frobInner (G ^ (m - (t - 1)) * D * G ^ (t - 1))
        (G ^ (m - (t + 1)) * D * G ^ (t + 1)) := by
      rw [hφ, t2_frobInner_sandwich hG hD, show m - (t - 1) + (m - (t + 1)) = 2 * (m - t) by omega,
        show t - 1 + (t + 1) = 2 * t by omega]
    rw [e, hφX (t - 1), hφX (t + 1)]
    exact frobInner_sq_le_self_mul_self _ _
  have hm : φ m = φ 0 := by
    rw [hφ, hφ]
    simp only [Nat.sub_self, Nat.sub_zero, mul_zero, pow_zero, Matrix.one_mul, Matrix.mul_one]
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
  have key := pow_le_of_logConvex φ h0 hconv ha
  rw [hm, ← pow_add, Nat.sub_add_cancel ha] at key
  have hle : φ a ≤ φ 0 := by
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · obtain rfl : a = 0 := by omega
      exact le_rfl
    · exact le_of_pow_le_pow_left₀ (by omega) (h0 0) key
  have h00 : φ 0 = (G ^ (2 * m) * D ^ 2).trace := by
    rw [hφ]
    simp only [Nat.sub_zero, mul_zero, pow_zero, Matrix.mul_one, sq, Matrix.mul_assoc]
  calc (G ^ (2 * (m - a)) * D * G ^ (2 * a) * D).trace = φ a := (hφ a).symm
    _ ≤ φ 0 := hle
    _ = _ := h00

/-- Row-wise Cauchy–Schwarz: `|X y|² ≤ ⟨X, X⟩ |y|²`. -/
private theorem t2_mulVec_sq_sum_le {d : ℕ} (X : Mat d) (y : Fin d → ℝ) :
    ∑ i, (X *ᵥ y) i ^ 2 ≤ frobInner X X * ∑ i, y i ^ 2 := by
  have he (i : Fin d) : (X *ᵥ y) i ^ 2 ≤ (∑ j, X i j ^ 2) * ∑ j, y j ^ 2 := by
    simpa only [Matrix.mulVec, dotProduct] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d)) (X i) y
  calc ∑ i, (X *ᵥ y) i ^ 2 ≤ ∑ i, (∑ j, X i j ^ 2) * ∑ j, y j ^ 2 :=
        Finset.sum_le_sum fun i _ => he i
    _ = frobInner X X * ∑ j, y j ^ 2 := by
        rw [← Finset.sum_mul, frobInner_eq_sum]
        simp only [sq]

/-- The operator norm is at most the Frobenius norm: `‖X‖² ≤ ⟨X, X⟩`. -/
private theorem t2_opNorm_sq_le_frobInner {d : ℕ} (X : Mat d) : ‖X‖ ^ 2 ≤ frobInner X X := by
  have hF := frobInner_self_nonneg X
  have hle : ‖X‖ ≤ Real.sqrt (frobInner X X) := by
    rw [Matrix.cstar_norm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
    rw [mul_pow, Real.sq_sqrt hF, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simpa only [Matrix.ofLp_toEuclideanCLM] using t2_mulVec_sq_sum_le X (WithLp.ofLp x)
  calc ‖X‖ ^ 2 ≤ Real.sqrt (frobInner X X) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = frobInner X X := Real.sq_sqrt hF

/-- For symmetric `G`, `‖G‖^(2^(p+1)) ≤ Tr G^(2^(p+1))`. -/
theorem opNorm_pow_le_trace {d : ℕ} {G : Mat d} (hG : G.IsSymm) (p : ℕ) :
    ‖G‖ ^ (2 ^ (p + 1)) ≤ (G ^ (2 ^ (p + 1))).trace := by
  have hsa : IsSelfAdjoint G := (Matrix.isHermitian_iff_isSymm.mpr hG).isSelfAdjoint
  have hnorm : ‖G ^ 2 ^ p‖ = ‖G‖ ^ 2 ^ p := hsa.norm_pow_two_pow p
  have hXs : (G ^ 2 ^ p)ᵀ = G ^ 2 ^ p := by rw [Matrix.transpose_pow, hG.eq]
  calc ‖G‖ ^ (2 ^ (p + 1)) = ‖G ^ 2 ^ p‖ ^ 2 := by rw [hnorm, pow_succ, pow_mul]
    _ ≤ frobInner (G ^ 2 ^ p) (G ^ 2 ^ p) := t2_opNorm_sq_le_frobInner _
    _ = (G ^ (2 ^ (p + 1))).trace := by
        rw [frobInner, hXs, ← pow_add, show 2 ^ p + 2 ^ p = 2 ^ (p + 1) by ring]

/-! ### Helpers for `frob_pow_add_sub_pow_le` -/

theorem t3_frob_add_le_two {d : ℕ} (A B : Mat d) :
    frobInner (A + B) (A + B) ≤ 2 * frobInner A A + 2 * frobInner B B := by
  simp only [frobInner_eq_sum, Matrix.add_apply]
  calc
    _ ≤ ∑ i, ∑ j, (2 * (A i j * A i j) + 2 * (B i j * B i j)) :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => by
        nlinarith [sq_nonneg (A i j - B i j)]))
    _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]

private theorem t3_frob_mul_le {d : ℕ} (X Y : Mat d) :
    frobInner (X * Y) (X * Y) ≤ frobInner X X * frobInner Y Y := by
  rw [frob_eq_sum_column_energy (X * Y), frob_eq_sum_column_energy Y, Finset.mul_sum]
  refine Finset.sum_le_sum (fun j _ => ?_)
  rw [← Matrix.mulVec_mulVec]
  exact matrix_mulVec_energy_le_frob X _

private theorem t3_frob_opNorm_mul_le {d : ℕ} (G X : Mat d) :
    frobInner (G * X) (G * X) ≤ ‖G‖ ^ 2 * frobInner X X := by
  rw [frob_eq_sum_column_energy (G * X), frob_eq_sum_column_energy X, Finset.mul_sum]
  refine Finset.sum_le_sum (fun j _ => ?_)
  rw [← Matrix.mulVec_mulVec]
  exact dotProduct_mulVec_self_le_l2_opNorm G _

private theorem t3_frob_transpose {d : ℕ} (X : Mat d) :
    frobInner Xᵀ Xᵀ = frobInner X X := by
  simp only [frobInner, Matrix.transpose_transpose]
  exact Matrix.trace_mul_comm _ _

private theorem t3_frob_mul_opNorm_le {d : ℕ} {G : Mat d} (hG : G.IsSymm) (X : Mat d) :
    frobInner (X * G) (X * G) ≤ frobInner X X * ‖G‖ ^ 2 := by
  calc frobInner (X * G) (X * G) = frobInner (G * Xᵀ) (G * Xᵀ) := by
        rw [← t3_frob_transpose (X * G), Matrix.transpose_mul, hG.eq]
    _ ≤ ‖G‖ ^ 2 * frobInner Xᵀ Xᵀ := t3_frob_opNorm_mul_le G Xᵀ
    _ = frobInner X X * ‖G‖ ^ 2 := by rw [t3_frob_transpose, mul_comm]

private theorem t3_sqrt_frob_add_le {d : ℕ} (X Y : Mat d) :
    Real.sqrt (frobInner (X + Y) (X + Y)) ≤
      Real.sqrt (frobInner X X) + Real.sqrt (frobInner Y Y) := by
  have hX := frobInner_self_nonneg X
  have hY := frobInner_self_nonneg Y
  have hcs : frobInner X Y ≤ Real.sqrt (frobInner X X) * Real.sqrt (frobInner Y Y) := by
    rw [← Real.sqrt_mul hX]
    exact (le_abs_self _).trans (Real.abs_le_sqrt (frobInner_sq_le_self_mul_self X Y))
  have hexp : frobInner (X + Y) (X + Y) =
      frobInner X X + 2 * frobInner X Y + frobInner Y Y := by
    rw [frobInner_add_left, frobInner_add_right, frobInner_add_right, frobInner_comm Y X]
    ring
  rw [Real.sqrt_le_left (by positivity), hexp, add_sq, Real.sq_sqrt hX, Real.sq_sqrt hY]
  linarith

private theorem t3_sqrt_frob_opNorm_mul_le {d : ℕ} (G X : Mat d) :
    Real.sqrt (frobInner (G * X) (G * X)) ≤ ‖G‖ * Real.sqrt (frobInner X X) := by
  calc Real.sqrt (frobInner (G * X) (G * X)) ≤ Real.sqrt (‖G‖ ^ 2 * frobInner X X) :=
        Real.sqrt_le_sqrt (t3_frob_opNorm_mul_le G X)
    _ = ‖G‖ * Real.sqrt (frobInner X X) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

private theorem t3_sqrt_frob_mul_le {d : ℕ} (X Y : Mat d) :
    Real.sqrt (frobInner (X * Y) (X * Y)) ≤
      Real.sqrt (frobInner X X) * Real.sqrt (frobInner Y Y) := by
  rw [← Real.sqrt_mul (frobInner_self_nonneg X)]
  exact Real.sqrt_le_sqrt (t3_frob_mul_le X Y)

private theorem t3_sqrt_frob_mul_opNorm_le {d : ℕ} {G : Mat d} (hG : G.IsSymm) (X : Mat d) :
    Real.sqrt (frobInner (X * G) (X * G)) ≤ Real.sqrt (frobInner X X) * ‖G‖ := by
  calc Real.sqrt (frobInner (X * G) (X * G)) ≤ Real.sqrt (frobInner X X * ‖G‖ ^ 2) :=
        Real.sqrt_le_sqrt (t3_frob_mul_opNorm_le hG X)
    _ = Real.sqrt (frobInner X X) * ‖G‖ := by
        rw [Real.sqrt_mul (frobInner_self_nonneg X), Real.sqrt_sq (norm_nonneg _)]

/-- `(x + y)^(k+1) - x^(k+1) - (k+1) x^k y` is the part of the binomial expansion with at least two
factors `y`. -/
private theorem t3_binomial_tail (x y : ℝ) (k : ℕ) :
    (x + y) ^ (k + 1) - x ^ (k + 1) - ((k : ℝ) + 1) * x ^ k * y =
      ∑ j ∈ Finset.Icc 2 (k + 1), y ^ j * x ^ (k + 1 - j) * ((k + 1).choose j : ℝ) := by
  rw [add_comm x y, add_pow, ← Finset.sum_range_add_sum_Ico _ (show 2 ≤ k + 1 + 1 by omega),
    Finset.Ico_add_one_right_eq_Icc]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, Nat.cast_add,
    one_mul, mul_one, zero_add]
  ring

/-- The Frobenius norm of `G^t D G^s` is a sandwiched trace. -/
private theorem t3_frob_sandwich {d : ℕ} {G D : Mat d} (hG : G.IsSymm) (hD : D.IsSymm)
    (t s : ℕ) :
    frobInner (G ^ t * D * G ^ s) (G ^ t * D * G ^ s) =
      (G ^ (2 * s) * D * G ^ (2 * t) * D).trace := by
  have h1 : (G ^ t * D * G ^ s)ᵀ * (G ^ t * D * G ^ s) =
      G ^ s * (D * G ^ (2 * t) * D * G ^ s) := by
    simp only [Matrix.transpose_mul, Matrix.transpose_pow, hG.eq, hD.eq, two_mul, pow_add,
      mul_assoc]
  have h2 : G ^ (2 * s) * D * G ^ (2 * t) * D = G ^ (2 * s) * (D * G ^ (2 * t) * D) := by
    simp only [mul_assoc]
  rw [frobInner, h1, h2, Matrix.trace_mul_comm (G ^ s), Matrix.trace_mul_comm (G ^ (2 * s)),
    two_mul s, pow_add]
  simp only [mul_assoc]

/-- The power difference splits into its one-delta part, controlled by `Tr(G^(2(n-1)) D²)`, and
the terms with at least two deltas. -/
theorem frob_pow_add_sub_pow_le {d : ℕ} {G D : Mat d} (hG : G.IsSymm) (hD : D.IsSymm) {n : ℕ}
    (hn : 1 ≤ n) :
    frobInner ((G + D) ^ n - G ^ n) ((G + D) ^ n - G ^ n) ≤
      2 * (n : ℝ) ^ 2 * (G ^ (2 * (n - 1)) * D ^ 2).trace +
        2 * (n : ℝ) * 4 ^ n * ∑ j ∈ Finset.Icc 2 n, ‖G‖ ^ (2 * (n - j)) * frobInner D D ^ j := by
  -- `f` is the Frobenius norm
  obtain ⟨f, hf⟩ : ∃ f : Mat d → ℝ, ∀ X, f X = Real.sqrt (frobInner X X) :=
    ⟨_, fun _ => rfl⟩
  have hf0 : ∀ X, 0 ≤ f X := fun X => by rw [hf]; exact Real.sqrt_nonneg _
  have hfsq : ∀ X, f X ^ 2 = frobInner X X := fun X => by
    rw [hf]; exact Real.sq_sqrt (frobInner_self_nonneg X)
  have hfadd : ∀ X Y, f (X + Y) ≤ f X + f Y := fun X Y => by
    simp only [hf]; exact t3_sqrt_frob_add_le X Y
  have hfGl : ∀ X, f (G * X) ≤ ‖G‖ * f X := fun X => by
    simp only [hf]; exact t3_sqrt_frob_opNorm_mul_le G X
  have hfmul : ∀ X Y, f (X * Y) ≤ f X * f Y := fun X Y => by
    simp only [hf]; exact t3_sqrt_frob_mul_le X Y
  have hfGr : ∀ X, f (X * G) ≤ f X * ‖G‖ := fun X => by
    simp only [hf]; exact t3_sqrt_frob_mul_opNorm_le hG X
  have hfzero : f 0 = 0 := by rw [hf, frobInner_zero_left, Real.sqrt_zero]
  -- the power difference `P`, its one-delta part `L`, and their recurrences
  obtain ⟨P, hP⟩ : ∃ P : ℕ → Mat d, ∀ k, P k = (G + D) ^ k - G ^ k := ⟨_, fun _ => rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ℕ → Mat d, ∀ k,
      L k = ∑ t ∈ Finset.range k, G ^ t * D * G ^ (k - 1 - t) := ⟨_, fun _ => rfl⟩
  have hPrec : ∀ k, P (k + 1) = G * P k + D * P k + D * G ^ k := by
    intro k
    rw [hP, hP, pow_succ', pow_succ', add_mul, mul_sub, mul_sub]
    abel
  have hLrec : ∀ k, L (k + 1) = G * L k + D * G ^ k := by
    intro k
    rw [hL, hL, Finset.sum_range_succ', Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl (fun t _ => ?_)
      rw [show k + 1 - 1 - (t + 1) = k - 1 - t by omega, pow_succ']
      simp only [mul_assoc]
    · simp
  have hRrec : ∀ k, P (k + 1) - L (k + 1) = G * (P k - L k) + D * P k := by
    intro k
    rw [hPrec, hLrec, mul_sub]
    abel
  -- norm bounds along the recurrences
  have hDG : ∀ k : ℕ, f (D * G ^ k) ≤ f D * ‖G‖ ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc f (D * G ^ (k + 1)) = f (D * G ^ k * G) := by rw [pow_succ, mul_assoc]
        _ ≤ f (D * G ^ k) * ‖G‖ := hfGr _
        _ ≤ (f D * ‖G‖ ^ k) * ‖G‖ := mul_le_mul_of_nonneg_right ih (norm_nonneg _)
        _ = f D * ‖G‖ ^ (k + 1) := by rw [pow_succ]; ring
  have hPb : ∀ k : ℕ, f (P k) ≤ (‖G‖ + f D) ^ k - ‖G‖ ^ k := by
    intro k
    induction k with
    | zero => rw [hP]; simp [hfzero]
    | succ k ih =>
      rw [hPrec]
      have h1 := hfadd (G * P k + D * P k) (D * G ^ k)
      have h2 := hfadd (G * P k) (D * P k)
      have h3 := hfGl (P k)
      have h4 := hfmul D (P k)
      have h5 := hDG k
      have h6 := mul_le_mul_of_nonneg_left ih (norm_nonneg G)
      have h7 := mul_le_mul_of_nonneg_left ih (hf0 D)
      have e : (‖G‖ + f D) ^ (k + 1) - ‖G‖ ^ (k + 1) =
          ‖G‖ * ((‖G‖ + f D) ^ k - ‖G‖ ^ k) + f D * ((‖G‖ + f D) ^ k - ‖G‖ ^ k) +
            f D * ‖G‖ ^ k := by ring
      rw [e]
      linarith
  have hRb : ∀ k : ℕ, f (P (k + 1) - L (k + 1)) ≤
      (‖G‖ + f D) ^ (k + 1) - ‖G‖ ^ (k + 1) - ((k : ℝ) + 1) * ‖G‖ ^ k * f D := by
    intro k
    induction k with
    | zero =>
      have h0 : P (0 + 1) - L (0 + 1) = 0 := by
        rw [hP, hL]; simp
      rw [h0, hfzero]
      simp
    | succ k ih =>
      rw [hRrec]
      have h1 := hfadd (G * (P (k + 1) - L (k + 1))) (D * P (k + 1))
      have h2 := hfGl (P (k + 1) - L (k + 1))
      have h3 := hfmul D (P (k + 1))
      have h4 := mul_le_mul_of_nonneg_left ih (norm_nonneg G)
      have h5 := mul_le_mul_of_nonneg_left (hPb (k + 1)) (hf0 D)
      have e : (‖G‖ + f D) ^ (k + 1 + 1) - ‖G‖ ^ (k + 1 + 1) -
          (((k + 1 : ℕ) : ℝ) + 1) * ‖G‖ ^ (k + 1) * f D =
          ‖G‖ * ((‖G‖ + f D) ^ (k + 1) - ‖G‖ ^ (k + 1) - ((k : ℝ) + 1) * ‖G‖ ^ k * f D) +
            f D * ((‖G‖ + f D) ^ (k + 1) - ‖G‖ ^ (k + 1)) := by push_cast; ring
      rw [e]
      linarith
  -- the one-delta part
  have hLF : frobInner (L n) (L n) ≤ (n : ℝ) ^ 2 * (G ^ (2 * (n - 1)) * D ^ 2).trace := by
    have hterm : ∀ t ∈ Finset.range n,
        frobInner (G ^ t * D * G ^ (n - 1 - t)) (G ^ t * D * G ^ (n - 1 - t)) ≤
          (G ^ (2 * (n - 1)) * D ^ 2).trace := by
      intro t ht
      rw [t3_frob_sandwich hG hD]
      exact trace_sandwich_le hG hD (by rw [Finset.mem_range] at ht; omega)
    have hT0 : 0 ≤ (G ^ (2 * (n - 1)) * D ^ 2).trace :=
      (frobInner_self_nonneg _).trans (hterm 0 (Finset.mem_range.mpr (by omega)))
    have hsub : f (L n) ≤ ∑ t ∈ Finset.range n, f (G ^ t * D * G ^ (n - 1 - t)) := by
      rw [hL]
      exact Finset.le_sum_of_subadditive f hfzero.le hfadd _ _
    have hsum : ∑ t ∈ Finset.range n, f (G ^ t * D * G ^ (n - 1 - t)) ≤
        (n : ℝ) * Real.sqrt ((G ^ (2 * (n - 1)) * D ^ 2).trace) := by
      calc _ ≤ ∑ t ∈ Finset.range n, Real.sqrt ((G ^ (2 * (n - 1)) * D ^ 2).trace) :=
            Finset.sum_le_sum (fun t ht => by rw [hf]; exact Real.sqrt_le_sqrt (hterm t ht))
        _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [← hfsq (L n)]
    calc f (L n) ^ 2 ≤ ((n : ℝ) * Real.sqrt ((G ^ (2 * (n - 1)) * D ^ 2).trace)) ^ 2 :=
          pow_le_pow_left₀ (hf0 _) (hsub.trans hsum) 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt hT0]
  -- the terms with at least two deltas
  have hRF : frobInner (P n - L n) (P n - L n) ≤
      (n : ℝ) * 4 ^ n * ∑ j ∈ Finset.Icc 2 n, ‖G‖ ^ (2 * (n - j)) * frobInner D D ^ j := by
    have h1 : f (P n - L n) ≤
        ∑ j ∈ Finset.Icc 2 n, f D ^ j * ‖G‖ ^ (n - j) * (n.choose j : ℝ) := by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      rw [← t3_binomial_tail]
      exact hRb k
    have hterm : ∀ j : ℕ, (f D ^ j * ‖G‖ ^ (n - j) * (n.choose j : ℝ)) ^ 2 ≤
        4 ^ n * (‖G‖ ^ (2 * (n - j)) * frobInner D D ^ j) := by
      intro j
      have hc : (n.choose j : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.choose_le_two_pow n j
      have hc2 : (n.choose j : ℝ) ^ 2 ≤ 4 ^ n := by
        calc (n.choose j : ℝ) ^ 2 ≤ (2 ^ n) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hc 2
          _ = 4 ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have e : (f D ^ j * ‖G‖ ^ (n - j) * (n.choose j : ℝ)) ^ 2 =
          (n.choose j : ℝ) ^ 2 * (‖G‖ ^ (2 * (n - j)) * frobInner D D ^ j) := by
        rw [← hfsq D]; ring
      rw [e]
      exact mul_le_mul_of_nonneg_right hc2
        (mul_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (frobInner_self_nonneg D) _))
    have hS0 : 0 ≤ ∑ j ∈ Finset.Icc 2 n, ‖G‖ ^ (2 * (n - j)) * frobInner D D ^ j :=
      Finset.sum_nonneg (fun j _ =>
        mul_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (frobInner_self_nonneg D) _))
    have hsq : ∑ j ∈ Finset.Icc 2 n, (f D ^ j * ‖G‖ ^ (n - j) * (n.choose j : ℝ)) ^ 2 ≤
        4 ^ n * ∑ j ∈ Finset.Icc 2 n, ‖G‖ ^ (2 * (n - j)) * frobInner D D ^ j := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum (fun j _ => hterm j)
    have hcard : ((Finset.Icc 2 n).card : ℝ) ≤ n := by
      rw [Nat.card_Icc]; exact_mod_cast (by omega : n + 1 - 2 ≤ n)
    rw [← hfsq (P n - L n)]
    calc f (P n - L n) ^ 2 ≤
          (∑ j ∈ Finset.Icc 2 n, f D ^ j * ‖G‖ ^ (n - j) * (n.choose j : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (hf0 _) h1 2
      _ ≤ ((Finset.Icc 2 n).card : ℝ) *
          ∑ j ∈ Finset.Icc 2 n, (f D ^ j * ‖G‖ ^ (n - j) * (n.choose j : ℝ)) ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ ≤ (n : ℝ) * (4 ^ n * ∑ j ∈ Finset.Icc 2 n, ‖G‖ ^ (2 * (n - j)) * frobInner D D ^ j) :=
          mul_le_mul hcard hsq (Finset.sum_nonneg (fun j _ => sq_nonneg _)) (Nat.cast_nonneg _)
      _ = _ := by ring
  -- combine
  have hsplit : (G + D) ^ n - G ^ n = L n + (P n - L n) := by
    rw [← hP]; abel
  rw [hsplit]
  have h := t3_frob_add_le_two (L n) (P n - L n)
  linarith

/-! ## One row -/

/-! ## One row -/

/-- Even Frobenius moments of the row delta: with `a = d·zᵀCz/(8192 + Tr C)` and `s = z ⬝ z`,
`‖D‖_F⁴ ≤ 12 (8192/(λd))⁴ (a⁸ + s⁸)`, and the Gaussian moments of `a` and `s` are bounded. -/
private theorem t4_frob_even_le_of_budget {d m : ℕ} (hd : 0 < d) (v0 : Fin m → Fin d → ℝ)
    (i : Fin m) (hzero : v0 i = 0) {lam : ℝ} (hlam : 0 < lam) {q : ℕ} (B : ℝ) (hB : 0 < B)
    (hnum : 0 < q → (12 * ((8192 : ℝ) / B) ^ 4) ^ q * 2 ^ (q - 1) *
      (4 * (8 * ((4 * q : ℕ) : ℝ) + 2) ^ (8 * q)) ≤ 1) :
    ∫ z, frobInner (ridgeRowDelta v0 i lam z) (ridgeRowDelta v0 i lam z) ^ (2 * q)
        ∂gaussianPoint d ≤ (B / (lam * d)) ^ (2 * (2 * q)) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq0
  · simp
  let C := ridgeResidual v0 lam
  let t : (Fin d → ℝ) → ℝ := fun z => (z ⬝ᵥ (C *ᵥ z)) / (8192 + C.trace)
  let s : (Fin d → ℝ) → ℝ := fun z => z ⬝ᵥ z
  let F : (Fin d → ℝ) → ℝ := fun z =>
    frobInner (ridgeRowDelta v0 i lam z) (ridgeRowDelta v0 i lam z)
  let K : ℝ := 8192 / lam
  let x : ℝ := B / (lam * d)
  let W : ℝ := 8192 / B * x
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := hdpos.ne'
  have hx : 0 < x := div_pos hB (mul_pos hlam hdpos)
  have hCs : C.IsSymm := ridgeResidual_isSymm v0 lam
  have ht : 0 ≤ C.trace := ridgeTrace_nonneg v0 hlam
  have he : frobInner C C ≤ C.trace := ridgeResidual_frob_le_trace v0 hlam
  have hWd : W * d = K := by
    simp only [W, x, K]
    field_simp
  have hpoint (z : Fin d → ℝ) :
      F z ^ 2 ≤ 12 * W ^ 4 * (((d : ℝ) * t z) ^ 8 + s z ^ 8) := by
    have h : F z ^ 2 ≤ 8 * K ^ 4 * (t z ^ 4 * s z ^ 4 + t z ^ 8 * (d : ℝ) ^ 2) :=
      ridgeRowDelta_frob_fourth_domination v0 i hzero hlam z
    have hKt : K * t z = W * ((d : ℝ) * t z) := by rw [← hWd]; ring
    have hdd : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 4 := pow_le_pow_right₀ hdR (by norm_num)
    have hab : ((d : ℝ) * t z) ^ 4 * s z ^ 4 ≤ (((d : ℝ) * t z) ^ 8 + s z ^ 8) / 2 := by
      nlinarith [sq_nonneg (((d : ℝ) * t z) ^ 4 - s z ^ 4)]
    have hs8 : 0 ≤ W ^ 4 * s z ^ 8 := by positivity
    calc F z ^ 2 ≤ 8 * K ^ 4 * (t z ^ 4 * s z ^ 4 + t z ^ 8 * (d : ℝ) ^ 2) := h
      _ = 8 * (K * t z) ^ 4 * (s z ^ 4 + t z ^ 4 * (d : ℝ) ^ 2) := by ring
      _ = 8 * W ^ 4 * ((d : ℝ) * t z) ^ 4 * (s z ^ 4 + t z ^ 4 * (d : ℝ) ^ 2) := by
        rw [hKt]; ring
      _ ≤ 8 * W ^ 4 * ((d : ℝ) * t z) ^ 4 * (s z ^ 4 + t z ^ 4 * (d : ℝ) ^ 4) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hdd (by positivity))) (by positivity)
      _ = 8 * W ^ 4 * (((d : ℝ) * t z) ^ 4 * s z ^ 4 + ((d : ℝ) * t z) ^ 8) := by ring
      _ ≤ 8 * W ^ 4 * ((((d : ℝ) * t z) ^ 8 + s z ^ 8) / 2 + ((d : ℝ) * t z) ^ 8) :=
        mul_le_mul_of_nonneg_left (add_le_add hab le_rfl) (by positivity)
      _ ≤ 12 * W ^ 4 * (((d : ℝ) * t z) ^ 8 + s z ^ 8) := by nlinarith [hs8]
  have hpoint2 (z : Fin d → ℝ) : F z ^ (2 * q) ≤
      (12 * W ^ 4) ^ q * 2 ^ (q - 1) * (((d : ℝ) * t z) ^ (8 * q) + s z ^ (8 * q)) := by
    have hA : 0 ≤ ((d : ℝ) * t z) ^ 8 := by positivity
    have hB : 0 ≤ s z ^ 8 := by positivity
    calc F z ^ (2 * q) = (F z ^ 2) ^ q := pow_mul _ _ _
      _ ≤ (12 * W ^ 4 * (((d : ℝ) * t z) ^ 8 + s z ^ 8)) ^ q :=
        pow_le_pow_left₀ (sq_nonneg _) (hpoint z) q
      _ = (12 * W ^ 4) ^ q * (((d : ℝ) * t z) ^ 8 + s z ^ 8) ^ q := mul_pow _ _ _
      _ ≤ (12 * W ^ 4) ^ q * (2 ^ (q - 1) * ((((d : ℝ) * t z) ^ 8) ^ q + (s z ^ 8) ^ q)) :=
        mul_le_mul_of_nonneg_left (add_pow_le hA hB q) (by positivity)
      _ = _ := by rw [← pow_mul, ← pow_mul]; ring
  have hTi : Integrable (fun z => ((d : ℝ) * t z) ^ (8 * q)) (gaussianPoint d) := by
    simp_rw [mul_pow]
    exact (GaussianRidgeMoments.integrable_normalized_gaussianPoint_quadratic_pow
      C 8192 (8 * q)).const_mul _
  have hSi : Integrable (fun z => s z ^ (8 * q)) (gaussianPoint d) :=
    GaussianRidgeMoments.integrable_gaussianPoint_squaredNorm_pow (8 * q)
  have hTb : ∫ z, ((d : ℝ) * t z) ^ (8 * q) ∂gaussianPoint d ≤
      2 * (8 * ((4 * q : ℕ) : ℝ) + 2) ^ (8 * q) := by
    have h := GaussianRidgeMoments.normalized_gaussianPoint_quadratic_pow_even_le C hCs ht he
      (by norm_num : (1 : ℝ) ≤ 8192) (4 * q)
    rw [show 2 * (4 * q) = 8 * q by ring] at h
    simp_rw [mul_pow]
    rw [integral_const_mul]
    calc (d : ℝ) ^ (8 * q) * ∫ z, t z ^ (8 * q) ∂gaussianPoint d
        ≤ (d : ℝ) ^ (8 * q) * (2 * ((8 * ((4 * q : ℕ) : ℝ) + 2) / d) ^ (8 * q)) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = 2 * ((d : ℝ) * ((8 * ((4 * q : ℕ) : ℝ) + 2) / d)) ^ (8 * q) := by
          rw [mul_pow]; ring
      _ = _ := by rw [mul_div_cancel₀ _ hd0]
  have hSb : ∫ z, s z ^ (8 * q) ∂gaussianPoint d ≤
      2 * (8 * ((4 * q : ℕ) : ℝ) + 2) ^ (8 * q) := by
    have h := GaussianRidgeMoments.integral_gaussianPoint_squaredNorm_even_le hd (4 * q)
    rwa [show 2 * (4 * q) = 8 * q by ring] at h
  have hint : Integrable (fun z => (12 * W ^ 4) ^ q * 2 ^ (q - 1) *
      (((d : ℝ) * t z) ^ (8 * q) + s z ^ (8 * q))) (gaussianPoint d) :=
    (hTi.add hSi).const_mul _
  have hi := integral_mono_of_nonneg
    (Filter.Eventually.of_forall (fun z => pow_nonneg (frobInner_self_nonneg
      (ridgeRowDelta v0 i lam z)) (2 * q))) hint (Filter.Eventually.of_forall hpoint2)
  rw [integral_const_mul, integral_add hTi hSi] at hi
  have hnum := hnum hq0
  calc ∫ z, frobInner (ridgeRowDelta v0 i lam z) (ridgeRowDelta v0 i lam z) ^ (2 * q)
        ∂gaussianPoint d
      ≤ (12 * W ^ 4) ^ q * 2 ^ (q - 1) * ((∫ z, ((d : ℝ) * t z) ^ (8 * q) ∂gaussianPoint d) +
          ∫ z, s z ^ (8 * q) ∂gaussianPoint d) := hi
    _ ≤ (12 * W ^ 4) ^ q * 2 ^ (q - 1) * (2 * (8 * ((4 * q : ℕ) : ℝ) + 2) ^ (8 * q) +
          2 * (8 * ((4 * q : ℕ) : ℝ) + 2) ^ (8 * q)) :=
        mul_le_mul_of_nonneg_left (add_le_add hTb hSb) (by positivity)
    _ = ((12 * ((8192 : ℝ) / B) ^ 4) ^ q * 2 ^ (q - 1) *
          (4 * (8 * ((4 * q : ℕ) : ℝ) + 2) ^ (8 * q))) * x ^ (4 * q) := by
        have key : ∀ y : ℝ, (12 * (8192 / B * y) ^ 4) ^ q * 2 ^ (q - 1) *
            (2 * (8 * ((4 * q : ℕ) : ℝ) + 2) ^ (8 * q) +
              2 * (8 * ((4 * q : ℕ) : ℝ) + 2) ^ (8 * q)) =
            ((12 * ((8192 : ℝ) / B) ^ 4) ^ q * 2 ^ (q - 1) *
              (4 * (8 * ((4 * q : ℕ) : ℝ) + 2) ^ (8 * q))) * y ^ (4 * q) := fun y => by ring
        exact key x
    _ ≤ 1 * x ^ (4 * q) := mul_le_mul_of_nonneg_right hnum (pow_pos hx _).le
    _ = x ^ (2 * (2 * q)) := by rw [one_mul, show 2 * (2 * q) = 4 * q by ring]

/-- Cauchy–Schwarz interpolates adjacent even Frobenius moments. -/
private theorem ridgeRowDelta_moment_of_even {d m : ℕ} (hd : 0 < d) (v0 : Fin m → Fin d → ℝ)
    (i : Fin m) {lam : ℝ} (hlam : 0 < lam) {j : ℕ} {B : ℝ} (hB : 0 < B)
    (heven : ∀ q, q ≤ (j+1)/2 →
      ∫ z, frobInner (ridgeRowDelta v0 i lam z) (ridgeRowDelta v0 i lam z) ^ (2*q)
          ∂gaussianPoint d ≤ (B / (lam*d))^(2*(2*q))) :
    ∫ z, frobInner (ridgeRowDelta v0 i lam z) (ridgeRowDelta v0 i lam z) ^ j ∂gaussianPoint d ≤
      (B / (lam * d)) ^ (2 * j) := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' j
  · exact heven k (by omega)
  · let F : (Fin d → ℝ) → ℝ := fun z =>
      frobInner (ridgeRowDelta v0 i lam z) (ridgeRowDelta v0 i lam z)
    have hFm : Measurable F :=
      measurable_frob_self (ridgeRowDelta v0 i lam) (measurable_ridgeRowDelta_entry v0 i lam)
    have hF0 (z : Fin d → ℝ) : 0 ≤ F z := frobInner_self_nonneg _
    have hF1 (z : Fin d → ℝ) : F z ≤ 32768 := ridgeRowDelta_frob_le v0 i hlam z
    have hpowb (p : ℕ) (z : Fin d → ℝ) : |F z ^ p| ≤ (32768 : ℝ) ^ p := by
      rw [abs_of_nonneg (pow_nonneg (hF0 z) p)]
      exact pow_le_pow_left₀ (hF0 z) (hF1 z) p
    have h1 := heven k (by omega)
    have h2 := heven (k+1) (by omega)
    have hff : Integrable (fun z => (F z ^ k) ^ 2) (gaussianPoint d) :=
      integrable_bounded_sq (hFm.pow_const k) (hpowb k)
    have hgg : Integrable (fun z => (F z ^ (k + 1)) ^ 2) (gaussianPoint d) :=
      integrable_bounded_sq (hFm.pow_const (k + 1)) (hpowb (k + 1))
    have hfg : Integrable (fun z => F z ^ k * F z ^ (k + 1)) (gaussianPoint d) :=
      integrable_bounded ((hFm.pow_const k).mul (hFm.pow_const (k + 1)))
        (B := (32768 : ℝ) ^ k * 32768 ^ (k + 1)) (fun z => by
          rw [abs_mul]
          exact mul_le_mul (hpowb k z) (hpowb (k + 1) z) (abs_nonneg _) (by positivity))
    have hf : ∫ z, (F z ^ k) ^ 2 ∂gaussianPoint d ≤
        (B / (lam * d)) ^ (2 * (2 * k)) := by
      have e : (fun z => (F z ^ k) ^ 2) = fun z => F z ^ (2 * k) := by
        funext z; ring
      rw [e]; exact h1
    have hg : ∫ z, (F z ^ (k + 1)) ^ 2 ∂gaussianPoint d ≤
        (B / (lam * d)) ^ (2 * (2 * (k + 1))) := by
      have e : (fun z => (F z ^ (k + 1)) ^ 2) = fun z => F z ^ (2 * (k + 1)) := by
        funext z; ring
      rw [e]; exact h2
    have e : (fun z => F z ^ (2 * k + 1)) = fun z => F z ^ k * F z ^ (k + 1) := by
      funext z; ring
    show ∫ z, F z ^ (2 * k + 1) ∂gaussianPoint d ≤ _
    rw [e]
    exact GaussianRidgeMoments.integral_mul_le_of_square_bounds (fun z => F z ^ k)
      (fun z => F z ^ (k + 1)) hff hgg hfg hf hg (by positivity) (by positivity)
      (le_of_eq (by ring))

/-- For orders up to sixteen the single numerical Frobenius constant is explicit. -/
theorem integral_ridgeRowDelta_frob_pow_le {d m : ℕ} (hd : 0 < d) (v0 : Fin m → Fin d → ℝ)
    (i : Fin m) (hzero : v0 i = 0) {lam : ℝ} (hlam : 0 < lam) {j : ℕ} (hj : j ≤ 8) :
    ∫ z, frobInner (ridgeRowDelta v0 i lam z) (ridgeRowDelta v0 i lam z) ^ j ∂gaussianPoint d ≤
      ((10 : ℝ) ^ 9 / (lam * d)) ^ (2 * j) := by
  refine ridgeRowDelta_moment_of_even hd v0 i hlam (by norm_num) (fun q hq => ?_)
  apply t4_frob_even_le_of_budget hd v0 i hzero hlam _ (by norm_num)
  intro hqpos
  have hh : q ≤ 4 := by omega
  interval_cases q <;> norm_num

/-- All Frobenius row-delta moments up to any given fixed order share a dimension-free base. -/
theorem integral_ridgeRowDelta_frob_pow_le_all (n : ℕ) : ∃ B : ℝ, 1 ≤ B ∧
    ∀ {d m : ℕ}, 0 < d → ∀ (v0 : Fin m → Fin d → ℝ) (i : Fin m), v0 i = 0 →
      ∀ {lam : ℝ}, 0 < lam → ∀ j ≤ n,
      ∫ z, frobInner (ridgeRowDelta v0 i lam z) (ridgeRowDelta v0 i lam z) ^ j ∂gaussianPoint d ≤
        (B/(lam*d))^(2*j) := by
  let U : ℝ := 32*(n:ℝ)+2
  let B := 8192*4*U^2
  have hU : 1 ≤ U := by dsimp [U]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hU0 : 0 < U := by linarith
  have hB : 1 ≤ B := by dsimp [B]; nlinarith [one_le_pow₀ hU (n := 2)]
  refine ⟨B,hB,?_⟩
  intro d m hd v0 i hz lam hlam j hj
  apply ridgeRowDelta_moment_of_even hd v0 i hlam (zero_lt_one.trans_le hB)
  intro q hq
  apply t4_frob_even_le_of_budget hd v0 i hz hlam B (zero_lt_one.trans_le hB)
  intro hqpos
  have hqn : (q:ℝ) ≤ n := by exact_mod_cast (show q ≤ n by omega)
  have hA : 0 ≤ 12*((8192:ℝ)/B)^4 := by positivity
  have h0 : (0:ℝ) ≤ 8*((4*q : ℕ):ℝ)+2 := by positivity
  have hle : 8*((4*q : ℕ):ℝ)+2 ≤ U := by dsimp [U]; push_cast; linarith
  have hscalar : 12*((8192:ℝ)/B)^4 * 2 * (4*U^8) ≤ 1 := by
    dsimp [B]; field_simp; nlinarith [pow_pos hU0 8]
  calc
    _ ≤ (12*((8192:ℝ)/B)^4)^q * (2:ℝ)^q * (4^q * U^(8*q)) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (pow_nonneg hA _)
      · exact mul_le_mul (le_self_pow₀ (by norm_num) hqpos.ne')
          (pow_le_pow_left₀ h0 hle _) (by positivity) (by positivity)
      · positivity
      · positivity
    _ = (12*((8192:ℝ)/B)^4 * 2 * (4*U^8))^q := by simp only [mul_pow, pow_mul]
    _ ≤ 1 := pow_le_one₀ (by positivity) hscalar

/-- One row's contribution to the variance of `Ŷⁿ`. -/
private theorem rowDelta_pow_diff_of_moments {d m : ℕ} (hd : 0 < d) (v0 : Fin m → Fin d → ℝ)
    (i : Fin m) (hzero : v0 i = 0) {lam : ℝ} (hlam : 0 < lam) {n : ℕ} (hn : 1 ≤ n)
    (B : ℝ) (hmoment : ∀ j ∈ Finset.Icc 2 n,
        ∫ z, frobInner (ridgeRowDelta v0 i lam z) (ridgeRowDelta v0 i lam z) ^ j ∂gaussianPoint d ≤
          (B / (lam*d))^(2*j)) :
    ∫ z, frobInner (cappedRidgeResidual (Function.update v0 i z) lam ^ n -
        cappedRidgeResidual v0 lam ^ n) (cappedRidgeResidual (Function.update v0 i z) lam ^ n -
        cappedRidgeResidual v0 lam ^ n) ∂gaussianPoint d ≤
      2 * (n : ℝ) ^ 2 * ((10 : ℝ) ^ 16 / (lam ^ 2 * (d : ℝ) ^ 3)) *
          (cappedRidgeResidual v0 lam ^ (2 * (n - 1))).trace +
        2 * (n : ℝ) * 4 ^ n * ∑ j ∈ Finset.Icc 2 n,
          ‖cappedRidgeResidual v0 lam‖ ^ (2 * (n - j)) * (B / (lam * d)) ^ (2 * j) := by
  let G := cappedRidgeResidual v0 lam
  let D := ridgeRowDelta v0 i lam
  let F : (Fin d → ℝ) → ℝ := fun z => frobInner (D z) (D z)
  let M := G ^ (2 * (n - 1))
  let τ : ℝ := (10 : ℝ) ^ 16 / (lam ^ 2 * (d : ℝ) ^ 3)
  have hGs : G.IsSymm := cappedRidgeResidual_isSymm v0 lam
  have hDs (z : Fin d → ℝ) : (D z).IsSymm := ridgeRowDelta_isSymm v0 i lam z
  have hDm (a b : Fin d) : Measurable (fun z => D z a b) :=
    measurable_ridgeRowDelta_entry v0 i lam a b
  have hGb (a b : Fin d) : |G a b| ≤ 128 := cappedRidgeResidual_entry_abs_le v0 hlam a b
  have hDb (z : Fin d → ℝ) (a b : Fin d) : |D z a b| ≤ 256 := by
    change |cappedRidgeResidual (Function.update v0 i z) lam a b -
      cappedRidgeResidual v0 lam a b| ≤ _
    exact (abs_sub _ _).trans ((add_le_add
      (cappedRidgeResidual_entry_abs_le _ hlam a b)
      (cappedRidgeResidual_entry_abs_le _ hlam a b)).trans_eq (by norm_num))
  have hupd (z : Fin d → ℝ) :
      cappedRidgeResidual (Function.update v0 i z) lam =
        cappedRidgeResidual v0 lam + ridgeRowDelta v0 i lam z := by
    unfold ridgeRowDelta
    abel
  -- the pointwise power-difference bound
  have hpt (z : Fin d → ℝ) :
      frobInner (cappedRidgeResidual (Function.update v0 i z) lam ^ n - G ^ n)
          (cappedRidgeResidual (Function.update v0 i z) lam ^ n - G ^ n) ≤
        2 * (n : ℝ) ^ 2 * (M * D z ^ 2).trace +
          2 * (n : ℝ) * 4 ^ n * ∑ j ∈ Finset.Icc 2 n, ‖G‖ ^ (2 * (n - j)) * F z ^ j := by
    rw [hupd z]
    exact frob_pow_add_sub_pow_le hGs (hDs z) hn
  -- integrability of the dominating terms
  have hFm : Measurable F := measurable_frob_self D hDm
  have hFi (j : ℕ) : Integrable (fun z => F z ^ j) (gaussianPoint d) :=
    integrable_bounded (hFm.pow_const j) (B := (32768 : ℝ) ^ j) (fun z => by
      have hF0 : 0 ≤ F z := frobInner_self_nonneg _
      have hF1 : F z ≤ 32768 := ridgeRowDelta_frob_le v0 i hlam z
      rw [abs_of_nonneg (pow_nonneg hF0 j)]
      exact pow_le_pow_left₀ hF0 hF1 j)
  have hMb (a b : Fin d) : |M a b| ≤ ((d : ℝ) * 128 + 1) ^ (2 * (n - 1)) :=
    matrix_power_abs_le (by norm_num) hGb _ a b
  have hD2b (z : Fin d → ℝ) (a b : Fin d) : |(D z ^ 2) a b| ≤ ((d : ℝ) * 256 + 1) ^ 2 :=
    matrix_power_abs_le (by norm_num) (hDb z) 2 a b
  have htrm : Measurable (fun z => (M * D z ^ 2).trace) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    exact Finset.measurable_fun_sum _ (fun a _ => Finset.measurable_fun_sum _
      (fun b _ => (measurable_matrix_power_entries D hDm 2 b a).const_mul _))
  have htri : Integrable (fun z => (M * D z ^ 2).trace) (gaussianPoint d) :=
    integrable_bounded htrm (fun z => matrix_trace_abs_le
      (matrix_mul_abs_le hMb (hD2b z) (by positivity) (by positivity)))
  have hsumi : Integrable (fun z => ∑ j ∈ Finset.Icc 2 n, ‖G‖ ^ (2 * (n - j)) * F z ^ j)
      (gaussianPoint d) :=
    integrable_finsetSum _ (fun j _ => (hFi j).const_mul (‖G‖ ^ (2 * (n - j))))
  have hint : Integrable (fun z => 2 * (n : ℝ) ^ 2 * (M * D z ^ 2).trace +
      2 * (n : ℝ) * 4 ^ n * ∑ j ∈ Finset.Icc 2 n, ‖G‖ ^ (2 * (n - j)) * F z ^ j)
      (gaussianPoint d) :=
    (htri.const_mul _).add (hsumi.const_mul _)
  have hi := integral_mono_of_nonneg
    (Filter.Eventually.of_forall (fun z => frobInner_self_nonneg
      (cappedRidgeResidual (Function.update v0 i z) lam ^ n - G ^ n))) hint
    (Filter.Eventually.of_forall hpt)
  rw [integral_add (htri.const_mul (2 * (n : ℝ) ^ 2)) (hsumi.const_mul (2 * (n : ℝ) * 4 ^ n)),
    integral_const_mul, integral_const_mul,
    integral_finsetSum (Finset.Icc 2 n) (fun j _ => (hFi j).const_mul (‖G‖ ^ (2 * (n - j))))]
    at hi
  simp only [integral_const_mul] at hi
  -- the one-delta part
  have hcross : ∫ z, (M * D z ^ 2).trace ∂gaussianPoint d ≤ τ * M.trace := by
    have h := integral_cross_trace_le_of_directional (μ := gaussianPoint d) (G ^ (n - 1)) D
      (hGs.pow (n - 1)) hDs hDm (((d : ℝ) * 128 + 1) ^ (n - 1)) 256 (by positivity)
      (by norm_num) (matrix_power_abs_le (by norm_num) hGb (n - 1)) hDb τ
      (integral_ridgeRowDelta_directional_le hd v0 i hzero hlam)
    have hM : (G ^ (n - 1)) ^ 2 = M := (pow_mul' G 2 (n - 1)).symm
    have hfr : frobInner (G ^ (n - 1)) (G ^ (n - 1)) = M.trace := by
      rw [frobInner, Matrix.transpose_pow, hGs.eq, ← pow_add, ← two_mul]
    rw [hM, hfr] at h
    exact h
  have hfirst : 2 * (n : ℝ) ^ 2 * ∫ z, (M * D z ^ 2).trace ∂gaussianPoint d ≤
      2 * (n : ℝ) ^ 2 * τ * M.trace := by
    calc 2 * (n : ℝ) ^ 2 * ∫ z, (M * D z ^ 2).trace ∂gaussianPoint d
        ≤ 2 * (n : ℝ) ^ 2 * (τ * M.trace) := mul_le_mul_of_nonneg_left hcross (by positivity)
      _ = 2 * (n : ℝ) ^ 2 * τ * M.trace := by ring
  -- the parts with at least two deltas
  have hmom (j : ℕ) (hj : j ∈ Finset.Icc 2 n) :
      ∫ z, F z ^ j ∂gaussianPoint d ≤ (B / (lam * d)) ^ (2 * j) :=
    hmoment j hj
  have hsecond : 2 * (n : ℝ) * 4 ^ n * ∑ j ∈ Finset.Icc 2 n,
        ‖G‖ ^ (2 * (n - j)) * ∫ z, F z ^ j ∂gaussianPoint d ≤
      2 * (n : ℝ) * 4 ^ n * ∑ j ∈ Finset.Icc 2 n,
        ‖G‖ ^ (2 * (n - j)) * (B / (lam * d)) ^ (2 * j) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left (hmom j hj) (by positivity))
  exact hi.trans (add_le_add hfirst hsecond)

/-- One row's contribution to the variance of the power through order eight. -/
theorem integral_rowDelta_pow_diff_le {d m : ℕ} (hd : 0 < d) (v0 : Fin m → Fin d → ℝ)
    (i : Fin m) (hzero : v0 i = 0) {lam : ℝ} (hlam : 0 < lam) {n : ℕ} (hn : 1 ≤ n)
    (hn8 : n ≤ 8) :
    ∫ z, frobInner (cappedRidgeResidual (Function.update v0 i z) lam ^ n -
        cappedRidgeResidual v0 lam ^ n) (cappedRidgeResidual (Function.update v0 i z) lam ^ n -
        cappedRidgeResidual v0 lam ^ n) ∂gaussianPoint d ≤
      2 * (n : ℝ) ^ 2 * ((10 : ℝ) ^ 16 / (lam ^ 2 * (d : ℝ) ^ 3)) *
          (cappedRidgeResidual v0 lam ^ (2 * (n - 1))).trace +
        2 * (n : ℝ) * 4 ^ n * ∑ j ∈ Finset.Icc 2 n,
          ‖cappedRidgeResidual v0 lam‖ ^ (2 * (n - j)) * ((10 : ℝ) ^ 9 / (lam * d)) ^ (2 * j) := by
  apply rowDelta_pow_diff_of_moments hd v0 i hzero hlam hn
  intro j hj
  exact integral_ridgeRowDelta_frob_pow_le hd v0 i hzero hlam ((Finset.mem_Icc.mp hj).2.trans hn8)

/-- For every power, the conditional one-row Efron–Stein bound has a constant independent of
the dimension, the number of rows, the ridge shift, and the sample configuration. -/
theorem integral_rowDelta_pow_diff_le_all (n : ℕ) (hn : 1 ≤ n) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {d m : ℕ}, 0 < d → ∀ (v0 : Fin m → Fin d → ℝ) (i : Fin m),
    v0 i = 0 → ∀ {lam : ℝ}, 0 < lam →
    ∫ z, frobInner (cappedRidgeResidual (Function.update v0 i z) lam ^ n -
        cappedRidgeResidual v0 lam ^ n) (cappedRidgeResidual (Function.update v0 i z) lam ^ n -
        cappedRidgeResidual v0 lam ^ n) ∂gaussianPoint d ≤
      C / (lam ^ 2 * (d : ℝ) ^ 3) * (cappedRidgeResidual v0 lam ^ (2 * (n - 1))).trace +
      C * ∑ j ∈ Finset.Icc 2 n,
        ‖cappedRidgeResidual v0 lam‖ ^ (2 * (n - j)) / (lam * d) ^ (2*j) := by
  obtain ⟨B,hB,hmom⟩ := integral_ridgeRowDelta_frob_pow_le_all n
  let c : ℝ := 2*(n:ℝ)^2*10^16
  let k : ℝ := 2*(n:ℝ)*4^n
  let C := 1+c+k*B^(2*n)
  have hb0 := zero_lt_one.trans_le hB
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hk' := mul_nonneg hk (pow_nonneg hb0.le (2*n))
  have hC : 1 ≤ C := by dsimp [C]; linarith
  refine ⟨C,hC,?_⟩
  intro d m hd v0 i hz lam hl
  have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
  have h := rowDelta_pow_diff_of_moments hd v0 i hz hl hn B
    (fun j hj => hmom hd v0 i hz hl j (Finset.mem_Icc.mp hj).2)
  apply h.trans (add_le_add ?_ ?_)
  · apply mul_le_mul_of_nonneg_right _ (trace_pow_two_mul_nonneg (cappedRidgeResidual_isSymm v0 lam) _)
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    change c ≤ C
    dsimp only [C]; linarith
  · rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hjn := (Finset.mem_Icc.mp hj).2
    have hcoef : k*B^(2*j) ≤ C := by
      apply (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (by omega : 2*j ≤ 2*n)) hk).trans
      dsimp only [C]; linarith
    rw [div_pow]
    calc _ = (k*B^(2*j)) *
             (‖cappedRidgeResidual v0 lam‖^(2*(n-j))/(lam*d)^(2*j)) := by dsimp [k]; ring
         _ ≤ _ := mul_le_mul_of_nonneg_right hcoef (by positivity)

/-! ## Doubling -/

/-! ## Doubling -/

theorem t5_conjugate_pow {d : ℕ} (U : Rotation d) (X : Mat d) (k : ℕ) :
    conjugate U (X ^ k) = conjugate U X ^ k := by
  induction k with
  | zero => simp only [pow_zero, conjugate_one]
  | succ k ih => rw [pow_succ, pow_succ, ← ih, conjugate_mul]

/-- **Doubling.** For a bounded rotation-equivariant symmetric matrix function of a Gaussian
sample and any leave-one-out family, the `4k`-th trace moment is at most the squared `2k`-th
moment over `d` plus the Efron–Stein sum for the `2k`-th power. -/
theorem integral_trace_pow_double_le {d n : ℕ} (hd : 0 < d) (k : ℕ)
    (F : (Fin n → Fin d → ℝ) → Mat d) (G : Fin n → (Fin n → Fin d → ℝ) → Mat d)
    (hF : ∀ v, (F v).IsSymm) (hFm : ∀ a b, Measurable (fun v => F v a b))
    (hGm : ∀ i a b, Measurable (fun v => G i v a b))
    (K : ℝ) (hK : 0 ≤ K) (hFb : ∀ v a b, |F v a b| ≤ K) (hGb : ∀ i v a b, |G i v a b| ≤ K)
    (hdel : ∀ i v z, G i (Function.update v i z) = G i v)
    (hrot : ∀ (U : Rotation d) v, F (rotateSample U v) = conjugate U (F v)) :
    ∫ v, (F v ^ (4 * k)).trace ∂gaussianSample d n ≤
      (∫ v, (F v ^ (2 * k)).trace ∂gaussianSample d n) ^ 2 / d +
        ∑ i, ∫ v, frobInner (F v ^ (2 * k) - G i v ^ (2 * k)) (F v ^ (2 * k) - G i v ^ (2 * k))
          ∂gaussianSample d n := by
  have hν : gaussianSample d n = Measure.pi (fun _ : Fin n => gaussianPoint d) := rfl
  let ν := Measure.pi (fun _ : Fin n => gaussianPoint d)
  let L : ℝ := (d : ℝ) * K + 1
  have hL : 0 ≤ L := by positivity
  let A := fun v => F v ^ (2 * k)
  let H := fun i v => G i v ^ (2 * k)
  have hA (a b : Fin d) : Measurable (fun v => A v a b) :=
    measurable_matrix_power_entries F hFm (2 * k) a b
  have hH (i : Fin n) (a b : Fin d) : Measurable (fun v => H i v a b) :=
    measurable_matrix_power_entries (G i) (hGm i) (2 * k) a b
  have hAb (v : Fin n → Fin d → ℝ) (a b : Fin d) : |A v a b| ≤ L ^ (2 * k) :=
    matrix_power_abs_le hK (hFb v) (2 * k) a b
  have hHb (i : Fin n) (v : Fin n → Fin d → ℝ) (a b : Fin d) : |H i v a b| ≤ L ^ (2 * k) :=
    matrix_power_abs_le hK (hGb i v) (2 * k) a b
  have hES := matrix_variance_pi_le_deleted (μ := gaussianPoint d) A H hA hH (L ^ (2 * k))
    (pow_nonneg hL _) hAb hHb
    (fun i v z => congrArg (fun X : Mat d => X ^ (2 * k)) (hdel i v z))
  obtain ⟨c, hiso⟩ := gaussian_mean_square_isotropic (m := n) hd (fun v => F v ^ k)
    (fun v => (hF v).pow k) (fun a b => measurable_matrix_power_entries F hFm k a b)
    (L ^ k) (pow_nonneg hL _) (fun v a b => matrix_power_abs_le hK (hFb v) k a b)
    (fun U v => by simp only [hrot U v, t5_conjugate_pow])
  let M : Mat d := fun a b => ∫ v, A v a b ∂ν
  have hM : M = c • (1 : Mat d) := by
    have hpow (v : Fin n → Fin d → ℝ) : A v = (F v ^ k) ^ 2 := pow_mul' (F v) 2 k
    change (fun a b => ∫ v, A v a b ∂ν) = c • (1 : Mat d)
    simp only [hpow]
    exact hiso
  have hmeantrace : (∫ v, (A v).trace ∂ν) = M.trace := by
    change (∫ v, ∑ a : Fin d, A v a a ∂ν) = ∑ a : Fin d, ∫ v, A v a a ∂ν
    exact integral_finsetSum _ (fun a _ => integrable_bounded (hA a a) (fun v => hAb v a a))
  have hdc : (∫ v, (A v).trace ∂ν) = (d : ℝ) * c := by
    rw [hmeantrace, hM, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
    simp only [smul_eq_mul]
    ring
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hmean : frobInner M M = (∫ v, (A v).trace ∂ν) ^ 2 / (d : ℝ) := by
    rw [hM, frobInner_smul_left, frobInner_comm (1 : Mat d) (c • (1 : Mat d)),
      frobInner_smul_left, frobInner_one_one, hdc]
    field_simp
  have htrace : (∫ v, frobInner (A v) (A v) ∂ν) = ∫ v, (F v ^ (4 * k)).trace ∂ν := by
    apply integral_congr_ae
    refine Filter.Eventually.of_forall (fun v => ?_)
    change frobInner (F v ^ (2 * k)) (F v ^ (2 * k)) = (F v ^ (4 * k)).trace
    rw [frobInner, Matrix.transpose_pow, (hF v).eq, ← pow_add,
      show 2 * k + 2 * k = 4 * k by ring]
  change (∫ v, frobInner (A v) (A v) ∂ν) - frobInner M M ≤
    ∑ i, ∫ v, frobInner (A v - H i v) (A v - H i v) ∂ν at hES
  rw [htrace, hmean] at hES
  rw [hν]
  change (∫ v, (F v ^ (4 * k)).trace ∂ν) ≤ (∫ v, (A v).trace ∂ν) ^ 2 / (d : ℝ) +
    ∑ i, ∫ v, frobInner (A v - H i v) (A v - H i v) ∂ν
  linarith only [hES]

/-! ## The moment estimates -/

/-! ## The moment estimates -/

/-! ### Helpers for the eighth moment -/

/-- AM–GM for traces: `Tr G⁶ ≤ (t/2) Tr G⁴ + Tr G⁸/(2t)`. -/
theorem t6_trace_six_le {d : ℕ} {G : Mat d} (hG : G.IsSymm) {t : ℝ} (ht : 0 < t) :
    (G ^ 6).trace ≤ t / 2 * (G ^ 4).trace + (G ^ 8).trace / (2 * t) := by
  have hH : G.IsHermitian := isHermitian_iff_isSymm.mpr hG
  rw [trace_pow_eq_sum_eigenvalues hH, trace_pow_eq_sum_eigenvalues hH,
    trace_pow_eq_sum_eigenvalues hH, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun j _ => ?_)
  have ht0 : t ≠ 0 := ht.ne'
  have key : 0 ≤ (t * hH.eigenvalues j ^ 2 - hH.eigenvalues j ^ 4) ^ 2 := sq_nonneg _
  have hrw : t / 2 * hH.eigenvalues j ^ 4 + hH.eigenvalues j ^ 8 / (2 * t) =
      (t ^ 2 * hH.eigenvalues j ^ 4 + hH.eigenvalues j ^ 8) / (2 * t) := by
    field_simp
  rw [hrw, le_div_iff₀ (by positivity)]
  nlinarith [key]

/-- The right side of `integral_rowDelta_pow_diff_le` for `n = 4`, bounded by traces. -/
private theorem t6_rhs_le {d : ℕ} {G : Mat d} (hG : G.IsSymm) (hG2 : frobInner G G ≤ 8192)
    {c t e : ℝ} (hc : 0 ≤ c) (ht : 0 < t) :
    2 * ((4 : ℕ) : ℝ) ^ 2 * c * (G ^ (2 * (4 - 1))).trace +
        2 * ((4 : ℕ) : ℝ) * 4 ^ 4 * ∑ j ∈ Finset.Icc 2 4, ‖G‖ ^ (2 * (4 - j)) * e ^ (2 * j) ≤
      (16 * c * t + 2048 * e ^ 4) * (G ^ 4).trace + 16 * c / t * (G ^ 8).trace +
        2048 * (8192 * e ^ 6 + e ^ 8) := by
  have h6 := t6_trace_six_le hG ht
  have hn4 : ‖G‖ ^ 4 ≤ (G ^ 4).trace := by simpa using opNorm_pow_le_trace hG 1
  have hn2 : ‖G‖ ^ 2 ≤ 8192 := by
    have h := opNorm_pow_le_trace hG 0
    have h2 : (G ^ 2).trace = frobInner G G := by rw [frobInner, hG.eq, pow_two]
    simp only [zero_add, pow_one] at h
    linarith
  have hsum : ∑ j ∈ Finset.Icc 2 4, ‖G‖ ^ (2 * (4 - j)) * e ^ (2 * j) =
      ‖G‖ ^ 4 * e ^ 4 + ‖G‖ ^ 2 * e ^ 6 + e ^ 8 := by
    rw [show Finset.Icc 2 4 = {2, 3, 4} by decide]
    simp
    ring
  rw [hsum, show 2 * (4 - 1) = 6 by norm_num]
  have ht0 : t ≠ 0 := ht.ne'
  have h1 : 32 * c * (G ^ 6).trace ≤
      16 * c * t * (G ^ 4).trace + 16 * c / t * (G ^ 8).trace := by
    have h := mul_le_mul_of_nonneg_left h6 (by positivity : (0 : ℝ) ≤ 32 * c)
    have hid : 32 * c * (t / 2 * (G ^ 4).trace + (G ^ 8).trace / (2 * t)) =
        16 * c * t * (G ^ 4).trace + 16 * c / t * (G ^ 8).trace := by
      field_simp
      ring
    linarith
  have h2 : ‖G‖ ^ 4 * e ^ 4 ≤ (G ^ 4).trace * e ^ 4 :=
    mul_le_mul_of_nonneg_right hn4 (by positivity)
  have h3 : ‖G‖ ^ 2 * e ^ 6 ≤ 8192 * e ^ 6 := mul_le_mul_of_nonneg_right hn2 (by positivity)
  push_cast
  nlinarith [h1, h2, h3]

private theorem t6_measurable_trace_pow {d m : ℕ} (lam : ℝ) (k : ℕ) :
    Measurable (fun v : Fin m → Fin d → ℝ => (cappedRidgeResidual v lam ^ k).trace) := by
  change Measurable (fun v : Fin m → Fin d → ℝ => ∑ a : Fin d, (cappedRidgeResidual v lam ^ k) a a)
  exact Finset.measurable_fun_sum _ (fun a _ => measurable_matrix_power_entries
    (fun v : Fin m → Fin d → ℝ => cappedRidgeResidual v lam)
    (fun a b => measurable_cappedRidgeResidual_entry lam a b) k a a)

private theorem t6_trace_pow_abs_le {d m : ℕ} {lam : ℝ} (hlam : 0 < lam) (k : ℕ)
    (v : Fin m → Fin d → ℝ) :
    |(cappedRidgeResidual v lam ^ k).trace| ≤ (d : ℝ) * ((d : ℝ) * 128 + 1) ^ k :=
  matrix_trace_abs_le (matrix_power_abs_le (by norm_num)
    (fun a b => cappedRidgeResidual_entry_abs_le v hlam a b) k)

private theorem t6_trace_four_nonneg {d m : ℕ} (lam : ℝ) (v : Fin m → Fin d → ℝ) :
    0 ≤ (cappedRidgeResidual v lam ^ 4).trace := by
  simpa using trace_pow_two_mul_nonneg (cappedRidgeResidual_isSymm v lam) 2

private theorem t6_trace_eight_nonneg {d m : ℕ} (lam : ℝ) (v : Fin m → Fin d → ℝ) :
    0 ≤ (cappedRidgeResidual v lam ^ 8).trace := by
  simpa using trace_pow_two_mul_nonneg (cappedRidgeResidual_isSymm v lam) 4

/-- With no rows, `Ŷ = (8192/(8192+d)) • 1`, so `Tr Ŷ⁸ ≤ 8192⁴/d³`. -/
private theorem t6_base_pointwise {d : ℕ} (hd : 0 < d) {lam : ℝ} (v : Fin 0 → Fin d → ℝ) :
    (cappedRidgeResidual v lam ^ 8).trace ≤ 8192 ^ 4 / (d : ℝ) ^ 3 := by
  have hres : ridgeResidual v lam = 1 := by
    rw [ridgeResidual, liftMap_apply, Fin.sum_univ_zero, sub_zero]
  have htr : ridgeTrace v lam = d := by
    rw [ridgeTrace, hres, Matrix.trace_one, Fintype.card_fin]
  rw [cappedRidgeResidual, htr, hres, smul_pow, one_pow, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, smul_eq_mul]
  have hD : (0 : ℝ) < d := by exact_mod_cast hd
  set s : ℝ := 8192 / (8192 + (d : ℝ)) with hs
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s ≤ 1 := by rw [hs, div_le_one (by positivity)]; linarith
  have hsD : s * d ≤ 8192 := by
    rw [hs, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  rw [le_div_iff₀ (by positivity)]
  calc s ^ 8 * (d : ℝ) * (d : ℝ) ^ 3 = (s * d) ^ 4 * s ^ 4 := by ring
    _ ≤ 8192 ^ 4 * 1 ^ 4 := mul_le_mul (pow_le_pow_left₀ (by positivity) hsD 4)
        (pow_le_pow_left₀ hs0 hs1 4) (by positivity) (by positivity)
    _ = 8192 ^ 4 := by norm_num

private theorem t6_base {d : ℕ} (hd : 0 < d) {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1) :
    ∫ v, (cappedRidgeResidual v lam ^ 8).trace ∂gaussianSample d 0 ≤
      10 ^ 80 / (lam ^ 8 * (d : ℝ) ^ 3) := by
  have hD : (0 : ℝ) < d := by exact_mod_cast hd
  have hl8 : lam ^ 8 ≤ 1 := pow_le_one₀ hlam.le hlam1
  calc ∫ v, (cappedRidgeResidual v lam ^ 8).trace ∂gaussianSample d 0
      ≤ ∫ _v : Fin 0 → Fin d → ℝ, (8192 : ℝ) ^ 4 / (d : ℝ) ^ 3 ∂gaussianSample d 0 :=
        integral_mono_of_nonneg
          (Filter.Eventually.of_forall (fun v => t6_trace_eight_nonneg lam v))
          (integrable_const _) (Filter.Eventually.of_forall (fun v => t6_base_pointwise hd v))
    _ = (8192 : ℝ) ^ 4 / (d : ℝ) ^ 3 := by simp
    _ ≤ 10 ^ 80 / (d : ℝ) ^ 3 := div_le_div_of_nonneg_right (by norm_num) (by positivity)
    _ ≤ 10 ^ 80 / (lam ^ 8 * (d : ℝ) ^ 3) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        calc lam ^ 8 * (d : ℝ) ^ 3 ≤ 1 * (d : ℝ) ^ 3 :=
              mul_le_mul_of_nonneg_right hl8 (by positivity)
          _ = (d : ℝ) ^ 3 := one_mul _

/-- The numerical closing estimate of the induction step. -/
private theorem t6_numeric {lam D : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1) (hD : 1 ≤ D) :
    ((10 : ℝ) ^ 34 / (lam ^ 4 * D)) ^ 2 / D +
      D ^ 2 * ((16 * ((10 : ℝ) ^ 16 / (lam ^ 2 * D ^ 3)) * ((10 : ℝ) ^ 18 / (lam ^ 2 * D)) +
          2048 * ((10 : ℝ) ^ 9 / (lam * D)) ^ 4) * ((10 : ℝ) ^ 34 / (lam ^ 4 * D)) +
        16 * ((10 : ℝ) ^ 16 / (lam ^ 2 * D ^ 3)) / ((10 : ℝ) ^ 18 / (lam ^ 2 * D)) *
          ((10 : ℝ) ^ 80 / (lam ^ 8 * D ^ 3)) +
        2048 * (8192 * ((10 : ℝ) ^ 9 / (lam * D)) ^ 6 + ((10 : ℝ) ^ 9 / (lam * D)) ^ 8)) ≤
      (10 : ℝ) ^ 80 / (lam ^ 8 * D ^ 3) := by
  have hD0 : 0 < D := by linarith
  have hl0 : lam ≠ 0 := hlam.ne'
  have hD0' : D ≠ 0 := hD0.ne'
  have hPpos : 0 < 1 / (lam ^ 8 * D ^ 3) := by positivity
  have hsplit : ((10 : ℝ) ^ 34 / (lam ^ 4 * D)) ^ 2 / D +
      D ^ 2 * ((16 * ((10 : ℝ) ^ 16 / (lam ^ 2 * D ^ 3)) * ((10 : ℝ) ^ 18 / (lam ^ 2 * D)) +
          2048 * ((10 : ℝ) ^ 9 / (lam * D)) ^ 4) * ((10 : ℝ) ^ 34 / (lam ^ 4 * D)) +
        16 * ((10 : ℝ) ^ 16 / (lam ^ 2 * D ^ 3)) / ((10 : ℝ) ^ 18 / (lam ^ 2 * D)) *
          ((10 : ℝ) ^ 80 / (lam ^ 8 * D ^ 3)) +
        2048 * (8192 * ((10 : ℝ) ^ 9 / (lam * D)) ^ 6 + ((10 : ℝ) ^ 9 / (lam * D)) ^ 8)) =
      ((10 ^ 68 + 16 * 10 ^ 68 + 2048 * 10 ^ 70 + 16 * 10 ^ 78) +
        2048 * 8192 * 10 ^ 54 * (lam ^ 2 / D) + 2048 * 10 ^ 72 * (1 / D ^ 3)) *
        (1 / (lam ^ 8 * D ^ 3)) := by
    field_simp
    ring
  have hl2 : lam ^ 2 / D ≤ 1 := by
    rw [div_le_one hD0]
    nlinarith
  have hD3 : 1 / D ^ 3 ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith [one_le_pow₀ hD (n := 3)]
  have hK : ((10 : ℝ) ^ 68 + 16 * 10 ^ 68 + 2048 * 10 ^ 70 + 16 * 10 ^ 78) +
        2048 * 8192 * 10 ^ 54 * (lam ^ 2 / D) + 2048 * 10 ^ 72 * (1 / D ^ 3) ≤ 10 ^ 80 := by
    nlinarith
  rw [hsplit, show (10 : ℝ) ^ 80 / (lam ^ 8 * D ^ 3) = 10 ^ 80 * (1 / (lam ^ 8 * D ^ 3)) by ring]
  exact mul_le_mul_of_nonneg_right hK hPpos.le

private theorem t6_close {D N A X B α β γ : ℝ} (hND : N ≤ D ^ 2) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hγ : 0 ≤ γ) (hA : 0 ≤ A) (hX0 : 0 ≤ X) (hXB : X ≤ B) :
    A ^ 2 / D + N * (α * A + β * X + γ) ≤ A ^ 2 / D + D ^ 2 * (α * A + β * B + γ) := by
  have h1 : α * A + β * X + γ ≤ α * A + β * B + γ := by nlinarith
  have h2 : 0 ≤ α * A + β * X + γ := by positivity
  have h3 := mul_le_mul hND h1 h2 (by positivity)
  linarith

/-- One row's contribution, after refreshing that row and deleting it. -/
private theorem t6_row_le {d m : ℕ} {lam : ℝ} (hlam : 0 < lam) (i : Fin (m + 1)) (α β γ : ℝ)
    (hcond : ∀ v : Fin (m + 1) → Fin d → ℝ,
      ∫ z, frobInner (cappedRidgeResidual (Function.update v i z) lam ^ 4 -
          cappedRidgeResidual (ridgeDeleteRow (Function.update v i z) i) lam ^ 4)
          (cappedRidgeResidual (Function.update v i z) lam ^ 4 -
          cappedRidgeResidual (ridgeDeleteRow (Function.update v i z) i) lam ^ 4)
          ∂gaussianPoint d ≤
        α * (cappedRidgeResidual (Fin.removeNth i v) lam ^ 4).trace +
          β * (cappedRidgeResidual (Fin.removeNth i v) lam ^ 8).trace + γ) :
    ∫ v, frobInner (cappedRidgeResidual v lam ^ 4 -
        cappedRidgeResidual (ridgeDeleteRow v i) lam ^ 4)
        (cappedRidgeResidual v lam ^ 4 - cappedRidgeResidual (ridgeDeleteRow v i) lam ^ 4)
        ∂gaussianSample d (m + 1) ≤
      α * ∫ w, (cappedRidgeResidual w lam ^ 4).trace ∂gaussianSample d m +
        β * ∫ w, (cappedRidgeResidual w lam ^ 8).trace ∂gaussianSample d m + γ := by
  let F : (Fin (m + 1) → Fin d → ℝ) → Mat d := fun v =>
    cappedRidgeResidual v lam ^ 4 - cappedRidgeResidual (ridgeDeleteRow v i) lam ^ 4
  let f : (Fin (m + 1) → Fin d → ℝ) → ℝ := fun v => frobInner (F v) (F v)
  have hdelete : Measurable (fun v : Fin (m + 1) → Fin d → ℝ => ridgeDeleteRow v i) := by
    unfold ridgeDeleteRow
    fun_prop
  have hFm (a b : Fin d) : Measurable (fun v => F v a b) :=
    (measurable_matrix_power_entries
      (fun v : Fin (m + 1) → Fin d → ℝ => cappedRidgeResidual v lam)
      (fun a b => measurable_cappedRidgeResidual_entry lam a b) 4 a b).sub
    (measurable_matrix_power_entries
      (fun v : Fin (m + 1) → Fin d → ℝ => cappedRidgeResidual (ridgeDeleteRow v i) lam)
      (fun a b => (measurable_cappedRidgeResidual_entry lam a b).comp hdelete) 4 a b)
  have hf : Measurable f := measurable_frob_self F hFm
  have hFb (v : Fin (m + 1) → Fin d → ℝ) (a b : Fin d) :
      |F v a b| ≤ 2 * ((d : ℝ) * 128 + 1) ^ 4 := by
    have h1 := matrix_power_abs_le (by norm_num)
      (fun a b => cappedRidgeResidual_entry_abs_le v hlam a b) 4 a b
    have h2 := matrix_power_abs_le (by norm_num)
      (fun a b => cappedRidgeResidual_entry_abs_le (ridgeDeleteRow v i) hlam a b) 4 a b
    have hsub : F v a b = (cappedRidgeResidual v lam ^ 4) a b -
        (cappedRidgeResidual (ridgeDeleteRow v i) lam ^ 4) a b := rfl
    rw [hsub]
    exact (abs_sub _ _).trans (by linarith)
  have hfb (v : Fin (m + 1) → Fin d → ℝ) :
      |f v| ≤ (d : ℝ) ^ 2 * (2 * ((d : ℝ) * 128 + 1) ^ 4) ^ 2 := frob_self_abs_le (hFb v)
  have hrefresh := integral_pi_refresh (μ := gaussianPoint d) f hf hfb i
  have hT4m := t6_measurable_trace_pow (d := d) (m := m) lam 4
  have hT8m := t6_measurable_trace_pow (d := d) (m := m) lam 8
  have hΨm : Measurable (fun w : Fin m → Fin d → ℝ =>
      α * (cappedRidgeResidual w lam ^ 4).trace + β * (cappedRidgeResidual w lam ^ 8).trace +
        γ) :=
    ((hT4m.const_mul α).add (hT8m.const_mul β)).add_const γ
  have hΨb (w : Fin m → Fin d → ℝ) :
      |α * (cappedRidgeResidual w lam ^ 4).trace + β * (cappedRidgeResidual w lam ^ 8).trace +
          γ| ≤
        |α| * ((d : ℝ) * ((d : ℝ) * 128 + 1) ^ 4) +
          |β| * ((d : ℝ) * ((d : ℝ) * 128 + 1) ^ 8) + |γ| := by
    have h4 := t6_trace_pow_abs_le hlam 4 w
    have h8 := t6_trace_pow_abs_le hlam 8 w
    calc _ ≤ |α * (cappedRidgeResidual w lam ^ 4).trace +
            β * (cappedRidgeResidual w lam ^ 8).trace| + |γ| := abs_add_le _ _
      _ ≤ |α * (cappedRidgeResidual w lam ^ 4).trace| +
            |β * (cappedRidgeResidual w lam ^ 8).trace| + |γ| := by
          gcongr
          exact abs_add_le _ _
      _ = |α| * |(cappedRidgeResidual w lam ^ 4).trace| +
            |β| * |(cappedRidgeResidual w lam ^ 8).trace| + |γ| := by
          rw [abs_mul, abs_mul]
      _ ≤ _ := by gcongr
  have hremove : Measurable (fun v : Fin (m + 1) → Fin d → ℝ => Fin.removeNth i v) :=
    measurable_pi_iff.mpr (fun j => measurable_pi_apply (i.succAbove j))
  have hT4i : Integrable (fun w : Fin m → Fin d → ℝ => (cappedRidgeResidual w lam ^ 4).trace)
      (gaussianSample d m) := integrable_bounded hT4m (t6_trace_pow_abs_le hlam 4)
  have hT8i : Integrable (fun w : Fin m → Fin d → ℝ => (cappedRidgeResidual w lam ^ 8).trace)
      (gaussianSample d m) := integrable_bounded hT8m (t6_trace_pow_abs_le hlam 8)
  have hi1 : Integrable (fun w : Fin m → Fin d → ℝ =>
      α * (cappedRidgeResidual w lam ^ 4).trace) (gaussianSample d m) := hT4i.const_mul α
  have hi2 : Integrable (fun w : Fin m → Fin d → ℝ =>
      β * (cappedRidgeResidual w lam ^ 8).trace) (gaussianSample d m) := hT8i.const_mul β
  have hi12 : Integrable (fun w : Fin m → Fin d → ℝ =>
      α * (cappedRidgeResidual w lam ^ 4).trace + β * (cappedRidgeResidual w lam ^ 8).trace)
      (gaussianSample d m) := hi1.add hi2
  calc ∫ v, f v ∂gaussianSample d (m + 1)
      = ∫ v, ∫ z, f (Function.update v i z) ∂gaussianPoint d ∂gaussianSample d (m + 1) :=
        hrefresh
    _ ≤ ∫ v, (α * (cappedRidgeResidual (Fin.removeNth i v) lam ^ 4).trace +
          β * (cappedRidgeResidual (Fin.removeNth i v) lam ^ 8).trace + γ)
          ∂gaussianSample d (m + 1) :=
        integral_mono_of_nonneg
          (Filter.Eventually.of_forall (fun v =>
            integral_nonneg (fun z => frobInner_self_nonneg _)))
          (integrable_bounded (hΨm.comp hremove) (fun v => hΨb _))
          (Filter.Eventually.of_forall (fun v => hcond v))
    _ = ∫ w, (α * (cappedRidgeResidual w lam ^ 4).trace +
          β * (cappedRidgeResidual w lam ^ 8).trace + γ) ∂gaussianSample d m :=
        integral_removeNth_gaussianSample i (fun w : Fin m → Fin d → ℝ =>
          α * (cappedRidgeResidual w lam ^ 4).trace + β * (cappedRidgeResidual w lam ^ 8).trace +
            γ) hΨm hΨb
    _ = _ := by
        rw [integral_add hi12 (integrable_const γ), integral_add hi1 hi2, integral_const_mul,
          integral_const_mul, integral_const, probReal_univ, one_smul]

/-- The conditional bound for one row, from `integral_rowDelta_pow_diff_le` with `n = 4`. -/
private theorem t6_cond_le {d m : ℕ} (hd : 0 < d) {lam : ℝ} (hlam : 0 < lam) {t : ℝ}
    (ht : 0 < t) (i : Fin (m + 1)) (v : Fin (m + 1) → Fin d → ℝ) :
    ∫ z, frobInner (cappedRidgeResidual (Function.update v i z) lam ^ 4 -
        cappedRidgeResidual (ridgeDeleteRow (Function.update v i z) i) lam ^ 4)
        (cappedRidgeResidual (Function.update v i z) lam ^ 4 -
        cappedRidgeResidual (ridgeDeleteRow (Function.update v i z) i) lam ^ 4)
        ∂gaussianPoint d ≤
      (16 * ((10 : ℝ) ^ 16 / (lam ^ 2 * (d : ℝ) ^ 3)) * t +
          2048 * ((10 : ℝ) ^ 9 / (lam * d)) ^ 4) *
          (cappedRidgeResidual (Fin.removeNth i v) lam ^ 4).trace +
        16 * ((10 : ℝ) ^ 16 / (lam ^ 2 * (d : ℝ) ^ 3)) / t *
          (cappedRidgeResidual (Fin.removeNth i v) lam ^ 8).trace +
        2048 * (8192 * ((10 : ℝ) ^ 9 / (lam * d)) ^ 6 + ((10 : ℝ) ^ 9 / (lam * d)) ^ 8) := by
  have hzero : ridgeDeleteRow v i i = 0 := by simp [ridgeDeleteRow]
  have hup (z : Fin d → ℝ) : Function.update (ridgeDeleteRow v i) i z = Function.update v i z := by
    simp [ridgeDeleteRow]
  have hrem : cappedRidgeResidual (ridgeDeleteRow v i) lam =
      cappedRidgeResidual (Fin.removeNth i v) lam := by
    rw [cappedRidgeResidual_removeNth_of_zero (ridgeDeleteRow v i) i hzero hlam, ridgeDeleteRow,
      Fin.removeNth_update]
  have h := integral_rowDelta_pow_diff_le hd (ridgeDeleteRow v i) i hzero hlam (n := 4)
    (by norm_num) (by norm_num)
  simp only [hup] at h
  simp only [ridgeDeleteRow_update]
  refine h.trans ?_
  rw [hrem]
  exact t6_rhs_le (cappedRidgeResidual_isSymm _ lam) (cappedRidgeResidual_frob_le _ hlam)
    (by positivity) ht

/-- The induction step: Efron–Stein doubling, refreshing each row, and deleting it. -/
private theorem t6_step {d m : ℕ} (hd : 0 < d) {lam : ℝ} (hlam : 0 < lam) {α β γ A : ℝ}
    (hcond : ∀ (i : Fin (m + 1)) (v : Fin (m + 1) → Fin d → ℝ),
      ∫ z, frobInner (cappedRidgeResidual (Function.update v i z) lam ^ 4 -
          cappedRidgeResidual (ridgeDeleteRow (Function.update v i z) i) lam ^ 4)
          (cappedRidgeResidual (Function.update v i z) lam ^ 4 -
          cappedRidgeResidual (ridgeDeleteRow (Function.update v i z) i) lam ^ 4)
          ∂gaussianPoint d ≤
        α * (cappedRidgeResidual (Fin.removeNth i v) lam ^ 4).trace +
          β * (cappedRidgeResidual (Fin.removeNth i v) lam ^ 8).trace + γ)
    (hα : 0 ≤ α)
    (hA : ∫ v, (cappedRidgeResidual v lam ^ 4).trace ∂gaussianSample d (m + 1) ≤ A)
    (hA' : ∫ w, (cappedRidgeResidual w lam ^ 4).trace ∂gaussianSample d m ≤ A) :
    ∫ v, (cappedRidgeResidual v lam ^ 8).trace ∂gaussianSample d (m + 1) ≤
      A ^ 2 / d + ((m + 1 : ℕ) : ℝ) * (α * A +
        β * ∫ w, (cappedRidgeResidual w lam ^ 8).trace ∂gaussianSample d m + γ) := by
  have hdelete (i : Fin (m + 1)) :
      Measurable (fun v : Fin (m + 1) → Fin d → ℝ => ridgeDeleteRow v i) := by
    unfold ridgeDeleteRow
    fun_prop
  have hdbl : ∫ v, (cappedRidgeResidual v lam ^ 8).trace ∂gaussianSample d (m + 1) ≤
      (∫ v, (cappedRidgeResidual v lam ^ 4).trace ∂gaussianSample d (m + 1)) ^ 2 / d +
        ∑ i : Fin (m + 1), ∫ v, frobInner (cappedRidgeResidual v lam ^ 4 -
          cappedRidgeResidual (ridgeDeleteRow v i) lam ^ 4)
          (cappedRidgeResidual v lam ^ 4 - cappedRidgeResidual (ridgeDeleteRow v i) lam ^ 4)
          ∂gaussianSample d (m + 1) :=
    integral_trace_pow_double_le hd 2
      (fun v : Fin (m + 1) → Fin d → ℝ => cappedRidgeResidual v lam)
      (fun i v => cappedRidgeResidual (ridgeDeleteRow v i) lam)
      (fun v => cappedRidgeResidual_isSymm v lam)
      (fun a b => measurable_cappedRidgeResidual_entry lam a b)
      (fun i a b => (measurable_cappedRidgeResidual_entry lam a b).comp (hdelete i))
      128 (by norm_num) (fun v a b => cappedRidgeResidual_entry_abs_le v hlam a b)
      (fun i v a b => cappedRidgeResidual_entry_abs_le _ hlam a b)
      (fun i v z => by simp only [ridgeDeleteRow_update])
      (fun U v => cappedRidgeResidual_rotate U v lam)
  have h0 : 0 ≤ ∫ v, (cappedRidgeResidual v lam ^ 4).trace ∂gaussianSample d (m + 1) :=
    integral_nonneg (fun v => t6_trace_four_nonneg lam v)
  have hsq : (∫ v, (cappedRidgeResidual v lam ^ 4).trace ∂gaussianSample d (m + 1)) ^ 2 / d ≤
      A ^ 2 / d := div_le_div_of_nonneg_right (pow_le_pow_left₀ h0 hA 2) (Nat.cast_nonneg d)
  have hsum : ∑ i : Fin (m + 1), ∫ v, frobInner (cappedRidgeResidual v lam ^ 4 -
          cappedRidgeResidual (ridgeDeleteRow v i) lam ^ 4)
          (cappedRidgeResidual v lam ^ 4 - cappedRidgeResidual (ridgeDeleteRow v i) lam ^ 4)
          ∂gaussianSample d (m + 1) ≤
      ∑ _i : Fin (m + 1), (α * ∫ w, (cappedRidgeResidual w lam ^ 4).trace ∂gaussianSample d m +
        β * ∫ w, (cappedRidgeResidual w lam ^ 8).trace ∂gaussianSample d m + γ) :=
    Finset.sum_le_sum (fun i _ => t6_row_le hlam i α β γ (hcond i))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hmono : α * ∫ w, (cappedRidgeResidual w lam ^ 4).trace ∂gaussianSample d m ≤ α * A :=
    mul_le_mul_of_nonneg_left hA' hα
  have hm1 : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hlast : ((m + 1 : ℕ) : ℝ) *
        (α * ∫ w, (cappedRidgeResidual w lam ^ 4).trace ∂gaussianSample d m +
          β * ∫ w, (cappedRidgeResidual w lam ^ 8).trace ∂gaussianSample d m + γ) ≤
      ((m + 1 : ℕ) : ℝ) * (α * A +
        β * ∫ w, (cappedRidgeResidual w lam ^ 8).trace ∂gaussianSample d m + γ) :=
    mul_le_mul_of_nonneg_left (by linarith) hm1
  linarith

/-- **The eighth trace moment.** -/
theorem integral_cappedRidgeResidual_eighth_le :
    ∃ C : ℝ, 0 < C ∧ ∀ d m : ℕ, 0 < d → m ≤ d ^ 2 → ∀ lam : ℝ, 0 < lam → lam ≤ 1 →
      ∫ v, (cappedRidgeResidual v lam ^ 8).trace ∂gaussianSample d m ≤
        C / (lam ^ 8 * (d : ℝ) ^ 3) := by
  refine ⟨10 ^ 80, by norm_num, ?_⟩
  intro d m hd hm lam hlam hlam1
  have hD1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  induction m with
  | zero => exact t6_base hd hlam hlam1
  | succ m ih =>
    have hm' : m ≤ d ^ 2 := by omega
    have hX := ih hm'
    have hA := integral_cappedRidgeResidual_fourth_le hd hm hlam hlam1
    have hA' := integral_cappedRidgeResidual_fourth_le hd hm' hlam hlam1
    have ht : (0 : ℝ) < 10 ^ 18 / (lam ^ 2 * d) := by positivity
    have hstep := t6_step hd hlam (fun i v => t6_cond_le hd hlam ht i v) (by positivity) hA hA'
    have hmd : ((m + 1 : ℕ) : ℝ) ≤ (d : ℝ) ^ 2 := by exact_mod_cast hm
    have hX0 : 0 ≤ ∫ w, (cappedRidgeResidual w lam ^ 8).trace ∂gaussianSample d m :=
      integral_nonneg (fun w => t6_trace_eight_nonneg lam w)
    exact hstep.trans ((t6_close hmd (by positivity) (by positivity) (by positivity)
      (by positivity) hX0 hX).trans (t6_numeric hlam hlam1 hD1))

/-! ### Helpers for the sixteenth moment -/

private theorem t7_pow_seven_le {y t : ℝ} (hy : 0 ≤ y) (ht : 0 < t) :
    y ^ 7 ≤ t * y ^ 8 + y ^ 4 / t ^ 3 := by
  rcases le_total 1 (t * y) with h | h
  · have h1 : y ^ 7 ≤ t * y ^ 8 :=
      calc y ^ 7 = y ^ 7 * 1 := (mul_one _).symm
        _ ≤ y ^ 7 * (t * y) := mul_le_mul_of_nonneg_left h (pow_nonneg hy 7)
        _ = t * y ^ 8 := by ring
    have h2 : 0 ≤ y ^ 4 / t ^ 3 := by positivity
    linarith
  · have h3 : (t * y) ^ 3 ≤ 1 := pow_le_one₀ (by positivity) h
    have h4 : y ^ 7 * t ^ 3 ≤ y ^ 4 :=
      calc y ^ 7 * t ^ 3 = (t * y) ^ 3 * y ^ 4 := by ring
        _ ≤ 1 * y ^ 4 := mul_le_mul_of_nonneg_right h3 (pow_nonneg hy 4)
        _ = y ^ 4 := one_mul _
    have h5 : y ^ 7 ≤ y ^ 4 / t ^ 3 := (le_div_iff₀ (pow_pos ht 3)).mpr h4
    have h6 : 0 ≤ t * y ^ 8 := by positivity
    linarith

private theorem t7_trace_fourteen_le {d : ℕ} {G : Mat d} (hG : G.IsSymm) {t : ℝ} (ht : 0 < t) :
    (G ^ 14).trace ≤ t * (G ^ 16).trace + (G ^ 8).trace / t ^ 3 := by
  have hH := isHermitian_iff_isSymm.mpr hG
  rw [trace_pow_eq_sum_eigenvalues hH 14, trace_pow_eq_sum_eigenvalues hH 16,
    trace_pow_eq_sum_eigenvalues hH 8, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  have h := t7_pow_seven_le (sq_nonneg (hH.eigenvalues a)) ht
  have e1 : (hH.eigenvalues a ^ 2) ^ 7 = hH.eigenvalues a ^ 14 := by ring
  have e2 : (hH.eigenvalues a ^ 2) ^ 8 = hH.eigenvalues a ^ 16 := by ring
  have e3 : (hH.eigenvalues a ^ 2) ^ 4 = hH.eigenvalues a ^ 8 := by ring
  rw [e1, e2, e3] at h
  exact h

private theorem t7_amgm {x a : ℝ} (_hx : 0 ≤ x) (ha : 0 < a) :
    x ^ 3 ≤ a * x ^ 2 + x ^ 4 / (4 * a) := by
  have h4a : 0 < 4 * a := by positivity
  have h : x ^ 3 - a * x ^ 2 ≤ x ^ 4 / (4 * a) := by
    rw [le_div_iff₀ h4a]
    nlinarith [mul_nonneg (sq_nonneg x) (sq_nonneg (2 * a - x))]
  linarith

private theorem t7_norm_twelve_le {d : ℕ} {G : Mat d} (hG : G.IsSymm) {a : ℝ} (ha : 0 < a) :
    ‖G‖ ^ 12 ≤ a * (G ^ 8).trace + (G ^ 16).trace / (4 * a) := by
  have h8 : ‖G‖ ^ 8 ≤ (G ^ 8).trace := by simpa using opNorm_pow_le_trace hG 2
  have h16 : ‖G‖ ^ 16 ≤ (G ^ 16).trace := by simpa using opNorm_pow_le_trace hG 3
  have h := t7_amgm (pow_nonneg (norm_nonneg G) 4) ha
  have e1 : (‖G‖ ^ 4) ^ 3 = ‖G‖ ^ 12 := by ring
  have e2 : (‖G‖ ^ 4) ^ 2 = ‖G‖ ^ 8 := by ring
  have e3 : (‖G‖ ^ 4) ^ 4 = ‖G‖ ^ 16 := by ring
  rw [e1, e2, e3] at h
  have h4a : 0 < 4 * a := by positivity
  calc ‖G‖ ^ 12 ≤ a * ‖G‖ ^ 8 + ‖G‖ ^ 16 / (4 * a) := h
    _ ≤ a * (G ^ 8).trace + (G ^ 16).trace / (4 * a) :=
      add_le_add (mul_le_mul_of_nonneg_left h8 ha.le) (div_le_div_of_nonneg_right h16 h4a.le)

private theorem t7_sum_Icc_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∑ j ∈ Finset.Icc 2 8, x ^ (8 - j) * y ^ j ≤ 7 * (x ^ 6 * y ^ 2 + y ^ 8) := by
  have hterm : ∀ j ∈ Finset.Icc 2 8, x ^ (8 - j) * y ^ j ≤ x ^ 6 * y ^ 2 + y ^ 8 := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    rcases le_total x y with h | h
    · have h1 : x ^ (8 - j) ≤ y ^ (8 - j) := pow_le_pow_left₀ hx h _
      have h2 : x ^ (8 - j) * y ^ j ≤ y ^ 8 :=
        calc x ^ (8 - j) * y ^ j ≤ y ^ (8 - j) * y ^ j :=
              mul_le_mul_of_nonneg_right h1 (pow_nonneg hy _)
          _ = y ^ 8 := by rw [← pow_add, Nat.sub_add_cancel hj.2]
      have : 0 ≤ x ^ 6 * y ^ 2 := by positivity
      linarith
    · have h1 : y ^ (j - 2) ≤ x ^ (j - 2) := pow_le_pow_left₀ hy h _
      have h2 : x ^ (8 - j) * y ^ j ≤ x ^ 6 * y ^ 2 :=
        calc x ^ (8 - j) * y ^ j = x ^ (8 - j) * (y ^ (j - 2) * y ^ 2) := by
              rw [← pow_add, Nat.sub_add_cancel hj.1]
          _ ≤ x ^ (8 - j) * (x ^ (j - 2) * y ^ 2) := by gcongr
          _ = x ^ 6 * y ^ 2 := by
              rw [← mul_assoc, ← pow_add, show 8 - j + (j - 2) = 6 by omega]
      have : 0 ≤ y ^ 8 := by positivity
      linarith
  calc ∑ j ∈ Finset.Icc 2 8, x ^ (8 - j) * y ^ j
      ≤ ∑ _j ∈ Finset.Icc 2 8, (x ^ 6 * y ^ 2 + y ^ 8) := Finset.sum_le_sum hterm
    _ = 7 * (x ^ 6 * y ^ 2 + y ^ 8) := by simp [mul_add]

private theorem t7_rhs_le {d : ℕ} {G : Mat d} (hG : G.IsSymm) {c δ t a : ℝ} (hc : 0 ≤ c)
    (ht : 0 < t) (ha : 0 < a) :
    2 * ((8 : ℕ) : ℝ) ^ 2 * c * (G ^ (2 * (8 - 1))).trace +
        2 * ((8 : ℕ) : ℝ) * 4 ^ 8 * ∑ j ∈ Finset.Icc 2 8, ‖G‖ ^ (2 * (8 - j)) * δ ^ (2 * j) ≤
      (128 * c * t + 7340032 * (δ ^ 2) ^ 2 / (4 * a)) * (G ^ 16).trace +
        (128 * c / t ^ 3 + 7340032 * (δ ^ 2) ^ 2 * a) * (G ^ 8).trace +
        7340032 * (δ ^ 2) ^ 8 := by
  have h14 := t7_trace_fourteen_le hG ht
  have h12 := t7_norm_twelve_le hG ha
  have hsum : ∑ j ∈ Finset.Icc 2 8, ‖G‖ ^ (2 * (8 - j)) * δ ^ (2 * j) ≤
      7 * ((‖G‖ ^ 2) ^ 6 * (δ ^ 2) ^ 2 + (δ ^ 2) ^ 8) := by
    calc ∑ j ∈ Finset.Icc 2 8, ‖G‖ ^ (2 * (8 - j)) * δ ^ (2 * j)
        = ∑ j ∈ Finset.Icc 2 8, (‖G‖ ^ 2) ^ (8 - j) * (δ ^ 2) ^ j := by
          apply Finset.sum_congr rfl
          intro j _
          rw [pow_mul, pow_mul]
      _ ≤ _ := t7_sum_Icc_le (sq_nonneg ‖G‖) (sq_nonneg δ)
  have e12 : (‖G‖ ^ 2) ^ 6 = ‖G‖ ^ 12 := by ring
  rw [e12] at hsum
  have hδ4 : 0 ≤ (δ ^ 2) ^ 2 := by positivity
  have hsum' : ∑ j ∈ Finset.Icc 2 8, ‖G‖ ^ (2 * (8 - j)) * δ ^ (2 * j) ≤
      7 * ((a * (G ^ 8).trace + (G ^ 16).trace / (4 * a)) * (δ ^ 2) ^ 2 + (δ ^ 2) ^ 8) :=
    hsum.trans (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_right h12 hδ4) le_rfl) (by norm_num))
  have e14 : (G ^ (2 * (8 - 1))).trace = (G ^ 14).trace := by norm_num
  rw [e14]
  push_cast
  calc 2 * 8 ^ 2 * c * (G ^ 14).trace +
        2 * 8 * 4 ^ 8 * ∑ j ∈ Finset.Icc 2 8, ‖G‖ ^ (2 * (8 - j)) * δ ^ (2 * j)
      ≤ 2 * 8 ^ 2 * c * (t * (G ^ 16).trace + (G ^ 8).trace / t ^ 3) +
        2 * 8 * 4 ^ 8 *
          (7 * ((a * (G ^ 8).trace + (G ^ 16).trace / (4 * a)) * (δ ^ 2) ^ 2 + (δ ^ 2) ^ 8)) :=
        add_le_add (mul_le_mul_of_nonneg_left h14 (by positivity))
          (mul_le_mul_of_nonneg_left hsum' (by norm_num))
    _ = _ := by ring

private theorem t7_measurable_trace_pow {d n : ℕ} (lam : ℝ) (k : ℕ) :
    Measurable (fun w : Fin n → Fin d → ℝ => (cappedRidgeResidual w lam ^ k).trace) := by
  simp only [Matrix.trace, Matrix.diag]
  exact Finset.measurable_fun_sum _ (fun a _ => measurable_matrix_power_entries
    (fun w => cappedRidgeResidual w lam) (measurable_cappedRidgeResidual_entry lam) k a a)

private theorem t7_abs_trace_pow_le {d n : ℕ} (w : Fin n → Fin d → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (k : ℕ) : |(cappedRidgeResidual w lam ^ k).trace| ≤ (d : ℝ) * ((d : ℝ) * 128 + 1) ^ k :=
  matrix_trace_abs_le
    (matrix_power_abs_le (by norm_num) (cappedRidgeResidual_entry_abs_le w hlam) k)

private theorem t7_row_integral_le {d m : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (i : Fin (m + 1)) {α β κ : ℝ}
    (hpt : ∀ v0 : Fin (m + 1) → Fin d → ℝ, v0 i = 0 →
      ∫ z, frobInner (cappedRidgeResidual (Function.update v0 i z) lam ^ 8 -
          cappedRidgeResidual v0 lam ^ 8) (cappedRidgeResidual (Function.update v0 i z) lam ^ 8 -
          cappedRidgeResidual v0 lam ^ 8) ∂gaussianPoint d ≤
        α * (cappedRidgeResidual v0 lam ^ 16).trace +
          β * (cappedRidgeResidual v0 lam ^ 8).trace + κ) :
    ∫ v, frobInner (cappedRidgeResidual v lam ^ 8 -
        cappedRidgeResidual (ridgeDeleteRow v i) lam ^ 8)
        (cappedRidgeResidual v lam ^ 8 - cappedRidgeResidual (ridgeDeleteRow v i) lam ^ 8)
        ∂gaussianSample d (m + 1) ≤
      α * ∫ w, (cappedRidgeResidual w lam ^ 16).trace ∂gaussianSample d m +
        β * ∫ w, (cappedRidgeResidual w lam ^ 8).trace ∂gaussianSample d m + κ := by
  let f : (Fin (m + 1) → Fin d → ℝ) → ℝ := fun v =>
    frobInner (cappedRidgeResidual v lam ^ 8 - cappedRidgeResidual (ridgeDeleteRow v i) lam ^ 8)
      (cappedRidgeResidual v lam ^ 8 - cappedRidgeResidual (ridgeDeleteRow v i) lam ^ 8)
  have hdelete : Measurable (fun v : Fin (m + 1) → Fin d → ℝ => ridgeDeleteRow v i) := by
    unfold ridgeDeleteRow
    fun_prop
  have hpow (a b : Fin d) : Measurable (fun v : Fin (m + 1) → Fin d → ℝ =>
      (cappedRidgeResidual v lam ^ 8) a b) :=
    measurable_matrix_power_entries (fun v => cappedRidgeResidual v lam)
      (measurable_cappedRidgeResidual_entry lam) 8 a b
  have hA (a b : Fin d) : Measurable (fun v : Fin (m + 1) → Fin d → ℝ =>
      (cappedRidgeResidual v lam ^ 8 - cappedRidgeResidual (ridgeDeleteRow v i) lam ^ 8) a b) := by
    simp only [Matrix.sub_apply]
    exact (hpow a b).sub ((hpow a b).comp hdelete)
  have hfm : Measurable f := measurable_frob_self
    (fun v => cappedRidgeResidual v lam ^ 8 - cappedRidgeResidual (ridgeDeleteRow v i) lam ^ 8) hA
  have hAb (v : Fin (m + 1) → Fin d → ℝ) (a b : Fin d) :
      |(cappedRidgeResidual v lam ^ 8 - cappedRidgeResidual (ridgeDeleteRow v i) lam ^ 8) a b| ≤
        2 * ((d : ℝ) * 128 + 1) ^ 8 := by
    rw [Matrix.sub_apply]
    exact (abs_sub _ _).trans ((add_le_add
      (matrix_power_abs_le (by norm_num) (cappedRidgeResidual_entry_abs_le v hlam) 8 a b)
      (matrix_power_abs_le (by norm_num) (cappedRidgeResidual_entry_abs_le _ hlam) 8 a b)).trans_eq
      (by ring))
  have hfb (v : Fin (m + 1) → Fin d → ℝ) :
      |f v| ≤ (d : ℝ) ^ 2 * (2 * ((d : ℝ) * 128 + 1) ^ 8) ^ 2 := frob_self_abs_le (hAb v)
  let P : (Fin m → Fin d → ℝ) → ℝ := fun w =>
    α * (cappedRidgeResidual w lam ^ 16).trace + β * (cappedRidgeResidual w lam ^ 8).trace + κ
  have hPm : Measurable P :=
    (((t7_measurable_trace_pow lam 16).const_mul α).add
      ((t7_measurable_trace_pow lam 8).const_mul β)).add measurable_const
  have hPb (w : Fin m → Fin d → ℝ) : |P w| ≤ |α| * ((d : ℝ) * ((d : ℝ) * 128 + 1) ^ 16) +
      |β| * ((d : ℝ) * ((d : ℝ) * 128 + 1) ^ 8) + |κ| := by
    calc |P w| ≤ |α * (cappedRidgeResidual w lam ^ 16).trace +
          β * (cappedRidgeResidual w lam ^ 8).trace| + |κ| := abs_add_le _ _
      _ ≤ |α * (cappedRidgeResidual w lam ^ 16).trace| +
          |β * (cappedRidgeResidual w lam ^ 8).trace| + |κ| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ = |α| * |(cappedRidgeResidual w lam ^ 16).trace| +
          |β| * |(cappedRidgeResidual w lam ^ 8).trace| + |κ| := by rw [abs_mul, abs_mul]
      _ ≤ _ := add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left (t7_abs_trace_pow_le w hlam 16) (abs_nonneg α))
          (mul_le_mul_of_nonneg_left (t7_abs_trace_pow_le w hlam 8) (abs_nonneg β))) le_rfl
  have hrm : Measurable (fun v : Fin (m + 1) → Fin d → ℝ => Fin.removeNth i v) :=
    Measurable.of_eval (fun j => measurable_pi_apply (i.succAbove j))
  have hrem (v : Fin (m + 1) → Fin d → ℝ) :
      cappedRidgeResidual (ridgeDeleteRow v i) lam =
        cappedRidgeResidual (Fin.removeNth i v) lam := by
    rw [cappedRidgeResidual_removeNth_of_zero (ridgeDeleteRow v i) i
      (by simp [ridgeDeleteRow]) hlam]
    simp [ridgeDeleteRow]
  have hT16i : Integrable (fun w : Fin m → Fin d → ℝ => (cappedRidgeResidual w lam ^ 16).trace)
      (gaussianSample d m) :=
    integrable_bounded (t7_measurable_trace_pow lam 16) (fun w => t7_abs_trace_pow_le w hlam 16)
  have hT8i : Integrable (fun w : Fin m → Fin d → ℝ => (cappedRidgeResidual w lam ^ 8).trace)
      (gaussianSample d m) :=
    integrable_bounded (t7_measurable_trace_pow lam 8) (fun w => t7_abs_trace_pow_le w hlam 8)
  have hI : Integrable (fun w : Fin m → Fin d → ℝ =>
      α * (cappedRidgeResidual w lam ^ 16).trace + β * (cappedRidgeResidual w lam ^ 8).trace)
      (gaussianSample d m) := (hT16i.const_mul α).add (hT8i.const_mul β)
  calc ∫ v, f v ∂gaussianSample d (m + 1)
      = ∫ v, ∫ z, f (Function.update v i z) ∂gaussianPoint d ∂gaussianSample d (m + 1) :=
        integral_pi_refresh (μ := gaussianPoint d) f hfm hfb i
    _ ≤ ∫ v, P (Fin.removeNth i v) ∂gaussianSample d (m + 1) := by
        apply integral_mono_of_nonneg
        · exact Filter.Eventually.of_forall (fun v =>
            integral_nonneg (fun z => frobInner_self_nonneg _))
        · exact integrable_bounded (hPm.comp hrm) (fun v => hPb _)
        · refine Filter.Eventually.of_forall (fun v => ?_)
          have hidem (z : Fin d → ℝ) :
              Function.update (ridgeDeleteRow v i) i z = Function.update v i z := by
            simp [ridgeDeleteRow]
          have hz := hpt (ridgeDeleteRow v i) (by simp [ridgeDeleteRow])
          simp only [hidem, hrem] at hz
          simp only [f, P, hrem, Fin.removeNth_update]
          exact hz
    _ = ∫ w, P w ∂gaussianSample d m := integral_removeNth_gaussianSample i P hPm hPb
    _ = α * ∫ w, (cappedRidgeResidual w lam ^ 16).trace ∂gaussianSample d m +
          β * ∫ w, (cappedRidgeResidual w lam ^ 8).trace ∂gaussianSample d m + κ := by
        simp only [P]
        rw [integral_add hI (integrable_const κ), integral_add (hT16i.const_mul α)
          (hT8i.const_mul β), integral_const_mul, integral_const_mul, integral_const]
        simp

private theorem t7_base {d : ℕ} (hd : 0 < d) {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1)
    {C : ℝ} (hC : (8192 : ℝ) ^ 8 ≤ C) :
    ∫ v, (cappedRidgeResidual v lam ^ 16).trace ∂gaussianSample d 0 ≤
      C / (lam ^ 16 * (d : ℝ) ^ 7) := by
  have hD : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hD0 : (0 : ℝ) < d := by linarith
  have hY (v : Fin 0 → Fin d → ℝ) :
      cappedRidgeResidual v lam = (8192 / (8192 + (d : ℝ))) • (1 : Mat d) := by
    have hw : ridgeCoefficients v lam = 0 := Subsingleton.elim _ _
    have hres : ridgeResidual v lam = 1 := by rw [ridgeResidual, hw, map_zero, sub_zero]
    simp [cappedRidgeResidual, ridgeTrace, hres]
  have hpt (v : Fin 0 → Fin d → ℝ) :
      (cappedRidgeResidual v lam ^ 16).trace ≤ C / (lam ^ 16 * (d : ℝ) ^ 7) := by
    rw [hY, smul_pow, one_pow, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      smul_eq_mul, le_div_iff₀ (by positivity)]
    have hs0 : 0 ≤ 8192 / (8192 + (d : ℝ)) := by positivity
    have hs1 : 8192 / (8192 + (d : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have hsd : 8192 / (8192 + (d : ℝ)) * d ≤ 8192 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    have h1 : (8192 / (8192 + (d : ℝ))) ^ 16 ≤ (8192 / (8192 + (d : ℝ))) ^ 8 :=
      pow_le_pow_of_le_one hs0 hs1 (by norm_num)
    have h2 : lam ^ 16 ≤ 1 := pow_le_one₀ hlam.le hlam1
    have h3 : (8192 / (8192 + (d : ℝ)) * d) ^ 8 ≤ 8192 ^ 8 :=
      pow_le_pow_left₀ (by positivity) hsd 8
    calc (8192 / (8192 + (d : ℝ))) ^ 16 * d * (lam ^ 16 * d ^ 7)
        ≤ (8192 / (8192 + (d : ℝ))) ^ 8 * d * (1 * d ^ 7) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h1 hD0.le)
            (mul_le_mul_of_nonneg_right h2 (by positivity)) (by positivity) (by positivity)
      _ = (8192 / (8192 + (d : ℝ)) * d) ^ 8 := by ring
      _ ≤ 8192 ^ 8 := h3
      _ ≤ C := hC
  calc ∫ v, (cappedRidgeResidual v lam ^ 16).trace ∂gaussianSample d 0
      ≤ ∫ _v, C / (lam ^ 16 * (d : ℝ) ^ 7) ∂gaussianSample d 0 :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall (fun v => by
          simpa using trace_pow_two_mul_nonneg (cappedRidgeResidual_isSymm v lam) 8))
          (integrable_const _) (Filter.Eventually.of_forall hpt)
    _ = C / (lam ^ 16 * (d : ℝ) ^ 7) := by simp

private theorem t7_numeric {L D C8 C X8 X8m X16m n : ℝ} (hL : 0 < L) (hD : 1 ≤ D)
    (hC8 : 0 < C8) (hC : 10 ^ 200 * (1 + C8) ^ 2 ≤ C) (hn0 : 0 ≤ n) (hn : n ≤ D ^ 2)
    (hX8 : X8 ≤ C8 / (L ^ 8 * D ^ 3)) (hX80 : 0 ≤ X8) (hX8m : X8m ≤ C8 / (L ^ 8 * D ^ 3))
    (hX16m : X16m ≤ C / (L ^ 16 * D ^ 7)) :
    X8 ^ 2 / D + n * ((128 * (10 ^ 16 / (L ^ 2 * D ^ 3)) * (L ^ 2 * D / 10 ^ 20) +
        7340032 * ((10 ^ 9 / (L * D)) ^ 2) ^ 2 / (4 * (10 ^ 44 / (L ^ 4 * D ^ 2)))) * X16m +
      (128 * (10 ^ 16 / (L ^ 2 * D ^ 3)) / (L ^ 2 * D / 10 ^ 20) ^ 3 +
        7340032 * ((10 ^ 9 / (L * D)) ^ 2) ^ 2 * (10 ^ 44 / (L ^ 4 * D ^ 2))) * X8m +
      7340032 * ((10 ^ 9 / (L * D)) ^ 2) ^ 8) ≤ C / (L ^ 16 * D ^ 7) := by
  have hD0 : 0 < D := by linarith
  have hL0 : L ≠ 0 := hL.ne'
  have hD0' : D ≠ 0 := hD0.ne'
  have hQ : 0 < L ^ 16 * D ^ 7 := by positivity
  have hC0 : 0 < C := lt_of_lt_of_le (by positivity) hC
  have hα : 128 * (10 ^ 16 / (L ^ 2 * D ^ 3)) * (L ^ 2 * D / 10 ^ 20) +
        7340032 * ((10 ^ 9 / (L * D)) ^ 2) ^ 2 / (4 * (10 ^ 44 / (L ^ 4 * D ^ 2))) =
      3115008 / 10 ^ 8 / D ^ 2 := by
    field_simp
    ring
  have hβ : 128 * (10 ^ 16 / (L ^ 2 * D ^ 3)) / (L ^ 2 * D / 10 ^ 20) ^ 3 +
        7340032 * ((10 ^ 9 / (L * D)) ^ 2) ^ 2 * (10 ^ 44 / (L ^ 4 * D ^ 2)) =
      (128 * 10 ^ 76 + 7340032 * 10 ^ 80) / (L ^ 8 * D ^ 6) := by
    field_simp
  have hκ : 7340032 * ((10 ^ 9 / (L * D)) ^ 2) ^ 8 =
      7340032 * 10 ^ 144 / (L ^ 16 * D ^ 16) := by
    field_simp
  rw [hα, hβ, hκ]
  have hB0 : 0 ≤ C / (L ^ 16 * D ^ 7) := div_nonneg hC0.le hQ.le
  have hX8b0 : 0 ≤ C8 / (L ^ 8 * D ^ 3) := by positivity
  have h1 : X8 ^ 2 / D ≤ C8 ^ 2 / (L ^ 16 * D ^ 7) :=
    calc X8 ^ 2 / D ≤ (C8 / (L ^ 8 * D ^ 3)) ^ 2 / D :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ hX80 hX8 2) hD0.le
      _ = C8 ^ 2 / (L ^ 16 * D ^ 7) := by field_simp
  have hbr : 3115008 / 10 ^ 8 / D ^ 2 * X16m +
        (128 * 10 ^ 76 + 7340032 * 10 ^ 80) / (L ^ 8 * D ^ 6) * X8m +
        7340032 * 10 ^ 144 / (L ^ 16 * D ^ 16) ≤
      3115008 / 10 ^ 8 / D ^ 2 * (C / (L ^ 16 * D ^ 7)) +
        (128 * 10 ^ 76 + 7340032 * 10 ^ 80) / (L ^ 8 * D ^ 6) * (C8 / (L ^ 8 * D ^ 3)) +
        7340032 * 10 ^ 144 / (L ^ 16 * D ^ 16) :=
    add_le_add (add_le_add (mul_le_mul_of_nonneg_left hX16m (by positivity))
      (mul_le_mul_of_nonneg_left hX8m (by positivity))) le_rfl
  have hbr0 : 0 ≤ 3115008 / 10 ^ 8 / D ^ 2 * (C / (L ^ 16 * D ^ 7)) +
        (128 * 10 ^ 76 + 7340032 * 10 ^ 80) / (L ^ 8 * D ^ 6) * (C8 / (L ^ 8 * D ^ 3)) +
        7340032 * 10 ^ 144 / (L ^ 16 * D ^ 16) :=
    add_nonneg (add_nonneg (mul_nonneg (by positivity) hB0) (mul_nonneg (by positivity) hX8b0))
      (by positivity)
  have h2 := (mul_le_mul_of_nonneg_left hbr hn0).trans (mul_le_mul_of_nonneg_right hn hbr0)
  have h3 : D ^ 2 * (3115008 / 10 ^ 8 / D ^ 2 * (C / (L ^ 16 * D ^ 7)) +
        (128 * 10 ^ 76 + 7340032 * 10 ^ 80) / (L ^ 8 * D ^ 6) * (C8 / (L ^ 8 * D ^ 3)) +
        7340032 * 10 ^ 144 / (L ^ 16 * D ^ 16)) =
      (3115008 / 10 ^ 8 * C + (128 * 10 ^ 76 + 7340032 * 10 ^ 80) * C8) / (L ^ 16 * D ^ 7) +
        7340032 * 10 ^ 144 / (L ^ 16 * D ^ 14) := by
    field_simp
  have h4 : 7340032 * 10 ^ 144 / (L ^ 16 * D ^ 14) ≤ 7340032 * 10 ^ 144 / (L ^ 16 * D ^ 7) := by
    apply div_le_div_of_nonneg_left (by positivity) hQ
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD (by norm_num)) (by positivity)
  have hkey : C8 ^ 2 + (3115008 / 10 ^ 8 * C + (128 * 10 ^ 76 + 7340032 * 10 ^ 80) * C8) +
      7340032 * 10 ^ 144 ≤ C := by
    nlinarith [hC, hC8, sq_nonneg C8]
  calc _ ≤ C8 ^ 2 / (L ^ 16 * D ^ 7) +
        ((3115008 / 10 ^ 8 * C + (128 * 10 ^ 76 + 7340032 * 10 ^ 80) * C8) / (L ^ 16 * D ^ 7) +
          7340032 * 10 ^ 144 / (L ^ 16 * D ^ 14)) := by rw [← h3]; exact add_le_add h1 h2
    _ ≤ C8 ^ 2 / (L ^ 16 * D ^ 7) +
        ((3115008 / 10 ^ 8 * C + (128 * 10 ^ 76 + 7340032 * 10 ^ 80) * C8) / (L ^ 16 * D ^ 7) +
          7340032 * 10 ^ 144 / (L ^ 16 * D ^ 7)) := add_le_add le_rfl (add_le_add le_rfl h4)
    _ = (C8 ^ 2 + (3115008 / 10 ^ 8 * C + (128 * 10 ^ 76 + 7340032 * 10 ^ 80) * C8) +
          7340032 * 10 ^ 144) / (L ^ 16 * D ^ 7) := by ring
    _ ≤ C / (L ^ 16 * D ^ 7) := div_le_div_of_nonneg_right hkey hQ.le

private theorem t7_step {d m : ℕ} (hd : 0 < d) (hm : m + 1 ≤ d ^ 2) {lam : ℝ} (hlam : 0 < lam)
    {C8 C : ℝ} (hC8 : 0 < C8) (hC : 10 ^ 200 * (1 + C8) ^ 2 ≤ C)
    (h8 : ∫ v, (cappedRidgeResidual v lam ^ 8).trace ∂gaussianSample d (m + 1) ≤
      C8 / (lam ^ 8 * (d : ℝ) ^ 3))
    (h8m : ∫ w, (cappedRidgeResidual w lam ^ 8).trace ∂gaussianSample d m ≤
      C8 / (lam ^ 8 * (d : ℝ) ^ 3))
    (h16m : ∫ w, (cappedRidgeResidual w lam ^ 16).trace ∂gaussianSample d m ≤
      C / (lam ^ 16 * (d : ℝ) ^ 7)) :
    ∫ v, (cappedRidgeResidual v lam ^ 16).trace ∂gaussianSample d (m + 1) ≤
      C / (lam ^ 16 * (d : ℝ) ^ 7) := by
  have hD : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdelete (i : Fin (m + 1)) :
      Measurable (fun v : Fin (m + 1) → Fin d → ℝ => ridgeDeleteRow v i) := by
    unfold ridgeDeleteRow
    fun_prop
  have hdouble := integral_trace_pow_double_le hd 4
    (fun v : Fin (m + 1) → Fin d → ℝ => cappedRidgeResidual v lam)
    (fun i v => cappedRidgeResidual (ridgeDeleteRow v i) lam)
    (fun v => cappedRidgeResidual_isSymm v lam) (measurable_cappedRidgeResidual_entry lam)
    (fun i a b => (measurable_cappedRidgeResidual_entry lam a b).comp (hdelete i))
    128 (by norm_num) (fun v a b => cappedRidgeResidual_entry_abs_le v hlam a b)
    (fun i v a b => cappedRidgeResidual_entry_abs_le _ hlam a b)
    (fun i v z => by simp only [ridgeDeleteRow_update])
    (fun U v => cappedRidgeResidual_rotate U v lam)
  simp only [Nat.reduceMul] at hdouble
  have hrow (i : Fin (m + 1)) := t7_row_integral_le hlam i (fun v0 hv0 =>
      (integral_rowDelta_pow_diff_le hd v0 i hv0 hlam (n := 8) (by norm_num) le_rfl).trans
        (t7_rhs_le (cappedRidgeResidual_isSymm v0 lam) (t := lam ^ 2 * d / 10 ^ 20)
          (a := 10 ^ 44 / (lam ^ 4 * (d : ℝ) ^ 2)) (by positivity) (by positivity)
          (by positivity)))
  have hsum := Finset.sum_le_sum (fun (i : Fin (m + 1)) (_ : i ∈ Finset.univ) => hrow i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hX80 : 0 ≤ ∫ v, (cappedRidgeResidual v lam ^ 8).trace ∂gaussianSample d (m + 1) :=
    integral_nonneg (fun v => by
      simpa using trace_pow_two_mul_nonneg (cappedRidgeResidual_isSymm v lam) 4)
  have hnum := t7_numeric hlam hD hC8 hC (n := ((m + 1 : ℕ) : ℝ)) (by positivity)
    (by exact_mod_cast hm) h8 hX80 h8m h16m
  exact hdouble.trans ((add_le_add le_rfl hsum).trans hnum)

/-- **The sixteenth trace moment.** -/
theorem integral_cappedRidgeResidual_sixteenth_le :
    ∃ C : ℝ, 0 < C ∧ ∀ d m : ℕ, 0 < d → m ≤ d ^ 2 → ∀ lam : ℝ, 0 < lam → lam ≤ 1 →
      ∫ v, (cappedRidgeResidual v lam ^ 16).trace ∂gaussianSample d m ≤
        C / (lam ^ 16 * (d : ℝ) ^ 7) := by
  obtain ⟨C8, hC8, h8⟩ := integral_cappedRidgeResidual_eighth_le
  refine ⟨10 ^ 200 * (1 + C8) ^ 2, by positivity, ?_⟩
  intro d m hd hm lam hlam hlam1
  induction m with
  | zero =>
    have h1 : (1 : ℝ) ≤ (1 + C8) ^ 2 := one_le_pow₀ (by linarith)
    exact t7_base hd hlam hlam1
      (le_trans (by norm_num) (le_mul_of_one_le_right (by positivity) h1))
  | succ m ih =>
    exact t7_step hd hm hlam hC8 le_rfl (h8 d (m + 1) hd hm lam hlam hlam1)
      (h8 d m hd (by omega) lam hlam hlam1) (ih (by omega))

/-- Markov's inequality for the sixteenth trace moment. -/
theorem cappedRidgeResidual_failure_le_trace_sixteen {d m : ℕ} {lam r : ℝ} (hlam : 0 < lam)
    (hr : 0 < r) :
    gaussianSample d m {v | ¬QFBound (cappedRidgeResidual v lam) r} ≤
      ENNReal.ofReal ((∫ v : Fin m → Fin d → ℝ,
        (cappedRidgeResidual v lam ^ 16).trace ∂gaussianSample d m) / r ^ 16) := by
  have hint : Integrable (fun v : Fin m → Fin d → ℝ => (cappedRidgeResidual v lam ^ 16).trace)
      (gaussianSample d m) := by
    refine integrable_bounded (B := (d : ℝ) * ((d : ℝ) * 128 + 1) ^ 16) ?_ ?_
    · simp only [Matrix.trace, Matrix.diag]
      exact Finset.measurable_fun_sum _ (fun a _ => measurable_matrix_power_entries
        (fun v : Fin m → Fin d → ℝ => cappedRidgeResidual v lam)
        (measurable_cappedRidgeResidual_entry lam) 16 a a)
    · intro v
      exact matrix_trace_abs_le (matrix_power_abs_le (by norm_num)
        (cappedRidgeResidual_entry_abs_le v hlam) 16)
  have hpos : 0 ≤ᵐ[gaussianSample d m] (fun v : Fin m → Fin d → ℝ =>
      (cappedRidgeResidual v lam ^ 16).trace / r ^ 16) := by
    apply Filter.Eventually.of_forall
    intro v
    exact div_nonneg (by simpa only [show 2 * 8 = 16 by decide] using
      trace_pow_two_mul_nonneg (cappedRidgeResidual_isSymm v lam) 8) (pow_nonneg hr.le _)
  calc
    _ ≤ ENNReal.ofReal (∫ v : Fin m → Fin d → ℝ,
      (cappedRidgeResidual v lam ^ 16).trace / r ^ 16 ∂gaussianSample d m) :=
      (hint.div_const _).measure_le_integral hpos (fun v hv => by
        apply (le_div_iff₀ (pow_pos hr _)).mpr
        have hh := pow_lt_trace_of_not_QFBound (cappedRidgeResidual_isSymm v lam)
          hr.le (by norm_num : 0 < (8 : ℕ)) hv
        simpa only [show 2 * 8 = 16 by decide, one_mul] using hh.le)
    _ = _ := by rw [integral_div]

end EllipsoidFitting.Graph.RemainingScaffold
