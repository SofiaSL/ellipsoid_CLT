import proof.ridge.high_moment

/-!
# The eighth trace moment of the ridge residual of a spread diagonal target

Let `ϵ` be the two-valued trace-free unit pattern (`twoValuedPattern`): `⌊d/2⌋` equal positive
entries followed by equal negative entries, all of size `O(d^(-1/2))`. The capped ridge residual
of the target `diag ϵ`,

  `cappedDiagResidual v λ ϵ = (8192/(8192 + Tr Y_λ)) • ridgeMap v λ (diag ϵ)`,

has Frobenius norm at most one, by the contraction property of the ridge map, and operator norm
of order `d^(-1/2)`. Its eighth trace moment is `O(λ⁻⁸ d⁻³)`
(`integral_cappedDiagResidual_eighth_le`).

The proof is the doubling argument of `ridge_high_moment` with two changes. Isotropy holds only
for the stabilizer of the pattern, namely coordinate sign changes and the permutations preserving
the two blocks. That makes the mean of `F^(2k)` constant on each block, which costs a factor `3`
(`mean_pow_frob_le_of_pattern`). The row delta of a fixed-target ridge residual comes from
`ridgeMap_deleted_row_update`. The cap is the scale of `cappedRidgeResidual`, which keeps
`⟨Y_λ, diag ϵ⟩` bounded in the coefficient of the update.
-/

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators Classical Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold
open ProductVariance GramRankOne CompressedLiftGram ProjectedIdentityRotation MPInverse

/-! ## The pattern -/

/-- The two-valued trace-free unit pattern: `⌊d/2⌋` entries `√(n₋/(n₊ d))` followed by
`n₋ = d - ⌊d/2⌋` entries `-√(n₊/(n₋ d))`, where `n₊ = ⌊d/2⌋`. -/
noncomputable def twoValuedPattern (d : ℕ) : Fin d → ℝ := fun i =>
  if (i : ℕ) < d / 2 then Real.sqrt (((d - d / 2 : ℕ) : ℝ) / (((d / 2 : ℕ) : ℝ) * d))
  else -Real.sqrt (((d / 2 : ℕ) : ℝ) / (((d - d / 2 : ℕ) : ℝ) * d))

/-- The block sizes `n₊ = ⌊d/2⌋` and `n₋ = d - ⌊d/2⌋`, cast to `ℝ`: both are at least one, they
add up to `d`, and `n₊ ≤ n₋ ≤ 2 n₊`. -/
private theorem u1_block_sizes {d : ℕ} (hd : 2 ≤ d) :
    (1 : ℝ) ≤ ((d / 2 : ℕ) : ℝ) ∧ (1 : ℝ) ≤ ((d - d / 2 : ℕ) : ℝ) ∧
      ((d / 2 : ℕ) : ℝ) + ((d - d / 2 : ℕ) : ℝ) = d ∧
      ((d - d / 2 : ℕ) : ℝ) ≤ 2 * ((d / 2 : ℕ) : ℝ) ∧
      ((d / 2 : ℕ) : ℝ) ≤ ((d - d / 2 : ℕ) : ℝ) := by
  have h1 : 1 ≤ d / 2 := by omega
  have h2 : 1 ≤ d - d / 2 := by omega
  have h3 : d / 2 + (d - d / 2) = d := by omega
  have h4 : d - d / 2 ≤ 2 * (d / 2) := by omega
  have h5 : d / 2 ≤ d - d / 2 := by omega
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3,
    by exact_mod_cast h4, by exact_mod_cast h5⟩

/-- A sum over `Fin d` of a function taking one value below `⌊d/2⌋` and another above. -/
private theorem u1_sum_ite (d : ℕ) (A B : ℝ) :
    ∑ i : Fin d, (if (i : ℕ) < d / 2 then A else B) =
      ((d / 2 : ℕ) : ℝ) * A + ((d - d / 2 : ℕ) : ℝ) * B := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have h1 : (Finset.univ.filter (fun i : Fin d => (i : ℕ) < d / 2)).card = d / 2 := by
    rw [Fin.card_filter_val_lt]
    exact min_eq_right (Nat.div_le_self d 2)
  have h2 : (Finset.univ.filter (fun i : Fin d => ¬ (i : ℕ) < d / 2)).card = d - d / 2 := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin d)))
      (fun i : Fin d => (i : ℕ) < d / 2)
    rw [h1, Finset.card_univ, Fintype.card_fin] at h
    omega
  rw [h1, h2]

private theorem u1_alg_sum (p q D : ℝ) (hp : 0 < p) (hq : 0 < q) (hD : 0 < D) :
    p * Real.sqrt (q / (p * D)) + q * -Real.sqrt (p / (q * D)) = 0 := by
  have key : p * Real.sqrt (q / (p * D)) = q * Real.sqrt (p / (q * D)) := by
    rw [← sq_eq_sq₀ (by positivity) (by positivity), mul_pow, mul_pow,
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp
  rw [key]
  ring

private theorem u1_alg_dot (p q D : ℝ) (hp : 0 < p) (hq : 0 < q) (hpq : p + q = D) :
    p * (q / (p * D)) + q * (p / (q * D)) = 1 := by
  have hD : 0 < D := by linarith
  field_simp
  linarith

theorem twoValuedPattern_sum {d : ℕ} (hd : 2 ≤ d) : ∑ i, twoValuedPattern d i = 0 := by
  obtain ⟨hp1, hq1, hpq, -, -⟩ := u1_block_sizes hd
  have hD : (0 : ℝ) < d := by linarith
  simp only [twoValuedPattern]
  rw [u1_sum_ite]
  exact u1_alg_sum _ _ _ (by linarith) (by linarith) hD

theorem twoValuedPattern_dotProduct {d : ℕ} (hd : 2 ≤ d) :
    twoValuedPattern d ⬝ᵥ twoValuedPattern d = 1 := by
  obtain ⟨hp1, hq1, hpq, -, -⟩ := u1_block_sizes hd
  have h : ∀ i : Fin d, twoValuedPattern d i * twoValuedPattern d i =
      if (i : ℕ) < d / 2 then ((d - d / 2 : ℕ) : ℝ) / (((d / 2 : ℕ) : ℝ) * d)
      else ((d / 2 : ℕ) : ℝ) / (((d - d / 2 : ℕ) : ℝ) * d) := by
    intro i
    simp only [twoValuedPattern]
    split_ifs
    · exact Real.mul_self_sqrt (by positivity)
    · rw [neg_mul_neg]
      exact Real.mul_self_sqrt (by positivity)
  rw [dotProduct, Finset.sum_congr rfl (fun i _ => h i), u1_sum_ite]
  exact u1_alg_dot _ _ _ (by linarith) (by linarith) hpq

/-- The pattern is spread: every entry has square at most `2/d`. -/
theorem twoValuedPattern_sq_le {d : ℕ} (hd : 2 ≤ d) (i : Fin d) :
    twoValuedPattern d i ^ 2 ≤ 2 / d := by
  obtain ⟨hp1, hq1, hpq, hq2, hpq'⟩ := u1_block_sizes hd
  have hD : (0 : ℝ) < d := by linarith
  simp only [twoValuedPattern]
  split_ifs
  · rw [Real.sq_sqrt (by positivity), div_le_div_iff₀ (mul_pos (by linarith) hD) hD]
    nlinarith
  · rw [neg_sq, Real.sq_sqrt (by positivity), div_le_div_iff₀ (mul_pos (by linarith) hD) hD]
    nlinarith

/-! ## The capped residual of a diagonal target -/

/-- The capped ridge residual of the diagonal target `diag x`. -/
noncomputable def cappedDiagResidual {d m : ℕ} (v : Fin m → Fin d → ℝ) (lam : ℝ)
    (x : Fin d → ℝ) : Mat d :=
  (8192 / (8192 + ridgeTrace v lam)) • ridgeMap v lam (Matrix.diagonal x)

theorem cappedDiagResidual_isSymm {d m : ℕ} (v : Fin m → Fin d → ℝ) (lam : ℝ)
    (x : Fin d → ℝ) : (cappedDiagResidual v lam x).IsSymm := by
  exact (ridgeMap_isSymm v lam (Matrix.isSymm_diagonal x)).smul _

/-- The squared Frobenius norm of a diagonal matrix is the squared norm of its diagonal. -/
private theorem u2_frobInner_diagonal_self {d : ℕ} (x : Fin d → ℝ) :
    frobInner (Matrix.diagonal x) (Matrix.diagonal x) = x ⬝ᵥ x := by
  simp only [frobInner_eq_sum, Matrix.diagonal_apply, ite_mul, mul_ite,
    zero_mul, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, dotProduct]

private theorem u2_ridgeMap_diagonal_frob_le {d m : ℕ} (v : Fin m → Fin d → ℝ) {lam : ℝ}
    (hlam : 0 < lam) (x : Fin d → ℝ) :
    frobInner (ridgeMap v lam (Matrix.diagonal x)) (ridgeMap v lam (Matrix.diagonal x)) ≤
      x ⬝ᵥ x := by
  have hc := ridgeMap_frob_contraction v hlam (Matrix.diagonal x)
  rwa [u2_frobInner_diagonal_self] at hc

theorem cappedDiagResidual_frob_le {d m : ℕ} (v : Fin m → Fin d → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (x : Fin d → ℝ) :
    frobInner (cappedDiagResidual v lam x) (cappedDiagResidual v lam x) ≤ x ⬝ᵥ x := by
  obtain ⟨ha0, ha1⟩ := cappedRidgeResidual_scale_bounds v hlam
  have hcon := u2_ridgeMap_diagonal_frob_le v hlam x
  have hnn := frobInner_self_nonneg (ridgeMap v lam (Matrix.diagonal x))
  rw [cappedDiagResidual, frobInner_smul_left, frobInner_comm, frobInner_smul_left]
  exact ((mul_le_of_le_one_left (mul_nonneg ha0 hnn) ha1).trans
    (mul_le_of_le_one_left hnn ha1)).trans hcon

theorem measurable_cappedDiagResidual_entry {d m : ℕ} (lam : ℝ) (x : Fin d → ℝ) (a b : Fin d) :
    Measurable (fun v : Fin m → Fin d → ℝ => cappedDiagResidual v lam x a b) := by
  simp only [cappedDiagResidual, Matrix.smul_apply, smul_eq_mul, ridgeMap_apply,
    Matrix.sub_apply]
  refine (measurable_const.fun_div
    (measurable_const.fun_add (measurable_ridgeTrace lam))).fun_mul ?_
  refine measurable_const.fun_sub ?_
  apply OriginalEstimatesProof.measurable_liftMap_entry
  intro k
  simp only [Matrix.mulVec, dotProduct]
  apply Finset.measurable_fun_sum
  intro j _
  exact (measurable_ridgeGram_inverse_entry lam k j).fun_mul
    (OriginalEstimatesProof.measurable_constraintMap_entry _ j)

/-- The ridge map of any target ignores a zero row. -/
private theorem u2_ridgeMap_removeNth {d m : ℕ} (v : Fin (m + 1) → Fin d → ℝ)
    (i : Fin (m + 1)) (hzero : v i = 0) {lam : ℝ} (hlam : 0 < lam) (Z : Mat d) :
    ridgeMap v lam Z = ridgeMap (Fin.removeNth i v) lam Z := by
  symm
  apply ridgeMap_unique v hlam
  rw [ridgeNormal_apply, t1_liftMap_constraintMap_removeNth v i hzero, ← ridgeNormal_apply]
  exact ridgeMap_normal _ hlam _

/-- A zero row does not change the capped residual of a diagonal target. -/
theorem cappedDiagResidual_removeNth_of_zero {d m : ℕ} (v : Fin (m + 1) → Fin d → ℝ)
    (i : Fin (m + 1)) (hzero : v i = 0) {lam : ℝ} (hlam : 0 < lam) (x : Fin d → ℝ) :
    cappedDiagResidual v lam x = cappedDiagResidual (Fin.removeNth i v) lam x := by
  have htr : ridgeTrace v lam = ridgeTrace (Fin.removeNth i v) lam := by
    unfold ridgeTrace
    rw [← ridgeMap_one v lam, ← ridgeMap_one (Fin.removeNth i v) lam,
      u2_ridgeMap_removeNth v i hzero hlam]
  unfold cappedDiagResidual
  rw [htr, u2_ridgeMap_removeNth v i hzero hlam]

/-- Equivariance under the rotations fixing the target. -/
theorem cappedDiagResidual_rotate {d m : ℕ} (U : Rotation d) (v : Fin m → Fin d → ℝ)
    (lam : ℝ) (x : Fin d → ℝ)
    (hU : conjugate U (Matrix.diagonal x) = Matrix.diagonal x) :
    cappedDiagResidual (rotateSample U v) lam x = conjugate U (cappedDiagResidual v lam x) := by
  have h := ridgeMap_rotate U v lam (Matrix.diagonal x)
  rw [hU] at h
  unfold cappedDiagResidual
  rw [ridgeTrace_rotate, h, conjugate_smul]

/-- The reflection in the `i`-th coordinate hyperplane, as a rotation. -/
private theorem u3_exists_signFlip {d : ℕ} (i : Fin d) :
    ∃ U : Rotation d, ∀ (X : Mat d) (a b : Fin d),
      conjugate U X a b = (if a = i then -1 else 1) * X a b * (if b = i then -1 else 1) := by
  let s : Fin d → ℝ := fun j => if j = i then -1 else 1
  have hs : (fun j => s j * s j) = fun _ => (1 : ℝ) := by
    funext j
    simp only [s]
    split_ifs <;> norm_num
  refine ⟨⟨Matrix.diagonal s, (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mpr ?_⟩, ?_⟩
  · rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, hs, Matrix.diagonal_one]
  · intro X a b
    change (Matrix.diagonal s * X * (Matrix.diagonal s)ᵀ) a b = _
    rw [Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- The permutation matrix of the transposition of `i` and `j`, as a rotation. -/
private theorem u3_exists_swap {d : ℕ} (i j : Fin d) :
    ∃ U : Rotation d, ∀ (X : Mat d) (a b : Fin d),
      conjugate U X a b = X (Equiv.swap i j a) (Equiv.swap i j b) := by
  let σ : Equiv.Perm (Fin d) := Equiv.swap i j
  refine ⟨⟨σ.permMatrix ℝ, (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mpr ?_⟩, ?_⟩
  · rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel,
      Matrix.permMatrix_one]
  · intro X a b
    change (σ.permMatrix ℝ * X * (σ.permMatrix ℝ)ᵀ) a b = _
    rw [Matrix.transpose_permMatrix, PEquiv.toMatrix_toPEquiv_mul,
      PEquiv.mul_toMatrix_toPEquiv]
    simp only [σ, Matrix.submatrix_apply, id, Equiv.swap_inv, Equiv.symm_swap]

/-- The mean of the `2k`-th power of a `U`-equivariant function is invariant under `U`. -/
private theorem u3_mean_conjugate {d n : ℕ} (k : ℕ)
    (F : (Fin n → Fin d → ℝ) → Mat d)
    (hFm : ∀ a b, Measurable (fun v => F v a b)) (K : ℝ) (hK : 0 ≤ K)
    (hFb : ∀ v a b, |F v a b| ≤ K) (U : Rotation d)
    (hrot : ∀ v, F (rotateSample U v) = conjugate U (F v)) :
    conjugate U (fun a b => ∫ v, (F v ^ (2 * k)) a b ∂gaussianSample d n) =
      (fun a b => ∫ v, (F v ^ (2 * k)) a b ∂gaussianSample d n) := by
  have hQ (a b : Fin d) : Integrable (fun v => (F v ^ (2 * k)) a b) (gaussianSample d n) :=
    integrable_bounded (measurable_matrix_power_entries F hFm (2 * k) a b)
      (fun v => matrix_power_abs_le hK (hFb v) (2 * k) a b)
  ext a b
  calc
    _ = ∫ v, conjugate U (F v ^ (2 * k)) a b ∂gaussianSample d n :=
      (integral_conjugate_entry U (fun v => F v ^ (2 * k)) hQ a b).symm
    _ = ∫ v, (F (rotateSample U v) ^ (2 * k)) a b ∂gaussianSample d n := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun v => by
        have he : F (rotateSample U v) ^ (2 * k) = conjugate U (F v ^ (2 * k)) := by
          rw [hrot v, t5_conjugate_pow]
        exact congrArg (fun A : Mat d => A a b) he.symm)
    _ = _ := integral_rotateSample U (fun v => (F v ^ (2 * k)) a b)

/-- **Two-block isotropy.** If a bounded symmetric matrix function of a Gaussian sample is
equivariant under every rotation fixing `diag ϵ` (in particular, coordinate sign changes and
the permutations preserving the blocks of `ϵ`), the mean of each even power is constant on the
two blocks, so its squared Frobenius norm is at most `3/d` times the squared mean trace. -/
theorem mean_pow_frob_le_of_pattern {d n : ℕ} (hd : 2 ≤ d) (k : ℕ)
    (F : (Fin n → Fin d → ℝ) → Mat d) (hF : ∀ v, (F v).IsSymm)
    (hFm : ∀ a b, Measurable (fun v => F v a b)) (K : ℝ) (hK : 0 ≤ K)
    (hFb : ∀ v a b, |F v a b| ≤ K)
    (hrot : ∀ U : Rotation d,
      conjugate U (Matrix.diagonal (twoValuedPattern d)) = Matrix.diagonal (twoValuedPattern d) →
        ∀ v, F (rotateSample U v) = conjugate U (F v)) :
    frobInner (fun a b => ∫ v, (F v ^ (2 * k)) a b ∂gaussianSample d n)
        (fun a b => ∫ v, (F v ^ (2 * k)) a b ∂gaussianSample d n) ≤
      3 / d * (∫ v, (F v ^ (2 * k)).trace ∂gaussianSample d n) ^ 2 := by
  let H : Mat d := fun a b => ∫ v, (F v ^ (2 * k)) a b ∂gaussianSample d n
  have hinv (U : Rotation d)
      (hU : conjugate U (Matrix.diagonal (twoValuedPattern d)) =
        Matrix.diagonal (twoValuedPattern d)) : conjugate U H = H :=
    u3_mean_conjugate k F hFm K hK hFb U (hrot U hU)
  -- off-diagonal entries vanish (coordinate sign changes)
  have hoff (a b : Fin d) (hab : a ≠ b) : H a b = 0 := by
    obtain ⟨U, hUX⟩ := u3_exists_signFlip a
    have hU : conjugate U (Matrix.diagonal (twoValuedPattern d)) =
        Matrix.diagonal (twoValuedPattern d) := by
      ext x y
      rw [hUX]
      by_cases hxy : x = y
      · subst hxy
        simp only [Matrix.diagonal_apply_eq]
        split_ifs <;> ring
      · simp only [Matrix.diagonal_apply_ne _ hxy]
        ring
    have h := congrFun (congrFun (hinv U hU) a) b
    rw [hUX] at h
    simp only [ite_true, hab.symm, ite_false] at h
    linarith
  -- diagonal entries are constant on the blocks (transpositions inside a block)
  have hblock (a b : Fin d) (hab : ((a : ℕ) < d / 2 ↔ (b : ℕ) < d / 2)) : H a a = H b b := by
    obtain ⟨U, hUX⟩ := u3_exists_swap a b
    have hpab : twoValuedPattern d a = twoValuedPattern d b := by
      by_cases ha : (a : ℕ) < d / 2
      · have hb : (b : ℕ) < d / 2 := hab.mp ha
        simp only [twoValuedPattern, ha, hb, ite_true]
      · have hb : ¬ (b : ℕ) < d / 2 := fun hb => ha (hab.mpr hb)
        simp only [twoValuedPattern, ha, hb, ite_false]
    have hpσ (x : Fin d) : twoValuedPattern d (Equiv.swap a b x) = twoValuedPattern d x := by
      rw [Equiv.swap_apply_def]
      split_ifs with h1 h2
      · subst h1
        exact hpab.symm
      · subst h2
        exact hpab
      · rfl
    have hU : conjugate U (Matrix.diagonal (twoValuedPattern d)) =
        Matrix.diagonal (twoValuedPattern d) := by
      ext x y
      rw [hUX]
      by_cases hxy : x = y
      · subst hxy
        simp only [Matrix.diagonal_apply_eq, hpσ]
      · have hσ : Equiv.swap a b x ≠ Equiv.swap a b y :=
          fun h => hxy ((Equiv.swap a b).injective h)
        simp only [Matrix.diagonal_apply_ne _ hxy, Matrix.diagonal_apply_ne _ hσ]
    have h := congrFun (congrFun (hinv U hU) a) a
    rw [hUX, Equiv.swap_apply_left] at h
    exact h.symm
  -- diagonal entries are nonnegative
  have hdiag (a : Fin d) : 0 ≤ H a a := by
    show 0 ≤ ∫ v, (F v ^ (2 * k)) a a ∂gaussianSample d n
    apply integral_nonneg
    intro v
    have hS : (F v ^ k).IsSymm := (hF v).pow k
    show 0 ≤ (F v ^ (2 * k)) a a
    rw [two_mul, pow_add, Matrix.mul_apply]
    apply Finset.sum_nonneg
    intro c _
    rw [hS.apply a c]
    exact mul_self_nonneg _
  -- each block has at least `⌊d/2⌋` elements
  have hcard (a : Fin d) : ((d / 2 : ℕ) : ℝ) * H a a ≤ ∑ b, H b b := by
    let off : ℕ := if (a : ℕ) < d / 2 then 0 else d / 2
    have hoffle : off + d / 2 ≤ d := by
      simp only [off]
      split_ifs <;> omega
    let φ : Fin (d / 2) ↪ Fin d :=
      ⟨fun j => ⟨(j : ℕ) + off, by omega⟩, by
        intro x y hxy
        simp only [Fin.mk.injEq] at hxy
        exact Fin.ext (by omega)⟩
    have hφ (j : Fin (d / 2)) : H (φ j) (φ j) = H a a := by
      apply hblock
      have hj := j.isLt
      change ((j : ℕ) + off < d / 2 ↔ (a : ℕ) < d / 2)
      simp only [off]
      split_ifs with h
      · simp only [h, iff_true]
        omega
      · simp only [h, iff_false]
        omega
    calc ((d / 2 : ℕ) : ℝ) * H a a = ∑ j : Fin (d / 2), H (φ j) (φ j) := by
          simp only [hφ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ∑ b ∈ Finset.univ.map φ, H b b :=
          (Finset.sum_map Finset.univ φ (fun b => H b b)).symm
      _ ≤ ∑ b, H b b := Finset.sum_le_univ_sum_of_nonneg (fun b => hdiag b)
  -- assemble
  have htr : (∫ v, (F v ^ (2 * k)).trace ∂gaussianSample d n) = ∑ a, H a a := by
    change (∫ v, ∑ a : Fin d, (F v ^ (2 * k)) a a ∂gaussianSample d n) =
      ∑ a : Fin d, ∫ v, (F v ^ (2 * k)) a a ∂gaussianSample d n
    exact integral_finsetSum _ (fun a _ => integrable_bounded
      (measurable_matrix_power_entries F hFm (2 * k) a a)
      (fun v => matrix_power_abs_le hK (hFb v) (2 * k) a a))
  have hfrob : frobInner H H = ∑ a, H a a * H a a := by
    rw [frobInner_eq_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_eq_single a]
    · intro b _ hba
      rw [hoff a b (Ne.symm hba)]
      ring
    · intro h
      exact absurd (Finset.mem_univ a) h
  change frobInner H H ≤ 3 / d * (∫ v, (F v ^ (2 * k)).trace ∂gaussianSample d n) ^ 2
  rw [hfrob, htr]
  set T := ∑ b, H b b with hT_def
  have hm : (0 : ℝ) < ((d / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d / 2)
  have hdR : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have h3 : (d : ℝ) ≤ 3 * ((d / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : d ≤ 3 * (d / 2))
  have hT : 0 ≤ T := Finset.sum_nonneg (fun a _ => hdiag a)
  have hsum : ∑ a, H a a * H a a ≤ ∑ a, H a a * (T / ((d / 2 : ℕ) : ℝ)) := by
    apply Finset.sum_le_sum
    intro a _
    apply mul_le_mul_of_nonneg_left _ (hdiag a)
    rw [le_div_iff₀ hm]
    linarith [hcard a]
  have hsum2 : ∑ a, H a a * (T / ((d / 2 : ℕ) : ℝ)) = T * (T / ((d / 2 : ℕ) : ℝ)) := by
    rw [← Finset.sum_mul]
  have hfin : T * (T / ((d / 2 : ℕ) : ℝ)) ≤ 3 / d * T ^ 2 := by
    rw [show T * (T / ((d / 2 : ℕ) : ℝ)) = T ^ 2 / ((d / 2 : ℕ) : ℝ) by ring,
      div_le_iff₀ hm]
    have h1 : (1 : ℝ) ≤ 3 / d * ((d / 2 : ℕ) : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hdR]
      linarith
    nlinarith [sq_nonneg T]
  linarith [hsum, hsum2, hfin]

/-- **Doubling with a mean bound.** The Efron–Stein form of `integral_trace_pow_double_le`, with
the isotropy step replaced by an explicit bound on the Frobenius norm of the mean. -/
theorem integral_trace_pow_double_le_of_mean {d n : ℕ} (hd : 0 < d) (k : ℕ)
    (F : (Fin n → Fin d → ℝ) → Mat d) (G : Fin n → (Fin n → Fin d → ℝ) → Mat d)
    (hF : ∀ v, (F v).IsSymm) (hFm : ∀ a b, Measurable (fun v => F v a b))
    (hGm : ∀ i a b, Measurable (fun v => G i v a b))
    (K : ℝ) (hK : 0 ≤ K) (hFb : ∀ v a b, |F v a b| ≤ K) (hGb : ∀ i v a b, |G i v a b| ≤ K)
    (hdel : ∀ i v z, G i (Function.update v i z) = G i v) {c : ℝ}
    (hmean : frobInner (fun a b => ∫ v, (F v ^ (2 * k)) a b ∂gaussianSample d n)
        (fun a b => ∫ v, (F v ^ (2 * k)) a b ∂gaussianSample d n) ≤
      c / d * (∫ v, (F v ^ (2 * k)).trace ∂gaussianSample d n) ^ 2) :
    ∫ v, (F v ^ (4 * k)).trace ∂gaussianSample d n ≤
      c / d * (∫ v, (F v ^ (2 * k)).trace ∂gaussianSample d n) ^ 2 +
        ∑ i, ∫ v, frobInner (F v ^ (2 * k) - G i v ^ (2 * k)) (F v ^ (2 * k) - G i v ^ (2 * k))
          ∂gaussianSample d n := by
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
  have htrace : (∫ v, frobInner (A v) (A v) ∂gaussianSample d n) =
      ∫ v, (F v ^ (4 * k)).trace ∂gaussianSample d n := by
    apply integral_congr_ae
    refine Filter.Eventually.of_forall (fun v => ?_)
    change frobInner (F v ^ (2 * k)) (F v ^ (2 * k)) = (F v ^ (4 * k)).trace
    rw [frobInner, Matrix.transpose_pow, (hF v).eq, ← pow_add,
      show 2 * k + 2 * k = 4 * k by ring]
  change (∫ v, frobInner (A v) (A v) ∂gaussianSample d n) -
      frobInner (fun a b => ∫ v, (F v ^ (2 * k)) a b ∂gaussianSample d n)
        (fun a b => ∫ v, (F v ^ (2 * k)) a b ∂gaussianSample d n) ≤
    ∑ i, ∫ v, frobInner (F v ^ (2 * k) - G i v ^ (2 * k)) (F v ^ (2 * k) - G i v ^ (2 * k))
      ∂gaussianSample d n at hES
  rw [htrace] at hES
  linarith only [hES, hmean]

/-! ## One row -/

private theorem u4_entry_abs_le {d m : ℕ} (v : Fin m → Fin d → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (x : Fin d → ℝ) (hx : x ⬝ᵥ x ≤ 1) (a b : Fin d) : |cappedDiagResidual v lam x a b| ≤ 1 := by
  have hh := ((entry_square_le_frobInner (cappedDiagResidual v lam x) a b).trans
    (cappedDiagResidual_frob_le v hlam x)).trans hx
  have ha := abs_nonneg (cappedDiagResidual v lam x a b)
  have hs := sq_abs (cappedDiagResidual v lam x a b)
  nlinarith only [hh, ha, hs]

open RidgeClipping in
/-- The trace of the capped diagonal residual is bounded: `(Tr Ĝ)² ≤ 8192`. -/
private theorem u4_trace_sq_le {d m : ℕ} (v : Fin m → Fin d → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (x : Fin d → ℝ) (hx : x ⬝ᵥ x ≤ 1) :
    ((cappedDiagResidual v lam x).trace) ^ 2 ≤ 8192 := by
  have hJ := ridgeTrace_nonneg v hlam
  obtain ⟨_, _, _, hk⟩ := smoothScale_bounds (by norm_num : (0 : ℝ) < 8192) hJ
  have htr : (ridgeMap v lam (Matrix.diagonal x)).trace =
      frobInner (ridgeResidual v lam) (Matrix.diagonal x) := by
    rw [← frobInner_one_left, ← ridgeMap_selfAdjoint, ridgeMap_one]
  have hcs := CompressedLiftGram.frobInner_sq_le_self_mul_self (ridgeResidual v lam)
    (Matrix.diagonal x)
  rw [u2_frobInner_diagonal_self] at hcs
  have hY := ridgeResidual_frob_le_trace v hlam
  have hx0 : 0 ≤ x ⬝ᵥ x := by simpa using dotProduct_star_self_nonneg x
  have h1 : (frobInner (ridgeResidual v lam) (Matrix.diagonal x)) ^ 2 ≤ ridgeTrace v lam := by
    calc _ ≤ frobInner (ridgeResidual v lam) (ridgeResidual v lam) * (x ⬝ᵥ x) := hcs
      _ ≤ ridgeTrace v lam * 1 := mul_le_mul hY hx hx0 hJ
      _ = _ := mul_one _
  rw [cappedDiagResidual, Matrix.trace_smul, smul_eq_mul, htr, mul_pow]
  calc _ ≤ (smoothScale 8192 (ridgeTrace v lam)) ^ 2 * ridgeTrace v lam :=
        mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    _ ≤ 8192 := hk

private theorem u4_trace_abs_le {d m : ℕ} (v : Fin m → Fin d → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (x : Fin d → ℝ) (hx : x ⬝ᵥ x ≤ 1) : |(cappedDiagResidual v lam x).trace| ≤ 128 := by
  have hh := u4_trace_sq_le v hlam x hx
  have ha := abs_nonneg (cappedDiagResidual v lam x).trace
  have hs := sq_abs (cappedDiagResidual v lam x).trace
  nlinarith only [hh, ha, hs]

private theorem u4_vec_add_energy_le {d : ℕ} (u v : Fin d → ℝ) :
    (u + v) ⬝ᵥ (u + v) ≤ 2 * (u ⬝ᵥ u) + 2 * (v ⬝ᵥ v) := by
  change (∑ i, (u i + v i) * (u i + v i)) ≤ _
  calc
    _ ≤ ∑ i, (2 * (u i) ^ 2 + 2 * (v i) ^ 2) :=
      Finset.sum_le_sum (fun i _ => by nlinarith [sq_nonneg (u i - v i)])
    _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum, dotProduct, pow_two]

private theorem u4_frob_smul {d : ℕ} (a : ℝ) (C : Mat d) :
    frobInner (a • C) (a • C) = a ^ 2 * frobInner C C := by
  rw [frobInner_smul_left, frobInner_comm, frobInner_smul_left, frobInner_comm]
  ring

open RidgeClipping in
/-- The row delta of the capped diagonal residual: a rank-one term with coefficient controlled by
the quadratic form of `Ĝ = cappedDiagResidual v0 λ x`, plus a multiple of `ρ(diag x)` whose
coefficient is the change of the cap. -/
private theorem u4_coefficients {d m : ℕ} (v0 : Fin m → Fin d → ℝ) (i : Fin m)
    (hzero : v0 i = 0) {lam : ℝ} (hlam : 0 < lam) (x z : Fin d → ℝ) :
    ∃ u w : ℝ, 0 ≤ w ∧
      |u| ≤ (1 / lam) * |z ⬝ᵥ (cappedDiagResidual v0 lam x *ᵥ z)| ∧
      w ≤ (8192 / lam) * ((z ⬝ᵥ (ridgeResidual v0 lam *ᵥ z)) / (8192 + ridgeTrace v0 lam)) ^ 2 ∧
      cappedDiagResidual (Function.update v0 i z) lam x - cappedDiagResidual v0 lam x =
        -u • ridgeMap v0 lam (vecMulVec z z) + w • ridgeMap v0 lam (Matrix.diagonal x) := by
  let v := Function.update v0 i z
  let A := vecMulVec z z
  let C := ridgeResidual v0 lam
  let J := ridgeTrace v0 lam
  let q := z ⬝ᵥ (C *ᵥ z)
  let s := frobInner A (ridgeMap v0 lam A)
  let R0 := ridgeMap v0 lam (Matrix.diagonal x)
  let p := z ⬝ᵥ (R0 *ᵥ z)
  have hv : v i = z := by simp [v]
  have hdel : ridgeDeleteRow v i = v0 := ridgeDeleteRow_update_of_zero v0 i hzero z
  have hJ : 0 ≤ J := ridgeTrace_nonneg v0 hlam
  have hs : 0 ≤ s := ridgeMap_positive v0 hlam A
  have hq : q ^ 2 ≤ s * J := by
    have hh := ridge_deleted_row_weighted_cauchy v i hlam
    simpa only [hdel, hv, ridge_frob_rankOne, A, C, J, q, s] using hh
  have hR1 : ridgeMap v lam (Matrix.diagonal x) = R0 - (p / (lam + s)) • ridgeMap v0 lam A := by
    have hh := ridgeMap_deleted_row_update v i hlam (Matrix.diagonal x)
    simpa only [hdel, hv, ridge_frob_rankOne, A, R0, p, s] using hh
  have htrace : ridgeTrace v lam = updatedEnergy lam J q s := by
    have hh := ridgeTrace_deleted_row_update v i hlam
    simpa only [hdel, hv, ridge_frob_rankOne, A, C, J, q, s, updatedEnergy] using hh
  let a0 := smoothScale 8192 J
  let a1 := smoothScale 8192 (updatedEnergy lam J q s)
  have hd : 0 < lam + s := by linarith
  have hK := (updatedEnergy_nonneg hlam hJ hs hq).1
  have hnew : 0 < 8192 + updatedEnergy lam J q s := by linarith
  have hold : 0 < 8192 + J := by linarith
  have hden := smooth_update_denominator (by norm_num : (0 : ℝ) < 8192) hlam hJ hs hq
  have hGz : z ⬝ᵥ (cappedDiagResidual v0 lam x *ᵥ z) = a0 * p := by
    simp only [cappedDiagResidual, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    rfl
  refine ⟨a1 * (p / (lam + s)), a1 - a0,
    (smooth_update_scale_difference (by norm_num) hlam hJ hs hq).1, ?_,
    (smooth_update_scale_difference (by norm_num) hlam hJ hs hq).2, ?_⟩
  · rw [hGz]
    have hleft : |a1 * (p / (lam + s))| =
        8192 * |p| / ((8192 + updatedEnergy lam J q s) * (lam + s)) := by
      change |smoothScale 8192 (updatedEnergy lam J q s) * (p / (lam + s))| = _
      rw [smoothScale, abs_mul, abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8192),
        abs_of_pos hnew, abs_of_pos hd]
      field_simp [hnew.ne', hd.ne']
    have hright : (1 / lam) * |a0 * p| = 8192 * |p| / (lam * (8192 + J)) := by
      change (1 / lam) * |smoothScale 8192 J * p| = _
      rw [smoothScale, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8192),
        abs_of_pos hold]
      field_simp [hlam.ne', hold.ne']
    rw [hleft, hright]
    exact div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (abs_nonneg p))
      (mul_pos hlam hold) hden
  · change cappedDiagResidual v lam x - cappedDiagResidual v0 lam x = _
    rw [cappedDiagResidual, cappedDiagResidual, htrace, hR1]
    change a1 • (R0 - (p / (lam + s)) • ridgeMap v0 lam A) - a0 • R0 =
      -(a1 * (p / (lam + s))) • ridgeMap v0 lam A + (a1 - a0) • R0
    module

/-- Directional domination of the row delta of the capped diagonal residual. -/
private theorem u4_directional_domination {d m : ℕ} (v0 : Fin m → Fin d → ℝ) (i : Fin m)
    (hzero : v0 i = 0) {lam : ℝ} (hlam : 0 < lam) (x : Fin d → ℝ) (hx : x ⬝ᵥ x ≤ 1)
    (y z : Fin d → ℝ) :
    ((cappedDiagResidual (Function.update v0 i z) lam x - cappedDiagResidual v0 lam x) *ᵥ y) ⬝ᵥ
        ((cappedDiagResidual (Function.update v0 i z) lam x - cappedDiagResidual v0 lam x) *ᵥ y) ≤
      2 * (1 / lam) ^ 2 * ((z ⬝ᵥ (cappedDiagResidual v0 lam x *ᵥ z)) ^ 2 *
          ((ridgeMap v0 lam (vecMulVec z z) *ᵥ y) ⬝ᵥ (ridgeMap v0 lam (vecMulVec z z) *ᵥ y))) +
        2 * (8192 / lam) ^ 2 *
          (((z ⬝ᵥ (ridgeResidual v0 lam *ᵥ z)) / (8192 + ridgeTrace v0 lam)) ^ 4 * (y ⬝ᵥ y)) := by
  obtain ⟨u, w, hw0, hu, hw, hD⟩ := u4_coefficients v0 i hzero hlam x z
  let a := z ⬝ᵥ (cappedDiagResidual v0 lam x *ᵥ z)
  let t := (z ⬝ᵥ (ridgeResidual v0 lam *ᵥ z)) / (8192 + ridgeTrace v0 lam)
  let Y := ridgeMap v0 lam (vecMulVec z z) *ᵥ y
  let V := ridgeMap v0 lam (Matrix.diagonal x) *ᵥ y
  have hu2 : u ^ 2 ≤ (1 / lam) ^ 2 * a ^ 2 := by
    have hh := pow_le_pow_left₀ (abs_nonneg u) hu 2
    simpa only [mul_pow, sq_abs] using hh
  have hw2 : w ^ 2 ≤ (8192 / lam) ^ 2 * t ^ 4 := by
    have hh := pow_le_pow_left₀ hw0 hw 2
    simpa only [mul_pow, ← pow_mul] using hh
  have hY : 0 ≤ Y ⬝ᵥ Y := by simpa using dotProduct_star_self_nonneg Y
  have hV0 : 0 ≤ V ⬝ᵥ V := by simpa using dotProduct_star_self_nonneg V
  have hy0 : 0 ≤ y ⬝ᵥ y := by simpa using dotProduct_star_self_nonneg y
  have hR0 := (u2_ridgeMap_diagonal_frob_le v0 hlam x).trans hx
  have hV : V ⬝ᵥ V ≤ y ⬝ᵥ y :=
    (matrix_mulVec_energy_le_frob _ y).trans (by nlinarith only [hR0, hy0])
  rw [hD, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
  have hsum := u4_vec_add_energy_le (-u • Y) (w • V)
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul] at hsum
  change (-u • Y + w • V) ⬝ᵥ (-u • Y + w • V) ≤ 2 * (1 / lam) ^ 2 * (a ^ 2 * (Y ⬝ᵥ Y)) +
    2 * (8192 / lam) ^ 2 * (t ^ 4 * (y ⬝ᵥ y))
  calc _ ≤ 2 * u ^ 2 * (Y ⬝ᵥ Y) + 2 * w ^ 2 * (V ⬝ᵥ V) := by nlinarith only [hsum]
    _ ≤ 2 * ((1 / lam) ^ 2 * a ^ 2) * (Y ⬝ᵥ Y) + 2 * ((8192 / lam) ^ 2 * t ^ 4) * (y ⬝ᵥ y) :=
      add_le_add (mul_le_mul_of_nonneg_right (by nlinarith only [hu2]) hY)
        (mul_le_mul (by nlinarith only [hw2]) hV hV0 (by positivity))
    _ = _ := by ring

/-- Frobenius domination of the row delta of the capped diagonal residual. -/
private theorem u4_frob_domination {d m : ℕ} (v0 : Fin m → Fin d → ℝ) (i : Fin m)
    (hzero : v0 i = 0) {lam : ℝ} (hlam : 0 < lam) (x : Fin d → ℝ) (hx : x ⬝ᵥ x ≤ 1)
    (z : Fin d → ℝ) :
    frobInner (cappedDiagResidual (Function.update v0 i z) lam x - cappedDiagResidual v0 lam x)
        (cappedDiagResidual (Function.update v0 i z) lam x - cappedDiagResidual v0 lam x) ≤
      2 * (1 / lam) ^ 2 * ((z ⬝ᵥ (cappedDiagResidual v0 lam x *ᵥ z)) ^ 2 * (z ⬝ᵥ z) ^ 2) +
        2 * (8192 / lam) ^ 2 *
          ((z ⬝ᵥ (ridgeResidual v0 lam *ᵥ z)) / (8192 + ridgeTrace v0 lam)) ^ 4 := by
  obtain ⟨u, w, hw0, hu, hw, hD⟩ := u4_coefficients v0 i hzero hlam x z
  let a := z ⬝ᵥ (cappedDiagResidual v0 lam x *ᵥ z)
  let t := (z ⬝ᵥ (ridgeResidual v0 lam *ᵥ z)) / (8192 + ridgeTrace v0 lam)
  let Y := ridgeMap v0 lam (vecMulVec z z)
  let R := ridgeMap v0 lam (Matrix.diagonal x)
  have hu2 : u ^ 2 ≤ (1 / lam) ^ 2 * a ^ 2 := by
    have hh := pow_le_pow_left₀ (abs_nonneg u) hu 2
    simpa only [mul_pow, sq_abs] using hh
  have hw2 : w ^ 2 ≤ (8192 / lam) ^ 2 * t ^ 4 := by
    have hh := pow_le_pow_left₀ hw0 hw 2
    simpa only [mul_pow, ← pow_mul] using hh
  have hYe : frobInner Y Y ≤ (z ⬝ᵥ z) ^ 2 :=
    (ridgeMap_frob_contraction v0 hlam (vecMulVec z z)).trans_eq
      (frobInner_vecMulVec_self_same z)
  have hR0 : frobInner R R ≤ 1 := (u2_ridgeMap_diagonal_frob_le v0 hlam x).trans hx
  rw [hD]
  have hs := t3_frob_add_le_two (-u • Y) (w • R)
  rw [u4_frob_smul, u4_frob_smul, neg_sq] at hs
  change frobInner (-u • Y + w • R) (-u • Y + w • R) ≤
    2 * (1 / lam) ^ 2 * (a ^ 2 * (z ⬝ᵥ z) ^ 2) + 2 * (8192 / lam) ^ 2 * t ^ 4
  calc _ ≤ 2 * (u ^ 2 * frobInner Y Y) + 2 * (w ^ 2 * frobInner R R) := hs
    _ ≤ 2 * ((1 / lam) ^ 2 * a ^ 2 * (z ⬝ᵥ z) ^ 2) + 2 * ((8192 / lam) ^ 2 * t ^ 4 * 1) :=
      add_le_add
        (mul_le_mul_of_nonneg_left (mul_le_mul hu2 hYe (frobInner_self_nonneg _) (by positivity))
          (by norm_num))
        (mul_le_mul_of_nonneg_left (mul_le_mul hw2 hR0 (frobInner_self_nonneg _) (by positivity))
          (by norm_num))
    _ = _ := by ring

/-- Directional second moment of the row delta of the capped diagonal residual:
`E_z |D y|² ≤ 10¹⁴/(λ² d³) |y|²`. -/
private theorem u4_directional_le {d m : ℕ} (hd : 0 < d) (v0 : Fin m → Fin d → ℝ) (i : Fin m)
    (hzero : v0 i = 0) {lam : ℝ} (hlam : 0 < lam) (x : Fin d → ℝ) (hx : x ⬝ᵥ x ≤ 1)
    (y : Fin d → ℝ) :
    ∫ z, ((cappedDiagResidual (Function.update v0 i z) lam x - cappedDiagResidual v0 lam x) *ᵥ y)
        ⬝ᵥ ((cappedDiagResidual (Function.update v0 i z) lam x - cappedDiagResidual v0 lam x) *ᵥ y)
        ∂gaussianPoint d ≤ (10 ^ 14 / (lam ^ 2 * (d : ℝ) ^ 3)) * (y ⬝ᵥ y) := by
  let G := cappedDiagResidual v0 lam x
  let P := ridgeMap v0 lam
  let C := ridgeResidual v0 lam
  let a : (Fin d → ℝ) → ℝ := fun z => z ⬝ᵥ (G *ᵥ z)
  let t : (Fin d → ℝ) → ℝ := fun z => (z ⬝ᵥ (C *ᵥ z)) / (8192 + C.trace)
  let g : (Fin d → ℝ) → ℝ := fun z => (P (vecMulVec z z) *ᵥ y) ⬝ᵥ (P (vecMulVec z z) *ᵥ y)
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hy0 : 0 ≤ y ⬝ᵥ y := by simpa using dotProduct_star_self_nonneg y
  have hGs : G.IsSymm := cappedDiagResidual_isSymm v0 lam x
  have hGtr : |G.trace| ≤ 128 := u4_trace_abs_le v0 hlam x hx
  have hGe : frobInner G G ≤ 128 ^ 2 :=
    (cappedDiagResidual_frob_le v0 hlam x).trans (hx.trans (by norm_num))
  have hId : frobInner (P 1) (P 1) ≤ d := by
    simpa only [frobInner_one_one, Fintype.card_fin] using
      ridgeMap_frob_contraction v0 hlam (1 : Mat d)
  have hCs : C.IsSymm := ridgeResidual_isSymm v0 lam
  have hCt : 0 ≤ C.trace := ridgeTrace_nonneg v0 hlam
  have hCe : frobInner C C ≤ C.trace := ridgeResidual_frob_le_trace v0 hlam
  -- the rank-one fourth moment
  have hg := GaussianRidgeMoments.gaussianPoint_contraction_rankOne_mulVec_fourth_control P
    (ridgeMap_selfAdjoint v0 lam) (fun A hA => ridgeMap_isSymm v0 lam hA)
    (ridgeMap_frob_contraction v0 hlam) hId y
  -- the fourth moment of the quadratic form of `G`
  have hf : Integrable (fun z => (a z ^ 2) ^ 2) (gaussianPoint d) := by
    simpa only [a, ← pow_mul] using GaussianRidgeMoments.integrable_gaussianPoint_quadratic_pow G 4
  have hfb : ∫ z, (a z ^ 2) ^ 2 ∂gaussianPoint d ≤ 2 * (2304 / (d : ℝ)) ^ 4 := by
    have hh := GaussianRidgeMoments.integral_gaussianPoint_quadratic_even_le G hGs
      (by norm_num) hGtr hGe 2
    have he : (fun z => (a z ^ 2) ^ 2) = fun z => |z ⬝ᵥ (G *ᵥ z)| ^ (2 * 2) := by
      funext z
      rw [pow_abs_two_mul, ← pow_mul]
    rw [he]
    refine hh.trans (le_of_eq ?_)
    norm_num
  have hP : Continuous P := P.continuous_of_finiteDimensional
  have hY : Continuous (fun z : Fin d → ℝ => P (vecMulVec z z) *ᵥ y) := by fun_prop
  have hfg : Integrable (fun z => a z ^ 2 * g z) (gaussianPoint d) :=
    GaussianRidgeMoments.integrable_mul_of_squares (fun z => a z ^ 2) g
      (by dsimp only [a, g]; fun_prop) hf hg.1
  have hag : ∫ z, a z ^ 2 * g z ∂gaussianPoint d ≤ (2 * 10 ^ 9 / (d : ℝ) ^ 3) * (y ⬝ᵥ y) := by
    refine GaussianRidgeMoments.integral_mul_le_of_square_bounds (fun z => a z ^ 2) g hf hg.1
      hfg hfb hg.2 (by positivity) (by positivity) ?_
    have hnum : (2 * 2304 ^ 4 * 65536 : ℝ) ≤ (2 * 10 ^ 9) ^ 2 := by norm_num
    calc 2 * (2304 / (d : ℝ)) ^ 4 * (65536 / (d : ℝ) ^ 2 * (y ⬝ᵥ y) ^ 2)
        = (2 * 2304 ^ 4 * 65536) * (((d : ℝ)⁻¹) ^ 6 * (y ⬝ᵥ y) ^ 2) := by
          simp only [div_eq_mul_inv, ← inv_pow, mul_pow]
          ring
      _ ≤ (2 * 10 ^ 9) ^ 2 * (((d : ℝ)⁻¹) ^ 6 * (y ⬝ᵥ y) ^ 2) :=
          mul_le_mul_of_nonneg_right hnum (by positivity)
      _ = _ := by
          simp only [div_eq_mul_inv, ← inv_pow, mul_pow]
          ring
  -- the fourth moment of the cap coefficient
  have ht4 : Integrable (fun z => t z ^ 4) (gaussianPoint d) :=
    GaussianRidgeMoments.integrable_normalized_gaussianPoint_quadratic_pow C 8192 4
  have ht4b : ∫ z, t z ^ 4 ∂gaussianPoint d ≤ 2 * (18 / (d : ℝ)) ^ 4 := by
    have hh := GaussianRidgeMoments.normalized_gaussianPoint_quadratic_pow_even_le C hCs hCt hCe
      (by norm_num : (1 : ℝ) ≤ 8192) 2
    rw [show (2 * 2 : ℕ) = 4 from rfl] at hh
    refine hh.trans (le_of_eq ?_)
    norm_num
  -- integrate the pointwise domination
  have hpoint (z : Fin d → ℝ) :
      ((cappedDiagResidual (Function.update v0 i z) lam x - G) *ᵥ y) ⬝ᵥ
          ((cappedDiagResidual (Function.update v0 i z) lam x - G) *ᵥ y) ≤
        2 * (1 / lam) ^ 2 * (a z ^ 2 * g z) + 2 * (8192 / lam) ^ 2 * (t z ^ 4 * (y ⬝ᵥ y)) :=
    u4_directional_domination v0 i hzero hlam x hx y z
  have hint : Integrable (fun z => 2 * (1 / lam) ^ 2 * (a z ^ 2 * g z) +
      2 * (8192 / lam) ^ 2 * (t z ^ 4 * (y ⬝ᵥ y))) (gaussianPoint d) :=
    (hfg.const_mul _).add ((ht4.mul_const _).const_mul _)
  have hi := integral_mono_of_nonneg
    (Filter.Eventually.of_forall (fun z => by
      simpa using dotProduct_star_self_nonneg
        ((cappedDiagResidual (Function.update v0 i z) lam x - G) *ᵥ y))) hint
    (Filter.Eventually.of_forall hpoint)
  have hcalc : ∫ z, (2 * (1 / lam) ^ 2 * (a z ^ 2 * g z) +
      2 * (8192 / lam) ^ 2 * (t z ^ 4 * (y ⬝ᵥ y))) ∂gaussianPoint d =
      2 * (1 / lam) ^ 2 * ∫ z, a z ^ 2 * g z ∂gaussianPoint d +
        2 * (8192 / lam) ^ 2 * ((∫ z, t z ^ 4 ∂gaussianPoint d) * (y ⬝ᵥ y)) := by
    rw [integral_add (hfg.const_mul _) ((ht4.mul_const _).const_mul _), integral_const_mul,
      integral_const_mul, integral_mul_const]
  rw [hcalc] at hi
  have hb := hi.trans (add_le_add (mul_le_mul_of_nonneg_left hag (by positivity))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht4b hy0) (by positivity)))
  have h1d : 1 / (d : ℝ) ≤ 1 := by rw [div_le_one hdpos]; exact hdR
  have hbr : 4 * 10 ^ 9 + 4 * 8192 ^ 2 * 18 ^ 4 * (1 / (d : ℝ)) ≤ 10 ^ 14 := by
    nlinarith [h1d]
  calc _ ≤ 2 * (1 / lam) ^ 2 * (2 * 10 ^ 9 / (d : ℝ) ^ 3 * (y ⬝ᵥ y)) +
        2 * (8192 / lam) ^ 2 * (2 * (18 / (d : ℝ)) ^ 4 * (y ⬝ᵥ y)) := hb
    _ = (1 / (lam ^ 2 * (d : ℝ) ^ 3) * (y ⬝ᵥ y)) *
        (4 * 10 ^ 9 + 4 * 8192 ^ 2 * 18 ^ 4 * (1 / (d : ℝ))) := by
      field_simp
      ring
    _ ≤ (1 / (lam ^ 2 * (d : ℝ) ^ 3) * (y ⬝ᵥ y)) * 10 ^ 14 :=
      mul_le_mul_of_nonneg_left hbr (by positivity)
    _ = _ := by ring

/-- The numerical constant of the Frobenius moments. -/
private noncomputable def diagDeltaConstant (j : ℕ) : ℝ :=
  2^j * 2^(j-1) * (2*(8*((2*j:ℕ):ℝ)+2)^(2*(2*j))*(128^(2*j)+8192^(2*j)))

/-- Frobenius moments of the row delta of the capped diagonal residual:
`E_z ‖D‖_F^(2j) ≤ C_j/(λd)^(2j)` for each fixed order. -/
private theorem u4_frob_pow_le {d m : ℕ} (hd : 0 < d) (v0 : Fin m → Fin d → ℝ) (i : Fin m)
    (hzero : v0 i = 0) {lam : ℝ} (hlam : 0 < lam) (x : Fin d → ℝ) (hx : x ⬝ᵥ x ≤ 1)
    (j : ℕ) :
    ∫ z, frobInner (cappedDiagResidual (Function.update v0 i z) lam x -
        cappedDiagResidual v0 lam x) (cappedDiagResidual (Function.update v0 i z) lam x -
        cappedDiagResidual v0 lam x) ^ j ∂gaussianPoint d ≤
      diagDeltaConstant j * (1 / (lam * d)) ^ (2 * j) := by
  let G := cappedDiagResidual v0 lam x
  let C := ridgeResidual v0 lam
  let a : (Fin d → ℝ) → ℝ := fun z => z ⬝ᵥ (G *ᵥ z)
  let s : (Fin d → ℝ) → ℝ := fun z => z ⬝ᵥ z
  let t : (Fin d → ℝ) → ℝ := fun z => (z ⬝ᵥ (C *ᵥ z)) / (8192 + C.trace)
  let E : ℝ := 8 * ((2 * j : ℕ) : ℝ) + 2
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hE0 : (0 : ℝ) ≤ 8 * ((2 * j : ℕ) : ℝ) + 2 := by positivity
  have hGs : G.IsSymm := cappedDiagResidual_isSymm v0 lam x
  have hGtr : |G.trace| ≤ 128 := u4_trace_abs_le v0 hlam x hx
  have hGe : frobInner G G ≤ 128 ^ 2 :=
    (cappedDiagResidual_frob_le v0 hlam x).trans (hx.trans (by norm_num))
  have hCs : C.IsSymm := ridgeResidual_isSymm v0 lam
  have hCt : 0 ≤ C.trace := ridgeTrace_nonneg v0 hlam
  have hCe : frobInner C C ≤ C.trace := ridgeResidual_frob_le_trace v0 hlam
  -- the pointwise domination of the `j`-th power
  have hpoint (z : Fin d → ℝ) :
      frobInner (cappedDiagResidual (Function.update v0 i z) lam x - G)
          (cappedDiagResidual (Function.update v0 i z) lam x - G) ≤
        2 * (1 / lam) ^ 2 * (a z ^ 2 * s z ^ 2 + 8192 ^ 2 * t z ^ 4) := by
    have h := u4_frob_domination v0 i hzero hlam x hx z
    calc _ ≤ 2 * (1 / lam) ^ 2 * (a z ^ 2 * s z ^ 2) + 2 * (8192 / lam) ^ 2 * t z ^ 4 := h
      _ = _ := by ring
  have hpointj (z : Fin d → ℝ) :
      frobInner (cappedDiagResidual (Function.update v0 i z) lam x - G)
          (cappedDiagResidual (Function.update v0 i z) lam x - G) ^ j ≤
        (2 * (1 / lam) ^ 2) ^ j * 2 ^ (j - 1) *
          (a z ^ (2 * j) * s z ^ (2 * j) + 8192 ^ (2 * j) * t z ^ (2 * (2 * j))) := by
    have hb0 : 0 ≤ a z ^ 2 * s z ^ 2 := by positivity
    have hc0 : 0 ≤ 8192 ^ 2 * t z ^ 4 := by positivity
    calc _ ≤ (2 * (1 / lam) ^ 2 * (a z ^ 2 * s z ^ 2 + 8192 ^ 2 * t z ^ 4)) ^ j :=
          pow_le_pow_left₀ (frobInner_self_nonneg _) (hpoint z) j
      _ = (2 * (1 / lam) ^ 2) ^ j * (a z ^ 2 * s z ^ 2 + 8192 ^ 2 * t z ^ 4) ^ j := mul_pow _ _ _
      _ ≤ (2 * (1 / lam) ^ 2) ^ j *
          (2 ^ (j - 1) * ((a z ^ 2 * s z ^ 2) ^ j + (8192 ^ 2 * t z ^ 4) ^ j)) :=
          mul_le_mul_of_nonneg_left (add_pow_le hb0 hc0 j) (by positivity)
      _ = _ := by rw [pow_mul (8192 : ℝ) 2 j]; ring
  -- integrability of the dominating terms
  have hA2 : Integrable (fun z => (a z ^ (2 * j)) ^ 2) (gaussianPoint d) := by
    simpa only [a, ← pow_mul] using
      GaussianRidgeMoments.integrable_gaussianPoint_quadratic_pow G (2 * j * 2)
  have hS2 : Integrable (fun z => (s z ^ (2 * j)) ^ 2) (gaussianPoint d) := by
    simpa only [s, ← pow_mul] using
      GaussianRidgeMoments.integrable_gaussianPoint_squaredNorm_pow (d := d) (2 * j * 2)
  have hAS : Integrable (fun z => a z ^ (2 * j) * s z ^ (2 * j)) (gaussianPoint d) :=
    GaussianRidgeMoments.integrable_mul_of_squares (fun z => a z ^ (2 * j))
      (fun z => s z ^ (2 * j)) (by dsimp only [a, s]; fun_prop) hA2 hS2
  have hT : Integrable (fun z => t z ^ (2 * (2 * j))) (gaussianPoint d) :=
    GaussianRidgeMoments.integrable_normalized_gaussianPoint_quadratic_pow C 8192 (2 * (2 * j))
  -- the Gaussian moments
  have hA2b : ∫ z, (a z ^ (2 * j)) ^ 2 ∂gaussianPoint d ≤
      2 * ((E * 128) / d) ^ (2 * (2 * j)) := by
    have hh := GaussianRidgeMoments.integral_gaussianPoint_quadratic_even_le G hGs
      (by norm_num) hGtr hGe (2 * j)
    have he : (fun z => (a z ^ (2 * j)) ^ 2) = fun z => |z ⬝ᵥ (G *ᵥ z)| ^ (2 * (2 * j)) := by
      funext z
      rw [pow_abs_two_mul, ← pow_mul, mul_comm (2 * j) 2]
    rw [he]
    exact hh
  have hS2b : ∫ z, (s z ^ (2 * j)) ^ 2 ∂gaussianPoint d ≤ 2 * E ^ (2 * (2 * j)) := by
    have hh := GaussianRidgeMoments.integral_gaussianPoint_squaredNorm_even_le hd (2 * j)
    have he : (fun z => (s z ^ (2 * j)) ^ 2) = fun z => (z ⬝ᵥ z) ^ (2 * (2 * j)) := by
      funext z
      rw [← pow_mul, mul_comm (2 * j) 2]
    rw [he]
    exact hh
  have hTb : ∫ z, t z ^ (2 * (2 * j)) ∂gaussianPoint d ≤ 2 * (E / d) ^ (2 * (2 * j)) :=
    GaussianRidgeMoments.normalized_gaussianPoint_quadratic_pow_even_le C hCs hCt hCe
      (by norm_num) (2 * j)
  have hASb : ∫ z, a z ^ (2 * j) * s z ^ (2 * j) ∂gaussianPoint d ≤
      2 * E ^ (2 * (2 * j)) * 128 ^ (2 * j) * (1 / (d : ℝ)) ^ (2 * j) := by
    refine GaussianRidgeMoments.integral_mul_le_of_square_bounds (fun z => a z ^ (2 * j))
      (fun z => s z ^ (2 * j)) hA2 hS2 hAS hA2b hS2b
      (mul_nonneg (by norm_num) (pow_nonneg (div_nonneg (mul_nonneg hE0 (by norm_num))
        hdpos.le) _))
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hE0 _)) (by positivity))
        (by positivity)) (le_of_eq ?_)
    ring_nf
  have h1d : 1 / (d : ℝ) ≤ 1 := by rw [div_le_one hdpos]; exact hdR
  have hsec : (8192 : ℝ) ^ (2 * j) * ∫ z, t z ^ (2 * (2 * j)) ∂gaussianPoint d ≤
      8192 ^ (2 * j) * (2 * E ^ (2 * (2 * j)) * (1 / (d : ℝ)) ^ (2 * j)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine hTb.trans ?_
    rw [div_eq_mul_one_div E, mul_pow, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hE0 _)
    exact pow_le_pow_of_le_one (by positivity) h1d (by omega)
  -- integrate
  have hint : Integrable (fun z => (2 * (1 / lam) ^ 2) ^ j * 2 ^ (j - 1) *
      (a z ^ (2 * j) * s z ^ (2 * j) + 8192 ^ (2 * j) * t z ^ (2 * (2 * j)))) (gaussianPoint d) :=
    (hAS.add (hT.const_mul _)).const_mul _
  have hi := integral_mono_of_nonneg
    (Filter.Eventually.of_forall (fun z => pow_nonneg (frobInner_self_nonneg
      (cappedDiagResidual (Function.update v0 i z) lam x - G)) j)) hint
    (Filter.Eventually.of_forall hpointj)
  rw [integral_const_mul, integral_add hAS (hT.const_mul _), integral_const_mul] at hi
  calc _ ≤ _ := hi
    _ ≤ (2 * (1 / lam) ^ 2) ^ j * 2 ^ (j - 1) *
        (2 * E ^ (2 * (2 * j)) * 128 ^ (2 * j) * (1 / (d : ℝ)) ^ (2 * j) +
          8192 ^ (2 * j) * (2 * E ^ (2 * (2 * j)) * (1 / (d : ℝ)) ^ (2 * j))) :=
        mul_le_mul_of_nonneg_left (add_le_add hASb hsec) (by positivity)
    _ = ((2 : ℝ) ^ j * 2 ^ (j - 1) * (2 * E ^ (2 * (2 * j)) * (128 ^ (2 * j) + 8192 ^ (2 * j)))) *
        (1 / (lam * d)) ^ (2 * j) := by ring
    _ = _ := by dsimp [diagDeltaConstant,E]

/-- One row's contribution to the variance of the `n`-th power of the capped residual of a unit
diagonal target. -/
theorem integral_diagRowDelta_pow_diff_le_all (N : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {d m : ℕ}, 0 < d → ∀ (v0 : Fin m → Fin d → ℝ) (i : Fin m), v0 i = 0 →
      ∀ {lam : ℝ}, 0 < lam → ∀ (x : Fin d → ℝ), x ⬝ᵥ x ≤ 1 → ∀ {n : ℕ}, 1 ≤ n →
        n ≤ N →
        ∫ z, frobInner (cappedDiagResidual (Function.update v0 i z) lam x ^ n -
            cappedDiagResidual v0 lam x ^ n) (cappedDiagResidual (Function.update v0 i z) lam x ^ n -
            cappedDiagResidual v0 lam x ^ n) ∂gaussianPoint d ≤
          C / (lam ^ 2 * (d : ℝ) ^ 3) * (cappedDiagResidual v0 lam x ^ (2 * (n - 1))).trace +
            C * ∑ j ∈ Finset.Icc 2 n,
              ‖cappedDiagResidual v0 lam x‖ ^ (2 * (n - j)) * (1 / (lam * d)) ^ (2 * j) := by
  let V := ∑ j ∈ Finset.range (N+1), diagDeltaConstant j
  have hV (j) : 0 ≤ diagDeltaConstant j := by dsimp [diagDeltaConstant]; positivity
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun j _ => hV j
  let B := 1+2*(N:ℝ)^2*10^14+2*(N:ℝ)*4^N*V
  have hB : 1 ≤ B := by dsimp [B]; linarith [mul_nonneg (show 0 ≤ 2*(N:ℝ)*4^N by positivity) hV0, sq_nonneg (N:ℝ)]
  refine ⟨B,hB,?_⟩
  intro d m hd v0 i hzero lam hlam x hx n hn hnN
  let G := cappedDiagResidual v0 lam x
  let D : (Fin d → ℝ) → Mat d := fun z => cappedDiagResidual (Function.update v0 i z) lam x - G
  let F : (Fin d → ℝ) → ℝ := fun z => frobInner (D z) (D z)
  let M := G ^ (2 * (n - 1))
  let τ : ℝ := 10 ^ 14 / (lam ^ 2 * (d : ℝ) ^ 3)
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hGs : G.IsSymm := cappedDiagResidual_isSymm v0 lam x
  have hDs (z : Fin d → ℝ) : (D z).IsSymm := (cappedDiagResidual_isSymm _ lam x).sub hGs
  have hupdm : Measurable (fun z : Fin d → ℝ => Function.update v0 i z) := by fun_prop
  have hDm (a b : Fin d) : Measurable (fun z => D z a b) :=
    ((measurable_cappedDiagResidual_entry lam x a b).comp hupdm).sub measurable_const
  have hGb (a b : Fin d) : |G a b| ≤ 1 := u4_entry_abs_le v0 hlam x hx a b
  have hDb (z : Fin d → ℝ) (a b : Fin d) : |D z a b| ≤ 2 := by
    change |cappedDiagResidual (Function.update v0 i z) lam x a b -
      cappedDiagResidual v0 lam x a b| ≤ _
    exact (abs_sub _ _).trans ((add_le_add (u4_entry_abs_le _ hlam x hx a b)
      (u4_entry_abs_le _ hlam x hx a b)).trans_eq (by norm_num))
  have hupd (z : Fin d → ℝ) : cappedDiagResidual (Function.update v0 i z) lam x = G + D z := by
    change _ = G + (cappedDiagResidual (Function.update v0 i z) lam x - G)
    abel
  -- the pointwise power-difference bound
  have hpt (z : Fin d → ℝ) :
      frobInner (cappedDiagResidual (Function.update v0 i z) lam x ^ n - G ^ n)
          (cappedDiagResidual (Function.update v0 i z) lam x ^ n - G ^ n) ≤
        2 * (n : ℝ) ^ 2 * (M * D z ^ 2).trace +
          2 * (n : ℝ) * 4 ^ n * ∑ j ∈ Finset.Icc 2 n, ‖G‖ ^ (2 * (n - j)) * F z ^ j := by
    rw [hupd z]
    exact frob_pow_add_sub_pow_le hGs (hDs z) hn
  -- integrability of the dominating terms
  have hFm : Measurable F := measurable_frob_self D hDm
  have hFi (j : ℕ) : Integrable (fun z => F z ^ j) (gaussianPoint d) :=
    integrable_bounded (hFm.pow_const j) (B := ((d : ℝ) ^ 2 * 2 ^ 2) ^ j) (fun z => by
      have hF0 : 0 ≤ F z := frobInner_self_nonneg _
      have hF1 : F z ≤ (d : ℝ) ^ 2 * 2 ^ 2 := by
        have h := frob_self_abs_le (hDb z)
        rwa [abs_of_nonneg hF0] at h
      rw [abs_of_nonneg (pow_nonneg hF0 j)]
      exact pow_le_pow_left₀ hF0 hF1 j)
  have hMb (a b : Fin d) : |M a b| ≤ ((d : ℝ) * 1 + 1) ^ (2 * (n - 1)) :=
    matrix_power_abs_le (by norm_num) hGb _ a b
  have hD2b (z : Fin d → ℝ) (a b : Fin d) : |(D z ^ 2) a b| ≤ ((d : ℝ) * 2 + 1) ^ 2 :=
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
      (cappedDiagResidual (Function.update v0 i z) lam x ^ n - G ^ n))) hint
    (Filter.Eventually.of_forall hpt)
  rw [integral_add (htri.const_mul (2 * (n : ℝ) ^ 2)) (hsumi.const_mul (2 * (n : ℝ) * 4 ^ n)),
    integral_const_mul, integral_const_mul,
    integral_finsetSum (Finset.Icc 2 n) (fun j _ => (hFi j).const_mul (‖G‖ ^ (2 * (n - j))))]
    at hi
  simp only [integral_const_mul] at hi
  -- the one-delta part
  have hfr : frobInner (G ^ (n - 1)) (G ^ (n - 1)) = M.trace := by
    rw [frobInner, Matrix.transpose_pow, hGs.eq, ← pow_add, ← two_mul]
  have hcross : ∫ z, (M * D z ^ 2).trace ∂gaussianPoint d ≤ τ * M.trace := by
    have h := integral_cross_trace_le_of_directional (μ := gaussianPoint d) (G ^ (n - 1)) D
      (hGs.pow (n - 1)) hDs hDm (((d : ℝ) * 1 + 1) ^ (n - 1)) 2 (by positivity)
      (by norm_num) (matrix_power_abs_le (by norm_num) hGb (n - 1)) hDb τ
      (fun y => u4_directional_le hd v0 i hzero hlam x hx y)
    have hM : (G ^ (n - 1)) ^ 2 = M := (pow_mul' G 2 (n - 1)).symm
    rw [hM, hfr] at h
    exact h
  have hM0 : 0 ≤ M.trace := by
    rw [← hfr]
    exact frobInner_self_nonneg _
  have hτ : 2 * (n : ℝ) ^ 2 * τ ≤ B / (lam ^ 2 * (d : ℝ) ^ 3) := by
    dsimp [τ]
    rw [←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h := pow_le_pow_left₀ (Nat.cast_nonneg n) (by exact_mod_cast hnN : (n:ℝ) ≤ N) 2
    dsimp [B]
    nlinarith [mul_nonneg (show 0 ≤ 2*(N:ℝ)*4^N by positivity) hV0]
  have hfirst : 2 * (n : ℝ) ^ 2 * ∫ z, (M * D z ^ 2).trace ∂gaussianPoint d ≤
      B / (lam ^ 2 * (d : ℝ) ^ 3) * M.trace := by
    calc 2 * (n : ℝ) ^ 2 * ∫ z, (M * D z ^ 2).trace ∂gaussianPoint d
        ≤ 2 * (n : ℝ) ^ 2 * (τ * M.trace) := mul_le_mul_of_nonneg_left hcross (by positivity)
      _ = (2 * (n : ℝ) ^ 2 * τ) * M.trace := by ring
      _ ≤ B / (lam ^ 2 * (d : ℝ) ^ 3) * M.trace := mul_le_mul_of_nonneg_right hτ hM0
  -- the parts with at least two deltas
  have hmom (j : ℕ) : ∫ z, F z ^ j ∂gaussianPoint d ≤
        diagDeltaConstant j * (1/(lam*d))^(2*j) := u4_frob_pow_le hd v0 i hzero hlam x hx j
  have hsecond : 2 * (n : ℝ) * 4 ^ n * ∑ j ∈ Finset.Icc 2 n,
        ‖G‖ ^ (2 * (n - j)) * ∫ z, F z ^ j ∂gaussianPoint d ≤
      B * ∑ j ∈ Finset.Icc 2 n, ‖G‖ ^ (2 * (n - j)) * (1 / (lam * d)) ^ (2 * j) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hjN := (Finset.mem_Icc.mp hj).2.trans hnN
    have hjV : diagDeltaConstant j ≤ V :=
      Finset.single_le_sum (fun k _ => hV k) (Finset.mem_range.mpr (by omega : j < N+1))
    have hnum : 2*(n:ℝ)*4^n*diagDeltaConstant j ≤ B := by
      have h4 : (4:ℝ)^n ≤ 4^N := pow_le_pow_right₀ (by norm_num) hnN
      have hn' : (n:ℝ) ≤ N := by exact_mod_cast hnN
      calc _ ≤ 2*(N:ℝ)*4^N*V := mul_le_mul (by gcongr) hjV (hV _) (by positivity)
           _ ≤ _ := by dsimp [B]; linarith [sq_nonneg (N:ℝ)]
    have hc0 : 0 ≤ ‖G‖ ^ (2 * (n - j)) * (1 / (lam * d)) ^ (2 * j) := by positivity
    calc 2 * (n : ℝ) * 4 ^ n * (‖G‖ ^ (2 * (n - j)) * ∫ z, F z ^ j ∂gaussianPoint d)
        ≤ 2 * (n : ℝ) * 4 ^ n * (‖G‖ ^ (2 * (n - j)) *
            (diagDeltaConstant j * (1 / (lam * d)) ^ (2 * j))) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hmom j)
            (by positivity)) (by positivity)
      _ = (2 * (n : ℝ) * 4 ^ n * diagDeltaConstant j) *
            (‖G‖ ^ (2 * (n - j)) * (1 / (lam * d)) ^ (2 * j)) := by ring
      _ ≤ B * (‖G‖ ^ (2 * (n - j)) * (1 / (lam * d)) ^ (2 * j)) :=
          mul_le_mul_of_nonneg_right hnum hc0
  exact hi.trans (add_le_add hfirst hsecond)

/-- The uniform specialization through the fourth power used in the eighth-moment proof. -/
theorem integral_diagRowDelta_pow_diff_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {d m : ℕ}, 0 < d → ∀ (v0 : Fin m → Fin d → ℝ) (i : Fin m), v0 i = 0 →
      ∀ {lam : ℝ}, 0 < lam → lam ≤ 1 → ∀ (x : Fin d → ℝ), x ⬝ᵥ x ≤ 1 → ∀ {n : ℕ}, 1 ≤ n →
        n ≤ 4 →
        ∫ z, frobInner (cappedDiagResidual (Function.update v0 i z) lam x ^ n -
            cappedDiagResidual v0 lam x ^ n) (cappedDiagResidual (Function.update v0 i z) lam x ^ n -
            cappedDiagResidual v0 lam x ^ n) ∂gaussianPoint d ≤
          C / (lam ^ 2 * (d : ℝ) ^ 3) * (cappedDiagResidual v0 lam x ^ (2 * (n - 1))).trace +
            C * ∑ j ∈ Finset.Icc 2 n,
              ‖cappedDiagResidual v0 lam x‖ ^ (2 * (n - j)) * (1 / (lam * d)) ^ (2 * j) := by
  obtain ⟨C,hC,h⟩ := integral_diagRowDelta_pow_diff_le_all 4
  refine ⟨C,by linarith,?_⟩
  intro d m hd v i hv lam hl _ x hx n hn hn4
  exact h hd v i hv hl x hx hn hn4

/-! ## The eighth moment -/

/-! ### Helpers for `integral_cappedDiagResidual_eighth_le` -/

private theorem u5_trace_two_le {d : ℕ} {G : Mat d} (hG : G.IsSymm) (hG1 : frobInner G G ≤ 1) :
    (G ^ 2).trace ≤ 1 := by
  have h2 : (G ^ 2).trace = frobInner G G := by rw [frobInner, hG.eq, pow_two]
  rw [h2]
  exact hG1

private theorem u5_norm_sq_le {d : ℕ} {G : Mat d} (hG : G.IsSymm) (hG1 : frobInner G G ≤ 1) :
    ‖G‖ ^ 2 ≤ 1 := by
  have h := opNorm_pow_le_trace hG 0
  simp only [zero_add, pow_one] at h
  exact h.trans (u5_trace_two_le hG hG1)

private theorem u5_measurable_trace_pow {d m : ℕ} (lam : ℝ) (x : Fin d → ℝ) (k : ℕ) :
    Measurable (fun v : Fin m → Fin d → ℝ => (cappedDiagResidual v lam x ^ k).trace) := by
  change Measurable
    (fun v : Fin m → Fin d → ℝ => ∑ a : Fin d, (cappedDiagResidual v lam x ^ k) a a)
  exact Finset.measurable_fun_sum _ (fun a _ => measurable_matrix_power_entries
    (fun v : Fin m → Fin d → ℝ => cappedDiagResidual v lam x)
    (fun a b => measurable_cappedDiagResidual_entry lam x a b) k a a)

private theorem u5_trace_pow_abs_le {d m : ℕ} (hd : 2 ≤ d) {lam : ℝ} (hlam : 0 < lam) (k : ℕ)
    (v : Fin m → Fin d → ℝ) :
    |(cappedDiagResidual v lam (twoValuedPattern d) ^ k).trace| ≤
      (d : ℝ) * ((d : ℝ) * 1 + 1) ^ k :=
  matrix_trace_abs_le (matrix_power_abs_le zero_le_one
    (u4_entry_abs_le v hlam _ (twoValuedPattern_dotProduct hd).le) k)

private theorem u5_trace_four_nonneg {d m : ℕ} (lam : ℝ) (v : Fin m → Fin d → ℝ) :
    0 ≤ (cappedDiagResidual v lam (twoValuedPattern d) ^ 4).trace := by
  simpa using trace_pow_two_mul_nonneg (cappedDiagResidual_isSymm v lam (twoValuedPattern d)) 2

private theorem u5_trace_eight_nonneg {d m : ℕ} (lam : ℝ) (v : Fin m → Fin d → ℝ) :
    0 ≤ (cappedDiagResidual v lam (twoValuedPattern d) ^ 8).trace := by
  simpa using trace_pow_two_mul_nonneg (cappedDiagResidual_isSymm v lam (twoValuedPattern d)) 4

/-- The right side of `integral_diagRowDelta_pow_diff_le` for `n = 2`. -/
private theorem u5_rhs_two_le {d : ℕ} {G : Mat d} (hG : G.IsSymm) (hG1 : frobInner G G ≤ 1)
    {c C e : ℝ} (hc : 0 ≤ c) :
    c * (G ^ (2 * (2 - 1))).trace +
        C * ∑ j ∈ Finset.Icc 2 2, ‖G‖ ^ (2 * (2 - j)) * e ^ (2 * j) ≤
      c + C * e ^ 4 := by
  have hsum : ∑ j ∈ Finset.Icc 2 2, ‖G‖ ^ (2 * (2 - j)) * e ^ (2 * j) = e ^ 4 := by
    simp
  rw [hsum, show 2 * (2 - 1) = 2 by norm_num]
  have h := mul_le_mul_of_nonneg_left (u5_trace_two_le hG hG1) hc
  linarith

/-- The right side of `integral_diagRowDelta_pow_diff_le` for `n = 4`, bounded by traces. -/
private theorem u5_rhs_four_le {d : ℕ} {G : Mat d} (hG : G.IsSymm) (hG1 : frobInner G G ≤ 1)
    {c C t e : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ C) (ht : 0 < t) :
    c * (G ^ (2 * (4 - 1))).trace +
        C * ∑ j ∈ Finset.Icc 2 4, ‖G‖ ^ (2 * (4 - j)) * e ^ (2 * j) ≤
      (c * t / 2 + C * e ^ 4) * (G ^ 4).trace + c / (2 * t) * (G ^ 8).trace +
        C * (e ^ 6 + e ^ 8) := by
  have h6 := t6_trace_six_le hG ht
  have hn4 : ‖G‖ ^ 4 ≤ (G ^ 4).trace := by simpa using opNorm_pow_le_trace hG 1
  have hn2 : ‖G‖ ^ 2 ≤ 1 := u5_norm_sq_le hG hG1
  have hsum : ∑ j ∈ Finset.Icc 2 4, ‖G‖ ^ (2 * (4 - j)) * e ^ (2 * j) =
      ‖G‖ ^ 4 * e ^ 4 + ‖G‖ ^ 2 * e ^ 6 + e ^ 8 := by
    rw [show Finset.Icc 2 4 = {2, 3, 4} by decide]
    simp
    ring
  rw [hsum, show 2 * (4 - 1) = 6 by norm_num]
  have h1 : c * (G ^ 6).trace ≤ c * t / 2 * (G ^ 4).trace + c / (2 * t) * (G ^ 8).trace := by
    have h := mul_le_mul_of_nonneg_left h6 hc
    have hid : c * (t / 2 * (G ^ 4).trace + (G ^ 8).trace / (2 * t)) =
        c * t / 2 * (G ^ 4).trace + c / (2 * t) * (G ^ 8).trace := by
      ring
    linarith
  have h2 : C * (‖G‖ ^ 4 * e ^ 4) ≤ C * ((G ^ 4).trace * e ^ 4) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn4 (by positivity)) hC
  have h3 : C * (‖G‖ ^ 2 * e ^ 6) ≤ C * (1 * e ^ 6) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn2 (by positivity)) hC
  nlinarith [h1, h2, h3]

/-- The conditional row bound at the deleted sample, moved to the refreshed sample. -/
private theorem u5_cond_le {d m : ℕ} {lam : ℝ} (n : ℕ) (i : Fin m) (v : Fin m → Fin d → ℝ)
    {R : ℝ}
    (h : ∫ z, frobInner
          (cappedDiagResidual (Function.update (ridgeDeleteRow v i) i z) lam
              (twoValuedPattern d) ^ n -
            cappedDiagResidual (ridgeDeleteRow v i) lam (twoValuedPattern d) ^ n)
          (cappedDiagResidual (Function.update (ridgeDeleteRow v i) i z) lam
              (twoValuedPattern d) ^ n -
            cappedDiagResidual (ridgeDeleteRow v i) lam (twoValuedPattern d) ^ n)
          ∂gaussianPoint d ≤ R) :
    ∫ z, frobInner (cappedDiagResidual (Function.update v i z) lam (twoValuedPattern d) ^ n -
          cappedDiagResidual (ridgeDeleteRow (Function.update v i z) i) lam
            (twoValuedPattern d) ^ n)
        (cappedDiagResidual (Function.update v i z) lam (twoValuedPattern d) ^ n -
          cappedDiagResidual (ridgeDeleteRow (Function.update v i z) i) lam
            (twoValuedPattern d) ^ n)
        ∂gaussianPoint d ≤ R := by
  have hup (z : Fin d → ℝ) :
      Function.update (ridgeDeleteRow v i) i z = Function.update v i z := by
    simp [ridgeDeleteRow]
  simp only [hup] at h
  simp only [ridgeDeleteRow_update]
  exact h

/-- **Doubling for the pattern residual**, with the two-block isotropy of the mean. -/
private theorem u5_double {d m : ℕ} (hd : 2 ≤ d) {lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    ∫ v, (cappedDiagResidual v lam (twoValuedPattern d) ^ (4 * k)).trace ∂gaussianSample d m ≤
      3 / d * (∫ v, (cappedDiagResidual v lam (twoValuedPattern d) ^ (2 * k)).trace
          ∂gaussianSample d m) ^ 2 +
        ∑ i, ∫ v, frobInner (cappedDiagResidual v lam (twoValuedPattern d) ^ (2 * k) -
            cappedDiagResidual (ridgeDeleteRow v i) lam (twoValuedPattern d) ^ (2 * k))
          (cappedDiagResidual v lam (twoValuedPattern d) ^ (2 * k) -
            cappedDiagResidual (ridgeDeleteRow v i) lam (twoValuedPattern d) ^ (2 * k))
          ∂gaussianSample d m := by
  have hdelete (i : Fin m) :
      Measurable (fun v : Fin m → Fin d → ℝ => ridgeDeleteRow v i) := by
    unfold ridgeDeleteRow
    fun_prop
  have hF (v : Fin m → Fin d → ℝ) : (cappedDiagResidual v lam (twoValuedPattern d)).IsSymm :=
    cappedDiagResidual_isSymm v lam _
  have hFm (a b : Fin d) : Measurable
      (fun v : Fin m → Fin d → ℝ => cappedDiagResidual v lam (twoValuedPattern d) a b) :=
    measurable_cappedDiagResidual_entry lam _ a b
  have hFb (v : Fin m → Fin d → ℝ) (a b : Fin d) :
      |cappedDiagResidual v lam (twoValuedPattern d) a b| ≤ 1 :=
    u4_entry_abs_le v hlam _ (twoValuedPattern_dotProduct hd).le a b
  have hmean := mean_pow_frob_le_of_pattern hd k
    (fun v : Fin m → Fin d → ℝ => cappedDiagResidual v lam (twoValuedPattern d)) hF hFm 1
    zero_le_one hFb (fun U hU v => cappedDiagResidual_rotate U v lam _ hU)
  exact integral_trace_pow_double_le_of_mean (by omega) k
    (fun v : Fin m → Fin d → ℝ => cappedDiagResidual v lam (twoValuedPattern d))
    (fun i v => cappedDiagResidual (ridgeDeleteRow v i) lam (twoValuedPattern d))
    hF hFm (fun i a b => (hFm a b).comp (hdelete i)) 1 zero_le_one hFb
    (fun i v => hFb (ridgeDeleteRow v i))
    (fun i v z => by simp only [ridgeDeleteRow_update]) hmean

/-- One row's Efron–Stein term, after refreshing that row. -/
private theorem u5_row_le {d m : ℕ} (hd : 2 ≤ d) {lam : ℝ} (hlam : 0 < lam) (n : ℕ)
    (i : Fin m) (ψ : (Fin m → Fin d → ℝ) → ℝ) (hψ : Integrable ψ (gaussianSample d m))
    (hcond : ∀ v : Fin m → Fin d → ℝ,
      ∫ z, frobInner (cappedDiagResidual (Function.update v i z) lam (twoValuedPattern d) ^ n -
          cappedDiagResidual (ridgeDeleteRow (Function.update v i z) i) lam
            (twoValuedPattern d) ^ n)
          (cappedDiagResidual (Function.update v i z) lam (twoValuedPattern d) ^ n -
          cappedDiagResidual (ridgeDeleteRow (Function.update v i z) i) lam
            (twoValuedPattern d) ^ n) ∂gaussianPoint d ≤ ψ v) :
    ∫ v, frobInner (cappedDiagResidual v lam (twoValuedPattern d) ^ n -
        cappedDiagResidual (ridgeDeleteRow v i) lam (twoValuedPattern d) ^ n)
        (cappedDiagResidual v lam (twoValuedPattern d) ^ n -
        cappedDiagResidual (ridgeDeleteRow v i) lam (twoValuedPattern d) ^ n)
        ∂gaussianSample d m ≤ ∫ v, ψ v ∂gaussianSample d m := by
  let F : (Fin m → Fin d → ℝ) → Mat d := fun v =>
    cappedDiagResidual v lam (twoValuedPattern d) ^ n -
      cappedDiagResidual (ridgeDeleteRow v i) lam (twoValuedPattern d) ^ n
  let f : (Fin m → Fin d → ℝ) → ℝ := fun v => frobInner (F v) (F v)
  have hdelete : Measurable (fun v : Fin m → Fin d → ℝ => ridgeDeleteRow v i) := by
    unfold ridgeDeleteRow
    fun_prop
  have hFm (a b : Fin d) : Measurable (fun v => F v a b) :=
    (measurable_matrix_power_entries
      (fun v : Fin m → Fin d → ℝ => cappedDiagResidual v lam (twoValuedPattern d))
      (fun a b => measurable_cappedDiagResidual_entry lam _ a b) n a b).sub
    (measurable_matrix_power_entries
      (fun v : Fin m → Fin d → ℝ =>
        cappedDiagResidual (ridgeDeleteRow v i) lam (twoValuedPattern d))
      (fun a b => (measurable_cappedDiagResidual_entry lam _ a b).comp hdelete) n a b)
  have hf : Measurable f := measurable_frob_self F hFm
  have hFb (v : Fin m → Fin d → ℝ) (a b : Fin d) :
      |F v a b| ≤ 2 * ((d : ℝ) * 1 + 1) ^ n := by
    have hx := (twoValuedPattern_dotProduct hd).le
    have h1 := matrix_power_abs_le zero_le_one (u4_entry_abs_le v hlam _ hx) n a b
    have h2 := matrix_power_abs_le zero_le_one (u4_entry_abs_le (ridgeDeleteRow v i) hlam _ hx)
      n a b
    have hsub : F v a b = (cappedDiagResidual v lam (twoValuedPattern d) ^ n) a b -
        (cappedDiagResidual (ridgeDeleteRow v i) lam (twoValuedPattern d) ^ n) a b := rfl
    rw [hsub]
    exact (abs_sub _ _).trans (by linarith)
  have hfb (v : Fin m → Fin d → ℝ) :
      |f v| ≤ (d : ℝ) ^ 2 * (2 * ((d : ℝ) * 1 + 1) ^ n) ^ 2 := frob_self_abs_le (hFb v)
  have hrefresh := integral_pi_refresh (μ := gaussianPoint d) f hf hfb i
  calc ∫ v, f v ∂gaussianSample d m
      = ∫ v, ∫ z, f (Function.update v i z) ∂gaussianPoint d ∂gaussianSample d m := hrefresh
    _ ≤ ∫ v, ψ v ∂gaussianSample d m :=
        integral_mono_of_nonneg
          (Filter.Eventually.of_forall (fun v =>
            integral_nonneg (fun z => frobInner_self_nonneg _))) hψ
          (Filter.Eventually.of_forall (fun v => hcond v))

/-- The numerical closing estimate of the fourth moment. -/
private theorem u5_numeric_four {L D C : ℝ} (hL : 0 < L) (hL1 : L ≤ 1) (hD : 1 ≤ D)
    (hC : 0 ≤ C) :
    3 / D + D ^ 2 * (C / (L ^ 2 * D ^ 3) + C * (1 / (L * D)) ^ 4) ≤
      (3 + 2 * C) / (L ^ 4 * D) := by
  have hD0 : 0 < D := by linarith
  have hL0 : L ≠ 0 := hL.ne'
  have hD0' : D ≠ 0 := hD0.ne'
  have hsplit : 3 / D + D ^ 2 * (C / (L ^ 2 * D ^ 3) + C * (1 / (L * D)) ^ 4) =
      (3 * L ^ 4 + C * L ^ 2 + C * (1 / D)) * (1 / (L ^ 4 * D)) := by
    field_simp
    ring
  have hL2 : L ^ 2 ≤ 1 := pow_le_one₀ hL.le hL1
  have hL4 : L ^ 4 ≤ 1 := pow_le_one₀ hL.le hL1
  have hD1 : 1 / D ≤ 1 := by rw [div_le_one hD0]; exact hD
  have hK : 3 * L ^ 4 + C * L ^ 2 + C * (1 / D) ≤ 3 + 2 * C := by
    have h1 : C * L ^ 2 ≤ C := mul_le_of_le_one_right hC hL2
    have h2 : C * (1 / D) ≤ C := mul_le_of_le_one_right hC hD1
    linarith
  rw [hsplit, show (3 + 2 * C) / (L ^ 4 * D) = (3 + 2 * C) * (1 / (L ^ 4 * D)) by ring]
  exact mul_le_mul_of_nonneg_right hK (by positivity)

/-- **The fourth trace moment of the pattern residual**: `E Tr F⁴ ≤ (3 + 2C)/(λ⁴ d)`. -/
private theorem u5_fourth_le {d m : ℕ} (hd : 2 ≤ d) (hm : m ≤ d ^ 2) {lam C : ℝ}
    (hlam : 0 < lam) (hlam1 : lam ≤ 1) (hC : 0 ≤ C)
    (hcond : ∀ (i : Fin m) (v : Fin m → Fin d → ℝ),
      ∫ z, frobInner (cappedDiagResidual (Function.update v i z) lam (twoValuedPattern d) ^ 2 -
          cappedDiagResidual (ridgeDeleteRow (Function.update v i z) i) lam
            (twoValuedPattern d) ^ 2)
          (cappedDiagResidual (Function.update v i z) lam (twoValuedPattern d) ^ 2 -
          cappedDiagResidual (ridgeDeleteRow (Function.update v i z) i) lam
            (twoValuedPattern d) ^ 2) ∂gaussianPoint d ≤
        C / (lam ^ 2 * (d : ℝ) ^ 3) + C * (1 / (lam * d)) ^ 4) :
    ∫ v, (cappedDiagResidual v lam (twoValuedPattern d) ^ 4).trace ∂gaussianSample d m ≤
      (3 + 2 * C) / (lam ^ 4 * d) := by
  have hdbl := u5_double (m := m) hd hlam 1
  rw [show 4 * 1 = 4 by norm_num, show 2 * 1 = 2 by norm_num] at hdbl
  have hD1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hD0 : (0 : ℝ) < d := by linarith
  have h0 : 0 ≤ ∫ v, (cappedDiagResidual v lam (twoValuedPattern d) ^ 2).trace
      ∂gaussianSample d m := integral_nonneg (fun v => by
        simpa using
          trace_pow_two_mul_nonneg (cappedDiagResidual_isSymm v lam (twoValuedPattern d)) 1)
  have h1 : ∫ v, (cappedDiagResidual v lam (twoValuedPattern d) ^ 2).trace
      ∂gaussianSample d m ≤ 1 := by
    calc ∫ v, (cappedDiagResidual v lam (twoValuedPattern d) ^ 2).trace ∂gaussianSample d m
        ≤ ∫ _v, (1 : ℝ) ∂gaussianSample d m :=
          integral_mono_of_nonneg
            (Filter.Eventually.of_forall (fun v => by
              simpa using trace_pow_two_mul_nonneg
                (cappedDiagResidual_isSymm v lam (twoValuedPattern d)) 1))
            (integrable_const _)
            (Filter.Eventually.of_forall (fun v =>
              u5_trace_two_le (cappedDiagResidual_isSymm v lam _)
                ((cappedDiagResidual_frob_le v hlam _).trans_eq (twoValuedPattern_dotProduct hd))))
      _ = 1 := by simp
  have hX2 : (∫ v, (cappedDiagResidual v lam (twoValuedPattern d) ^ 2).trace
      ∂gaussianSample d m) ^ 2 ≤ 1 := pow_le_one₀ h0 h1
  have h3 : 3 / (d : ℝ) * (∫ v, (cappedDiagResidual v lam (twoValuedPattern d) ^ 2).trace
      ∂gaussianSample d m) ^ 2 ≤ 3 / d := by
    calc 3 / (d : ℝ) * (∫ v, (cappedDiagResidual v lam (twoValuedPattern d) ^ 2).trace
          ∂gaussianSample d m) ^ 2 ≤ 3 / d * 1 :=
          mul_le_mul_of_nonneg_left hX2 (by positivity)
      _ = 3 / d := mul_one _
  have hrowsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m)))
    (g := fun _ => C / (lam ^ 2 * (d : ℝ) ^ 3) + C * (1 / (lam * d)) ^ 4) (fun i _ =>
    (u5_row_le hd hlam 2 i (fun _ => C / (lam ^ 2 * (d : ℝ) ^ 3) + C * (1 / (lam * d)) ^ 4)
      (integrable_const _) (hcond i)).trans_eq (by simp))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hrowsum
  have hmd : (m : ℝ) ≤ (d : ℝ) ^ 2 := by exact_mod_cast hm
  have hγ : 0 ≤ C / (lam ^ 2 * (d : ℝ) ^ 3) + C * (1 / (lam * d)) ^ 4 := by positivity
  have hmγ : (m : ℝ) * (C / (lam ^ 2 * (d : ℝ) ^ 3) + C * (1 / (lam * d)) ^ 4) ≤
      (d : ℝ) ^ 2 * (C / (lam ^ 2 * (d : ℝ) ^ 3) + C * (1 / (lam * d)) ^ 4) :=
    mul_le_mul_of_nonneg_right hmd hγ
  have hnum := u5_numeric_four hlam hlam1 hD1 hC
  linarith

/-- One row's contribution to the eighth moment, after refreshing that row and deleting it. -/
private theorem u5_row_eight_le {d m : ℕ} (hd : 2 ≤ d) {lam : ℝ} (hlam : 0 < lam)
    (i : Fin (m + 1)) (α β γ : ℝ)
    (hcond : ∀ v : Fin (m + 1) → Fin d → ℝ,
      ∫ z, frobInner (cappedDiagResidual (Function.update v i z) lam (twoValuedPattern d) ^ 4 -
          cappedDiagResidual (ridgeDeleteRow (Function.update v i z) i) lam
            (twoValuedPattern d) ^ 4)
          (cappedDiagResidual (Function.update v i z) lam (twoValuedPattern d) ^ 4 -
          cappedDiagResidual (ridgeDeleteRow (Function.update v i z) i) lam
            (twoValuedPattern d) ^ 4) ∂gaussianPoint d ≤
        α * (cappedDiagResidual (Fin.removeNth i v) lam (twoValuedPattern d) ^ 4).trace +
          β * (cappedDiagResidual (Fin.removeNth i v) lam (twoValuedPattern d) ^ 8).trace + γ) :
    ∫ v, frobInner (cappedDiagResidual v lam (twoValuedPattern d) ^ 4 -
        cappedDiagResidual (ridgeDeleteRow v i) lam (twoValuedPattern d) ^ 4)
        (cappedDiagResidual v lam (twoValuedPattern d) ^ 4 -
        cappedDiagResidual (ridgeDeleteRow v i) lam (twoValuedPattern d) ^ 4)
        ∂gaussianSample d (m + 1) ≤
      α * ∫ w, (cappedDiagResidual w lam (twoValuedPattern d) ^ 4).trace ∂gaussianSample d m +
        β * ∫ w, (cappedDiagResidual w lam (twoValuedPattern d) ^ 8).trace
          ∂gaussianSample d m + γ := by
  have hT4m := u5_measurable_trace_pow (d := d) (m := m) lam (twoValuedPattern d) 4
  have hT8m := u5_measurable_trace_pow (d := d) (m := m) lam (twoValuedPattern d) 8
  have hΨm : Measurable (fun w : Fin m → Fin d → ℝ =>
      α * (cappedDiagResidual w lam (twoValuedPattern d) ^ 4).trace +
        β * (cappedDiagResidual w lam (twoValuedPattern d) ^ 8).trace + γ) :=
    ((hT4m.const_mul α).add (hT8m.const_mul β)).add_const γ
  have hΨb (w : Fin m → Fin d → ℝ) :
      |α * (cappedDiagResidual w lam (twoValuedPattern d) ^ 4).trace +
          β * (cappedDiagResidual w lam (twoValuedPattern d) ^ 8).trace + γ| ≤
        |α| * ((d : ℝ) * ((d : ℝ) * 1 + 1) ^ 4) +
          |β| * ((d : ℝ) * ((d : ℝ) * 1 + 1) ^ 8) + |γ| := by
    have h4 := u5_trace_pow_abs_le hd hlam 4 w
    have h8 := u5_trace_pow_abs_le hd hlam 8 w
    calc _ ≤ |α * (cappedDiagResidual w lam (twoValuedPattern d) ^ 4).trace +
            β * (cappedDiagResidual w lam (twoValuedPattern d) ^ 8).trace| + |γ| :=
          abs_add_le _ _
      _ ≤ |α * (cappedDiagResidual w lam (twoValuedPattern d) ^ 4).trace| +
            |β * (cappedDiagResidual w lam (twoValuedPattern d) ^ 8).trace| + |γ| := by
          gcongr
          exact abs_add_le _ _
      _ = |α| * |(cappedDiagResidual w lam (twoValuedPattern d) ^ 4).trace| +
            |β| * |(cappedDiagResidual w lam (twoValuedPattern d) ^ 8).trace| + |γ| := by
          rw [abs_mul, abs_mul]
      _ ≤ _ := by gcongr
  have hremove : Measurable (fun v : Fin (m + 1) → Fin d → ℝ => Fin.removeNth i v) :=
    measurable_pi_iff.mpr (fun j => measurable_pi_apply (i.succAbove j))
  have hT4i : Integrable (fun w : Fin m → Fin d → ℝ =>
      (cappedDiagResidual w lam (twoValuedPattern d) ^ 4).trace) (gaussianSample d m) :=
    integrable_bounded hT4m (u5_trace_pow_abs_le hd hlam 4)
  have hT8i : Integrable (fun w : Fin m → Fin d → ℝ =>
      (cappedDiagResidual w lam (twoValuedPattern d) ^ 8).trace) (gaussianSample d m) :=
    integrable_bounded hT8m (u5_trace_pow_abs_le hd hlam 8)
  have hi1 : Integrable (fun w : Fin m → Fin d → ℝ =>
      α * (cappedDiagResidual w lam (twoValuedPattern d) ^ 4).trace) (gaussianSample d m) :=
    hT4i.const_mul α
  have hi2 : Integrable (fun w : Fin m → Fin d → ℝ =>
      β * (cappedDiagResidual w lam (twoValuedPattern d) ^ 8).trace) (gaussianSample d m) :=
    hT8i.const_mul β
  have hi12 : Integrable (fun w : Fin m → Fin d → ℝ =>
      α * (cappedDiagResidual w lam (twoValuedPattern d) ^ 4).trace +
        β * (cappedDiagResidual w lam (twoValuedPattern d) ^ 8).trace) (gaussianSample d m) :=
    hi1.add hi2
  calc _ ≤ ∫ v, (α * (cappedDiagResidual (Fin.removeNth i v) lam (twoValuedPattern d) ^
            4).trace +
          β * (cappedDiagResidual (Fin.removeNth i v) lam (twoValuedPattern d) ^ 8).trace + γ)
          ∂gaussianSample d (m + 1) :=
        u5_row_le hd hlam 4 i (fun v =>
          α * (cappedDiagResidual (Fin.removeNth i v) lam (twoValuedPattern d) ^ 4).trace +
            β * (cappedDiagResidual (Fin.removeNth i v) lam (twoValuedPattern d) ^ 8).trace + γ)
          (integrable_bounded (hΨm.comp hremove) (fun v => hΨb _)) hcond
    _ = ∫ w, (α * (cappedDiagResidual w lam (twoValuedPattern d) ^ 4).trace +
          β * (cappedDiagResidual w lam (twoValuedPattern d) ^ 8).trace + γ)
          ∂gaussianSample d m :=
        integral_removeNth_gaussianSample i (fun w : Fin m → Fin d → ℝ =>
          α * (cappedDiagResidual w lam (twoValuedPattern d) ^ 4).trace +
            β * (cappedDiagResidual w lam (twoValuedPattern d) ^ 8).trace + γ) hΨm hΨb
    _ = _ := by
        rw [integral_add hi12 (integrable_const γ), integral_add hi1 hi2, integral_const_mul,
          integral_const_mul, integral_const, probReal_univ, one_smul]

/-- The induction step: doubling, refreshing each row, and deleting it. -/
private theorem u5_step {d m : ℕ} (hd : 2 ≤ d) {lam : ℝ} (hlam : 0 < lam) {α β γ A : ℝ}
    (hcond : ∀ (i : Fin (m + 1)) (v : Fin (m + 1) → Fin d → ℝ),
      ∫ z, frobInner (cappedDiagResidual (Function.update v i z) lam (twoValuedPattern d) ^ 4 -
          cappedDiagResidual (ridgeDeleteRow (Function.update v i z) i) lam
            (twoValuedPattern d) ^ 4)
          (cappedDiagResidual (Function.update v i z) lam (twoValuedPattern d) ^ 4 -
          cappedDiagResidual (ridgeDeleteRow (Function.update v i z) i) lam
            (twoValuedPattern d) ^ 4) ∂gaussianPoint d ≤
        α * (cappedDiagResidual (Fin.removeNth i v) lam (twoValuedPattern d) ^ 4).trace +
          β * (cappedDiagResidual (Fin.removeNth i v) lam (twoValuedPattern d) ^ 8).trace + γ)
    (hα : 0 ≤ α)
    (hA : ∫ v, (cappedDiagResidual v lam (twoValuedPattern d) ^ 4).trace
      ∂gaussianSample d (m + 1) ≤ A)
    (hA' : ∫ w, (cappedDiagResidual w lam (twoValuedPattern d) ^ 4).trace
      ∂gaussianSample d m ≤ A) :
    ∫ v, (cappedDiagResidual v lam (twoValuedPattern d) ^ 8).trace ∂gaussianSample d (m + 1) ≤
      3 / d * A ^ 2 + ((m + 1 : ℕ) : ℝ) * (α * A +
        β * ∫ w, (cappedDiagResidual w lam (twoValuedPattern d) ^ 8).trace
          ∂gaussianSample d m + γ) := by
  have hdbl := u5_double (m := m + 1) hd hlam 2
  rw [show 4 * 2 = 8 by norm_num, show 2 * 2 = 4 by norm_num] at hdbl
  have h0 : 0 ≤ ∫ v, (cappedDiagResidual v lam (twoValuedPattern d) ^ 4).trace
      ∂gaussianSample d (m + 1) := integral_nonneg (fun v => u5_trace_four_nonneg lam v)
  have hsq : 3 / (d : ℝ) * (∫ v, (cappedDiagResidual v lam (twoValuedPattern d) ^ 4).trace
      ∂gaussianSample d (m + 1)) ^ 2 ≤ 3 / d * A ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hA 2) (by positivity)
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (m + 1)))) (fun i _ =>
    u5_row_eight_le hd hlam i α β γ (hcond i))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hmono : α * ∫ w, (cappedDiagResidual w lam (twoValuedPattern d) ^ 4).trace
      ∂gaussianSample d m ≤ α * A := mul_le_mul_of_nonneg_left hA' hα
  have hm1 : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hlast : ((m + 1 : ℕ) : ℝ) *
        (α * ∫ w, (cappedDiagResidual w lam (twoValuedPattern d) ^ 4).trace
            ∂gaussianSample d m +
          β * ∫ w, (cappedDiagResidual w lam (twoValuedPattern d) ^ 8).trace
            ∂gaussianSample d m + γ) ≤
      ((m + 1 : ℕ) : ℝ) * (α * A +
        β * ∫ w, (cappedDiagResidual w lam (twoValuedPattern d) ^ 8).trace
          ∂gaussianSample d m + γ) :=
    mul_le_mul_of_nonneg_left (by linarith) hm1
  linarith

private theorem u5_close {D N A X B S α β γ : ℝ} (hND : N ≤ D ^ 2) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hγ : 0 ≤ γ) (hA : 0 ≤ A) (hX0 : 0 ≤ X) (hXB : X ≤ B) :
    S + N * (α * A + β * X + γ) ≤ S + D ^ 2 * (α * A + β * B + γ) := by
  have hb : β * X ≤ β * B := mul_le_mul_of_nonneg_left hXB hβ
  have h1 : α * A + β * X + γ ≤ α * A + β * B + γ := by linarith
  have h2 : 0 ≤ α * A + β * X + γ := by positivity
  have h3 := mul_le_mul hND h1 h2 (by positivity)
  linarith

private theorem u5_numeric_base {L D A K : ℝ} (hL : 0 < L) (hD : 0 < D)
    (hK : 3 * A ^ 2 ≤ 2 * K) :
    3 / D * (A / (L ^ 4 * D)) ^ 2 ≤ 2 * K / (L ^ 8 * D ^ 3) := by
  have e : 3 / D * (A / (L ^ 4 * D)) ^ 2 = 3 * A ^ 2 / (L ^ 8 * D ^ 3) := by
    have hL0 : L ≠ 0 := hL.ne'
    have hD0 : D ≠ 0 := hD.ne'
    field_simp
  rw [e]
  exact div_le_div_of_nonneg_right hK (by positivity)

/-- The numerical closing estimate of the induction step. -/
private theorem u5_numeric {L D A C K : ℝ} (hL : 0 < L) (hL1 : L ≤ 1) (hD : 1 ≤ D) (hC : 0 < C)
    (hK : 3 * A ^ 2 + (C ^ 2 / 2 + C) * A + 2 * C ≤ K) :
    3 / D * (A / (L ^ 4 * D)) ^ 2 +
      D ^ 2 * ((C / (L ^ 2 * D ^ 3) * (C / (L ^ 2 * D)) / 2 + C * (1 / (L * D)) ^ 4) *
          (A / (L ^ 4 * D)) +
        C / (L ^ 2 * D ^ 3) / (2 * (C / (L ^ 2 * D))) * (2 * K / (L ^ 8 * D ^ 3)) +
        C * ((1 / (L * D)) ^ 6 + (1 / (L * D)) ^ 8)) ≤
      2 * K / (L ^ 8 * D ^ 3) := by
  have hD0 : 0 < D := by linarith
  have hL0 : L ≠ 0 := hL.ne'
  have hD0' : D ≠ 0 := hD0.ne'
  have hC0 : C ≠ 0 := hC.ne'
  have hsplit : 3 / D * (A / (L ^ 4 * D)) ^ 2 +
      D ^ 2 * ((C / (L ^ 2 * D ^ 3) * (C / (L ^ 2 * D)) / 2 + C * (1 / (L * D)) ^ 4) *
          (A / (L ^ 4 * D)) +
        C / (L ^ 2 * D ^ 3) / (2 * (C / (L ^ 2 * D))) * (2 * K / (L ^ 8 * D ^ 3)) +
        C * ((1 / (L * D)) ^ 6 + (1 / (L * D)) ^ 8)) =
      (3 * A ^ 2 + (C ^ 2 / 2 + C) * A + K + C * (L ^ 2 / D) + C * (1 / D ^ 3)) *
        (1 / (L ^ 8 * D ^ 3)) := by
    field_simp
    ring
  have hl2 : L ^ 2 / D ≤ 1 := by
    rw [div_le_one hD0]
    have : L ^ 2 ≤ 1 := pow_le_one₀ hL.le hL1
    linarith
  have hD3 : 1 / D ^ 3 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ hD
  have h1 : C * (L ^ 2 / D) ≤ C := mul_le_of_le_one_right hC.le hl2
  have h2 : C * (1 / D ^ 3) ≤ C := mul_le_of_le_one_right hC.le hD3
  have hfin : 3 * A ^ 2 + (C ^ 2 / 2 + C) * A + K + C * (L ^ 2 / D) + C * (1 / D ^ 3) ≤
      2 * K := by linarith
  rw [hsplit, show 2 * K / (L ^ 8 * D ^ 3) = 2 * K * (1 / (L ^ 8 * D ^ 3)) by ring]
  exact mul_le_mul_of_nonneg_right hfin (by positivity)

/-- **The eighth trace moment of the capped residual of the pattern.** -/
theorem integral_cappedDiagResidual_eighth_le :
    ∃ C : ℝ, 0 < C ∧ ∀ d m : ℕ, 2 ≤ d → m ≤ d ^ 2 → ∀ lam : ℝ, 0 < lam → lam ≤ 1 →
      ∫ v, (cappedDiagResidual v lam (twoValuedPattern d) ^ 8).trace ∂gaussianSample d m ≤
        C / (lam ^ 8 * (d : ℝ) ^ 3) := by
  obtain ⟨C, hC, hrow⟩ := integral_diagRowDelta_pow_diff_le
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 3 + 2 * C := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 3 * A ^ 2 + (C ^ 2 / 2 + C) * A + 2 * C := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  have hK0 : 0 < K := by rw [hK]; positivity
  have hKle : 3 * A ^ 2 + (C ^ 2 / 2 + C) * A + 2 * C ≤ K := hK.ge
  have hK3 : 3 * A ^ 2 ≤ 2 * K := by
    have h1 : 0 ≤ (C ^ 2 / 2 + C) * A := by positivity
    have h2 : 0 ≤ A ^ 2 := sq_nonneg A
    linarith
  refine ⟨2 * K, by positivity, ?_⟩
  intro d m hd hm lam hlam hlam1
  have hd0 : 0 < d := by omega
  have hD1 : (1 : ℝ) ≤ d := by exact_mod_cast hd0
  have hD0 : (0 : ℝ) < d := by linarith
  have hpp : twoValuedPattern d ⬝ᵥ twoValuedPattern d ≤ 1 := (twoValuedPattern_dotProduct hd).le
  -- the conditional row bounds
  have hcond2 : ∀ {m' : ℕ} (i : Fin m') (v : Fin m' → Fin d → ℝ),
      ∫ z, frobInner (cappedDiagResidual (Function.update v i z) lam (twoValuedPattern d) ^ 2 -
          cappedDiagResidual (ridgeDeleteRow (Function.update v i z) i) lam
            (twoValuedPattern d) ^ 2)
          (cappedDiagResidual (Function.update v i z) lam (twoValuedPattern d) ^ 2 -
          cappedDiagResidual (ridgeDeleteRow (Function.update v i z) i) lam
            (twoValuedPattern d) ^ 2) ∂gaussianPoint d ≤
        C / (lam ^ 2 * (d : ℝ) ^ 3) + C * (1 / (lam * d)) ^ 4 := by
    intro m' i v
    have hzero : ridgeDeleteRow v i i = 0 := by simp [ridgeDeleteRow]
    refine (u5_cond_le 2 i v (hrow hd0 (ridgeDeleteRow v i) i hzero hlam hlam1 _ hpp
      (show 1 ≤ 2 by norm_num) (show 2 ≤ 4 by norm_num))).trans ?_
    exact u5_rhs_two_le (cappedDiagResidual_isSymm _ lam _)
      ((cappedDiagResidual_frob_le _ hlam _).trans hpp)
      (by positivity)
  have ht : (0 : ℝ) < C / (lam ^ 2 * d) := by positivity
  have hcond4 : ∀ {m' : ℕ} (i : Fin (m' + 1)) (v : Fin (m' + 1) → Fin d → ℝ),
      ∫ z, frobInner (cappedDiagResidual (Function.update v i z) lam (twoValuedPattern d) ^ 4 -
          cappedDiagResidual (ridgeDeleteRow (Function.update v i z) i) lam
            (twoValuedPattern d) ^ 4)
          (cappedDiagResidual (Function.update v i z) lam (twoValuedPattern d) ^ 4 -
          cappedDiagResidual (ridgeDeleteRow (Function.update v i z) i) lam
            (twoValuedPattern d) ^ 4) ∂gaussianPoint d ≤
        (C / (lam ^ 2 * (d : ℝ) ^ 3) * (C / (lam ^ 2 * d)) / 2 + C * (1 / (lam * d)) ^ 4) *
            (cappedDiagResidual (Fin.removeNth i v) lam (twoValuedPattern d) ^ 4).trace +
          C / (lam ^ 2 * (d : ℝ) ^ 3) / (2 * (C / (lam ^ 2 * d))) *
            (cappedDiagResidual (Fin.removeNth i v) lam (twoValuedPattern d) ^ 8).trace +
          C * ((1 / (lam * d)) ^ 6 + (1 / (lam * d)) ^ 8) := by
    intro m' i v
    have hzero : ridgeDeleteRow v i i = 0 := by simp [ridgeDeleteRow]
    have hrem : cappedDiagResidual (ridgeDeleteRow v i) lam (twoValuedPattern d) =
        cappedDiagResidual (Fin.removeNth i v) lam (twoValuedPattern d) := by
      rw [cappedDiagResidual_removeNth_of_zero (ridgeDeleteRow v i) i hzero hlam, ridgeDeleteRow,
        Fin.removeNth_update]
    refine (u5_cond_le 4 i v (hrow hd0 (ridgeDeleteRow v i) i hzero hlam hlam1 _ hpp
      (show 1 ≤ 4 by norm_num) (show 4 ≤ 4 by norm_num))).trans ?_
    rw [hrem]
    exact u5_rhs_four_le (cappedDiagResidual_isSymm _ lam _)
      ((cappedDiagResidual_frob_le _ hlam _).trans hpp)
      (by positivity) hC.le ht
  -- the fourth moment
  have hX4 : ∀ m' : ℕ, m' ≤ d ^ 2 →
      ∫ v, (cappedDiagResidual v lam (twoValuedPattern d) ^ 4).trace ∂gaussianSample d m' ≤
        A / (lam ^ 4 * d) := by
    intro m' hm'
    rw [hA]
    exact u5_fourth_le hd hm' hlam hlam1 hC.le (fun i v => hcond2 i v)
  -- the eighth moment, by induction on the number of rows
  induction m with
  | zero =>
    have hdbl := u5_double (m := 0) hd hlam 2
    rw [show 4 * 2 = 8 by norm_num, show 2 * 2 = 4 by norm_num, Fin.sum_univ_zero, add_zero]
      at hdbl
    have h4 := hX4 0 (Nat.zero_le _)
    have h0 : 0 ≤ ∫ v, (cappedDiagResidual v lam (twoValuedPattern d) ^ 4).trace
        ∂gaussianSample d 0 := integral_nonneg (fun v => u5_trace_four_nonneg lam v)
    have hsq : 3 / (d : ℝ) * (∫ v, (cappedDiagResidual v lam (twoValuedPattern d) ^ 4).trace
        ∂gaussianSample d 0) ^ 2 ≤ 3 / d * (A / (lam ^ 4 * d)) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h4 2) (by positivity)
    exact hdbl.trans (hsq.trans (u5_numeric_base hlam hD0 hK3))
  | succ m ih =>
    have hm' : m ≤ d ^ 2 := by omega
    have hX := ih hm'
    have hA1 := hX4 (m + 1) hm
    have hA2 := hX4 m hm'
    have hstep := u5_step hd hlam (fun i v => hcond4 i v) (by positivity) hA1 hA2
    have hmd : ((m + 1 : ℕ) : ℝ) ≤ (d : ℝ) ^ 2 := by exact_mod_cast hm
    have hX0 : 0 ≤ ∫ w, (cappedDiagResidual w lam (twoValuedPattern d) ^ 8).trace
        ∂gaussianSample d m := integral_nonneg (fun w => u5_trace_eight_nonneg lam w)
    exact hstep.trans ((u5_close hmd (by positivity) (by positivity) (by positivity)
      (by positivity) hX0 hX).trans (u5_numeric hlam hlam1 hD1 hC hKle))

end EllipsoidFitting.Graph.RemainingScaffold
