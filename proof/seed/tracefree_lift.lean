import proof.tracefree_polar
import proof.radial.stein

/-!
# The inverse lift of the trace-free diagonal, `‖offdiagInverseProjection v (calRTraceFreeDiagonal v)‖ ≤ d^(-1/60)`

On the windows the step-04 matrix is `Φ_θ(ε)`: the angular linear map `Φ_θ` applied to the radial
vector `ε_a = 1 - 1/|v_a|²` (`tracefree_lift_eq_angular`). The directions `θ` and the radial
vector are independent (`indepFun_unitRows_sqNorms`), so the estimate splits into two parts.

* An angular event: the variance proxy `V_θ = Σ_a Φ_θ(e_a)²` is at most `C d^(9/10)`. On the
  windows this follows from the bound `𝒲(v) ≤ d^(9/10)` on the permutation-averaged diagonal
  residual (`angularProxy_qfBound_of_average`). That bound holds except with probability
  `d^(-2)/256` (`diagResidualAverage_failure_le`), by the eighth moment of the capped ridge
  residual of the two-valued pattern and exchangeability of the permuted patterns.
* A radial tail at fixed good `θ`. On the gate, `Φ_θ(ε)` is an affine image of the radial sum
  `Σ_a ψ_d(|v_a|²) Φ_θ(e_a)`. The radial Stein recursion bounds its `80`-th trace moment by
  `(Cν/d)^39 (CT/d)` (`angularDiagLift_radial_tail`).

The row-norm gate costs `d^(-2)/64`, and the total is `6/256 < 1/32` of the small failure.
-/

open Matrix MeasureTheory Filter Topology ProbabilityTheory
open scoped BigOperators Classical Matrix.Norms.L2Operator ENNReal

namespace EllipsoidFitting.Graph.RemainingScaffold
open OriginalEstimatesProof Quantitative CompressedLiftGram GramRankOne MPInverse
open ProductVariance ProjectedIdentityRotation

variable {ε : ℝ} {a : ℕ} {m : ℕ → ℕ} {γ : ℕ → ℝ}

/-- Quadratic-form bounds define measurable sets. -/
theorem measurableSet_qfBound {α : Type*} [MeasurableSpace α] {d : ℕ} (f : α → Mat d)
    (hf : ∀ a b, Measurable fun x => f x a b) (r : ℝ) :
    MeasurableSet {x | QFBound (f x) r} := by
  have hsymm : MeasurableSet {x | (f x).IsSymm} := by
    have he : {x | (f x).IsSymm} = ⋂ i, ⋂ j, {x | f x j i = f x i j} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Matrix.IsSymm.ext_iff]
    rw [he]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      measurableSet_eq_fun (hf j i) (hf i j)
  have hclosed : IsClosed {E : Fin d → Fin d → ℝ |
      ∀ y : Fin d → ℝ, |y ⬝ᵥ ((E : Mat d) *ᵥ y)| ≤ r * (y ⬝ᵥ y)} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun y => isClosed_le ?_ continuous_const
    simp only [dotProduct, Matrix.mulVec]
    exact (continuous_finsetSum _ fun i _ => continuous_const.fun_mul
      (continuous_finsetSum _ fun j _ =>
        (continuous_apply_apply i j).fun_mul continuous_const)).abs
  have hF : Measurable fun x => (f x : Fin d → Fin d → ℝ) :=
    measurable_pi_iff.mpr fun a => measurable_pi_iff.mpr fun b => hf a b
  have hq : MeasurableSet {x | ∀ y : Fin d → ℝ, |y ⬝ᵥ (f x *ᵥ y)| ≤ r * (y ⬝ᵥ y)} :=
    hF hclosed.measurableSet
  exact hsymm.inter hq

/-! ## The angular event -/

/-- Row-wise Cauchy–Schwarz: `|A y|² ≤ ⟨A, A⟩ |y|²`. -/
private theorem u14_mulVec_dot_le_frob {d : ℕ} (X : Mat d) (y : Fin d → ℝ) :
    (X *ᵥ y) ⬝ᵥ (X *ᵥ y) ≤ frobInner X X * (y ⬝ᵥ y) := by
  have he (i : Fin d) : (X *ᵥ y) i ^ 2 ≤ (∑ j, X i j ^ 2) * ∑ j, y j ^ 2 := by
    simpa only [Matrix.mulVec, dotProduct] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d)) (X i) y
  calc (X *ᵥ y) ⬝ᵥ (X *ᵥ y) = ∑ i, (X *ᵥ y) i ^ 2 := by simp only [dotProduct, sq]
    _ ≤ ∑ i, (∑ j, X i j ^ 2) * ∑ j, y j ^ 2 := Finset.sum_le_sum fun i _ => he i
    _ = frobInner X X * (y ⬝ᵥ y) := by
        rw [← Finset.sum_mul, frobInner_eq_sum]
        simp only [sq, dotProduct]

private theorem u14_dot_add_le {d : ℕ} (a b : Fin d → ℝ) :
    (a + b) ⬝ᵥ (a + b) ≤ 2 * (a ⬝ᵥ a) + 2 * (b ⬝ᵥ b) := by
  simp only [dotProduct, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (a i - b i)]

private theorem u14_dot_self_nonneg {d : ℕ} (a : Fin d → ℝ) : 0 ≤ a ⬝ᵥ a :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (a i)

/-- The quadratic form of the square of a symmetric matrix. -/
private theorem u14_dot_sq_mulVec {d : ℕ} {R : Mat d} (hR : R.IsSymm) (y : Fin d → ℝ) :
    y ⬝ᵥ ((R ^ 2) *ᵥ y) = (R *ᵥ y) ⬝ᵥ (R *ᵥ y) := by
  rw [sq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hR.eq]

/-- The square of a symmetric `R` is bounded by a comparison matrix `M` in operator norm and the
Frobenius distance. -/
private theorem u14_qf_sq {d : ℕ} {R : Mat d} (hR : R.IsSymm) (M : Mat d) :
    QFBound (R ^ 2) (2 * ‖M‖ ^ 2 + 2 * frobInner (R - M) (R - M)) := by
  refine ⟨hR.pow 2, fun y => ?_⟩
  rw [u14_dot_sq_mulVec hR y, abs_of_nonneg (u14_dot_self_nonneg _)]
  have hsplit : R *ᵥ y = M *ᵥ y + (R - M) *ᵥ y := by rw [Matrix.sub_mulVec]; abel
  rw [hsplit]
  have h1 := dotProduct_mulVec_self_le_l2_opNorm M y
  have h2 := u14_mulVec_dot_le_frob (R - M) y
  calc _ ≤ 2 * ((M *ᵥ y) ⬝ᵥ (M *ᵥ y)) + 2 * (((R - M) *ᵥ y) ⬝ᵥ ((R - M) *ᵥ y)) :=
        u14_dot_add_le _ _
    _ ≤ 2 * (‖M‖ ^ 2 * (y ⬝ᵥ y)) + 2 * (frobInner (R - M) (R - M) * (y ⬝ᵥ y)) := by
        linarith
    _ = _ := by ring

/-- The permutation matrix of `π`, as a rotation. -/
private def u14_permRot {d : ℕ} (π : Equiv.Perm (Fin d)) : Rotation d :=
  ⟨π.permMatrix ℝ, by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul,
      inv_mul_cancel, Matrix.permMatrix_one]⟩

private theorem u14_conjugate_permRot_diagonal {d : ℕ} (π : Equiv.Perm (Fin d)) (x : Fin d → ℝ) :
    conjugate (u14_permRot π) (Matrix.diagonal x) = Matrix.diagonal (x ∘ π) := by
  ext i j
  simp [conjugate, u14_permRot, Matrix.mul_apply, Matrix.diagonal_apply, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply]
  rw [Finset.sum_eq_single (π i)]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

private theorem u14_conjugate_pow {d : ℕ} (U : Rotation d) (X : Mat d) (k : ℕ) :
    conjugate U X ^ k = conjugate U (X ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, conjugate_mul, ← pow_succ]

/-- Permuting the pattern is conjugating by the permutation matrix after rotating the sample. -/
private theorem u14_cappedDiagResidual_perm {d m : ℕ} (π : Equiv.Perm (Fin d))
    (v : Fin m → Fin d → ℝ) (lam : ℝ) (x : Fin d → ℝ) :
    cappedDiagResidual (rotateSample (u14_permRot π) v) lam (x ∘ π) =
      conjugate (u14_permRot π) (cappedDiagResidual v lam x) := by
  rw [cappedDiagResidual, cappedDiagResidual, ← u14_conjugate_permRot_diagonal, ridgeMap_rotate,
    ridgeTrace_rotate, conjugate_smul]

/-- **Exchangeability.** The trace moments of the capped residual of a permuted pattern do not
depend on the permutation. -/
private theorem u14_integral_perm {d m : ℕ} (π : Equiv.Perm (Fin d)) (lam : ℝ)
    (x : Fin d → ℝ) (n : ℕ) :
    ∫ v, (cappedDiagResidual v lam (x ∘ π) ^ n).trace ∂gaussianSample d m =
      ∫ v, (cappedDiagResidual v lam x ^ n).trace ∂gaussianSample d m := by
  have h := integral_rotateSample (m := m) (u14_permRot π)
    (fun v => (cappedDiagResidual v lam (x ∘ π) ^ n).trace)
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  dsimp only
  rw [u14_cappedDiagResidual_perm, u14_conjugate_pow, trace_conjugate]

private theorem u14_perm_dot {d : ℕ} (hd : 2 ≤ d) (π : Equiv.Perm (Fin d)) :
    (twoValuedPattern d ∘ π) ⬝ᵥ (twoValuedPattern d ∘ π) = 1 :=
  (comp_equiv_dotProduct_comp_equiv _ _ π).trans (twoValuedPattern_dotProduct hd)

private theorem u14_perm_sum {d : ℕ} (hd : 2 ≤ d) (π : Equiv.Perm (Fin d)) :
    ∑ i, (twoValuedPattern d ∘ π) i = 0 := by
  rw [← twoValuedPattern_sum hd]
  exact Equiv.sum_comp π (twoValuedPattern d)

private theorem u14_integrable_trace_pow {d m : ℕ} (hd : 2 ≤ d) {lam : ℝ} (hlam : 0 < lam)
    (π : Equiv.Perm (Fin d)) (n : ℕ) :
    Integrable (fun v : Fin m → Fin d → ℝ =>
      (cappedDiagResidual v lam (twoValuedPattern d ∘ π) ^ n).trace) (gaussianSample d m) := by
  refine integrable_bounded (B := (d : ℝ) * ((d : ℝ) * 1 + 1) ^ n) ?_ ?_
  · simp only [Matrix.trace, Matrix.diag]
    exact Finset.measurable_fun_sum _ (fun a _ => measurable_matrix_power_entries
      (fun v : Fin m → Fin d → ℝ => cappedDiagResidual v lam (twoValuedPattern d ∘ π))
      (measurable_cappedDiagResidual_entry lam _) n a a)
  · intro v
    refine matrix_trace_abs_le (matrix_power_abs_le zero_le_one ?_ n)
    intro a b
    have h := (entry_square_le_frobInner _ a b).trans
      (cappedDiagResidual_frob_le v hlam (twoValuedPattern d ∘ π))
    rw [u14_perm_dot hd] at h
    exact (sq_le_one_iff_abs_le_one _).mp h

/-- **The pointwise comparison.** If the full-Gram residuals of the permuted patterns are
`Cλ`-close to the ridge residuals, the ridge scale is at least `k₀`, and the averaged eighth
trace moments of the capped residuals are small, then `𝒲(v) ≤ r`. -/
private theorem u14_qfBound_of_trace {d s : ℕ} (hd : 2 ≤ d) (v : Fin s → Fin d → ℝ)
    {lam Cf r k0 : ℝ} (hk0 : 0 < k0) (hk : k0 ≤ 8192 / (8192 + ridgeTrace v lam))
    (hfr : ∀ π : Equiv.Perm (Fin d),
      frobInner (projPerp v (Matrix.diagonal (twoValuedPattern d ∘ π)) -
          ridgeMap v lam (Matrix.diagonal (twoValuedPattern d ∘ π)))
        (projPerp v (Matrix.diagonal (twoValuedPattern d ∘ π)) -
          ridgeMap v lam (Matrix.diagonal (twoValuedPattern d ∘ π))) ≤ (Cf * lam) ^ 2)
    (hr : 4 * ((d : ℝ) - 1) * (Cf * lam) ^ 2 ≤ r)
    (hsmall : 256 * ((d : ℝ) - 1) ^ 4 * ∑ π : Equiv.Perm (Fin d),
        (cappedDiagResidual v lam (twoValuedPattern d ∘ π) ^ 8).trace ≤
      r ^ 4 * k0 ^ 8 * (Nat.factorial d : ℝ)) :
    QFBound (diagResidualAverage v) r := by
  set k : ℝ := 8192 / (8192 + ridgeTrace v lam) with hk_def
  have hkpos : 0 < k := lt_of_lt_of_le hk0 hk
  set N : ℝ := (Nat.factorial d : ℝ) with hN_def
  have hNpos : 0 < N := by rw [hN_def]; exact_mod_cast Nat.factorial_pos d
  have hd1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  let P : Equiv.Perm (Fin d) → Mat d := fun π => Matrix.diagonal (twoValuedPattern d ∘ π)
  let R : Equiv.Perm (Fin d) → Mat d := fun π => projPerp v (P π)
  let M : Equiv.Perm (Fin d) → Mat d := fun π => ridgeMap v lam (P π)
  let Rh : Equiv.Perm (Fin d) → Mat d := fun π =>
    cappedDiagResidual v lam (twoValuedPattern d ∘ π)
  have hRh : ∀ π, Rh π = k • M π := fun π => rfl
  have hRsymm : ∀ π, (R π).IsSymm := fun π => by
    change (projPerp v (P π)).IsSymm
    rw [projPerp_apply]
    exact (Matrix.isSymm_diagonal _).sub (projS_isSymm v _)
  have hRhsymm : ∀ π, (Rh π).IsSymm := fun π =>
    cappedDiagResidual_isSymm v lam (twoValuedPattern d ∘ π)
  have hMnorm : ∀ π, ‖M π‖ ^ 2 = ‖Rh π‖ ^ 2 / k ^ 2 := by
    intro π
    rw [hRh, norm_smul, Real.norm_eq_abs, abs_of_pos hkpos]
    field_simp
  have hsq : ∀ π, QFBound (R π ^ 2) (2 * (‖Rh π‖ ^ 2 / k ^ 2) + 2 * (Cf * lam) ^ 2) := by
    intro π
    refine (u14_qf_sq (hRsymm π) (M π)).mono ?_
    rw [hMnorm π]
    have h := hfr π
    change frobInner (R π - M π) (R π - M π) ≤ (Cf * lam) ^ 2 at h
    linarith
  have hsum := QFBound.sum Finset.univ (fun π _ => hsq π)
  have hW := hsum.smul (((d : ℝ) - 1) / N)
  have hEq : diagResidualAverage v = (((d : ℝ) - 1) / N) • ∑ π, R π ^ 2 := rfl
  rw [hEq]
  refine hW.mono ?_
  -- the numerical bound
  have hA0 : ∀ π, 0 ≤ ‖Rh π‖ ^ 2 := fun π => pow_nonneg (norm_nonneg _) 2
  set A : ℝ := ∑ π, ‖Rh π‖ ^ 2 with hA_def
  have hA_nonneg : 0 ≤ A := Finset.sum_nonneg fun π _ => hA0 π
  have hpm : A ^ 4 ≤ N ^ 3 * ∑ π, (‖Rh π‖ ^ 2) ^ 4 := by
    have := pow_sum_le_card_mul_sum_pow (s := (Finset.univ : Finset (Equiv.Perm (Fin d))))
      (f := fun π => ‖Rh π‖ ^ 2) (fun π _ => hA0 π) 3
    simpa [Finset.card_univ, Fintype.card_perm, Fintype.card_fin, hN_def] using this
  have htr : ∀ π, (‖Rh π‖ ^ 2) ^ 4 ≤ (Rh π ^ 8).trace := by
    intro π
    rw [← pow_mul]
    simpa using opNorm_pow_le_trace (hRhsymm π) 2
  have hT : ∑ π, (‖Rh π‖ ^ 2) ^ 4 ≤ ∑ π, (Rh π ^ 8).trace :=
    Finset.sum_le_sum fun π _ => htr π
  have hr0 : 0 ≤ r := le_trans (by positivity) hr
  have hkey : 4 * ((d : ℝ) - 1) * A ≤ N * r * k0 ^ 2 := by
    have h4 : (4 * ((d : ℝ) - 1) * A) ^ 4 ≤ (N * r * k0 ^ 2) ^ 4 := by
      calc (4 * ((d : ℝ) - 1) * A) ^ 4 = 256 * ((d : ℝ) - 1) ^ 4 * A ^ 4 := by ring
        _ ≤ 256 * ((d : ℝ) - 1) ^ 4 * (N ^ 3 * ∑ π, (Rh π ^ 8).trace) := by
            gcongr
            exact hpm.trans (mul_le_mul_of_nonneg_left hT (by positivity))
        _ = N ^ 3 * (256 * ((d : ℝ) - 1) ^ 4 * ∑ π, (Rh π ^ 8).trace) := by ring
        _ ≤ N ^ 3 * (r ^ 4 * k0 ^ 8 * N) := by gcongr
        _ = (N * r * k0 ^ 2) ^ 4 := by ring
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h4
  have hk2 : k0 ^ 2 ≤ k ^ 2 := pow_le_pow_left₀ hk0.le hk 2
  have h1 : 4 * ((d : ℝ) - 1) * A ≤ N * r * k ^ 2 :=
    hkey.trans (mul_le_mul_of_nonneg_left hk2 (by positivity))
  have habs : |((d : ℝ) - 1) / N| = ((d : ℝ) - 1) / N :=
    abs_of_nonneg (div_nonneg (by linarith) hNpos.le)
  have hsumeq : ∑ π : Equiv.Perm (Fin d), (2 * (‖Rh π‖ ^ 2 / k ^ 2) + 2 * (Cf * lam) ^ 2) =
      2 / k ^ 2 * A + N * (2 * (Cf * lam) ^ 2) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul, hA_def, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun π _ => by ring
  rw [habs, hsumeq]
  have hk2pos : 0 < k ^ 2 := by positivity
  have h2 : ((d : ℝ) - 1) / N * (2 / k ^ 2 * A) ≤ r / 2 := by
    rw [show ((d : ℝ) - 1) / N * (2 / k ^ 2 * A) = (4 * ((d : ℝ) - 1) * A) / (2 * N * k ^ 2) by
      field_simp; ring]
    rw [div_le_iff₀ (by positivity)]
    nlinarith [h1]
  have h3 : ((d : ℝ) - 1) / N * (N * (2 * (Cf * lam) ^ 2)) ≤ r / 2 := by
    rw [show ((d : ℝ) - 1) / N * (N * (2 * (Cf * lam) ^ 2)) = 2 * ((d : ℝ) - 1) * (Cf * lam) ^ 2 by
      field_simp]
    linarith
  rw [mul_add]
  linarith

/-- The final arithmetic, in the variable `x = d^(1/20)`. -/
private theorem u14_numeric {x c C8 k0 I N : ℝ} (hx : 1 ≤ x) (hc : 1 ≤ c) (hk0 : 0 < k0)
    (hC8 : 0 < C8) (hN : 0 < N) (hI : I ≤ C8 / ((c * x)⁻¹ ^ 8 * (x ^ 20) ^ 3))
    (hQ : 256 ^ 2 * C8 * c ^ 8 / k0 ^ 8 * (x ^ 4)⁻¹ ≤ 1) :
    256 * (x ^ 20 - 1) ^ 4 / ((x ^ 18) ^ 4 * k0 ^ 8 * N) * (N * I) ≤ 1 / 256 * (x ^ 40)⁻¹ := by
  have hx0 : 0 < x := by linarith
  have hc0 : 0 < c := by linarith
  have hD1 : 0 ≤ x ^ 20 - 1 := by
    have := one_le_pow₀ (n := 20) hx
    linarith
  have hD4 : (x ^ 20 - 1) ^ 4 ≤ (x ^ 20) ^ 4 := pow_le_pow_left₀ hD1 (by linarith) 4
  have e1 : 256 * (x ^ 20 - 1) ^ 4 / ((x ^ 18) ^ 4 * k0 ^ 8 * N) * (N * I) =
      256 * (x ^ 20 - 1) ^ 4 * I / ((x ^ 18) ^ 4 * k0 ^ 8) := by
    field_simp
  rw [e1]
  have hB : C8 / ((c * x)⁻¹ ^ 8 * (x ^ 20) ^ 3) = C8 * c ^ 8 / x ^ 52 := by
    field_simp
  rw [hB] at hI
  have hQ' : 256 ^ 2 * C8 * c ^ 8 ≤ x ^ 4 * k0 ^ 8 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity), div_le_iff₀ (by positivity)] at hQ
    exact hQ
  have hBnn : 0 ≤ C8 * c ^ 8 / x ^ 52 := by positivity
  rw [div_le_iff₀ (by positivity)]
  calc 256 * (x ^ 20 - 1) ^ 4 * I ≤ 256 * (x ^ 20 - 1) ^ 4 * (C8 * c ^ 8 / x ^ 52) :=
        mul_le_mul_of_nonneg_left hI (by positivity)
    _ ≤ 256 * (x ^ 20) ^ 4 * (C8 * c ^ 8 / x ^ 52) := by gcongr
    _ = (256 ^ 2 * C8 * c ^ 8) * x ^ 28 / 256 := by
        field_simp
    _ ≤ (x ^ 4 * k0 ^ 8) * x ^ 28 / 256 := by gcongr
    _ = 1 / 256 * (x ^ 40)⁻¹ * ((x ^ 18) ^ 4 * k0 ^ 8) := by
        field_simp

/-- On the windows and the row-norm gate, the permutation-averaged diagonal residual is at most
`d^(9/10)`, except with probability `d^(-2)/256`. -/
theorem diagResidualAverage_failure_le (h : AdmissibleFamily ε a m γ) :
    ∀ᶠ d : ℕ in atTop,
      gaussianSample d (m d) {v | SeedWindowGood (γ d) v ∧ OffdiagWindowGood (γ d) v ∧
        (∀ c, |v c ⬝ᵥ v c - 1| ≤ 1 / 2) ∧
        ¬QFBound (diagResidualAverage v) ((d : ℝ) ^ (9 / 10 : ℝ))} ≤
          (1 / 256 : ℝ≥0∞) * smallFailure d := by
  obtain ⟨Cf, hCf, hfrob⟩ := projPerp_diagonal_sub_ridgeMap_frob_le
  obtain ⟨C8, hC8, h8⟩ := integral_cappedDiagResidual_eighth_le
  set c : ℝ := 2 * Cf + 1 with hc_def
  have hc1 : 1 ≤ c := by linarith
  have hc0 : 0 < c := by linarith
  set k0 : ℝ := 8192 / (8192 + 10 ^ 9) with hk0_def
  have hk0 : 0 < k0 := by rw [hk0_def]; norm_num
  set Q : ℝ := 256 ^ 2 * C8 * c ^ 8 / k0 ^ 8 with hQ_def
  have hlim : ∀ᶠ d : ℕ in atTop, Q * (d : ℝ) ^ (-(1 / 5 : ℝ)) ≤ 1 := by
    have ht : Tendsto (fun d : ℕ => Q * (d : ℝ) ^ (-(1 / 5 : ℝ))) atTop (𝓝 0) := by
      have h0 := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp
        tendsto_natCast_atTop_atTop).const_mul Q
      simpa using h0
    exact (ht.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))).mono (fun d hd => hd)
  filter_upwards [h.calibrated, h.aspect_range, eventually_ge_atTop 2, hlim]
    with d hcal hwindow hd2 hQd
  have hd0 : 0 < d := lt_of_lt_of_le (by norm_num) hd2
  have hd1 : 1 ≤ d := hd0
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd2
  have hdpos : (0 : ℝ) < d := by linarith
  have hdsq : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
  -- calibration: `d²/8 ≤ m d ≤ d²`
  have hcal' : 2 * ((m d : ℝ) / (d : ℝ) ^ 2) = γ d := by
    rw [hcal, aspect]
    ring
  have hsl : (d : ℝ) ^ 2 / 8 ≤ m d := by
    have h1 : (1 : ℝ) / 8 ≤ (m d : ℝ) / (d : ℝ) ^ 2 := by linarith [hwindow.1]
    rw [le_div_iff₀ hdsq] at h1
    linarith
  have hsu : (m d : ℝ) ≤ (d : ℝ) ^ 2 := by
    have h1 : (m d : ℝ) / (d : ℝ) ^ 2 ≤ 3 / 8 := by linarith [hwindow.2]
    rw [div_le_iff₀ hdsq] at h1
    linarith
  have hsN : m d ≤ d ^ 2 := by exact_mod_cast hsu
  -- the variable `x = d^(1/20)`
  set x : ℝ := (d : ℝ) ^ (1 / 20 : ℝ) with hx_def
  have hx : 0 < x := Real.rpow_pos_of_pos hdpos _
  have hx1 : 1 ≤ x := Real.one_le_rpow (by exact_mod_cast hd1) (by norm_num)
  have hxpow (q : ℝ) (k : ℕ) (hq : q = (k : ℝ) / 20) : (d : ℝ) ^ q = x ^ k := by
    rw [hx_def, ← Real.rpow_natCast, ← Real.rpow_mul hdpos.le, hq]
    congr 1
    ring
  have hxneg (q : ℝ) (k : ℕ) (hq : q = (k : ℝ) / 20) : (d : ℝ) ^ (-q) = (x ^ k)⁻¹ := by
    rw [Real.rpow_neg hdpos.le, hxpow q k hq]
  have hx20 : (d : ℝ) = x ^ 20 := by
    rw [← hxpow 1 20 (by norm_num), Real.rpow_one]
  have hr_eq : (d : ℝ) ^ (9 / 10 : ℝ) = x ^ 18 := hxpow _ 18 (by norm_num)
  have hd2inv : (d : ℝ) ^ (-2 : ℝ) = (x ^ 40)⁻¹ := hxneg 2 40 (by norm_num)
  have hQ' : Q * (x ^ 4)⁻¹ ≤ 1 := by rwa [hxneg (1 / 5) 4 (by norm_num)] at hQd
  -- the ridge parameter `λ = 1/(c x)`
  set lam : ℝ := (c * x)⁻¹ with hlam_def
  have hlam : 0 < lam := inv_pos.mpr (by positivity)
  have hlam1 : lam ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  have hrpos : (0 : ℝ) < (d : ℝ) ^ (9 / 10 : ℝ) := Real.rpow_pos_of_pos hdpos _
  set N : ℝ := (Nat.factorial d : ℝ) with hN_def
  have hNpos : 0 < N := by rw [hN_def]; exact_mod_cast Nat.factorial_pos d
  -- the Markov function
  set K : ℝ := 256 * ((d : ℝ) - 1) ^ 4 / (((d : ℝ) ^ (9 / 10 : ℝ)) ^ 4 * k0 ^ 8 * N) with hK_def
  have hK : 0 ≤ K := by positivity
  let F : (Fin (m d) → Fin d → ℝ) → ℝ := fun v => K * ∑ π : Equiv.Perm (Fin d),
    (cappedDiagResidual v lam (twoValuedPattern d ∘ π) ^ 8).trace
  have hFint : Integrable F (gaussianSample d (m d)) :=
    (integrable_finsetSum _ fun π _ => u14_integrable_trace_pow hd2 hlam π 8).const_mul K
  have hFnn : 0 ≤ᵐ[gaussianSample d (m d)] F := by
    refine Filter.Eventually.of_forall fun v => ?_
    refine mul_nonneg hK (Finset.sum_nonneg fun π _ => ?_)
    simpa using trace_pow_two_mul_nonneg (cappedDiagResidual_isSymm v lam
      (twoValuedPattern d ∘ π)) 4
  refine le_trans (hFint.measure_le_integral hFnn ?_) ?_
  · -- on the bad event, `F ≥ 1`
    rintro v ⟨hg, hoff, hη, hnot⟩
    by_contra hlt
    push Not at hlt
    apply hnot
    have hbounds := ridgeResidual_projPerp_one_bounds hd0 v hwindow.1 hwindow.2 hsl hsu hg.1 hη
      hlam hlam1
    have htr0 := ridgeTrace_nonneg v hlam
    have hk : k0 ≤ 8192 / (8192 + ridgeTrace v lam) := by
      rw [hk0_def]
      exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith [hbounds.2])
    refine u14_qfBound_of_trace hd2 v hk0 hk (fun π => hfrob hd0 v hwindow.1 hwindow.2 hg.1 hoff
      _ (u14_perm_sum hd2 π) (u14_perm_dot hd2 π).le hlam) ?_ ?_
    · -- `4 (d - 1) (C λ)² ≤ d^(9/10)`
      have e1 : (Cf * lam) ^ 2 = Cf ^ 2 / (c ^ 2 * x ^ 2) := by
        rw [hlam_def]
        field_simp
      have hc2 : 4 * Cf ^ 2 ≤ c ^ 2 := by nlinarith
      rw [e1, hr_eq, hx20, mul_div_assoc', div_le_iff₀ (by positivity)]
      have hx20' : 0 ≤ x ^ 20 := by positivity
      calc 4 * (x ^ 20 - 1) * Cf ^ 2 ≤ 4 * Cf ^ 2 * x ^ 20 := by nlinarith [sq_nonneg Cf]
        _ ≤ c ^ 2 * x ^ 20 := mul_le_mul_of_nonneg_right hc2 hx20'
        _ = x ^ 18 * (c ^ 2 * x ^ 2) := by ring
    · -- the small averaged trace
      have hden : 0 < ((d : ℝ) ^ (9 / 10 : ℝ)) ^ 4 * k0 ^ 8 * N := by positivity
      have h2 := hlt
      change K * _ < 1 at h2
      rw [hK_def, div_mul_eq_mul_div, div_lt_one hden] at h2
      exact h2.le
  · -- the integral
    have hint : ∫ v, F v ∂gaussianSample d (m d) = K * (N *
        ∫ v, (cappedDiagResidual v lam (twoValuedPattern d) ^ 8).trace
          ∂gaussianSample d (m d)) := by
      simp only [F]
      rw [integral_const_mul, integral_finsetSum _
        (fun π _ => u14_integrable_trace_pow hd2 hlam π 8)]
      congr 1
      rw [Finset.sum_congr rfl (fun π _ => u14_integral_perm π lam (twoValuedPattern d) 8),
        Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    have hI := h8 d (m d) hd2 hsN lam hlam hlam1
    have hfinal : ∫ v, F v ∂gaussianSample d (m d) ≤ 1 / 256 * (d : ℝ) ^ (-2 : ℝ) := by
      rw [hint, hK_def, hd2inv, hr_eq]
      rw [hlam_def, hx20] at hI
      rw [hx20]
      exact u14_numeric hx1 hc1 hk0 hC8 hNpos hI hQ'
    have h256 : (1 / 256 : ℝ≥0∞) = ENNReal.ofReal (1 / 256 : ℝ) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num
    calc ENNReal.ofReal (∫ v, F v ∂gaussianSample d (m d))
        ≤ ENNReal.ofReal (1 / 256 * (d : ℝ) ^ (-2 : ℝ)) := ENNReal.ofReal_le_ofReal hfinal
      _ = (1 / 256 : ℝ≥0∞) * smallFailure d := by
        rw [smallFailure, h256, ← ENNReal.ofReal_mul (by norm_num)]

/-! ## The radial tail -/

/-- On the row-norm gate, the angular lift of the radial deviation is an affine image of the
radial sum `Σ_a ψ_d(|v_a|²) Φ_θ(e_a)`. -/
private theorem u15_lift_eq_radial {d s : ℕ} (hd : 8 ≤ d) (θ v : Fin s → Fin d → ℝ)
    (hv : ∀ c, |v c ⬝ᵥ v c - 1| ≤ 1 / 2) :
    angularDiagLift θ (fun c => 1 - (v c ⬝ᵥ v c)⁻¹) =
      (1 - 2 / (d : ℝ))⁻¹ • ((∑ a, radialCoeff d (v a ⬝ᵥ v a) • angularDiagLift θ (Pi.single a 1)) -
        (2 / (d : ℝ)) • angularDiagLift θ (fun _ => 1)) := by
  have hdR : (8 : ℝ) ≤ d := by exact_mod_cast hd
  have hδ : 2 / (d : ℝ) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have h1δ : (1 : ℝ) - 2 / d ≠ 0 := by linarith
  rw [angularDiagLift_eq_sum θ (fun c => 1 - (v c ⬝ᵥ v c)⁻¹),
    angularDiagLift_eq_sum θ (fun _ => 1), Finset.smul_sum, ← Finset.sum_sub_distrib,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hr : 1 / 2 ≤ v c ⬝ᵥ v c := by linarith [(abs_le.mp (hv c)).1]
  rw [radialCoeff_of_half_le d hr, one_smul, ← sub_smul, smul_smul]
  congr 1
  rw [show 1 - (1 - 2 / (d : ℝ)) / (v c ⬝ᵥ v c) - 2 / d =
      (1 - 2 / d) * (1 - (v c ⬝ᵥ v c)⁻¹) by ring, ← mul_assoc, inv_mul_cancel₀ h1δ, one_mul]

/-- **The radial tail at a fixed angular configuration.** If the variance proxy of `θ` is at
most `ν` with trace at most `T`, and the angular lift of the constant vector is at most `c₁`,
then on the gate the angular lift of the radial deviation exceeds `t` with probability at most
`(Kqν/d)^(q-1) (KT/d) / (t/2)^(2q)`. -/
theorem angularDiagLift_radial_tail :
    ∃ K : ℝ, 0 < K ∧ ∀ {d s : ℕ}, 8 ≤ d → ∀ (θ : Fin s → Fin d → ℝ) {ν T c₁ t : ℝ},
      0 ≤ ν → QFBound (angularProxy θ) ν → (angularProxy θ).trace ≤ T →
      QFBound (angularDiagLift θ (fun _ => 1)) c₁ → 0 < t → 2 / (d : ℝ) * c₁ ≤ t / 4 →
      ∀ q : ℕ, 1 ≤ q →
        gaussianSample d s {v | (∀ c, |v c ⬝ᵥ v c - 1| ≤ 1 / 2) ∧
          ¬QFBound (angularDiagLift θ (fun c => 1 - (v c ⬝ᵥ v c)⁻¹)) t} ≤
            ENNReal.ofReal ((K * q * ν / d) ^ (q - 1) * (K * T / d) / (t / 2) ^ (2 * q)) := by
  obtain ⟨K, hK, hmom⟩ := integral_trace_radialSum_pow_le
  obtain ⟨Kψ, hKψ, hψ⟩ := radialCoeff_bounds
  refine ⟨K, hK, ?_⟩
  intro d s hd θ ν T c₁ t hν hV hT h1 ht htc q hq
  have hd3 : 3 ≤ d := le_trans (by norm_num) hd
  have hdR : (8 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hδ0 : 0 ≤ 2 / (d : ℝ) := by positivity
  have hδ : 2 / (d : ℝ) ≤ 1 / 4 := by
    rw [div_le_iff₀ hdpos]
    linarith
  have h1δ : 0 < 1 - 2 / (d : ℝ) := by linarith
  have ht2 : 0 < t / 2 := by linarith
  -- the coefficient matrices `C_a = Φ_θ(e_a)` and the radial sum
  set C : Fin s → Mat d := fun a => angularDiagLift θ (Pi.single a 1) with hC_def
  have hCs : ∀ a, (C a).IsSymm := fun a => angularDiagLift_isSymm θ _
  have hsum : ∑ a, C a ^ 2 = angularProxy θ := rfl
  set F : (Fin s → Fin d → ℝ) → Mat d := fun v => ∑ a, radialCoeff d (v a ⬝ᵥ v a) • C a
    with hF_def
  have hFs : ∀ v, (F v).IsSymm := by
    intro v
    have hFv : F v = angularDiagLift θ (fun a => radialCoeff d (v a ⬝ᵥ v a)) :=
      (angularDiagLift_eq_sum θ _).symm
    rw [hFv]
    exact angularDiagLift_isSymm θ _
  -- a large lift on the gate forces a large radial sum
  have hbad : ∀ v : Fin s → Fin d → ℝ, (∀ c, |v c ⬝ᵥ v c - 1| ≤ 1 / 2) →
      ¬QFBound (angularDiagLift θ (fun c => 1 - (v c ⬝ᵥ v c)⁻¹)) t →
        ¬QFBound (F v) (t / 2) := by
    intro v hv hnot hF
    apply hnot
    rw [u15_lift_eq_radial hd θ v hv]
    refine ((hF.sub (h1.smul (2 / (d : ℝ)))).smul (1 - 2 / (d : ℝ))⁻¹).mono ?_
    rw [abs_of_nonneg hδ0, abs_of_pos (inv_pos.mpr h1δ), inv_mul_le_iff₀ h1δ]
    nlinarith [mul_le_mul_of_nonneg_right hδ ht.le]
  -- the radial sum is bounded and measurable
  have hFapply : ∀ v i j, F v i j = ∑ a, radialCoeff d (v a ⬝ᵥ v a) * C a i j := by
    intro v i j
    simp only [hF_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hmeasF : ∀ i j, Measurable fun v : Fin s → Fin d → ℝ => F v i j := by
    intro i j
    simp only [hFapply]
    exact Finset.measurable_sum _ fun a _ =>
      ((contDiff_radialCoeff d).continuous.comp
        ((continuous_apply a).dotProduct (continuous_apply a))).measurable.mul_const _
  set M : ℝ := ∑ i, ∑ j, Kψ * ∑ a, |C a i j| with hM_def
  have hterm0 : ∀ i j, 0 ≤ Kψ * ∑ a, |C a i j| := fun i j =>
    mul_nonneg hKψ.le (Finset.sum_nonneg fun a _ => abs_nonneg _)
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hterm0 i j
  have hFb : ∀ v i j, |F v i j| ≤ M := by
    intro v i j
    rw [hFapply]
    calc |∑ a, radialCoeff d (v a ⬝ᵥ v a) * C a i j|
        ≤ ∑ a, |radialCoeff d (v a ⬝ᵥ v a) * C a i j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a, Kψ * |C a i j| := Finset.sum_le_sum fun a _ => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hψ d hd3 _).1 (abs_nonneg _)
      _ = Kψ * ∑ a, |C a i j| := by rw [Finset.mul_sum]
      _ ≤ ∑ j', Kψ * ∑ a, |C a i j'| :=
          Finset.single_le_sum (f := fun j' => Kψ * ∑ a, |C a i j'|)
            (fun j' _ => hterm0 i j') (Finset.mem_univ j)
      _ ≤ M := Finset.single_le_sum (f := fun i' => ∑ j', Kψ * ∑ a, |C a i' j'|)
            (fun i' _ => Finset.sum_nonneg fun j' _ => hterm0 i' j') (Finset.mem_univ i)
  have hint : Integrable (fun v => (F v ^ (2 * q)).trace) (gaussianSample d s) := by
    refine integrable_bounded (B := (d : ℝ) * ((d : ℝ) * M + 1) ^ (2 * q)) ?_ ?_
    · simp only [Matrix.trace, Matrix.diag]
      exact Finset.measurable_sum _ (fun a _ =>
        measurable_matrix_power_entries F hmeasF (2 * q) a a)
    · intro v
      exact matrix_trace_abs_le (matrix_power_abs_le hM0 (hFb v) (2 * q))
  -- the moment bound and Markov's inequality
  have hmomF := hmom hd3 C hCs hν (hsum ▸ hV) (hsum ▸ hT) q hq
  have hpos : 0 ≤ᵐ[gaussianSample d s] fun v => (F v ^ (2 * q)).trace / (t / 2) ^ (2 * q) :=
    Filter.Eventually.of_forall fun v =>
      div_nonneg (trace_pow_two_mul_nonneg (hFs v) q) (pow_nonneg ht2.le _)
  calc gaussianSample d s {v | (∀ c, |v c ⬝ᵥ v c - 1| ≤ 1 / 2) ∧
        ¬QFBound (angularDiagLift θ (fun c => 1 - (v c ⬝ᵥ v c)⁻¹)) t}
      ≤ ENNReal.ofReal (∫ v, (F v ^ (2 * q)).trace / (t / 2) ^ (2 * q) ∂gaussianSample d s) :=
        (hint.div_const _).measure_le_integral hpos fun v hv => by
          rw [le_div_iff₀ (pow_pos ht2 _), one_mul]
          exact (pow_lt_trace_of_not_QFBound (hFs v) ht2.le (by omega) (hbad v hv.1 hv.2)).le
    _ = ENNReal.ofReal ((∫ v, (F v ^ (2 * q)).trace ∂gaussianSample d s) / (t / 2) ^ (2 * q)) := by
        rw [integral_div]
    _ ≤ ENNReal.ofReal ((K * q * ν / d) ^ (q - 1) * (K * T / d) / (t / 2) ^ (2 * q)) :=
        ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hmomF (pow_nonneg ht2.le _))

/-! ## Step 04 -/

/-- The radial moment at order `q` absorbs the failure probability `d⁻²`
when its variance saving exceeds the cost of the target radius. -/
private theorem seed_radial_tail_at_rate (q : ℕ) {t K Cp Ct : ℝ}
    (hgap : 0 < ((q-1 : ℕ) : ℝ)/10 - (2*q : ℕ)*t - 2)
    (hK : 0 < K) (hCp : 0 < Cp) (hCt : 0 < Ct) :
    ∀ᶠ d : ℕ in atTop,
      (K * q * (Cp * ((d : ℝ) ^ (9/10 : ℝ) + 1)) / d) ^ (q-1) *
        (K * (Ct * d) / d) / ((d : ℝ) ^ (-t) / 2) ^ (2*q) ≤ (d : ℝ) ^ (-2 : ℝ) / 256 := by
  let A := (K*q*(2*Cp))^(q-1)*(K*Ct)
  let g := ((q-1 : ℕ) : ℝ)/10 - (2*q : ℕ)*t - 2
  have hb := ((tendsto_rpow_atTop hgap).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop
    (256*A*2^(2*q))
  filter_upwards [hb,eventually_ge_atTop (1:ℕ)] with d hb hd
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd1
  change 256*A*2^(2*q) ≤ (d:ℝ)^g at hb
  have hbase : K*q*(Cp*((d:ℝ)^(9/10:ℝ)+1))/d ≤ (K*q*(2*Cp))*(d:ℝ)^(-1/10:ℝ) := by
    rw [show (-1/10:ℝ) = 9/10-1 by norm_num, Real.rpow_sub hd0,Real.rpow_one,mul_div_assoc']
    apply div_le_div_of_nonneg_right _ hd0.le
    have h1 := Real.one_le_rpow hd1 (by norm_num : (0:ℝ) ≤ 9/10)
    rw [mul_assoc (K*q)]
    apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ K*q)
    linarith only [mul_le_mul_of_nonneg_left h1 hCp.le]
  rw [div_le_div_iff₀ (pow_pos (div_pos (Real.rpow_pos_of_pos hd0 _) (by norm_num)) _) (by norm_num)]
  have hfactor : K*(Ct*d)/d = K*Ct := by field_simp
  rw [hfactor,div_pow ((d:ℝ)^(-t)) 2]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hbase (q-1)) (by positivity)) (by norm_num : (0:ℝ) ≤ 256)).trans
  rw [mul_pow,←Real.rpow_mul_natCast hd0.le,←Real.rpow_mul_natCast hd0.le, mul_div_assoc',
    le_div_iff₀ (by positivity),←Real.rpow_add hd0]
  calc
    _ = (256*A*2^(2*q))*(d:ℝ)^((-1/10:ℝ)*(q-1 : ℕ)) := by dsimp [A]; ring
    _ ≤ (d:ℝ)^g*(d:ℝ)^((-1/10:ℝ)*(q-1 : ℕ)) := mul_le_mul_of_nonneg_right hb (by positivity)
    _ = _ := by rw [←Real.rpow_add hd0]; congr 1; dsimp [g]; ring

/-- At trace order thirty the radial tail pays the failure probability
`d⁻²/256` at the original seventieth-power radius. -/
theorem seed_radial_tail_seventieth {K Cp Ct : ℝ} (hK : 0 < K) (hCp : 0 < Cp) (hCt : 0 < Ct) :
    ∀ᶠ d : ℕ in atTop,
      (K * (30 : ℕ) * (Cp * ((d : ℝ) ^ (9 / 10 : ℝ) + 1)) / d) ^ (30 - 1) * (K * (Ct * d) / d) /
          ((d : ℝ) ^ (-1 / 70 : ℝ) / 2) ^ (2 * 30) ≤ (d : ℝ) ^ (-2 : ℝ) / 256 := by
  simpa only [neg_div] using seed_radial_tail_at_rate 30 (t:=1/70) (by norm_num) hK hCp hCt

/-- The deterministic shift of the radial lift fits inside one quarter
of the production seed radius. -/
private theorem radial_shift_small :
    ∀ᶠ d : ℕ in atTop, 2 / (d : ℝ) * 300 ≤ (d : ℝ) ^ (-1 / 60 : ℝ) / 4 := by
  have hb := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<59/60)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 2400
  filter_upwards [hb,eventually_gt_atTop (0:ℕ)] with d hb hd
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast hd
  change 2400 ≤ (d:ℝ)^(59/60:ℝ) at hb
  rw [show (59/60:ℝ) = -1/60 + 1 by norm_num,Real.rpow_add hd0,Real.rpow_one] at hb
  rw [div_mul_eq_mul_div,div_le_div_iff₀ hd0 (by norm_num)]
  linarith

/-- **The trace-free lift bound (step 04).** On the seed and off-diagonal windows,
`‖offdiagInverseProjection v (calRTraceFreeDiagonal v)‖ ≤ d^(-1/60)` except with probability
`d^(-2)/32`. -/
theorem seed_tracefree_lift_bound_polynomial (h : AdmissibleFamily ε a m γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop,
      gaussianSample d (m d) {v | SeedWindowGood (γ d) v ∧ OffdiagWindowGood (γ d) v ∧
        ¬QFBound (offdiagInverseProjection v (calRTraceFreeDiagonal v))
          (C * (d : ℝ) ^ (-1 / 60 : ℝ))} ≤ (1 / 32 : ℝ≥0∞) * smallFailure d := by
  obtain ⟨Cp, hCp, hproxy⟩ := angularProxy_qfBound_of_average
  obtain ⟨Ct, hCt, htrace⟩ := angularProxy_trace_le
  obtain ⟨K, hK, htail⟩ := angularDiagLift_radial_tail
  refine ⟨1, one_pos, ?_⟩
  -- the radial tail is eventually below `d^(-2)/256`
  filter_upwards [h.calibrated, h.aspect_range, eventually_rowNorm_gate_failure_le,
    diagResidualAverage_failure_le h, eventually_ge_atTop (2 ^ 15 : ℕ), seed_radial_tail_at_rate 40 (t:=1/60) (by norm_num) hK hCp hCt,
    radial_shift_small] with d hcal hwindow hgate hWμ hd hnumd hsmalld
  have hd1 : 1 ≤ d := le_trans (by norm_num) hd
  have hd2' : 2 ≤ d := le_trans (by norm_num) hd
  have hd8 : 8 ≤ d := le_trans (by norm_num) hd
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
  -- the parameters
  set t : ℝ := (d : ℝ) ^ (-1 / 60 : ℝ) with ht_def
  have ht : 0 < t := Real.rpow_pos_of_pos hdpos _
  set ν : ℝ := Cp * ((d : ℝ) ^ (9 / 10 : ℝ) + 1) with hν_def
  have hν : 0 ≤ ν := by positivity
  set T : ℝ := Ct * d with hT_def
  -- the events
  let A : Set (Fin (m d) → Fin d → ℝ) := {θ | QFBound (angularProxy θ) ν ∧
    (angularProxy θ).trace ≤ T ∧ QFBound (angularDiagLift θ (fun _ => 1)) 300}
  let S : Set ((Fin (m d) → Fin d → ℝ) × (Fin (m d) → ℝ)) := {p | (∀ c, |p.2 c - 1| ≤ 1 / 2) ∧
    ¬QFBound (angularDiagLift p.1 (fun c => 1 - (p.2 c)⁻¹)) t}
  let Gt : Set (Fin (m d) → Fin d → ℝ) :=
    {v | ∃ c, (d : ℝ) ^ (-15 / 32 : ℝ) < |v c ⬝ᵥ v c - 1|}
  let W : Set (Fin (m d) → Fin d → ℝ) := {v | SeedWindowGood (γ d) v ∧
    OffdiagWindowGood (γ d) v ∧ (∀ c, |v c ⬝ᵥ v c - 1| ≤ 1 / 2) ∧
    ¬QFBound (diagResidualAverage v) ((d : ℝ) ^ (9 / 10 : ℝ))}
  let E : Set (Fin (m d) → Fin d → ℝ) := {v | unitRows v ∈ A ∧ (unitRows v, sqNorms v) ∈ S}
  have hA : MeasurableSet A := by
    have h1 := measurableSet_qfBound (fun θ : Fin (m d) → Fin d → ℝ => angularProxy θ)
      (fun i j => measurable_angularProxy_entry i j) ν
    have h2 : MeasurableSet {θ : Fin (m d) → Fin d → ℝ | (angularProxy θ).trace ≤ T} :=
      measurableSet_le (Finset.measurable_sum _
        (fun i _ => measurable_angularProxy_entry i i)) measurable_const
    have h3 := measurableSet_qfBound (fun θ : Fin (m d) → Fin d → ℝ =>
      angularDiagLift θ (fun _ => 1)) (fun i j => measurable_angularDiagLift_fixed_entry _ i j) 300
    exact h1.inter (h2.inter h3)
  have hS : MeasurableSet S := by
    have h1 : MeasurableSet {p : (Fin (m d) → Fin d → ℝ) × (Fin (m d) → ℝ) |
        ∀ c, |p.2 c - 1| ≤ 1 / 2} := by
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun c =>
        measurableSet_le (((measurable_pi_apply c).comp measurable_snd).sub
          measurable_const).abs measurable_const
    have h2 := (measurableSet_qfBound (fun p : (Fin (m d) → Fin d → ℝ) × (Fin (m d) → ℝ) =>
      angularDiagLift p.1 (fun c => 1 - (p.2 c)⁻¹))
      (fun i j => measurable_angularDiagLift_entry i j) t).compl
    exact h1.inter h2
  -- off the gate and the averaged residual, a large step-04 matrix lands in `E`
  have hsub : {v : Fin (m d) → Fin d → ℝ | SeedWindowGood (γ d) v ∧ OffdiagWindowGood (γ d) v ∧
      ¬QFBound (offdiagInverseProjection v (calRTraceFreeDiagonal v)) (1 * t)} ⊆ Gt ∪ W ∪ E := by
    rintro v ⟨hg, hoff, hbad⟩
    by_cases hGv : v ∈ Gt
    · exact Or.inl (Or.inl hGv)
    have hη : ∀ c, |v c ⬝ᵥ v c - 1| ≤ 1 / 2 := by
      intro c
      by_contra hlt
      exact hGv ⟨c, lt_of_le_of_lt hhalf (not_le.mp hlt)⟩
    by_cases hWv : QFBound (diagResidualAverage v) ((d : ℝ) ^ (9 / 10 : ℝ))
    · right
      have hvz : ∀ c, v c ⬝ᵥ v c ≠ 0 := by
        intro c hc
        have := hη c
        rw [hc, zero_sub, abs_neg, abs_one] at this
        norm_num at this
      have hpolar := tracefree_lift_eq_angular v hvz
      refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
      · exact hproxy hd2' v hwindow.1 hwindow.2 hsl hsu hg.1 hoff hη
          (Real.rpow_nonneg hdpos.le _) hWv
      · exact htrace hd1 v hwindow.1 hwindow.2 hsl hsu hg.1 hoff hη
      · exact angularDiagLift_one_qfBound hd1 v hwindow.1 hwindow.2 hsl hsu hg.1 hoff hη
      · exact hη
      · intro hq
        apply hbad
        rw [one_mul, hpolar]
        exact hq
    · exact Or.inl (Or.inr ⟨hg, hoff, hη, hWv⟩)
  have hGμ : gaussianSample d (m d) Gt ≤ (1 / 64 : ℝ≥0∞) * smallFailure d := hgate (m d) hsN
  have hEμ : gaussianSample d (m d) E ≤ ENNReal.ofReal ((d : ℝ) ^ (-2 : ℝ) / 256) := by
    refine measure_le_of_indepFun_section measurable_unitRows measurable_sqNorms
      (indepFun_unitRows_sqNorms hd1) hA hS ?_
    intro θ hθ
    obtain ⟨hθV, hθT, hθ1⟩ := hθ
    rw [←neg_div] at hnumd
    have hsec := htail hd8 θ hν hθV hθT hθ1 ht hsmalld 40 (by norm_num)
    refine le_trans (le_of_eq ?_) (hsec.trans (ENNReal.ofReal_le_ofReal hnumd))
    rfl
  have hfail : (1 / 64 : ℝ≥0∞) * smallFailure d + (1 / 256 : ℝ≥0∞) * smallFailure d +
      ENNReal.ofReal ((d : ℝ) ^ (-2 : ℝ) / 256) ≤ (1 / 32 : ℝ≥0∞) * smallFailure d := by
    have h64 : (1 / 64 : ℝ≥0∞) = ENNReal.ofReal (1 / 64 : ℝ) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num
    have h256 : (1 / 256 : ℝ≥0∞) = ENNReal.ofReal (1 / 256 : ℝ) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num
    have h32 : (1 / 32 : ℝ≥0∞) = ENNReal.ofReal (1 / 32 : ℝ) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num
    unfold smallFailure
    rw [h64, h256, h32, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hpos : 0 ≤ (d : ℝ) ^ (-2 : ℝ) := Real.rpow_nonneg hdpos.le _
    linarith [hpos]
  calc gaussianSample d (m d) {v | SeedWindowGood (γ d) v ∧ OffdiagWindowGood (γ d) v ∧
        ¬QFBound (offdiagInverseProjection v (calRTraceFreeDiagonal v)) (1 * t)}
      ≤ gaussianSample d (m d) (Gt ∪ W ∪ E) := measure_mono hsub
    _ ≤ gaussianSample d (m d) Gt + gaussianSample d (m d) W + gaussianSample d (m d) E :=
        (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ (1 / 64 : ℝ≥0∞) * smallFailure d + (1 / 256 : ℝ≥0∞) * smallFailure d +
        ENNReal.ofReal ((d : ℝ) ^ (-2 : ℝ) / 256) := add_le_add (add_le_add hGμ hWμ) hEμ
    _ ≤ (1 / 32 : ℝ≥0∞) * smallFailure d := hfail

/-- The original seed comparison uses a weaker radius. -/
theorem seed_tracefree_lift_bound (h : AdmissibleFamily ε a m γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop,
      gaussianSample d (m d) {v | SeedWindowGood (γ d) v ∧ OffdiagWindowGood (γ d) v ∧
        ¬QFBound (offdiagInverseProjection v (calRTraceFreeDiagonal v))
          (C * (d : ℝ) ^ (-1 / 180 : ℝ))} ≤ (1 / 32 : ℝ≥0∞) * smallFailure d := by
  obtain ⟨C, hC, hf⟩ := seed_tracefree_lift_bound_polynomial h
  refine ⟨C, hC, ?_⟩
  filter_upwards [hf, eventually_ge_atTop (1 : ℕ)] with d hp hd
  refine (measure_mono ?_).trans hp
  rintro v ⟨hs, ho, hbad⟩
  refine ⟨hs, ho, fun hb => hbad (hb.mono ?_)⟩
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd : (1:ℝ) ≤ d) (by norm_num)) hC.le

end EllipsoidFitting.Graph.RemainingScaffold
