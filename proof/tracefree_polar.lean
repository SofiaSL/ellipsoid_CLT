import proof.seed.identity_lift
import proof.ridge.diagonal_target

/-!
# The trace-free seed lift in polar coordinates

Write `v_a = r_a θ_a` with `|θ_a| = 1` and `ε_a = 1 - 1/r_a²` (`radialDeviation`). The Gram
matrix factors as `M(v) = D M(θ) D` with `D = diag(r_a²)`, and `η = D ε`. So the identity
perturbation is `calR v = liftMap θ (M(θ)⁻¹ ε)`, linear in `ε` with purely angular coefficients.
The off-diagonal inverse projection is unchanged when the rows are rescaled. The step-04 matrix
is therefore `Φ_θ(ε)` (`tracefree_lift_eq_angular`), where

  `Φ_θ(e) = offdiagInverseProjection θ (diag (tfDiag (liftMap θ (M(θ)⁻¹ e))))`

(`angularDiagLift`). Its variance proxy `V_θ = Σ_a Φ_θ(e_a)²` (`angularProxy`) is bounded on the
windows by the permutation average `𝒲(v)` of the squared full-Gram residuals of the two-valued
pattern (`diagResidualAverage`).

The comparison runs through the trace-free Gram. For trace-free `x`, with `Y = projPerp v 1`, the
matrix `Ξ(x) = projPerp v (diag x) - (⟨x, tfDiag Y⟩ / Tr Y) • Y` is orthogonal to the trace-free
lifted span and satisfies `offdiagInverseProjection v (diag (tfDiag Ξ(x))) = -offdiag Ξ(x)`. The
map `x ↦ tfDiag Ξ(x)` is invertible on trace-free vectors, with inverse bounded on the windows.
-/

open Matrix MeasureTheory Filter Topology ProbabilityTheory
open scoped BigOperators Classical Matrix.Norms.L2Operator ENNReal

namespace EllipsoidFitting.Graph.RemainingScaffold
open OriginalEstimatesProof Quantitative CompressedLiftGram GramRankOne MPInverse
open ProductVariance ProjectedIdentityRotation

/-! ## Objects -/

/-- The trace-free diagonal of a matrix, as a vector. -/
noncomputable def tfDiag {d : ℕ} (X : Mat d) : Fin d → ℝ := fun i => X i i - X.trace / d

/-- The angular trace-free lift `Φ_θ(e)`. -/
noncomputable def angularDiagLift {d s : ℕ} (θ : Fin s → Fin d → ℝ) (e : Fin s → ℝ) : Mat d :=
  offdiagInverseProjection θ (Matrix.diagonal (tfDiag (liftMap θ ((gramMatrix θ)⁻¹ *ᵥ e))))

/-- The angular variance proxy `V_θ = Σ_a Φ_θ(e_a)²`. -/
noncomputable def angularProxy {d s : ℕ} (θ : Fin s → Fin d → ℝ) : Mat d :=
  ∑ a, angularDiagLift θ (Pi.single a 1) ^ 2

/-- The permutation average `𝒲(v)` of the squared full-Gram residuals of the permuted two-valued
pattern, scaled by `d - 1`. It equals `Σ_k projPerp v (diag f_k)²` for any orthonormal basis
`(f_k)` of the trace-free vectors. -/
noncomputable def diagResidualAverage {d s : ℕ} (v : Fin s → Fin d → ℝ) : Mat d :=
  (((d : ℝ) - 1) / (Nat.factorial d)) • ∑ π : Equiv.Perm (Fin d),
    projPerp v (Matrix.diagonal (twoValuedPattern d ∘ π)) ^ 2

/-! ## Exact identities -/

private theorem u9_tfDiag_add {d : ℕ} (X Y : Mat d) : tfDiag (X + Y) = tfDiag X + tfDiag Y := by
  funext i
  simp only [tfDiag, Matrix.add_apply, Matrix.trace_add, Pi.add_apply]
  ring

private theorem u9_tfDiag_smul {d : ℕ} (c : ℝ) (X : Mat d) : tfDiag (c • X) = c • tfDiag X := by
  funext i
  simp only [tfDiag, Matrix.smul_apply, Matrix.trace_smul, Pi.smul_apply, smul_eq_mul]
  ring

private theorem u9_diagonal_add {d : ℕ} (x y : Fin d → ℝ) :
    Matrix.diagonal (x + y) = Matrix.diagonal x + Matrix.diagonal y :=
  (Matrix.diagonal_add x y).symm

private theorem u9_angularDiagLift_add {d s : ℕ} (θ : Fin s → Fin d → ℝ) (e e' : Fin s → ℝ) :
    angularDiagLift θ (e + e') = angularDiagLift θ e + angularDiagLift θ e' := by
  simp only [angularDiagLift, Matrix.mulVec_add, map_add, u9_tfDiag_add, u9_diagonal_add]

private theorem u9_angularDiagLift_smul {d s : ℕ} (θ : Fin s → Fin d → ℝ) (c : ℝ)
    (e : Fin s → ℝ) : angularDiagLift θ (c • e) = c • angularDiagLift θ e := by
  simp only [angularDiagLift, Matrix.mulVec_smul, map_smul, u9_tfDiag_smul, Matrix.diagonal_smul]

theorem angularDiagLift_eq_sum {d s : ℕ} (θ : Fin s → Fin d → ℝ) (e : Fin s → ℝ) :
    angularDiagLift θ e = ∑ a, e a • angularDiagLift θ (Pi.single a 1) := by
  let L : (Fin s → ℝ) →ₗ[ℝ] Mat d :=
    { toFun := angularDiagLift θ
      map_add' := u9_angularDiagLift_add θ
      map_smul' := u9_angularDiagLift_smul θ }
  have he : e = ∑ a, e a • (Pi.single a 1 : Fin s → ℝ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  calc angularDiagLift θ e = L e := rfl
    _ = L (∑ a, e a • (Pi.single a 1 : Fin s → ℝ)) := by rw [← he]
    _ = ∑ a, e a • L (Pi.single a 1) := by rw [map_sum]; simp only [map_smul]
    _ = ∑ a, e a • angularDiagLift θ (Pi.single a 1) := rfl

theorem angularDiagLift_isSymm {d s : ℕ} (θ : Fin s → Fin d → ℝ) (e : Fin s → ℝ) :
    (angularDiagLift θ e).IsSymm := by
  unfold angularDiagLift offdiagInverseProjection
  rw [LinearMap.comp_apply]
  exact offdiagLift_isSymm θ _

private theorem u10_dot_self_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ x ⬝ᵥ x := by
  simpa using dotProduct_star_self_nonneg x

private theorem u10_sqrt_inv_mul_self {r : ℝ} (h0 : 0 ≤ r) :
    (Real.sqrt r)⁻¹ * (Real.sqrt r)⁻¹ = r⁻¹ := by
  rw [← mul_inv, Real.mul_self_sqrt h0]

private theorem u10_vecMulVec_unitRows {d s : ℕ} (v : Fin s → Fin d → ℝ) (a : Fin s) :
    vecMulVec (unitRows v a) (unitRows v a) = (v a ⬝ᵥ v a)⁻¹ • vecMulVec (v a) (v a) := by
  have hsq := u10_sqrt_inv_mul_self (u10_dot_self_nonneg (v a))
  ext i j
  simp only [unitRows, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]
  rw [← hsq]
  ring

/-- Rescaling the rows rescales the lift coefficients: `𝓛*_v(w) = 𝓛*_θ(D w)`. -/
private theorem u10_liftMap_eq {d s : ℕ} (v : Fin s → Fin d → ℝ) (hv : ∀ a, v a ⬝ᵥ v a ≠ 0)
    (w : Fin s → ℝ) :
    liftMap v w = liftMap (unitRows v) (Matrix.diagonal (fun a => v a ⬝ᵥ v a) *ᵥ w) := by
  simp only [liftMap_apply, Matrix.mulVec_diagonal, u10_vecMulVec_unitRows, smul_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_comm (v a ⬝ᵥ v a) (w a), mul_assoc, mul_inv_cancel₀ (hv a), mul_one]

private theorem u10_offdiagLift_eq {d s : ℕ} (v : Fin s → Fin d → ℝ) (hv : ∀ a, v a ⬝ᵥ v a ≠ 0)
    (w : Fin s → ℝ) :
    offdiagLift v w = offdiagLift (unitRows v) (Matrix.diagonal (fun a => v a ⬝ᵥ v a) *ᵥ w) := by
  rw [offdiagLift_apply, offdiagLift_apply, u10_liftMap_eq v hv w]

/-- The Gram matrix factors as `M(v) = D M(θ) D`. -/
theorem gramMatrix_eq_radial_mul_angular {d s : ℕ} (v : Fin s → Fin d → ℝ)
    (hv : ∀ a, v a ⬝ᵥ v a ≠ 0) :
    gramMatrix v = Matrix.diagonal (fun a => v a ⬝ᵥ v a) * gramMatrix (unitRows v) *
      Matrix.diagonal (fun a => v a ⬝ᵥ v a) := by
  ext a b
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, gramMatrix_apply]
  have hθ : unitRows v a ⬝ᵥ unitRows v b =
      (Real.sqrt (v a ⬝ᵥ v a))⁻¹ * (Real.sqrt (v b ⬝ᵥ v b))⁻¹ * (v a ⬝ᵥ v b) := by
    simp only [unitRows, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  rw [hθ, mul_pow, mul_pow, inv_pow, inv_pow, Real.sq_sqrt (u10_dot_self_nonneg (v a)),
    Real.sq_sqrt (u10_dot_self_nonneg (v b))]
  have ha := hv a
  have hb := hv b
  field_simp

private theorem u10_offdiagFeature_unitRows {d s : ℕ} (v : Fin s → Fin d → ℝ) (a : Fin s) :
    offdiagFeature (unitRows v) a = (v a ⬝ᵥ v a)⁻¹ • offdiagFeature v a := by
  rw [offdiagFeature, offdiagFeature, u10_vecMulVec_unitRows, map_smul]

private theorem u10_frobInner_smul_smul {d : ℕ} (c c' : ℝ) (A B : Mat d) :
    frobInner (c • A) (c' • B) = c * c' * frobInner A B := by
  rw [frobInner_smul_left, frobInner_comm, frobInner_smul_left, frobInner_comm B A]
  ring

/-- The off-diagonal Gram matrix factors as `G(v) = D G(θ) D`. -/
private theorem u10_offdiagGram_eq {d s : ℕ} (v : Fin s → Fin d → ℝ)
    (hv : ∀ a, v a ⬝ᵥ v a ≠ 0) :
    offdiagGram v = Matrix.diagonal (fun a => v a ⬝ᵥ v a) * offdiagGram (unitRows v) *
      Matrix.diagonal (fun a => v a ⬝ᵥ v a) := by
  ext a b
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, offdiagGram, Matrix.of_apply,
    u10_offdiagFeature_unitRows, u10_frobInner_smul_smul]
  have ha := hv a
  have hb := hv b
  field_simp

/-- The constraint map rescales as `𝓛_v(H) = D 𝓛_θ(H)`. -/
private theorem u10_constraintMap_eq {d s : ℕ} (v : Fin s → Fin d → ℝ)
    (hv : ∀ a, v a ⬝ᵥ v a ≠ 0) (H : Mat d) :
    constraintMap v H =
      Matrix.diagonal (fun a => v a ⬝ᵥ v a) *ᵥ constraintMap (unitRows v) H := by
  funext a
  have hsq := u10_sqrt_inv_mul_self (u10_dot_self_nonneg (v a))
  simp only [Matrix.mulVec_diagonal, constraintMap_apply, unitRows, Matrix.mulVec_smul,
    dotProduct_smul, smul_dotProduct, smul_eq_mul]
  rw [← mul_assoc (Real.sqrt (v a ⬝ᵥ v a))⁻¹, hsq, ← mul_assoc, mul_inv_cancel₀ (hv a), one_mul]

/-- The deviation is `η = D ε`. -/
private theorem u10_eta_eq {d s : ℕ} (v : Fin s → Fin d → ℝ) (hv : ∀ a, v a ⬝ᵥ v a ≠ 0) :
    eta v = Matrix.diagonal (fun a => v a ⬝ᵥ v a) *ᵥ radialDeviation v := by
  funext a
  simp only [eta, Pi.sub_apply, Pi.one_apply, constraintMap_apply, one_mulVec,
    Matrix.mulVec_diagonal, radialDeviation]
  rw [mul_sub, mul_one, mul_inv_cancel₀ (hv a)]

/-- `D (D A D)⁻¹ D x = A⁻¹ x` for an invertible diagonal `D`. -/
private theorem u10_conj_inv_mulVec {s : ℕ} (r : Fin s → ℝ) (hr : ∀ a, r a ≠ 0) (A : Mat s)
    (x : Fin s → ℝ) :
    Matrix.diagonal r *ᵥ ((Matrix.diagonal r * A * Matrix.diagonal r)⁻¹ *ᵥ
      (Matrix.diagonal r *ᵥ x)) = A⁻¹ *ᵥ x := by
  have hD : IsUnit (Matrix.diagonal r).det := by
    rw [Matrix.det_diagonal]
    exact IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun a _ => hr a)
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv_cancel_left _ _ hD, Matrix.nonsing_inv_mul_cancel_right _ _ hD]

/-- The identity perturbation in polar coordinates: `calR v = 𝓛*_θ (M(θ)⁻¹ ε)`. -/
theorem calR_eq_angular_lift {d s : ℕ} (v : Fin s → Fin d → ℝ) (hv : ∀ a, v a ⬝ᵥ v a ≠ 0) :
    calR v = liftMap (unitRows v) ((gramMatrix (unitRows v))⁻¹ *ᵥ radialDeviation v) := by
  rw [calR, u10_liftMap_eq v hv, gramMatrix_eq_radial_mul_angular v hv, u10_eta_eq v hv,
    u10_conj_inv_mulVec (fun a => v a ⬝ᵥ v a) hv]

/-- The off-diagonal inverse projection is invariant under rescaling the rows. -/
private theorem u10_offdiagInverseProjection_eq {d s : ℕ} (v : Fin s → Fin d → ℝ)
    (hv : ∀ a, v a ⬝ᵥ v a ≠ 0) (H : Mat d) :
    offdiagInverseProjection v H = offdiagInverseProjection (unitRows v) H := by
  change offdiagLift v ((offdiagGram v)⁻¹ *ᵥ constraintMap v H) =
    offdiagLift (unitRows v) ((offdiagGram (unitRows v))⁻¹ *ᵥ constraintMap (unitRows v) H)
  rw [u10_offdiagLift_eq v hv, u10_offdiagGram_eq v hv, u10_constraintMap_eq v hv H,
    u10_conj_inv_mulVec (fun a => v a ⬝ᵥ v a) hv]

private theorem u10_calRTraceFreeDiagonal_eq {d s : ℕ} (v : Fin s → Fin d → ℝ) :
    calRTraceFreeDiagonal v = Matrix.diagonal (tfDiag (calR v)) := by
  ext a b
  rw [calRTraceFreeDiagonal, Matrix.sub_apply, diagonalPart_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.diagonal_apply, tfDiag]
  by_cases h : a = b
  · subst h
    simp
  · simp [h]

/-- **Polar form of the step-04 matrix.** -/
theorem tracefree_lift_eq_angular {d s : ℕ} (v : Fin s → Fin d → ℝ)
    (hv : ∀ a, v a ⬝ᵥ v a ≠ 0) :
    offdiagInverseProjection v (calRTraceFreeDiagonal v) =
      angularDiagLift (unitRows v) (radialDeviation v) := by
  rw [u10_calRTraceFreeDiagonal_eq, u10_offdiagInverseProjection_eq v hv, calR_eq_angular_lift v hv]
  rfl

/-- Relabeling the inputs by a permutation does not change a permutation sum. -/
private theorem u9_sum_perm_invariant {d : ℕ} (f : Fin d → ℝ) (σ : Equiv.Perm (Fin d))
    (i j : Fin d) :
    ∑ π : Equiv.Perm (Fin d), f (π (σ i)) * f (π (σ j)) =
      ∑ π : Equiv.Perm (Fin d), f (π i) * f (π j) := by
  have h := Equiv.sum_comp (Equiv.mulRight σ)
    (fun π : Equiv.Perm (Fin d) => f (π i) * f (π j))
  simpa only [Equiv.coe_mulRight, Equiv.Perm.mul_apply] using h

private theorem u9_sum_perm_diag {d : ℕ} (f : Fin d → ℝ) (i : Fin d) :
    (d : ℝ) * ∑ π : Equiv.Perm (Fin d), f (π i) * f (π i) =
      (Nat.factorial d : ℝ) * ∑ k, f k * f k := by
  have hconst : ∀ i' : Fin d, ∑ π : Equiv.Perm (Fin d), f (π i') * f (π i') =
      ∑ π : Equiv.Perm (Fin d), f (π i) * f (π i) := by
    intro i'
    have h := u9_sum_perm_invariant f (Equiv.swap i i') i i
    rwa [Equiv.swap_apply_left] at h
  calc (d : ℝ) * ∑ π : Equiv.Perm (Fin d), f (π i) * f (π i)
      = ∑ i' : Fin d, ∑ π : Equiv.Perm (Fin d), f (π i') * f (π i') := by
        rw [Finset.sum_congr rfl (fun i' _ => hconst i'), Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
    _ = ∑ π : Equiv.Perm (Fin d), ∑ i', f (π i') * f (π i') := Finset.sum_comm
    _ = ∑ _π : Equiv.Perm (Fin d), ∑ k, f k * f k :=
        Finset.sum_congr rfl (fun π _ => Equiv.sum_comp π (fun k => f k * f k))
    _ = (Nat.factorial d : ℝ) * ∑ k, f k * f k := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
          nsmul_eq_mul]

private theorem u9_sum_perm_row {d : ℕ} (f : Fin d → ℝ) (hf : ∑ k, f k = 0) (i : Fin d) :
    ∑ j, ∑ π : Equiv.Perm (Fin d), f (π i) * f (π j) = 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero (fun π _ => ?_)
  rw [← Finset.mul_sum, Equiv.sum_comp π f, hf, mul_zero]

/-- The permutation average of `f(π i) f(π j)` for a trace-free unit vector `f`. -/
private theorem u9_sum_perm_mul {d : ℕ} (hd : 2 ≤ d) (f : Fin d → ℝ) (hsum : ∑ k, f k = 0)
    (hsq : ∑ k, f k * f k = 1) (i j : Fin d) :
    ∑ π : Equiv.Perm (Fin d), f (π i) * f (π j) =
      (Nat.factorial d : ℝ) / ((d : ℝ) - 1) * ((if i = j then 1 else 0) - 1 / (d : ℝ)) := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
  have hS : ∑ π : Equiv.Perm (Fin d), f (π i) * f (π i) = (Nat.factorial d : ℝ) / d := by
    have h := u9_sum_perm_diag f i
    rw [hsq, mul_one] at h
    rw [eq_div_iff hd0]
    linarith
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    rw [hS]
    field_simp
  · simp only [hij, ite_false]
    have hrow := u9_sum_perm_row f hsum i
    have hoff : ∀ j' ∈ Finset.univ.erase i,
        ∑ π : Equiv.Perm (Fin d), f (π i) * f (π j') =
          ∑ π : Equiv.Perm (Fin d), f (π i) * f (π j) := by
      intro j' hj'
      have hj'i : j' ≠ i := Finset.ne_of_mem_erase hj'
      have h := u9_sum_perm_invariant f (Equiv.swap j j') i j
      rw [Equiv.swap_apply_of_ne_of_ne hij (Ne.symm hj'i), Equiv.swap_apply_left] at h
      exact h
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Finset.sum_congr rfl hoff,
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hS] at hrow
    have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hcast] at hrow
    have hX : ∑ π : Equiv.Perm (Fin d), f (π i) * f (π j) =
        -((Nat.factorial d : ℝ) / d) / ((d : ℝ) - 1) := by
      rw [eq_div_iff hd1]
      linear_combination hrow
    rw [hX]
    ring

/-- The outer products of the permuted pattern average to the projection onto trace-free
vectors. -/
theorem sum_perm_pattern_mul {d : ℕ} (hd : 2 ≤ d) (i j : Fin d) :
    ∑ π : Equiv.Perm (Fin d), twoValuedPattern d (π i) * twoValuedPattern d (π j) =
      (Nat.factorial d : ℝ) / ((d : ℝ) - 1) * ((if i = j then 1 else 0) - 1 / (d : ℝ)) :=
  u9_sum_perm_mul hd (twoValuedPattern d) (twoValuedPattern_sum hd)
    (twoValuedPattern_dotProduct hd) i j

/-- A Loewner lower bound `c > 0` turns `A w = p` into `c² |w|² ≤ |p|²`. -/
private theorem u11_sq_le_of_loewnerLB {n : ℕ} {A : Mat n} {c : ℝ} (hA : LoewnerLB A c)
    (hc : 0 < c) {w p : Fin n → ℝ} (hw : A *ᵥ w = p) : c ^ 2 * (w ⬝ᵥ w) ≤ p ⬝ᵥ p := by
  have h1 := hA.2 w
  rw [hw] at h1
  have hcs := t10_cs w p
  have hw0 := u10_dot_self_nonneg w
  have hp0 := u10_dot_self_nonneg p
  rcases hw0.lt_or_eq with hpos | hzero
  · have h2 : 0 ≤ c * (w ⬝ᵥ w) := mul_nonneg hc.le hw0
    have h3 : (c * (w ⬝ᵥ w)) ^ 2 ≤ (w ⬝ᵥ p) ^ 2 := pow_le_pow_left₀ h2 h1 2
    have h4 : (w ⬝ᵥ w) * (c ^ 2 * (w ⬝ᵥ w)) ≤ (w ⬝ᵥ w) * (p ⬝ᵥ p) := by nlinarith
    exact le_of_mul_le_mul_left h4 hpos
  · rw [← hzero, mul_zero]
    exact hp0

/-- On both windows, `|Pᵀ x|² ≤ 2R |x|²` for a factorization `P Pᵀ` of the diagonal feature
Gram. -/
private theorem u11_PT_sq_le {d s : ℕ} (hd : d ≠ 0) (v : Fin s → Fin d → ℝ) {z : ℝ}
    (hT : QFBound (traceFreeGram v - (1 + z) • (1 : Mat s)) (2 * Real.sqrt z * (1001 / 1000 : ℝ)))
    (hG : QFBound (offdiagGram v - (1 + z) • (1 : Mat s)) (2 * Real.sqrt z * (1001 / 1000 : ℝ)))
    {P : Matrix (Fin s) (Fin d) ℝ} (hDg : traceFreeDiagonalFeatureGram v = P * Pᵀ)
    (x : Fin s → ℝ) :
    (Pᵀ *ᵥ x) ⬝ᵥ (Pᵀ *ᵥ x) ≤ 2 * (2 * Real.sqrt z * (1001 / 1000 : ℝ)) * (x ⬝ᵥ x) := by
  have hT1 := (t10_window_qf hT x).2
  have hG1 := (t10_window_qf hG x).1
  have hsplit : x ⬝ᵥ (traceFreeGram v *ᵥ x) =
      x ⬝ᵥ (offdiagGram v *ᵥ x) + (Pᵀ *ᵥ x) ⬝ᵥ (Pᵀ *ᵥ x) := by
    rw [traceFreeGram_eq_offdiag_add_diagonal hd, Matrix.add_mulVec, dotProduct_add, hDg,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x P (Pᵀ *ᵥ x),
      ← Matrix.mulVec_transpose]
  linarith

/-- On both windows, `|P y|² ≤ 2R |y|²`. -/
private theorem u11_P_sq_le {d s : ℕ} (hd : d ≠ 0) (v : Fin s → Fin d → ℝ) {z : ℝ}
    (hT : QFBound (traceFreeGram v - (1 + z) • (1 : Mat s)) (2 * Real.sqrt z * (1001 / 1000 : ℝ)))
    (hG : QFBound (offdiagGram v - (1 + z) • (1 : Mat s)) (2 * Real.sqrt z * (1001 / 1000 : ℝ)))
    {P : Matrix (Fin s) (Fin d) ℝ} (hDg : traceFreeDiagonalFeatureGram v = P * Pᵀ)
    (y : Fin d → ℝ) :
    (P *ᵥ y) ⬝ᵥ (P *ᵥ y) ≤ 2 * (2 * Real.sqrt z * (1001 / 1000 : ℝ)) * (y ⬝ᵥ y) := by
  have hy0 := u10_dot_self_nonneg y
  have he : (P *ᵥ y) ⬝ᵥ (P *ᵥ y) = (Pᵀ *ᵥ (P *ᵥ y)) ⬝ᵥ y := by
    rw [Matrix.dotProduct_mulVec (P *ᵥ y) P y, ← Matrix.mulVec_transpose]
  have hcs := t10_cs (Pᵀ *ᵥ (P *ᵥ y)) y
  rw [← he] at hcs
  have hq := u11_PT_sq_le hd v hT hG hDg (P *ᵥ y)
  have hw0 := u10_dot_self_nonneg (P *ᵥ y)
  rcases hw0.lt_or_eq with hpos | hzero
  · have h1 : ((P *ᵥ y) ⬝ᵥ (P *ᵥ y)) * ((P *ᵥ y) ⬝ᵥ (P *ᵥ y)) ≤
        ((P *ᵥ y) ⬝ᵥ (P *ᵥ y)) * (2 * (2 * Real.sqrt z * (1001 / 1000 : ℝ)) * (y ⬝ᵥ y)) := by
      nlinarith [mul_le_mul_of_nonneg_right hq hy0]
    exact le_of_mul_le_mul_left h1 hpos
  · rw [← hzero]
    exact mul_nonneg (by positivity) hy0

/-- On both windows the inverse lift of a trace-free diagonal matrix has Frobenius square at
most `400` times the squared length of the diagonal. -/
private theorem u11_odip_frob_le {d s : ℕ} (hd : d ≠ 0) (v : Fin s → Fin d → ℝ) {z : ℝ}
    (hz : 1 / 4 ≤ z) (hz1 : z ≤ 3 / 4)
    (hT : QFBound (traceFreeGram v - (1 + z) • (1 : Mat s)) (2 * Real.sqrt z * (1001 / 1000 : ℝ)))
    (hG : QFBound (offdiagGram v - (1 + z) • (1 : Mat s)) (2 * Real.sqrt z * (1001 / 1000 : ℝ)))
    (y : Fin d → ℝ) (hy : ∑ i, y i = 0) :
    frobInner (offdiagInverseProjection v (Matrix.diagonal y))
      (offdiagInverseProjection v (Matrix.diagonal y)) ≤ 400 * (y ⬝ᵥ y) := by
  have hsz : Real.sqrt z ≤ 7 / 8 := sqrt_aspect_le_seven_eighths hz1
  have hy0 := u10_dot_self_nonneg y
  have hGlb := offdiagGram_loewnerLB_of_mp_window v hz hz1 hG
  have hww := t10_diag_constraint_sq_le hd v hT hG y hy
  have hL : offdiagInverseProjection v (Matrix.diagonal y) =
      offdiagLift v ((offdiagGram v)⁻¹ *ᵥ constraintMap v (Matrix.diagonal y)) := rfl
  rw [hL]
  refine le_trans (t10_lift_frob_le v hGlb _) ?_
  have hz' : Real.sqrt z * (y ⬝ᵥ y) ≤ 7 / 8 * (y ⬝ᵥ y) := mul_le_mul_of_nonneg_right hsz hy0
  nlinarith [hww, hz', hy0]

/-! ### Helpers (u11): the trace-free diagonal -/

private theorem u11_tfDiag_sum {d : ℕ} (hd : 0 < d) (X : Mat d) : ∑ i, tfDiag X i = 0 := by
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  simp only [tfDiag]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_div_cancel₀ _ hdR]
  exact sub_self _

/-- The squared length of the trace-free diagonal is at most the squared Frobenius norm. -/
private theorem u11_tfDiag_sq_le {d : ℕ} (X : Mat d) : tfDiag X ⬝ᵥ tfDiag X ≤ frobInner X X := by
  show (fun i => X i i - X.trace / d) ⬝ᵥ (fun i => X i i - X.trace / d) ≤ frobInner X X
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

/-- The trace-free diagonal of a lift, through the trace-free diagonal coordinates. -/
private theorem u11_tfDiag_liftMap {d s : ℕ} (v : Fin s → Fin d → ℝ) (w : Fin s → ℝ)
    (i : Fin d) :
    tfDiag (liftMap v w) i = ∑ b, w b * traceFreeDiagonalCoordinate v b i := by
  simp only [tfDiag, traceFreeDiagonalCoordinate, liftMap_apply, Matrix.sum_apply,
    Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, Matrix.trace_sum, Matrix.trace_smul,
    Matrix.trace_vecMulVec]
  rw [Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

/-! ### Helpers (u11): radial invariance -/

/-- The lifted inverse Gram of the unit rows, through the original rows. -/
private theorem u11_lift_unit {d s : ℕ} (v : Fin s → Fin d → ℝ) (hv : ∀ a, v a ⬝ᵥ v a ≠ 0)
    (e : Fin s → ℝ) :
    liftMap (unitRows v) ((gramMatrix (unitRows v))⁻¹ *ᵥ e) =
      liftMap v ((gramMatrix v)⁻¹ *ᵥ fun a => (v a ⬝ᵥ v a) * e a) := by
  have he : (fun a => (v a ⬝ᵥ v a) * e a) = Matrix.diagonal (fun a => v a ⬝ᵥ v a) *ᵥ e := by
    funext a
    exact (Matrix.mulVec_diagonal (fun a => v a ⬝ᵥ v a) e a).symm
  rw [he, u10_liftMap_eq v hv, gramMatrix_eq_radial_mul_angular v hv,
    u10_conj_inv_mulVec (fun a => v a ⬝ᵥ v a) hv]

/-- On both windows and the row-norm gate, the angular lift of the constant vector is bounded:
it is the inverse lift of the trace-free diagonal of `-projPerp v 1`. -/
theorem angularDiagLift_one_qfBound {d s : ℕ} (hd : 0 < d) (v : Fin s → Fin d → ℝ) {z : ℝ}
    (hz : 1 / 4 ≤ z) (hz1 : z ≤ 3 / 4) (hs : (d : ℝ) ^ 2 / 8 ≤ s) (hs1 : (s : ℝ) ≤ (d : ℝ) ^ 2)
    (hT : QFBound (traceFreeGram v - (1 + z) • (1 : Mat s)) (2 * Real.sqrt z * (1001 / 1000 : ℝ)))
    (hG : QFBound (offdiagGram v - (1 + z) • (1 : Mat s)) (2 * Real.sqrt z * (1001 / 1000 : ℝ)))
    (hη : ∀ a, |v a ⬝ᵥ v a - 1| ≤ 1 / 2) :
    QFBound (angularDiagLift (unitRows v) (fun _ => 1)) 300 := by
  have hd0 : d ≠ 0 := hd.ne'
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd0
  have hn : ∀ a, v a ⬝ᵥ v a ≠ 0 := fun a => by
    have h := (abs_le.mp (hη a)).1
    intro h0
    rw [h0] at h
    linarith
  have hMlb := ridge_fullGram_loewnerLB_of_traceFree_window hd0 v hz hz1 hT
  have hM := isUnit_det_of_LoewnerLB hMlb (by norm_num)
  -- the angular lift of the constant vector is the full-Gram projection of the identity
  have hlift : liftMap (unitRows v) ((gramMatrix (unitRows v))⁻¹ *ᵥ fun _ => 1) =
      1 - projPerp v (1 : Mat d) := by
    rw [u11_lift_unit v hn, projPerp_apply, projS_apply, sub_sub_cancel]
    congr 2
    funext a
    simp [constraintMap_apply]
  have htf : tfDiag (1 - projPerp v (1 : Mat d)) = -tfDiag (projPerp v (1 : Mat d)) := by
    funext i
    simp only [tfDiag, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.trace_sub, Matrix.trace_one,
      Fintype.card_fin, Pi.neg_apply]
    rw [sub_div, div_self hdR]
    ring
  have hA : angularDiagLift (unitRows v) (fun _ => 1) =
      offdiagInverseProjection v (Matrix.diagonal (-tfDiag (projPerp v (1 : Mat d)))) := by
    rw [angularDiagLift, hlift, htf, ← u10_offdiagInverseProjection_eq v hn]
  rw [hA]
  have hsum : ∑ i, (-tfDiag (projPerp v (1 : Mat d))) i = 0 := by
    simp only [Pi.neg_apply, Finset.sum_neg_distrib, u11_tfDiag_sum hd, neg_zero]
  have h := offdiagInverseProjection_diagonal_qfBound v hz hz1 hT hG _ hsum
  refine h.mono ?_
  obtain ⟨-, htr⟩ := trace_projPerp_one_bounds hd v hz hz1 hs hs1 hT hη
  have hyy : (-tfDiag (projPerp v (1 : Mat d))) ⬝ᵥ (-tfDiag (projPerp v (1 : Mat d))) ≤ 128 := by
    rw [neg_dotProduct, dotProduct_neg, neg_neg]
    calc tfDiag (projPerp v (1 : Mat d)) ⬝ᵥ tfDiag (projPerp v (1 : Mat d))
        ≤ frobInner (projPerp v (1 : Mat d)) (projPerp v (1 : Mat d)) := u11_tfDiag_sq_le _
      _ = (projPerp v (1 : Mat d)).trace := t11_frob_projPerp_one v hM
      _ ≤ 128 := htr
  have hsq : Real.sqrt ((-tfDiag (projPerp v (1 : Mat d))) ⬝ᵥ
      (-tfDiag (projPerp v (1 : Mat d)))) ≤ 12 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith
  linarith

/-- On both windows and the row-norm gate, the variance proxy has trace `O(d)`. -/
theorem angularProxy_trace_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {d s : ℕ}, 0 < d → ∀ (v : Fin s → Fin d → ℝ) {z : ℝ}, 1 / 4 ≤ z → z ≤ 3 / 4 →
      (d : ℝ) ^ 2 / 8 ≤ s → (s : ℝ) ≤ (d : ℝ) ^ 2 →
      QFBound (traceFreeGram v - (1 + z) • (1 : Mat s)) (2 * Real.sqrt z * (1001 / 1000 : ℝ)) →
      QFBound (offdiagGram v - (1 + z) • (1 : Mat s)) (2 * Real.sqrt z * (1001 / 1000 : ℝ)) →
      (∀ a, |v a ⬝ᵥ v a - 1| ≤ 1 / 2) →
        (angularProxy (unitRows v)).trace ≤ C * d := by
  refine ⟨10 ^ 8, by norm_num, ?_⟩
  intro d s hd v z hz hz1 hs hs1 hT hG hη
  have hd0 : d ≠ 0 := hd.ne'
  have hsz : Real.sqrt z ≤ 7 / 8 := sqrt_aspect_le_seven_eighths hz1
  have hR4 : 2 * (2 * Real.sqrt z * (1001 / 1000 : ℝ)) ≤ 4 := by
    nlinarith [Real.sqrt_nonneg z]
  have hn : ∀ a, v a ⬝ᵥ v a ≠ 0 := fun a => by
    have h := (abs_le.mp (hη a)).1
    intro h0
    rw [h0] at h
    linarith
  have hn2 : ∀ a, (v a ⬝ᵥ v a) ^ 2 ≤ 9 / 4 := fun a => by
    have h := abs_le.mp (hη a)
    nlinarith [h.1, h.2]
  have hMlb := ridge_fullGram_loewnerLB_of_traceFree_window hd0 v hz hz1 hT
  have hM := isUnit_det_of_LoewnerLB hMlb (by norm_num)
  have hsymm : ((gramMatrix v)⁻¹).IsSymm := (gramMatrix_isSymm v).inv
  -- the columns of the trace-free diagonal coordinates have squared length at most `4`
  have hp : ∀ i : Fin d, (fun b => traceFreeDiagonalCoordinate v b i) ⬝ᵥ
      (fun b => traceFreeDiagonalCoordinate v b i) ≤ 4 := by
    intro i
    have hcol : (Matrix.of fun b a => traceFreeDiagonalCoordinate v b a) *ᵥ Pi.single i 1 =
        fun b => traceFreeDiagonalCoordinate v b i := by
      funext b
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have h := u11_P_sq_le hd0 v hT hG (t10_diagGram_eq v) (Pi.single i 1)
    rw [hcol] at h
    have h1 : (Pi.single i (1 : ℝ) : Fin d → ℝ) ⬝ᵥ Pi.single i 1 = 1 := by
      rw [dotProduct_single, Pi.single_eq_same, mul_one]
    rw [h1, mul_one] at h
    linarith
  -- the inverse full Gram has norm at most `100`
  have hinv : ∀ p : Fin s → ℝ,
      ((gramMatrix v)⁻¹ *ᵥ p) ⬝ᵥ ((gramMatrix v)⁻¹ *ᵥ p) ≤ 10 ^ 4 * (p ⬝ᵥ p) := by
    intro p
    have hMp : gramMatrix v *ᵥ ((gramMatrix v)⁻¹ *ᵥ p) = p := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM, Matrix.one_mulVec]
    have h := u11_sq_le_of_loewnerLB hMlb (by norm_num) hMp
    norm_num at h
    linarith
  -- the trace-free diagonals of the lifted basis vectors
  obtain ⟨B, hB⟩ : ∃ B : Fin s → Fin d → ℝ, B = fun a => tfDiag (liftMap v ((gramMatrix v)⁻¹ *ᵥ
      fun c => (v c ⬝ᵥ v c) * (Pi.single a (1 : ℝ) : Fin s → ℝ) c)) := ⟨_, rfl⟩
  have hAB : ∀ a, angularDiagLift (unitRows v) (Pi.single a 1) =
      offdiagInverseProjection v (Matrix.diagonal (B a)) := by
    intro a
    rw [angularDiagLift, u11_lift_unit v hn, ← u10_offdiagInverseProjection_eq v hn, hB]
  have hBsum : ∀ a, ∑ i, B a i = 0 := fun a => by
    rw [hB]
    exact u11_tfDiag_sum hd _
  have hBi : ∀ (a : Fin s) (i : Fin d),
      B a i = (v a ⬝ᵥ v a) * ((gramMatrix v)⁻¹ *ᵥ fun b => traceFreeDiagonalCoordinate v b i) a := by
    intro a i
    have hsingle : (fun c => (v c ⬝ᵥ v c) * (Pi.single a (1 : ℝ) : Fin s → ℝ) c) =
        Pi.single a (v a ⬝ᵥ v a) := by
      funext c
      by_cases h : c = a
      · subst h
        simp
      · simp [h]
    rw [hB]
    show tfDiag (liftMap v ((gramMatrix v)⁻¹ *ᵥ
      fun c => (v c ⬝ᵥ v c) * (Pi.single a (1 : ℝ) : Fin s → ℝ) c)) i = _
    rw [hsingle, u11_tfDiag_liftMap]
    have hR : ((gramMatrix v)⁻¹ *ᵥ fun b => traceFreeDiagonalCoordinate v b i) a =
        ∑ b, (gramMatrix v)⁻¹ a b * traceFreeDiagonalCoordinate v b i := rfl
    rw [hR, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hcol : ((gramMatrix v)⁻¹ *ᵥ Pi.single a (v a ⬝ᵥ v a)) b =
        (gramMatrix v)⁻¹ b a * (v a ⬝ᵥ v a) := dotProduct_single _ _ _
    rw [hcol, hsymm.apply a b]
    ring
  -- each summand of the trace
  have hterm : ∀ a, (angularDiagLift (unitRows v) (Pi.single a 1) ^ 2).trace ≤
      400 * (B a ⬝ᵥ B a) := by
    intro a
    have hsym := angularDiagLift_isSymm (unitRows v) (Pi.single a 1)
    rw [hAB a] at hsym ⊢
    have hfr : (offdiagInverseProjection v (Matrix.diagonal (B a)) ^ 2).trace =
        frobInner (offdiagInverseProjection v (Matrix.diagonal (B a)))
          (offdiagInverseProjection v (Matrix.diagonal (B a))) := by
      rw [frobInner, hsym.eq, pow_two]
    rw [hfr]
    exact u11_odip_frob_le hd0 v hz hz1 hT hG (B a) (hBsum a)
  -- the rows of the `d × s` matrix `B`
  have hrow : ∀ i : Fin d, ∑ a, B a i * B a i ≤ 90000 := by
    intro i
    have h1 : ∑ a, B a i * B a i ≤
        ∑ a, 9 / 4 * (((gramMatrix v)⁻¹ *ᵥ fun b => traceFreeDiagonalCoordinate v b i) a *
          ((gramMatrix v)⁻¹ *ᵥ fun b => traceFreeDiagonalCoordinate v b i) a) := by
      refine Finset.sum_le_sum fun a _ => ?_
      rw [hBi a i]
      have h2 := hn2 a
      have h0 := mul_self_nonneg
        (((gramMatrix v)⁻¹ *ᵥ fun b => traceFreeDiagonalCoordinate v b i) a)
      nlinarith
    rw [← Finset.mul_sum] at h1
    have h4 : ∑ a, ((gramMatrix v)⁻¹ *ᵥ fun b => traceFreeDiagonalCoordinate v b i) a *
        ((gramMatrix v)⁻¹ *ᵥ fun b => traceFreeDiagonalCoordinate v b i) a =
        ((gramMatrix v)⁻¹ *ᵥ fun b => traceFreeDiagonalCoordinate v b i) ⬝ᵥ
        ((gramMatrix v)⁻¹ *ᵥ fun b => traceFreeDiagonalCoordinate v b i) := rfl
    rw [h4] at h1
    have h2 := hinv (fun b => traceFreeDiagonalCoordinate v b i)
    have h3 := hp i
    linarith
  calc (angularProxy (unitRows v)).trace
      = ∑ a, (angularDiagLift (unitRows v) (Pi.single a 1) ^ 2).trace := by
        rw [angularProxy, Matrix.trace_sum]
    _ ≤ ∑ a, 400 * (B a ⬝ᵥ B a) := Finset.sum_le_sum fun a _ => hterm a
    _ = 400 * ∑ i, ∑ a, B a i * B a i := by
        rw [← Finset.mul_sum]
        congr 1
        simp only [dotProduct]
        exact Finset.sum_comm
    _ ≤ 400 * ∑ _i : Fin d, (90000 : ℝ) := by
        gcongr with i
        exact hrow i
    _ = 400 * 90000 * d := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ ≤ 10 ^ 8 * d := by
        have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        nlinarith

/-! ### Helpers (u12) for `angularProxy_qfBound_of_average` -/

private theorem u12_frobInner_sub_left {d : ℕ} (A B C : Mat d) :
    frobInner (A - B) C = frobInner A C - frobInner B C := by
  rw [frobInner_comm, frobInner_sub_right, frobInner_comm C A, frobInner_comm C B]

private theorem u12_frobInner_neg_neg {d : ℕ} (A : Mat d) :
    frobInner (-A) (-A) = frobInner A A := by
  rw [frobInner_eq_sum, frobInner_eq_sum]
  simp only [Matrix.neg_apply, neg_mul_neg]

private theorem u12_frobInner_diagonal_left {d : ℕ} (y : Fin d → ℝ) (X : Mat d) :
    frobInner (Matrix.diagonal y) X = ∑ i, y i * X i i := by
  rw [frobInner_eq_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · rw [Matrix.diagonal_apply_eq]
  · intro j _ hj
    rw [Matrix.diagonal_apply_ne _ (Ne.symm hj), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ i) h

private theorem u12_dot_tfDiag {d : ℕ} (y : Fin d → ℝ) (hy : ∑ i, y i = 0) (X : Mat d) :
    y ⬝ᵥ tfDiag X = frobInner (Matrix.diagonal y) X := by
  rw [u12_frobInner_diagonal_left]
  simp only [dotProduct, tfDiag, mul_sub, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, hy, zero_mul, sub_zero]

private theorem u12_tfDiag_sub {d : ℕ} (X Y : Mat d) : tfDiag (X - Y) = tfDiag X - tfDiag Y := by
  ext i
  simp only [tfDiag, Matrix.sub_apply, Matrix.trace_sub, Pi.sub_apply]
  ring

private theorem u12_tfDiag_one {d : ℕ} (hd : d ≠ 0) : tfDiag (1 : Mat d) = 0 := by
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  ext i
  simp only [tfDiag, Matrix.one_apply_eq, Matrix.trace_one, Fintype.card_fin, Pi.zero_apply]
  field_simp
  ring

private theorem u12_tfDiag_diagonal {d : ℕ} (x : Fin d → ℝ) (hx : ∑ i, x i = 0) :
    tfDiag (Matrix.diagonal x) = x := by
  ext i
  simp only [tfDiag, Matrix.diagonal_apply_eq, Matrix.trace_diagonal, hx, zero_div, sub_zero]

private theorem u12_center_sum {d : ℕ} (hd : d ≠ 0) (u : Fin d → ℝ) :
    ∑ i, (u i - (∑ j, u j) / d) = 0 := by
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp
  ring

private theorem u12_center_dot {d : ℕ} (u y : Fin d → ℝ) (hy : ∑ i, y i = 0) :
    y ⬝ᵥ (fun i => u i - (∑ j, u j) / d) = y ⬝ᵥ u := by
  simp only [dotProduct, mul_sub, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, hy, zero_mul, sub_zero]

private theorem u12_center_sq {d : ℕ} (hd : d ≠ 0) (u : Fin d → ℝ) :
    (fun i => u i - (∑ j, u j) / d) ⬝ᵥ (fun i => u i - (∑ j, u j) / d) =
      u ⬝ᵥ u - (∑ i, u i) ^ 2 / d := by
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have h : ∀ i, (u i - (∑ j, u j) / d) * (u i - (∑ j, u j) / d) =
      u i * u i - 2 * ((∑ j, u j) / d) * u i + ((∑ j, u j) / d) ^ 2 := fun i => by ring
  simp only [dotProduct, h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

private theorem u12_center_sq_le {d : ℕ} (hd : d ≠ 0) (u : Fin d → ℝ) :
    (fun i => u i - (∑ j, u j) / d) ⬝ᵥ (fun i => u i - (∑ j, u j) / d) ≤ u ⬝ᵥ u := by
  rw [u12_center_sq hd u]
  have hdR : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
  have := div_nonneg (sq_nonneg (∑ i, u i)) hdR.le
  linarith

private theorem u12_dot_add_le {n : ℕ} (a b : Fin n → ℝ) :
    (a + b) ⬝ᵥ (a + b) ≤ 2 * (a ⬝ᵥ a) + 2 * (b ⬝ᵥ b) := by
  simp only [dotProduct, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  nlinarith [sq_nonneg (a i - b i)]

private theorem u12_dot_add3_le {n : ℕ} (p q r : Fin n → ℝ) :
    (p + q + r) ⬝ᵥ (p + q + r) ≤ 3 * (p ⬝ᵥ p) + 3 * (q ⬝ᵥ q) + 3 * (r ⬝ᵥ r) := by
  simp only [dotProduct, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  nlinarith [sq_nonneg (p i - q i), sq_nonneg (q i - r i), sq_nonneg (p i - r i)]

private theorem u12_mulVec_sq_le_frob {d : ℕ} (A : Mat d) (z : Fin d → ℝ) :
    (A *ᵥ z) ⬝ᵥ (A *ᵥ z) ≤ frobInner A A * (z ⬝ᵥ z) := by
  rw [frobInner_eq_sum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => A j k) z
  simpa only [pow_two, Matrix.mulVec, dotProduct] using h

private theorem u12_frobInner_projPerp_comm {d s : ℕ} (v : Fin s → Fin d → ℝ)
    (hM : IsUnit (gramMatrix v).det) (X Y : Mat d) :
    frobInner (projPerp v X) Y = frobInner X (projPerp v Y) := by
  rw [projPerp_apply, projPerp_apply, u12_frobInner_sub_left, frobInner_sub_right,
    frobInner_projS_comm v hM]

/-- u12: the coefficient of the projected identity in `Ξ(x)`. -/
private noncomputable def u12_c {d s : ℕ} (v : Fin s → Fin d → ℝ) (x : Fin d → ℝ) : ℝ :=
  (x ⬝ᵥ tfDiag (projPerp v (1 : Mat d))) / (projPerp v (1 : Mat d)).trace

/-- u12: the trace-free residual `Ξ(x) = projPerp v (diag x) - c(x) • projPerp v 1`. -/
private noncomputable def u12_Xi {d s : ℕ} (v : Fin s → Fin d → ℝ) (x : Fin d → ℝ) : Mat d :=
  projPerp v (Matrix.diagonal x) - u12_c v x • projPerp v (1 : Mat d)

/-- u12: the lift coefficients of `diag x - Ξ(x)`. -/
private noncomputable def u12_w {d s : ℕ} (v : Fin s → Fin d → ℝ) (x : Fin d → ℝ) : Fin s → ℝ :=
  (gramMatrix v)⁻¹ *ᵥ constraintMap v (Matrix.diagonal x) -
    u12_c v x • ((gramMatrix v)⁻¹ *ᵥ constraintMap v (1 : Mat d))

private theorem u12_Xi_eq {d s : ℕ} (v : Fin s → Fin d → ℝ) (x : Fin d → ℝ) :
    u12_Xi v x = Matrix.diagonal x - liftMap v (u12_w v x) - u12_c v x • (1 : Mat d) := by
  rw [u12_Xi, u12_w, projPerp_apply, projPerp_apply, projS_apply, projS_apply, map_sub, map_smul,
    smul_sub]
  abel

private theorem u12_constraint_Xi {d s : ℕ} (v : Fin s → Fin d → ℝ)
    (hM : IsUnit (gramMatrix v).det) (x : Fin d → ℝ) : constraintMap v (u12_Xi v x) = 0 := by
  rw [u12_Xi, map_sub, map_smul, constraintMap_projPerp v hM, constraintMap_projPerp v hM,
    smul_zero, sub_zero]

private theorem u12_trace_projPerp_diagonal {d s : ℕ} (v : Fin s → Fin d → ℝ)
    (hM : IsUnit (gramMatrix v).det) (x : Fin d → ℝ) (hx : ∑ i, x i = 0) :
    (projPerp v (Matrix.diagonal x)).trace = x ⬝ᵥ tfDiag (projPerp v (1 : Mat d)) := by
  rw [u12_dot_tfDiag x hx, ← frobInner_one_left, ← u12_frobInner_projPerp_comm v hM,
    frobInner_comm]

private theorem u12_trace_Xi {d s : ℕ} (v : Fin s → Fin d → ℝ) (hM : IsUnit (gramMatrix v).det)
    (htr : (projPerp v (1 : Mat d)).trace ≠ 0) (x : Fin d → ℝ) (hx : ∑ i, x i = 0) :
    (u12_Xi v x).trace = 0 := by
  rw [u12_Xi, Matrix.trace_sub, Matrix.trace_smul, u12_trace_projPerp_diagonal v hM x hx, u12_c,
    smul_eq_mul, div_mul_cancel₀ _ htr, sub_self]

private theorem u12_offdiag_diagonal {d : ℕ} (x : Fin d → ℝ) :
    offdiagProjection d (Matrix.diagonal x) = 0 := by
  ext i j
  by_cases h : i = j <;> simp [SeedAlgebra.seedOffDiag, h]

private theorem u12_offdiag_Xi {d s : ℕ} (v : Fin s → Fin d → ℝ) (x : Fin d → ℝ) :
    offdiagProjection d (u12_Xi v x) = -offdiagLift v (u12_w v x) := by
  rw [u12_Xi_eq, map_sub, map_sub, map_smul, ← Matrix.diagonal_one, u12_offdiag_diagonal,
    u12_offdiag_diagonal, smul_zero, sub_zero, zero_sub]
  rfl

private theorem u12_tfDiag_Xi {d s : ℕ} (v : Fin s → Fin d → ℝ) (hM : IsUnit (gramMatrix v).det)
    (htr : (projPerp v (1 : Mat d)).trace ≠ 0) (x : Fin d → ℝ) (hx : ∑ i, x i = 0) :
    tfDiag (u12_Xi v x) = fun i => u12_Xi v x i i := by
  ext i
  rw [tfDiag, u12_trace_Xi v hM htr x hx, zero_div, sub_zero]

private theorem u12_diagonal_tfDiag_Xi {d s : ℕ} (v : Fin s → Fin d → ℝ)
    (hM : IsUnit (gramMatrix v).det) (htr : (projPerp v (1 : Mat d)).trace ≠ 0)
    (x : Fin d → ℝ) (hx : ∑ i, x i = 0) :
    Matrix.diagonal (tfDiag (u12_Xi v x)) = diagonalPart (u12_Xi v x) := by
  rw [u12_tfDiag_Xi v hM htr x hx]
  ext i j
  rw [diagonalPart_apply, Matrix.diagonal_apply]

private theorem u12_inverse_lift_Xi {d s : ℕ} (v : Fin s → Fin d → ℝ)
    (hG : IsUnit (offdiagGram v).det) (hM : IsUnit (gramMatrix v).det)
    (htr : (projPerp v (1 : Mat d)).trace ≠ 0) (x : Fin d → ℝ) (hx : ∑ i, x i = 0) :
    offdiagInverseProjection v (Matrix.diagonal (tfDiag (u12_Xi v x))) =
      -offdiagProjection d (u12_Xi v x) := by
  rw [u12_diagonal_tfDiag_Xi v hM htr x hx]
  have hdiag : constraintMap v (diagonalPart (u12_Xi v x)) = offdiagGram v *ᵥ u12_w v x := by
    rw [diagonalPart, map_sub, u12_constraint_Xi v hM, u12_offdiag_Xi, map_neg,
      constraintMap_offdiagLift, zero_sub, neg_neg]
  change offdiagLift v ((offdiagGram v)⁻¹ *ᵥ constraintMap v (diagonalPart (u12_Xi v x))) = _
  rw [hdiag, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hG, Matrix.one_mulVec,
    u12_offdiag_Xi, neg_neg]

private theorem u12_dot_tfDiag_Xi {d s : ℕ} (v : Fin s → Fin d → ℝ)
    (hM : IsUnit (gramMatrix v).det) (htr : (projPerp v (1 : Mat d)).trace ≠ 0)
    (x y : Fin d → ℝ) (hx : ∑ i, x i = 0) (hy : ∑ i, y i = 0) :
    y ⬝ᵥ tfDiag (u12_Xi v x) = frobInner (u12_Xi v y) (u12_Xi v x) := by
  rw [u12_dot_tfDiag y hy]
  have hdy : Matrix.diagonal y = u12_Xi v y + liftMap v (u12_w v y) + u12_c v y • (1 : Mat d) := by
    rw [u12_Xi_eq]
    abel
  rw [hdy, frobInner_add_left, frobInner_add_left, frobInner_smul_left, frobInner_liftMap_left,
    u12_constraint_Xi v hM, dotProduct_zero, frobInner_one_left, u12_trace_Xi v hM htr x hx,
    mul_zero, add_zero, add_zero]

private theorem u12_c_add {d s : ℕ} (v : Fin s → Fin d → ℝ) (x y : Fin d → ℝ) :
    u12_c v (x + y) = u12_c v x + u12_c v y := by
  simp only [u12_c, add_dotProduct, add_div]

private theorem u12_c_smul {d s : ℕ} (v : Fin s → Fin d → ℝ) (t : ℝ) (x : Fin d → ℝ) :
    u12_c v (t • x) = t * u12_c v x := by
  simp only [u12_c, smul_dotProduct, smul_eq_mul, mul_div_assoc]

private theorem u12_Xi_add {d s : ℕ} (v : Fin s → Fin d → ℝ) (x y : Fin d → ℝ) :
    u12_Xi v (x + y) = u12_Xi v x + u12_Xi v y := by
  rw [u12_Xi, u12_Xi, u12_Xi, u12_c_add, u9_diagonal_add, map_add, add_smul]
  abel

private theorem u12_Xi_smul {d s : ℕ} (v : Fin s → Fin d → ℝ) (t : ℝ) (x : Fin d → ℝ) :
    u12_Xi v (t • x) = t • u12_Xi v x := by
  rw [u12_Xi, u12_Xi, u12_c_smul, Matrix.diagonal_smul, map_smul, smul_sub, smul_smul]

private theorem u12_coercive {d s : ℕ} (hd : d ≠ 0) (v : Fin s → Fin d → ℝ) {z : ℝ}
    (hz : 1 / 4 ≤ z) (hz1 : z ≤ 3 / 4)
    (hT : QFBound (traceFreeGram v - (1 + z) • (1 : Mat s)) (2 * Real.sqrt z * (1001 / 1000 : ℝ)))
    (hG : QFBound (offdiagGram v - (1 + z) • (1 : Mat s)) (2 * Real.sqrt z * (1001 / 1000 : ℝ)))
    (hM : IsUnit (gramMatrix v).det) (htr : (projPerp v (1 : Mat d)).trace ≠ 0)
    (x : Fin d → ℝ) (hx : ∑ i, x i = 0) :
    x ⬝ᵥ x ≤ 1000 * frobInner (u12_Xi v x) (u12_Xi v x) := by
  have hxdec : x = tfDiag (u12_Xi v x) + tfDiag (liftMap v (u12_w v x)) := by
    have h := congrArg tfDiag (u12_Xi_eq v x)
    rw [u12_tfDiag_sub, u12_tfDiag_sub, u9_tfDiag_smul, u12_tfDiag_one hd, smul_zero, sub_zero,
      u12_tfDiag_diagonal x hx] at h
    rw [h]
    abel
  have hO : frobInner (offdiagProjection d (u12_Xi v x)) (offdiagProjection d (u12_Xi v x)) =
      u12_w v x ⬝ᵥ (offdiagGram v *ᵥ u12_w v x) := by
    rw [u12_offdiag_Xi, u12_frobInner_neg_neg, frobInner_offdiagLift_self]
  have hD : tfDiag (u12_Xi v x) ⬝ᵥ tfDiag (u12_Xi v x) =
      frobInner (diagonalPart (u12_Xi v x)) (diagonalPart (u12_Xi v x)) := by
    rw [frob_diagonalPart, u12_tfDiag_Xi v hM htr x hx]
    rfl
  have hsplit := frob_eq_offdiag_add_diagonal (u12_Xi v x) (u12_Xi v x)
  have hGlb := (offdiagGram_loewnerLB_of_mp_window v hz hz1 hG).2 (u12_w v x)
  have hW : tfDiag (liftMap v (u12_w v x)) ⬝ᵥ tfDiag (liftMap v (u12_w v x)) ≤
      5 * (u12_w v x ⬝ᵥ u12_w v x) := by
    have hPT : tfDiag (liftMap v (u12_w v x)) =
        (Matrix.of fun i a => traceFreeDiagonalCoordinate v i a)ᵀ *ᵥ u12_w v x := by
      funext i
      rw [u11_tfDiag_liftMap]
      exact Finset.sum_congr rfl fun b _ => mul_comm _ _
    have h := u11_PT_sq_le hd v hT hG (t10_diagGram_eq v) (u12_w v x)
    have hsz : Real.sqrt z ≤ 7 / 8 := sqrt_aspect_le_seven_eighths hz1
    have hw0 := u10_dot_self_nonneg (u12_w v x)
    rw [hPT]
    nlinarith [mul_le_mul_of_nonneg_right hsz hw0]
  have hadd := u12_dot_add_le (tfDiag (u12_Xi v x)) (tfDiag (liftMap v (u12_w v x)))
  rw [← hxdec] at hadd
  have hDn : 0 ≤ frobInner (diagonalPart (u12_Xi v x)) (diagonalPart (u12_Xi v x)) :=
    frobInner_self_nonneg _
  linarith

/-- u12: the linear map `x ↦ tfDiag Ξ(x) + (Σ x) 1`. -/
private noncomputable def u12_F {d s : ℕ} (v : Fin s → Fin d → ℝ) :
    (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) where
  toFun x := tfDiag (u12_Xi v x) + (∑ i, x i) • (fun _ => (1 : ℝ))
  map_add' x y := by
    rw [u12_Xi_add, u9_tfDiag_add]
    simp only [Pi.add_apply, Finset.sum_add_distrib, add_smul]
    abel
  map_smul' t x := by
    rw [u12_Xi_smul, u9_tfDiag_smul]
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, RingHom.id_apply, smul_add,
      smul_smul]

private theorem u12_F_apply {d s : ℕ} (v : Fin s → Fin d → ℝ) (x : Fin d → ℝ) :
    u12_F v x = tfDiag (u12_Xi v x) + (∑ i, x i) • (fun _ => (1 : ℝ)) := rfl

private theorem u12_Xi_surj {d s : ℕ} (hd : d ≠ 0) (v : Fin s → Fin d → ℝ) {z : ℝ}
    (hz : 1 / 4 ≤ z) (hz1 : z ≤ 3 / 4)
    (hT : QFBound (traceFreeGram v - (1 + z) • (1 : Mat s)) (2 * Real.sqrt z * (1001 / 1000 : ℝ)))
    (hG : QFBound (offdiagGram v - (1 + z) • (1 : Mat s)) (2 * Real.sqrt z * (1001 / 1000 : ℝ)))
    (hM : IsUnit (gramMatrix v).det) (htr : (projPerp v (1 : Mat d)).trace ≠ 0)
    (b : Fin d → ℝ) (hb : ∑ i, b i = 0) :
    ∃ x : Fin d → ℝ, ∑ i, x i = 0 ∧ tfDiag (u12_Xi v x) = b := by
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have hsumF : ∀ x, ∑ i, u12_F v x i = (d : ℝ) * ∑ i, x i := by
    intro x
    rw [u12_F_apply]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, Finset.sum_add_distrib,
      u11_tfDiag_sum (Nat.pos_of_ne_zero hd), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, zero_add]
  have hinj : Function.Injective (u12_F v) := by
    rw [injective_iff_map_eq_zero]
    intro x hx0
    have hs : ∑ i, x i = 0 := by
      have h := hsumF x
      rw [hx0] at h
      simp only [Pi.zero_apply, Finset.sum_const_zero] at h
      rcases mul_eq_zero.mp h.symm with h1 | h1
      · exact absurd h1 hdR
      · exact h1
    have htf : tfDiag (u12_Xi v x) = 0 := by
      rw [u12_F_apply, hs, zero_smul, add_zero] at hx0
      exact hx0
    have hF := u12_dot_tfDiag_Xi v hM htr x x hs hs
    rw [htf, dotProduct_zero] at hF
    have hco := u12_coercive hd v hz hz1 hT hG hM htr x hs
    rw [← hF, mul_zero] at hco
    exact dotProduct_self_eq_zero.mp (le_antisymm hco (u10_dot_self_nonneg x))
  obtain ⟨x, hxb⟩ := (LinearMap.injective_iff_surjective.mp hinj) b
  have hs : ∑ i, x i = 0 := by
    have h := hsumF x
    rw [hxb, hb] at h
    rcases mul_eq_zero.mp h.symm with h1 | h1
    · exact absurd h1 hdR
    · exact h1
  refine ⟨x, hs, ?_⟩
  rw [u12_F_apply, hs, zero_smul, add_zero] at hxb
  exact hxb

private theorem u12_Xi_inv_bound {d s : ℕ} (hd : d ≠ 0) (v : Fin s → Fin d → ℝ) {z : ℝ}
    (hz : 1 / 4 ≤ z) (hz1 : z ≤ 3 / 4)
    (hT : QFBound (traceFreeGram v - (1 + z) • (1 : Mat s)) (2 * Real.sqrt z * (1001 / 1000 : ℝ)))
    (hG : QFBound (offdiagGram v - (1 + z) • (1 : Mat s)) (2 * Real.sqrt z * (1001 / 1000 : ℝ)))
    (hM : IsUnit (gramMatrix v).det) (htr : (projPerp v (1 : Mat d)).trace ≠ 0)
    (x : Fin d → ℝ) (hx : ∑ i, x i = 0) :
    x ⬝ᵥ x ≤ 1000000 * (tfDiag (u12_Xi v x) ⬝ᵥ tfDiag (u12_Xi v x)) := by
  have hF := u12_dot_tfDiag_Xi v hM htr x x hx hx
  have hco := u12_coercive hd v hz hz1 hT hG hM htr x hx
  rw [← hF] at hco
  have hcs := t10_cs x (tfDiag (u12_Xi v x))
  have hX0 := u10_dot_self_nonneg x
  have hA0 := u10_dot_self_nonneg (tfDiag (u12_Xi v x))
  rcases hX0.lt_or_eq with hpos | hzero
  · have h2 : (x ⬝ᵥ x) * (x ⬝ᵥ x) ≤
        (1000 * (x ⬝ᵥ tfDiag (u12_Xi v x))) * (1000 * (x ⬝ᵥ tfDiag (u12_Xi v x))) :=
      mul_le_mul hco hco hX0 (by linarith)
    have h1 : (x ⬝ᵥ x) * (x ⬝ᵥ x) ≤
        (x ⬝ᵥ x) * (1000000 * (tfDiag (u12_Xi v x) ⬝ᵥ tfDiag (u12_Xi v x))) := by
      nlinarith [h2, hcs]
    exact le_of_mul_le_mul_left h1 hpos
  · rw [← hzero]
    positivity

private theorem u12_diag_mulVec_sq_le {s : ℕ} (ρ y : Fin s → ℝ) {B : ℝ}
    (hρ : ∀ a, ρ a ^ 2 ≤ B) :
    (Matrix.diagonal ρ *ᵥ y) ⬝ᵥ (Matrix.diagonal ρ *ᵥ y) ≤ B * (y ⬝ᵥ y) := by
  simp only [dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  have h := hρ a
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (mul_self_nonneg (y a))]

private theorem u12_beta_bound {d s : ℕ} (hd : d ≠ 0) (v : Fin s → Fin d → ℝ) {z : ℝ}
    (hz : 1 / 4 ≤ z) (hz1 : z ≤ 3 / 4)
    (hT : QFBound (traceFreeGram v - (1 + z) • (1 : Mat s)) (2 * Real.sqrt z * (1001 / 1000 : ℝ)))
    (hG : QFBound (offdiagGram v - (1 + z) • (1 : Mat s)) (2 * Real.sqrt z * (1001 / 1000 : ℝ)))
    (hη : ∀ a, |v a ⬝ᵥ v a - 1| ≤ 1 / 2) (u : Fin d → ℝ) :
    ∑ a, (tfDiag (liftMap (unitRows v) ((gramMatrix (unitRows v))⁻¹ *ᵥ Pi.single a 1)) ⬝ᵥ u) ^ 2 ≤
      200000 * (u ⬝ᵥ u) := by
  obtain ⟨-, hMn⟩ := gramMatrix_inverse_of_offdiag_window v hz hz1 hG
  have hρ : ∀ a, 1 / 2 ≤ v a ⬝ᵥ v a ∧ v a ⬝ᵥ v a ≤ 3 / 2 := fun a => by
    have h := abs_le.mp (hη a)
    constructor <;> linarith [h.1, h.2]
  have hv : ∀ a, v a ⬝ᵥ v a ≠ 0 := fun a => by
    have := (hρ a).1
    exact ne_of_gt (by linarith)
  obtain ⟨u', hu'⟩ : ∃ u' : Fin d → ℝ, u' = fun i => u i - (∑ j, u j) / d := ⟨_, rfl⟩
  have hu'0 : ∑ i, u' i = 0 := by rw [hu']; exact u12_center_sum hd u
  have hu'le : u' ⬝ᵥ u' ≤ u ⬝ᵥ u := by rw [hu']; exact u12_center_sq_le hd u
  have hdot : ∀ y : Fin d → ℝ, ∑ i, y i = 0 → y ⬝ᵥ u' = y ⬝ᵥ u := by
    intro y hy; rw [hu']; exact u12_center_dot u y hy
  have hred : ∀ a, tfDiag (liftMap (unitRows v) ((gramMatrix (unitRows v))⁻¹ *ᵥ
      Pi.single a 1)) ⬝ᵥ u =
      ((gramMatrix (unitRows v))⁻¹ *ᵥ constraintMap (unitRows v) (Matrix.diagonal u')) a := by
    intro a
    rw [← hdot _ (u11_tfDiag_sum (Nat.pos_of_ne_zero hd) _), dotProduct_comm,
      u12_dot_tfDiag u' hu'0, frobInner_liftMap_right, Matrix.dotProduct_mulVec,
      dotProduct_single_one, ← Matrix.mulVec_transpose, Matrix.transpose_nonsing_inv,
      (gramMatrix_isSymm _).eq]
  have hsq : ∑ a, (tfDiag (liftMap (unitRows v) ((gramMatrix (unitRows v))⁻¹ *ᵥ
      Pi.single a 1)) ⬝ᵥ u) ^ 2 =
      ((gramMatrix (unitRows v))⁻¹ *ᵥ constraintMap (unitRows v) (Matrix.diagonal u')) ⬝ᵥ
        ((gramMatrix (unitRows v))⁻¹ *ᵥ constraintMap (unitRows v) (Matrix.diagonal u')) := by
    simp only [hred]
    simp only [dotProduct, pow_two]
  have hvec : (gramMatrix (unitRows v))⁻¹ *ᵥ constraintMap (unitRows v) (Matrix.diagonal u') =
      Matrix.diagonal (fun a => v a ⬝ᵥ v a) *ᵥ
        ((gramMatrix v)⁻¹ *ᵥ constraintMap v (Matrix.diagonal u')) := by
    rw [gramMatrix_eq_radial_mul_angular v hv, u10_constraintMap_eq v hv,
      u10_conj_inv_mulVec (fun a => v a ⬝ᵥ v a) hv]
  rw [hsq, hvec]
  have h1 := u12_diag_mulVec_sq_le (fun a => v a ⬝ᵥ v a)
    ((gramMatrix v)⁻¹ *ᵥ constraintMap v (Matrix.diagonal u')) (B := 9 / 4) (fun a => by
      have := hρ a
      nlinarith [this.1, this.2])
  have h2 := dotProduct_mulVec_self_le_l2_opNorm (gramMatrix v)⁻¹
    (constraintMap v (Matrix.diagonal u'))
  have hn2 : ‖(gramMatrix v)⁻¹‖ ^ 2 ≤ 100 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hMn 2
  have h3 : constraintMap v (Matrix.diagonal u') ⬝ᵥ constraintMap v (Matrix.diagonal u') ≤
      5 * (u' ⬝ᵥ u') := by
    have h := t10_diag_constraint_sq_le hd v hT hG u' hu'0
    have hsz : Real.sqrt z ≤ 7 / 8 := sqrt_aspect_le_seven_eighths hz1
    have hu0 := u10_dot_self_nonneg u'
    nlinarith [mul_le_mul_of_nonneg_right hsz hu0]
  have hL0 := u10_dot_self_nonneg (constraintMap v (Matrix.diagonal u'))
  have hu'0' := u10_dot_self_nonneg u'
  have h2' : ((gramMatrix v)⁻¹ *ᵥ constraintMap v (Matrix.diagonal u')) ⬝ᵥ
      ((gramMatrix v)⁻¹ *ᵥ constraintMap v (Matrix.diagonal u')) ≤
      100 ^ 2 * (constraintMap v (Matrix.diagonal u') ⬝ᵥ constraintMap v (Matrix.diagonal u')) :=
    h2.trans (mul_le_mul_of_nonneg_right hn2 hL0)
  nlinarith [h1, h2', h3, hu'le]

private theorem u12_projPerp_isSymm {d s : ℕ} (v : Fin s → Fin d → ℝ) (X : Mat d)
    (hX : X.IsSymm) : (projPerp v X).IsSymm := by
  rw [projPerp_apply, projS_apply]
  exact hX.sub (liftMap_isSymm v _)

private theorem u12_dot_sq_mulVec {d : ℕ} (Q : Mat d) (hQ : Q.IsSymm) (z : Fin d → ℝ) :
    z ⬝ᵥ ((Q ^ 2) *ᵥ z) = (Q *ᵥ z) ⬝ᵥ (Q *ᵥ z) := by
  rw [pow_two, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    hQ.eq]

private theorem u12_projPerp_diagonal_mulVec {d s : ℕ} (v : Fin s → Fin d → ℝ)
    (y z : Fin d → ℝ) (j : Fin d) :
    (projPerp v (Matrix.diagonal y) *ᵥ z) j =
      ∑ i, y i * (projPerp v (Matrix.diagonal (Pi.single i 1)) *ᵥ z) j := by
  have hdiag : Matrix.diagonal y = ∑ i, y i • Matrix.diagonal (Pi.single i (1 : ℝ)) := by
    ext a b
    rw [Matrix.sum_apply]
    simp only [Matrix.smul_apply, Matrix.diagonal_apply, Pi.single_apply, smul_eq_mul]
    by_cases h : a = b
    · subst h
      simp
    · simp [h]
  rw [hdiag, map_sum, Matrix.sum_mulVec, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]

private theorem u12_perm_sum_sq {d : ℕ} (hd : 2 ≤ d) (t : Fin d → ℝ) :
    ∑ π : Equiv.Perm (Fin d), (∑ i, twoValuedPattern d (π i) * t i) ^ 2 =
      (Nat.factorial d : ℝ) / ((d : ℝ) - 1) * (∑ i, t i ^ 2 - (∑ i, t i) ^ 2 / d) := by
  have hexp : ∀ π : Equiv.Perm (Fin d), (∑ i, twoValuedPattern d (π i) * t i) ^ 2 =
      ∑ i, ∑ k, t i * t k * (twoValuedPattern d (π i) * twoValuedPattern d (π k)) := by
    intro π
    rw [sq, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [Finset.sum_congr rfl (fun π _ => hexp π), Finset.sum_comm]
  have h2 : ∀ i, ∑ π : Equiv.Perm (Fin d), ∑ k,
      t i * t k * (twoValuedPattern d (π i) * twoValuedPattern d (π k)) =
      ∑ k, t i * t k * ((Nat.factorial d : ℝ) / ((d : ℝ) - 1) *
        ((if i = k then 1 else 0) - 1 / (d : ℝ))) := by
    intro i
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [← Finset.mul_sum, sum_perm_pattern_mul hd i k]
  rw [Finset.sum_congr rfl (fun i _ => h2 i)]
  have h3 : ∀ i, ∑ k, t i * t k * ((Nat.factorial d : ℝ) / ((d : ℝ) - 1) *
      ((if i = k then 1 else 0) - 1 / (d : ℝ))) =
      (Nat.factorial d : ℝ) / ((d : ℝ) - 1) * t i ^ 2 -
        (Nat.factorial d : ℝ) / ((d : ℝ) - 1) / d * (t i * ∑ k, t k) := by
    intro i
    have h4 : ∀ k, t i * t k * ((Nat.factorial d : ℝ) / ((d : ℝ) - 1) *
        ((if i = k then 1 else 0) - 1 / (d : ℝ))) =
        (if i = k then (Nat.factorial d : ℝ) / ((d : ℝ) - 1) * t i ^ 2 else 0) -
          (Nat.factorial d : ℝ) / ((d : ℝ) - 1) / d * (t i * t k) := by
      intro k
      by_cases h : i = k
      · subst h
        simp only [ite_true]
        ring
      · simp only [h, ite_false]
        ring
    rw [Finset.sum_congr rfl (fun k _ => h4 k), Finset.sum_sub_distrib, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ite_true]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun i _ => h3 i), Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.sum_mul]
  ring

private theorem u12_W_quad {d s : ℕ} (hd : 2 ≤ d) (v : Fin s → Fin d → ℝ) (z : Fin d → ℝ) :
    z ⬝ᵥ (diagResidualAverage v *ᵥ z) =
      ∑ j, (∑ i, ((projPerp v (Matrix.diagonal (Pi.single i 1)) *ᵥ z) j) ^ 2 -
        (∑ i, (projPerp v (Matrix.diagonal (Pi.single i 1)) *ᵥ z) j) ^ 2 / d) := by
  have hd1 : (d : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hfac : (Nat.factorial d : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos d).ne'
  have hK : ((d : ℝ) - 1) / (Nat.factorial d) * ((Nat.factorial d : ℝ) / ((d : ℝ) - 1)) = 1 := by
    field_simp
  have hπ : ∀ π : Equiv.Perm (Fin d),
      z ⬝ᵥ (projPerp v (Matrix.diagonal (twoValuedPattern d ∘ π)) ^ 2 *ᵥ z) =
        ∑ j, (∑ i, twoValuedPattern d (π i) *
          (projPerp v (Matrix.diagonal (Pi.single i 1)) *ᵥ z) j) ^ 2 := by
    intro π
    rw [u12_dot_sq_mulVec _ (u12_projPerp_isSymm v _ (Matrix.isSymm_diagonal _))]
    simp only [dotProduct, ← pow_two]
    apply Finset.sum_congr rfl
    intro j _
    rw [u12_projPerp_diagonal_mulVec]
    rfl
  rw [diagResidualAverage, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sum_mulVec,
    dotProduct_sum, Finset.sum_congr rfl (fun π _ => hπ π), Finset.sum_comm]
  simp only [u12_perm_sum_sq hd]
  rw [← Finset.mul_sum, ← mul_assoc, hK, one_mul]

private theorem u12_sum_perp_le {d s : ℕ} (hd : 2 ≤ d) (v : Fin s → Fin d → ℝ)
    (x : Fin s → Fin d → ℝ) (hx : ∀ a, ∑ i, x a i = 0) {κ : ℝ}
    (hX : ∀ u : Fin d → ℝ, ∑ i, u i = 0 → ∑ a, (x a ⬝ᵥ u) ^ 2 ≤ κ * (u ⬝ᵥ u))
    (z : Fin d → ℝ) :
    ∑ a, (projPerp v (Matrix.diagonal (x a)) *ᵥ z) ⬝ᵥ (projPerp v (Matrix.diagonal (x a)) *ᵥ z) ≤
      κ * (z ⬝ᵥ (diagResidualAverage v *ᵥ z)) := by
  have hd0 : d ≠ 0 := by omega
  rw [u12_W_quad hd v z, Finset.mul_sum]
  have hLHS : ∀ a, (projPerp v (Matrix.diagonal (x a)) *ᵥ z) ⬝ᵥ
      (projPerp v (Matrix.diagonal (x a)) *ᵥ z) =
      ∑ j, (x a ⬝ᵥ (fun i => (projPerp v (Matrix.diagonal (Pi.single i 1)) *ᵥ z) j)) ^ 2 := by
    intro a
    have h : ∀ j, (projPerp v (Matrix.diagonal (x a)) *ᵥ z) j =
        x a ⬝ᵥ (fun i => (projPerp v (Matrix.diagonal (Pi.single i 1)) *ᵥ z) j) :=
      fun j => u12_projPerp_diagonal_mulVec v (x a) z j
    change ∑ j, (projPerp v (Matrix.diagonal (x a)) *ᵥ z) j *
      (projPerp v (Matrix.diagonal (x a)) *ᵥ z) j = _
    simp only [h, pow_two]
  rw [Finset.sum_congr rfl (fun a _ => hLHS a), Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j _
  obtain ⟨t, ht⟩ : ∃ t : Fin d → ℝ,
      t = fun i => (projPerp v (Matrix.diagonal (Pi.single i 1)) *ᵥ z) j := ⟨_, rfl⟩
  rw [← ht]
  have hc := hX (fun i => t i - (∑ k, t k) / d) (u12_center_sum hd0 t)
  have hsame : ∑ a, (x a ⬝ᵥ t) ^ 2 = ∑ a, (x a ⬝ᵥ (fun i => t i - (∑ k, t k) / d)) ^ 2 :=
    Finset.sum_congr rfl (fun a _ => by rw [u12_center_dot t (x a) (hx a)])
  rw [hsame]
  refine hc.trans (le_of_eq ?_)
  rw [u12_center_sq hd0 t, ht]
  simp only [dotProduct, pow_two]

/-- **The variance proxy from the residual average.** On both windows and the row-norm gate,
`V_θ ≤ C (‖𝒲(v)‖ + 1)`. -/
theorem angularProxy_qfBound_of_average :
    ∃ C : ℝ, 0 < C ∧ ∀ {d s : ℕ}, 2 ≤ d → ∀ (v : Fin s → Fin d → ℝ) {z : ℝ}, 1 / 4 ≤ z → z ≤ 3 / 4 →
      (d : ℝ) ^ 2 / 8 ≤ s → (s : ℝ) ≤ (d : ℝ) ^ 2 →
      QFBound (traceFreeGram v - (1 + z) • (1 : Mat s)) (2 * Real.sqrt z * (1001 / 1000 : ℝ)) →
      QFBound (offdiagGram v - (1 + z) • (1 : Mat s)) (2 * Real.sqrt z * (1001 / 1000 : ℝ)) →
      (∀ a, |v a ⬝ᵥ v a - 1| ≤ 1 / 2) → ∀ {r : ℝ}, 0 ≤ r →
        QFBound (diagResidualAverage v) r → QFBound (angularProxy (unitRows v)) (C * (r + 1)) := by
  refine ⟨3 * (200000 + 200000 * 1000000 + 226 ^ 2 * 128 * 128 * (200000 * 1000000)),
    by norm_num, ?_⟩
  intro d s hd2 v z hz hz1 hs hs1 hT hGw hη r hr hW
  have hd : d ≠ 0 := by omega
  have hd0 : 0 < d := by omega
  have hM := (gramMatrix_inverse_of_offdiag_window v hz hz1 hGw).1
  have hG : IsUnit (offdiagGram v).det := isUnit_det_of_mp_window hz hz1 hGw
  have htrb := trace_projPerp_one_bounds hd0 v hz hz1 hs hs1 hT hη
  have htrpos : 0 < (projPerp v (1 : Mat d)).trace := by linarith [htrb.1]
  have htr : (projPerp v (1 : Mat d)).trace ≠ 0 := htrpos.ne'
  have hv : ∀ a, v a ⬝ᵥ v a ≠ 0 := fun a => by
    have h := (abs_le.mp (hη a)).1
    exact ne_of_gt (by linarith)
  -- the trace-free targets `b_a`
  obtain ⟨b, hbdef⟩ : ∃ b : Fin s → Fin d → ℝ, b = fun a =>
      tfDiag (liftMap (unitRows v) ((gramMatrix (unitRows v))⁻¹ *ᵥ Pi.single a 1)) := ⟨_, rfl⟩
  have hb0 : ∀ a, ∑ i, b a i = 0 := fun a => by rw [hbdef]; exact u11_tfDiag_sum hd0 _
  have hβ : ∀ u : Fin d → ℝ, ∑ a, (b a ⬝ᵥ u) ^ 2 ≤ 200000 * (u ⬝ᵥ u) := by
    intro u
    rw [hbdef]
    exact u12_beta_bound hd v hz hz1 hT hGw hη u
  -- the solutions `x_a` of `tfDiag Ξ(x_a) = b_a`
  have hsol : ∀ a, ∃ x : Fin d → ℝ, ∑ i, x i = 0 ∧ tfDiag (u12_Xi v x) = b a :=
    fun a => u12_Xi_surj hd v hz hz1 hT hGw hM htr (b a) (hb0 a)
  choose x hx0 hxb using hsol
  -- the lifts
  have hC1 : ∀ a, angularDiagLift (unitRows v) (Pi.single a 1) =
      offdiagInverseProjection v (Matrix.diagonal (b a)) := by
    intro a
    rw [angularDiagLift, ← u10_offdiagInverseProjection_eq v hv, hbdef]
  have hCa : ∀ a, angularDiagLift (unitRows v) (Pi.single a 1) =
      Matrix.diagonal (b a) - u12_Xi v (x a) := by
    intro a
    rw [hC1 a, ← hxb a, u12_inverse_lift_Xi v hG hM htr (x a) (hx0 a),
      u12_diagonal_tfDiag_Xi v hM htr (x a) (hx0 a), diagonalPart]
    abel
  have hsymC : ∀ a, (angularDiagLift (unitRows v) (Pi.single a 1)).IsSymm := fun a =>
    angularDiagLift_isSymm _ _
  -- the bound for the solutions
  have hκ : ∀ u : Fin d → ℝ, ∑ i, u i = 0 →
      ∑ a, (x a ⬝ᵥ u) ^ 2 ≤ (200000 * 1000000) * (u ⬝ᵥ u) := by
    intro u hu
    obtain ⟨xu, hxu0, hxub⟩ := u12_Xi_surj hd v hz hz1 hT hGw hM htr u hu
    have heq : ∀ a, x a ⬝ᵥ u = b a ⬝ᵥ xu := by
      intro a
      rw [← hxub, u12_dot_tfDiag_Xi v hM htr xu (x a) hxu0 (hx0 a), frobInner_comm,
        ← u12_dot_tfDiag_Xi v hM htr (x a) xu (hx0 a) hxu0, hxb a, dotProduct_comm]
    have hinv := u12_Xi_inv_bound hd v hz hz1 hT hGw hM htr xu hxu0
    rw [hxub] at hinv
    simp only [heq]
    calc ∑ a, (b a ⬝ᵥ xu) ^ 2 ≤ 200000 * (xu ⬝ᵥ xu) := hβ xu
      _ ≤ 200000 * (1000000 * (u ⬝ᵥ u)) := mul_le_mul_of_nonneg_left hinv (by norm_num)
      _ = (200000 * 1000000) * (u ⬝ᵥ u) := by ring
  -- symmetry
  have hsymV : (angularProxy (unitRows v)).IsSymm := by
    unfold angularProxy
    refine Matrix.IsSymm.ext (fun i j => ?_)
    simp only [Matrix.sum_apply]
    exact Finset.sum_congr rfl (fun a _ => ((hsymC a).pow 2).apply i j)
  refine ⟨hsymV, fun y => ?_⟩
  have hquad : y ⬝ᵥ (angularProxy (unitRows v) *ᵥ y) =
      ∑ a, (angularDiagLift (unitRows v) (Pi.single a 1) *ᵥ y) ⬝ᵥ
        (angularDiagLift (unitRows v) (Pi.single a 1) *ᵥ y) := by
    rw [angularProxy, Matrix.sum_mulVec, dotProduct_sum]
    exact Finset.sum_congr rfl (fun a _ => u12_dot_sq_mulVec _ (hsymC a) y)
  have hnn : 0 ≤ y ⬝ᵥ (angularProxy (unitRows v) *ᵥ y) := by
    rw [hquad]
    exact Finset.sum_nonneg (fun a _ => u10_dot_self_nonneg _)
  rw [abs_of_nonneg hnn, hquad]
  -- the pointwise splitting
  have hdec : ∀ a, angularDiagLift (unitRows v) (Pi.single a 1) *ᵥ y =
      Matrix.diagonal (b a) *ᵥ y + -(projPerp v (Matrix.diagonal (x a)) *ᵥ y) +
        u12_c v (x a) • (projPerp v (1 : Mat d) *ᵥ y) := by
    intro a
    rw [hCa a, u12_Xi, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec]
    abel
  have hterm : ∀ a, (angularDiagLift (unitRows v) (Pi.single a 1) *ᵥ y) ⬝ᵥ
      (angularDiagLift (unitRows v) (Pi.single a 1) *ᵥ y) ≤
      3 * ((Matrix.diagonal (b a) *ᵥ y) ⬝ᵥ (Matrix.diagonal (b a) *ᵥ y)) +
      3 * ((projPerp v (Matrix.diagonal (x a)) *ᵥ y) ⬝ᵥ
        (projPerp v (Matrix.diagonal (x a)) *ᵥ y)) +
      3 * (u12_c v (x a) ^ 2 * ((projPerp v (1 : Mat d) *ᵥ y) ⬝ᵥ
        (projPerp v (1 : Mat d) *ᵥ y))) := by
    intro a
    rw [hdec a]
    refine (u12_dot_add3_le _ _ _).trans (le_of_eq ?_)
    rw [neg_dotProduct, dotProduct_neg, neg_neg, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      smul_eq_mul]
    ring
  -- the diagonal term
  have hS1 : ∑ a, (Matrix.diagonal (b a) *ᵥ y) ⬝ᵥ (Matrix.diagonal (b a) *ᵥ y) ≤
      200000 * (y ⬝ᵥ y) := by
    have h : ∀ a, (Matrix.diagonal (b a) *ᵥ y) ⬝ᵥ (Matrix.diagonal (b a) *ᵥ y) =
        ∑ i, b a i ^ 2 * (y i * y i) := by
      intro a
      simp only [dotProduct, Matrix.mulVec_diagonal]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have hcol : ∀ i, ∑ a, b a i ^ 2 ≤ 200000 := by
      intro i
      have h1 := hβ (Pi.single i 1)
      simp only [dotProduct_single_one, Pi.single_eq_same, mul_one] at h1
      exact h1
    rw [Finset.sum_congr rfl (fun a _ => h a), Finset.sum_comm]
    simp only [dotProduct, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hcol i) (mul_self_nonneg (y i))
  -- the residual-average term
  have hS2 : ∑ a, (projPerp v (Matrix.diagonal (x a)) *ᵥ y) ⬝ᵥ
      (projPerp v (Matrix.diagonal (x a)) *ᵥ y) ≤ (200000 * 1000000) * (r * (y ⬝ᵥ y)) := by
    refine (u12_sum_perp_le hd2 v x hx0 hκ y).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact (le_abs_self _).trans (hW.2 y)
  -- the identity term
  have hY2 : (projPerp v (1 : Mat d) *ᵥ y) ⬝ᵥ (projPerp v (1 : Mat d) *ᵥ y) ≤
      128 * (y ⬝ᵥ y) := by
    refine (u12_mulVec_sq_le_frob _ y).trans ?_
    rw [t11_frob_projPerp_one v hM]
    exact mul_le_mul_of_nonneg_right htrb.2 (u10_dot_self_nonneg y)
  have hc2 : ∑ a, u12_c v (x a) ^ 2 ≤ 226 ^ 2 * ((200000 * 1000000) * 128) := by
    have htf0 : ∑ i, tfDiag (projPerp v (1 : Mat d)) i = 0 := u11_tfDiag_sum hd0 _
    have h1 := hκ _ htf0
    have h2 : tfDiag (projPerp v (1 : Mat d)) ⬝ᵥ tfDiag (projPerp v (1 : Mat d)) ≤ 128 := by
      refine (u11_tfDiag_sq_le _).trans ?_
      rw [t11_frob_projPerp_one v hM]
      exact htrb.2
    have hinv1 : ((projPerp v (1 : Mat d)).trace)⁻¹ ≤ 226 := by
      rw [inv_le_comm₀ htrpos (by norm_num)]
      linarith [htrb.1]
    have hinv : ((projPerp v (1 : Mat d)).trace)⁻¹ ^ 2 ≤ 226 ^ 2 :=
      pow_le_pow_left₀ (by positivity) hinv1 2
    have hc : ∀ a, u12_c v (x a) ^ 2 = ((projPerp v (1 : Mat d)).trace)⁻¹ ^ 2 *
        (x a ⬝ᵥ tfDiag (projPerp v (1 : Mat d))) ^ 2 := by
      intro a
      rw [u12_c]
      ring
    rw [Finset.sum_congr rfl (fun a _ => hc a), ← Finset.mul_sum]
    calc _ ≤ 226 ^ 2 * ∑ a, (x a ⬝ᵥ tfDiag (projPerp v (1 : Mat d))) ^ 2 :=
          mul_le_mul_of_nonneg_right hinv (Finset.sum_nonneg (fun a _ => sq_nonneg _))
      _ ≤ 226 ^ 2 * ((200000 * 1000000) * 128) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))
  have hS3 : ∑ a, u12_c v (x a) ^ 2 * ((projPerp v (1 : Mat d) *ᵥ y) ⬝ᵥ
      (projPerp v (1 : Mat d) *ᵥ y)) ≤
      226 ^ 2 * ((200000 * 1000000) * 128) * (128 * (y ⬝ᵥ y)) := by
    rw [← Finset.sum_mul]
    exact mul_le_mul hc2 hY2 (u10_dot_self_nonneg _) (by norm_num)
  have hsum := Finset.sum_le_sum (fun a (_ : a ∈ Finset.univ) => hterm a)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum] at hsum
  have hy0 := u10_dot_self_nonneg y
  have hry : 0 ≤ r * (y ⬝ᵥ y) := mul_nonneg hr hy0
  nlinarith [hsum, hS1, hS2, hS3, hry, hy0]

/-- On both windows, the full-Gram residual of a trace-free unit diagonal target is within `Cλ`
of its ridge residual in Frobenius norm. -/
theorem projPerp_diagonal_sub_ridgeMap_frob_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {d s : ℕ}, 0 < d → ∀ (v : Fin s → Fin d → ℝ) {z : ℝ}, 1 / 4 ≤ z → z ≤ 3 / 4 →
      QFBound (traceFreeGram v - (1 + z) • (1 : Mat s)) (2 * Real.sqrt z * (1001 / 1000 : ℝ)) →
      QFBound (offdiagGram v - (1 + z) • (1 : Mat s)) (2 * Real.sqrt z * (1001 / 1000 : ℝ)) →
      ∀ (x : Fin d → ℝ), ∑ i, x i = 0 → x ⬝ᵥ x ≤ 1 → ∀ {lam : ℝ}, 0 < lam →
        frobInner (projPerp v (Matrix.diagonal x) - ridgeMap v lam (Matrix.diagonal x))
          (projPerp v (Matrix.diagonal x) - ridgeMap v lam (Matrix.diagonal x)) ≤ (C * lam) ^ 2 := by
  refine ⟨2000, by norm_num, ?_⟩
  intro d s hd v z hz hz1 hT hG x hx hxx lam hlam
  have hd0 : d ≠ 0 := hd.ne'
  have hsz : Real.sqrt z ≤ 7 / 8 := sqrt_aspect_le_seven_eighths hz1
  have hMlb := ridge_fullGram_loewnerLB_of_traceFree_window hd0 v hz hz1 hT
  have hM := isUnit_det_of_LoewnerLB hMlb (by norm_num)
  have hRu := ridgeGram_isUnit_det v hlam
  have hRlb : LoewnerLB (ridgeGram v lam) (1 / 100) := by
    refine ⟨(gramMatrix_isSymm v).add (Matrix.isSymm_one.smul _), fun y => ?_⟩
    rw [ridgeGram, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
    have h1 := hMlb.2 y
    have h2 : 0 ≤ lam * (y ⬝ᵥ y) := mul_nonneg hlam.le (u10_dot_self_nonneg y)
    linarith
  -- the constraints of the target
  have hc2 : constraintMap v (Matrix.diagonal x) ⬝ᵥ constraintMap v (Matrix.diagonal x) ≤ 4 := by
    have h := t10_diag_constraint_sq_le hd0 v hT hG x hx
    have h1 : Real.sqrt z * (x ⬝ᵥ x) ≤ 7 / 8 * 1 :=
      mul_le_mul hsz hxx (u10_dot_self_nonneg x) (by norm_num)
    nlinarith
  -- the difference is a lift
  have hdiff : projPerp v (Matrix.diagonal x) - ridgeMap v lam (Matrix.diagonal x) =
      liftMap v ((ridgeGram v lam)⁻¹ *ᵥ constraintMap v (Matrix.diagonal x) -
        (gramMatrix v)⁻¹ *ᵥ constraintMap v (Matrix.diagonal x)) := by
    rw [projPerp_apply, projS_apply, ridgeMap_apply, map_sub]
    abel
  rw [hdiff, frobInner_liftMap_liftMap]
  obtain ⟨c, hc⟩ : ∃ c, c = constraintMap v (Matrix.diagonal x) := ⟨_, rfl⟩
  rw [← hc] at hc2 ⊢
  obtain ⟨w, hw⟩ : ∃ w, w = (ridgeGram v lam)⁻¹ *ᵥ c := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = (gramMatrix v)⁻¹ *ᵥ c := ⟨_, rfl⟩
  have hRw : ridgeGram v lam *ᵥ w = c := by
    rw [hw, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hRu, Matrix.one_mulVec]
  have hMu : gramMatrix v *ᵥ u = c := by
    rw [hu, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM, Matrix.one_mulVec]
  rw [← hw, ← hu]
  have hMw : gramMatrix v *ᵥ w + lam • w = c := by
    simpa only [ridgeGram, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using hRw
  have hMy : gramMatrix v *ᵥ (w - u) = -(lam • w) := by
    rw [Matrix.mulVec_sub, hMu, ← hMw]
    abel
  have hyMy := hMlb.2 (w - u)
  rw [hMy] at hyMy ⊢
  rw [dotProduct_neg, dotProduct_smul, smul_eq_mul] at hyMy ⊢
  -- `t = -λ ⟨w - u, w⟩` is the squared Frobenius norm
  have hcs := t10_cs (w - u) w
  have hw2 := u11_sq_le_of_loewnerLB hRlb (by norm_num) hRw
  have hy0 := u10_dot_self_nonneg (w - u)
  have hw0 := u10_dot_self_nonneg w
  have hT0 : 0 ≤ -(lam * ((w - u) ⬝ᵥ w)) := le_trans (mul_nonneg (by norm_num) hy0) hyMy
  have hsq : (-(lam * ((w - u) ⬝ᵥ w))) ^ 2 ≤ lam ^ 2 * (((w - u) ⬝ᵥ (w - u)) * (w ⬝ᵥ w)) := by
    rw [neg_sq, mul_pow]
    exact mul_le_mul_of_nonneg_left hcs (sq_nonneg lam)
  have hyle : (w - u) ⬝ᵥ (w - u) ≤ 100 * (-(lam * ((w - u) ⬝ᵥ w))) := by linarith
  have hsq2 : (-(lam * ((w - u) ⬝ᵥ w))) * (-(lam * ((w - u) ⬝ᵥ w))) ≤
      (-(lam * ((w - u) ⬝ᵥ w))) * (100 * lam ^ 2 * (w ⬝ᵥ w)) := by
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hyle hw0) (sq_nonneg lam)
    nlinarith
  have ht : -(lam * ((w - u) ⬝ᵥ w)) ≤ 100 * lam ^ 2 * (w ⬝ᵥ w) := by
    rcases hT0.lt_or_eq with hpos | hzero
    · exact le_of_mul_le_mul_left hsq2 hpos
    · rw [← hzero]
      exact mul_nonneg (by positivity) hw0
  have hw4 : w ⬝ᵥ w ≤ 40000 := by
    norm_num at hw2
    linarith
  calc -(lam * ((w - u) ⬝ᵥ w)) ≤ 100 * lam ^ 2 * (w ⬝ᵥ w) := ht
    _ ≤ 100 * lam ^ 2 * 40000 := by gcongr
    _ = (2000 * lam) ^ 2 := by ring

/-! ## Measurability -/

/-- The off-diagonal Gram matrix is a continuous (polynomial) function of the sample. -/
private theorem u9_continuous_offdiagGram {d s : ℕ} :
    Continuous (offdiagGram : (Fin s → Fin d → ℝ) → Mat s) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  simp only [offdiagGram_apply]
  apply continuous_finsetSum
  intro a _
  apply continuous_finsetSum
  intro c _
  split_ifs <;> fun_prop

private theorem u9_measurable_offdiagGram_inv_entry {d s : ℕ} (i j : Fin s) :
    Measurable (fun v : Fin s → Fin d → ℝ => (offdiagGram v)⁻¹ i j) := by
  have hc := u9_continuous_offdiagGram (d := d) (s := s)
  simpa only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul] using
    hc.matrix_det.measurable.fun_inv.fun_mul
      (hc.matrix_adjugate.measurable.eval_matrix (i := i) (j := j))

private theorem u9_measurable_liftMap_entry {Ω : Type*} [MeasurableSpace Ω] {d s : ℕ}
    {θ : Ω → Fin s → Fin d → ℝ} (hθ : Measurable θ) {w : Ω → Fin s → ℝ}
    (hw : ∀ k, Measurable fun ω => w ω k) (i j : Fin d) :
    Measurable fun ω => liftMap (θ ω) (w ω) i j := by
  have hco : ∀ k c, Measurable fun ω => θ ω k c := fun k c =>
    (measurable_pi_apply c).comp ((measurable_pi_apply k).comp hθ)
  simp only [liftMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.vecMulVec_apply]
  exact Finset.measurable_sum _ fun k _ => (hw k).mul ((hco k i).mul (hco k j))

private theorem u9_measurable_constraintMap_entry {Ω : Type*} [MeasurableSpace Ω] {d s : ℕ}
    {θ : Ω → Fin s → Fin d → ℝ} (hθ : Measurable θ) {X : Ω → Mat d}
    (hX : ∀ i j, Measurable fun ω => X ω i j) (l : Fin s) :
    Measurable fun ω => constraintMap (θ ω) (X ω) l := by
  have hco : ∀ k c, Measurable fun ω => θ ω k c := fun k c =>
    (measurable_pi_apply c).comp ((measurable_pi_apply k).comp hθ)
  simp only [constraintMap_apply, dotProduct, Matrix.mulVec]
  exact Finset.measurable_sum _ fun i _ =>
    (hco l i).mul (Finset.measurable_sum _ fun j _ => (hX i j).mul (hco l j))

private theorem u9_measurable_offdiagInverseProjection_entry {Ω : Type*} [MeasurableSpace Ω]
    {d s : ℕ} {θ : Ω → Fin s → Fin d → ℝ} (hθ : Measurable θ) {X : Ω → Mat d}
    (hX : ∀ i j, Measurable fun ω => X ω i j) (a b : Fin d) :
    Measurable fun ω => offdiagInverseProjection (θ ω) (X ω) a b := by
  have hw : ∀ k, Measurable fun ω =>
      ((offdiagGram (θ ω))⁻¹ *ᵥ constraintMap (θ ω) (X ω)) k := by
    intro k
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum _ fun l _ =>
      ((u9_measurable_offdiagGram_inv_entry k l).comp hθ).mul
        (u9_measurable_constraintMap_entry hθ hX l)
  have hL := u9_measurable_liftMap_entry hθ hw a b
  simp only [offdiagInverseProjection, LinearMap.comp_apply, Matrix.mulVecLin_apply,
    offdiagLift_apply, SeedAlgebra.seedOffDiag]
  by_cases hab : a = b
  · simp only [hab, ite_true]
    exact measurable_const
  · simp only [hab, ite_false]
    exact hL

private theorem u9_measurable_diagonal_tfDiag_entry {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {Y : Ω → Mat d} (hY : ∀ i j, Measurable fun ω => Y ω i j) (i j : Fin d) :
    Measurable fun ω => Matrix.diagonal (tfDiag (Y ω)) i j := by
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq, tfDiag, Matrix.trace, Matrix.diag]
    exact (hY i i).sub ((Finset.measurable_sum _ fun c _ => hY c c).div_const _)
  · simp only [Matrix.diagonal_apply_ne _ hij]
    exact measurable_const

private theorem u9_measurable_angularDiagLift_gen {Ω : Type*} [MeasurableSpace Ω] {d s : ℕ}
    {θ : Ω → Fin s → Fin d → ℝ} (hθ : Measurable θ) {e : Ω → Fin s → ℝ}
    (he : ∀ k, Measurable fun ω => e ω k) (a b : Fin d) :
    Measurable fun ω => angularDiagLift (θ ω) (e ω) a b := by
  have hc : ∀ k, Measurable fun ω => ((gramMatrix (θ ω))⁻¹ *ᵥ e ω) k := by
    intro k
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum _ fun l _ =>
      ((measurable_gramMatrix_inv_entry d s k l).comp hθ).mul (he l)
  exact u9_measurable_offdiagInverseProjection_entry hθ
    (u9_measurable_diagonal_tfDiag_entry (u9_measurable_liftMap_entry hθ hc)) a b

theorem measurable_angularProxy_entry {d s : ℕ} (a b : Fin d) :
    Measurable (fun θ : Fin s → Fin d → ℝ => angularProxy θ a b) := by
  simp only [angularProxy, Matrix.sum_apply, pow_two, Matrix.mul_apply]
  exact Finset.measurable_sum _ fun a' _ => Finset.measurable_sum _ fun c _ =>
    (u9_measurable_angularDiagLift_gen (θ := fun θ => θ) (e := fun _ => Pi.single a' 1)
        measurable_id (fun _ => measurable_const) a c).mul
      (u9_measurable_angularDiagLift_gen (θ := fun θ => θ) (e := fun _ => Pi.single a' 1)
        measurable_id (fun _ => measurable_const) c b)

theorem measurable_angularDiagLift_fixed_entry {d s : ℕ} (e : Fin s → ℝ) (a b : Fin d) :
    Measurable (fun θ : Fin s → Fin d → ℝ => angularDiagLift θ e a b) :=
  u9_measurable_angularDiagLift_gen (θ := fun θ => θ) (e := fun _ => e) measurable_id
    (fun _ => measurable_const) a b

theorem measurable_angularDiagLift_entry {d s : ℕ} (a b : Fin d) :
    Measurable (fun p : (Fin s → Fin d → ℝ) × (Fin s → ℝ) =>
      angularDiagLift p.1 (fun c => 1 - (p.2 c)⁻¹) a b) :=
  by
  have he : ∀ k : Fin s, Measurable fun p : (Fin s → Fin d → ℝ) × (Fin s → ℝ) =>
      1 - (p.2 k)⁻¹ := by
    intro k
    have h1 : Measurable fun p : (Fin s → Fin d → ℝ) × (Fin s → ℝ) => p.2 k :=
      (measurable_pi_apply k).comp measurable_snd
    exact measurable_const.sub h1.inv
  exact u9_measurable_angularDiagLift_gen (Ω := (Fin s → Fin d → ℝ) × (Fin s → ℝ))
    (θ := fun p => p.1) (e := fun p c => 1 - (p.2 c)⁻¹) measurable_fst he a b

end EllipsoidFitting.Graph.RemainingScaffold
