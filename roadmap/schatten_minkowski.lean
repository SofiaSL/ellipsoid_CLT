import graph.gram_positive_rank_one_decomposition
import linalg.psd
import Mathlib

/-!
# Schatten minkowski

This module collects the following parts, each in its own section:

- `projection_woodbury`: The Woodbury form of `ΠI` and the trace/traceless split of `Π^⊥I`
- `schatten_minkowski`: Minkowski for even trace powers of real symmetric matrices
-/

/-! ## `projection_woodbury` -/

section

/-! # The Woodbury form of `ΠI` and the trace/traceless split of `Π^⊥I`

Companion of `graph/woodbury_seed.lean`, which gives `calR = 𝓛*M⁻¹η` in terms of
`a = A⁻¹𝟙 = woodburyOneVector` and `b = A⁻¹η = woodburyEtaVector` (`A` the centered Gram matrix,
`η = ‖vᵢ‖² − 1`, `r, s, u` the Woodbury scalars, `D = s² − ru`):

    M⁻¹η        = D⁻¹ ((r+s) b − (u+s) a)                      (woodbury_seed)
    M⁻¹(𝟙 + η)  = D⁻¹ (s b − u a)                              (here)
    M⁻¹𝟙        = D⁻¹ (s a − r b)                              (here, the difference)

so `ΠI = calR + 𝓛*M⁻¹𝟙` and `Π^⊥I = (I − calR) − 𝓛*M⁻¹𝟙`, all in the same two lifted vectors. Everything
here is proved; it uses the dot products and traces of `graph/woodbury_seed.lean`. -/

open Matrix
open scoped BigOperators

namespace EllipsoidFitting

variable {d m : ℕ}

/-- `M⁻¹(𝟙 + η) = D⁻¹ (s A⁻¹η − u A⁻¹𝟙)`, as a vector. -/
noncomputable def woodburyDual (v : Fin m → Fin d → ℝ) : Fin m → ℝ :=
  (woodburyS v ^ 2 - woodburyR v * woodburyU v)⁻¹ •
    (woodburyS v • woodburyEtaVector v - woodburyU v • woodburyOneVector v)

/-- `M w = 𝟙 + η`. -/
theorem gramMatrix_mulVec_woodburyDual (hd : d ≠ 0) (v : Fin m → Fin d → ℝ)
    (hA : IsUnit (centeredGram v).det)
    (hD : woodburyS v ^ 2 - woodburyR v * woodburyU v ≠ 0) :
    gramMatrix v *ᵥ woodburyDual v = (fun _ => (1 : ℝ)) + eta v := by
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  rw [gramMatrix_eq_centeredGram_add hd]
  have hp := woodbury_one_dot_one hd v
  have hq := woodbury_one_dot_eta hd v
  have hq' := woodbury_eta_dot_one hd v
  have ht := woodbury_eta_dot_eta hd v
  set A := centeredGram v with hAdef
  set Ai := A⁻¹ with hAidef
  set e : Fin m → ℝ := fun _ => 1 with he
  set η := eta v with hη
  set a := woodburyOneVector v with ha
  set b := woodburyEtaVector v with hb
  have hJ : (Matrix.of fun _ => e : Matrix (Fin m) (Fin m) ℝ) = vecMulVec e e := by
    ext i j; simp [vecMulVec_apply, e]
  have hAAi : A * Ai = 1 := mul_nonsing_inv A hA
  have hAa : A *ᵥ a = e := by rw [ha, woodburyOneVector, mulVec_mulVec, hAAi, one_mulVec]
  have hAb : A *ᵥ b = η := by rw [hb, woodburyEtaVector, mulVec_mulVec, hAAi, one_mulVec]
  unfold woodburyDual
  rw [← ha, ← hb]
  clear_value a b
  generalize woodburyR v = r at *
  generalize woodburyS v = s at *
  generalize woodburyU v = u at *
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, hJ, vecMulVec_mulVec, mulVec_smul, mulVec_sub,
    hAa, hAb, hq, hp, hq', ht, op_smul_eq_smul]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  field_simp
  ring

/-- **The Woodbury form of `M⁻¹(𝟙 + η)`.** -/
theorem gramMatrix_inv_mulVec_one_add_eta (hd : d ≠ 0) (v : Fin m → Fin d → ℝ)
    (hA : IsUnit (centeredGram v).det)
    (hD : woodburyS v ^ 2 - woodburyR v * woodburyU v ≠ 0) :
    (gramMatrix v)⁻¹ *ᵥ ((fun _ => (1 : ℝ)) + eta v) = woodburyDual v := by
  have hM := isUnit_gramMatrix_det_of_woodbury hd v hA hD
  rw [← gramMatrix_mulVec_woodburyDual hd v hA hD, mulVec_mulVec,
    nonsing_inv_mul _ hM, one_mulVec]

/-- **The Woodbury form of `M⁻¹𝟙`**: `D⁻¹ (s A⁻¹𝟙 − r A⁻¹η)`. -/
theorem gramMatrix_inv_mulVec_one (hd : d ≠ 0) (v : Fin m → Fin d → ℝ)
    (hA : IsUnit (centeredGram v).det)
    (hD : woodburyS v ^ 2 - woodburyR v * woodburyU v ≠ 0) :
    (gramMatrix v)⁻¹ *ᵥ (fun _ => (1 : ℝ)) =
      (woodburyS v ^ 2 - woodburyR v * woodburyU v)⁻¹ •
        (woodburyS v • woodburyOneVector v - woodburyR v • woodburyEtaVector v) := by
  have h1 := gramMatrix_inv_mulVec_one_add_eta hd v hA hD
  have h2 := gramMatrix_inv_mulVec_eta_eq_joint_woodbury hd v hA hD
  rw [mulVec_add, h2] at h1
  unfold woodburyDual at h1
  ext i
  have := congrFun h1 i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at this ⊢
  linear_combination this

/-- `ΠI = calR + 𝓛*M⁻¹𝟙`. -/
theorem projS_one_eq_calR_add (v : Fin m → Fin d → ℝ) :
    projS v 1 = calR v + liftMap v ((gramMatrix v)⁻¹ *ᵥ (fun _ => (1 : ℝ))) := by
  rw [projS_apply, calR, ← map_add, ← mulVec_add]
  congr 2
  ext i; simp [eta]

/-- **`ΠI` in Woodbury form**: `ΠI = 𝓛*[D⁻¹ (s A⁻¹η − u A⁻¹𝟙)]`. -/
theorem projS_one_eq_woodbury (hd : d ≠ 0) (v : Fin m → Fin d → ℝ)
    (hA : IsUnit (centeredGram v).det)
    (hD : woodburyS v ^ 2 - woodburyR v * woodburyU v ≠ 0) :
    projS v 1 = liftMap v (woodburyDual v) := by
  have : constraintMap v 1 = (fun _ => (1 : ℝ)) + eta v := by ext i; simp [eta]
  rw [projS_apply, this, gramMatrix_inv_mulVec_one_add_eta hd v hA hD]

/-- `Tr(ΠI) = d (1 + u/D)`. -/
theorem trace_projS_one (hd : d ≠ 0) (v : Fin m → Fin d → ℝ) (hA : IsUnit (centeredGram v).det)
    (hD : woodburyS v ^ 2 - woodburyR v * woodburyU v ≠ 0) :
    (projS v 1).trace =
      d * (1 + woodburyU v / (woodburyS v ^ 2 - woodburyR v * woodburyU v)) := by
  rw [projS_one_eq_woodbury hd v hA hD]
  unfold woodburyDual
  simp only [map_smul, map_sub, Matrix.trace_smul, Matrix.trace_sub, smul_eq_mul,
    woodbury_lift_eta_trace hd v, woodbury_lift_one_trace hd v]
  field_simp
  ring

/-- `Tr(Π^⊥I) = −d u / D`. -/
theorem trace_projPerp_one (hd : d ≠ 0) (v : Fin m → Fin d → ℝ) (hA : IsUnit (centeredGram v).det)
    (hD : woodburyS v ^ 2 - woodburyR v * woodburyU v ≠ 0) :
    (projPerp v 1).trace =
      -(d * woodburyU v / (woodburyS v ^ 2 - woodburyR v * woodburyU v)) := by
  rw [projPerp_apply, Matrix.trace_sub, trace_projS_one hd v hA hD, Matrix.trace_one,
    Fintype.card_fin]
  field_simp
  ring

/-- `‖Π^⊥I‖_F² = −d u / D`. -/
theorem frobInner_projPerp_one (hd : d ≠ 0) (v : Fin m → Fin d → ℝ)
    (hA : IsUnit (centeredGram v).det)
    (hD : woodburyS v ^ 2 - woodburyR v * woodburyU v ≠ 0) :
    frobInner (projPerp v 1) (projPerp v 1) =
      -(d * woodburyU v / (woodburyS v ^ 2 - woodburyR v * woodburyU v)) := by
  have hM := isUnit_gramMatrix_det_of_woodbury hd v hA hD
  have h := frobInner_projS_one_one v hM
  rw [frobInner_one_right, trace_projS_one hd v hA hD, mul_add, mul_one, ← mul_div_assoc] at h
  linarith

/-- The traceless part of `Π^⊥I`, in Woodbury form:
`T = ((D + u)/D) I − 𝓛*[D⁻¹ (s A⁻¹η − u A⁻¹𝟙)]`. -/
noncomputable def tracelessPart (v : Fin m → Fin d → ℝ) : Mat d :=
  ((woodburyS v ^ 2 - woodburyR v * woodburyU v + woodburyU v) /
      (woodburyS v ^ 2 - woodburyR v * woodburyU v)) • (1 : Mat d) - liftMap v (woodburyDual v)

/-- **The split.** `Π^⊥I = −(u/D) I + T` with `T` traceless and `‖Π^⊥I‖_F² = −d u/D`. -/
theorem projPerp_one_eq_split (hd : d ≠ 0) (v : Fin m → Fin d → ℝ)
    (hA : IsUnit (centeredGram v).det)
    (hD : woodburyS v ^ 2 - woodburyR v * woodburyU v ≠ 0) :
    projPerp v 1 = (-(woodburyU v / (woodburyS v ^ 2 - woodburyR v * woodburyU v))) • (1 : Mat d) +
      tracelessPart v := by
  rw [projPerp_apply, projS_one_eq_woodbury hd v hA hD, tracelessPart]
  have : (woodburyS v ^ 2 - woodburyR v * woodburyU v + woodburyU v) /
      (woodburyS v ^ 2 - woodburyR v * woodburyU v) =
      1 + woodburyU v / (woodburyS v ^ 2 - woodburyR v * woodburyU v) := by field_simp
  rw [this, add_smul, one_smul, neg_smul]
  abel

theorem trace_tracelessPart (hd : d ≠ 0) (v : Fin m → Fin d → ℝ)
    (hA : IsUnit (centeredGram v).det)
    (hD : woodburyS v ^ 2 - woodburyR v * woodburyU v ≠ 0) :
    (tracelessPart v).trace = 0 := by
  have h := congrArg Matrix.trace (projPerp_one_eq_split hd v hA hD)
  rw [trace_projPerp_one hd v hA hD, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, smul_eq_mul] at h
  have e : -(d * woodburyU v / (woodburyS v ^ 2 - woodburyR v * woodburyU v)) =
      -(woodburyU v / (woodburyS v ^ 2 - woodburyR v * woodburyU v)) * d := by ring
  linarith

/-! ### The two lifted inverse terms are determined by `calR` and `ΠI` -/

/-- `ΠI` as the lift of `woodburyDual`, written in the two lifted inverse terms. -/
theorem projS_one_eq_lifts (hd : d ≠ 0) (v : Fin m → Fin d → ℝ)
    (hA : IsUnit (centeredGram v).det)
    (hD : woodburyS v ^ 2 - woodburyR v * woodburyU v ≠ 0) :
    projS v 1 = (woodburyS v ^ 2 - woodburyR v * woodburyU v)⁻¹ •
      (woodburyS v • liftMap v (woodburyEtaVector v) - woodburyU v • liftMap v (woodburyOneVector v)) := by
  rw [projS_one_eq_woodbury hd v hA hD]
  unfold woodburyDual
  simp only [map_smul, map_sub]

/-- **Inversion of the 2×2 system** (determinant `D`): `𝓛*A⁻¹η = (u+s) ΠI − u calR`. -/
theorem lift_etaVector_eq (hd : d ≠ 0) (v : Fin m → Fin d → ℝ)
    (hA : IsUnit (centeredGram v).det)
    (hD : woodburyS v ^ 2 - woodburyR v * woodburyU v ≠ 0) :
    liftMap v (woodburyEtaVector v) =
      (woodburyU v + woodburyS v) • projS v 1 - woodburyU v • calR v := by
  rw [projS_one_eq_lifts hd v hA hD, calR_eq_joint_woodbury hd v hA hD]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  have hDD := inv_mul_cancel₀ hD
  generalize (liftMap v (woodburyEtaVector v)) i j = y
  generalize (liftMap v (woodburyOneVector v)) i j = x
  linear_combination (-y) * hDD

/-- `𝓛*A⁻¹𝟙 = (r+s) ΠI − s calR`. -/
theorem lift_oneVector_eq (hd : d ≠ 0) (v : Fin m → Fin d → ℝ)
    (hA : IsUnit (centeredGram v).det)
    (hD : woodburyS v ^ 2 - woodburyR v * woodburyU v ≠ 0) :
    liftMap v (woodburyOneVector v) =
      (woodburyR v + woodburyS v) • projS v 1 - woodburyS v • calR v := by
  rw [projS_one_eq_lifts hd v hA hD, calR_eq_joint_woodbury hd v hA hD]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  have hDD := inv_mul_cancel₀ hD
  generalize (liftMap v (woodburyEtaVector v)) i j = y
  generalize (liftMap v (woodburyOneVector v)) i j = x
  linear_combination (-x) * hDD

end EllipsoidFitting

end

/-! ## `schatten_minkowski` -/

section

/-! # Minkowski for even trace powers of real symmetric matrices

`tr (A + B)^(2p) ≤ 2^(2p-1) (tr A^(2p) + tr B^(2p))`. It follows from Klein's inequality
`tr A^N − tr C^N ≥ N tr C^(N-1)(A − C)` for even `N`, applied at the midpoint `C = (A + B)/2`. -/

open Matrix
open scoped BigOperators

namespace EllipsoidFitting.Roadmap

section klein

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Tangent-line inequality for an even power. -/
theorem tangent_even {N : ℕ} (hN : Even N) (x y : ℝ) :
    (N : ℝ) * y ^ (N - 1) * (x - y) ≤ x ^ N - y ^ N := by
  have hN0 : N ≠ 0 ∨ N = 0 := by omega
  rcases hN0 with hN0 | rfl
  · by_cases hy : y = 0
    · subst hy
      have h1 : N - 1 ≠ 0 := by
        obtain ⟨k, hk⟩ := hN; omega
      simp [zero_pow h1, zero_pow hN0, hN.pow_nonneg]
    · have hyN : 0 < y ^ N := hN.pow_pos hy
      set t := x / y with ht
      have hx : x = t * y := by rw [ht]; field_simp
      have habs : (1 + (|t| - 1)) ^ N ≥ 1 + (N : ℝ) * (|t| - 1) :=
        one_add_mul_le_pow (by linarith [abs_nonneg t]) N
      have htN : t ^ N = |t| ^ N := (hN.pow_abs t).symm
      have hle : (N : ℝ) * (t - 1) ≤ (N : ℝ) * (|t| - 1) :=
        mul_le_mul_of_nonneg_left (by linarith [le_abs_self t]) (Nat.cast_nonneg N)
      have key : (N : ℝ) * (t - 1) ≤ t ^ N - 1 := by
        rw [htN]; simp only [add_sub_cancel] at habs; linarith
      have e1 : x ^ N - y ^ N = y ^ N * (t ^ N - 1) := by rw [hx, mul_pow]; ring
      have e2 : (N : ℝ) * y ^ (N - 1) * (x - y) = y ^ N * ((N : ℝ) * (t - 1)) := by
        have : y ^ N = y ^ (N - 1) * y := by rw [← pow_succ]; congr 1; omega
        rw [this, hx]; ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_left key hyN.le
  · simp

/-- Real symmetric matrices are orthogonally diagonalizable. -/
theorem exists_orth_diag {A : Matrix n n ℝ} (hA : A.IsSymm) :
    ∃ (U : Matrix n n ℝ) (l : n → ℝ), U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧ A = U * diagonal l * Uᵀ := by
  have hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  refine ⟨hH.eigenvectorUnitary, hH.eigenvalues, ?_, ?_, ?_⟩
  · have := Unitary.coe_mul_star_self hH.eigenvectorUnitary
    simpa [Matrix.star_eq_conjTranspose] using this
  · have := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    simpa [Matrix.star_eq_conjTranspose] using this
  · have := hH.spectral_theorem
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using this

theorem pow_orth_diag {U : Matrix n n ℝ} (h : Uᵀ * U = 1) (l : n → ℝ) (k : ℕ) :
    (U * diagonal l * Uᵀ) ^ k = U * diagonal (l ^ k) * Uᵀ := by
  induction k with
  | zero =>
    have h' : U * Uᵀ = 1 := mul_eq_one_comm.mp h
    simp [h']
  | succ k ih =>
    rw [pow_succ, ih]
    calc U * diagonal (l ^ k) * Uᵀ * (U * diagonal l * Uᵀ)
        = U * diagonal (l ^ k) * (Uᵀ * U) * diagonal l * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [h, Matrix.mul_one, Matrix.mul_assoc U, diagonal_mul_diagonal, pow_succ]
          rfl

theorem trace_orth_diag (V U : Matrix n n ℝ) (d1 d2 : n → ℝ) :
    (V * diagonal d1 * Vᵀ * (U * diagonal d2 * Uᵀ)).trace =
      ∑ j, ∑ i, ((Vᵀ * U) j i) ^ 2 * d1 j * d2 i := by
  have h1 : (V * diagonal d1 * Vᵀ * (U * diagonal d2 * Uᵀ)).trace =
      (diagonal d1 * (Vᵀ * U) * diagonal d2 * (Uᵀ * V)).trace := by
    calc _ = (V * (diagonal d1 * Vᵀ * (U * diagonal d2 * Uᵀ))).trace := by
          simp only [Matrix.mul_assoc]
      _ = ((diagonal d1 * Vᵀ * (U * diagonal d2 * Uᵀ)) * V).trace := trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [h1]
  have h2 : Uᵀ * V = (Vᵀ * U)ᵀ := by simp [Matrix.transpose_mul]
  rw [h2]
  generalize Vᵀ * U = W
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, diagonal_apply, Matrix.transpose_apply,
    mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Klein's inequality for an even power. -/
theorem klein_even {A C : Matrix n n ℝ} (hA : A.IsSymm) (hC : C.IsSymm) {N : ℕ} (hN : Even N)
    (hN0 : N ≠ 0) :
    (N : ℝ) * (C ^ (N - 1) * (A - C)).trace ≤ (A ^ N).trace - (C ^ N).trace := by
  obtain ⟨U, l, hU1, hU2, rfl⟩ := exists_orth_diag hA
  obtain ⟨V, μ, hV1, hV2, rfl⟩ := exists_orth_diag hC
  have hpow : ∀ x : ℝ, x ^ N = x ^ (N - 1) * x := fun x => by
    rw [← pow_succ]; congr 1; omega
  have e1 : ((V * diagonal μ * Vᵀ) ^ (N - 1) * (U * diagonal l * Uᵀ)).trace =
      ∑ j, ∑ i, ((Vᵀ * U) j i) ^ 2 * μ j ^ (N - 1) * l i := by
    rw [pow_orth_diag hV2, trace_orth_diag]; rfl
  have e2 : ((V * diagonal μ * Vᵀ) ^ N).trace = ∑ j, ∑ i, ((Vᵀ * U) j i) ^ 2 * μ j ^ N * 1 := by
    have : (V * diagonal μ * Vᵀ) ^ N = V * diagonal (μ ^ N) * Vᵀ * (U * diagonal (fun _ => (1 : ℝ)) * Uᵀ) := by
      rw [pow_orth_diag hV2]
      have : U * diagonal (fun _ => (1 : ℝ)) * Uᵀ = 1 := by
        rw [show (diagonal fun _ : n => (1 : ℝ)) = 1 from rfl, Matrix.mul_one, hU1]
      rw [this, Matrix.mul_one]
    rw [this, trace_orth_diag]; rfl
  have e3 : ((U * diagonal l * Uᵀ) ^ N).trace = ∑ j, ∑ i, ((Vᵀ * U) j i) ^ 2 * 1 * l i ^ N := by
    have : (U * diagonal l * Uᵀ) ^ N = V * diagonal (fun _ => (1 : ℝ)) * Vᵀ * (U * diagonal (l ^ N) * Uᵀ) := by
      rw [pow_orth_diag hU2]
      have : V * diagonal (fun _ => (1 : ℝ)) * Vᵀ = 1 := by
        rw [show (diagonal fun _ : n => (1 : ℝ)) = 1 from rfl, Matrix.mul_one, hV1]
      rw [this, Matrix.one_mul]
    rw [this, trace_orth_diag]; rfl
  have hsplit : ((V * diagonal μ * Vᵀ) ^ (N - 1) * (U * diagonal l * Uᵀ - V * diagonal μ * Vᵀ)).trace =
      ((V * diagonal μ * Vᵀ) ^ (N - 1) * (U * diagonal l * Uᵀ)).trace -
        ((V * diagonal μ * Vᵀ) ^ N).trace := by
    rw [Matrix.mul_sub, Matrix.trace_sub, ← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hN0)]
  have hnn : 0 ≤ ∑ j, ∑ i, ((Vᵀ * U) j i) ^ 2 *
      (l i ^ N - μ j ^ N - (N : ℝ) * μ j ^ (N - 1) * (l i - μ j)) :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ =>
      mul_nonneg (sq_nonneg _) (by linarith [tangent_even hN (l i) (μ j)])
  rw [hsplit, e1, e2, e3]
  have hexp : ∑ j, ∑ i, ((Vᵀ * U) j i) ^ 2 *
      (l i ^ N - μ j ^ N - (N : ℝ) * μ j ^ (N - 1) * (l i - μ j)) =
      (∑ j, ∑ i, ((Vᵀ * U) j i) ^ 2 * 1 * l i ^ N) - (∑ j, ∑ i, ((Vᵀ * U) j i) ^ 2 * μ j ^ N * 1) -
        (N : ℝ) * ((∑ j, ∑ i, ((Vᵀ * U) j i) ^ 2 * μ j ^ (N - 1) * l i) -
          ∑ j, ∑ i, ((Vᵀ * U) j i) ^ 2 * μ j ^ N * 1) := by
    simp only [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [hpow (μ j)]; ring
  linarith [hexp, hnn]

theorem trace_even_pow_nonneg {A : Matrix n n ℝ} (hA : A.IsSymm) {N : ℕ} (hN : Even N) :
    0 ≤ (A ^ N).trace := by
  obtain ⟨U, l, hU1, hU2, rfl⟩ := exists_orth_diag hA
  rw [pow_orth_diag hU2, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU2, Matrix.one_mul,
    Matrix.trace_diagonal]
  exact Finset.sum_nonneg fun i _ => hN.pow_nonneg _

/-- **Minkowski for even trace powers**: `tr (A+B)^N ≤ 2^(N-1) (tr A^N + tr B^N)`. -/
theorem trace_pow_add_le {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm) {N : ℕ}
    (hN : Even N) (hN0 : N ≠ 0) :
    ((A + B) ^ N).trace ≤ 2 ^ (N - 1) * ((A ^ N).trace + (B ^ N).trace) := by
  set C : Matrix n n ℝ := (1 / 2 : ℝ) • (A + B) with hCdef
  have hC : C.IsSymm := by
    simp only [hCdef, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_add, hA.eq, hB.eq]
  have h1 := klein_even hA hC hN hN0
  have h2 := klein_even hB hC hN hN0
  have hsum : (C ^ (N - 1) * (A - C)).trace + (C ^ (N - 1) * (B - C)).trace = 0 := by
    rw [← Matrix.trace_add, ← Matrix.mul_add]
    have : A - C + (B - C) = 0 := by
      simp only [hCdef]; module
    rw [this]; simp
  have hCN : (C ^ N).trace = (1 / 2 : ℝ) ^ N * ((A + B) ^ N).trace := by
    rw [hCdef, smul_pow, Matrix.trace_smul, smul_eq_mul]
  have key : 2 * (C ^ N).trace ≤ (A ^ N).trace + (B ^ N).trace := by
    have hN' : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    nlinarith [h1, h2, hsum]
  rw [hCN] at key
  have hp : (0 : ℝ) < 2 ^ (N - 1) := by positivity
  have e : (2 : ℝ) * (1 / 2) ^ N * 2 ^ (N - 1) = 1 := by
    obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
    simp only [Nat.add_sub_cancel, one_div, inv_pow, pow_succ]
    field_simp
  have := mul_le_mul_of_nonneg_left key hp.le
  have e2 : 2 ^ (N - 1) * (2 * ((1 / 2 : ℝ) ^ N * ((A + B) ^ N).trace)) = ((A + B) ^ N).trace := by
    calc _ = (2 * (1 / 2 : ℝ) ^ N * 2 ^ (N - 1)) * ((A + B) ^ N).trace := by ring
      _ = _ := by rw [e, one_mul]
  linarith [this, e2]

end klein

end EllipsoidFitting.Roadmap

end
