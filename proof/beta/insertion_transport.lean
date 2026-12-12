import graph.offdiag.schur.inverse.polynomial
import proof.offdiag_jacobi_series
import proof.vertical.long_single_initial_used_source_moment

/-!
# Insertion transport

This module collects the following parts, each in its own section:

- `insertion_algebra`: The trace-free insertion `𝓘 X = A (T Tᵀ L X)` and its Frobenius bound
- `insertion_transport`: Frobenius transport and the exact inverse-insertion receiver
-/

/-! ## `insertion_algebra` -/

section

/-!
# The trace-free insertion `𝓘 X = A (T Tᵀ L X)` and its Frobenius bound

Notation: `L = constraintMap v`, `A = offdiagLift v`, `G = offdiagGram v`,
`Π = offdiagInverseProjection v = A G⁻¹ L`, `H₂ = centeredSquareCoordinates v` (the `m × d` matrix
with entries `h₂(v_{ra}) = v_{ra}² − 1/d`), and `T = traceFreeDiagonalCoordinates v`, with entries
`v_{ra}² − ‖v_r‖²/d`. For `d ≠ 0`, `T = H₂ P_⊥`, where
`P_⊥ = I − d⁻¹ 𝟙𝟙ᵀ = diagonalCoordinateProjector d` is the orthogonal projector onto the sum-zero
coordinates. The trace-free insertion is `𝓘 X = traceFreeInsertion v X = A (T Tᵀ L X)`. We prove:

* `traceFreeDiagonalCoordinates_mul_transpose`: `T Tᵀ = T H₂ᵀ`, since `P_⊥` is symmetric and
  idempotent;
* `traceFreeInsertion_eq`: hence `𝓘 X = A (T (H₂ᵀ L X))`, so every estimate of `𝓘 X` only needs
  the vector `H₂ᵀ L X`, the diagonal of `𝒟₀ X = Diag(H₂ᵀ L X)`, with no projector `P_⊥` on it;
* `traceFreeInsertion_offdiagInverseProjection`: `𝓘 Π = 𝓘` when `G` is invertible, because
  `L Π = L`;
* `frobInner_traceFreeInsertion_le`: on the MP window (`QFBound (G − (1 + γ) I) (2.002 √γ)`,
  `1/4 ≤ γ ≤ 3/4`) and the H2 gate `‖H₂ᵀ H₂‖ ≤ 2` (operator norm),
  `‖𝓘 X‖_F² ≤ 8 ‖H₂ᵀ L X‖²`, from `‖A w‖_F² ≤ 4 ‖w‖²` on the window and `‖T‖² ≤ 2` on the gate.

None of these assumes `d ≠ 0`: for `d = 0`, `T` and `H₂` have no columns, so `T Tᵀ = T H₂ᵀ = 0`,
and both sides of the Frobenius bound are `0`.
-/

open Matrix Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.BetaInsertion

open CompressedLiftGram

variable {d m : ℕ}

/-- `T Tᵀ = T H₂ᵀ`: for `d ≠ 0`, `T = H₂ P_⊥` with `P_⊥` an orthogonal projector, and for `d = 0`
both sides are `0`. -/
theorem traceFreeDiagonalCoordinates_mul_transpose (v : Fin m → Fin d → ℝ) :
    traceFreeDiagonalCoordinates v * (traceFreeDiagonalCoordinates v)ᵀ =
      traceFreeDiagonalCoordinates v * (centeredSquareCoordinates v)ᵀ := by
  rcases eq_or_ne d 0 with rfl | hd
  · ext i j
    simp [Matrix.mul_apply]
  rw [traceFreeDiagonalCoordinates_eq_centered_mul_projector hd, Matrix.transpose_mul,
    (diagonalCoordinateProjector_isSymm d).eq, Matrix.mul_assoc,
    ← Matrix.mul_assoc (diagonalCoordinateProjector d), diagonalCoordinateProjector_sq hd,
    Matrix.mul_assoc]

/-- The trace-free insertion `𝓘 X = A (T Tᵀ L X)`. -/
noncomputable def traceFreeInsertion (v : Fin m → Fin d → ℝ) (X : Mat d) : Mat d :=
  offdiagLift v ((traceFreeDiagonalCoordinates v * (traceFreeDiagonalCoordinates v)ᵀ) *ᵥ
    constraintMap v X)

/-- `𝓘 X = A (T (H₂ᵀ L X))`: the insertion only sees the vector `H₂ᵀ L X`. -/
theorem traceFreeInsertion_eq (v : Fin m → Fin d → ℝ) (X : Mat d) :
    traceFreeInsertion v X =
      offdiagLift v (traceFreeDiagonalCoordinates v *ᵥ
        ((centeredSquareCoordinates v)ᵀ *ᵥ constraintMap v X)) := by
  rw [traceFreeInsertion, traceFreeDiagonalCoordinates_mul_transpose, Matrix.mulVec_mulVec]

/-- `𝓘 Π = 𝓘` when the offdiagonal Gram matrix `G` is invertible (`L Π = L`). -/
theorem traceFreeInsertion_offdiagInverseProjection (v : Fin m → Fin d → ℝ)
    (hG : IsUnit (offdiagGram v).det) (X : Mat d) :
    traceFreeInsertion v (offdiagInverseProjection v X) = traceFreeInsertion v X := by
  simp only [traceFreeInsertion, offdiagInverseProjection_constraintMap v hG]

/-- The Euclidean operator norm of a real matrix equals that of its transpose. -/
private theorem l2_opNorm_transpose {r c : ℕ} (B : Matrix (Fin r) (Fin c) ℝ) :
    ‖Bᵀ‖ = ‖B‖ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.l2_opNorm_conjTranspose B

/-- For `1/4 ≤ γ ≤ 3/4`, on the MP window `QFBound (G − (1 + γ) I) (2.002 √γ)` and the H2 gate
`‖H₂ᵀ H₂‖ ≤ 2` (operator norm), `‖𝓘 X‖_F² ≤ 8 ‖H₂ᵀ L X‖²`. -/
theorem frobInner_traceFreeInsertion_le (v : Fin m → Fin d → ℝ) {γ : ℝ}
    (hγ0 : 1 / 4 ≤ γ) (hγ1 : γ ≤ 3 / 4)
    (hG : QFBound (offdiagGram v - (1 + γ) • (1 : Mat m)) (2 * Real.sqrt γ * (1001 / 1000 : ℝ)))
    (hH2 : ‖H2Covariance.h2Gram v‖ ≤ 2) (X : Mat d) :
    frobInner (traceFreeInsertion v X) (traceFreeInsertion v X) ≤
      8 * (((centeredSquareCoordinates v)ᵀ *ᵥ constraintMap v X) ⬝ᵥ
        ((centeredSquareCoordinates v)ᵀ *ᵥ constraintMap v X)) := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp [frobInner_eq_sum, dotProduct]
  rw [traceFreeInsertion_eq]
  set z := (centeredSquareCoordinates v)ᵀ *ᵥ constraintMap v X
  have hT : ‖traceFreeDiagonalCoordinates v‖ ^ 2 ≤ 2 := by
    simpa only [l2_opNorm_transpose] using
      traceFreeDiagonalCoordinates_transpose_norm_sq_le_two_of_h2 hd v hH2
  have hz : 0 ≤ z ⬝ᵥ z := by simpa using dotProduct_star_self_nonneg z
  calc
    _ ≤ 4 * ((traceFreeDiagonalCoordinates v *ᵥ z) ⬝ᵥ (traceFreeDiagonalCoordinates v *ᵥ z)) :=
        offdiagLift_frob_le_of_mp_window v hγ0 hγ1 hG _
    _ ≤ 4 * (‖traceFreeDiagonalCoordinates v‖ ^ 2 * (z ⬝ᵥ z)) :=
        mul_le_mul_of_nonneg_left (rectangular_mulVec_energy_le_l2_opNorm _ _) (by norm_num)
    _ ≤ 4 * (2 * (z ⬝ᵥ z)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hT hz) (by norm_num)
    _ = 8 * (z ⬝ᵥ z) := by ring

end EllipsoidFitting.Graph.BetaInsertion

end

/-! ## `insertion_transport` -/

section

/-!
# Frobenius transport and the exact inverse-insertion receiver

This module extends the pilot without changing its statements. On the original
MP window and H2 gate, the trace-free insertion transports Frobenius radius by
the fixed factor `8` on zero-diagonal inputs. The generic inverse-insertion
receiver is exactly `𝓡 𝓘 𝓡`, with its literal sample-coordinate formula proved.
-/

open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.BetaInsertion

open CompressedLiftGram JacobiKernel ProperRecursion VerticalLongNormalOccupied WrapTelescope

variable {d m : ℕ}

/-- The pilot insertion is linear in its matrix input. -/
noncomputable def traceFreeInsertionLinearMap (v : Fin m → Fin d → ℝ) :
    Mat d →ₗ[ℝ] Mat d :=
  (offdiagLift v).comp ((Matrix.mulVecLin
    (traceFreeDiagonalCoordinates v * (traceFreeDiagonalCoordinates v)ᵀ)).comp (constraintMap v))

@[simp] theorem traceFreeInsertionLinearMap_apply (v : Fin m → Fin d → ℝ) (X : Mat d) :
    traceFreeInsertionLinearMap v X = traceFreeInsertion v X := rfl

theorem traceFreeInsertion_sub (v : Fin m → Fin d → ℝ) (X Y : Mat d) :
    traceFreeInsertion v (X - Y) = traceFreeInsertion v X - traceFreeInsertion v Y :=
  (traceFreeInsertionLinearMap v).map_sub X Y

theorem traceFreeInsertion_sub_offdiagInverseProjection (v : Fin m → Fin d → ℝ)
    (hG : IsUnit (offdiagGram v).det) (X : Mat d) :
    traceFreeInsertion v (X - offdiagInverseProjection v X) = 0 := by
  rw [traceFreeInsertion_sub, traceFreeInsertion_offdiagInverseProjection v hG, sub_self]

theorem traceFreeInsertion_isSymm (v : Fin m → Fin d → ℝ) (X : Mat d) :
    (traceFreeInsertion v X).IsSymm := offdiagLift_isSymm v _

theorem traceFreeInsertion_offDiag (v : Fin m → Fin d → ℝ) (X : Mat d) :
    offdiagProjection d (traceFreeInsertion v X) = traceFreeInsertion v X :=
  offdiagProjection_idempotent _

/-- Full Frobenius energy transport on a zero-diagonal input. No source
operator-norm gate and no positive-dimension hypothesis are needed. -/
theorem frobInner_traceFreeInsertion_le_frob (v : Fin m → Fin d → ℝ) {γ : ℝ}
    (hγ0 : 1 / 4 ≤ γ) (hγ1 : γ ≤ 3 / 4)
    (hG : QFBound (offdiagGram v - (1 + γ) • (1 : Mat m))
      (2 * Real.sqrt γ * (1001 / 1000 : ℝ)))
    (hH2 : ‖H2Covariance.h2Gram v‖ ≤ 2) (X : Mat d)
    (hX : offdiagProjection d X = X) :
    frobInner (traceFreeInsertion v X) (traceFreeInsertion v X) ≤ 64 * frobInner X X := by
  have hN : ‖(centeredSquareCoordinates v)ᵀ‖ ^ 2 ≤ 2 := by
    rw [realMatrix_l2_opNorm_transpose, ← realMatrix_l2_opNorm_transpose_mul_self]
    exact hH2
  have hw : 0 ≤ constraintMap v X ⬝ᵥ constraintMap v X := by
    simpa using dotProduct_star_self_nonneg (constraintMap v X)
  have hZ : ((centeredSquareCoordinates v)ᵀ *ᵥ constraintMap v X) ⬝ᵥ
      ((centeredSquareCoordinates v)ᵀ *ᵥ constraintMap v X) ≤
        2 * (constraintMap v X ⬝ᵥ constraintMap v X) :=
    (rectangular_mulVec_energy_le_l2_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right hN hw)
  have hL := constraintMap_energy_le_frob_of_mp_window v hγ0 hγ1 hG X hX
  have hI := frobInner_traceFreeInsertion_le v hγ0 hγ1 hG hH2 X
  nlinarith only [hI, hZ, hL]

/-- Radius form of the full Frobenius transport, with fixed cost `8`. -/
theorem frobInner_traceFreeInsertion_le_radius (v : Fin m → Fin d → ℝ) {γ : ℝ}
    (hγ0 : 1 / 4 ≤ γ) (hγ1 : γ ≤ 3 / 4)
    (hG : QFBound (offdiagGram v - (1 + γ) • (1 : Mat m))
      (2 * Real.sqrt γ * (1001 / 1000 : ℝ)))
    (hH2 : ‖H2Covariance.h2Gram v‖ ≤ 2) {X : Mat d}
    (hX : offdiagProjection d X = X) {ρ : ℝ} (hF : frobInner X X ≤ ρ ^ 2) :
    frobInner (traceFreeInsertion v X) (traceFreeInsertion v X) ≤ (8 * ρ) ^ 2 := by
  calc
    _ ≤ 64 * frobInner X X := frobInner_traceFreeInsertion_le_frob v hγ0 hγ1 hG hH2 X hX
    _ ≤ 64 * ρ ^ 2 := mul_le_mul_of_nonneg_left hF (by norm_num)
    _ = _ := by ring

theorem qfBound_traceFreeInsertion (v : Fin m → Fin d → ℝ) {γ : ℝ}
    (hγ0 : 1 / 4 ≤ γ) (hγ1 : γ ≤ 3 / 4)
    (hG : QFBound (offdiagGram v - (1 + γ) • (1 : Mat m))
      (2 * Real.sqrt γ * (1001 / 1000 : ℝ)))
    (hH2 : ‖H2Covariance.h2Gram v‖ ≤ 2) {X : Mat d}
    (hX : offdiagProjection d X = X) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hF : frobInner X X ≤ ρ ^ 2) :
    QFBound (traceFreeInsertion v X) (8 * ρ) :=
  QFBound_of_frobInner_self_le (traceFreeInsertion_isSymm v X) (by positivity)
    (frobInner_traceFreeInsertion_le_radius v hγ0 hγ1 hG hH2 hX hF)

/-- `X2[X] = 𝓡 𝓘 𝓡 X`, at the actual sample and true Gram inverse. -/
noncomputable def inverseInsertionReceiver (v : Fin m → Fin d → ℝ) (X : Mat d) : Mat d :=
  offdiagReceiver v (traceFreeInsertion v (offdiagReceiver v X))

/-- The actual inverse-insertion receiver as a linear map, for exact finite
stem decompositions before any absolute-value or probability estimate. -/
noncomputable def inverseInsertionReceiverLinearMap (v : Fin m → Fin d → ℝ) :
    Mat d →ₗ[ℝ] Mat d :=
  let R := (offdiagLift v).comp ((Matrix.mulVecLin (offdiagGram v)⁻¹).comp
    ((Matrix.mulVecLin (offdiagGram v)⁻¹).comp (constraintMap v)))
  R.comp ((traceFreeInsertionLinearMap v).comp R)

@[simp] theorem inverseInsertionReceiverLinearMap_apply (v : Fin m → Fin d → ℝ)
    (X : Mat d) :
    inverseInsertionReceiverLinearMap v X = inverseInsertionReceiver v X := rfl

@[simp] theorem inverseInsertionReceiver_zero (v : Fin m → Fin d → ℝ) :
    inverseInsertionReceiver v 0 = 0 := (inverseInsertionReceiverLinearMap v).map_zero

theorem inverseInsertionReceiver_add (v : Fin m → Fin d → ℝ) (X Y : Mat d) :
    inverseInsertionReceiver v (X + Y) =
      inverseInsertionReceiver v X + inverseInsertionReceiver v Y :=
  (inverseInsertionReceiverLinearMap v).map_add X Y

theorem inverseInsertionReceiver_smul (v : Fin m → Fin d → ℝ) (c : ℝ) (X : Mat d) :
    inverseInsertionReceiver v (c • X) = c • inverseInsertionReceiver v X :=
  (inverseInsertionReceiverLinearMap v).map_smul c X

theorem inverseInsertionReceiver_sum (v : Fin m → Fin d → ℝ)
    {ι : Type*} (s : Finset ι) (X : ι → Mat d) :
    inverseInsertionReceiver v (∑ i ∈ s, X i) = ∑ i ∈ s, inverseInsertionReceiver v (X i) :=
  map_sum (inverseInsertionReceiverLinearMap v) X s

theorem constraintMap_offdiagReceiver (v : Fin m → Fin d → ℝ)
    (hG : IsUnit (offdiagGram v).det) (X : Mat d) :
    constraintMap v (offdiagReceiver v X) = (offdiagGram v)⁻¹ *ᵥ constraintMap v X := by
  rw [offdiagReceiver, constraintMap_offdiagLift,
    Matrix.mulVec_mulVec ((offdiagGram v)⁻¹ *ᵥ constraintMap v X)
      (offdiagGram v) (offdiagGram v)⁻¹,
    Matrix.mul_nonsing_inv _ hG, Matrix.one_mulVec]

/-- Exact sample-coordinate formula for the one-insertion inverse receiver. -/
theorem inverseInsertionReceiver_eq (v : Fin m → Fin d → ℝ)
    (hG : IsUnit (offdiagGram v).det) (X : Mat d) :
    inverseInsertionReceiver v X =
      offdiagLift v ((offdiagGram v)⁻¹ *ᵥ
        ((traceFreeDiagonalCoordinates v * (traceFreeDiagonalCoordinates v)ᵀ) *ᵥ
          ((offdiagGram v)⁻¹ *ᵥ constraintMap v X))) := by
  rw [inverseInsertionReceiver, traceFreeInsertion, offdiagReceiver_offdiagLift v hG,
    constraintMap_offdiagReceiver v hG]

/-- On an actual lift input, `X2(A f)=R(A(TTᵀ f))`. This is the fresh-stem
transport used in the exact D2 decomposition. -/
theorem inverseInsertionReceiver_offdiagLift (v : Fin m → Fin d → ℝ)
    (hG : IsUnit (offdiagGram v).det) (f : Fin m → ℝ) :
    inverseInsertionReceiver v (offdiagLift v f) =
      offdiagReceiver v (offdiagLift v
        ((traceFreeDiagonalCoordinates v * (traceFreeDiagonalCoordinates v)ᵀ) *ᵥ f)) := by
  rw [inverseInsertionReceiver_eq v hG, offdiagReceiver_offdiagLift v hG,
    constraintMap_offdiagLift,
    Matrix.mulVec_mulVec f (offdiagGram v)⁻¹ (offdiagGram v),
    Matrix.nonsing_inv_mul _ hG, Matrix.one_mulVec]

/-- Inserting the exact lift constraint gives the double-receiver form used
for the inner source expansion in the Pair decomposition. -/
theorem inverseInsertionReceiver_eq_double_receiver_liftConstraint
    (v : Fin m → Fin d → ℝ) (hG : IsUnit (offdiagGram v).det) (X : Mat d) :
    inverseInsertionReceiver v X =
      offdiagReceiver v (traceFreeInsertion v
        (offdiagReceiver v (offdiagReceiver v (offdiagLiftConstraint v X)))) := by
  rw [← offdiagInverseProjection_eq_offdiagReceiver v hG,
    offdiagReceiver_offdiagInverseProjection v hG]
  rfl

/-- The whole inverse-insertion receiver transports a zero-diagonal
Frobenius input by the fixed factors `2000`, `8`, and `2000`. -/
theorem frobInner_inverseInsertionReceiver_le_radius (v : Fin m → Fin d → ℝ) {γ : ℝ}
    (hγ0 : 1 / 4 ≤ γ) (hγ1 : γ ≤ 3 / 4)
    (hG : QFBound (offdiagGram v - (1 + γ) • (1 : Mat m))
      (2 * Real.sqrt γ * (1001 / 1000 : ℝ)))
    (hH2 : ‖H2Covariance.h2Gram v‖ ≤ 2) {X : Mat d}
    (hX : offdiagProjection d X = X) {ρ : ℝ} (hF : frobInner X X ≤ ρ ^ 2) :
    frobInner (inverseInsertionReceiver v X) (inverseInsertionReceiver v X) ≤
      (2000 * (8 * (2000 * ρ))) ^ 2 := by
  have hR := frobInner_offdiagReceiver_le v hγ0 hγ1 hG hX hF
  have hRo : offdiagProjection d (offdiagReceiver v X) = offdiagReceiver v X :=
    offdiagProjection_idempotent _
  have hI := frobInner_traceFreeInsertion_le_radius v hγ0 hγ1 hG hH2 hRo hR
  exact frobInner_offdiagReceiver_le v hγ0 hγ1 hG
    (traceFreeInsertion_offDiag v _) hI

/-- The original Pair is exactly the derivative receiver plus `𝓡 𝓘 𝓡 M_H`.
The existing definition and its source sign are preserved. -/
theorem initialDerivativeInsertion_eq_receiver_add_inverseInsertion
    (H : FramedCombination) (v : Fin m → Fin d → ℝ)
    (hG : IsUnit (offdiagGram v).det) :
    RemainingScaffold.InitialInsertion.initialDerivativeInsertion H v =
      offdiagReceiver v (offdiagLift v (sourceDerivativeInitialCoordinates H v)) +
        inverseInsertionReceiver v (evaluateFramed v H) := by
  rw [offdiagReceiver_offdiagLift v hG, inverseInsertionReceiver_eq v hG]
  rfl

end EllipsoidFitting.Graph.BetaInsertion

end
