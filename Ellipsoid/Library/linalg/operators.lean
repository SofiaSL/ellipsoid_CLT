import Mathlib

/-! # Operators -/

section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace EllipsoidFitting

variable {d m : ℕ}

/-- The constraint map `𝓛(X) = (vᵢᵀ X vᵢ)ᵢ`. -/
def constraintMap (v : Fin m → Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] (Fin m → ℝ) where
  toFun X i := v i ⬝ᵥ (X *ᵥ v i)
  map_add' X Y := by ext i; simp [add_mulVec, dotProduct_add]
  map_smul' c X := by ext i; simp [smul_mulVec, dotProduct_smul]

/-- The lift `𝓛*(w) = ∑ᵢ wᵢ vᵢ vᵢᵀ`, the adjoint of `𝓛` for the Frobenius inner product. -/
def liftMap (v : Fin m → Fin d → ℝ) : (Fin m → ℝ) →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ where
  toFun w := ∑ i, w i • vecMulVec (v i) (v i)
  map_add' w w' := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c w := by simp [Finset.smul_sum, smul_smul]

/-- The Frobenius (trace) inner product `⟨A, B⟩ = Tr(Aᵀ B)`. -/
def frobInner (A B : Matrix (Fin d) (Fin d) ℝ) : ℝ := (Aᵀ * B).trace

open Polynomial

/-- The type `Mat d` of `d × d` real matrices. -/
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

section ops
variable (v : Fin m → Fin d → ℝ)

end ops

/-- `QFBound E r`: `E` is symmetric and `|xᵀ E x| ≤ r · xᵀ x` for all `x`. For symmetric `E`
and `r ≥ 0` this is equivalent to `‖E‖_op ≤ r`. Note that for `d = 0` it holds for every `r`. -/
def QFBound {d : ℕ} (E : Mat d) (r : ℝ) : Prop :=
  E.IsSymm ∧ ∀ x : Fin d → ℝ, |x ⬝ᵥ (E *ᵥ x)| ≤ r * (x ⬝ᵥ x)

/-- `LoewnerLB A a`: `A` is symmetric and `A ⪰ a · I`, i.e. `a · xᵀx ≤ xᵀ A x` for all `x`. -/
def LoewnerLB {d : ℕ} (A : Mat d) (a : ℝ) : Prop :=
  A.IsSymm ∧ ∀ x : Fin d → ℝ, a * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x)

section witnesses
variable (v : Fin m → Fin d → ℝ)

end witnesses

end EllipsoidFitting

end

section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace EllipsoidFitting

variable {d m : ℕ}

/-- `⟨A, B⟩ = ∑ᵢⱼ Aᵢⱼ Bᵢⱼ`. -/
theorem frobInner_eq_sum (A B : Mat d) : frobInner A B = ∑ i, ∑ j, A i j * B i j := by
  simp only [frobInner, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

theorem frobInner_comm (A B : Mat d) : frobInner A B = frobInner B A := by
  simp only [frobInner_eq_sum, mul_comm]

theorem frobInner_add_left (A B C : Mat d) :
    frobInner (A + B) C = frobInner A C + frobInner B C := by
  simp [frobInner, Matrix.add_mul, Matrix.trace_add]

theorem frobInner_add_right (A B C : Mat d) :
    frobInner A (B + C) = frobInner A B + frobInner A C := by
  simp [frobInner, Matrix.mul_add, Matrix.trace_add]

theorem frobInner_smul_left (c : ℝ) (A B : Mat d) :
    frobInner (c • A) B = c * frobInner A B := by
  simp [frobInner, Matrix.trace_smul]

theorem frobInner_sub_right (A B C : Mat d) :
    frobInner A (B - C) = frobInner A B - frobInner A C := by
  simp [frobInner, Matrix.mul_sub, Matrix.trace_sub]

theorem frobInner_zero_left (A : Mat d) : frobInner 0 A = 0 := by
  simp [frobInner]

theorem frobInner_self_nonneg (A : Mat d) : 0 ≤ frobInner A A := by
  rw [frobInner_eq_sum]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _

/-- `⟨I, X⟩ = Tr X`. -/
theorem frobInner_one_left (X : Mat d) : frobInner 1 X = X.trace := by
  simp [frobInner]

/-- `⟨X, I⟩ = Tr X`. -/
theorem frobInner_one_right (X : Mat d) : frobInner X 1 = X.trace := by
  simp [frobInner]

/-- `⟨I, I⟩ = d`. -/
theorem frobInner_one_one : frobInner (1 : Mat d) 1 = d := by
  simp [frobInner]

/-- `Tr(A B) ≥ 0` for positive semidefinite `A`, `B` (write `B = Xᴴ X`; then
`Tr(A B) = Tr(X A Xᴴ)`). -/
private theorem trace_mul_nonneg_of_posSemidef {A B : Mat d} (hA : A.PosSemidef)
    (hB : B.PosSemidef) : 0 ≤ (A * B).trace := by
  classical
  open scoped MatrixOrder in
  obtain ⟨X, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  rw [star_eq_conjTranspose, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  exact (hA.mul_mul_conjTranspose_same X).trace_nonneg

section ops
variable (v : Fin m → Fin d → ℝ)

theorem constraintMap_apply (X : Mat d) (i : Fin m) :
    constraintMap v X i = v i ⬝ᵥ (X *ᵥ v i) := rfl

theorem liftMap_apply (w : Fin m → ℝ) : liftMap v w = ∑ i, w i • vecMulVec (v i) (v i) := rfl

/-- Adjointness: `⟨X, 𝓛* w⟩ = 𝓛 X ⬝ w`. -/
theorem frobInner_liftMap_right (X : Mat d) (w : Fin m → ℝ) :
    frobInner X (liftMap v w) = constraintMap v X ⬝ᵥ w := by
  rw [frobInner, liftMap_apply, Matrix.mul_sum, Matrix.trace_sum]
  simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  show _ = ∑ i, constraintMap v X i * w i
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, constraintMap_apply]
  congr 1
  rw [Matrix.mul_vecMulVec, trace_vecMulVec, mulVec_transpose, dotProduct_mulVec]

/-- Adjointness: `⟨𝓛* w, X⟩ = w ⬝ 𝓛 X`.

Paper: SDP operators; Π projection facts; 𝓛(I − 𝓡) = 𝟙. -/
theorem frobInner_liftMap_left (w : Fin m → ℝ) (X : Mat d) :
    frobInner (liftMap v w) X = w ⬝ᵥ constraintMap v X := by
  rw [frobInner_comm, frobInner_liftMap_right, dotProduct_comm]

end ops

/-- `⟨A, B⟩ ≥ 0` for positive semidefinite `A`, `B`. -/
theorem frobInner_nonneg_of_posSemidef {A B : Mat d} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ frobInner A B := by
  have hAt : Aᵀ = A := hA.isHermitian.isSymm
  rw [frobInner, hAt]
  exact trace_mul_nonneg_of_posSemidef hA hB

end EllipsoidFitting

end
