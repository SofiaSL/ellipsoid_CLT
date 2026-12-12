import Mathlib
import Ellipsoid.Library.definitions

/-! # Deterministic exactification transfer -/

open Matrix
open scoped BigOperators

namespace EllipsoidFitting.TighterWindow

open EllipsoidFitting

variable {d m n : ℕ}

/-- The normalized feature `W = (g gᵀ − I) / √d`. -/
noncomputable def feature (d : ℕ) (g : Fin d → ℝ) : Mat d :=
  (Real.sqrt d)⁻¹ • (vecMulVec g g - 1)

theorem frobInner_sub_left' (A B C : Mat d) :
    frobInner (A - B) C = frobInner A C - frobInner B C := by
  simp [frobInner, Matrix.sub_mul, Matrix.trace_sub]

theorem frobInner_smul_right' (c : ℝ) (A B : Mat d) :
    frobInner A (c • B) = c * frobInner A B := by
  simp [frobInner, Matrix.trace_smul]

/-- `⟨g gᵀ, R⟩ = gᵀ R g`. -/
theorem frobInner_vecMulVec_self (g : Fin d → ℝ) (R : Mat d) :
    frobInner (vecMulVec g g) R = g ⬝ᵥ (R *ᵥ g) := by
  rw [frobInner_eq_sum]
  simp only [vecMulVec_apply, dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- `⟨W, R⟩ = (gᵀ R g − Tr R) / √d`. -/
theorem frobInner_feature (g : Fin d → ℝ) (R : Mat d) :
    frobInner (feature d g) R = (Real.sqrt d)⁻¹ * (g ⬝ᵥ (R *ᵥ g) - R.trace) := by
  rw [feature, frobInner_smul_left, frobInner_sub_left', frobInner_vecMulVec_self,
    frobInner_one_left]

/-- The measurement map `R ↦ (⟨Zᵢ, R⟩)ᵢ`. -/
noncomputable def measureMap (Z : Fin n → Mat d) : Mat d →ₗ[ℝ] (Fin n → ℝ) where
  toFun R i := frobInner (Z i) R
  map_add' R S := by funext i; exact frobInner_add_right _ _ _
  map_smul' c R := by funext i; exact frobInner_smul_right' _ _ _

theorem measureMap_apply (Z : Fin n → Mat d) (R : Mat d) (i : Fin n) :
    measureMap Z R i = frobInner (Z i) R := rfl

/-- The feature family of a sample. -/
noncomputable def features (v : Fin m → Fin d → ℝ) : Fin m → Mat d := fun i => feature d (v i)

end EllipsoidFitting.TighterWindow
