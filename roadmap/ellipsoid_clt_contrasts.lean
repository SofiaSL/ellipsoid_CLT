import tighter.gaussian_rotation

/-!
# Gaussian contrasts as independent hyperplane constraints

Reflect the constant vector onto the first coordinate. All readings agree
exactly when the remaining rotated readings vanish. Orthogonal invariance
and deletion of the first row give a fresh independent Gaussian design.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Submodule WithLp
open scoped RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT.Contrasts
open TighterWindow

private abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev Rotation (n : ℕ) := V n ≃ₗᵢ[ℝ] V n

variable {n : ℕ}

private def axis (i : Fin n) : V n := EuclideanSpace.single i 1

private def changeBasis (U : Rotation n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => U.symm (axis i) j

private theorem orthogonal (U : Rotation n) : (changeBasis U)ᵀ * changeBasis U = 1 := by
  rw [mul_eq_one_comm]
  ext i j
  have h := U.symm.inner_map_map (axis j) (axis i)
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply,changeBasis,of_apply,Matrix.one_apply]
  simpa [axis,dotProduct,EuclideanSpace.single,PiLp.single_apply,EuclideanSpace.inner_single_left,
    eq_comm] using h

private theorem coord (U : Rotation n) (x : V n) (i : Fin n) :
    U x i = ∑ j, changeBasis U i j * x j := by
  have h := U.inner_map_map (U.symm (axis i)) x
  rw [U.apply_symm_apply,EuclideanSpace.inner_eq_star_dotProduct (U.symm (axis i))] at h
  simpa [axis,EuclideanSpace.inner_single_left,dotProduct,changeBasis,mul_comm] using h

private def ones (n : ℕ) : V n := toLp 2 (fun _ => (1:ℝ))

private def align (n : ℕ) : Rotation (n+1) :=
  reflection (ℝ ∙ (ones (n+1) - EuclideanSpace.single 0 ‖ones (n+1)‖))ᗮ

private theorem aligned (n : ℕ) :
    align n (ones (n+1)) = EuclideanSpace.single 0 ‖ones (n+1)‖ :=
  reflection_sub (by simp)

private theorem aligned_iff (x : V (n+1)) :
    (∃ b : ℝ, ∀ i, x i = b) ↔ ∀ j : Fin n, align n x j.succ = 0 := by
  constructor
  · rintro ⟨b,hb⟩ j
    have h : x = b • ones (n+1) := by
      ext i
      simp [ones,hb]
    rw [h,map_smul,aligned]
    simp [EuclideanSpace.single]
  · intro h
    have hp : ones (n+1) ≠ 0 := by
      intro he
      exact one_ne_zero (α := ℝ) (congrArg (fun y : V (n+1) => y 0) he)
    let b := align n x 0 / ‖ones (n+1)‖
    have hb : b * ‖ones (n+1)‖ = align n x 0 := div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hp)
    have he : x = b • ones (n+1) := by
      apply (align n).injective
      rw [map_smul,aligned]
      ext i
      cases i using Fin.cases with
      | zero => simp [EuclideanSpace.single,hb]
      | succ j => simp [EuclideanSpace.single,h j]
    refine ⟨b,fun i => ?_⟩
    rw [he]
    simp [ones]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The independent contrasts of a Gaussian design. -/
def rows (v : Fin (n+1) → E) (i : Fin n) : E :=
  rotate (changeBasis (align n)) v i.succ

theorem equal_iff (v : Fin (n+1) → E) (x : E) :
    (∃ b : ℝ, ∀ i, ⟪v i,x⟫ = b) ↔ ∀ j : Fin n, ⟪rows v j,x⟫ = 0 := by
  let w : V (n+1) := toLp 2 fun i => ⟪v i,x⟫
  change (∃ b : ℝ, ∀ i, w i = b) ↔ _
  simp only [aligned_iff,coord,rows,rotate,sum_inner,real_inner_smul_left]
  rfl

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem rows_preserving (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (n : ℕ) :
    MeasurePreserving rows (designMeasure E (n+1)) (designMeasure E n) := by
  have h1 : MeasurePreserving (rotate (changeBasis (align n))) (designMeasure E (n+1))
      (designMeasure E (n+1)) :=
    ⟨measurable_rotate _, designMeasure_map_rotate _ (orthogonal _)⟩
  have h2 : MeasurePreserving (fun v : Fin (n+1) → E => fun j : Fin n => v j.succ)
      (designMeasure E (n+1)) (designMeasure E n) :=
    ⟨by fun_prop,designMeasure_map_tail _⟩
  exact h2.comp h1

end EllipsoidFitting.CriticalCLT.Contrasts
