import random_matrix.gaussian
import model.invariance

/-!
# Orthogonality of coordinatewise Hermite monomials

The graph labelings are polynomials in independent sample coordinates. The
one-coordinate orthogonality factors exactly across the Gaussian product
measure; different Fourier-index arrays are orthogonal.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal

namespace EllipsoidFitting.Graph

noncomputable def coordinateHermite {d m : ℕ} (f : Fin m → Fin d → Fin 3)
    (v : Fin m → Fin d → ℝ) : ℝ :=
  ∏ i, ∏ a, (sampleHermite d (f i a)).eval (v i a)

theorem integral_coordinateHermite_mul {d m : ℕ} (f g : Fin m → Fin d → Fin 3) :
    ∫ v, coordinateHermite f v * coordinateHermite g v ∂gaussianSample d m =
      ∏ i, ∏ a, if f i a = g i a then
        ((f i a).val.factorial : ℝ) * (1 / (d : ℝ)) ^ (f i a).val else 0 := by
  have he : (fun v => coordinateHermite f v * coordinateHermite g v) =
      fun v => ∏ i, ∏ a,
        (sampleHermite d (f i a)).eval (v i a) * (sampleHermite d (g i a)).eval (v i a) := by
    funext v
    simp only [coordinateHermite, Finset.prod_mul_distrib]
  rw [he]
  change (∫ v, ∏ i, ∏ a,
    (sampleHermite d (f i a)).eval (v i a) * (sampleHermite d (g i a)).eval (v i a)
    ∂Measure.pi (fun _ : Fin m => gaussianPoint d)) = _
  rw [integral_fintype_prod_eq_prod (fun i (row : Fin d → ℝ) => ∏ a,
    (sampleHermite d (f i a)).eval (row a) * (sampleHermite d (g i a)).eval (row a))]
  apply Finset.prod_congr rfl
  intro i _
  change (∫ x, ∏ a,
    (sampleHermite d (f i a)).eval (x a) * (sampleHermite d (g i a)).eval (x a)
    ∂Measure.pi (fun _ : Fin d => gaussianReal 0 (d : ℝ≥0)⁻¹)) = _
  rw [integral_fintype_prod_eq_prod (fun a (x : ℝ) =>
    (sampleHermite d (f i a)).eval x * (sampleHermite d (g i a)).eval x)]
  exact Finset.prod_congr rfl (fun a _ => sampleHermite_orthogonal d (f i a) (g i a))

theorem coordinateHermite_orthogonal {d m : ℕ} {f g : Fin m → Fin d → Fin 3}
    (h : f ≠ g) :
    ∫ v, coordinateHermite f v * coordinateHermite g v ∂gaussianSample d m = 0 := by
  classical
  rw [integral_coordinateHermite_mul]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hi
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  apply Finset.prod_eq_zero (Finset.mem_univ a)
  exact ite_eq_right ha

theorem integral_coordinateHermite_sq {d m : ℕ} (f : Fin m → Fin d → Fin 3) :
    ∫ v, coordinateHermite f v ^ 2 ∂gaussianSample d m =
      ∏ i, ∏ a, ((f i a).val.factorial : ℝ) * (1 / (d : ℝ)) ^ (f i a).val := by
  simpa only [pow_two, ite_true] using integral_coordinateHermite_mul f f

end EllipsoidFitting.Graph
