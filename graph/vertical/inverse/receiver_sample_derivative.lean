import graph.vertical.inverse.receiver
import graph.ridge_neumann_inverse
import Mathlib.Analysis.Calculus.Deriv.Prod

open Matrix Filter
open scoped Classical BigOperators Topology Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.MPInsertion.GaussianIBP
open CompressedLiftGram
variable {d m : ℕ}

def perturbSampleRow (v : Fin m → Fin d → ℝ) (r : Fin m)
    (w : Fin d → ℝ) (t : ℝ) : Fin m → Fin d → ℝ :=
  fun s i => v s i + if s=r then t*w i else 0

noncomputable def offdiagRowDirection (v : Fin m → Fin d → ℝ)
    (r : Fin m) (w : Fin d → ℝ) : Mat d :=
  offdiagProjection d (vecMulVec (w) (v r)+vecMulVec (v r) w)

@[simp] theorem perturbSampleRow_zero (v : Fin m → Fin d → ℝ)
    (r : Fin m) (w : Fin d → ℝ) : perturbSampleRow v r w 0=v := by
  funext s i
  simp [perturbSampleRow]

theorem hasDerivAt_offdiagFeature_perturbSampleRow
    (v : Fin m → Fin d → ℝ) (r s : Fin m) (w : Fin d → ℝ) :
    HasDerivAt (fun t => offdiagFeature (perturbSampleRow v r w t) s)
      (if s=r then offdiagRowDirection v r w else 0) 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  by_cases hij : i=j
  · by_cases hsr : s=r <;>
      simpa only [offdiagFeature,offdiagProjection_apply,SeedAlgebra.seedOffDiag,
        offdiagRowDirection,hij,hsr,ite_true,ite_false,Matrix.zero_apply] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · by_cases hsr : s=r
    · subst s
      have hi : HasDerivAt (fun t : ℝ => v r i+t*w i) (w i) 0 :=
        (hasDerivAt_mul_const (w i)).const_add (v r i)
      have hj : HasDerivAt (fun t : ℝ => v r j+t*w j) (w j) 0 :=
        (hasDerivAt_mul_const (w j)).const_add (v r j)
      convert! hi.mul hj using 1 <;>
        simp only [offdiagFeature,offdiagProjection_apply,SeedAlgebra.seedOffDiag,
          ite_eq_right hij,offdiagRowDirection,ite_true,vecMulVec_apply,Matrix.add_apply,
          perturbSampleRow,Pi.mul_def,zero_mul,add_zero]
    · simpa only [offdiagFeature,offdiagProjection_apply,SeedAlgebra.seedOffDiag,
        ite_eq_right hij,ite_eq_right hsr,Matrix.zero_apply,vecMulVec_apply,
        perturbSampleRow,add_zero] using hasDerivAt_const (0 : ℝ) (v s i*v s j)

private theorem frobInner_zero_right (A : Mat d) : frobInner A 0=0 := by
  rw [frobInner_comm,frobInner_zero_left]

private theorem hasDerivAt_frobInner {X Y : ℝ → Mat d} {X' Y' : Mat d}
    (hX : HasDerivAt X X' 0) (hY : HasDerivAt Y Y' 0) :
    HasDerivAt (fun t => frobInner (X t) (Y t))
      (frobInner X' (Y 0)+frobInner (X 0) Y') 0 := by
  have hx (i j : Fin d) := hasDerivAt_pi.mp (hasDerivAt_pi.mp hX i) j
  have hy (i j : Fin d) := hasDerivAt_pi.mp (hasDerivAt_pi.mp hY i) j
  have hh := HasDerivAt.fun_sum (fun i (_ : i∈(Finset.univ : Finset (Fin d))) =>
    HasDerivAt.fun_sum (fun j (_ : j∈(Finset.univ : Finset (Fin d))) => (hx i j).mul (hy i j)))
  convert! hh using 1 <;>
    simp only [frobInner_eq_sum,Finset.sum_add_distrib,Pi.mul_apply]

theorem hasDerivAt_offdiagGram_perturbSampleRow
    (v : Fin m → Fin d → ℝ) (r : Fin m) (w : Fin d → ℝ) :
    HasDerivAt (fun t => offdiagGram (perturbSampleRow v r w t))
      (offdiagRowGramDirection v r (offdiagRowDirection v r w)) 0 := by
  apply hasDerivAt_pi.mpr
  intro s
  apply hasDerivAt_pi.mpr
  intro t
  have hh := hasDerivAt_frobInner
    (hasDerivAt_offdiagFeature_perturbSampleRow v r s w)
    (hasDerivAt_offdiagFeature_perturbSampleRow v r t w)
  by_cases hs : s=r <;> by_cases ht : t=r <;>
    simpa only [offdiagGram,Matrix.of_apply,perturbSampleRow_zero,
      offdiagRowGramDirection,Matrix.add_apply,vecMulVec_apply,
      offdiagFeatureCoordinates,Pi.single_apply,hs,ht,ite_true,ite_false,
      frobInner_zero_left,frobInner_zero_right,zero_mul,mul_zero,one_mul,mul_one,
      frobInner_comm] using hh

theorem hasDerivAt_inverseCoordinateReceiver_perturbSampleRow
    (v : Fin m → Fin d → ℝ) (r s : Fin m) (w : Fin d → ℝ)
    (hu : IsUnit (offdiagGram v).det) :
    HasDerivAt (fun t => inverseCoordinateReceiver (perturbSampleRow v r w t) s)
      ((offdiagGram v)⁻¹ r s •
        (offdiagRowDirection v r w-offdiagReceiverProjection v (offdiagRowDirection v r w))-
        frobInner (inverseCoordinateReceiver v s) (offdiagRowDirection v r w) •
          inverseCoordinateReceiver v r) 0 := by
  have hu0 : IsUnit (offdiagGram (perturbSampleRow v r w 0)).det := by
    simpa only [perturbSampleRow_zero] using hu
  have hi := hasDerivAt_matrix_inverse (hasDerivAt_offdiagGram_perturbSampleRow v r w) hu0
  simp only [perturbSampleRow_zero] at hi
  have hentry (t : Fin m) := hasDerivAt_pi.mp (hasDerivAt_pi.mp hi t) s
  have he : (∑t : Fin m,
      ((-(offdiagGram v)⁻¹*offdiagRowGramDirection v r (offdiagRowDirection v r w)*
          (offdiagGram v)⁻¹) t s • offdiagFeature v t+
        (offdiagGram v)⁻¹ t s • (if t=r then offdiagRowDirection v r w else 0)))=
      (offdiagGram v)⁻¹ r s • offdiagRowDirection v r w-
        offdiagLift v (((offdiagGram v)⁻¹*offdiagRowGramDirection v r (offdiagRowDirection v r w)*
          (offdiagGram v)⁻¹)*ᵥPi.single s 1) := by
    simp only [Finset.sum_add_distrib,Matrix.neg_mul,Matrix.neg_apply,neg_smul,
      Finset.sum_neg_distrib,smul_ite,smul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
      offdiagLift_eq_sum,Matrix.mulVec_single_one,Matrix.col_apply]
    abel
  rw [←inverseCoordinateReceiver_row_transport,←he]
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  have hf (t : Fin m) := hasDerivAt_pi.mp
    (hasDerivAt_pi.mp (hasDerivAt_offdiagFeature_perturbSampleRow v r t w) i) j
  have hh := HasDerivAt.fun_sum (u:=Finset.univ)
    (fun t (_ : t∈(Finset.univ : Finset (Fin m))) => (hentry t).mul (hf t))
  convert! hh using 1 <;>
    simp only [inverseCoordinateReceiver,Matrix.sum_apply,Matrix.add_apply,
      Matrix.smul_apply,smul_eq_mul,perturbSampleRow_zero,Pi.mul_apply]

/-- The ridge-Neumann approximation differentiates along every actual
sample-row curve without a spectral event or invertibility premise. -/
theorem hasDerivAt_ridgeNeumannInverse_perturbSampleRow
    (v : Fin m → Fin d → ℝ) (r : Fin m) (w : Fin d → ℝ) (L : ℕ) :
    HasDerivAt (fun t => ridgeNeumannInverse (offdiagGram (perturbSampleRow v r w t)) L)
      (ridgeNeumannDerivative (offdiagGram v)
        (offdiagRowGramDirection v r (offdiagRowDirection v r w)) L) 0 := by
  have hh := hasDerivAt_ridgeNeumannInverse
    (hasDerivAt_offdiagGram_perturbSampleRow v r w)
    (offdiagGram_posSemidef (perturbSampleRow v r w 0)) L
  simpa only [perturbSampleRow_zero] using hh

/-- Growth in the finite approximation length is quadratic globally;
there is no polynomial-degree hypercontractivity cost. -/
theorem norm_ridgeNeumannDerivative_perturbSampleRow_le
    (v : Fin m → Fin d → ℝ) (r : Fin m) (w : Fin d → ℝ) (L : ℕ) :
    ‖ridgeNeumannDerivative (offdiagGram v)
      (offdiagRowGramDirection v r (offdiagRowDirection v r w)) L‖ ≤
      (L : ℝ)^2*‖offdiagRowGramDirection v r (offdiagRowDirection v r w)‖ :=
  norm_ridgeNeumannDerivative_le _ _ (offdiagGram_posSemidef v) L

end EllipsoidFitting.Graph.MPInsertion.GaussianIBP
