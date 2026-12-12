import Ellipsoid.CLT.models
import Ellipsoid.CLT.profile
import Ellipsoid.Library.roadmap.gaussian_rotation

/-! # Angular capacity of the whole sample -/

noncomputable section

open Matrix Set
open scoped BigOperators

namespace EllipsoidFitting.CriticalCLT

private theorem compact_trace_one (d : ℕ) :
    IsCompact {X : Mat d | X.PosSemidef ∧ X.trace = 1} := by
  let K : Set (Mat d) := pi univ fun _ => pi univ fun _ => Icc (-1 : ℝ) 1
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  apply hK.of_isClosed_subset (isClosed_setOfPred_posSemidef.inter
    (isClosed_eq (by fun_prop) continuous_const))
  intro X ⟨hX, ht⟩ i _ j _
  change X.trace = 1 at ht
  have hdiag (a : Fin d) : X a a ≤ X.trace :=
    Finset.single_le_sum (f := fun l => X l l) (fun _ _ => hX.diag_nonneg) (Finset.mem_univ a)
  let ei : Fin d → ℝ := Pi.single i 1
  let ej : Fin d → ℝ := Pi.single j 1
  have eji : X j i = X i j := by simpa using congrFun (congrFun hX.isHermitian.eq i) j
  have hp := hX.dotProduct_mulVec_nonneg (ei + ej)
  have hn := hX.dotProduct_mulVec_nonneg (ei - ej)
  simp [ei, ej, Pi.single_apply, Matrix.mulVec, dotProduct, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, mul_add, sub_mul, add_mul, mul_sub, eji] at hp hn
  constructor <;> linarith [hdiag i, hdiag j]

end EllipsoidFitting.CriticalCLT
