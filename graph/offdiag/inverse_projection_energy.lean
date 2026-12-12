import graph.mp.inverse
import graph.trace.free
import linalg.psd
import graph.offdiag.graph_terminal_decay

/-!
# Inverse projection energy

This module collects the following parts, each in its own section:

- `window_inverse_lower_bound`: The actual full inverse is controlled by the offdiagonal lower edge
- `full_inverse_projection_identity`: The exact full-inverse correction to the offdiagonal inverse lift
- `diagonal_schur_channel`: A genuine diagonal Schur channel for the full orthogonal projection
- `inverse_projection_energy`
-/

/-! ## `window_inverse_lower_bound` -/

section

/-! # The actual full inverse is controlled by the offdiagonal lower edge

The exact diagonal feature corrections are positive semidefinite. Thus
the genuine offdiagonal MP event gives a uniform lower bound and inverse
norm for all three actual Gram matrices. No upper window for the full,
centered or trace-free Gram is inferred.
-/

open Matrix Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.MPInverse

 theorem spectrum_lower_of_LoewnerLB {n : ℕ} {A : Mat n} {c : ℝ}
    (hA : LoewnerLB A c) {x : ℝ} (hx : x∈spectrum ℝ A) : c ≤ x := by
  rw [spectrum.mem_iff,Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero,not_not,
    ←Matrix.exists_mulVec_eq_zero_iff] at hx
  obtain ⟨u,hu0,hu⟩:=hx
  have hAu : A*ᵥu=x • u:=by
    rw [Matrix.sub_mulVec,Algebra.algebraMap_eq_smul_one,Matrix.smul_mulVec,
      Matrix.one_mulVec,sub_eq_zero] at hu
    exact hu.symm
  have hquad:=hA.2 u
  rw [hAu,dotProduct_smul,smul_eq_mul] at hquad
  have hpos : 0 < u ⬝ᵥu:=
    lt_of_le_of_ne (by simpa using dotProduct_star_self_nonneg u)
      (Ne.symm (mt dotProduct_self_eq_zero.mp hu0))
  exact le_of_mul_le_mul_right hquad hpos

 theorem LoewnerLB_add_posSemidef {n : ℕ} {A P : Mat n} {c : ℝ}
    (hA : LoewnerLB A c) (hP : P.PosSemidef) : LoewnerLB (A+P) c := by
  obtain ⟨hs,hq⟩:=posSemidef_iff_real.mp hP
  refine ⟨hA.1.add hs,fun x=>?_⟩
  rw [Matrix.add_mulVec,dotProduct_add]
  exact (hA.2 x).trans (le_add_of_nonneg_right (hq x))

 theorem isUnit_det_of_LoewnerLB {n : ℕ} {A : Mat n} {c : ℝ}
    (hA : LoewnerLB A c) (hc : 0 < c) : IsUnit A.det:=
  isUnit_det_of_spectrum_lower_bound hc (fun _ hx=>spectrum_lower_of_LoewnerLB hA hx)

 theorem norm_inverse_le_of_LoewnerLB {n : ℕ} {A : Mat n} {c : ℝ}
    (hA : LoewnerLB A c) (hc : 0 < c) : ‖A⁻¹‖ ≤ c⁻¹ := by
  have hu:=isUnit_det_of_LoewnerLB hA hc
  have h:=norm_polynomial_sub_inverse_le hA.1 hu (0 : ℝ[X]) (inv_nonneg.mpr hc.le)
    (fun x hx=>by
      have hcx:=spectrum_lower_of_LoewnerLB hA hx
      have hx0 : 0 < x:=hc.trans_le hcx
      simpa only [Polynomial.eval_zero,zero_sub,abs_neg,abs_of_pos (inv_pos.mpr hx0)] using
        inv_anti₀ hc hcx)
  simpa only [map_zero,zero_sub,norm_neg] using h

end EllipsoidFitting.Graph.MPInverse
namespace EllipsoidFitting.Graph.GramRankOne
open CompressedLiftGram MPInverse

variable {d m : ℕ}

 theorem offdiagGram_loewnerLB_of_mp_window (v : Fin m → Fin d → ℝ) {γ : ℝ}
    (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ))) : LoewnerLB (offdiagGram v) (1/100) := by
  let R:=2*Real.sqrt γ*(1001/1000 : ℝ)
  have hR : 0 ≤ R:=by dsimp [R];positivity
  have hgap : (1/100 : ℝ) ≤ 1+γ-R:=
    mp_window_lower_bound hγ hγ1 (by
      rw [show 1+γ-R-(1+γ) = -R by ring,abs_neg,abs_of_nonneg hR])
  refine ⟨offdiagGram_isSymm v,fun x=>?_⟩
  have hquad : -((R : ℝ)*(x ⬝ᵥx)) ≤ x ⬝ᵥ((offdiagGram v-(1+γ) • (1 : Mat m))*ᵥx):=
    (abs_le.mp (hG.2 x)).1
  rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_sub,
    dotProduct_smul,smul_eq_mul] at hquad
  have hx : 0 ≤ x ⬝ᵥx:=by simpa using dotProduct_star_self_nonneg x
  have hh:=mul_le_mul_of_nonneg_right hgap hx
  nlinarith only [hquad,hh]

 theorem diagonalFeatureGram_posSemidef (v : Fin m → Fin d → ℝ) :
    (diagonalFeatureGram v).PosSemidef := by
  let F : Matrix (Fin m) (Fin d) ℝ:=fun i a=>(v i a)^2
  have hF : diagonalFeatureGram v=F*Fᴴ:=by
    ext i j
    change (∑ a,(v i a)^2*(v j a)^2)=∑ a,(v i a)^2*star ((v j a)^2)
    simp only [star_trivial]
  rw [hF]
  exact Matrix.posSemidef_self_mul_conjTranspose F

 theorem centeredDiagonalFeatureGram_posSemidef (v : Fin m → Fin d → ℝ) :
    (centeredDiagonalFeatureGram v).PosSemidef := by
  let F : Matrix (Fin m) (Fin d) ℝ:=fun i a=>CenteredGramLift.centeredRankOne v i a a
  have hF : centeredDiagonalFeatureGram v=F*Fᴴ:=by
    ext i j
    change (∑ a,CenteredGramLift.centeredRankOne v i a a*CenteredGramLift.centeredRankOne v j a a)=
      ∑ a,CenteredGramLift.centeredRankOne v i a a*star (CenteredGramLift.centeredRankOne v j a a)
    simp only [star_trivial]
  rw [hF]
  exact Matrix.posSemidef_self_mul_conjTranspose F

 theorem traceFreeGram_loewnerLB_of_offdiag_window (hd : d≠0)
    (v : Fin m → Fin d → ℝ) {γ : ℝ} (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ))) : LoewnerLB (traceFreeGram v) (1/100) := by
  rw [traceFreeGram_eq_offdiag_add_diagonal hd]
  exact LoewnerLB_add_posSemidef (offdiagGram_loewnerLB_of_mp_window v hγ hγ1 hG)
    (traceFreeDiagonalFeatureGram_posSemidef v)

 theorem gramMatrix_loewnerLB_of_offdiag_window
    (v : Fin m → Fin d → ℝ) {γ : ℝ} (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ))) : LoewnerLB (gramMatrix v) (1/100) := by
  rw [←offdiagGram_add_diagonalFeatureGram]
  exact LoewnerLB_add_posSemidef (offdiagGram_loewnerLB_of_mp_window v hγ hγ1 hG)
    (diagonalFeatureGram_posSemidef v)

 theorem centeredGram_loewnerLB_of_offdiag_window
    (v : Fin m → Fin d → ℝ) {γ : ℝ} (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ))) : LoewnerLB (centeredGram v) (1/100) := by
  rw [←offdiagGram_add_centeredDiagonalFeatureGram]
  exact LoewnerLB_add_posSemidef (offdiagGram_loewnerLB_of_mp_window v hγ hγ1 hG)
    (centeredDiagonalFeatureGram_posSemidef v)

 theorem gramMatrix_inverse_of_offdiag_window
    (v : Fin m → Fin d → ℝ) {γ : ℝ} (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ))) :
    IsUnit (gramMatrix v).det ∧ ‖(gramMatrix v)⁻¹‖ ≤ 100 := by
  have h:=gramMatrix_loewnerLB_of_offdiag_window v hγ hγ1 hG
  exact ⟨isUnit_det_of_LoewnerLB h (by norm_num),by
    simpa using norm_inverse_le_of_LoewnerLB h (by norm_num)⟩

 theorem traceFreeGram_inverse_of_offdiag_window (hd : d≠0)
    (v : Fin m → Fin d → ℝ) {γ : ℝ} (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ))) :
    IsUnit (traceFreeGram v).det ∧ ‖(traceFreeGram v)⁻¹‖ ≤ 100 := by
  have h:=traceFreeGram_loewnerLB_of_offdiag_window hd v hγ hγ1 hG
  exact ⟨isUnit_det_of_LoewnerLB h (by norm_num),by
    simpa using norm_inverse_le_of_LoewnerLB h (by norm_num)⟩

end EllipsoidFitting.Graph.GramRankOne

end

/-! ## `full_inverse_projection_identity` -/

section

/-! # The exact full-inverse correction to the offdiagonal inverse lift

The discrepancy is the projection of one literal diagonal lift through
projPerp. This identity requires only the actual two inverses; on the
true offdiagonal MP event both are justified by the lower-edge bridge.
No full or trace-free upper window or small diagonal error is asserted.
-/

open Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.CompressedLiftGram
open GramRankOne MPInverse

variable {d m : ℕ}

 noncomputable def offdiagInverseProjection (v : Fin m → Fin d → ℝ) : Mat d →ₗ[ℝ] Mat d:=
  (offdiagLift v).comp ((Matrix.mulVecLin (offdiagGram v)⁻¹).comp (constraintMap v))

 noncomputable def offdiagInverseLiftDiagonal (v : Fin m → Fin d → ℝ) (H : Mat d) : Mat d:=
  diagonalPart (liftMap v ((offdiagGram v)⁻¹*ᵥconstraintMap v H))

 theorem offdiagInverseProjection_constraintMap (v : Fin m → Fin d → ℝ)
    (hG : IsUnit (offdiagGram v).det) (H : Mat d) :
    constraintMap v (offdiagInverseProjection v H)=constraintMap v H := by
  change constraintMap v (offdiagLift v ((offdiagGram v)⁻¹*ᵥconstraintMap v H))=_
  rw [constraintMap_offdiagLift,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hG,
    Matrix.one_mulVec]

 theorem offdiagInverseProjection_full_projection (v : Fin m → Fin d → ℝ)
    (hG : IsUnit (offdiagGram v).det) (H : Mat d) :
    projS v (offdiagInverseProjection v H)=projS v H := by
  rw [projS_apply,offdiagInverseProjection_constraintMap v hG,projS_apply]

 theorem offdiagInverseProjection_add_diagonal (v : Fin m → Fin d → ℝ) (H : Mat d) :
    offdiagInverseProjection v H+offdiagInverseLiftDiagonal v H=
      liftMap v ((offdiagGram v)⁻¹*ᵥconstraintMap v H) := by
  change offdiagProjection d (liftMap v ((offdiagGram v)⁻¹*ᵥconstraintMap v H))+
    (liftMap v ((offdiagGram v)⁻¹*ᵥconstraintMap v H)-
      offdiagProjection d (liftMap v ((offdiagGram v)⁻¹*ᵥconstraintMap v H)))=_
  abel

 theorem projS_sub_offdiagInverseProjection (v : Fin m → Fin d → ℝ)
    (hG : IsUnit (offdiagGram v).det) (hM : IsUnit (gramMatrix v).det) (H : Mat d) :
    projS v H-offdiagInverseProjection v H=projPerp v (offdiagInverseLiftDiagonal v H) := by
  have h:=congrArg (projS v) (offdiagInverseProjection_add_diagonal v H)
  rw [map_add,offdiagInverseProjection_full_projection v hG,projS_liftMap v hM] at h
  rw [←offdiagInverseProjection_add_diagonal v H] at h
  have heq : projS v H=offdiagInverseProjection v H+offdiagInverseLiftDiagonal v H-
      projS v (offdiagInverseLiftDiagonal v H):=eq_sub_iff_add_eq.mpr h
  rw [heq,projPerp_apply]
  abel

 theorem offdiagInverseLiftDiagonal_apply (v : Fin m → Fin d → ℝ) (H : Mat d)
    (a b : Fin d) :
    offdiagInverseLiftDiagonal v H a b=
      if a=b then ∑i,((offdiagGram v)⁻¹*ᵥconstraintMap v H) i*(v i a)^2 else 0 := by
  rw [offdiagInverseLiftDiagonal,diagonalPart_apply]
  split_ifs with hab
  · simp only [liftMap_apply,Matrix.sum_apply,Matrix.smul_apply,Matrix.vecMulVec_apply,smul_eq_mul,pow_two]
  · rfl

 theorem corrPrimal_eq_offdiag_inverse_and_diagonal (v : Fin m → Fin d → ℝ)
    (hG : IsUnit (offdiagGram v).det) (hM : IsUnit (gramMatrix v).det)
    (γ : ℝ) (H : Mat d) :
    corrPrimal v γ H=(1-γ)⁻¹ • (γ • H-offdiagInverseProjection v H-
      projPerp v (offdiagInverseLiftDiagonal v H)) := by
  have h:=projS_sub_offdiagInverseProjection v hG hM H
  have heq : projS v H=offdiagInverseProjection v H+
      projPerp v (offdiagInverseLiftDiagonal v H):=by
    rw [←h]
    abel
  simp only [corrPrimal,LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.id_apply]
  rw [heq]
  module

 theorem projS_sub_offdiagInverseProjection_of_window (v : Fin m → Fin d → ℝ)
    {γ : ℝ} (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ))) (H : Mat d) :
    projS v H-offdiagInverseProjection v H=projPerp v (offdiagInverseLiftDiagonal v H) :=
  projS_sub_offdiagInverseProjection v (isUnit_det_of_mp_window hγ hγ1 hG)
    (gramMatrix_inverse_of_offdiag_window v hγ hγ1 hG).1 H

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `diagonal_schur_channel` -/

section

/-! # A genuine diagonal Schur channel for the full orthogonal projection

The full sample-space inverse disappears from the exact projected diagonal
formula.  The remaining inverse acts on the literal d diagonal coordinates
and is always a positive identity update.  Its Euclidean inverse norm is
at most one; no operator-norm contraction on matrices is asserted.
-/

open Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.CompressedLiftGram
open GramRankOne MPInverse

variable {d m : ℕ}

noncomputable def diagonalFeatureCoordinates (v : Fin m → Fin d → ℝ) :
    Matrix (Fin m) (Fin d) ℝ := fun i a=>(v i a)^2

noncomputable def diagonalSchurGram (v : Fin m → Fin d → ℝ) : Mat d :=
  1+(diagonalFeatureCoordinates v)ᵀ*(offdiagGram v)⁻¹*diagonalFeatureCoordinates v

/-- Positivity is structural even before assuming the offdiagonal Gram
invertible, because its actual inverse is positive semidefinite. -/
theorem diagonalSchurGram_loewnerLB (v : Fin m → Fin d → ℝ) :
    LoewnerLB (diagonalSchurGram v) 1 := by
  have hI : LoewnerLB (1 : Mat d) 1 := by
    refine ⟨Matrix.isSymm_one,fun x=>?_⟩
    simp only [Matrix.one_mulVec,one_mul]
    exact le_rfl
  have hp:=((offdiagGram_posSemidef v).inv).conjTranspose_mul_mul_same
    (diagonalFeatureCoordinates v)
  have he : (diagonalFeatureCoordinates v)ᴴ=(diagonalFeatureCoordinates v)ᵀ := by
    ext i j
    simp only [Matrix.conjTranspose_apply,Matrix.transpose_apply,star_trivial]
  rw [he] at hp
  exact LoewnerLB_add_posSemidef hI hp

theorem diagonalSchurGram_isUnit_det (v : Fin m → Fin d → ℝ) :
    IsUnit (diagonalSchurGram v).det :=
  isUnit_det_of_LoewnerLB (diagonalSchurGram_loewnerLB v) (by norm_num)

theorem diagonalSchurGram_inverse_norm_le_one (v : Fin m → Fin d → ℝ) :
    ‖(diagonalSchurGram v)⁻¹‖≤1 := by
  simpa only [inv_one] using
    norm_inverse_le_of_LoewnerLB (diagonalSchurGram_loewnerLB v) (by norm_num)

/-- The literal squared-coordinate matrix is the actual constraint map
restricted to diagonal inputs. -/
theorem constraintMap_diagonal_eq_features (v : Fin m → Fin d → ℝ)
    (z : Fin d → ℝ) :
    constraintMap v (Matrix.diagonal z)=diagonalFeatureCoordinates v*ᵥz := by
  ext i
  rw [constraintMap_apply]
  change (∑a,v i a*((Matrix.diagonal z*ᵥv i) a))=∑a,(v i a)^2*z a
  simp only [Matrix.mulVec_diagonal]
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- Its transpose supplies exactly the actual diagonal of a full lift. -/
theorem diagonal_features_transpose_lift (v : Fin m → Fin d → ℝ)
    (w : Fin m → ℝ) :
    Matrix.diagonal ((diagonalFeatureCoordinates v)ᵀ*ᵥw)=diagonalPart (liftMap v w) := by
  ext a b
  rw [diagonalPart_apply,Matrix.diagonal_apply]
  by_cases hab : a=b
  · subst b
    simp only [ite_true,Matrix.mulVec,Matrix.transpose_apply,diagonalFeatureCoordinates,
      liftMap_apply,Matrix.sum_apply,Matrix.smul_apply,Matrix.vecMulVec_apply,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · simp only [hab,ite_false]

noncomputable def diagonalSchurSolution (v : Fin m → Fin d → ℝ)
    (z : Fin d → ℝ) : Mat d :=
  let q:=(diagonalSchurGram v)⁻¹*ᵥz
  Matrix.diagonal q-offdiagLift v ((offdiagGram v)⁻¹*ᵥ
    (diagonalFeatureCoordinates v*ᵥq))

/-- Exact Schur elimination on actual diagonal coordinates.  Both genuine
Gram inverses are justified by the offdiagonal lower edge in the corollary. -/
theorem projPerp_diagonal_eq_schur (v : Fin m → Fin d → ℝ)
    (hG : IsUnit (offdiagGram v).det) (hM : IsUnit (gramMatrix v).det)
    (z : Fin d → ℝ) :
    projPerp v (Matrix.diagonal z)=diagonalSchurSolution v z := by
  let F:=diagonalFeatureCoordinates v
  let q:=(diagonalSchurGram v)⁻¹*ᵥz
  let w:=(offdiagGram v)⁻¹*ᵥ(F*ᵥq)
  have hq : diagonalSchurGram v*ᵥq=z := by
    dsimp only [q]
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (diagonalSchurGram_isUnit_det v),
      Matrix.one_mulVec]
  have hcoord : z-q=Fᵀ*ᵥw := by
    change (1+Fᵀ*(offdiagGram v)⁻¹*F)*ᵥq=z at hq
    rw [Matrix.add_mulVec,Matrix.one_mulVec] at hq
    have hw : (Fᵀ*(offdiagGram v)⁻¹*F)*ᵥq=Fᵀ*ᵥw := by
      dsimp only [w]
      simp only [Matrix.mulVec_mulVec,Matrix.mul_assoc]
    rw [hw] at hq
    exact sub_eq_iff_eq_add.mpr (hq.symm.trans (add_comm _ _))
  have hdiag : Matrix.diagonal z-Matrix.diagonal q=diagonalPart (liftMap v w) := by
    rw [←diagonal_features_transpose_lift]
    ext a b
    by_cases hab : a=b
    · subst b
      simp only [Matrix.sub_apply,Matrix.diagonal_apply_eq]
      exact congrFun hcoord a
    · simp [Matrix.sub_apply,hab]
  have hsol : diagonalSchurSolution v z=Matrix.diagonal q-offdiagLift v w := rfl
  have hrestore : Matrix.diagonal z=diagonalSchurSolution v z+liftMap v w := by
    rw [hsol]
    change Matrix.diagonal z=Matrix.diagonal q-
      offdiagProjection d (liftMap v w)+liftMap v w
    rw [diagonalPart] at hdiag
    linear_combination (norm := module) hdiag
  have hconstraint : constraintMap v (diagonalSchurSolution v z)=0 := by
    rw [hsol,map_sub,constraintMap_diagonal_eq_features,constraintMap_offdiagLift]
    change F*ᵥq-offdiagGram v*ᵥ((offdiagGram v)⁻¹*ᵥ(F*ᵥq))=0
    have hi := congrArg (fun K : Mat m=>K*ᵥ(F*ᵥq))
      (Matrix.mul_nonsing_inv (offdiagGram v) hG)
    have hg : offdiagGram v*ᵥ((offdiagGram v)⁻¹*ᵥ(F*ᵥq))=F*ᵥq := by
      exact (Matrix.mulVec_mulVec (F*ᵥq) (offdiagGram v) (offdiagGram v)⁻¹).trans
        (hi.trans (Matrix.one_mulVec _))
    rw [hg,sub_self]
  have hfixed : projPerp v (diagonalSchurSolution v z)=diagonalSchurSolution v z := by
    rw [projPerp_apply,projS_apply,hconstraint,Matrix.mulVec_zero,map_zero,sub_zero]
  have hkill : projPerp v (liftMap v w)=0 := by
    rw [projPerp_apply,projS_liftMap v hM,sub_self]
  have h:=congrArg (projPerp v) hrestore
  rw [map_add,hfixed,hkill,add_zero] at h
  exact h

/-- Only the true offdiagonal spectral event is required. -/
theorem projPerp_diagonal_eq_schur_of_window (v : Fin m → Fin d → ℝ)
    {γ : ℝ} (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ))) (z : Fin d → ℝ) :
    projPerp v (Matrix.diagonal z)=diagonalSchurSolution v z :=
  projPerp_diagonal_eq_schur v (isUnit_det_of_mp_window hγ hγ1 hG)
    (gramMatrix_inverse_of_offdiag_window v hγ hγ1 hG).1 z

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `inverse_projection_energy` -/

section

open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.CompressedLiftGram
open GramRankOne
variable {d m : ℕ}

/-- The true inverse lift on a zero-diagonal input is an orthogonal
projection for Frobenius energy. This does not assert operator-norm contraction. -/
theorem offdiagInverseProjection_frob_le (v : Fin m → Fin d → ℝ)
    (hG : IsUnit (offdiagGram v).det) (H : Mat d)
    (hH : offdiagProjection d H=H) :
    frobInner (offdiagInverseProjection v H) (offdiagInverseProjection v H) ≤
      frobInner H H := by
  let w := (offdiagGram v)⁻¹*ᵥconstraintMap v H
  have ha : frobInner (offdiagLift v w) H=w ⬝ᵥconstraintMap v H := by
    calc
      _ = frobInner (liftMap v w) (offdiagProjection d H) := frob_offdiagProjection _ _
      _ = frobInner (liftMap v w) H := congrArg (frobInner (liftMap v w)) hH
      _ = _ := frobInner_liftMap_left v w H
  have hs : frobInner (offdiagLift v w) (offdiagLift v w)=
      frobInner (offdiagLift v w) H := by
    rw [frobInner_offdiagLift_self,ha]
    dsimp only [w]
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hG,Matrix.one_mulVec]
  have hc := frobInner_sq_le_self_mul_self (offdiagLift v w) H
  rw [←hs] at hc
  have hn := frobInner_self_nonneg (offdiagLift v w)
  change frobInner (offdiagLift v w) (offdiagLift v w) ≤ frobInner H H
  by_cases hz : frobInner (offdiagLift v w) (offdiagLift v w)=0
  · rw [hz]
    exact frobInner_self_nonneg H
  · have hp := lt_of_le_of_ne hn (Ne.symm hz)
    exact le_of_mul_le_mul_left (by simpa only [pow_two] using hc) hp

end EllipsoidFitting.Graph.CompressedLiftGram

end
