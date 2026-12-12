import graph.centered.semicircle_trace_copies
import graph.mp.graph

/-!
# Mp inverse identity

This module collects the following parts, each in its own section:

- `lift_gram_algebra`: The actual Gram matrix of the offdiagonal lift
- `lift_gram_decomposition`: Exact diagonal-feature corrections to the compressed Gram
- `mp_inverse_identity`: The joint MP graph sum through its actual compressed Gram
-/

/-! ## `lift_gram_algebra` -/

section

/-! # The actual Gram matrix of the offdiagonal lift

This is the Gram matrix of the literal offdiagonal rank-one features. Its
polynomial intertwining is exact. No identification with the full centered
Gram matrix and no spectral or norm estimate is asserted.
-/

open Matrix Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

variable {d m : ℕ}

noncomputable def offdiagProjection (d : ℕ) : Mat d →ₗ[ℝ] Mat d where
  toFun := SeedAlgebra.seedOffDiag
  map_add' X Y := by
    ext a b
    by_cases h : a=b <;> simp [SeedAlgebra.seedOffDiag,h]
  map_smul' c X := by
    ext a b
    by_cases h : a=b <;> simp [SeedAlgebra.seedOffDiag,h]

@[simp] theorem offdiagProjection_apply (X : Mat d) :
    offdiagProjection d X=SeedAlgebra.seedOffDiag X := rfl

@[simp] theorem offdiagProjection_idempotent (X : Mat d) :
    offdiagProjection d (offdiagProjection d X)=offdiagProjection d X := by
  ext a b
  by_cases h : a=b <;> simp [SeedAlgebra.seedOffDiag,h]

theorem frob_offdiagProjection (X Y : Mat d) :
    frobInner (offdiagProjection d X) Y=frobInner X (offdiagProjection d Y) := by
  simp only [frobInner_eq_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : a=b <;> simp [SeedAlgebra.seedOffDiag,h]

noncomputable def offdiagFeature (v : Fin m → Fin d → ℝ) (i : Fin m) : Mat d :=
  offdiagProjection d (vecMulVec (v i) (v i))

noncomputable def offdiagLift (v : Fin m → Fin d → ℝ) : (Fin m → ℝ) →ₗ[ℝ] Mat d :=
  (offdiagProjection d).comp (liftMap v)

theorem offdiagLift_apply (v : Fin m → Fin d → ℝ) (w : Fin m → ℝ) :
    offdiagLift v w=SeedAlgebra.seedOffDiag (liftMap v w) := rfl

theorem offdiagLift_eq_sum (v : Fin m → Fin d → ℝ) (w : Fin m → ℝ) :
    offdiagLift v w=∑ i,w i • offdiagFeature v i := by
  change offdiagProjection d (∑ i,w i • vecMulVec (v i) (v i))=_
  rw [map_sum]
  simp only [map_smul,offdiagFeature]

noncomputable def offdiagGram (v : Fin m → Fin d → ℝ) : Mat m :=
  Matrix.of fun i j => frobInner (offdiagFeature v i) (offdiagFeature v j)

theorem offdiagGram_apply (v : Fin m → Fin d → ℝ) (i j : Fin m) :
    offdiagGram v i j=∑ a,∑ b,
      if a=b then 0 else v i a*v i b*v j a*v j b := by
  simp only [offdiagGram,Matrix.of_apply,frobInner_eq_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : a=b <;> simp [offdiagFeature,SeedAlgebra.seedOffDiag,h,vecMulVec_apply]
  ring

theorem offdiagGram_isSymm (v : Fin m → Fin d → ℝ) : (offdiagGram v).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  exact frobInner_comm _ _

theorem offdiagGram_posSemidef (v : Fin m → Fin d → ℝ) :
    (offdiagGram v).PosSemidef := by
  let B : Matrix (Fin m) (Fin d × Fin d) ℝ :=
    Matrix.of fun i ab => offdiagFeature v i ab.1 ab.2
  have he : offdiagGram v=B*Bᴴ := by
    ext i j
    simp only [offdiagGram,Matrix.of_apply,frobInner_eq_sum,Matrix.mul_apply,
      Matrix.conjTranspose_apply,star_trivial,Fintype.sum_prod_type,B]
  rw [he]
  exact Matrix.posSemidef_self_mul_conjTranspose B

private theorem frob_rankOne (v : Fin m → Fin d → ℝ) (i : Fin m) (X : Mat d) :
    frobInner (vecMulVec (v i) (v i)) X=constraintMap v X i := by
  have h := frobInner_liftMap_left v (Pi.single i 1) X
  have he : liftMap v (Pi.single i 1)=vecMulVec (v i) (v i) := by
    simp [liftMap_apply,Pi.single_apply]
  rw [he] at h
  simpa [dotProduct,Pi.single_apply] using h

theorem constraintMap_offdiagFeature (v : Fin m → Fin d → ℝ) (i j : Fin m) :
    constraintMap v (offdiagFeature v j) i=offdiagGram v i j := by
  rw [← frob_rankOne]
  change frobInner (vecMulVec (v i) (v i))
      (offdiagProjection d (vecMulVec (v j) (v j)))=
    frobInner (offdiagProjection d (vecMulVec (v i) (v i)))
      (offdiagProjection d (vecMulVec (v j) (v j)))
  simpa only [offdiagProjection_idempotent] using
    (frob_offdiagProjection (vecMulVec (v i) (v i))
      (offdiagProjection d (vecMulVec (v j) (v j)))).symm

/-- The sample-space Gram belongs to the compressed features themselves. -/
theorem constraintMap_offdiagLift (v : Fin m → Fin d → ℝ) (w : Fin m → ℝ) :
    constraintMap v (offdiagLift v w)=offdiagGram v *ᵥ w := by
  rw [offdiagLift_eq_sum,map_sum]
  ext i
  simp only [Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,
    constraintMap_offdiagFeature,Matrix.mulVec,dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem constraintMap_offdiagLift_comp (v : Fin m → Fin d → ℝ) :
    (constraintMap v).comp (offdiagLift v)=Matrix.mulVecLin (offdiagGram v) := by
  apply LinearMap.ext
  intro w
  exact constraintMap_offdiagLift v w

/-- This is the actual operator from the graph recurrence, on all inputs. -/
theorem offdiagLiftConstraint_eq_comp (v : Fin m → Fin d → ℝ) :
    WrapTelescope.offdiagLiftConstraint v=(offdiagLift v).comp (constraintMap v) := by
  apply LinearMap.ext
  intro X
  rfl

/-- Only this compressed Gram intertwines with the actual offdiagonal lift. -/
theorem offdiagLiftConstraint_offdiagLift (v : Fin m → Fin d → ℝ) (w : Fin m → ℝ) :
    WrapTelescope.offdiagLiftConstraint v (offdiagLift v w)=
      offdiagLift v (offdiagGram v *ᵥ w) := by
  rw [offdiagLiftConstraint_eq_comp,LinearMap.comp_apply,constraintMap_offdiagLift]

theorem offdiagLiftConstraint_offdiagLift_comp (v : Fin m → Fin d → ℝ) :
    (WrapTelescope.offdiagLiftConstraint v).comp (offdiagLift v)=
      (offdiagLift v).comp (Matrix.mulVecLin (offdiagGram v)) := by
  apply LinearMap.ext
  intro w
  exact offdiagLiftConstraint_offdiagLift v w

section PolynomialIntertwining
variable {V W : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W]

private theorem pow_intertwine_apply (P : V →ₗ[ℝ] V) (Q : W →ₗ[ℝ] W)
    (L : W →ₗ[ℝ] V) (h : ∀ w,P (L w)=L (Q w)) (n : ℕ) (w : W) :
    (P^n) (L w)=L ((Q^n) w) := by
  induction n with
  | zero => simp only [pow_zero,Module.End.one_eq_id,LinearMap.id_apply]
  | succ n ih =>
    rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,ih,h]

/-- Polynomial transfer between an operator and its true lifted Gram. -/
theorem polynomial_intertwine_apply (P : V →ₗ[ℝ] V) (Q : W →ₗ[ℝ] W)
    (L : W →ₗ[ℝ] V) (h : ∀ w,P (L w)=L (Q w)) (p : ℝ[X]) (w : W) :
    aeval P p (L w)=L (aeval Q p w) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [map_add,LinearMap.add_apply,ihp,ihq]
  | monomial n c =>
    simp only [aeval_monomial,Module.End.mul_apply,Module.algebraMap_end_apply,
      pow_intertwine_apply P Q L h,map_smul]

end PolynomialIntertwining

/-- Arbitrary polynomials retain the exact compressed Gram, including the
constant term and a possible kernel of the graph operator. -/
theorem offdiagLift_polynomial_intertwine (v : Fin m → Fin d → ℝ)
    (p : ℝ[X]) (w : Fin m → ℝ) :
    aeval (WrapTelescope.offdiagLiftConstraint v) p (offdiagLift v w)=
      offdiagLift v (aeval (Matrix.mulVecLin (offdiagGram v)) p w) :=
  polynomial_intertwine_apply _ _ _ (offdiagLiftConstraint_offdiagLift v) p w

theorem mulVecLin_aeval_apply (G : Mat m) (p : ℝ[X]) (w : Fin m → ℝ) :
    aeval (Matrix.mulVecLin G) p w=(aeval G p)*ᵥw := by
  let F : Mat m →ₐ[ℝ] ((Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)) :=
    Matrix.toLinAlgEquiv'.toAlgHom
  have h := congrArg (fun f : ℝ[X] →ₐ[ℝ] ((Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)) =>
    f p w) (Polynomial.aeval_algHom F G)
  exact h

/-- A directly usable matrix-polynomial version of the actual lift transfer. -/
theorem offdiagLift_matrix_polynomial_intertwine (v : Fin m → Fin d → ℝ)
    (p : ℝ[X]) (w : Fin m → ℝ) :
    aeval (WrapTelescope.offdiagLiftConstraint v) p (offdiagLift v w)=
      offdiagLift v ((aeval (offdiagGram v) p)*ᵥw) := by
  rw [offdiagLift_polynomial_intertwine,mulVecLin_aeval_apply]

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `lift_gram_decomposition` -/

section

/-! # Exact diagonal-feature corrections to the compressed Gram

The offdiagonal Gram is neither the full Gram nor the centered Gram. Their
differences are the actual (centered or uncentered) diagonal feature Grams.
-/

open Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

variable {d m : ℕ}

noncomputable def diagonalPart (X : Mat d) : Mat d := X-offdiagProjection d X

theorem diagonalPart_apply (X : Mat d) (a b : Fin d) :
    diagonalPart X a b=if a=b then X a a else 0 := by
  by_cases h : a=b
  · subst b
    simp [diagonalPart,SeedAlgebra.seedOffDiag]
  · simp [diagonalPart,SeedAlgebra.seedOffDiag,h]

theorem frob_diagonalPart (X Y : Mat d) :
    frobInner (diagonalPart X) (diagonalPart Y)=∑ a,X a a*Y a a := by
  rw [frobInner_eq_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp only [diagonalPart_apply]
  calc
    _ = ∑ b : Fin d,if a=b then X a a*Y a a else 0 := by
      apply Finset.sum_congr rfl
      intro b _
      by_cases h : a=b <;> simp [h]
    _ = _ := by simp

/-- The offdiagonal and diagonal feature coordinates are orthogonal. -/
theorem frob_eq_offdiag_add_diagonal (X Y : Mat d) :
    frobInner X Y=frobInner (offdiagProjection d X) (offdiagProjection d Y)+
      frobInner (diagonalPart X) (diagonalPart Y) := by
  simp only [frobInner_eq_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : a=b <;> simp [diagonalPart,SeedAlgebra.seedOffDiag,h]

noncomputable def diagonalFeatureGram (v : Fin m → Fin d → ℝ) : Mat m :=
  Matrix.of fun i j => ∑ a,(v i a)^2*(v j a)^2

private theorem frob_rankOnes (x y : Fin d → ℝ) :
    frobInner (vecMulVec x x) (vecMulVec y y)=(x ⬝ᵥ y)^2 := by
  rw [frobInner_eq_sum,sq,dotProduct,Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp only [vecMulVec_apply]
  ring

/-- Removing the diagonal coordinates subtracts their full actual Gram. -/
theorem offdiagGram_add_diagonalFeatureGram (v : Fin m → Fin d → ℝ) :
    offdiagGram v+diagonalFeatureGram v=gramMatrix v := by
  ext i j
  have h := frob_eq_offdiag_add_diagonal
    (vecMulVec (v i) (v i)) (vecMulVec (v j) (v j))
  rw [frob_rankOnes,frob_diagonalPart] at h
  simpa only [offdiagGram,diagonalFeatureGram,Matrix.add_apply,Matrix.of_apply,
    offdiagFeature,gramMatrix_apply,vecMulVec_apply,pow_two] using h.symm

theorem offdiagGram_eq_gramMatrix_sub_diagonalFeatureGram (v : Fin m → Fin d → ℝ) :
    offdiagGram v=gramMatrix v-diagonalFeatureGram v := by
  exact eq_sub_iff_add_eq.mpr (offdiagGram_add_diagonalFeatureGram v)

noncomputable def centeredDiagonalFeatureGram (v : Fin m → Fin d → ℝ) : Mat m :=
  Matrix.of fun i j => ∑ a,CenteredGramLift.centeredRankOne v i a a*
    CenteredGramLift.centeredRankOne v j a a

theorem offdiagProjection_centeredRankOne (v : Fin m → Fin d → ℝ) (i : Fin m) :
    offdiagProjection d (CenteredGramLift.centeredRankOne v i)=offdiagFeature v i := by
  ext a b
  by_cases h : a=b <;>
    simp [CenteredGramLift.centeredRankOne,offdiagFeature,SeedAlgebra.seedOffDiag,
      h]

/-- The same compression of the centered features subtracts their centered
diagonal Gram, retaining the scalar centering exactly. -/
theorem offdiagGram_add_centeredDiagonalFeatureGram (v : Fin m → Fin d → ℝ) :
    offdiagGram v+centeredDiagonalFeatureGram v=centeredGram v := by
  ext i j
  have h := frob_eq_offdiag_add_diagonal
    (CenteredGramLift.centeredRankOne v i) (CenteredGramLift.centeredRankOne v j)
  rw [offdiagProjection_centeredRankOne,offdiagProjection_centeredRankOne,
    frob_diagonalPart] at h
  simpa only [offdiagGram,centeredDiagonalFeatureGram,centeredGram,Matrix.add_apply,
    Matrix.of_apply,CenteredGramLift.centeredRankOne] using h.symm

theorem offdiagGram_eq_centeredGram_sub_centeredDiagonalFeatureGram
    (v : Fin m → Fin d → ℝ) :
    offdiagGram v=centeredGram v-centeredDiagonalFeatureGram v := by
  exact eq_sub_iff_add_eq.mpr (offdiagGram_add_centeredDiagonalFeatureGram v)

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `mp_inverse_identity` -/

section

/-! # The joint MP graph sum through its actual compressed Gram

The exact polynomial identity uses the offdiagonal feature Gram throughout.
The remaining comparison with the full inverse is a separate obligation.
-/

open Matrix Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

variable {d m : ℕ}

theorem constraintMap_offdiagLiftConstraint (v : Fin m → Fin d → ℝ) (X : Mat d) :
    constraintMap v (WrapTelescope.offdiagLiftConstraint v X)=
      offdiagGram v *ᵥ constraintMap v X := by
  rw [offdiagLiftConstraint_eq_comp,LinearMap.comp_apply,constraintMap_offdiagLift]

/-- The other side of the exact compression diagram, for every real
polynomial and every actual matrix input, including a diagonal component. -/
theorem constraintMap_polynomial_intertwine (v : Fin m → Fin d → ℝ)
    (p : ℝ[X]) (X : Mat d) :
    constraintMap v (aeval (WrapTelescope.offdiagLiftConstraint v) p X)=
      aeval (Matrix.mulVecLin (offdiagGram v)) p (constraintMap v X) := by
  exact (polynomial_intertwine_apply (Matrix.mulVecLin (offdiagGram v))
    (WrapTelescope.offdiagLiftConstraint v) (constraintMap v)
    (fun Y => (constraintMap_offdiagLiftConstraint v Y).symm) p X).symm

theorem constraintMap_matrix_polynomial_intertwine (v : Fin m → Fin d → ℝ)
    (p : ℝ[X]) (X : Mat d) :
    constraintMap v (aeval (WrapTelescope.offdiagLiftConstraint v) p X)=
      (aeval (offdiagGram v) p)*ᵥconstraintMap v X := by
  rw [constraintMap_polynomial_intertwine,mulVecLin_aeval_apply]

/-- One actual wrap product after a polynomial is the lifted polynomial of
Goff. This identifies the exact sample-space matrix in the inverse bridge. -/
theorem offdiagLiftConstraint_polynomial_apply (v : Fin m → Fin d → ℝ)
    (p : ℝ[X]) (X : Mat d) :
    WrapTelescope.offdiagLiftConstraint v
      (aeval (WrapTelescope.offdiagLiftConstraint v) p X)=
      offdiagLift v ((aeval (offdiagGram v) p)*ᵥconstraintMap v X) := by
  change offdiagLift v (constraintMap v
    (aeval (WrapTelescope.offdiagLiftConstraint v) p X))=_
  rw [constraintMap_matrix_polynomial_intertwine]

/-- The exact finite graph sum, its kernel term, and its first omitted
endpoint transfer jointly through the actual offdiagonal feature Gram.
No inverse, spectral confinement, or collision estimate is assumed. -/
theorem mpGraphPartialSum_actual_compressed_identity (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (L : ℕ) (H : Mat d) :
    (1-γ) • aeval (WrapTelescope.offdiagLiftConstraint v)
        (MPInverse.mpGraphPartialSum γ L) H=
      offdiagLift v ((aeval (offdiagGram v) (MPInverse.mpInversePolynomial γ L))*ᵥ
        constraintMap v H)-γ • H-
      (γ*(-1 : ℝ)^L) • aeval (WrapTelescope.offdiagLiftConstraint v)
        (MPInverse.mpGraphPolynomial γ (L+1)) H := by
  have hp : C (1-γ)*MPInverse.mpGraphPartialSum γ L=
      X*MPInverse.mpInversePolynomial γ L-C γ-
        C (γ*(-1 : ℝ)^L)*MPInverse.mpGraphPolynomial γ (L+1) := by
    simpa only [map_sub,map_one,map_mul,map_pow,map_neg] using
      MPInverse.mpGraphPartialSum_identity γ L
  have h := congrArg (fun p : ℝ[X] =>
    aeval (WrapTelescope.offdiagLiftConstraint v) p H) hp
  simp only [map_mul,map_sub,aeval_C,aeval_X,LinearMap.sub_apply,
    Module.End.mul_apply,Module.algebraMap_end_apply,one_smul] at h
  rw [offdiagLiftConstraint_polynomial_apply] at h
  convert h using 1 <;> module

end EllipsoidFitting.Graph.CompressedLiftGram

end
