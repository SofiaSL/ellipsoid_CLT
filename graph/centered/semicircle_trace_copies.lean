import graph.horizontal.space_support
import graph.trace.overlap
import graph.gram_positive_rank_one_decomposition
import graph.wrap
import graph.centered.semicircle

/-!
# Semicircle trace copies

This module collects the following parts, each in its own section:

- `collision_convolution`: Exact centering of the complete collision convolution
- `gram_lift_algebra`: Exact centered Gram lift and constraint algebra
- `semicircle_trace_copies`: Exact centered trace expansion with the residual-copy indices retained
-/

/-! ## `collision_convolution` -/

section

/-!
# Exact centering of the complete collision convolution

Center each complete convolution term, including its Chebyshev multiplier.
The mean of a product is retained as the mean of that actual product.
The resulting finite trace expansion keeps one collision-step choice for
each ordered residual copy. No collision moment estimate is assumed.
-/

open MeasureTheory Matrix Polynomial
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open Quantitative ProperRecursion HorizontalJoin

private theorem poly_sub {d m : ℕ}
    {f g : (Fin m → Fin d → ℝ) → ℝ} (hf : IsPolyFn f) (hg : IsPolyFn g) :
    IsPolyFn (fun v => f v-g v) := by
  simpa only [sub_eq_add_neg,neg_mul,one_mul] using hf.add (hg.smul (-1))

private theorem poly_matrix_mul {d m : ℕ}
    {A B : (Fin m → Fin d → ℝ) → Mat d}
    (hA : ∀ i l, IsPolyFn (fun v => A v i l))
    (hB : ∀ i l, IsPolyFn (fun v => B v i l)) (i l : Fin d) :
    IsPolyFn (fun v => (A v*B v) i l) := by
  simp only [Matrix.mul_apply]
  exact IsPolyFn.sum _ fun a _ => (hA i a).mul (hB a l)

theorem horizontalRecurrenceLevel_isPolyFn {d m : ℕ}
    (f : DerivationTree →₀ ℝ) (s : ℕ) (i l : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => horizontalRecurrenceLevel f s v i l) := by
  by_cases hs : s=0
  · simp only [horizontalRecurrenceLevel,hs,ite_true]
    exact IsPolyFn.const _
  · simp only [horizontalRecurrenceLevel,hs,ite_false]
    exact evaluateFramed_isPolyFn _ i l

theorem semicircleCollision_isPolyFn {d m : ℕ}
    (f : DerivationTree →₀ ℝ) (s : ℕ) (i l : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => semicircleCollision f s v i l) := by
  simp only [semicircleCollision,Matrix.sub_apply]
  exact poly_sub
    (poly_sub (poly_matrix_mul (evaluate_isPolyFn f)
      (horizontalRecurrenceLevel_isPolyFn f s) i l)
      (horizontalRecurrenceLevel_isPolyFn f (s+1) i l))
    (horizontalRecurrenceLevel_isPolyFn f (s-1) i l)

noncomputable def collisionConvolutionTerm {d m : ℕ}
    (f : DerivationTree →₀ ℝ) (j s : ℕ) (v : Fin m → Fin d → ℝ) : Mat d :=
  aeval (evaluate v f) (varianceChebyshev 1 (j-1-s))*semicircleCollision f s v

theorem collisionConvolutionTerm_isPolyFn {d m : ℕ}
    (f : DerivationTree →₀ ℝ) (j s : ℕ) (i l : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => collisionConvolutionTerm f j s v i l) :=
  poly_matrix_mul (matrix_aeval_isPolyFn (evaluate_isPolyFn f) _)
    (semicircleCollision_isPolyFn f s) i l

noncomputable def centeredCollisionConvolutionTerm {d m : ℕ}
    (f : DerivationTree →₀ ℝ) (j s : ℕ) (v : Fin m → Fin d → ℝ) : Mat d :=
  collisionConvolutionTerm f j s v-
    Matrix.of (fun i l => ∫ w, collisionConvolutionTerm f j s w i l ∂gaussianSample d m)

theorem centeredCollisionConvolutionTerm_isPolyFn {d m : ℕ}
    (f : DerivationTree →₀ ℝ) (j s : ℕ) (i l : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => centeredCollisionConvolutionTerm f j s v i l) :=
  poly_sub (collisionConvolutionTerm_isPolyFn f j s i l) (IsPolyFn.const _)

theorem collisionConvolutionTerm_eq_actual {d m : ℕ}
    (f : DerivationTree →₀ ℝ) (j s : ℕ) (hs : 0< s) (v : Fin m → Fin d → ℝ) :
    collisionConvolutionTerm f j s v =
      aeval (evaluate v f) (varianceChebyshev 1 (j-1-s))*
        (horizontalCollisionLevel f s v-horizontalRecurrenceLevel f (s-1) v) := by
  rw [collisionConvolutionTerm,semicircleCollision_eq_level_sub f hs]

theorem centeredSemicircleError_eq_centered_collision_sum {d m j : ℕ}
    (f : DerivationTree →₀ ℝ) (hj : 0< j) (v : Fin m → Fin d → ℝ) :
    centeredSemicircleError f j v =
      ∑ s ∈ Finset.Ico 1 j, centeredCollisionConvolutionTerm f j s v := by
  ext i l
  have hp (w : Fin m → Fin d → ℝ) :
      semicircleError f j w i l =
        ∑ s ∈ Finset.Ico 1 j, collisionConvolutionTerm f j s w i l := by
    simpa only [collisionConvolutionTerm,Matrix.sum_apply] using
      congrArg (fun A : Mat d => A i l) (semicircleError_eq_collision_sum f hj w)
  simp only [centeredSemicircleError,semicircleBias,centeredCollisionConvolutionTerm,
    Matrix.sub_apply,Matrix.of_apply,Matrix.sum_apply]
  simp_rw [hp]
  rw [integral_finsetSum]
  · rw [Finset.sum_sub_distrib]
  · intro s _
    exact (collisionConvolutionTerm_isPolyFn f j s i l).integrable

/-- One genuine collision-step index remains attached to every original
residual copy. The cyclic trace and matrix multiplication keep their order. -/
theorem trace_centeredSemicircleError_pow_eq_collision_choices {d m j k : ℕ}
    (f : DerivationTree →₀ ℝ) (hj : 0< j) (v : Fin m → Fin d → ℝ) :
    (centeredSemicircleError f j v^k).trace =
      ∑ choices : Fin k → (Finset.Ico 1 j),
        (List.ofFn (fun i => centeredCollisionConvolutionTerm f j (choices i).val v)).prod.trace := by
  let : ∀ _ : Fin k, Fintype (Finset.Ico 1 j) := fun _ => inferInstance
  have hsum : centeredSemicircleError f j v =
      ∑ s : (Finset.Ico 1 j), centeredCollisionConvolutionTerm f j s.val v := by
    rw [centeredSemicircleError_eq_centered_collision_sum f hj]
    symm
    simpa only [Finset.univ_eq_attach] using
      (Finset.Ico 1 j).sum_attach (fun s => centeredCollisionConvolutionTerm f j s v)
  have hh := matrixProduct_sum (fun _ : Fin k => (Finset.Ico 1 j))
    (fun _ s => centeredCollisionConvolutionTerm f j s.val v)
  rw [← hsum] at hh
  simpa only [List.ofFn_const,List.prod_replicate,Matrix.trace_sum] using
    congrArg Matrix.trace hh

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `gram_lift_algebra` -/

section

/-! # Exact centered Gram lift and constraint algebra

These are the actual centered rank-one maps, including their scalar diagonal
and trace corrections. Their composition is the actual centered Gram matrix.
-/

open Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CenteredGramLift

variable {d m : ℕ}

noncomputable def centeredRankOne (v : Fin m → Fin d → ℝ) (a : Fin m) : Mat d :=
  vecMulVec (v a) (v a)-(d : ℝ)⁻¹ • (1 : Mat d)

noncomputable def centeredLift (v : Fin m → Fin d → ℝ) : (Fin m → ℝ) →ₗ[ℝ] Mat d where
  toFun w := ∑ a,w a • centeredRankOne v a
  map_add' w u := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c w := by simp only [Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum,RingHom.id_apply]

noncomputable def centeredConstraint (v : Fin m → Fin d → ℝ) : Mat d →ₗ[ℝ] (Fin m → ℝ) where
  toFun X := constraintMap v X-(fun _ => X.trace/(d : ℝ))
  map_add' X Y := by
    ext a
    simp only [map_add,Pi.sub_apply,Pi.add_apply,Matrix.trace_add,add_div]
    ring
  map_smul' c X := by
    ext a
    simp only [map_smul,Pi.sub_apply,Pi.smul_apply,Matrix.trace_smul,smul_eq_mul,RingHom.id_apply]
    ring

theorem centeredLift_apply (v : Fin m → Fin d → ℝ) (w : Fin m → ℝ) :
    centeredLift v w=∑ a,w a • centeredRankOne v a := rfl

theorem centeredConstraint_apply (v : Fin m → Fin d → ℝ) (X : Mat d) (a : Fin m) :
    centeredConstraint v X a=constraintMap v X a-X.trace/(d : ℝ) := rfl

private theorem frob_rank_one (v : Fin m → Fin d → ℝ) (a : Fin m) (X : Mat d) :
    frobInner (vecMulVec (v a) (v a)) X=constraintMap v X a := by
  have h := frobInner_liftMap_left v (Pi.single a 1) X
  have he : liftMap v (Pi.single a 1)=vecMulVec (v a) (v a) := by
    simp [liftMap_apply,Pi.single_apply]
  rw [he] at h
  simpa [dotProduct,Pi.single_apply] using h

private theorem frob_sub_left (X Y Z : Mat d) :
    frobInner (X-Y) Z=frobInner X Z-frobInner Y Z := by
  rw [frobInner_comm,frobInner_sub_right,frobInner_comm Z X,frobInner_comm Z Y]

private theorem frob_smul_right (c : ℝ) (X Y : Mat d) :
    frobInner X (c • Y)=c*frobInner X Y := by
  rw [frobInner_comm,frobInner_smul_left,frobInner_comm Y X]

/-- Centering the constraint subtracts exactly the trace direction. -/
theorem centeredConstraint_eq_frob (v : Fin m → Fin d → ℝ) (X : Mat d) (a : Fin m) :
    centeredConstraint v X a=frobInner (centeredRankOne v a) X := by
  rw [centeredConstraint_apply,centeredRankOne,frob_sub_left,frob_rank_one,
    frobInner_smul_left,frobInner_one_left]
  rw [div_eq_mul_inv,mul_comm X.trace]

/-- The centered lift retains exactly its scalar diagonal correction. -/
theorem centeredLift_eq_lift_sub (v : Fin m → Fin d → ℝ) (w : Fin m → ℝ) :
    centeredLift v w=liftMap v w-((∑ a,w a)/(d : ℝ)) • (1 : Mat d) := by
  simp only [centeredLift_apply,centeredRankOne,smul_sub,smul_smul,Finset.sum_sub_distrib,
    liftMap_apply,← Finset.sum_smul,← Finset.sum_mul,div_eq_mul_inv]

/-- No distributional approximation occurs in the centered Gram identity. -/
theorem centeredConstraint_centeredLift (v : Fin m → Fin d → ℝ) (w : Fin m → ℝ) :
    centeredConstraint v (centeredLift v w)=centeredGram v *ᵥ w := by
  ext a
  rw [centeredConstraint_eq_frob,centeredLift_apply]
  let F : Mat d →ₗ[ℝ] ℝ :=
    { toFun := fun X => frobInner (centeredRankOne v a) X
      map_add' := fun X Y => frobInner_add_right _ X Y
      map_smul' := fun c X => frob_smul_right c _ X }
  change F (∑ b,w b • centeredRankOne v b)=∑ b,centeredGram v a b*w b
  rw [map_sum]
  simp only [map_smul,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro b _
  change w b*frobInner (centeredRankOne v a) (centeredRankOne v b)=
    frobInner (centeredRankOne v a) (centeredRankOne v b)*w b
  ring

/-- Iterating the actual centered maps is ordinary centered-Gram multiplication. -/
theorem centeredConstraint_centeredLift_comp (v : Fin m → Fin d → ℝ) :
    (centeredConstraint v).comp (centeredLift v)=Matrix.mulVecLin (centeredGram v) := by
  apply LinearMap.ext
  intro w
  exact centeredConstraint_centeredLift v w

private theorem offdiag_add (X Y : Mat d) :
    SeedAlgebra.seedOffDiag (X+Y)=SeedAlgebra.seedOffDiag X+SeedAlgebra.seedOffDiag Y := by
  ext i j
  by_cases h : i=j <;> simp [SeedAlgebra.seedOffDiag,h]

private theorem offdiag_sub (X Y : Mat d) :
    SeedAlgebra.seedOffDiag (X-Y)=SeedAlgebra.seedOffDiag X-SeedAlgebra.seedOffDiag Y := by
  ext i j
  by_cases h : i=j <;> simp [SeedAlgebra.seedOffDiag,h]

/-- Removing the diagonal removes the scalar centering of the lift exactly. -/
theorem offdiag_centeredLift (v : Fin m → Fin d → ℝ) (w : Fin m → ℝ) :
    SeedAlgebra.seedOffDiag (centeredLift v w)=SeedAlgebra.seedOffDiag (liftMap v w) := by
  rw [centeredLift_eq_lift_sub,offdiag_sub]
  have hzero (c : ℝ) : SeedAlgebra.seedOffDiag (c • (1 : Mat d))=0 := by
    ext i j
    by_cases h : i=j <;> simp [SeedAlgebra.seedOffDiag,h]
  rw [hzero,sub_zero]

/-- Original graph inputs have zero diagonal, hence no trace correction. -/
theorem centeredConstraint_of_trace_zero (v : Fin m → Fin d → ℝ) (X : Mat d)
    (hX : X.trace=0) : centeredConstraint v X=constraintMap v X := by
  ext a
  simp only [centeredConstraint_apply,hX,zero_div,sub_zero]

/-- Exact one-wrap operator used by the actual graph recurrence, expressed
through the actual centered Gram factors on every zero-trace input. -/
theorem offdiag_centered_product_of_trace_zero (v : Fin m → Fin d → ℝ) (X : Mat d)
    (hX : X.trace=0) :
    SeedAlgebra.seedOffDiag (centeredLift v (centeredConstraint v X))=
      WrapTelescope.offdiagLiftConstraint v X := by
  rw [offdiag_centeredLift,centeredConstraint_of_trace_zero v X hX]
  rfl

end EllipsoidFitting.Graph.CenteredGramLift

end

/-! ## `semicircle_trace_copies` -/

section

/-!
# Exact centered trace expansion with the residual-copy indices retained

Expand each matrix into its entries and matrix units. The trace imposes only
the usual cyclic index condition. At those fixed indices the proved scalar
entry inclusion-exclusion gives the complete finite centered-copy expansion.
All factors remain the actual semicircle residual and its actual mean.
-/

open MeasureTheory Matrix
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open Quantitative ProperRecursion

/-- Each copy has an incoming and an outgoing actual matrix index. -/
abbrev EntryTraceLabeling (k d : ℕ) := Fin k → Fin d × Fin d

def EntryTraceLoop {k d : ℕ} (label : EntryTraceLabeling k d) : Prop :=
  ∀ i, (label i).2 = (label (nextIndex i)).1

private theorem matrix_as_entry_units {d : ℕ} (A : Mat d) :
    A = ∑ l : Fin d × Fin d, A l.1 l.2 • Matrix.single l.1 l.2 (1 : ℝ) := by
  classical
  ext i j
  simp only [Matrix.sum_apply, Fintype.sum_prod_type, Matrix.smul_apply,
    Matrix.single, Matrix.of_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  symm
  rw [Finset.sum_eq_single i]
  · simp
  · intro a _ hai
    simp [hai]
  · simp

/-- An ordered matrix trace keeps one pair of entry indices for every
original factor; the loop condition is the only matrix-unit constraint. -/
theorem matrixProduct_trace_eq_entryLabelings {k d : ℕ}
    (A : Fin k → Mat d) (hk : 0 < k) :
    (List.ofFn A).prod.trace =
      ∑ label : EntryTraceLabeling k d,
        (∏ i, A i (label i).1 (label i).2) *
          (if EntryTraceLoop label then 1 else 0) := by
  classical
  have hfamily : A = fun i => ∑ l : Fin d × Fin d,
      A i l.1 l.2 • Matrix.single l.1 l.2 (1 : ℝ) := by
    funext i
    exact matrix_as_entry_units (A i)
  conv_lhs => rw [hfamily]
  rw [matrixProduct_sum, Matrix.trace_sum]
  simp_rw [matrixProduct_smul, Matrix.trace_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro label _
  rw [matrixUnits_trace _ _ hk]
  by_cases hc : EntryTraceLoop label
  · have hc' : ∀ i, (label i).2 = (label (nextIndex i)).1 := hc
    simp [hc, hc']
  · have hc' : ¬∀ i, (label i).2 = (label (nextIndex i)).1 := hc
    simp only [hc, hc', ite_false]

/-- Exact pointwise expansion of the actual centered trace power into scalar
entry products, with all ordered residual-copy indices retained. -/
theorem trace_centeredSemicircleError_pow_eq_entryLabelings {d m k : ℕ}
    (f : DerivationTree →₀ ℝ) (j : ℕ) (hk : 0 < k)
    (v : Fin m → Fin d → ℝ) :
    (centeredSemicircleError f j v ^ k).trace =
      ∑ label : EntryTraceLabeling k d,
        if EntryTraceLoop label then
          centeredSemicircleEntryProduct f (fun _ : Fin k => j)
            (fun i => (label i).1) (fun i => (label i).2) Finset.univ v else 0 := by
  have h := matrixProduct_trace_eq_entryLabelings
    (fun _ : Fin k => centeredSemicircleError f j v) hk
  simpa only [List.ofFn_const, List.prod_replicate, centeredSemicircleEntryProduct,
    mul_ite, mul_one, mul_zero] using h

/-- Exact Gaussian trace expansion into actual residual entry products and
actual mean products. This establishes the centered-copy inclusion-exclusion
before any graph-word expansion or diagram cancellation is introduced. -/
theorem integral_trace_centeredSemicircleError_pow_eq_subsets {d m k : ℕ}
    (f : DerivationTree →₀ ℝ) (j : ℕ) (hk : 0 < k) :
    (∫ v : Fin m → Fin d → ℝ, (centeredSemicircleError f j v ^ k).trace
      ∂gaussianSample d m) =
      ∑ label : EntryTraceLabeling k d,
        if EntryTraceLoop label then
          ∑ selected ∈ (Finset.univ : Finset (Fin k)).powerset,
            (-1 : ℝ) ^ selected.card *
              semicircleEntryMeanProduct (m := m) f (fun _ : Fin k => j)
                (fun i => (label i).1) (fun i => (label i).2) selected *
              (∫ v : Fin m → Fin d → ℝ,
                semicircleEntryProduct f (fun _ : Fin k => j)
                  (fun i => (label i).1) (fun i => (label i).2)
                  (Finset.univ \ selected) v ∂gaussianSample d m)
        else 0 := by
  classical
  simp_rw [trace_centeredSemicircleError_pow_eq_entryLabelings f j hk]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro label _
    by_cases hl : EntryTraceLoop label
    · simp only [hl, ite_true]
      have he := integral_centeredSemicircleEntryProduct_eq_subsets (m := m) f (fun _ : Fin k => j)
        (fun i => (label i).1) (fun i => (label i).2) Finset.univ
      have hdec : (fun a b : Fin k => Classical.propDecidable (a = b)) =
          instDecidableEqFin k := Subsingleton.elim _ _
      rw [hdec] at he
      exact he
    · simp only [hl, ite_false, integral_zero]
  · intro label _
    by_cases hl : EntryTraceLoop label
    · simp only [hl, ite_true]
      exact (centeredSemicircleEntryProduct_isPolyFn f (fun _ : Fin k => j)
        (fun i => (label i).1) (fun i => (label i).2) Finset.univ).integrable
    · simp only [hl, ite_false]
      exact (IsPolyFn.const (0 : ℝ)).integrable

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
