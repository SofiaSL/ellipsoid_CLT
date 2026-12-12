import graph.vertical.universal_wrap_differential
import graph.vertical.occupied_receiver_transfer
import graph.vertical.source.boundary_derivatives
import graph.compressed.mp_inverse_identity
import graph.horizontal.mp_signed_graph_telescope

open Matrix Polynomial MeasureTheory
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.MPInsertion.GaussianIBP
open GaussianPolynomialEnergy CompressedLiftGram WrapProductBridge WrapTelescope
  ProperRecursion OriginalEstimatesProof HorizontalMPEvolution

variable {d m : ℕ}

/-- The literal quadratic constraint, as a polynomial vector and a linear
map of the original matrix-valued source. -/
noncomputable def universalConstraintPolynomial :
    PolyMat (Fin m × Fin d) d →ₗ[ℝ] (Fin m → SamplePoly d m) where
  toFun K r := sourceConstraintRow r K
  map_add' K L := by funext r; exact map_add (sourceConstraintRow r) K L
  map_smul' c K := by funext r; exact map_smul (sourceConstraintRow r) c K

@[simp] theorem universalConstraintPolynomial_apply
    (K : PolyMat (Fin m × Fin d) d) (r : Fin m) :
    universalConstraintPolynomial K r = sourceConstraintRow r K := rfl

theorem universalConstraintPolynomial_eval
    (K : PolyMat (Fin m × Fin d) d) (v : Fin m → Fin d → ℝ) :
    (fun r => MvPolynomial.eval (fun rc => v rc.1 rc.2) (universalConstraintPolynomial K r)) =
      constraintMap v (evalPolyMatrix (fun rc => v rc.1 rc.2) K) := by
  funext r
  exact sourceConstraintRow_eval r K v

/-- Exact constraint/lift intertwining before evaluation. The offdiagonal
projection is retained inside offdiagConstraintPoly. -/
theorem universalConstraintPolynomial_offdiagConstraint
    (K : PolyMat (Fin m × Fin d) d) :
    universalConstraintPolynomial (offdiagConstraintPoly K) =
      offdiagGramPolynomial d m *ᵥ universalConstraintPolynomial K := by
  funext r
  apply MvPolynomial.funext
  intro z
  let v : Fin m → Fin d → ℝ := fun s a => z (s,a)
  have hz : (fun rc : Fin m × Fin d => v rc.1 rc.2) = z := rfl
  have hC (J : PolyMat (Fin m × Fin d) d) (s : Fin m) :
      MvPolynomial.eval z (universalConstraintPolynomial J s) =
        constraintMap v (evalPolyMatrix z J) s := by
    simpa only [hz] using congrFun (universalConstraintPolynomial_eval J v) s
  have hG (s t : Fin m) : MvPolynomial.eval z (offdiagGramPolynomial d m s t) =
      offdiagGram v s t := by
    simpa only [evalPolyMatrix_apply, hz] using
      congrArg (fun M : Mat m => M s t) (offdiagGramPolynomial_eval v)
  rw [hC, show evalPolyMatrix z (offdiagConstraintPoly K) =
      offdiagLiftConstraint v (evalPolyMatrix z K) by
        simpa only [hz] using offdiagConstraintPoly_eval K v,
    constraintMap_offdiagLiftConstraint]
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, hG, hC]

/-- The next actual polynomial constraint is the same Gram propagation
minus the whole literal collision union, including simultaneous hits. -/
theorem universalConstraintPolynomial_differentialWrap
    (K : PolyMat (Fin m × Fin d) d) :
    universalConstraintPolynomial (differentialWrap K) =
      offdiagGramPolynomial d m *ᵥ universalConstraintPolynomial K -
        universalConstraintPolynomial (fullCollisionOperator K) := by
  rw [differentialWrap, LinearMap.sub_apply, map_sub,
    universalConstraintPolynomial_offdiagConstraint]

/-- The preceding identity applies to the actual injective framed source,
without replacing it by a surrogate polynomial. -/
theorem universalConstraintPolynomial_wrap (τ : FramedShape)
    (hrow : τ.DegreeFourRows) (hcol : τ.RegularColumns) :
    universalConstraintPolynomial (τ.wrap.toShape.matrixPolynomial d m) =
      offdiagGramPolynomial d m *ᵥ universalConstraintPolynomial (τ.toShape.matrixPolynomial d m) -
        universalConstraintPolynomial (fullCollisionOperator (τ.toShape.matrixPolynomial d m)) := by
  rw [source_matrixPolynomial_wrap_eq_differential τ hrow hcol,
    universalConstraintPolynomial_differentialWrap]

/-- On the same receiver row the quadratic constraint contributes both
its exact degree-two term and the diagonal and source-gradient contractions. -/
theorem rowNumberOperator_sourceConstraintRow_self (r : Fin m)
    (K : PolyMat (Fin m × Fin d) d) :
    rowNumberOperator r (sourceConstraintRow r K) =
      sourceConstraintRow r (rowNumberPolyMatrix r K) +
        (2 : ℝ) • sourceConstraintRow r K -
        (2*(d : ℝ)⁻¹) • K.trace -
        (2*(d : ℝ)⁻¹) • sourceSingleDerivativeRow r K := by
  have hterm (a b : Fin d) :
      rowNumberOperator r (MvPolynomial.X (r,a)*K a b*MvPolynomial.X (r,b)) =
        MvPolynomial.X (r,a)*rowNumberOperator r (K a b)*MvPolynomial.X (r,b) +
          (2 : ℝ) • (MvPolynomial.X (r,a)*K a b*MvPolynomial.X (r,b)) -
          (2*(d : ℝ)⁻¹) • ((if a=b then 1 else 0)*K a b) -
          (2*(d : ℝ)⁻¹) • (MvPolynomial.X (r,a)*MvPolynomial.pderiv (r,b) (K a b) +
            MvPolynomial.X (r,b)*MvPolynomial.pderiv (r,a) (K a b)) := by
    have h := rowNumberOperator_coordinate_product_mul r a b (K a b)
    simpa only [two_smul, mul_assoc, mul_left_comm, mul_comm] using h
  have hsum := Finset.sum_congr (s₁:=Finset.univ) rfl
    (fun a (_ : a ∈ (Finset.univ : Finset (Fin d))) =>
      Finset.sum_congr (s₁:=Finset.univ) rfl
        (fun b (_ : b ∈ (Finset.univ : Finset (Fin d))) => hterm a b))
  simpa [sourceConstraintRow, sourceSingleDerivativeRow, rowNumberPolyMatrix_apply,
    rowNumberOperator_sum, Matrix.trace, Matrix.diag, Finset.smul_sum,
    Finset.sum_add_distrib, Finset.sum_sub_distrib] using hsum

/-- Every other row commutes through the literal quadratic constraint;
no independence or source-support premise is needed. -/
theorem rowNumberOperator_sourceConstraintRow_of_ne (s r : Fin m) (hrs : r ≠ s)
    (K : PolyMat (Fin m × Fin d) d) :
    rowNumberOperator s (sourceConstraintRow r K) =
      sourceConstraintRow r (rowNumberPolyMatrix s K) := by
  have hx (a : Fin d) : rowNumberOperator s (MvPolynomial.X (r,a) : SamplePoly d m) = 0 := by
    simpa only [sampleHermite_one, aeval_X, ite_eq_right hrs, zero_smul] using
      rowNumberOperator_sampleHermite (d:=d) s r a 1
  have hdx (a c : Fin d) :
      MvPolynomial.pderiv (s,c) (MvPolynomial.X (r,a) : SamplePoly d m) = 0 := by
    apply MvPolynomial.pderiv_X_of_ne
    intro h
    exact hrs (congrArg Prod.fst h)
  have hterm (a b : Fin d) :
      rowNumberOperator s (MvPolynomial.X (r,a)*K a b*MvPolynomial.X (r,b)) =
        MvPolynomial.X (r,a)*rowNumberOperator s (K a b)*MvPolynomial.X (r,b) := by
    rw [rowNumberOperator_mul_of_disjoint s _ _ (fun c => by rw [hdx b c]; simp),
      rowNumberOperator_mul_of_disjoint s _ _ (fun c => by rw [hdx a c]; simp), hx a, hx b]
    simp
  simp only [sourceConstraintRow, LinearMap.coe_mk, AddHom.coe_mk,
    rowNumberOperator_sum, rowNumberPolyMatrix_apply, hterm]

/-- Complete row-number/constraint commutation, including the receiver
row's quadratic-factor contractions. -/
theorem rowNumberOperator_sourceConstraintRow (s r : Fin m)
    (K : PolyMat (Fin m × Fin d) d) :
    rowNumberOperator s (sourceConstraintRow r K) =
      sourceConstraintRow r (rowNumberPolyMatrix s K) +
        if r=s then (2 : ℝ) • sourceConstraintRow r K -
          (2*(d : ℝ)⁻¹) • K.trace -
          (2*(d : ℝ)⁻¹) • sourceSingleDerivativeRow r K else 0 := by
  by_cases hrs : r=s
  · subst s
    simp only [ite_true]
    rw [rowNumberOperator_sourceConstraintRow_self]
    abel
  · simp only [ite_false, hrs, add_zero]
    exact rowNumberOperator_sourceConstraintRow_of_ne s r hrs K

/-- Original coefficients applied to the actual n-fold wraps, with all
signed cancellations retained. The index zero is the original source. -/
noncomputable def framedWrapPolynomial (H : FramedCombination) (n : ℕ) :
    PolyMat (Fin m × Fin d) d :=
  ∑τ ∈ H.support, H τ • (FramedShape.stem n τ).toShape.matrixPolynomial d m

@[simp] theorem framedWrapPolynomial_zero (H : FramedCombination) :
    framedWrapPolynomial (d:=d) (m:=m) H 0 = framedPolynomial d m H := by
  simp only [framedWrapPolynomial, FramedShape.stem, framedPolynomial,
    Finsupp.linearCombination_apply, Finsupp.sum]

theorem framedWrapPolynomial_succ (H : FramedCombination)
    (hrow : ∀τ ∈ H.support, τ.DegreeFourRows)
    (hcol : ∀τ ∈ H.support, τ.RegularColumns) (n : ℕ) :
    framedWrapPolynomial (d:=d) (m:=m) H (n+1) =
      differentialWrap (framedWrapPolynomial H n) := by
  simp only [framedWrapPolynomial, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro τ hτ
  rw [FramedShape.stem, source_matrixPolynomial_wrap_eq_differential _
    (FramedShape.stem_degreeFourRows n (hrow τ hτ))
    (FramedShape.stem_regularColumns n (hcol τ hτ))]

/-- The exact original signed source recurrence after constraint. Its
collision term is the full union operator on the same actual wrapped
source polynomial, rather than a surrogate or a difference-defined term. -/
theorem framedWrapPolynomial_constraint_succ (H : FramedCombination)
    (hrow : ∀τ ∈ H.support, τ.DegreeFourRows)
    (hcol : ∀τ ∈ H.support, τ.RegularColumns) (n : ℕ) :
    universalConstraintPolynomial (framedWrapPolynomial (d:=d) (m:=m) H (n+1)) =
      offdiagGramPolynomial d m *ᵥ
        universalConstraintPolynomial (framedWrapPolynomial H n) -
      universalConstraintPolynomial (fullCollisionOperator (framedWrapPolynomial H n)) := by
  rw [framedWrapPolynomial_succ H hrow hcol,
    universalConstraintPolynomial_differentialWrap]

private theorem stem_succ_eq_stem_wrap (n : ℕ) (τ : FramedShape) :
    FramedShape.stem (n+1) τ = FramedShape.stem n τ.wrap := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (FramedShape.stem (n+1) τ).wrap = (FramedShape.stem n τ.wrap).wrap
    rw [ih]

/-- Evaluation is precisely the original signed horizontal family. -/
theorem framedWrapPolynomial_eval_succ (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (n : ℕ) :
    evalPolyMatrix (fun rc => v rc.1 rc.2) (framedWrapPolynomial H (n+1)) =
      horizontalStem H v n := by
  have he (τ : FramedShape) :
      evalPolyMatrix (fun rc => v rc.1 rc.2) (τ.toShape.matrixPolynomial d m) =
        τ.toShape.matrix v := by
    apply Matrix.ext
    intro i j
    exact BipartiteShape.matrixPolynomial_eval τ.toShape v i j
  simp only [framedWrapPolynomial, map_sum, map_smul, he, stem_succ_eq_stem_wrap,
    horizontalStem, VerticalRepeatedRowSplit.actualStemMatrix]

/-- Evaluation of the universal bridge retains the same literal source
and full collision union. -/
theorem constraintMap_eval_differentialWrap
    (K : PolyMat (Fin m × Fin d) d) (v : Fin m → Fin d → ℝ) :
    constraintMap v (evalPolyMatrix (fun rc => v rc.1 rc.2) (differentialWrap K)) =
      offdiagGram v *ᵥ constraintMap v (evalPolyMatrix (fun rc => v rc.1 rc.2) K) -
        constraintMap v (evalPolyMatrix (fun rc => v rc.1 rc.2) (fullCollisionOperator K)) := by
  rw [differentialWrap, LinearMap.sub_apply, map_sub, map_sub,
    offdiagConstraintPoly_eval, constraintMap_offdiagLiftConstraint]

/-- The actual original signed stem constraints satisfy b_next = G*b -
constraint(fullCollisionOperator K), with K the same true wrapped source. -/
theorem horizontalStem_constraint_succ (H : FramedCombination)
    (hrow : ∀τ ∈ H.support, τ.DegreeFourRows)
    (hcol : ∀τ ∈ H.support, τ.RegularColumns)
    (v : Fin m → Fin d → ℝ) (n : ℕ) :
    constraintMap v (horizontalStem H v (n+1)) =
      offdiagGram v *ᵥ constraintMap v (horizontalStem H v n) -
        constraintMap v (evalPolyMatrix (fun rc => v rc.1 rc.2)
          (fullCollisionOperator (framedWrapPolynomial H (n+1)))) := by
  rw [←framedWrapPolynomial_eval_succ H v (n+1), framedWrapPolynomial_succ H hrow hcol,
    constraintMap_eval_differentialWrap, framedWrapPolynomial_eval_succ]

@[simp] theorem universalConstraintPolynomial_framedPolynomial
    (H : FramedCombination) (r : Fin m) :
    universalConstraintPolynomial (framedPolynomial d m H) r =
      originalConstraintPolynomial H r := rfl

/-- Evaluation of the full collision term is exactly the original signed
sum of injective-label wrap collisions, including all simultaneous hits. -/
theorem framedWrapPolynomial_fullCollision_eval (H : FramedCombination)
    (hrow : ∀τ ∈ H.support, τ.DegreeFourRows)
    (hcol : ∀τ ∈ H.support, τ.RegularColumns)
    (v : Fin m → Fin d → ℝ) (n : ℕ) :
    evalPolyMatrix (fun rc => v rc.1 rc.2)
      (fullCollisionOperator (framedWrapPolynomial H n)) =
      ∑τ ∈ H.support, H τ • wrapCollision (FramedShape.stem n τ) v := by
  simp only [framedWrapPolynomial, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro τ hτ
  rw [fullCollisionOperator_eval_source _
    (FramedShape.stem_degreeFourRows n (hrow τ hτ))
    (FramedShape.stem_regularColumns n (hcol τ hτ))]

/-- Entirely evaluated actual-source form of the constraint recurrence. -/
theorem horizontalStem_constraint_succ_actual (H : FramedCombination)
    (hrow : ∀τ ∈ H.support, τ.DegreeFourRows)
    (hcol : ∀τ ∈ H.support, τ.RegularColumns)
    (v : Fin m → Fin d → ℝ) (n : ℕ) :
    constraintMap v (horizontalStem H v (n+1)) =
      offdiagGram v *ᵥ constraintMap v (horizontalStem H v n) -
        constraintMap v (∑τ ∈ H.support,
          H τ • wrapCollision (FramedShape.stem (n+1) τ) v) := by
  rw [horizontalStem_constraint_succ H hrow hcol,
    framedWrapPolynomial_fullCollision_eval H hrow hcol]

theorem framedWrapPolynomial_eval_zero (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) :
    evalPolyMatrix (fun rc => v rc.1 rc.2) (framedWrapPolynomial H 0) =
      evaluateFramed v H := by
  rw [framedWrapPolynomial_zero]
  apply Matrix.ext
  intro i j
  exact framedPolynomial_eval H v i j

/-- The initial b_next step starts from the actual original source H. -/
theorem horizontalStem_constraint_zero_actual (H : FramedCombination)
    (hrow : ∀τ ∈ H.support, τ.DegreeFourRows)
    (hcol : ∀τ ∈ H.support, τ.RegularColumns)
    (v : Fin m → Fin d → ℝ) :
    constraintMap v (horizontalStem H v 0) =
      offdiagGram v *ᵥ constraintMap v (evaluateFramed v H) -
        constraintMap v (∑τ ∈ H.support, H τ • wrapCollision τ v) := by
  rw [←framedWrapPolynomial_eval_succ H v 0,
    framedWrapPolynomial_succ H hrow hcol, constraintMap_eval_differentialWrap,
    framedWrapPolynomial_eval_zero,
    framedWrapPolynomial_fullCollision_eval H hrow hcol]
  rfl

end EllipsoidFitting.Graph.MPInsertion.GaussianIBP
