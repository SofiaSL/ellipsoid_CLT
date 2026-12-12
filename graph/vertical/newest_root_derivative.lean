import graph.vertical.source.boundary_derivatives
import graph.vertical.normal.occupied

open Matrix Polynomial MeasureTheory
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied
open MPInsertion.GaussianIBP GaussianPolynomialEnergy ProperRecursion CompressedLiftGram
  WrapProductBridge VerticalRepeatedRowSplit SeedFirstWrapContractions

variable {d m : ℕ}

theorem sourceLabelPolynomial_wrap (τ : FramedShape)
    (S : Fin (τ.squares+1) ↪ Fin m) (C : Fin (τ.interior+4) ↪ Fin d) :
    sourceLabelPolynomial τ.wrap S C =
      MvPolynomial.X (S 0,C 0)*MvPolynomial.X (S 0,C 1)*
        MvPolynomial.X (S 0,C 2)*MvPolynomial.X (S 0,C 3)*
        sourceLabelPolynomial τ (Fin.Embedding.tail S)
          (Fin.Embedding.tail (Fin.Embedding.tail C)) := by
  apply MvPolynomial.funext
  intro z
  let v : Fin m → Fin d → ℝ := fun r a => z (r,a)
  have hz : (fun rc : Fin m × Fin d => v rc.1 rc.2) = z := rfl
  have h := wrap_labelingWeight τ v S C
  rw [←hz]
  simp only [map_mul, MvPolynomial.eval_X]
  rw [sourceLabelPolynomial_eval τ.wrap S C v,
    sourceLabelPolynomial_eval τ (Fin.Embedding.tail S)
      (Fin.Embedding.tail (Fin.Embedding.tail C)) v]
  exact h

theorem root_notMem_tail (τ : FramedShape) (S : Fin (τ.squares+1) ↪ Fin m) :
    S 0 ∉ Set.range (Fin.Embedding.tail S) := by
  rintro ⟨q,hq⟩
  have hh := congrArg Fin.val (S.injective hq)
  change q.val+1=0 at hh
  omega

theorem wrapped_boundary_pderiv_zero_of_ne_root (τ : FramedShape)
    (S : Fin (τ.squares+1) ↪ Fin m) (C : Fin (τ.interior+4) ↪ Fin d)
    (r : Fin m) (hr : r ≠ S 0) (e : Fin (τ.interior+4)) (he : e.val < 2) :
    MvPolynomial.pderiv (r,C e) (sourceLabelPolynomial τ.wrap S C) = 0 := by
  by_cases hrow : r ∈ Set.range S
  · obtain ⟨q,rfl⟩ := hrow
    revert hr
    refine Fin.cases ?_ (fun q _ => ?_) q
    · intro hr
      exact (hr rfl).elim
    · exact wrapped_sourceLabel_nonroot_boundary_zero τ S C q e he
  · exact sourceLabelPolynomial_pderiv_fresh τ.wrap S C r (C e) hrow

theorem wrapped_boundary_pderiv_root_zero (τ : FramedShape)
    (S : Fin (τ.squares+1) ↪ Fin m) (C : Fin (τ.interior+4) ↪ Fin d) :
    MvPolynomial.pderiv (S 0,C 0) (sourceLabelPolynomial τ.wrap S C) =
      MvPolynomial.X (S 0,C 1)*MvPolynomial.X (S 0,C 2)*MvPolynomial.X (S 0,C 3)*
        sourceLabelPolynomial τ (Fin.Embedding.tail S)
          (Fin.Embedding.tail (Fin.Embedding.tail C)) := by
  have hp := sourceLabelPolynomial_pderiv_fresh τ (Fin.Embedding.tail S)
    (Fin.Embedding.tail (Fin.Embedding.tail C)) (S 0) (C 0) (root_notMem_tail τ S)
  rw [sourceLabelPolynomial_wrap]
  simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply,
    Prod.mk.injEq, C.injective.eq_iff, hp]
  norm_num [Fin.ext_iff, Nat.mod_eq_of_lt (by omega : 2 < τ.interior+4),
    Nat.mod_eq_of_lt (by omega : 3 < τ.interior+4)]

theorem wrapped_boundary_pderiv_root_one (τ : FramedShape)
    (S : Fin (τ.squares+1) ↪ Fin m) (C : Fin (τ.interior+4) ↪ Fin d) :
    MvPolynomial.pderiv (S 0,C 1) (sourceLabelPolynomial τ.wrap S C) =
      MvPolynomial.X (S 0,C 0)*MvPolynomial.X (S 0,C 2)*MvPolynomial.X (S 0,C 3)*
        sourceLabelPolynomial τ (Fin.Embedding.tail S)
          (Fin.Embedding.tail (Fin.Embedding.tail C)) := by
  have hp := sourceLabelPolynomial_pderiv_fresh τ (Fin.Embedding.tail S)
    (Fin.Embedding.tail (Fin.Embedding.tail C)) (S 0) (C 1) (root_notMem_tail τ S)
  rw [sourceLabelPolynomial_wrap]
  simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply,
    Prod.mk.injEq, C.injective.eq_iff, hp]
  norm_num [Fin.ext_iff, Nat.mod_eq_of_lt (by omega : 2 < τ.interior+4),
    Nat.mod_eq_of_lt (by omega : 3 < τ.interior+4)]

theorem wrapped_boundary_double_pderiv_root (τ : FramedShape)
    (S : Fin (τ.squares+1) ↪ Fin m) (C : Fin (τ.interior+4) ↪ Fin d) :
    MvPolynomial.pderiv (S 0,C 0)
      (MvPolynomial.pderiv (S 0,C 1) (sourceLabelPolynomial τ.wrap S C)) =
      MvPolynomial.X (S 0,C 2)*MvPolynomial.X (S 0,C 3)*
        sourceLabelPolynomial τ (Fin.Embedding.tail S)
          (Fin.Embedding.tail (Fin.Embedding.tail C)) := by
  have hp := sourceLabelPolynomial_pderiv_fresh τ (Fin.Embedding.tail S)
    (Fin.Embedding.tail (Fin.Embedding.tail C)) (S 0) (C 0) (root_notMem_tail τ S)
  rw [wrapped_boundary_pderiv_root_one]
  simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply,
    Prod.mk.injEq, C.injective.eq_iff, hp]
  norm_num [Fin.ext_iff, Nat.mod_eq_of_lt (by omega : 2 < τ.interior+4),
    Nat.mod_eq_of_lt (by omega : 3 < τ.interior+4)]

/-- Every derivative contraction in a wrapped source is on its newest
row. The two removed boundary variables are displayed before centering. -/
theorem sourceDerivativeWeight_wrap_eq_root_sum (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) (r : Fin m) :
    sourceDerivativeWeight τ.wrap v r =
      ∑S : Fin (τ.squares+1) ↪ Fin m, ∑C : Fin (τ.interior+4) ↪ Fin d,
        if r=S 0 then
          ((d : ℝ)⁻¹*((v (S 0) (C 0))^2+(v (S 0) (C 1))^2)-((d : ℝ)⁻¹)^2)*
            v (S 0) (C 2)*v (S 0) (C 3)*
            τ.toShape.labelingWeight v (Fin.Embedding.tail S)
              (Fin.Embedding.tail (Fin.Embedding.tail C)) else 0 := by
  unfold sourceDerivativeWeight
  rw [←sourceSingleContraction_eq_actual_source_derivative,
    ←sourceDoubleContraction_eq_actual_source_hessian]
  simp only [sourceSingleContractionPolynomial, sourceDoubleContractionPolynomial,
    map_sum, Finset.mul_sum]
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro S _
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro C _
  change Fin (τ.squares+1) ↪ Fin m at S
  change Fin (τ.interior+4) ↪ Fin d at C
  by_cases hr : r=S 0
  · subst r
    erw [wrapped_boundary_double_pderiv_root τ S C, wrapped_boundary_pderiv_root_zero τ S C,
      wrapped_boundary_pderiv_root_one τ S C]
    simp only [ite_true, map_add, map_mul, MvPolynomial.eval_X, sourceLabelPolynomial_eval]
    let x0 := v (S 0) (C 0)
    let x1 := v (S 0) (C 1)
    let x2 := v (S 0) (C 2)
    let x3 := v (S 0) (C 3)
    let w := τ.toShape.labelingWeight v (Fin.Embedding.tail S)
      (Fin.Embedding.tail (Fin.Embedding.tail C))
    change (d : ℝ)⁻¹*(x0*(x0*x2*x3*w)+x1*(x1*x2*x3*w))-
      ((d : ℝ)⁻¹)^2*(x2*x3*w) =
        ((d : ℝ)⁻¹*(x0^2+x1^2)-((d : ℝ)⁻¹)^2)*x2*x3*w
    ring
  · have h0 : (0 : Fin (τ.interior+4)).val < 2 := by rw [Fin.val_zero]; omega
    have h1 : (1 : Fin (τ.interior+4)).val < 2 := by rw [Fin.val_one]; omega
    have hz0 : MvPolynomial.pderiv (r, C (0 : Fin (τ.wrap.interior+2)))
        (sourceLabelPolynomial τ.wrap S C) = 0 :=
      wrapped_boundary_pderiv_zero_of_ne_root τ S C r hr 0 h0
    have hz1 : MvPolynomial.pderiv (r, C (1 : Fin (τ.wrap.interior+2)))
        (sourceLabelPolynomial τ.wrap S C) = 0 :=
      wrapped_boundary_pderiv_zero_of_ne_root τ S C r hr 1 h1
    erw [hz0, hz1]
    simp only [hr, ite_false, map_zero, mul_zero, zero_add, sub_zero]

/-- The actual normal pair on the newest row, before any norm estimate. -/
noncomputable def rootNormalPairCollision (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  fun i j => if i=j then 0 else
    ∑S : Fin (τ.squares+1) ↪ Fin m, ∑C : Fin (τ.interior+4) ↪ Fin d,
      v (S 0) i*v (S 0) j*
        ((sampleHermite d 2).eval (v (S 0) (C 0))*
          (sampleHermite d 2).eval (v (S 0) (C 1)))*
        v (S 0) (C 2)*v (S 0) (C 3)*
        τ.toShape.labelingWeight v (Fin.Embedding.tail S)
          (Fin.Embedding.tail (Fin.Embedding.tail C))

/-- The two literal single-Hermite terms at the newest root. In particular
the original finite root-return coefficient is absent from this matrix. -/
noncomputable def rootSingleBoundaryCollision (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  fun i j => if i=j then 0 else
    ∑S : Fin (τ.squares+1) ↪ Fin m, ∑C : Fin (τ.interior+4) ↪ Fin d,
      v (S 0) i*v (S 0) j*
        ((d : ℝ)⁻¹*((sampleHermite d 2).eval (v (S 0) (C 0))+
          (sampleHermite d 2).eval (v (S 0) (C 1))))*
        v (S 0) (C 2)*v (S 0) (C 3)*
        τ.toShape.labelingWeight v (Fin.Embedding.tail S)
          (Fin.Embedding.tail (Fin.Embedding.tail C))

theorem sourceDerivativeWeight_wrap_lift_eq_root_difference (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) :
    offdiagLift v (sourceDerivativeWeight τ.wrap v) =
      rootRepeatedSampleCollision τ v-rootNormalPairCollision τ v := by
  apply Matrix.ext
  intro i j
  rw [offdiagLift_apply]
  by_cases hij : i=j
  · subst j
    simp only [SeedAlgebra.seedOffDiag, rootRepeatedSampleCollision,
      rootNormalPairCollision, Matrix.sub_apply, ite_true, sub_zero]
  · simp only [SeedAlgebra.seedOffDiag, rootRepeatedSampleCollision,
      rootNormalPairCollision, Matrix.sub_apply, ite_eq_right hij,
      liftMap_apply, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
    simp only [sourceDerivativeWeight_wrap_eq_root_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2
      ext S
      rw [Finset.sum_comm]
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro S _
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro C _
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [root_repeated_interaction]
    simp only [sampleHermite_two, eval_sub, eval_pow, eval_X, eval_C]
    ring

theorem rootPairRemainder_eq_normal_add_single (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) :
    rootPairRemainder τ v = rootNormalPairCollision τ v+rootSingleBoundaryCollision τ v := by
  apply Matrix.ext
  intro i j
  by_cases hij : i=j
  · subst j
    simp only [rootPairRemainder, rootNormalPairCollision, rootSingleBoundaryCollision,
      Matrix.add_apply, ite_true, zero_add]
  · simp only [rootPairRemainder, rootNormalPairCollision, rootSingleBoundaryCollision,
      Matrix.add_apply, ite_eq_right hij]
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro S _
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro C _
    simp only [PairLinearization.pairRemainder, div_eq_mul_inv]
    ring

/-- Exact cancellation of the newest-root return in the actual later
derivative forcing. What remains is precisely the two single-H2 marks,
not an assumed small error or the whole pair remainder. -/
theorem wrapped_derivative_sub_rootPair_eq_single (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) :
    offdiagLift v (sourceDerivativeWeight τ.wrap v)-rootPairCoefficient τ d • freshRowLift τ v =
      rootSingleBoundaryCollision τ v := by
  rw [sourceDerivativeWeight_wrap_lift_eq_root_difference, rootRepeatedSampleCollision_eq,
    rootPairRemainder_eq_normal_add_single]
  abel

theorem verticalOtherCollision_eq_single_and_fresh (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) :
    verticalOtherCollision τ v = rootSingleBoundaryCollision τ v +
      rootPairCoefficient τ d •
        (FreshBoundaryPairContractions.boundaryPairRemainder τ v+
          FreshBoundaryPairContractions.otherFreshCoordinateCollision τ v)+
      FreshBoundaryPairContractions.boundaryPairRemainder τ.wrap v+
        FreshBoundaryPairContractions.otherFreshCoordinateCollision τ.wrap v := by
  rw [verticalOtherCollision, wrapped_derivative_sub_rootPair_eq_single]

end EllipsoidFitting.Graph.VerticalLongNormalOccupied
