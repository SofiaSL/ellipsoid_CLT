import graph.vertical.source.boundary_derivatives
import graph.offdiag.schur.nonroot_sample_response_opening

open Polynomial Matrix MeasureTheory
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.MPInsertion.GaussianIBP
open GaussianPolynomialEnergy GaussianGraphEnergy
open CompressedLiftGram ProperRecursion OriginalEstimatesProof HorizontalSpaceSupport WrapTelescope
open VerticalRootPairWick.OriginalSourceOpening

variable {d m : ℕ}

/-- The Gaussian number operator on one actual sample row, at variance1/d. -/
noncomputable def rowNumberOperator (r : Fin m) (P : SamplePoly d m) : SamplePoly d m :=
  ∑a : Fin d,(MvPolynomial.X (r,a)*MvPolynomial.pderiv (r,a) P-
    (d : ℝ)⁻¹ • MvPolynomial.pderiv (r,a) (MvPolynomial.pderiv (r,a) P))

 theorem rowNumberOperator_C (r : Fin m) (c : ℝ) :
    rowNumberOperator r (MvPolynomial.C c : SamplePoly d m)=0 := by
  simp only [rowNumberOperator,MvPolynomial.pderiv_C,map_zero,mul_zero,
    smul_zero,sub_zero,Finset.sum_const_zero]

 theorem rowNumberOperator_add (r : Fin m) (P Q : SamplePoly d m) :
    rowNumberOperator r (P+Q)=rowNumberOperator r P+rowNumberOperator r Q := by
  simp only [rowNumberOperator,map_add,mul_add,smul_add]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  abel

 theorem rowNumberOperator_smul (r : Fin m) (c : ℝ) (P : SamplePoly d m) :
    rowNumberOperator r (c • P)=c • rowNumberOperator r P := by
  simp only [rowNumberOperator,Derivation.map_smul,mul_smul_comm,smul_sub,
    Finset.smul_sum,smul_smul]
  apply Finset.sum_congr rfl
  intro a _
  rw [mul_comm (d : ℝ)⁻¹ c]

 theorem rowNumberOperator_sum {I : Type*} (r : Fin m) (s : Finset I)
    (P : I → SamplePoly d m) :
    rowNumberOperator r (∑i∈s,P i)=∑i∈s,rowNumberOperator r (P i) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty,map_zero] using rowNumberOperator_C (d:=d) r 0
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha,rowNumberOperator_add,ih,Finset.sum_insert ha]

 theorem rowNumberOperator_mul (r : Fin m) (P Q : SamplePoly d m) :
    rowNumberOperator r (P*Q)=rowNumberOperator r P*Q+P*rowNumberOperator r Q-
      (2*(d : ℝ)⁻¹) • ∑a : Fin d,
        MvPolynomial.pderiv (r,a) P*MvPolynomial.pderiv (r,a) Q := by
  unfold rowNumberOperator
  rw [Finset.sum_mul,Finset.mul_sum,Finset.smul_sum,
    ←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  simp only [MvPolynomial.pderiv_mul,map_add,MvPolynomial.smul_eq_C_mul,map_mul,map_ofNat]
  ring

 theorem rowNumberOperator_mul_of_disjoint (r : Fin m) (P Q : SamplePoly d m)
    (h : ∀a : Fin d,MvPolynomial.pderiv (r,a) P*MvPolynomial.pderiv (r,a) Q=0) :
    rowNumberOperator r (P*Q)=rowNumberOperator r P*Q+P*rowNumberOperator r Q := by
  rw [rowNumberOperator_mul]
  simp only [h,Finset.sum_const_zero,smul_zero,sub_zero]

 theorem rowNumberOperator_aeval_X (r s : Fin m) (c : Fin d) (p : ℝ[X]) :
    rowNumberOperator r (aeval (MvPolynomial.X (s,c) : SamplePoly d m) p)=
      if s=r then aeval (MvPolynomial.X (s,c) : SamplePoly d m)
        (X*p.derivative-C ((d : ℝ)⁻¹)*p.derivative.derivative) else 0 := by
  unfold rowNumberOperator
  by_cases hsr : s=r
  · subst s
    rw [ite_eq_left (Eq.refl r),Finset.sum_eq_single c]
    · simp only [pderiv_aeval_X,ite_true,map_sub,map_mul,aeval_X,aeval_C,
        Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul]
    · intro a _ hac
      have hne : (r,a)≠(r,c):=fun h=>hac (congrArg Prod.snd h)
      simp only [pderiv_aeval_X,ite_eq_right hne,mul_zero,map_zero,smul_zero,sub_zero]
    · intro hc
      exact (hc (Finset.mem_univ c)).elim
  · rw [ite_eq_right hsr]
    apply Finset.sum_eq_zero
    intro a _
    have hne : (r,a)≠(s,c):=fun h=>hsr (congrArg Prod.fst h).symm
    simp only [pderiv_aeval_X,ite_eq_right hne,mul_zero,map_zero,smul_zero,sub_zero]

 theorem rowNumberOperator_sampleHermite (r s : Fin m) (c : Fin d) (k : ℕ) :
    rowNumberOperator r (aeval (MvPolynomial.X (s,c) : SamplePoly d m) (sampleHermite d k))=
      (if s=r then (k : ℝ) else 0) •
        aeval (MvPolynomial.X (s,c) : SamplePoly d m) (sampleHermite d k) := by
  rw [rowNumberOperator_aeval_X,sampleHermite_numberOperator]
  by_cases hsr : s=r
  · simp only [ite_eq_left hsr,map_mul,aeval_C,Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc,one_mul]
  · simp only [ite_eq_right hsr,zero_smul]

 theorem rowNumberOperator_prod_of_separate {I : Type*}
    (r : Fin m) (label : I ↪ Fin m × Fin d) (f : I → SamplePoly d m) (degree : I → ℝ)
    (hdegree : ∀a,rowNumberOperator r (f a)=degree a • f a)
    (hvars : ∀a i,i≠label a→ MvPolynomial.pderiv i (f a)=0) (s : Finset I) :
    rowNumberOperator r (∏a∈s,f a)=(∑a∈s,degree a) • (∏a∈s,f a) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty,Finset.sum_empty,zero_smul,map_one] using
      rowNumberOperator_C (d:=d) r 1
  | @insert a s ha ih =>
    have hcross (c : Fin d) :
        MvPolynomial.pderiv (r,c) (f a)*MvPolynomial.pderiv (r,c) (∏b∈s,f b)=0 := by
      by_cases hi : (r,c)=label a
      · have hz : MvPolynomial.pderiv (r,c) (∏b∈s,f b)=0 := by
          apply pderiv_prod_eq_zero
          intro b hb
          apply hvars
          intro he
          have hab : a=b:=label.injective (hi.symm.trans he)
          exact ha (hab ▸ hb)
        rw [hz,mul_zero]
      · rw [hvars a (r,c) hi,zero_mul]
    rw [Finset.prod_insert ha,rowNumberOperator_mul_of_disjoint _ _ _ hcross,
      hdegree,ih,Finset.sum_insert ha]
    simp only [smul_mul_assoc,mul_smul_comm,add_smul]

 theorem rowNumberOperator_hermite_product {I : Type*}
    (r : Fin m) (label : I ↪ Fin m × Fin d) (degree : I → ℕ) (s : Finset I) :
    rowNumberOperator r (∏a∈s,
      aeval (MvPolynomial.X (label a) : SamplePoly d m) (sampleHermite d (degree a)))=
      (∑a∈s,if (label a).1=r then (degree a : ℝ) else 0) •
        (∏a∈s,aeval (MvPolynomial.X (label a) : SamplePoly d m) (sampleHermite d (degree a))) := by
  apply rowNumberOperator_prod_of_separate r label _ _
  · intro a
    exact rowNumberOperator_sampleHermite r (label a).1 (label a).2 (degree a)
  · intro a i hi
    simp only [pderiv_aeval_X,ite_eq_right hi]

 theorem rowNumberOperator_sourceLabel (r : Fin m) (τ : FramedShape)
    (s : Fin τ.squares ↪ Fin m) (c : Fin (τ.interior+2) ↪ Fin d) :
    rowNumberOperator r (sourceLabelPolynomial τ s c)=
      (∑q : Fin τ.squares,∑e : Fin (τ.interior+2),
        if s q=r then (τ.edge q e : ℝ) else 0) • sourceLabelPolynomial τ s c := by
  let label : (Fin τ.squares × Fin (τ.interior+2)) ↪ (Fin m × Fin d):=
    ⟨fun x=>(s x.1,c x.2),fun x y h=>
      Prod.ext (s.injective (congrArg Prod.fst h)) (c.injective (congrArg Prod.snd h))⟩
  have h:=rowNumberOperator_hermite_product r label (fun x=>τ.edge x.1 x.2) Finset.univ
  simp only [Fintype.prod_prod_type,Fintype.sum_prod_type] at h
  exact h

 theorem rowNumberOperator_sourceLabel_degreeFour (r : Fin m) (τ : FramedShape)
    (hτ : τ.DegreeFourRows) (s : Fin τ.squares ↪ Fin m)
    (c : Fin (τ.interior+2) ↪ Fin d) :
    rowNumberOperator r (sourceLabelPolynomial τ s c)=
      (if r∈Set.range s then (4 : ℝ) else 0) • sourceLabelPolynomial τ s c := by
  rw [rowNumberOperator_sourceLabel]
  have hrow (q : Fin τ.squares) : (∑e : Fin (τ.interior+2),(τ.edge q e : ℝ))=4 := by
    exact_mod_cast hτ q q.isLt
  have hsum : (∑q : Fin τ.squares,∑e : Fin (τ.interior+2),
      if s q=r then (τ.edge q e : ℝ) else 0)=if r∈Set.range s then (4 : ℝ) else 0 := by
    simp only [Finset.sum_ite_irrel,Finset.sum_const_zero,hrow]
    by_cases hr : r∈Set.range s
    · obtain ⟨q,hq⟩:=hr
      rw [ite_eq_left ⟨q,hq⟩,Finset.sum_eq_single q]
      · simp only [hq,ite_true]
      · intro j _ hjq
        have hne : s j≠r:=fun h=>hjq (s.injective (h.trans hq.symm))
        simp only [ite_eq_right hne]
      · intro hq'
        exact (hq' (Finset.mem_univ q)).elim
    · rw [ite_eq_right hr]
      apply Finset.sum_eq_zero
      intro q _
      have hne : s q≠r:=fun h=>hr ⟨q,h⟩
      simp only [ite_eq_right hne]
  rw [hsum]

noncomputable def rowNumberLinear (r : Fin m) : SamplePoly d m →ₗ[ℝ] SamplePoly d m where
  toFun:=rowNumberOperator r
  map_add':=rowNumberOperator_add r
  map_smul' c P:=by
    simpa only [RingHom.id_apply] using rowNumberOperator_smul r c P

noncomputable def rowNumberPolyMatrix {n : ℕ} (r : Fin m) :
    PolyMat (Fin m × Fin d) n →ₗ[ℝ] PolyMat (Fin m × Fin d) n :=
  (rowNumberLinear r).mapMatrix

@[simp] theorem rowNumberPolyMatrix_apply {n : ℕ} (r : Fin m)
    (K : PolyMat (Fin m × Fin d) n) (a b : Fin n) :
    rowNumberPolyMatrix r K a b=rowNumberOperator r (K a b) := rfl

 theorem rowNumberPolyMatrix_single {n : ℕ} (r : Fin m) (i j : Fin n) (P : SamplePoly d m) :
    rowNumberPolyMatrix r (Matrix.single i j P)=Matrix.single i j (rowNumberOperator r P) := by
  apply Matrix.ext
  intro a b
  simp only [rowNumberPolyMatrix_apply,Matrix.single_apply]
  split_ifs
  · rfl
  · simpa only [map_zero] using rowNumberOperator_C (d:=d) r 0

noncomputable def occupiedSourceMatrixPolynomial (τ : FramedShape) (r : Fin m) :
    PolyMat (Fin m × Fin d) d :=
  ∑s : Fin τ.squares ↪ Fin m,if r∈Set.range s then
    ∑c : Fin (τ.interior+2) ↪ Fin d,
      Matrix.single (c 0) (c 1) (sourceLabelPolynomial τ s c) else 0

/-- Exact occupancy projection for the ACTUAL source matrix. Each original
Hermite row has degree4, including its two original boundary h1 factors. -/
 theorem rowNumber_source_matrix (τ : FramedShape) (hτ : τ.DegreeFourRows) (r : Fin m) :
    rowNumberPolyMatrix r (τ.toShape.matrixPolynomial d m)=
      (4 : ℝ) • occupiedSourceMatrixPolynomial τ r := by
  rw [source_matrixPolynomial_eq_label_singles,map_sum]
  simp only [map_sum,rowNumberPolyMatrix_single,rowNumberOperator_sourceLabel_degreeFour r τ hτ,
    occupiedSourceMatrixPolynomial,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hr : r∈Set.range s
  · simp only [ite_eq_left hr,Finset.smul_sum,Matrix.smul_single]
  · simp only [ite_eq_right hr,zero_smul,Matrix.single_zero,Finset.sum_const_zero,smul_zero]

noncomputable def sourceConstraintRow (r : Fin m) :
    PolyMat (Fin m × Fin d) d →ₗ[ℝ] SamplePoly d m where
  toFun K:=∑a : Fin d,∑b : Fin d,MvPolynomial.X (r,a)*K a b*MvPolynomial.X (r,b)
  map_add' K L:=by
    simp only [Matrix.add_apply,mul_add,add_mul,Finset.sum_add_distrib]
  map_smul' c K:=by
    simp only [Matrix.smul_apply,mul_smul_comm,smul_mul_assoc,Finset.smul_sum,RingHom.id_apply]

 theorem sourceConstraintRow_single (r : Fin m) (i j : Fin d) (P : SamplePoly d m) :
    sourceConstraintRow r (Matrix.single i j P)=MvPolynomial.X (r,i)*P*MvPolynomial.X (r,j) := by
  simp only [sourceConstraintRow,LinearMap.coe_mk,AddHom.coe_mk,Matrix.single_apply,
    mul_ite,ite_mul,mul_zero,zero_mul,ite_and]
  simp

 theorem sourceConstraintRow_occupied (τ : FramedShape) (r : Fin m) :
    sourceConstraintRow (d:=d) r (occupiedSourceMatrixPolynomial τ r)=sourceOccupiedPolynomial τ r := by
  simp only [occupiedSourceMatrixPolynomial,map_sum,sourceOccupiedPolynomial]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hr : r∈Set.range s
  · simp only [ite_eq_left hr,map_sum,sourceConstraintRow_single]
    apply Finset.sum_congr rfl
    intro c _
    ring
  · simp only [ite_eq_right hr,map_zero]

 theorem sourceConstraintRow_eval (r : Fin m) (K : PolyMat (Fin m × Fin d) d)
    (v : Fin m → Fin d → ℝ) :
    MvPolynomial.eval (fun rc=>v rc.1 rc.2) (sourceConstraintRow r K)=
      constraintMap v (evalPolyMatrix (fun rc=>v rc.1 rc.2) K) r := by
  simp only [sourceConstraintRow,LinearMap.coe_mk,AddHom.coe_mk,map_sum,map_mul,
    MvPolynomial.eval_X,constraintMap_apply,Matrix.mulVec,dotProduct,Finset.mul_sum,
    evalPolyMatrix_apply]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- The sourceOccupied ledger is exactly a contraction of the row number
operator of the same original source matrix; this holds before expectation. -/
 theorem sourceOccupied_eq_rowNumber (τ : FramedShape) (hτ : τ.DegreeFourRows) (r : Fin m) :
    (4 : ℝ) • sourceOccupiedPolynomial (d:=d) τ r=
      sourceConstraintRow r (rowNumberPolyMatrix r (τ.toShape.matrixPolynomial d m)) := by
  rw [rowNumber_source_matrix τ hτ,map_smul,sourceConstraintRow_occupied]

noncomputable def rowNumberSourceResponse (τ : FramedShape) (v : Fin m → Fin d → ℝ) :
    Fin m → ℝ :=fun r=>constraintMap v
      (evalPolyMatrix (fun rc=>v rc.1 rc.2)
        (rowNumberPolyMatrix r (τ.toShape.matrixPolynomial d m))) r

 theorem sourceOccupiedSampleWeight_eq_rowNumber (τ : FramedShape) (hτ : τ.DegreeFourRows)
    (v : Fin m → Fin d → ℝ) :
    sourceOccupiedSampleWeight τ v=(1/4 : ℝ) • rowNumberSourceResponse τ v := by
  funext r
  have h:=congrArg (MvPolynomial.eval (fun rc=>v rc.1 rc.2))
    (sourceOccupied_eq_rowNumber (d:=d) τ hτ r)
  rw [MvPolynomial.smul_eval,sourceOccupiedPolynomial_eval,sourceConstraintRow_eval] at h
  change sourceOccupiedSampleWeight τ v r=(1/4 : ℝ)*rowNumberSourceResponse τ v r
  change 4*sourceOccupiedSampleWeight τ v r=rowNumberSourceResponse τ v r at h
  linarith only [h]

/-- The whole polynomial propagation uses the SAME original kernel. -/
 theorem polynomial_occupied_response_eq_rowNumber (τ : FramedShape) (hτ : τ.DegreeFourRows)
    (v : Fin m → Fin d → ℝ) (p : ℝ[X]) :
    aeval (offdiagGram v) p*ᵥsourceOccupiedSampleWeight τ v=
      (1/4 : ℝ) • (aeval (offdiagGram v) p*ᵥrowNumberSourceResponse τ v) := by
  rw [sourceOccupiedSampleWeight_eq_rowNumber τ hτ,Matrix.mulVec_smul]

 theorem repeatedSampleCollision_eq_rowNumber_lift (τ : FramedShape) (hτ : τ.DegreeFourRows)
    (v : Fin m → Fin d → ℝ) :
    SeedFirstWrapContractions.repeatedSampleCollision τ v=
      (1/4 : ℝ) • offdiagLift v (rowNumberSourceResponse τ v) := by
  rw [←NonrootSampleOpening.sourceOccupiedSampleWeight_lift,
    sourceOccupiedSampleWeight_eq_rowNumber τ hτ,map_smul]

 theorem propagated_repeatedSampleCollision_eq_rowNumber_lift
    (τ : FramedShape) (hτ : τ.DegreeFourRows) (v : Fin m → Fin d → ℝ) (p : ℝ[X]) :
    aeval (offdiagLiftConstraint v) p (SeedFirstWrapContractions.repeatedSampleCollision τ v)=
      (1/4 : ℝ) • offdiagLift v (aeval (offdiagGram v) p*ᵥrowNumberSourceResponse τ v) := by
  rw [NonrootSampleOpening.propagated_repeatedSampleCollision,
    polynomial_occupied_response_eq_rowNumber τ hτ,map_smul]

 theorem sourceOccupiedSampleWeight_stem_eq_rowNumber (τ : FramedShape)
    (hτ : ProperHorizontalShape τ) (l : ℕ) (v : Fin m → Fin d → ℝ) :
    sourceOccupiedSampleWeight (FramedShape.stem l τ) v=
      (1/4 : ℝ) • rowNumberSourceResponse (FramedShape.stem l τ) v :=
  sourceOccupiedSampleWeight_eq_rowNumber _
    (FramedShape.stem_degreeFourRows l (InitialWrapHermite.degreeFourRows_of_horizontalShape hτ)) v

end EllipsoidFitting.Graph.MPInsertion.GaussianIBP
