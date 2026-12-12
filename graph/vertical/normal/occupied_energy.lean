import graph.vertical.row.number

open Polynomial Matrix MeasureTheory
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MPInsertion.GaussianIBP
open GaussianPolynomialEnergy GaussianGraphEnergy

variable {d m : ℕ}

 theorem rowNumber_occupiedSourceMatrix (τ : FramedShape) (hτ : τ.DegreeFourRows) (r : Fin m) :
    rowNumberPolyMatrix r (occupiedSourceMatrixPolynomial (d:=d) τ r)=
      (4 : ℝ) • occupiedSourceMatrixPolynomial τ r := by
  simp only [occupiedSourceMatrixPolynomial,map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hr : r∈Set.range s
  · simp only [map_sum,rowNumberPolyMatrix_single,
      rowNumberOperator_sourceLabel_degreeFour r τ hτ,ite_eq_left hr,
      Finset.smul_sum,Matrix.smul_single]
  · simp only [ite_eq_right hr,map_zero,smul_zero]

 theorem doubleCreationRow_occupied (τ : FramedShape) (r : Fin m) :
    doubleCreationRow (d:=d) r (occupiedSourceMatrixPolynomial τ r)=
      sourceNormalOccupiedPolynomial τ r := by
  simp only [occupiedSourceMatrixPolynomial,map_sum,sourceNormalOccupiedPolynomial]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hr : r∈Set.range s
  · simp only [ite_eq_left hr,map_sum,doubleCreationRow_single]
  · simp only [ite_eq_right hr,map_zero]

 theorem normalOccupied_rowNumber_eigenvector (τ : FramedShape) (hτ : τ.DegreeFourRows)
    (r : Fin m) :
    rowNumberOperator r (sourceNormalOccupiedPolynomial (d:=d) τ r)=
      (6 : ℝ) • sourceNormalOccupiedPolynomial τ r := by
  rw [←doubleCreationRow_occupied]
  apply doubleCreationRow_eigenvector
  intro a b
  have h:=congrArg (fun K : PolyMat (Fin m × Fin d) d=>K a b)
    (rowNumber_occupiedSourceMatrix (d:=d) τ hτ r)
  simpa only [rowNumberPolyMatrix_apply,Matrix.smul_apply] using h

 theorem sum_rowNumberOperator (P : SamplePoly d m) :
    (∑r : Fin m,rowNumberOperator r P)=numberOperator P := by
  simp only [rowNumberOperator,numberOperator,Fintype.sum_prod_type]

 theorem source_fourierDegree_eq_four_squares (τ : FramedShape) (hτ : τ.DegreeFourRows) :
    fourierDegree τ.toShape=4*(τ.squares : ℝ) := by
  unfold fourierDegree
  have hrow (q : Fin τ.squares) :
      (∑e : Fin (τ.interior+2),(τ.edge q e : ℝ))=4 := by
    exact_mod_cast hτ q q.isLt
  change (∑q : Fin τ.squares,∑e : Fin (τ.interior+2),(τ.edge q e : ℝ))=_
  simp only [hrow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

/-- Original row occupancy is an exact finite source influence identity.
There is no loss of a factor m when all occupied sample rows are summed. -/
 theorem sum_occupiedSourceMatrix (τ : FramedShape) (hτ : τ.DegreeFourRows) :
    (∑r : Fin m,occupiedSourceMatrixPolynomial (d:=d) τ r)=
      (τ.squares : ℝ) • τ.toShape.matrixPolynomial d m := by
  apply Matrix.ext
  intro a b
  simp only [Matrix.sum_apply,Matrix.smul_apply]
  have hentry (r : Fin m) :
      rowNumberOperator r (τ.toShape.matrixPolynomial d m a b)=
        (4 : ℝ) • occupiedSourceMatrixPolynomial τ r a b := by
    have h:=congrArg (fun K : PolyMat (Fin m × Fin d) d=>K a b)
      (rowNumber_source_matrix (d:=d) τ hτ r)
    simpa only [rowNumberPolyMatrix_apply,Matrix.smul_apply] using h
  have hsum : (4 : ℝ) • (∑r : Fin m,occupiedSourceMatrixPolynomial τ r a b)=
      (4*(τ.squares : ℝ)) • τ.toShape.matrixPolynomial d m a b := by
    rw [Finset.smul_sum]
    simp only [←hentry]
    rw [sum_rowNumberOperator,matrixPolynomial_numberOperator,
      source_fourierDegree_eq_four_squares τ hτ]
  have h:=congrArg (fun P : SamplePoly d m=>(1/4 : ℝ) • P) hsum
  simpa only [smul_smul,show (1/4 : ℝ)*4=1 by norm_num,one_smul,
    show (1/4 : ℝ)*(4*(τ.squares : ℝ))=(τ.squares : ℝ) by ring] using h

 theorem occupiedSourceMatrix_energy_projection (τ : FramedShape) (hτ : τ.DegreeFourRows)
    (r : Fin m) (a b : Fin d) :
    expectation d m ((occupiedSourceMatrixPolynomial τ r a b)^2)=
      expectation d m (τ.toShape.matrixPolynomial d m a b*occupiedSourceMatrixPolynomial τ r a b) := by
  have hN:=congrArg (fun K : PolyMat (Fin m × Fin d) d=>K a b)
    (rowNumber_source_matrix (d:=d) τ hτ r)
  have hO:=congrArg (fun K : PolyMat (Fin m × Fin d) d=>K a b)
    (rowNumber_occupiedSourceMatrix (d:=d) τ hτ r)
  simp only [rowNumberPolyMatrix_apply,Matrix.smul_apply] at hN hO
  have h:=expectation_rowNumber_mul r (τ.toShape.matrixPolynomial d m a b)
    (occupiedSourceMatrixPolynomial τ r a b)
  rw [hN,hO,smul_mul_assoc,mul_smul_comm,map_smul,map_smul] at h
  simp only [smul_eq_mul,pow_two] at h ⊢
  linarith only [h]

/-- The total occupied-row source energy is exactly the number of original
source rows times the original source energy, rather than m times it. -/
 theorem occupiedSourceMatrix_energy_sum (τ : FramedShape) (hτ : τ.DegreeFourRows)
    (a b : Fin d) :
    (∑r : Fin m,expectation d m ((occupiedSourceMatrixPolynomial τ r a b)^2))=
      (τ.squares : ℝ)*expectation d m ((τ.toShape.matrixPolynomial d m a b)^2) := by
  have hsum:=congrArg (fun K : PolyMat (Fin m × Fin d) d=>K a b)
    (sum_occupiedSourceMatrix (d:=d) (m:=m) τ hτ)
  simp only [Matrix.sum_apply,Matrix.smul_apply] at hsum
  calc
    _=∑r : Fin m,expectation d m
        (τ.toShape.matrixPolynomial d m a b*occupiedSourceMatrixPolynomial τ r a b) := by
      apply Finset.sum_congr rfl
      intro r _
      exact occupiedSourceMatrix_energy_projection τ hτ r a b
    _=expectation d m (τ.toShape.matrixPolynomial d m a b*
        (∑r : Fin m,occupiedSourceMatrixPolynomial τ r a b)):=by rw [Finset.mul_sum,map_sum]
    _=_:=by rw [hsum,mul_smul_comm,map_smul];simp only [smul_eq_mul,pow_two]

 theorem normalOccupied_second_moment_le (τ : FramedShape) (hτ : τ.DegreeFourRows)
    (r : Fin m) :
    expectation d m ((sourceNormalOccupiedPolynomial τ r)^2)≤
      30*((d : ℝ)⁻¹)^2*∑a : Fin d,∑b : Fin d,
        expectation d m ((occupiedSourceMatrixPolynomial τ r a b)^2) := by
  rw [←doubleCreationRow_occupied]
  apply doubleCreationRow_second_moment_le
  intro a b
  have h:=congrArg (fun K : PolyMat (Fin m × Fin d) d=>K a b)
    (rowNumber_occupiedSourceMatrix (d:=d) τ hτ r)
  simpa only [rowNumberPolyMatrix_apply,Matrix.smul_apply] using h

/-- Quantitative actual normal-occupied sector bound. Every original source
embedding, source Hermite factor and occupied row remains in the object.
The only size factor is the original number of source rows. -/
 theorem normalOccupied_total_second_moment_le (τ : FramedShape) (hτ : τ.DegreeFourRows) :
    (∑r : Fin m,expectation d m ((sourceNormalOccupiedPolynomial (d:=d) τ r)^2))≤
      30*(τ.squares : ℝ)*((d : ℝ)⁻¹)^2*
        (∑a : Fin d,∑b : Fin d,expectation d m ((τ.toShape.matrixPolynomial d m a b)^2)) := by
  calc
    _≤∑r : Fin m,30*((d : ℝ)⁻¹)^2*
        (∑a : Fin d,∑b : Fin d,expectation d m ((occupiedSourceMatrixPolynomial τ r a b)^2)) := by
      apply Finset.sum_le_sum
      intro r _
      exact normalOccupied_second_moment_le τ hτ r
    _=(30*((d : ℝ)⁻¹)^2)*
        (∑r : Fin m,∑a : Fin d,∑b : Fin d,
          expectation d m ((occupiedSourceMatrixPolynomial τ r a b)^2)):=by rw [Finset.mul_sum]
    _=(30*((d : ℝ)⁻¹)^2)*
        (∑a : Fin d,∑b : Fin d,∑r : Fin m,
          expectation d m ((occupiedSourceMatrixPolynomial τ r a b)^2)) := by
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _=_:=by
      simp only [occupiedSourceMatrix_energy_sum τ hτ,←Finset.mul_sum]
      ring

noncomputable def normalOccupiedSampleWeight (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) : Fin m → ℝ :=fun r=>
  MvPolynomial.eval (fun rc=>v rc.1 rc.2) (sourceNormalOccupiedPolynomial τ r)

/-- The same bound on the literal real Gaussian sample and actual source
matrix. This wrapper removes all polynomial representation from the bound. -/
 theorem integral_normalOccupied_energy_le (τ : FramedShape) (hτ : τ.DegreeFourRows) :
    (∫v : Fin m → Fin d → ℝ,
      normalOccupiedSampleWeight τ v ⬝ᵥ normalOccupiedSampleWeight τ v ∂gaussianSample d m)≤
      (30*(τ.squares : ℝ)*((d : ℝ)⁻¹)^2)*
        (∫v : Fin m → Fin d → ℝ,
          frobInner (τ.toShape.matrix v) (τ.toShape.matrix v) ∂gaussianSample d m) := by
  have hint (r : Fin m) : IsPolyFn (fun v : Fin m → Fin d → ℝ=>normalOccupiedSampleWeight τ v r) :=
    ⟨sourceNormalOccupiedPolynomial τ r,fun _=>rfl⟩
  have hl : (∫v : Fin m → Fin d → ℝ,
      normalOccupiedSampleWeight τ v ⬝ᵥ normalOccupiedSampleWeight τ v ∂gaussianSample d m)=
      ∑r : Fin m,expectation d m ((sourceNormalOccupiedPolynomial τ r)^2) := by
    simp only [dotProduct]
    rw [integral_finsetSum _ (fun r _=>(hint r|>.mul (hint r)).integrable)]
    apply Finset.sum_congr rfl
    intro r _
    simp only [expectation, LinearMap.coe_mk, AddHom.coe_mk]
    apply integral_congr_ae
    filter_upwards [] with v
    simp only [normalOccupiedSampleWeight,pow_two,map_mul]
  have hr : (∫v : Fin m → Fin d → ℝ,
      frobInner (τ.toShape.matrix v) (τ.toShape.matrix v) ∂gaussianSample d m)=
      ∑a : Fin d,∑b : Fin d,expectation d m ((τ.toShape.matrixPolynomial d m a b)^2) := by
    simp only [frobInner_eq_sum]
    rw [integral_finsetSum _ (fun a _=>(IsPolyFn.sum _ (fun b _=>
      (τ.toShape.matrix_isPolyFn a b).mul (τ.toShape.matrix_isPolyFn a b))).integrable)]
    apply Finset.sum_congr rfl
    intro a _
    rw [integral_finsetSum _ (fun b _=>
      ((τ.toShape.matrix_isPolyFn a b).mul (τ.toShape.matrix_isPolyFn a b)).integrable)]
    apply Finset.sum_congr rfl
    intro b _
    simp only [expectation, LinearMap.coe_mk, AddHom.coe_mk]
    apply integral_congr_ae
    filter_upwards [] with v
    simp only [pow_two,map_mul,BipartiteShape.matrixPolynomial_eval]
  rw [hl,hr]
  exact normalOccupied_total_second_moment_le τ hτ

end EllipsoidFitting.Graph.MPInsertion.GaussianIBP
