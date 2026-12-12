import graph.vertical.original_source_ibp
import graph.vertical.graph.gaussian_energy
import graph.offdiag.schur.original.root_receiver_alphabet
import Mathlib.Data.Matrix.Basis
import graph.vertical.initial.mp_defect

/-!
# Boundary derivatives

This module collects the following parts, each in its own section:

- `creation_opening`
- `creation_matrix_opening`
- `boundary_derivatives`
-/

/-! ## `creation_opening` -/

section

open Matrix Polynomial MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MPInsertion.GaussianIBP
open CompressedLiftGram ProperRecursion OriginalEstimatesProof GaussianPolynomialEnergy
open GaussianGraphEnergy VerticalRootPairWick.OriginalSourceOpening

variable {d m : ℕ}

noncomputable def sourceLabelPolynomial (τ : FramedShape)
    (s : Fin τ.squares ↪ Fin m) (c : Fin (τ.interior+2) ↪ Fin d) : SamplePoly d m :=
  ∏q : Fin τ.squares,∏e : Fin (τ.interior+2),
    aeval (MvPolynomial.X (s q,c e) : SamplePoly d m) (sampleHermite d (τ.edge q e))

 theorem sourceLabelPolynomial_eval (τ : FramedShape)
    (s : Fin τ.squares ↪ Fin m) (c : Fin (τ.interior+2) ↪ Fin d)
    (v : Fin m → Fin d → ℝ) :
    MvPolynomial.eval (fun rc=>v rc.1 rc.2) (sourceLabelPolynomial τ s c)=
      τ.toShape.labelingWeight v s c := by
  simp only [sourceLabelPolynomial,map_prod,BipartiteShape.labelingWeight]
  apply Finset.prod_congr rfl
  intro q _
  apply Finset.prod_congr rfl
  intro e _
  change MvPolynomial.eval (fun rc=>v rc.1 rc.2)
    ((sampleHermite d (τ.edge q e)).eval₂ MvPolynomial.C (MvPolynomial.X (s q,c e)))=_
  rw [Polynomial.hom_eval₂]
  simp [MvPolynomial.eval,FramedShape.toShape]
  rfl

/-- Actual source derivatives are supported on the original occupied rows. -/
 theorem sourceLabelPolynomial_pderiv_fresh (τ : FramedShape)
    (s : Fin τ.squares ↪ Fin m) (c : Fin (τ.interior+2) ↪ Fin d)
    (r : Fin m) (a : Fin d) (hr : r∉Set.range s) :
    MvPolynomial.pderiv (r,a) (sourceLabelPolynomial τ s c)=0 := by
  unfold sourceLabelPolynomial
  apply pderiv_prod_eq_zero
  intro q _
  apply pderiv_prod_eq_zero
  intro e _
  have hne : (r,a)≠(s q,c e) := by
    intro h
    exact hr ⟨q,(congrArg Prod.fst h).symm⟩
  simp only [pderiv_aeval_X,ite_eq_right hne]

noncomputable def gaussianCreation (i : Fin m × Fin d) (P : SamplePoly d m) : SamplePoly d m :=
  MvPolynomial.X i*P-(d : ℝ)⁻¹ • MvPolynomial.pderiv i P

 theorem expectation_creation_mul (i : Fin m × Fin d) (P Q : SamplePoly d m) :
    expectation d m (gaussianCreation i P*Q)=
      (d : ℝ)⁻¹*expectation d m (P*MvPolynomial.pderiv i Q) := by
  have h:=expectation_X_mul i (P*Q)
  rw [MvPolynomial.pderiv_mul,map_add] at h
  simp only [gaussianCreation,sub_mul,smul_mul_assoc,map_sub,map_smul,smul_eq_mul]
  rw [mul_assoc]
  linarith only [h]

 theorem gaussianCreation_twice (i j : Fin m × Fin d) (hij : i≠j) (P : SamplePoly d m) :
    gaussianCreation i (gaussianCreation j P)=
      MvPolynomial.X i*MvPolynomial.X j*P-
        (d : ℝ)⁻¹ • (MvPolynomial.X i*MvPolynomial.pderiv j P+
          MvPolynomial.X j*MvPolynomial.pderiv i P)+
        ((d : ℝ)⁻¹)^2 • MvPolynomial.pderiv i (MvPolynomial.pderiv j P) := by
  simp only [gaussianCreation,map_sub,Derivation.map_smul,MvPolynomial.pderiv_mul,
    MvPolynomial.pderiv_X_of_ne (Ne.symm hij),zero_mul,zero_add]
  simp only [MvPolynomial.smul_eq_C_mul,map_pow]
  ring

 theorem expectation_creation_twice_mul (i j : Fin m × Fin d) (P Q : SamplePoly d m) :
    expectation d m (gaussianCreation i (gaussianCreation j P)*Q)=
      ((d : ℝ)⁻¹)^2*expectation d m (P*MvPolynomial.pderiv j (MvPolynomial.pderiv i Q)) := by
  rw [expectation_creation_mul,expectation_creation_mul,pow_two,mul_assoc]

noncomputable def sourceOccupiedPolynomial (τ : FramedShape) (r : Fin m) : SamplePoly d m :=
  ∑s : Fin τ.squares ↪ Fin m,if r∈Set.range s then
    ∑c : Fin (τ.interior+2) ↪ Fin d,
      MvPolynomial.X (r,c 0)*MvPolynomial.X (r,c 1)*sourceLabelPolynomial τ s c else 0

 theorem sourceOccupiedPolynomial_eval (τ : FramedShape) (r : Fin m)
    (v : Fin m → Fin d → ℝ) :
    MvPolynomial.eval (fun rc=>v rc.1 rc.2) (sourceOccupiedPolynomial τ r)=
      sourceOccupiedSampleWeight τ v r := by
  simp only [sourceOccupiedPolynomial,sourceOccupiedSampleWeight,map_sum]
  apply Finset.sum_congr rfl
  intro s _
  split_ifs
  · simp only [map_sum,map_mul,MvPolynomial.eval_X,sourceLabelPolynomial_eval,
      sourceColumnScalar]
  · exact map_zero _

noncomputable def sourceNormalOccupiedPolynomial (τ : FramedShape) (r : Fin m) : SamplePoly d m :=
  ∑s : Fin τ.squares ↪ Fin m,if r∈Set.range s then
    ∑c : Fin (τ.interior+2) ↪ Fin d,
      gaussianCreation (r,c 0) (gaussianCreation (r,c 1) (sourceLabelPolynomial τ s c)) else 0

/-- The complete original-row contraction; fresh rows are absent because
those actual source derivatives are zero, not because they are estimated. -/
noncomputable def sourceSingleContractionPolynomial (τ : FramedShape) (r : Fin m) : SamplePoly d m :=
  ∑s : Fin τ.squares ↪ Fin m,∑c : Fin (τ.interior+2) ↪ Fin d,
    (MvPolynomial.X (r,c 0)*MvPolynomial.pderiv (r,c 1) (sourceLabelPolynomial τ s c)+
      MvPolynomial.X (r,c 1)*MvPolynomial.pderiv (r,c 0) (sourceLabelPolynomial τ s c))

noncomputable def sourceDoubleContractionPolynomial (τ : FramedShape) (r : Fin m) : SamplePoly d m :=
  ∑s : Fin τ.squares ↪ Fin m,∑c : Fin (τ.interior+2) ↪ Fin d,
    MvPolynomial.pderiv (r,c 0) (MvPolynomial.pderiv (r,c 1) (sourceLabelPolynomial τ s c))

/-- Exact creation/contraction opening of the literal occupied source.
Both boundary orientations and the signed double contraction are retained. -/
 theorem sourceOccupiedPolynomial_eq_creation_contractions (τ : FramedShape) (r : Fin m) :
    sourceOccupiedPolynomial (d:=d) τ r=sourceNormalOccupiedPolynomial τ r+
      (d : ℝ)⁻¹ • sourceSingleContractionPolynomial τ r-
        ((d : ℝ)⁻¹)^2 • sourceDoubleContractionPolynomial τ r := by
  simp only [sourceOccupiedPolynomial,sourceNormalOccupiedPolynomial,
    sourceSingleContractionPolynomial,sourceDoubleContractionPolynomial,
    Finset.smul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hr : r∈Set.range s
  · simp only [ite_eq_left hr]
    rw [←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro c _
    have hc : c (0 : Fin (τ.interior+2))≠c 1 := by
      intro h
      have hh:=congrArg Fin.val (c.injective h)
      norm_num at hh
    have hij : (r,c (0 : Fin (τ.interior+2)))≠(r,c 1) :=
      fun h=>hc (congrArg Prod.snd h)
    rw [gaussianCreation_twice _ _ hij]
    abel
  · simp only [ite_eq_right hr]
    have hz (c : Fin (τ.interior+2) ↪ Fin d) (a : Fin d) :
        MvPolynomial.pderiv (r,a) (sourceLabelPolynomial τ s c)=0 :=
      sourceLabelPolynomial_pderiv_fresh τ s c r a hr
    simp only [hz,map_zero,mul_zero,add_zero,Finset.sum_const_zero,smul_zero,sub_zero]

/-- The creation part transfers BOTH original root ports onto the arbitrary
moment test; no derivative remains hidden on the original source. -/
 theorem expectation_normal_occupied_mul (τ : FramedShape) (r : Fin m) (Q : SamplePoly d m) :
    expectation d m (sourceNormalOccupiedPolynomial τ r*Q)=
      ((d : ℝ)⁻¹)^2*(∑s : Fin τ.squares ↪ Fin m,if r∈Set.range s then
        ∑c : Fin (τ.interior+2) ↪ Fin d,
          expectation d m (sourceLabelPolynomial τ s c*
            MvPolynomial.pderiv (r,c 1) (MvPolynomial.pderiv (r,c 0) Q)) else 0) := by
  simp only [sourceNormalOccupiedPolynomial,Finset.sum_mul,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hr : r∈Set.range s
  · simp only [ite_eq_left hr,Finset.sum_mul,map_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    exact expectation_creation_twice_mul _ _ _ _
  · simp only [ite_eq_right hr,zero_mul,map_zero,mul_zero]

/-- Literal sourceOccupiedSampleWeight, opened against an arbitrary test.
This is an exact source-row identity, with all three signed sectors explicit. -/
 theorem integral_sourceOccupied_mul_test (τ : FramedShape) (r : Fin m) (Q : SamplePoly d m) :
    (∫v : Fin m → Fin d → ℝ,sourceOccupiedSampleWeight τ v r*
      MvPolynomial.eval (fun rc=>v rc.1 rc.2) Q ∂gaussianSample d m)=
      ((d : ℝ)⁻¹)^2*(∑s : Fin τ.squares ↪ Fin m,if r∈Set.range s then
        ∑c : Fin (τ.interior+2) ↪ Fin d,
          expectation d m (sourceLabelPolynomial τ s c*
            MvPolynomial.pderiv (r,c 1) (MvPolynomial.pderiv (r,c 0) Q)) else 0)+
      (d : ℝ)⁻¹*expectation d m (sourceSingleContractionPolynomial τ r*Q)-
        ((d : ℝ)⁻¹)^2*expectation d m (sourceDoubleContractionPolynomial τ r*Q) := by
  have he : (∫v : Fin m → Fin d → ℝ,sourceOccupiedSampleWeight τ v r*
      MvPolynomial.eval (fun rc=>v rc.1 rc.2) Q ∂gaussianSample d m)=
      expectation d m (sourceOccupiedPolynomial τ r*Q) := by
    apply integral_congr_ae
    filter_upwards [] with v
    simp only [map_mul,sourceOccupiedPolynomial_eval]
  rw [he,sourceOccupiedPolynomial_eq_creation_contractions,sub_mul,add_mul,
    smul_mul_assoc,smul_mul_assoc,map_sub,map_add,map_smul,map_smul,
    expectation_normal_occupied_mul]
  rfl

end EllipsoidFitting.Graph.MPInsertion.GaussianIBP

end

/-! ## `creation_matrix_opening` -/

section

open Matrix Polynomial MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MPInsertion.GaussianIBP
open ProperRecursion OriginalEstimatesProof GaussianPolynomialEnergy

variable {d m : ℕ}

/-- Root coordinates are the actual source boundary labels. -/
 theorem source_matrixPolynomial_eq_label_singles (τ : FramedShape) :
    τ.toShape.matrixPolynomial d m=
      ∑s : Fin τ.squares ↪ Fin m,∑c : Fin (τ.interior+2) ↪ Fin d,
        Matrix.single (c 0) (c 1) (sourceLabelPolynomial τ s c) := by
  have hl : τ.toShape.left=(0 : Fin (τ.interior+2)) := by
    apply Fin.ext
    rfl
  have hr : τ.toShape.right=(1 : Fin (τ.interior+2)) := by
    apply Fin.ext
    change 1=1%(τ.interior+2)
    rw [Nat.mod_eq_of_lt (by omega : 1<τ.interior+2)]
  apply Matrix.ext
  intro a b
  simp only [Matrix.sum_apply,Matrix.single_apply,BipartiteShape.matrixPolynomial,hl,hr]
  rfl

noncomputable def sourceSingleDerivativeRow (r : Fin m) :
    PolyMat (Fin m × Fin d) d →ₗ[ℝ] SamplePoly d m where
  toFun K:=∑a : Fin d,∑b : Fin d,
    (MvPolynomial.X (r,a)*MvPolynomial.pderiv (r,b) (K a b)+
      MvPolynomial.X (r,b)*MvPolynomial.pderiv (r,a) (K a b))
  map_add' K L:=by
    simp only [Matrix.add_apply,map_add,mul_add,Finset.sum_add_distrib]
    abel
  map_smul' c K:=by
    simp only [Matrix.smul_apply,Derivation.map_smul,mul_smul_comm,
      ←smul_add,Finset.smul_sum,RingHom.id_apply]

noncomputable def sourceDoubleDerivativeRow (r : Fin m) :
    PolyMat (Fin m × Fin d) d →ₗ[ℝ] SamplePoly d m where
  toFun K:=∑a : Fin d,∑b : Fin d,
    MvPolynomial.pderiv (r,a) (MvPolynomial.pderiv (r,b) (K a b))
  map_add' K L:=by
    simp only [Matrix.add_apply,map_add,Finset.sum_add_distrib]
  map_smul' c K:=by
    simp only [Matrix.smul_apply,Derivation.map_smul,Finset.smul_sum,RingHom.id_apply]

 theorem sourceSingleDerivativeRow_single (r : Fin m) (i j : Fin d) (P : SamplePoly d m) :
    sourceSingleDerivativeRow r (Matrix.single i j P)=
      MvPolynomial.X (r,i)*MvPolynomial.pderiv (r,j) P+
        MvPolynomial.X (r,j)*MvPolynomial.pderiv (r,i) P := by
  simp only [sourceSingleDerivativeRow,LinearMap.coe_mk,AddHom.coe_mk,Matrix.single_apply,
    apply_ite,map_zero,mul_zero,Finset.sum_add_distrib,ite_and]
  simp

 theorem sourceDoubleDerivativeRow_single (r : Fin m) (i j : Fin d) (P : SamplePoly d m) :
    sourceDoubleDerivativeRow r (Matrix.single i j P)=
      MvPolynomial.pderiv (r,i) (MvPolynomial.pderiv (r,j) P) := by
  simp only [sourceDoubleDerivativeRow,LinearMap.coe_mk,AddHom.coe_mk,Matrix.single_apply,
    apply_ite,map_zero,ite_and]
  simp

/-- The first two source-derivative branches are exactly the two original
boundary orientations in the occupied-source contraction. -/
 theorem sourceSingleContraction_eq_actual_source_derivative (τ : FramedShape) (r : Fin m) :
    sourceSingleContractionPolynomial (d:=d) τ r=
      sourceSingleDerivativeRow r (τ.toShape.matrixPolynomial d m) := by
  rw [source_matrixPolynomial_eq_label_singles,map_sum]
  simp only [map_sum,sourceSingleDerivativeRow_single,sourceSingleContractionPolynomial]

/-- The signed second contraction is the literal mixed Hessian of that
same original source matrix. -/
 theorem sourceDoubleContraction_eq_actual_source_hessian (τ : FramedShape) (r : Fin m) :
    sourceDoubleContractionPolynomial (d:=d) τ r=
      sourceDoubleDerivativeRow r (τ.toShape.matrixPolynomial d m) := by
  rw [source_matrixPolynomial_eq_label_singles,map_sum]
  simp only [map_sum,sourceDoubleDerivativeRow_single,sourceDoubleContractionPolynomial]

/-- No assumed remainder: actual occupied source minus the explicitly
created source equals actual matrix gradient/Hessian contractions. -/
 theorem sourceOccupied_eq_normal_plus_actual_source_derivatives (τ : FramedShape) (r : Fin m) :
    sourceOccupiedPolynomial (d:=d) τ r=sourceNormalOccupiedPolynomial τ r+
      (d : ℝ)⁻¹ • sourceSingleDerivativeRow r (τ.toShape.matrixPolynomial d m)-
        ((d : ℝ)⁻¹)^2 • sourceDoubleDerivativeRow r (τ.toShape.matrixPolynomial d m) := by
  rw [sourceOccupiedPolynomial_eq_creation_contractions,
    sourceSingleContraction_eq_actual_source_derivative,
    sourceDoubleContraction_eq_actual_source_hessian]

end EllipsoidFitting.Graph.MPInsertion.GaussianIBP

end

/-! ## `boundary_derivatives` -/

section

open Polynomial Matrix MeasureTheory
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MPInsertion.GaussianIBP
open GaussianPolynomialEnergy GaussianGraphEnergy HorizontalSpaceSupport

variable {d m : ℕ}

/-- A zero original graph index means the coordinate is genuinely absent
from the whole injective source labeling, not merely mean zero. -/
 theorem sourceLabel_pderiv_zero_of_edge_zero (τ : FramedShape)
    (s : Fin τ.squares ↪ Fin m) (c : Fin (τ.interior+2) ↪ Fin d)
    (q : Fin τ.squares) (e : Fin (τ.interior+2)) (he : τ.edge q e=0) :
    MvPolynomial.pderiv (s q,c e) (sourceLabelPolynomial τ s c)=0 := by
  unfold sourceLabelPolynomial
  apply pderiv_prod_eq_zero
  intro q' _
  apply pderiv_prod_eq_zero
  intro e' _
  by_cases h : q=q' ∧ e=e'
  · rcases h with ⟨rfl,rfl⟩
    simp only [he,sampleHermite_zero,map_one,MvPolynomial.pderiv_one]
  · have hne : (s q,c e)≠(s q',c e') := by
      intro hcoord
      exact h ⟨s.injective (congrArg Prod.fst hcoord),c.injective (congrArg Prod.snd hcoord)⟩
    simp only [pderiv_aeval_X,ite_eq_right hne]

/-- A proper horizontal source has its two boundary incidences on different
original source rows. Its literal same-row mixed boundary Hessian is zero. -/
 theorem proper_sourceLabel_mixed_boundary_zero (τ : FramedShape) (hτ : ProperHorizontalShape τ)
    (s : Fin τ.squares ↪ Fin m) (c : Fin (τ.interior+2) ↪ Fin d) (r : Fin m) :
    MvPolynomial.pderiv (r,c 0)
      (MvPolynomial.pderiv (r,c 1) (sourceLabelPolynomial τ s c))=0 := by
  by_cases hr : r∈Set.range s
  · obtain ⟨q,rfl⟩:=hr
    rcases InitialWrapHermite.ChildTransport.row_endpoint_nonincidence hτ q.val with h0|h1
    · rw [pderiv_comm,sourceLabel_pderiv_zero_of_edge_zero τ s c q 0 h0,map_zero]
    · have hone : (1 : Fin (τ.interior+2)).val=1 := by
        change 1%(τ.interior+2)=1
        rw [Nat.mod_eq_of_lt (by omega : 1<τ.interior+2)]
      have hzero : τ.edge q (1 : Fin (τ.interior+2))=0 := by simpa only [hone] using h1
      rw [sourceLabel_pderiv_zero_of_edge_zero τ s c q 1 hzero,map_zero]
  · rw [sourceLabelPolynomial_pderiv_fresh τ s c r (c 1) hr,map_zero]

 theorem proper_sourceDoubleContraction_zero (τ : FramedShape) (hτ : ProperHorizontalShape τ)
    (r : Fin m) : sourceDoubleContractionPolynomial (d:=d) τ r=0 := by
  simp only [sourceDoubleContractionPolynomial,proper_sourceLabel_mixed_boundary_zero τ hτ,
    Finset.sum_const_zero]

 theorem proper_source_matrix_mixed_boundary_hessian_zero (τ : FramedShape)
    (hτ : ProperHorizontalShape τ) (r : Fin m) :
    sourceDoubleDerivativeRow r (τ.toShape.matrixPolynomial d m)=0 := by
  rw [←sourceDoubleContraction_eq_actual_source_hessian]
  exact proper_sourceDoubleContraction_zero τ hτ r

/-- For the original proper horizontal source, the creation opening has
only the two original single-boundary derivative branches. -/
 theorem proper_sourceOccupied_eq_normal_plus_gradient (τ : FramedShape)
    (hτ : ProperHorizontalShape τ) (r : Fin m) :
    sourceOccupiedPolynomial (d:=d) τ r=sourceNormalOccupiedPolynomial τ r+
      (d : ℝ)⁻¹ • sourceSingleDerivativeRow r (τ.toShape.matrixPolynomial d m) := by
  rw [sourceOccupied_eq_normal_plus_actual_source_derivatives,
    proper_source_matrix_mixed_boundary_hessian_zero τ hτ,smul_zero,sub_zero]

/-- The two actual outer boundary columns of a wrapped source have no
incidence at any old row. This is the local newest-root distinction. -/
 theorem wrapped_sourceLabel_nonroot_boundary_zero (τ : FramedShape)
    (s : Fin τ.wrap.squares ↪ Fin m) (c : Fin (τ.wrap.interior+2) ↪ Fin d)
    (q : Fin τ.squares) (e : Fin (τ.wrap.interior+2)) (he : e.val<2) :
    MvPolynomial.pderiv (s q.succ,c e) (sourceLabelPolynomial τ.wrap s c)=0 := by
  apply sourceLabel_pderiv_zero_of_edge_zero
  change τ.wrap.edge (q.val+1) e.val=0
  have hq : q.val+1≠0:=by omega
  have hen : ¬2≤ e.val:=by omega
  simp only [FramedShape.wrap,ite_eq_right hq,ite_eq_right hen]

/-- The complete NONROOT repeated sample contribution is already normal
ordered at its two boundary ports; no source contraction remains there. -/
 theorem wrapped_sourceLabel_nonroot_product_eq_creation (τ : FramedShape)
    (s : Fin τ.wrap.squares ↪ Fin m) (c : Fin (τ.wrap.interior+2) ↪ Fin d)
    (q : Fin τ.squares) :
    MvPolynomial.X (s q.succ,c 0)*MvPolynomial.X (s q.succ,c 1)*sourceLabelPolynomial τ.wrap s c=
      gaussianCreation (s q.succ,c 0)
        (gaussianCreation (s q.succ,c 1) (sourceLabelPolynomial τ.wrap s c)) := by
  have h0:=wrapped_sourceLabel_nonroot_boundary_zero τ s c q 0 (by simp only [Fin.val_zero];omega)
  have hone : (1 : Fin (τ.wrap.interior+2)).val=1 := by
    change 1%(τ.wrap.interior+2)=1
    rw [Nat.mod_eq_of_lt (by omega : 1<τ.wrap.interior+2)]
  have h1:=wrapped_sourceLabel_nonroot_boundary_zero τ s c q 1 (by rw [hone];decide)
  have hc : c (0 : Fin (τ.wrap.interior+2))≠c 1 := by
    intro h
    have hh:=congrArg Fin.val (c.injective h)
    norm_num at hh
  have hij : (s q.succ,c (0 : Fin (τ.wrap.interior+2)))≠(s q.succ,c 1):=
    fun h=>hc (congrArg Prod.snd h)
  rw [gaussianCreation_twice _ _ hij,h0,h1]
  simp only [map_zero,mul_zero,add_zero,smul_zero,sub_zero]

end EllipsoidFitting.Graph.MPInsertion.GaussianIBP

end
