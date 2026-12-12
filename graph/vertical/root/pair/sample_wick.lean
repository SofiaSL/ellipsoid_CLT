import graph.vertical.stem.row_depth_split
import graph.vertical.initial.entry_count
import graph.compressed.mp_inverse_identity

/-!
# Sample wick

This module collects the following parts, each in its own section:

- `wick`: Original-slot Hermite sectors of the actual vertical root remainder
- `sample_response`: The actual root-pair source as a marked sample-space response
- `sample_wick`: Original-factor Wick model for the actual marked sample vector
-/

/-! ## `wick` -/

section

/-! # Original-slot Hermite sectors of the actual vertical root remainder

The leading constant contraction has already been removed. The three
remaining sectors retain h2(C0)h2(C1), h2(C0)/d, or h2(C1)/d. The four
original first-Hermite root ports and every old source factor stay literal.
This gives actual finite Wick counts, not a deficit or cardinal estimate.
-/

open MeasureTheory ProbabilityTheory Polynomial Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRootPairWick
open WrapProductBridge VerticalRepeatedRowSplit InitialWrapHermite

abbrev Factor (τ : FramedShape) := (Fin τ.squares×Fin (τ.interior+2)) ⊕ Fin 6

def extraDegree (k : Fin 3) (u : Fin 6) : ℕ :=
  if u.val=2 then (if k=2 then 0 else 2) else
  if u.val=3 then (if k=1 then 0 else 2) else 1

def degree (τ : FramedShape) (k : Fin 3) : Factor τ→ℕ :=
  Sum.elim (fun x=>τ.edge x.1 x.2) (extraDegree k)

def coefficientPower (k : Fin 3) : ℕ:=if k=0 then 0 else 1

noncomputable def coefficient (d : ℕ) (k : Fin 3) : ℝ:=(d : ℝ)⁻¹^(coefficientPower k)

def extraCoordinate {d m : ℕ} (τ : FramedShape)
    (S : Fin (τ.squares+1)↪Fin m) (C : Fin (τ.interior+4)↪Fin d)
    (i j : Fin d) : Fin 6→ Fin m×Fin d :=
  ![(S 0,i),(S 0,j),(S 0,C 0),(S 0,C 1),(S 0,C 2),(S 0,C 3)]

def coordinate {d m : ℕ} (τ : FramedShape)
    (S : Fin (τ.squares+1)↪Fin m) (C : Fin (τ.interior+4)↪Fin d)
    (i j : Fin d) : Factor τ→ Fin m×Fin d :=
  Sum.elim (fun x=>(Fin.Embedding.tail S x.1,
    Fin.Embedding.tail (Fin.Embedding.tail C) x.2)) (extraCoordinate τ S C i j)

noncomputable def termProduct {d m : ℕ} (τ : FramedShape) (k : Fin 3)
    (v : Fin m→ Fin d→ℝ) (S : Fin (τ.squares+1)↪Fin m)
    (C : Fin (τ.interior+4)↪Fin d) (i j : Fin d) : ℝ:=
  ∏x : Factor τ,(sampleHermite d (degree τ k x)).eval
    (v (coordinate τ S C i j x).1 (coordinate τ S C i j x).2)

theorem termProduct_factor {d m : ℕ} (τ : FramedShape) (k : Fin 3)
    (v : Fin m→ Fin d→ℝ) (S : Fin (τ.squares+1)↪Fin m)
    (C : Fin (τ.interior+4)↪Fin d) (i j : Fin d) :
    termProduct τ k v S C i j=
      τ.toShape.labelingWeight v (Fin.Embedding.tail S)
        (Fin.Embedding.tail (Fin.Embedding.tail C))*
      ∏u : Fin 6,(sampleHermite d (extraDegree k u)).eval
        (v (extraCoordinate τ S C i j u).1 (extraCoordinate τ S C i j u).2) := by
  unfold termProduct
  rw [Fintype.prod_sum_type,Fintype.prod_prod_type]
  rfl

/-- The true higher-Hermite remainder, including both one-h2 sectors. -/
theorem root_pair_entry_eq_sectors {d m : ℕ} (τ : FramedShape)
    (v : Fin m→ Fin d→ℝ) (S : Fin (τ.squares+1)↪Fin m)
    (C : Fin (τ.interior+4)↪Fin d) (i j : Fin d) :
    v (S 0) i*v (S 0) j*
      PairLinearization.pairRemainder d (v (S 0) (C 0)) (v (S 0) (C 1))*
      v (S 0) (C 2)*v (S 0) (C 3)*
      τ.toShape.labelingWeight v (Fin.Embedding.tail S)
        (Fin.Embedding.tail (Fin.Embedding.tail C))=
      ∑k : Fin 3,coefficient d k*termProduct τ k v S C i j := by
  simp only [termProduct_factor]
  norm_num [coefficient,coefficientPower,extraDegree,extraCoordinate,
    Fin.sum_univ_succ,Fin.prod_univ_succ,PairLinearization.pairRemainder,
    sampleHermite_zero,sampleHermite_one,div_eq_mul_inv]
  ring

abbrev Assignment (τ : FramedShape) (d m : ℕ) :=
  (Fin (τ.squares+1)↪Fin m)×((Fin (τ.interior+4)↪Fin d)×Fin 3)

noncomputable def assignmentTerm {d m : ℕ} (τ : FramedShape)
    (v : Fin m→ Fin d→ℝ) (x : Assignment τ d m) (i j : Fin d) : ℝ:=
  if i=j then 0 else coefficient d x.2.2*termProduct τ x.2.2 v x.1 x.2.1 i j

theorem rootPairRemainder_eq_assignments {d m : ℕ} (τ : FramedShape)
    (v : Fin m→ Fin d→ℝ) (i j : Fin d) :
    rootPairRemainder τ v i j=∑x : Assignment τ d m,assignmentTerm τ v x i j := by
  by_cases hij : i=j
  · simp [rootPairRemainder,assignmentTerm,hij]
  · simp only [rootPairRemainder,ite_eq_right hij,root_pair_entry_eq_sectors,
      Assignment,Fintype.sum_prod_type,assignmentTerm]

/-- Every sector keeps the homogeneous normalization of the two literal
root occurrences, one of which is constrained to the same actual sample. -/
theorem total_degree_with_coefficient (τ : FramedShape)
    (hrows : ∀b : Fin τ.squares,∑c : Fin (τ.interior+2),τ.edge b c=4) (k : Fin 3) :
    (∑x : Factor τ,degree τ k x)+2*coefficientPower k=4*(τ.squares+2) := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  change (∑b : Fin τ.squares,∑c : Fin (τ.interior+2),τ.edge b c)+
    (∑u : Fin 6,extraDegree k u)+2*coefficientPower k=_
  simp_rw [hrows]
  fin_cases k <;> norm_num [extraDegree,coefficientPower,Fin.sum_univ_succ] <;> omega

abbrev ProductFactor {B : Type*} (τ : B→ FramedShape) := Σb : B,Factor (τ b)

def productDegree {B : Type*} (τ : B→ FramedShape) (k : B→ Fin 3) : ProductFactor τ→ℕ:=
  fun x=>degree (τ x.1) (k x.1) x.2

def productCoordinate {B : Type*} {d m : ℕ} (τ : B→ FramedShape)
    (S : ∀b,Fin ((τ b).squares+1)↪Fin m)
    (C : ∀b,Fin ((τ b).interior+4)↪Fin d) (i j : B→ Fin d) :
    ProductFactor τ→ Fin m×Fin d:=fun x=>coordinate (τ x.1) (S x.1) (C x.1) (i x.1) (j x.1) x.2

theorem integral_product_termProduct_global {B : Type*} [Fintype B] {d m : ℕ}
    (τ : B→ FramedShape) (k : B→ Fin 3)
    (S : ∀b,Fin ((τ b).squares+1)↪Fin m)
    (C : ∀b,Fin ((τ b).interior+4)↪Fin d) (i j : B→ Fin d) :
    (∫v : Fin m→ Fin d→ℝ,(∏b : B,termProduct (τ b) (k b) v (S b) (C b) (i b) (j b))
      ∂gaussianSample d m)=
      (Nat.card (GlobalNumericPairing (productDegree τ k) (productCoordinate τ S C i j)) : ℝ)*
        (d : ℝ)⁻¹^((∑x : ProductFactor τ,productDegree τ k x)/2) := by
  have hp (v : Fin m→ Fin d→ℝ) :
      (∏b : B,termProduct (τ b) (k b) v (S b) (C b) (i b) (j b))=
      ∏x : ProductFactor τ,(sampleHermite d (productDegree τ k x)).eval
        (v (productCoordinate τ S C i j x).1 (productCoordinate τ S C i j x).2) :=
    (Fintype.prod_sigma' (fun b (x : Factor (τ b))=>
      (sampleHermite d (degree (τ b) (k b) x)).eval
        (v (coordinate (τ b) (S b) (C b) (i b) (j b) x).1
          (coordinate (τ b) (S b) (C b) (i b) (j b) x).2))).symm
  simp_rw [hp]
  exact integral_numeric_hermite_product_global _ _

theorem coefficient_product_integral_normalized {B : Type*} [Fintype B] {d m : ℕ}
    (τ : B→ FramedShape)
    (hrows : ∀b (q : Fin (τ b).squares),∑c : Fin ((τ b).interior+2),(τ b).edge q c=4)
    (k : B→ Fin 3) (S : ∀b,Fin ((τ b).squares+1)↪Fin m)
    (C : ∀b,Fin ((τ b).interior+4)↪Fin d) (i j : B→ Fin d) :
    (∏b : B,coefficient d (k b))*
      (∫v : Fin m→ Fin d→ℝ,(∏b : B,termProduct (τ b) (k b) v (S b) (C b) (i b) (j b))
        ∂gaussianSample d m)=
      (Nat.card (GlobalNumericPairing (productDegree τ k) (productCoordinate τ S C i j)) : ℝ)*
        (d : ℝ)⁻¹^(2*(∑b : B,((τ b).squares+2))) := by
  have ht : (∑x : ProductFactor τ,productDegree τ k x)+
      2*(∑b : B,coefficientPower (k b))=4*(∑b : B,((τ b).squares+2)) := by
    rw [Fintype.sum_sigma,Finset.mul_sum,←Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    exact total_degree_with_coefficient (τ b) (hrows b) (k b)
  have he : (∑x : ProductFactor τ,productDegree τ k x)/2+
      (∑b : B,coefficientPower (k b))=2*(∑b : B,((τ b).squares+2)) := by omega
  rw [integral_product_termProduct_global]
  simp_rw [coefficient]
  rw [Finset.prod_pow_eq_pow_sum]
  calc
    _=(Nat.card (GlobalNumericPairing (productDegree τ k) (productCoordinate τ S C i j)) : ℝ)*
        (d : ℝ)⁻¹^((∑x : ProductFactor τ,productDegree τ k x)/2+
          (∑b : B,coefficientPower (k b))) := by rw [pow_add];ring
    _=_ := by rw [he]

end EllipsoidFitting.Graph.VerticalRootPairWick

end

/-! ## `sample_response` -/

section

/-! # The actual root-pair source as a marked sample-space response

All original source labels and Hermite coefficients are retained in a genuine
sample vector. The only outer i,j dependence is the offdiagonal rank-one
feature. Every polynomial graph response therefore transfers exactly to the
actual offdiagonal Gram kernel, including its constant term. No transfer-norm
bound, independent weights, or abstract source-response premise is used.
-/

open Matrix Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRootPairWick
open VerticalRepeatedRowSplit CompressedLiftGram

noncomputable def rootPairScalar {d m : ℕ} (τ : FramedShape) (v : Fin m→ Fin d→ℝ)
    (S : Fin (τ.squares+1)↪Fin m) (C : Fin (τ.interior+4)↪Fin d) : ℝ:=
  PairLinearization.pairRemainder d (v (S 0) (C 0)) (v (S 0) (C 1))*
    v (S 0) (C 2)*v (S 0) (C 3)*τ.toShape.labelingWeight v (Fin.Embedding.tail S)
      (Fin.Embedding.tail (Fin.Embedding.tail C))

/-- A literal finite coefficient vector on the actual original samples. -/
noncomputable def rootPairSampleWeight {d m : ℕ} (τ : FramedShape) (v : Fin m→ Fin d→ℝ) :
    Fin m→ℝ:=
  ∑S : Fin (τ.squares+1)↪Fin m,
    (∑C : Fin (τ.interior+4)↪Fin d,rootPairScalar τ v S C) • Pi.single (S 0) 1

private theorem offdiagLift_single {d m : ℕ} (v : Fin m→ Fin d→ℝ) (a : Fin m) :
    offdiagLift v (Pi.single a 1)=offdiagFeature v a := by
  rw [offdiagLift_eq_sum]
  simp [Pi.single_apply]

/-- The source is genuinely in the range of the actual offdiagonal lift. -/
theorem rootPairRemainder_eq_offdiagLift {d m : ℕ} (τ : FramedShape) (v : Fin m→ Fin d→ℝ) :
    rootPairRemainder τ v=offdiagLift v (rootPairSampleWeight τ v) := by
  rw [rootPairSampleWeight,map_sum]
  simp only [map_smul,offdiagLift_single]
  ext i j
  by_cases hij : i=j
  · simp [rootPairRemainder,Matrix.sum_apply,Matrix.smul_apply,offdiagFeature,
      offdiagProjection_apply,SeedAlgebra.seedOffDiag,hij]
  · simp only [rootPairRemainder,Matrix.sum_apply,Matrix.smul_apply,
      smul_eq_mul,offdiagFeature,offdiagProjection_apply,SeedAlgebra.seedOffDiag,
      ite_eq_right hij,vecMulVec_apply]
    apply Finset.sum_congr rfl
    intro S _
    simp only [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro C _
    unfold rootPairScalar
    ring

/-- A polynomial response is a genuine marked closed-Gram kernel. The
source weights still depend on the original Gaussian sample. -/
theorem rootPair_polynomial_response_eq_sample {d m : ℕ} (τ : FramedShape)
    (v : Fin m→ Fin d→ℝ) (p : ℝ[X]) :
    aeval (WrapTelescope.offdiagLiftConstraint v) p (rootPairRemainder τ v)=
      offdiagLift v ((aeval (offdiagGram v) p)*ᵥrootPairSampleWeight τ v) := by
  rw [rootPairRemainder_eq_offdiagLift,offdiagLift_matrix_polynomial_intertwine]

end EllipsoidFitting.Graph.VerticalRootPairWick

end

/-! ## `sample_wick` -/

section

/-! # Original-factor Wick model for the actual marked sample vector

The two outer matrix-entry factors are absent. The four literal root colors
are C0,C1,C2,C3; a lower sector retains its unused injective coordinate label.
Its VerticalRootPairWick.coefficient is therefore retained in the exact normalization. Nothing
in this model adds a Gram walk or assumes a source moment estimate.
-/

open MeasureTheory ProbabilityTheory Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRootPairSampleWick
open InitialWrapHermite VerticalRootPairWick

def extraDegree (k : Fin 3) (u : Fin 4) : ℕ:=
  if u.val=0 then (if k=2 then 0 else 2) else
  if u.val=1 then (if k=1 then 0 else 2) else 1

def degree (τ : FramedShape) (k : Fin 3) : InitialWrapHermite.Factor τ→ℕ:=
  Sum.elim (fun x=>τ.edge x.1 x.2) (extraDegree k)

def extraCoordinate {d m : ℕ} (τ : FramedShape)
    (S : Fin (τ.squares+1)↪Fin m) (C : Fin (τ.interior+4)↪Fin d) : Fin 4→ Fin m×Fin d:=
  ![(S 0,C 0),(S 0,C 1),(S 0,C 2),(S 0,C 3)]

def coordinate {d m : ℕ} (τ : FramedShape)
    (S : Fin (τ.squares+1)↪Fin m) (C : Fin (τ.interior+4)↪Fin d) : InitialWrapHermite.Factor τ→ Fin m×Fin d:=
  Sum.elim (fun x=>(Fin.Embedding.tail S x.1,
    Fin.Embedding.tail (Fin.Embedding.tail C) x.2)) (extraCoordinate τ S C)

noncomputable def termProduct {d m : ℕ} (τ : FramedShape) (k : Fin 3)
    (v : Fin m→ Fin d→ℝ) (S : Fin (τ.squares+1)↪Fin m) (C : Fin (τ.interior+4)↪Fin d) : ℝ:=
  ∏x : InitialWrapHermite.Factor τ,(sampleHermite d (degree τ k x)).eval
    (v (coordinate τ S C x).1 (coordinate τ S C x).2)

theorem termProduct_factor {d m : ℕ} (τ : FramedShape) (k : Fin 3)
    (v : Fin m→ Fin d→ℝ) (S : Fin (τ.squares+1)↪Fin m) (C : Fin (τ.interior+4)↪Fin d) :
    termProduct τ k v S C=τ.toShape.labelingWeight v (Fin.Embedding.tail S)
      (Fin.Embedding.tail (Fin.Embedding.tail C))*
      ∏u : Fin 4,(sampleHermite d (extraDegree k u)).eval
        (v (extraCoordinate τ S C u).1 (extraCoordinate τ S C u).2) := by
  unfold termProduct
  rw [Fintype.prod_sum_type,Fintype.prod_prod_type]
  rfl

/-- All three true root sectors, including their inverse-dimension factors. -/
theorem rootPairScalar_eq_sectors {d m : ℕ} (τ : FramedShape)
    (v : Fin m→ Fin d→ℝ) (S : Fin (τ.squares+1)↪Fin m) (C : Fin (τ.interior+4)↪Fin d) :
    rootPairScalar τ v S C=∑k : Fin 3,VerticalRootPairWick.coefficient d k*termProduct τ k v S C := by
  simp only [termProduct_factor]
  norm_num [rootPairScalar,VerticalRootPairWick.coefficient,VerticalRootPairWick.coefficientPower,extraDegree,extraCoordinate,
    Fin.sum_univ_succ,Fin.prod_univ_succ,PairLinearization.pairRemainder,
    sampleHermite_zero,sampleHermite_one,div_eq_mul_inv]
  ring

/-- Removing the two outer first-Hermite factors saves exactly one Gaussian
inverse-dimension power per copy, in every actual sector. -/
theorem total_degree_with_coefficient (τ : FramedShape)
    (hrows : ∀a : Fin τ.squares,∑c : Fin (τ.interior+2),τ.edge a c=4) (k : Fin 3) :
    (∑x : InitialWrapHermite.Factor τ,degree τ k x)+2*VerticalRootPairWick.coefficientPower k=2*(2*τ.squares+3) := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  change (∑a : Fin τ.squares,∑c : Fin (τ.interior+2),τ.edge a c)+
    (∑u : Fin 4,extraDegree k u)+2*VerticalRootPairWick.coefficientPower k=_
  simp_rw [hrows]
  fin_cases k <;> norm_num [extraDegree,VerticalRootPairWick.coefficientPower,Fin.sum_univ_succ] <;> omega

abbrev ProductFactor {B : Type*} (τ : B→ FramedShape):=Σb : B,InitialWrapHermite.Factor (τ b)

def productDegree {B : Type*} (τ : B→ FramedShape) (k : B→ Fin 3) : ProductFactor τ→ℕ:=
  fun x=>degree (τ x.1) (k x.1) x.2

def productCoordinate {B : Type*} {d m : ℕ} (τ : B→ FramedShape)
    (S : ∀b,Fin ((τ b).squares+1)↪Fin m) (C : ∀b,Fin ((τ b).interior+4)↪Fin d) :
    ProductFactor τ→ Fin m×Fin d:=fun x=>coordinate (τ x.1) (S x.1) (C x.1) x.2

theorem integral_product_termProduct_global {B : Type*} [Fintype B] {d m : ℕ}
    (τ : B→ FramedShape) (k : B→ Fin 3)
    (S : ∀b,Fin ((τ b).squares+1)↪Fin m) (C : ∀b,Fin ((τ b).interior+4)↪Fin d) :
    (∫v : Fin m→ Fin d→ℝ,(∏b : B,termProduct (τ b) (k b) v (S b) (C b)) ∂gaussianSample d m)=
      (Nat.card (GlobalNumericPairing (productDegree τ k) (productCoordinate τ S C)) : ℝ)*
        (d : ℝ)⁻¹^((∑x : ProductFactor τ,productDegree τ k x)/2) := by
  have hp (v : Fin m→ Fin d→ℝ) :
      (∏b : B,termProduct (τ b) (k b) v (S b) (C b))=
      ∏x : ProductFactor τ,(sampleHermite d (productDegree τ k x)).eval
        (v (productCoordinate τ S C x).1 (productCoordinate τ S C x).2) :=
    (Fintype.prod_sigma' (fun b (x : InitialWrapHermite.Factor (τ b))=>
      (sampleHermite d (degree (τ b) (k b) x)).eval
        (v (coordinate (τ b) (S b) (C b) x).1 (coordinate (τ b) (S b) (C b) x).2))).symm
  simp_rw [hp]
  exact integral_numeric_hermite_product_global _ _

/-- Exact normalization of the genuine sample-vector source count. -/
theorem coefficient_product_integral_normalized {B : Type*} [Fintype B] {d m : ℕ}
    (τ : B→ FramedShape)
    (hrows : ∀b (q : Fin (τ b).squares),∑c : Fin ((τ b).interior+2),(τ b).edge q c=4)
    (k : B→ Fin 3) (S : ∀b,Fin ((τ b).squares+1)↪Fin m)
    (C : ∀b,Fin ((τ b).interior+4)↪Fin d) :
    (∏b : B,VerticalRootPairWick.coefficient d (k b))*(∫v : Fin m→ Fin d→ℝ,
      (∏b : B,termProduct (τ b) (k b) v (S b) (C b)) ∂gaussianSample d m)=
      (Nat.card (GlobalNumericPairing (productDegree τ k) (productCoordinate τ S C)) : ℝ)*
        (d : ℝ)⁻¹^(∑b : B,(2*(τ b).squares+3)) := by
  have ht : (∑x : ProductFactor τ,productDegree τ k x)+2*(∑b : B,VerticalRootPairWick.coefficientPower (k b))=
      2*(∑b : B,(2*(τ b).squares+3)) := by
    rw [Fintype.sum_sigma,Finset.mul_sum,←Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    exact total_degree_with_coefficient (τ b) (hrows b) (k b)
  have he : (∑x : ProductFactor τ,productDegree τ k x)/2+(∑b : B,VerticalRootPairWick.coefficientPower (k b))=
      ∑b : B,(2*(τ b).squares+3) := by omega
  rw [integral_product_termProduct_global]
  simp_rw [VerticalRootPairWick.coefficient]
  rw [Finset.prod_pow_eq_pow_sum]
  calc
    _=(Nat.card (GlobalNumericPairing (productDegree τ k) (productCoordinate τ S C)) : ℝ)*
        (d : ℝ)⁻¹^((∑x : ProductFactor τ,productDegree τ k x)/2+(∑b : B,VerticalRootPairWick.coefficientPower (k b))) := by
      rw [pow_add]
      ring
    _=_:=by rw [he]

theorem termProduct_isPolyFn {d m : ℕ} (τ : FramedShape) (k : Fin 3)
    (S : Fin (τ.squares+1)↪Fin m) (C : Fin (τ.interior+4)↪Fin d) :
    IsPolyFn (fun v : Fin m→ Fin d→ℝ=>termProduct τ k v S C) := by
  unfold termProduct
  apply IsPolyFn.prod
  intro x _
  simp_rw [Polynomial.eval_eq_sum_range]
  apply IsPolyFn.sum
  intro n _
  exact ((IsPolyFn.coord (coordinate τ S C x).1 (coordinate τ S C x).2).pow n).smul _

abbrev Assignment (τ : FramedShape) (d m : ℕ):=VerticalRootPairWick.Assignment τ d m

noncomputable def assignmentTerm {d m : ℕ} (τ : FramedShape) (v : Fin m→ Fin d→ℝ)
    (x : Assignment τ d m) (a : Fin m) : ℝ:=
  if x.1 0=a then VerticalRootPairWick.coefficient d x.2.2*termProduct τ x.2.2 v x.1 x.2.1 else 0

/-- Literal original-source coefficients of the actual sample vector. -/
theorem sampleWeight_apply_eq_assignments {d m : ℕ} (τ : FramedShape)
    (v : Fin m→ Fin d→ℝ) (a : Fin m) :
    rootPairSampleWeight τ v a=∑x : Assignment τ d m,assignmentTerm τ v x a := by
  have hs : rootPairSampleWeight τ v a=
      ∑S : Fin (τ.squares+1)↪Fin m,∑C : Fin (τ.interior+4)↪Fin d,
        if S 0=a then rootPairScalar τ v S C else 0 := by
    unfold rootPairSampleWeight
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro S _
    by_cases ha : S 0=a
    · simp [ha]
    · simp [ha,Ne.symm ha]
  rw [hs]
  simp only [Assignment,VerticalRootPairWick.Assignment,Fintype.sum_prod_type,assignmentTerm]
  apply Finset.sum_congr rfl
  intro S _
  apply Finset.sum_congr rfl
  intro C _
  by_cases ha : S 0=a
  · simp only [ha,ite_true]
    exact rootPairScalar_eq_sectors τ v S C
  · simp only [ha,ite_false,Finset.sum_const_zero]

theorem sampleWeight_isPolyFn {d m : ℕ} (τ : FramedShape) (a : Fin m) :
    IsPolyFn (fun v : Fin m→ Fin d→ℝ=>rootPairSampleWeight τ v a) := by
  simp_rw [sampleWeight_apply_eq_assignments]
  apply IsPolyFn.sum
  intro x _
  by_cases ha : x.1 0=a
  · simp only [assignmentTerm,ha,ite_true]
    exact (termProduct_isPolyFn τ _ _ _).smul _
  · simp only [assignmentTerm,ha,ite_false]
    exact IsPolyFn.const 0

/-- Every entry-product sample-vector moment is an actual finite numerical
Wick count with the original anchored root labels and original source cap. -/
theorem integral_product_sampleWeight_eq_count {B : Type*} [Fintype B] {d m : ℕ}
    (τ : B→ FramedShape)
    (hrows : ∀b (q : Fin (τ b).squares),∑c : Fin ((τ b).interior+2),(τ b).edge q c=4)
    (a : B→ Fin m) :
    (∫v : Fin m→ Fin d→ℝ,(∏b : B,rootPairSampleWeight (τ b) v (a b)) ∂gaussianSample d m)=
      ∑x : (∀b,Assignment (τ b) d m),if ∀b,(x b).1 0=a b then
        (Nat.card (GlobalNumericPairing (productDegree τ (fun b=>(x b).2.2))
          (productCoordinate τ (fun b=>(x b).1) (fun b=>(x b).2.1))) : ℝ)*
            (d : ℝ)⁻¹^(∑b : B,(2*(τ b).squares+3)) else 0 := by
  have hp (v : Fin m→ Fin d→ℝ) :
      (∏b : B,rootPairSampleWeight (τ b) v (a b))=
      ∑x : (∀b,Assignment (τ b) d m),if ∀b,(x b).1 0=a b then
        (∏b : B,VerticalRootPairWick.coefficient d (x b).2.2)*
          (∏b : B,termProduct (τ b) (x b).2.2 v (x b).1 (x b).2.1) else 0 := by
    simp_rw [sampleWeight_apply_eq_assignments]
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro x _
    simp only [assignmentTerm,Fintype.prod_ite_zero,Finset.prod_mul_distrib]
  simp_rw [hp]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro x _
    by_cases hx : ∀b,(x b).1 0=a b
    · simp only [ite_eq_left hx]
      rw [integral_const_mul]
      exact coefficient_product_integral_normalized τ hrows _ _ _
    · simp only [ite_eq_right hx,integral_zero]
  · intro x _
    by_cases hx : ∀b,(x b).1 0=a b
    · simp only [ite_eq_left hx]
      exact ((IsPolyFn.prod Finset.univ (fun b _=>termProduct_isPolyFn (τ b) _ _ _)).smul _).integrable
    · simp only [ite_eq_right hx]
      exact (IsPolyFn.const (d:=d) (m:=m) 0).integrable

end EllipsoidFitting.Graph.VerticalRootPairSampleWick

end
