import graph.offdiag.schur.original.root_receiver_alphabet
import graph.offdiag.schur.source.polynomial_moment

open Matrix Polynomial MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.OccupiedSourcePath
open InitialWrapHermite VerticalRootPairGramWick VerticalRepeatedRowSplit
  VerticalRootPairWick VerticalRootPairWick.OriginalSourceOpening
  WrapTelescope SeedFirstWrapContractions

variable {d m : ℕ}

private theorem occupiedPath_sum_move_last {A B C D : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D] (f : A → B → C → D → ℝ) :
    (∑a,∑b,∑c,∑e,f a b c e)=∑e,∑a,∑b,∑c,f a b c e := by
  calc
    _=∑a,∑b,∑e,∑c,f a b c e := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      exact Finset.sum_comm
    _=∑a,∑e,∑b,∑c,f a b c e := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _=_ := Finset.sum_comm

/-- The occupied endpoint is an actual ORIGINAL square label.  Its other
source and path labels retain every allowed numerical coincidence. -/
theorem sourceOccupied_eq_original_delta (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) (a : Fin m) :
    sourceOccupiedSampleWeight τ v a=
      ∑S : Fin τ.squares ↪ Fin m,∑t : Fin τ.squares,
        ∑C : Fin (τ.interior+2) ↪ Fin d,
          if a=S t then sourceColumnScalar τ v a S C else 0 := by
  rw [sourceOccupiedSampleWeight_eq_original_rows]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro S _
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro C _
  by_cases ha : a=S t
  · simp [ha]
  · simp [ha]

abbrev Data (τ : FramedShape) (n d m : ℕ) :=
  (Fin (n+1) → Fin m) × (Fin n → Fin d×Fin d) ×
    (Fin τ.squares ↪ Fin m) × Fin τ.squares ×
      (Fin (τ.interior+2) ↪ Fin d)

def dataPath {τ : FramedShape} {n : ℕ} (x : Data τ n d m) := x.1
def dataPairs {τ : FramedShape} {n : ℕ} (x : Data τ n d m) := x.2.1
def dataRows {τ : FramedShape} {n : ℕ} (x : Data τ n d m) := x.2.2.1
def dataSquare {τ : FramedShape} {n : ℕ} (x : Data τ n d m) := x.2.2.2.1
def dataCircles {τ : FramedShape} {n : ℕ} (x : Data τ n d m) := x.2.2.2.2

def Valid {τ : FramedShape} {n : ℕ} (i j : Fin d) (x : Data τ n d m) : Prop :=
  i ≠ j ∧ (∀e,(dataPairs x e).1 ≠ (dataPairs x e).2) ∧
    dataPath x (Fin.last n)=dataRows x (dataSquare x)

noncomputable def pathMonomial {τ : FramedShape} {n : ℕ}
    (x : Data τ n d m) (i j : Fin d) (v : Fin m → Fin d → ℝ) : ℝ :=
  (v (dataPath x 0) i*v (dataPath x 0) j)*
    gramTraceMonomial v (pathLabels (dataPath x) (dataPairs x))*
      sourceColumnScalar τ v (dataPath x (Fin.last n)) (dataRows x) (dataCircles x)

private theorem lift_entry (v : Fin m → Fin d → ℝ) (w : Fin m → ℝ) (i j : Fin d) :
    offdiagLift v w i j=if i=j then 0 else ∑a,(v a i*v a j)*w a := by
  rw [offdiagLift_eq_sum]
  by_cases hij : i=j
  · simp [Matrix.sum_apply,Matrix.smul_apply,offdiagFeature,
      offdiagProjection_apply,SeedAlgebra.seedOffDiag,hij]
  · simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,offdiagFeature,
      offdiagProjection_apply,SeedAlgebra.seedOffDiag,ite_eq_right hij,vecMulVec_apply]
    apply Finset.sum_congr rfl
    intro a _
    ring

/-- This is the actual occupied matrix response, not a new source matrix
or a restriction to injective path labels.  The zero walk is included. -/
theorem occupied_power_entry_eq_original_family (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) (n : ℕ) (i j : Fin d) :
    offdiagLift v ((offdiagGram v)^n*ᵥsourceOccupiedSampleWeight τ v) i j=
      ∑x : Data τ n d m,if Valid i j x then pathMonomial x i j v else 0 := by
  rw [lift_entry]
  by_cases hij : i=j
  · simp [hij,Valid]
  · rw [ite_eq_right hij,←matrix_open_walk_sum (offdiagGram v)
      (fun a=>v a i*v a j) (sourceOccupiedSampleWeight τ v) n]
    have hpath (A : Fin (n+1) → Fin m) :
        (∏e : Fin n,offdiagGram v (A e.castSucc) (A e.succ))=
          ∑D : Fin n → Fin d×Fin d,
            if ∀e,(D e).1 ≠ (D e).2 then gramTraceMonomial v (pathLabels A D) else 0 :=
      product_offdiagGram_entries v (fun e : Fin n=>(A e.castSucc,A e.succ))
    simp_rw [sourceOccupied_eq_original_delta,hpath]
    simp only [Data,Fintype.sum_prod_type,Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro A _
    rw [occupiedPath_sum_move_last]
    apply Finset.sum_congr rfl
    intro D _
    apply Finset.sum_congr rfl
    intro S _
    apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr rfl
    intro C _
    by_cases hD : ∀e : Fin n,(D e).1 ≠ (D e).2
    · by_cases ho : A (Fin.last n)=S t
      · simp [Valid,dataPath,dataPairs,dataRows,dataSquare,dataCircles,
          pathMonomial,hD,ho,hij]
      · simp [Valid,dataPath,dataPairs,dataRows,dataSquare
          ,hD,ho]
    · simp [Valid,dataPath,dataPairs,dataRows,dataSquare
        ,hD]

/-- The exact original color array: two output H₁ factors plus the
original source Hermite factors, its boundary H₁ factors, and Gram H₁s. -/
abbrev Factor (τ : FramedShape) (n : ℕ) := Fin 2 ⊕ SchurSourceFactor τ n

def degree (τ : FramedShape) (n : ℕ) : Factor τ n → ℕ :=
  Sum.elim (fun _=>1) (schurSourceDegree τ n)

/-- The original finite Hermite degree is explicit even before any
proper-source row-degree theorem is used.  Neither occupancy nor a
numerical coincidence deletes a color or changes its degree. -/
theorem degree_sum (τ : FramedShape) (n : ℕ) :
    (∑f : Factor τ n,degree τ n f)=
      (∑q : Fin τ.squares,∑c : Fin (τ.interior+2),τ.edge q c)+4+4*n := by
  simp only [Factor,degree,SchurSourceFactor,schurSourceDegree,
    Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Fintype.sum_prod_type,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,Fintype.card_prod,
    nsmul_eq_mul,Nat.cast_id]
  omega

def coordinate {τ : FramedShape} {n : ℕ} (x : Data τ n d m)
    (i j : Fin d) : Factor τ n → Fin m×Fin d :=
  Sum.elim (fun u=>(dataPath x 0,if u=0 then i else j))
    (schurSourceCoordinate τ (dataRows x) (dataCircles x)
      (dataPath x) (dataPairs x))

noncomputable def hermiteProduct {τ : FramedShape} {n : ℕ}
    (x : Data τ n d m) (i j : Fin d) (v : Fin m → Fin d → ℝ) : ℝ :=
  ∏f : Factor τ n,(sampleHermite d (degree τ n f)).eval
    (v (coordinate x i j f).1 (coordinate x i j f).2)

theorem hermiteProduct_eq_pathMonomial {τ : FramedShape} {n : ℕ}
    (x : Data τ n d m) (i j : Fin d) (v : Fin m → Fin d → ℝ) :
    hermiteProduct x i j v=pathMonomial x i j v := by
  unfold hermiteProduct
  rw [Fintype.prod_sum_type]
  simp only [degree,coordinate,Sum.elim_inl,Sum.elim_inr,
    sampleHermite_one,Polynomial.eval_X]
  change (∏u : Fin 2,v (dataPath x 0) (if u=0 then i else j))*
    (∏f : SchurSourceFactor τ n,(sampleHermite d (schurSourceDegree τ n f)).eval
      (v (schurSourceCoordinate τ (dataRows x) (dataCircles x)
        (dataPath x) (dataPairs x) f).1
        (schurSourceCoordinate τ (dataRows x) (dataCircles x)
          (dataPath x) (dataPairs x) f).2))=_
  rw [Fin.prod_univ_two,schurSourceMonomial_factor]
  simp only [show (1 : Fin 2) ≠ 0 by decide,ite_true,ite_false]
  unfold pathMonomial sourceColumnScalar
  ring

private theorem literalHermiteProduct_isPolyFn {F : Type*} [Fintype F]
    (r : F → ℕ) (c : F → Fin m×Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ=>
      ∏f : F,(sampleHermite d (r f)).eval (v (c f).1 (c f).2)) := by
  apply IsPolyFn.prod
  intro f _
  simp_rw [Polynomial.eval_eq_sum_range]
  apply IsPolyFn.sum
  intro k _
  exact ((IsPolyFn.coord (c f).1 (c f).2).pow k).smul _

abbrev PolynomialIndex (τ : FramedShape) (p : ℝ[X]) (d m : ℕ) :=
  Σn : Fin (p.natDegree+1),Data τ n.val d m

noncomputable def atom (τ : FramedShape) (p : ℝ[X]) (i j : Fin d)
    (x : PolynomialIndex τ p d m) (v : Fin m → Fin d → ℝ) : ℝ :=
  p.coeff x.1.val*(if Valid i j x.2 then hermiteProduct x.2 i j v else 0)

/-- Each polynomial coefficient retains its original sign.  Occupancy
is the literal A(last)=S(t) gate; it is not a source-embedding replacement. -/
theorem occupied_polynomial_entry_eq_original_family (τ : FramedShape)
    (p : ℝ[X]) (v : Fin m → Fin d → ℝ) (i j : Fin d) :
    offdiagLift v ((aeval (offdiagGram v) p)*ᵥsourceOccupiedSampleWeight τ v) i j=
      ∑x : PolynomialIndex τ p d m,atom τ p i j x v := by
  have hp : offdiagLift v ((aeval (offdiagGram v) p)*ᵥ
      sourceOccupiedSampleWeight τ v) i j=
      ∑n : Fin (p.natDegree+1),p.coeff n.val*
        offdiagLift v ((offdiagGram v)^n.val*ᵥsourceOccupiedSampleWeight τ v) i j := by
    simp only [Polynomial.aeval_eq_sum_range,Matrix.sum_mulVec,Matrix.smul_mulVec,
      map_sum,map_smul,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    exact (Fin.sum_univ_eq_sum_range (fun n : ℕ=>p.coeff n*
      offdiagLift v ((offdiagGram v)^n*ᵥsourceOccupiedSampleWeight τ v) i j)
      (p.natDegree+1)).symm
  rw [hp,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro n _
  rw [occupied_power_entry_eq_original_family,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  unfold atom
  by_cases hv : Valid i j x <;>
    simp [hv,hermiteProduct_eq_pathMonomial]

/-- This forward identity uses the actual fresh/occupied source opening;
no injectivity of offdiagLift, or alternative occupied source, is used. -/
theorem propagated_repeated_entry_eq_original_family (τ : FramedShape)
    (p : ℝ[X]) (v : Fin m → Fin d → ℝ) (i j : Fin d) :
    aeval (offdiagLiftConstraint v) p (repeatedSampleCollision τ v) i j=
      ∑x : PolynomialIndex τ p d m,atom τ p i j x v := by
  have hs : offdiagLift v (sourceOccupiedSampleWeight τ v)=
      repeatedSampleCollision τ v := by
    have h:=freshRowLift_add_repeated τ v
    change freshRowLift τ v+repeatedSampleCollision τ v=
      offdiagLift v (constraintMap v (τ.toShape.matrix v)) at h
    rw [constraint_source_vector_opening,map_add,rootPairFreshSampleWeight_lift] at h
    exact (add_left_cancel h).symm
  rw [←hs,offdiagLift_matrix_polynomial_intertwine,
    occupied_polynomial_entry_eq_original_family]

theorem atom_isPolyFn (τ : FramedShape) (p : ℝ[X]) (i j : Fin d)
    (x : PolynomialIndex τ p d m) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ=>atom τ p i j x v) := by
  unfold atom
  by_cases hv : Valid i j x.2
  · simp only [ite_eq_left hv]
    exact (literalHermiteProduct_isPolyFn (degree τ x.1.val)
      (coordinate x.2 i j)).smul _
  · simpa only [ite_eq_right hv,mul_zero] using (IsPolyFn.const (d:=d) (m:=m) 0)

section Mixed
variable {I : Type*} [Fintype I]

abbrev FamilyIndex (τ : I → FramedShape) (p : I → ℝ[X]) (d m : ℕ) :=
  ∀b,PolynomialIndex (τ b) (p b) d m
abbrev FamilyFactor {τ : I → FramedShape} {p : I → ℝ[X]}
    (x : FamilyIndex τ p d m) := Σb : I,Factor (τ b) (x b).1.val

def familyDegree {τ : I → FramedShape} {p : I → ℝ[X]}
    (x : FamilyIndex τ p d m) : FamilyFactor x → ℕ :=
  fun f=>degree (τ f.1) (x f.1).1.val f.2

def familyCoordinate {τ : I → FramedShape} {p : I → ℝ[X]}
    (x : FamilyIndex τ p d m) (i j : I → Fin d) : FamilyFactor x → Fin m×Fin d :=
  fun f=>coordinate (x f.1).2 (i f.1) (j f.1) f.2

def FamilyValid {τ : I → FramedShape} {p : I → ℝ[X]}
    (x : FamilyIndex τ p d m) (i j : I → Fin d) : Prop :=
  ∀b,Valid (i b) (j b) (x b).2

noncomputable def familyCoefficient {τ : I → FramedShape} {p : I → ℝ[X]}
    (x : FamilyIndex τ p d m) : ℝ := ∏b,(p b).coeff (x b).1.val

noncomputable def familyHermiteProduct {τ : I → FramedShape} {p : I → ℝ[X]}
    (x : FamilyIndex τ p d m) (i j : I → Fin d) (v : Fin m → Fin d → ℝ) : ℝ :=
  ∏f : FamilyFactor x,(sampleHermite d (familyDegree x f)).eval
    (v (familyCoordinate x i j f).1 (familyCoordinate x i j f).2)

/-- One global original-color factor family, including all cross-copy
numerical coincidences.  It is not a product of independent expectations. -/
theorem product_atoms_eq_original_global_family (τ : I → FramedShape)
    (p : I → ℝ[X]) (i j : I → Fin d) (x : FamilyIndex τ p d m)
    (v : Fin m → Fin d → ℝ) :
    (∏b,atom (τ b) (p b) (i b) (j b) (x b) v)=
      if FamilyValid x i j then familyCoefficient x*familyHermiteProduct x i j v else 0 := by
  simp only [atom,Finset.prod_mul_distrib,Fintype.prod_ite_zero]
  by_cases hv : FamilyValid x i j
  · rw [ite_eq_left hv]
    simp only [FamilyValid] at hv
    rw [ite_eq_left hv]
    simp only [familyCoefficient,familyHermiteProduct,Fintype.prod_sigma,
      familyDegree,familyCoordinate,hermiteProduct]
  · rw [ite_eq_right hv]
    simp only [FamilyValid] at hv
    rw [ite_eq_right hv,mul_zero]

/-- Exact Gaussian evaluation of each coupled occupied numerical family.
The exponent is its actual total original Hermite degree, including both
output roots and both source-boundary factors in every copy. -/
theorem integral_product_atoms_eq_original_numeric_pairing (τ : I → FramedShape)
    (p : I → ℝ[X]) (i j : I → Fin d) (x : FamilyIndex τ p d m) :
    (∫v : Fin m → Fin d → ℝ,
      (∏b,atom (τ b) (p b) (i b) (j b) (x b) v) ∂gaussianSample d m)=
      if FamilyValid x i j then
        familyCoefficient x*(Nat.card (GlobalNumericPairing
          (familyDegree x) (familyCoordinate x i j)) : ℝ)*
            (d : ℝ)⁻¹^((∑f : FamilyFactor x,familyDegree x f)/2)
      else 0 := by
  simp_rw [product_atoms_eq_original_global_family]
  by_cases hv : FamilyValid x i j
  · simp only [ite_eq_left hv]
    rw [integral_const_mul]
    have h:=integral_numeric_hermite_product_global
      (familyDegree x) (familyCoordinate x i j)
    change (∫v : Fin m → Fin d → ℝ,familyHermiteProduct x i j v
      ∂gaussianSample d m)=_ at h
    rw [h]
    ring
  · simp [hv]

/-- Complete signed mixed moment of the ACTUAL occupied responses.
Every original polynomial coefficient, source embedding, occupied square,
free Gram sample/coordinate choice and output-root pair occurs exactly once. -/
theorem integral_propagated_repeated_product_eq_original_family
    (τ : I → FramedShape) (p : I → ℝ[X]) (i j : I → Fin d) :
    (∫v : Fin m → Fin d → ℝ,
      (∏b,aeval (offdiagLiftConstraint v) (p b)
        (repeatedSampleCollision (τ b) v) (i b) (j b)) ∂gaussianSample d m)=
      ∑x : FamilyIndex τ p d m,
        if FamilyValid x i j then
          familyCoefficient x*(Nat.card (GlobalNumericPairing
            (familyDegree x) (familyCoordinate x i j)) : ℝ)*
              (d : ℝ)⁻¹^((∑f : FamilyFactor x,familyDegree x f)/2)
        else 0 := by
  simp_rw [propagated_repeated_entry_eq_original_family]
  simp_rw [Fintype.prod_sum]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro x _
    exact integral_product_atoms_eq_original_numeric_pairing τ p i j x
  · intro x _
    exact (IsPolyFn.prod Finset.univ
      (fun b _=>atom_isPolyFn (τ b) (p b) (i b) (j b) (x b))).integrable

end Mixed
end EllipsoidFitting.Graph.CompressedLiftGram.OccupiedSourcePath
