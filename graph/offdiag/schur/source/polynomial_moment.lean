import graph.offdiag.schur.actual.root_mass
import graph.offdiag.schur.source.wick_regroup

/-!
# Polynomial moment

This module collects the following parts, each in its own section:

- `moment_regroup`: Exact complete original source-label and output-sector fibers.  No output sector or numerical coincidence is discarded in this reindexing.
- `power_moment`: The integral of the actual coupled source powers is the complete physical-normalized signed raw mass.  Source copies are never separated into independent expectations.
- `polynomial_moment`: Actual polynomial Schur-source response moments.  Polynomial signs, all root sectors, and the original Gaussian normalization remain inside the finite coupled Wick sum.
-/

/-! ## `moment_regroup` -/

section

/-! Exact complete original source-label and output-sector fibers.  No
output sector or numerical coincidence is discarded in this reindexing. -/
open Matrix MeasureTheory Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open GramRankOne InitialWrapHermite
variable {I : Type} [Fintype I] {d m : ℕ}

abbrev SchurSourcePathData (τ : I → FramedShape) (l : I → ℕ) (d m : ℕ) :=
  (∀b,Fin (l b+1) → Fin m) × (∀b,Fin (l b) → Fin d × Fin d) ×
    (∀b,Fin (τ b).squares ↪ Fin m) × (∀b,Fin ((τ b).interior+2) ↪ Fin d)

def SchurSourcePathValid {τ : I → FramedShape} {l : I → ℕ}
    (X : SchurSourcePathData τ l d m) : Prop :=
  ∀b e,(X.2.1 b e).1 ≠ (X.2.1 b e).2

abbrev SchurSourcePathLabels (τ : I → FramedShape) (l : I → ℕ) (d m : ℕ) :=
  {X : SchurSourcePathData τ l d m // SchurSourcePathValid X}

noncomputable instance schurSourcePathLabelsFintype (τ : I → FramedShape) (l : I → ℕ) :
    Fintype (SchurSourcePathLabels τ l d m) := Fintype.ofFinite _

abbrev SchurSourcePathPairing {τ : I → FramedShape} {l : I → ℕ}
    (X : SchurSourcePathLabels τ l d m)
    (x : VerticalDiagonalMixedRootWick.Assignment I d) :=
  SchurSourceProductPairing τ l X.val.2.2.1 X.val.2.2.2 X.val.1 X.val.2.1 x

noncomputable local instance pathPairingFintype {τ : I → FramedShape} {l : I → ℕ}
    (X : SchurSourcePathLabels τ l d m)
    (x : VerticalDiagonalMixedRootWick.Assignment I d) : Fintype (SchurSourcePathPairing X x) :=
  Fintype.ofFinite _

abbrev SchurSourceWickWitness (τ : I → FramedShape) (l : I → ℕ) (d m : ℕ) :=
  ΣX : SchurSourcePathLabels τ l d m,
    Σx : VerticalDiagonalMixedRootWick.Assignment I d,SchurSourcePathPairing X x

noncomputable local instance actualSourceRawFintype (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) : Fintype (SchurSourcePhysical.RawPairing τ l s) := Fintype.ofFinite _

/-- The sector and every original factor mate are read from the same
Gaussian witness.  The inverse restores all four numerical source arrays. -/
noncomputable def schurSourceWickNumericalEquiv (τ : I → FramedShape) (l : I → ℕ) :
    SchurSourceWickWitness τ l d m ≃
      Σs : I → Fin 2,SchurSourcePhysical.NumericalWord τ l s d m where
  toFun Y := ⟨fun b=>(Y.2.1 b).1,{
    sourceRows := Y.1.val.2.2.1
    sourceCircles := Y.1.val.2.2.2
    walkRows := Y.1.val.1
    gramCircles := Y.1.val.2.1
    rootCircle := fun b=>(Y.2.1 b).2
    gram_distinct := Y.1.property
    pairing := Y.2.2}⟩
  invFun Y := ⟨⟨(Y.2.walkRows,Y.2.gramCircles,Y.2.sourceRows,Y.2.sourceCircles),
    Y.2.gram_distinct⟩,fun b=>(Y.1 b,Y.2.rootCircle b),Y.2.pairing⟩
  left_inv := by
    rintro ⟨⟨⟨A,D,S,C⟩,hD⟩,x,W⟩
    rfl
  right_inv := by
    rintro ⟨s,Y⟩
    cases Y
    rfl

noncomputable def schurSourceWickGeneratedEquiv (τ : I → FramedShape) (l : I → ℕ) :
    SchurSourceWickWitness τ l d m ≃
      Σs : I → Fin 2,ΣP : SchurSourcePhysical.RawPairing τ l s,
        SchurSourcePhysical.GeneratedLabels τ l s P d m :=
  (schurSourceWickNumericalEquiv τ l).trans
    (Equiv.sigmaCongrRight (fun _ => SchurSourcePhysical.numericalWordSameRawEquiv.trans
      (Equiv.sigmaCongrRight (fun _ => SchurSourcePhysical.sameRawGeneratedLabelsEquiv))))

theorem schurSourceWickGeneratedEquiv_weight (τ : I → FramedShape) (l : I → ℕ)
    (kind : I → VerticalDiagonalMixedRootWick.RootKind d)
    (Y : SchurSourceWickWitness τ l d m) :
    (∏b,schurSourceProjectedRootWeight (kind b)
      ((schurSourceWickGeneratedEquiv τ l Y).1 b)
      ((schurSourceWickGeneratedEquiv τ l Y).2.2.circle (Quotient.mk _ (.inr (.inr b)))))=
      schurSourceProjectedCoefficient kind Y.2.1 := rfl

/-- The normalization is the number of genuine physical sample rows,
including zero-length walks and every original source row. -/
theorem schurSourcePhysicalRow_card (τ : I → FramedShape) (l : I → ℕ) :
    Nat.card (SchurSourcePhysical.Row τ l)=∑b,((τ b).squares+l b+1) := by
  simp only [SchurSourcePhysical.Row,VerticalRootPairGramWick.SourceRows,
    VerticalRootPairGramWick.WalkRows,Nat.card_sum,Nat.card_sigma,Nat.card_fin,
    Finset.sum_add_distrib]
  omega

/-- Full signed finite Wick mass, with all active and inactive sectors.
The equality imposes no relations between unrelated numerical labels. -/
theorem schurSourcePath_count_sum_eq_actualSignedRootMass
    (τ : I → FramedShape) (l : I → ℕ)
    (kind : I → VerticalDiagonalMixedRootWick.RootKind d) :
    (∑X : SchurSourcePathLabels τ l d m,
      ∑x : VerticalDiagonalMixedRootWick.Assignment I d,
        schurSourceProjectedCoefficient kind x * (Nat.card (SchurSourcePathPairing X x) : ℝ) *
          (d : ℝ)⁻¹^(2*(∑b,((τ b).squares+l b+1))))=
      ∑s : I → Fin 2,∑P : SchurSourcePhysical.RawPairing τ l s,
        SchurSourcePhysical.Stationary.actualSignedRootMass (m:=m) τ l s P kind := by
  have h := (schurSourceWickGeneratedEquiv (d:=d) (m:=m) τ l).sum_comp
    (fun Y => ∏b,schurSourceProjectedRootWeight (kind b) (Y.1 b)
      (Y.2.2.circle (Quotient.mk _ (.inr (.inr b)))))
  simp only [schurSourceWickGeneratedEquiv_weight,Fintype.sum_sigma] at h
  have hc : (∑X : SchurSourcePathLabels τ l d m,
      ∑x : VerticalDiagonalMixedRootWick.Assignment I d,
        schurSourceProjectedCoefficient kind x * (Nat.card (SchurSourcePathPairing X x) : ℝ))=
      ∑s : I → Fin 2,∑P : SchurSourcePhysical.RawPairing τ l s,
        ∑Y : SchurSourcePhysical.GeneratedLabels τ l s P d m,
          ∏b,schurSourceProjectedRootWeight (kind b) (s b)
            (Y.circle (Quotient.mk _ (.inr (.inr b)))) := by
    rw [←h]
    apply Finset.sum_congr rfl
    intro X _
    apply Finset.sum_congr rfl
    intro x _
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card]
    ring
  simp only [SchurSourcePhysical.Stationary.actualSignedRootMass,
    schurSourcePhysicalRow_card,←Finset.sum_mul]
  rw [hc]

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `power_moment` -/

section

/-! The integral of the actual coupled source powers is the complete
physical-normalized signed raw mass.  Source copies are never separated
into independent expectations. -/
open Matrix MeasureTheory Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open GramRankOne InitialWrapHermite
variable {I : Type} [Fintype I] {d m : ℕ}

private abbrev CopyPathData (τ : FramedShape) (n d m : ℕ) :=
  (Fin (n+1) → Fin m) × (Fin n → Fin d × Fin d) ×
    (Fin τ.squares ↪ Fin m) × (Fin (τ.interior+2) ↪ Fin d)

private def copyPathValid {τ : FramedShape} {n d m : ℕ}
    (x : CopyPathData τ n d m) : Prop := ∀e,(x.2.1 e).1 ≠ (x.2.1 e).2

private noncomputable def copyPathProduct {τ : FramedShape} {n d m : ℕ}
    (x : CopyPathData τ n d m) (k : VerticalDiagonalMixedRootWick.RootKind d)
    (v : Fin m → Fin d → ℝ) : ℝ :=
  diagonalSchurSourcePathTerm τ v x.2.2.1 x.2.2.2 x.1 x.2.1 k

private theorem power_eq_copyPaths (τ : FramedShape) (n : ℕ)
    (k : VerticalDiagonalMixedRootWick.RootKind d) (v : Fin m → Fin d → ℝ) :
    diagonalSchurSourcePower v n k τ=
      ∑x : CopyPathData τ n d m,if copyPathValid x then copyPathProduct x k v else 0 := by
  rw [diagonalSchurSourcePower_eq_paths]
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro A _
  apply Finset.sum_congr rfl
  intro D _
  apply Finset.sum_congr rfl
  intro S _
  apply Finset.sum_congr rfl
  intro C _
  by_cases hD : ∀e : Fin n,(D e).1≠(D e).2
  · have hv : copyPathValid (τ:=τ) (A,D,S,C) := hD
    rw [ite_eq_left hD,ite_eq_left hv]
    rfl
  · have hv : ¬copyPathValid (τ:=τ) (A,D,S,C) := hD
    rw [ite_eq_right hD,ite_eq_right hv]

private noncomputable def copyPathPiEquiv (τ : I → FramedShape) (l : I → ℕ) :
    (∀b,CopyPathData (τ b) (l b) d m) ≃ SchurSourcePathData τ l d m where
  toFun x := (fun b=>(x b).1,fun b=>(x b).2.1,
    fun b=>(x b).2.2.1,fun b=>(x b).2.2.2)
  invFun x := fun b=>(x.1 b,x.2.1 b,x.2.2.1 b,x.2.2.2 b)
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def schurSourcePathProduct {τ : I → FramedShape} {l : I → ℕ}
    (X : SchurSourcePathData τ l d m)
    (kind : I → VerticalDiagonalMixedRootWick.RootKind d)
    (v : Fin m → Fin d → ℝ) : ℝ :=
  ∏b,diagonalSchurSourcePathTerm (τ b) v (X.2.2.1 b) (X.2.2.2 b) (X.1 b) (X.2.1 b) (kind b)

private theorem source_sum_valid (τ : I → FramedShape) (l : I → ℕ)
    (F : SchurSourcePathData τ l d m → ℝ) :
    (∑X : SchurSourcePathLabels τ l d m,F X.val)=
      ∑X : SchurSourcePathData τ l d m,if SchurSourcePathValid X then F X else 0 := by
  symm
  rw [←Finset.sum_filter]
  rw [Finset.sum_subtype _ (p:=fun X : SchurSourcePathData τ l d m=>SchurSourcePathValid X)
    (F:=inferInstance) (by simp)]

/-- All original source embeddings and all free walk labels are summed
pointwise before any Gaussian integral or root-sector expansion. -/
theorem diagonalSchurSourcePowerProduct_eq_paths
    (τ : I → FramedShape) (l : I → ℕ)
    (kind : I → VerticalDiagonalMixedRootWick.RootKind d) (v : Fin m → Fin d → ℝ) :
    (∏b,diagonalSchurSourcePower v (l b) (kind b) (τ b))=
      ∑X : SchurSourcePathLabels τ l d m,schurSourcePathProduct X.val kind v := by
  simp_rw [power_eq_copyPaths]
  rw [Fintype.prod_sum]
  simp only [Fintype.prod_ite_zero]
  rw [source_sum_valid τ l (fun X=>schurSourcePathProduct X kind v)]
  have he := (copyPathPiEquiv (d:=d) (m:=m) τ l).sum_comp
    (fun X=>if SchurSourcePathValid X then schurSourcePathProduct X kind v else 0)
  refine Eq.trans ?_ he
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : ∀b,copyPathValid (x b)
  · have hy : SchurSourcePathValid (copyPathPiEquiv τ l x) := hx
    simp only [ite_eq_left hx,ite_eq_left hy]
    rfl
  · have hy : ¬SchurSourcePathValid (copyPathPiEquiv τ l x) := hx
    simp only [ite_eq_right hx,ite_eq_right hy]

theorem diagonalSchurSourcePathProduct_isPolyFn (hd : d≠0)
    (τ : I → FramedShape) (l : I → ℕ)
    (S : ∀b,Fin (τ b).squares ↪ Fin m) (C : ∀b,Fin ((τ b).interior+2) ↪ Fin d)
    (A : ∀b,Fin (l b+1) → Fin m) (D : ∀b,Fin (l b) → Fin d × Fin d)
    (kind : I → VerticalDiagonalMixedRootWick.RootKind d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ=>
      ∏b,diagonalSchurSourcePathTerm (τ b) v (S b) (C b) (A b) (D b) (kind b)) := by
  simp_rw [diagonalSchurSourcePathProduct_eq_mixedProduct,
    VerticalDiagonalMixedRootWick.actualProduct_eq_sector_sum hd]
  apply IsPolyFn.sum
  intro x _
  exact (VerticalDiagonalMixedRootWick.monomial_isPolyFn _ _ _ x).smul _

theorem diagonalSchurSourcePowerProduct_isPolyFn (hd : d≠0)
    (τ : I → FramedShape) (l : I → ℕ)
    (kind : I → VerticalDiagonalMixedRootWick.RootKind d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ=>
      ∏b,diagonalSchurSourcePower v (l b) (kind b) (τ b)) := by
  simp_rw [diagonalSchurSourcePowerProduct_eq_paths]
  apply IsPolyFn.sum
  intro X _
  exact diagonalSchurSourcePathProduct_isPolyFn hd τ l X.val.2.2.1 X.val.2.2.2
    X.val.1 X.val.2.1 kind

noncomputable local instance sourceMomentRawFintype (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) : Fintype (SchurSourcePhysical.RawPairing τ l s) := Fintype.ofFinite _

/-- The actual coupled power moment with scalar or trace-free output
roots, including every inactive sector at its exact signed coefficient. -/
theorem integral_diagonalSchurSourcePowerProduct_eq_actualSignedRootMass (hd : d≠0)
    (τ : I → FramedShape) (l : I → ℕ)
    (hrows : ∀b (q : Fin (τ b).squares),∑c : Fin ((τ b).interior+2),(τ b).edge q c=4)
    (kind : I → VerticalDiagonalMixedRootWick.RootKind d) :
    (∫v : Fin m → Fin d → ℝ,
      (∏b,diagonalSchurSourcePower v (l b) (kind b) (τ b)) ∂gaussianSample d m)=
      ∑s : I → Fin 2,∑P : SchurSourcePhysical.RawPairing τ l s,
        SchurSourcePhysical.Stationary.actualSignedRootMass (m:=m) τ l s P kind := by
  simp_rw [diagonalSchurSourcePowerProduct_eq_paths]
  rw [integral_finsetSum]
  · simp only [schurSourcePathProduct]
    simp_rw [integral_diagonalSchurSourcePathProduct_eq_count hd τ l hrows]
    exact schurSourcePath_count_sum_eq_actualSignedRootMass τ l kind
  · intro X _
    exact (diagonalSchurSourcePathProduct_isPolyFn hd τ l X.val.2.2.1 X.val.2.2.2
      X.val.1 X.val.2.1 kind).integrable

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `polynomial_moment` -/

section

/-! Actual polynomial Schur-source response moments.  Polynomial signs,
all root sectors, and the original Gaussian normalization remain inside
the finite coupled Wick sum. -/
open Matrix MeasureTheory Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open GramRankOne InitialWrapHermite
variable {I : Type} [Fintype I] {d m : ℕ}

/-- A genuine polynomial of the original offdiagonal Gram applied to the
constraint vector of the original source, paired with the actual output. -/
noncomputable def diagonalSchurSourcePolynomial (v : Fin m → Fin d → ℝ)
    (p : ℝ[X]) (kind : VerticalDiagonalMixedRootWick.RootKind d) (τ : FramedShape) : ℝ :=
  diagonalRootColumn v kind ⬝ᵥ
    ((aeval (offdiagGram v) p)*ᵥconstraintMap v (τ.toShape.matrix v))

theorem diagonalSchurSourcePolynomial_eq_sum_powers (v : Fin m → Fin d → ℝ)
    (p : ℝ[X]) (kind : VerticalDiagonalMixedRootWick.RootKind d) (τ : FramedShape) :
    diagonalSchurSourcePolynomial v p kind τ=
      ∑n : Fin (p.natDegree+1),p.coeff n.val*diagonalSchurSourcePower v n.val kind τ := by
  unfold diagonalSchurSourcePolynomial
  simp only [Polynomial.aeval_eq_sum_range,Matrix.sum_mulVec,Matrix.smul_mulVec,
    dotProduct_sum,dotProduct_smul,smul_eq_mul]
  exact (Fin.sum_univ_eq_sum_range
    (fun n : ℕ=>p.coeff n*diagonalSchurSourcePower v n kind τ) (p.natDegree+1)).symm

/-- Coefficients remain signed through the full coupled product. -/
theorem diagonalSchurSourcePolynomialProduct_eq_sum_powers
    (v : Fin m → Fin d → ℝ) (τ : I → FramedShape) (p : I → ℝ[X])
    (kind : I → VerticalDiagonalMixedRootWick.RootKind d) :
    (∏b,diagonalSchurSourcePolynomial v (p b) (kind b) (τ b))=
      ∑L : (∀b,Fin ((p b).natDegree+1)),(∏b,(p b).coeff (L b).val)*
        (∏b,diagonalSchurSourcePower v (L b).val (kind b) (τ b)) := by
  simp_rw [diagonalSchurSourcePolynomial_eq_sum_powers]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro L _
  exact Finset.prod_mul_distrib

theorem diagonalSchurSourcePolynomialProduct_isPolyFn (hd : d≠0)
    (τ : I → FramedShape) (p : I → ℝ[X])
    (kind : I → VerticalDiagonalMixedRootWick.RootKind d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ=>
      ∏b,diagonalSchurSourcePolynomial v (p b) (kind b) (τ b)) := by
  simp_rw [diagonalSchurSourcePolynomialProduct_eq_sum_powers]
  apply IsPolyFn.sum
  intro L _
  exact (diagonalSchurSourcePowerProduct_isPolyFn hd τ (fun b=>(L b).val) kind).smul
    (∏b,(p b).coeff (L b).val)

noncomputable local instance polynomialMomentRawFintype (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) : Fintype (SchurSourcePhysical.RawPairing τ l s) := Fintype.ofFinite _

/-- Exact original-source polynomial product moment, including zero
walk lengths and inactive scalar/trace-free output sectors.  Neither
coefficient cancellation nor output projector cancellation is relaxed. -/
theorem integral_diagonalSchurSourcePolynomialProduct_eq_actualSignedRootMass (hd : d≠0)
    (τ : I → FramedShape) (p : I → ℝ[X])
    (hrows : ∀b (q : Fin (τ b).squares),∑c : Fin ((τ b).interior+2),(τ b).edge q c=4)
    (kind : I → VerticalDiagonalMixedRootWick.RootKind d) :
    (∫v : Fin m → Fin d → ℝ,
      (∏b,diagonalSchurSourcePolynomial v (p b) (kind b) (τ b)) ∂gaussianSample d m)=
      ∑L : (∀b,Fin ((p b).natDegree+1)),(∏b,(p b).coeff (L b).val)*
        (∑s : I → Fin 2,∑P : SchurSourcePhysical.RawPairing τ (fun b=>(L b).val) s,
          SchurSourcePhysical.Stationary.actualSignedRootMass (m:=m)
            τ (fun b=>(L b).val) s P kind) := by
  simp_rw [diagonalSchurSourcePolynomialProduct_eq_sum_powers]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul]
    apply Finset.sum_congr rfl
    intro L _
    rw [integral_diagonalSchurSourcePowerProduct_eq_actualSignedRootMass hd τ
      (fun b=>(L b).val) hrows kind]
  · intro L _
    exact ((diagonalSchurSourcePowerProduct_isPolyFn hd τ (fun b=>(L b).val) kind).smul
      (∏b,(p b).coeff (L b).val)).integrable

end EllipsoidFitting.Graph.CompressedLiftGram

end
