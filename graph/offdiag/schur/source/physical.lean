import graph.offdiag.schur.power_wick
import graph.wrap
import graph.vertical.root.pair.gram.normal_trace_circles

/-!
# Physical

This module collects the following parts, each in its own section:

- `response`: Actual original-source inputs to the diagonal Schur channel
- `product_wick`: Coupled actual Schur-source products at their exact normalization
- `physical`: Actual physical rows and circles of the diagonal source response
-/

/-! ## `response` -/

section

/-! # Actual original-source inputs to the diagonal Schur channel

Every original source labeling is still injective on its own square and
circle vertices. Its constraint evaluation adds two distinct original
first-Hermite factors, at the actual end of the free Gram walk. No walk
sample injectivity or generated source-kernel premise is introduced.
-/

open Matrix Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open GramRankOne InitialWrapHermite

variable {d m : ℕ}

abbrev SchurSourceFactor (τ : FramedShape) (l : ℕ) :=
  ((Fin τ.squares × Fin (τ.interior+2)) ⊕ Fin 2) ⊕ GramTraceFactor l

def schurSourceDegree (τ : FramedShape) (l : ℕ) : SchurSourceFactor τ l → ℕ :=
  Sum.elim (Sum.elim (fun f=>τ.edge f.1 f.2) (fun _=>1)) (fun _=>1)

def schurSourceCoordinate {l : ℕ} (τ : FramedShape)
    (S : Fin τ.squares ↪ Fin m) (C : Fin (τ.interior+2) ↪ Fin d)
    (A : Fin (l+1) → Fin m) (D : Fin l → Fin d × Fin d) :
    SchurSourceFactor τ l → Fin m × Fin d :=
  Sum.elim
    (Sum.elim (fun f=>(S f.1,C f.2))
      (fun u=>(A (Fin.last l),C ⟨u.val,by have hu:=u.isLt;omega⟩)))
    (gramTraceCoordinate (VerticalRootPairGramWick.pathLabels A D))

noncomputable def diagonalSchurSourcePathTerm {l : ℕ} (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) (S : Fin τ.squares ↪ Fin m)
    (C : Fin (τ.interior+2) ↪ Fin d) (A : Fin (l+1) → Fin m)
    (D : Fin l → Fin d × Fin d) (k : VerticalDiagonalMixedRootWick.RootKind d) : ℝ :=
  diagonalRootColumn v k (A 0)*gramTraceMonomial v (VerticalRootPairGramWick.pathLabels A D)*
    (v (A (Fin.last l)) (C 0)*v (A (Fin.last l)) (C 1)*τ.toShape.labelingWeight v S C)

/-- The original factor array includes all literal source Hermite colors,
its two boundary H₁ factors, and four fresh original factors per Gram edge. -/
theorem schurSourceMonomial_factor {l : ℕ} (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) (S : Fin τ.squares ↪ Fin m)
    (C : Fin (τ.interior+2) ↪ Fin d) (A : Fin (l+1) → Fin m)
    (D : Fin l → Fin d × Fin d) :
    (∏f : SchurSourceFactor τ l,(sampleHermite d (schurSourceDegree τ l f)).eval
      (v (schurSourceCoordinate τ S C A D f).1 (schurSourceCoordinate τ S C A D f).2))=
      (τ.toShape.labelingWeight v S C*
        (v (A (Fin.last l)) (C 0)*v (A (Fin.last l)) (C 1)))*
          gramTraceMonomial v (VerticalRootPairGramWick.pathLabels A D) := by
  simp only [SchurSourceFactor,Fintype.prod_sum_type,schurSourceDegree,schurSourceCoordinate,
    Sum.elim_inl,Sum.elim_inr,Fintype.prod_prod_type,sampleHermite_one,Polynomial.eval_X,
    Fin.prod_univ_two,gramTraceMonomial,BipartiteShape.labelingWeight]
  rfl

/-- Scalar and trace-free endpoints both specialize the proved genuine
mixed-root model, with no auxiliary source or response postulate. -/
theorem diagonalSchurSourcePathTerm_eq_mixedProduct {l : ℕ} (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) (S : Fin τ.squares ↪ Fin m)
    (C : Fin (τ.interior+2) ↪ Fin d) (A : Fin (l+1) → Fin m)
    (D : Fin l → Fin d × Fin d) (k : VerticalDiagonalMixedRootWick.RootKind d) :
    diagonalSchurSourcePathTerm τ v S C A D k=
      VerticalDiagonalMixedRootWick.actualProduct (schurSourceDegree τ l)
        (schurSourceCoordinate τ S C A D) (fun _ : Fin 1=>A 0) (fun _=>k) v := by
  rw [VerticalDiagonalMixedRootWick.actualProduct,schurSourceMonomial_factor]
  simp only [Fin.prod_univ_one,diagonalSchurSourcePathTerm,diagonalRootColumn]
  ring

noncomputable def diagonalSchurSourcePower (v : Fin m → Fin d → ℝ) (l : ℕ)
    (k : VerticalDiagonalMixedRootWick.RootKind d) (τ : FramedShape) : ℝ :=
  diagonalRootColumn v k ⬝ᵥ
    ((offdiagGram v)^l*ᵥconstraintMap v (τ.toShape.matrix v))

/-- The actual source response is exactly its own injective source-label
sum and free original Gram walk, including the zero-length walk. -/
theorem diagonalSchurSourcePower_eq_paths (v : Fin m → Fin d → ℝ) (l : ℕ)
    (k : VerticalDiagonalMixedRootWick.RootKind d) (τ : FramedShape) :
    diagonalSchurSourcePower v l k τ=
      ∑A : Fin (l+1) → Fin m,∑D : Fin l → Fin d × Fin d,
        ∑S : Fin τ.squares ↪ Fin m,∑C : Fin (τ.interior+2) ↪ Fin d,
          if ∀e,(D e).1≠(D e).2 then diagonalSchurSourcePathTerm τ v S C A D k else 0 := by
  have he:=matrix_open_walk_sum (offdiagGram v) (diagonalRootColumn v k)
    (constraintMap v (τ.toShape.matrix v)) l
  change _=diagonalSchurSourcePower v l k τ at he
  rw [←he]
  apply Finset.sum_congr rfl
  intro A _
  have hp:=product_offdiagGram_entries v
    (fun e : Fin l=>(A e.castSucc,A e.succ))
  change (∏e : Fin l,offdiagGram v (A e.castSucc) (A e.succ))=_ at hp
  rw [hp,Finset.mul_sum,Finset.sum_mul,WrapProductBridge.constraint_graph_labeling_sum]
  apply Finset.sum_congr rfl
  intro D _
  by_cases hD : ∀e : Fin l,(D e).1≠(D e).2
  · simp only [ite_eq_left hD]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro C _
    rfl
  · simp only [ite_eq_right hD,mul_zero,zero_mul,Finset.sum_const_zero]

/-- The old physical rows retain their original four Gaussian slots;
the source boundary and one output root close the actual walk degree. -/
theorem schurSourceDegree_sum (τ : FramedShape)
    (hrows : ∀q : Fin τ.squares,∑c : Fin (τ.interior+2),τ.edge q c=4) (l : ℕ) :
    (∑f : SchurSourceFactor τ l,schurSourceDegree τ l f)=4*τ.squares+2+4*l := by
  simp only [SchurSourceFactor,schurSourceDegree,Fintype.sum_sum_type,
    Sum.elim_inl,Sum.elim_inr,Fintype.sum_prod_type,hrows,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,Fintype.card_prod,
    nsmul_eq_mul,Nat.cast_id]
  omega

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `product_wick` -/

section

/-! # Coupled actual Schur-source products at their exact normalization

All copies are paired together on their original Hermite-factor domain.
The constant sectors of actual norm-vector roots pay their exact d inverse
coefficient. Trace-free root projectors keep their signs in the finite sum.
No independent-copy or source-response estimate is supplied.
-/

open Matrix MeasureTheory Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open GramRankOne InitialWrapHermite

variable {I : Type*} [Fintype I] {d m : ℕ}

abbrev SchurSourceProductFactor (τ : I → FramedShape) (l : I → ℕ) :=
  Σb : I,SchurSourceFactor (τ b) (l b)

def schurSourceProductDegree (τ : I → FramedShape) (l : I → ℕ) :
    SchurSourceProductFactor τ l → ℕ := fun f=>schurSourceDegree (τ f.1) (l f.1) f.2

def schurSourceProductCoordinate (τ : I → FramedShape) (l : I → ℕ)
    (S : ∀b,Fin (τ b).squares ↪ Fin m) (C : ∀b,Fin ((τ b).interior+2) ↪ Fin d)
    (A : ∀b,Fin (l b+1) → Fin m) (D : ∀b,Fin (l b) → Fin d × Fin d) :
    SchurSourceProductFactor τ l → Fin m × Fin d :=
  fun f=>schurSourceCoordinate (τ f.1) (S f.1) (C f.1) (A f.1) (D f.1) f.2

abbrev SchurSourceProductPairing (τ : I → FramedShape) (l : I → ℕ)
    (S : ∀b,Fin (τ b).squares ↪ Fin m) (C : ∀b,Fin ((τ b).interior+2) ↪ Fin d)
    (A : ∀b,Fin (l b+1) → Fin m) (D : ∀b,Fin (l b) → Fin d × Fin d)
    (x : VerticalDiagonalMixedRootWick.Assignment I d) :=
  VerticalDiagonalMixedRootWick.Pairing (schurSourceProductDegree τ l)
    (schurSourceProductCoordinate τ l S C A D) (fun b=>A b 0) x

/-- Every cross-copy coincidence is retained in the one actual mixed-root
factor product, rather than multiplying individual expectations. -/
theorem diagonalSchurSourcePathProduct_eq_mixedProduct (τ : I → FramedShape) (l : I → ℕ)
    (S : ∀b,Fin (τ b).squares ↪ Fin m) (C : ∀b,Fin ((τ b).interior+2) ↪ Fin d)
    (A : ∀b,Fin (l b+1) → Fin m) (D : ∀b,Fin (l b) → Fin d × Fin d)
    (kind : I → VerticalDiagonalMixedRootWick.RootKind d) (v : Fin m → Fin d → ℝ) :
    (∏b,diagonalSchurSourcePathTerm (τ b) v (S b) (C b) (A b) (D b) (kind b))=
      VerticalDiagonalMixedRootWick.actualProduct (schurSourceProductDegree τ l)
        (schurSourceProductCoordinate τ l S C A D) (fun b=>A b 0) kind v := by
  have he (b : I) : diagonalSchurSourcePathTerm (τ b) v (S b) (C b) (A b) (D b) (kind b)=
      (∏f : SchurSourceFactor (τ b) (l b),
        (sampleHermite d (schurSourceDegree (τ b) (l b) f)).eval
          (v (schurSourceCoordinate (τ b) (S b) (C b) (A b) (D b) f).1
            (schurSourceCoordinate (τ b) (S b) (C b) (A b) (D b) f).2))*
          VerticalDiagonalMixedRootWick.rootValue v (A b 0) (kind b) := by
    rw [diagonalSchurSourcePathTerm_eq_mixedProduct,VerticalDiagonalMixedRootWick.actualProduct]
    simp only [Fin.prod_univ_one]
  simp_rw [he]
  rw [Finset.prod_mul_distrib]
  simp only [VerticalDiagonalMixedRootWick.actualProduct,schurSourceProductDegree,
    schurSourceProductCoordinate,Fintype.prod_sigma]

noncomputable def schurSourceProjectedRootWeight
    (k : VerticalDiagonalMixedRootWick.RootKind d) (j : Fin 2) (c : Fin d) : ℝ :=
  match k with
  | none=>1
  | some a=>if j=0 then traceFreeDiagonalWeight a c else 0

noncomputable def schurSourceProjectedCoefficient
    (kind : I → VerticalDiagonalMixedRootWick.RootKind d)
    (x : VerticalDiagonalMixedRootWick.Assignment I d) : ℝ :=
  ∏b,schurSourceProjectedRootWeight (kind b) (x b).1 (x b).2

def schurSourceConstantSectorCount (x : VerticalDiagonalMixedRootWick.Assignment I d) : ℕ :=
  ∑b,if (x b).1=0 then 0 else 1

/-- Only actual scalar-root constant sectors use an inverse-dimension
coefficient; inactive trace-free sectors have coefficient zero. -/
theorem schurSourceCoefficient_eq_normalized
    (kind : I → VerticalDiagonalMixedRootWick.RootKind d)
    (x : VerticalDiagonalMixedRootWick.Assignment I d) :
    VerticalDiagonalMixedRootWick.coefficient kind x=
      (d : ℝ)⁻¹^(schurSourceConstantSectorCount x)*schurSourceProjectedCoefficient kind x := by
  have he (b : I) : VerticalDiagonalMixedRootWick.rootWeight (kind b) (x b).1 (x b).2=
      (d : ℝ)⁻¹^(if (x b).1=0 then 0 else 1)*
        schurSourceProjectedRootWeight (kind b) (x b).1 (x b).2 := by
    cases hk : kind b with
    | none=>by_cases h : (x b).1=0 <;>
      simp [VerticalDiagonalMixedRootWick.rootWeight,schurSourceProjectedRootWeight,h]
    | some a=>by_cases h : (x b).1=0 <;>
      simp [VerticalDiagonalMixedRootWick.rootWeight,schurSourceProjectedRootWeight,h]
  simp only [VerticalDiagonalMixedRootWick.coefficient,he,Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum,schurSourceConstantSectorCount,schurSourceProjectedCoefficient]

/-- The original per-row degrees give the same common normalization in
every actual scalar/trace-free output sector. -/
theorem schurSourceProduct_degree_with_constants (τ : I → FramedShape) (l : I → ℕ)
    (hrows : ∀b (q : Fin (τ b).squares),∑c : Fin ((τ b).interior+2),(τ b).edge q c=4)
    (x : VerticalDiagonalMixedRootWick.Assignment I d) :
    (∑f : SchurSourceProductFactor τ l ⊕ I,
      VerticalDiagonalMixedRootWick.degree (schurSourceProductDegree τ l) x f)+
        2*schurSourceConstantSectorCount x=
      4*(∑b,((τ b).squares+l b+1)) := by
  unfold schurSourceConstantSectorCount
  rw [VerticalDiagonalMixedRootWick.degree_with_constant_sectors]
  change (∑f : SchurSourceProductFactor τ l,schurSourceProductDegree τ l f)+
    2*Fintype.card I=_
  have hs : (∑f : SchurSourceProductFactor τ l,schurSourceProductDegree τ l f)=
      ∑b : I,(4*(τ b).squares+2+4*l b) := by
    simp only [SchurSourceProductFactor,schurSourceProductDegree,Fintype.sum_sigma,
      schurSourceDegree_sum _ (hrows _)]
  rw [hs]
  calc
    _ = ∑b : I,(4*(τ b).squares+2+4*l b+2) := by
      simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
        nsmul_eq_mul,Nat.cast_id]
      omega
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      omega

/-- Exact coupled original-factor Wick sum with each original source paid
once, arbitrary walk lengths, and no discarded signed root cancellation. -/
theorem integral_diagonalSchurSourcePathProduct_eq_count (hd : d≠0)
    (τ : I → FramedShape) (l : I → ℕ)
    (hrows : ∀b (q : Fin (τ b).squares),∑c : Fin ((τ b).interior+2),(τ b).edge q c=4)
    (S : ∀b,Fin (τ b).squares ↪ Fin m) (C : ∀b,Fin ((τ b).interior+2) ↪ Fin d)
    (A : ∀b,Fin (l b+1) → Fin m) (D : ∀b,Fin (l b) → Fin d × Fin d)
    (kind : I → VerticalDiagonalMixedRootWick.RootKind d) :
    (∫v : Fin m → Fin d → ℝ,
      (∏b,diagonalSchurSourcePathTerm (τ b) v (S b) (C b) (A b) (D b) (kind b))
        ∂gaussianSample d m)=
      ∑x : VerticalDiagonalMixedRootWick.Assignment I d,
        schurSourceProjectedCoefficient kind x*
          (Nat.card (SchurSourceProductPairing τ l S C A D x) : ℝ)*
            (d : ℝ)⁻¹^(2*(∑b,((τ b).squares+l b+1))) := by
  simp_rw [diagonalSchurSourcePathProduct_eq_mixedProduct]
  have hi:=VerticalDiagonalMixedRootWick.integral_actualProduct_eq_count hd
    (schurSourceProductDegree τ l) (schurSourceProductCoordinate τ l S C A D)
    (fun b=>A b 0) kind
  rw [hi]
  apply Finset.sum_congr rfl
  intro x _
  rw [schurSourceCoefficient_eq_normalized]
  have hb:=schurSourceProduct_degree_with_constants τ l hrows x
  have he : (∑f : SchurSourceProductFactor τ l ⊕ I,
      VerticalDiagonalMixedRootWick.degree (schurSourceProductDegree τ l) x f)/2+
        schurSourceConstantSectorCount x=2*(∑b,((τ b).squares+l b+1)) := by omega
  change ((d : ℝ)⁻¹^schurSourceConstantSectorCount x*schurSourceProjectedCoefficient kind x)*
      (Nat.card (SchurSourceProductPairing τ l S C A D x) : ℝ)*
        (d : ℝ)⁻¹^((∑f : SchurSourceProductFactor τ l ⊕ I,
          VerticalDiagonalMixedRootWick.degree (schurSourceProductDegree τ l) x f)/2)=_
  rw [show ((d : ℝ)⁻¹^schurSourceConstantSectorCount x*schurSourceProjectedCoefficient kind x)*
      (Nat.card (SchurSourceProductPairing τ l S C A D x) : ℝ)*
        (d : ℝ)⁻¹^((∑f : SchurSourceProductFactor τ l ⊕ I,
          VerticalDiagonalMixedRootWick.degree (schurSourceProductDegree τ l) x f)/2)=
      schurSourceProjectedCoefficient kind x*(Nat.card (SchurSourceProductPairing τ l S C A D x) : ℝ)*
        ((d : ℝ)⁻¹^((∑f : SchurSourceProductFactor τ l ⊕ I,
          VerticalDiagonalMixedRootWick.degree (schurSourceProductDegree τ l) x f)/2)*
            (d : ℝ)⁻¹^schurSourceConstantSectorCount x) by ring]
  rw [←pow_add,he]

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `physical` -/

section

/-! # Actual physical rows and circles of the diagonal source response

Old source labels are injective only inside their literal source. Free walk
labels are unrestricted. The output factor is a single original second
Hermite color, including its genuine zero-degree scalar sector.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite

variable {I : Type*} {d m : ℕ}

abbrev Row (τ : I→ FramedShape) (l : I→ℕ):=VerticalRootPairGramWick.SourceRows τ ⊕ VerticalRootPairGramWick.WalkRows l
abbrev SourceCircles (τ : I→ FramedShape):=Σb : I,Fin ((τ b).interior+2)
abbrev Circle (τ : I→ FramedShape) (l : I→ℕ):=SourceCircles τ ⊕ (VerticalRootPairGramWick.GramCircles l ⊕ I)
abbrev Factor (τ : I→ FramedShape) (l : I→ℕ):=SchurSourceProductFactor τ l ⊕ I

def factorRow (τ : I→ FramedShape) (l : I→ℕ) : Factor τ l→ Row τ l
  | .inl ⟨b,.inl (.inl f)⟩=>.inl ⟨b,f.1⟩
  | .inl ⟨b,.inl (.inr _)⟩=>.inr ⟨b,Fin.last (l b)⟩
  | .inl ⟨b,.inr f⟩=>.inr ⟨b,if f.2.val<2 then f.1.castSucc else f.1.succ⟩
  | .inr b=>.inr ⟨b,0⟩

def factorCircle (τ : I→ FramedShape) (l : I→ℕ) : Factor τ l→ Circle τ l
  | .inl ⟨b,.inl (.inl f)⟩=>.inl ⟨b,f.2⟩
  | .inl ⟨b,.inl (.inr u)⟩=>.inl ⟨b,⟨u.val,by have h:=u.isLt;omega⟩⟩
  | .inl ⟨b,.inr f⟩=>.inr (.inl ⟨b,(f.1,⟨f.2.val%2,Nat.mod_lt _ (by omega)⟩)⟩)
  | .inr b=>.inr (.inr b)

def rowLabel (τ : I→ FramedShape) (l : I→ℕ)
    (S : ∀b,Fin (τ b).squares ↪ Fin m) (A : ∀b,Fin (l b+1)→ Fin m) : Row τ l→ Fin m:=
  Sum.elim (fun q=>S q.1 q.2) (fun q=>A q.1 q.2)

def circleLabel (τ : I→ FramedShape) (l : I→ℕ)
    (C : ∀b,Fin ((τ b).interior+2)↪Fin d) (D : ∀b,Fin (l b)→ Fin d×Fin d)
    (x : VerticalDiagonalMixedRootWick.Assignment I d) : Circle τ l→ Fin d:=
  Sum.elim (fun c=>C c.1 c.2)
    (Sum.elim (fun c=>if c.2.2=0 then (D c.1 c.2.1).1 else (D c.1 c.2.1).2)
      (fun b=>(x b).2))

/-- Both numerical coordinates factor through the literal physical charts,
without requiring free path labels to be injective or anchored to a source. -/
theorem labels_factor (τ : I→ FramedShape) (l : I→ℕ)
    (S : ∀b,Fin (τ b).squares ↪ Fin m) (C : ∀b,Fin ((τ b).interior+2)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d)
    (x : VerticalDiagonalMixedRootWick.Assignment I d) (f : Factor τ l) :
    (rowLabel τ l S A (factorRow τ l f),circleLabel τ l C D x (factorCircle τ l f))=
      VerticalDiagonalMixedRootWick.coordinate (schurSourceProductCoordinate τ l S C A D)
        (fun b=>A b 0) x f := by
  cases f with
  | inr b=>rfl
  | inl f=>
    rcases f with ⟨b,f⟩
    cases f with
    | inl f=>cases f <;> rfl
    | inr f=>
      rcases f with ⟨e,u⟩
      fin_cases u <;> norm_num [rowLabel,circleLabel,factorRow,factorCircle,
        VerticalDiagonalMixedRootWick.coordinate,schurSourceProductCoordinate,
        schurSourceCoordinate,gramTraceCoordinate,VerticalRootPairGramWick.pathLabels]

def sourceSlot (τ : I→ FramedShape) (l : I→ℕ)
    (x : VerticalDiagonalMixedRootWick.Assignment I d) (b : I) (q : Fin (τ b).squares)
    (u : VerticalRootPairGramWick.SourceRowSlots (τ b) q) :
    GlobalSlots (VerticalDiagonalMixedRootWick.degree (schurSourceProductDegree τ l) x):=
  ⟨.inl ⟨b,.inl (.inl (q,u.1))⟩,u.2⟩

/-- Original Hermite colors and source-coordinate injectivity exclude a
mate inside its own physical old row, even across repeated free samples. -/
theorem source_slot_mate_row_ne (τ : I→ FramedShape) (l : I→ℕ)
    (S : ∀b,Fin (τ b).squares ↪ Fin m) (C : ∀b,Fin ((τ b).interior+2)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d)
    (x : VerticalDiagonalMixedRootWick.Assignment I d)
    (W : SchurSourceProductPairing τ l S C A D x)
    (b : I) (q : Fin (τ b).squares) (u : VerticalRootPairGramWick.SourceRowSlots (τ b) q) :
    factorRow τ l (W.val.val (sourceSlot τ l x b q u)).1≠.inl ⟨b,q⟩ := by
  intro hr
  have hc:=W.property (sourceSlot τ l x b q u)
  have hcolor:=W.val.property.2 (sourceSlot τ l x b q u)
  rcases hm : W.val.val (sourceSlot τ l x b q u) with ⟨f,z⟩
  rw [hm] at hr hc hcolor
  cases f with
  | inr b'=>cases hr
  | inl f=>
    rcases f with ⟨b',f⟩
    cases f with
    | inr g=>cases hr
    | inl f=>
      cases f with
      | inr v=>cases hr
      | inl f=>
        rcases f with ⟨q',c'⟩
        change (Sum.inl (⟨b',q'⟩ : VerticalRootPairGramWick.SourceRows τ) : Row τ l)=.inl ⟨b,q⟩ at hr
        have hrow : (⟨b',q'⟩ : VerticalRootPairGramWick.SourceRows τ)=⟨b,q⟩:=Sum.inl.inj hr
        have hb:=congrArg Sigma.fst hrow
        change b'=b at hb
        subst b'
        have hq:=congrArg (fun y : VerticalRootPairGramWick.SourceRows τ=>y.2.val) hrow
        have hq' : q'=q:=Fin.ext hq
        subst q'
        have hcoord:=congrArg Prod.snd hc
        change C b c'=C b u.1 at hcoord
        have he:= (C b).injective hcoord
        subst c'
        exact hcolor rfl

/-- A positive original source row has a second physical row carrying its
actual sample. The witness is computed from a genuine original mate. -/
theorem source_row_has_other_sample (τ : I→ FramedShape) (l : I→ℕ)
    (S : ∀b,Fin (τ b).squares ↪ Fin m) (C : ∀b,Fin ((τ b).interior+2)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d)
    (x : VerticalDiagonalMixedRootWick.Assignment I d)
    (W : SchurSourceProductPairing τ l S C A D x)
    (b : I) (q : Fin (τ b).squares)
    (hpos : 0<∑c : Fin ((τ b).interior+2),(τ b).edge q c) :
    ∃r : Row τ l,rowLabel τ l S A r=S b q ∧ r≠.inl ⟨b,q⟩ := by
  have hs : 0< Fintype.card (VerticalRootPairGramWick.SourceRowSlots (τ b) q):=by
    simpa only [VerticalRootPairGramWick.SourceRowSlots,Fintype.card_sigma,Fintype.card_fin] using hpos
  obtain ⟨u⟩:=Fintype.card_pos_iff.mp hs
  refine ⟨factorRow τ l (W.val.val (sourceSlot τ l x b q u)).1,?_,
    source_slot_mate_row_ne τ l S C A D x W b q u⟩
  exact (congrArg Prod.fst (labels_factor τ l S C A D x _)).trans
    (congrArg Prod.fst (W.property (sourceSlot τ l x b q u)))

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end
