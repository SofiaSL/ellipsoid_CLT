import graph.vertical.root.pair.generated.label_equiv
import graph.vertical.root.pair.gram.row_deficit

/-!
# Trace mass

This module collects the following parts, each in its own section:

- `row_budget`: The actual generated sample-row budget
- `trace_mass`: Genuine mixed source trace counts grouped at the generated minimum
-/

/-! ## `row_budget` -/

section

/-! # The actual generated sample-row budget

The row loss holds on the mate-generated minimum itself. Its proof applies
the real source/root survival argument at the canonical generated labels;
all generated labels are used. Free walk labels remain unrestricted.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite
variable {B : Type*} [Fintype B] {d m : ℕ}

 theorem generatedFiniteRowLabel_surjective (τ : B→ FramedShape) (k : B→ Fin 3)
    (l : B→ℕ) (P : RawPairing τ k l) :
    Function.Surjective (generatedFiniteRowLabel τ k l P):=by
  intro y
  obtain ⟨q,hq⟩:=(generatedQuotientFin (generatedRowSetoid τ k l P)).surjective y
  obtain ⟨x,hx⟩:=Quotient.exists_rep q
  refine ⟨x,?_⟩
  exact (congrArg (generatedQuotientFin _) hx).trans hq

section Actual
variable (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
  (S : ∀b,Fin ((τ b).squares+1)↪Fin m) (C : ∀b,Fin ((τ b).interior+4)↪Fin d)
  (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d) (i j : B→ Fin d)
  (W : GlobalNumericPairing (productDegree τ k l)
    (productCoordinate τ l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b))))
  (hanchor : ∀b,A b (Fin.last (l b))=S b 0) (next : B→ B) (htrace : ∀b,j b=i (next b))

 theorem generatedFinite_usedAugmentedSamples :
    usedAugmentedSamples τ l
      (generatedFiniteSourceRows τ k l S C A D i j W hanchor)
      (generatedFiniteWalkRows τ k l W.val)=Finset.univ:=by
  classical
  apply Finset.eq_univ_of_forall
  intro y
  apply (mem_usedAugmentedSamples_iff τ l _ _
    (generatedFinite_anchor τ k l S C A D i j W hanchor) y).mpr
  obtain ⟨x,hx⟩:=generatedFiniteRowLabel_surjective τ k l W.val y
  refine ⟨x,?_⟩
  exact (generatedFinite_rowLabel τ k l S C A D i j W hanchor x).trans hx

include hanchor next htrace in
 theorem generatedRowCount_weighted_budget
    (hrows : ∀b (q : Fin (τ b).squares),0<∑c : Fin ((τ b).interior+2),(τ b).edge q c)
    (hij : ∀b,i b≠j b) (hD : ∀b e,(D b e).1≠(D b e).2) :
    2*generatedRowCount τ k l W.val≤
      (∑b : B,(τ b).squares)+Fintype.card B+2*(∑b : B,l b):=by
  have hb:=twice_usedAugmentedSamples_le τ k l
    (generatedFiniteSourceRows τ k l S C A D i j W hanchor)
    (generatedFiniteSourceCircles τ k l S C A D i j W next htrace)
    (generatedFiniteWalkRows τ k l W.val) (generatedFiniteGramCircles τ k l next W.val)
    (generatedFiniteOuterLeft τ k l next W.val) (generatedFiniteOuterRight τ k l next W.val)
    (generatedFinite_anchor τ k l S C A D i j W hanchor)
    (generatedFinitePairing τ k l S C A D i j W hanchor next htrace)
    hrows
    (fun b=>generatedFiniteOuter_distinct τ k l S C A D i j W next htrace b (hij b))
    (fun b e=>generatedFiniteGramCircles_distinct τ k l S C A D i j W next htrace b e (hD b e))
  rw [generatedFinite_usedAugmentedSamples τ k l S C A D i j W hanchor,
    Finset.card_univ,Fintype.card_fin] at hb
  exact hb

include hanchor next htrace in
 theorem generatedRowCount_formal_root_loss
    (hrows : ∀b (q : Fin (τ b).squares),0<∑c : Fin ((τ b).interior+2),(τ b).edge q c)
    (hij : ∀b,i b≠j b) (hD : ∀b e,(D b e).1≠(D b e).2) :
    2*generatedRowCount τ k l W.val+Fintype.card B≤
      ∑b : B,((τ b).squares+2+2*l b):=by
  have hb:=generatedRowCount_weighted_budget τ k l S C A D i j W hanchor next htrace hrows hij hD
  have hs : (∑b : B,((τ b).squares+2+2*l b))=
      (∑b : B,(τ b).squares)+2*Fintype.card B+2*(∑b : B,l b):=by
    simp only [Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,
      Nat.cast_id,Finset.card_univ]
    omega
  omega
end Actual
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `trace_mass` -/

section

/-! # Genuine mixed source trace counts grouped at the generated minimum

The trace, source anchor and unequal coordinate ports constrain the actual
numeric labels. Every original-color Wick witness is then regrouped by its
unchanged raw matching. Numerical coincidences across free classes remain
allowed. The Gaussian formula is exact and supplies no moment bound.
-/

open MeasureTheory ProbabilityTheory Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite
variable {B : Type*} [Fintype B]

abbrev MixedTraceRawLabels (τ : B → FramedShape) (l : B → ℕ) (d m : ℕ) :=
  (∀ b, Fin ((τ b).squares+1) ↪ Fin m) ×
  (∀ b, Fin ((τ b).interior+4) ↪ Fin d) ×
  (∀ b, Fin (l b+1) → Fin m) × (∀ b, Fin (l b) → Fin d × Fin d) ×
  (B → Fin d) × (B → Fin d)

def MixedTraceValid {τ : B → FramedShape} {l : B → ℕ} {d m : ℕ} (next : B → B)
    (x : MixedTraceRawLabels τ l d m) : Prop :=
  (∀ b, x.2.2.1 b (Fin.last (l b))=x.1 b 0) ∧
  (∀ b, x.2.2.2.2.2 b=x.2.2.2.2.1 (next b)) ∧
  (∀ b, x.2.2.2.2.1 b≠x.2.2.2.2.2 b) ∧
  (∀ b e, (x.2.2.2.1 b e).1≠(x.2.2.2.1 b e).2)

abbrev MixedTraceLabels (τ : B → FramedShape) (l : B → ℕ) (next : B → B) (d m : ℕ) :=
  {x : MixedTraceRawLabels τ l d m // MixedTraceValid next x}

noncomputable instance mixedTraceLabelsFintype (τ : B → FramedShape) (l : B → ℕ)
    (next : B → B) (d m : ℕ) : Fintype (MixedTraceLabels τ l next d m) := Fintype.ofFinite _

abbrev MixedTracePairing {τ : B → FramedShape} {l : B → ℕ} {next : B → B} {d m : ℕ}
    (k : B → Fin 3) (x : MixedTraceLabels τ l next d m) :=
  GlobalNumericPairing (productDegree τ k l)
    (productCoordinate τ l x.val.1 x.val.2.1 (walkOutput l x.val.2.2.1)
      x.val.2.2.2.2.1 x.val.2.2.2.2.2
      (fun b => pathLabels (x.val.2.2.1 b) (x.val.2.2.2.1 b)))

abbrev MixedTraceWickConfiguration (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (next : B → B) (d m : ℕ) := Σ x : MixedTraceLabels τ l next d m, MixedTracePairing k x

noncomputable local instance mixedRawPairingFintype (τ : B → FramedShape)
    (k : B → Fin 3) (l : B → ℕ) : Fintype (RawPairing τ k l) := Fintype.ofFinite _

noncomputable def mixedTraceSameRawEquiv (τ : B → FramedShape) (k : B → Fin 3)
    (l : B → ℕ) (next : B → B) (d m : ℕ) :
    MixedTraceWickConfiguration τ k l next d m ≃
      Σ P : RawPairing τ k l, SameRawNumericLabels τ k l next P d m where
  toFun x := ⟨x.2.val,{
    sourceRows := x.1.val.1
    sourceCircles := x.1.val.2.1
    walkRows := x.1.val.2.2.1
    gramCircles := x.1.val.2.2.2.1
    outerLeft := x.1.val.2.2.2.2.1
    outerRight := x.1.val.2.2.2.2.2
    anchor := x.1.property.1
    trace := x.1.property.2.1
    outer_distinct := x.1.property.2.2.1
    gram_distinct := x.1.property.2.2.2
    preserving := x.2.property }⟩
  invFun x := ⟨⟨(x.2.sourceRows,x.2.sourceCircles,x.2.walkRows,x.2.gramCircles,
    x.2.outerLeft,x.2.outerRight),x.2.anchor,x.2.trace,x.2.outer_distinct,x.2.gram_distinct⟩,
    x.2.pairing⟩
  left_inv := by
    rintro ⟨⟨⟨S,C,A,D,i,j⟩,hx⟩,W⟩
    rfl
  right_inv := by
    rintro ⟨P,X⟩
    cases X
    rfl

noncomputable def mixedTraceGeneratedEquiv (τ : B → FramedShape) (k : B → Fin 3)
    (l : B → ℕ) (next : B → B) (d m : ℕ) :
    MixedTraceWickConfiguration τ k l next d m ≃
      Σ P : RawPairing τ k l, GeneratedClassLabels τ k l next P d m :=
  (mixedTraceSameRawEquiv τ k l next d m).trans
    (Equiv.sigmaCongrRight (fun _ => sameRawGeneratedLabelEquiv))

 theorem mixedTraceWickConfiguration_card (τ : B → FramedShape) (k : B → Fin 3)
    (l : B → ℕ) (next : B → B) (d m : ℕ) :
    Nat.card (MixedTraceWickConfiguration τ k l next d m)=
      ∑ P : RawPairing τ k l, Nat.card (GeneratedClassLabels τ k l next P d m) := by
  rw [Nat.card_congr (mixedTraceGeneratedEquiv τ k l next d m),Nat.card_sigma]

noncomputable def mixedTraceSectorProduct {τ : B → FramedShape} {l : B → ℕ}
    {next : B → B} {d m : ℕ} (k : B → Fin 3) (x : MixedTraceLabels τ l next d m)
    (v : Fin m → Fin d → ℝ) : ℝ :=
  (∏ b, VerticalRootPairWick.coefficient d (k b)) *
    ∏ b, termProduct (τ b) (k b) v (x.val.1 b) (x.val.2.1 b)
      (x.val.2.2.1 b 0) (x.val.2.2.2.2.1 b) (x.val.2.2.2.2.2 b)
      (pathLabels (x.val.2.2.1 b) (x.val.2.2.2.1 b))

private theorem mixedTermProduct_isPolyFn {d m n : ℕ} (τ : FramedShape) (k : Fin 3)
    (S : Fin (τ.squares+1) ↪ Fin m) (C : Fin (τ.interior+4) ↪ Fin d)
    (a : Fin m) (i j : Fin d) (g : CompressedLiftGram.GramTraceRawLabels n d m) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => termProduct τ k v S C a i j g) := by
  unfold termProduct
  apply IsPolyFn.prod
  intro f _
  simp_rw [Polynomial.eval_eq_sum_range]
  apply IsPolyFn.sum
  intro n _
  exact ((IsPolyFn.coord (coordinate τ S C a i j g f).1
    (coordinate τ S C a i j g f).2).pow n).smul _

 theorem mixedTraceSectorProduct_isPolyFn {τ : B → FramedShape} {l : B → ℕ}
    {next : B → B} {d m : ℕ} (k : B → Fin 3) (x : MixedTraceLabels τ l next d m) :
    IsPolyFn (mixedTraceSectorProduct k x) :=
  (IsPolyFn.prod Finset.univ (fun _b _ => mixedTermProduct_isPolyFn _ _ _ _ _ _ _ _)).smul _

 theorem integral_mixedTraceSectorProduct {τ : B → FramedShape} {l : B → ℕ}
    {next : B → B} {d m : ℕ} (k : B → Fin 3) (x : MixedTraceLabels τ l next d m)
    (hrows : ∀ b (q : Fin (τ b).squares), ∑ c : Fin ((τ b).interior+2), (τ b).edge q c=4) :
    (∫ v : Fin m → Fin d → ℝ, mixedTraceSectorProduct k x v ∂gaussianSample d m)=
      (Nat.card (MixedTracePairing k x) : ℝ) *
        (d : ℝ)⁻¹^(2*(∑ b, ((τ b).squares+2+l b))) := by
  unfold mixedTraceSectorProduct
  rw [integral_const_mul]
  exact coefficient_product_integral_normalized τ hrows k l x.val.1 x.val.2.1
    (walkOutput l x.val.2.2.1) x.val.2.2.2.2.1 x.val.2.2.2.2.2
    (fun b => pathLabels (x.val.2.2.1 b) (x.val.2.2.2.1 b))

/-- Exact generated-class mass of the original mixed source-and-Gram word.
The finite sum retains every original source and every genuine free label. -/
 theorem integral_mixedTraceSectorSum_eq_generated_classes
    (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) (next : B → B) (d m : ℕ)
    (hrows : ∀ b (q : Fin (τ b).squares), ∑ c : Fin ((τ b).interior+2), (τ b).edge q c=4) :
    (∫ v : Fin m → Fin d → ℝ,
      (∑ x : MixedTraceLabels τ l next d m, mixedTraceSectorProduct k x v) ∂gaussianSample d m)=
      (∑ P : RawPairing τ k l, (Nat.card (GeneratedClassLabels τ k l next P d m) : ℝ)) *
        (d : ℝ)⁻¹^(2*(∑ b, ((τ b).squares+2+l b))) := by
  rw [integral_finsetSum]
  · simp_rw [integral_mixedTraceSectorProduct k _ hrows]
    rw [←Finset.sum_mul]
    congr 1
    have hc := mixedTraceWickConfiguration_card τ k l next d m
    have hn : Nat.card (MixedTraceWickConfiguration τ k l next d m)=
        ∑ x : MixedTraceLabels τ l next d m, Nat.card (MixedTracePairing k x) := Nat.card_sigma
    rw [hn] at hc
    exact_mod_cast hc
  · intro x _
    exact (mixedTraceSectorProduct_isPolyFn k x).integrable

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
