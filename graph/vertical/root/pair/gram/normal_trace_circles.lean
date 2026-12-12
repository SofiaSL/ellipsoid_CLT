import graph.vertical.root.pair.sample_wick
import graph.offdiag.gram.trace.wick
import graph.core.physical_circle

/-!
# Normal trace circles

This module collects the following parts, each in its own section:

- `wick`: The actual marked source plus Gram-factor Wick model
- `rows`: Literal physical rows in the genuine source-plus-Gram walk
- `normal_geometry`: Actual normal incidence transport into source or Gram pieces
- `normal_trace_circles`: Normal source-circle partners avoid the actual trace boundary
-/

/-! ## `wick` -/

section

/-! # The actual marked source plus Gram-factor Wick model

The two outer first-Hermite factors are at the response output sample; the
higher-Hermite mark and all original source labels stay at S0. Added Gram
factors retain four distinct original factor colors, even on a sample loop.
This is the real enlarged domain needed for polynomial responses. No path
injectivity, minimum-pattern estimate, or response bound is postulated.
-/

open MeasureTheory ProbabilityTheory Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram

abbrev Factor (τ : FramedShape) (l : ℕ):=VerticalRootPairWick.Factor τ ⊕ GramTraceFactor l

def degree (τ : FramedShape) (k : Fin 3) (l : ℕ) : Factor τ l→ℕ:=
  Sum.elim (VerticalRootPairWick.degree τ k) (fun _=>1)

def movingExtraCoordinate {d m : ℕ} (τ : FramedShape)
    (S : Fin (τ.squares+1)↪Fin m) (C : Fin (τ.interior+4)↪Fin d)
    (a : Fin m) (i j : Fin d) : Fin 6→ Fin m×Fin d:=
  ![(a,i),(a,j),(S 0,C 0),(S 0,C 1),(S 0,C 2),(S 0,C 3)]

def movingRootCoordinate {d m : ℕ} (τ : FramedShape)
    (S : Fin (τ.squares+1)↪Fin m) (C : Fin (τ.interior+4)↪Fin d)
    (a : Fin m) (i j : Fin d) : VerticalRootPairWick.Factor τ→ Fin m×Fin d:=
  Sum.elim (fun x=>(Fin.Embedding.tail S x.1,
    Fin.Embedding.tail (Fin.Embedding.tail C) x.2)) (movingExtraCoordinate τ S C a i j)

def coordinate {d m l : ℕ} (τ : FramedShape)
    (S : Fin (τ.squares+1)↪Fin m) (C : Fin (τ.interior+4)↪Fin d)
    (a : Fin m) (i j : Fin d) (g : GramTraceRawLabels l d m) : Factor τ l→ Fin m×Fin d:=
  Sum.elim (movingRootCoordinate τ S C a i j) (gramTraceCoordinate g)

noncomputable def movingRootTerm {d m : ℕ} (τ : FramedShape) (k : Fin 3)
    (v : Fin m→ Fin d→ℝ) (S : Fin (τ.squares+1)↪Fin m)
    (C : Fin (τ.interior+4)↪Fin d) (a : Fin m) (i j : Fin d) : ℝ:=
  ∏f : VerticalRootPairWick.Factor τ,(sampleHermite d (VerticalRootPairWick.degree τ k f)).eval
    (v (movingRootCoordinate τ S C a i j f).1 (movingRootCoordinate τ S C a i j f).2)

noncomputable def termProduct {d m l : ℕ} (τ : FramedShape) (k : Fin 3)
    (v : Fin m→ Fin d→ℝ) (S : Fin (τ.squares+1)↪Fin m)
    (C : Fin (τ.interior+4)↪Fin d) (a : Fin m) (i j : Fin d)
    (g : GramTraceRawLabels l d m) : ℝ:=
  ∏f : Factor τ l,(sampleHermite d (degree τ k l f)).eval
    (v (coordinate τ S C a i j g f).1 (coordinate τ S C a i j g f).2)

private theorem movingRootTerm_factor {d m : ℕ} (τ : FramedShape) (k : Fin 3)
    (v : Fin m→ Fin d→ℝ) (S : Fin (τ.squares+1)↪Fin m)
    (C : Fin (τ.interior+4)↪Fin d) (a : Fin m) (i j : Fin d) :
    movingRootTerm τ k v S C a i j=
      τ.toShape.labelingWeight v (Fin.Embedding.tail S) (Fin.Embedding.tail (Fin.Embedding.tail C))*
      ∏u : Fin 6,(sampleHermite d (VerticalRootPairWick.extraDegree k u)).eval
        (v (movingExtraCoordinate τ S C a i j u).1 (movingExtraCoordinate τ S C a i j u).2) := by
  unfold movingRootTerm
  rw [Fintype.prod_sum_type,Fintype.prod_prod_type]
  rfl

theorem termProduct_factor {d m l : ℕ} (τ : FramedShape) (k : Fin 3)
    (v : Fin m→ Fin d→ℝ) (S : Fin (τ.squares+1)↪Fin m)
    (C : Fin (τ.interior+4)↪Fin d) (a : Fin m) (i j : Fin d)
    (g : GramTraceRawLabels l d m) :
    termProduct τ k v S C a i j g=movingRootTerm τ k v S C a i j*gramTraceMonomial v g := by
  unfold termProduct
  rw [Fintype.prod_sum_type]
  simp only [degree,coordinate,Sum.elim_inl,Sum.elim_inr,sampleHermite_one,Polynomial.eval_X]
  rfl

/-- The true source mark times the literal Gram monomial is exactly the
three-sector sum in the enlarged factor domain. -/
theorem marked_gram_product_eq_sectors {d m l : ℕ} (τ : FramedShape)
    (v : Fin m→ Fin d→ℝ) (S : Fin (τ.squares+1)↪Fin m)
    (C : Fin (τ.interior+4)↪Fin d) (a : Fin m) (i j : Fin d)
    (g : GramTraceRawLabels l d m) :
    v a i*v a j*VerticalRootPairWick.rootPairScalar τ v S C*gramTraceMonomial v g=
      ∑k : Fin 3,VerticalRootPairWick.coefficient d k*termProduct τ k v S C a i j g := by
  simp only [termProduct_factor,←mul_assoc,←Finset.sum_mul]
  congr 1
  simp only [movingRootTerm_factor]
  norm_num [VerticalRootPairWick.coefficient,VerticalRootPairWick.coefficientPower,
    VerticalRootPairWick.extraDegree,movingExtraCoordinate,Fin.sum_univ_succ,Fin.prod_univ_succ,
    PairLinearization.pairRemainder,VerticalRootPairWick.rootPairScalar,sampleHermite_zero,
    sampleHermite_one,div_eq_mul_inv]
  ring

theorem total_degree_with_coefficient (τ : FramedShape)
    (hrows : ∀q : Fin τ.squares,∑c : Fin (τ.interior+2),τ.edge q c=4) (k : Fin 3) (l : ℕ) :
    (∑f : Factor τ l,degree τ k l f)+2*VerticalRootPairWick.coefficientPower k=
      4*(τ.squares+2+l) := by
  rw [Fintype.sum_sum_type]
  change (∑f : VerticalRootPairWick.Factor τ,VerticalRootPairWick.degree τ k f)+
    (∑_ : GramTraceFactor l,(1 : ℕ))+2*VerticalRootPairWick.coefficientPower k=_
  have h:=VerticalRootPairWick.total_degree_with_coefficient τ hrows k
  simp only [GramTraceFactor,Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
    nsmul_eq_mul,mul_one,Nat.cast_id] at *
  omega

abbrev ProductFactor {B : Type*} (τ : B→ FramedShape) (l : B→ℕ):=Σb : B,Factor (τ b) (l b)

def productDegree {B : Type*} (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) : ProductFactor τ l→ℕ:=
  fun f=>degree (τ f.1) (k f.1) (l f.1) f.2

def productCoordinate {B : Type*} {d m : ℕ} (τ : B→ FramedShape) (l : B→ℕ)
    (S : ∀b,Fin ((τ b).squares+1)↪Fin m) (C : ∀b,Fin ((τ b).interior+4)↪Fin d)
    (a : B→ Fin m) (i j : B→ Fin d) (g : ∀b,GramTraceRawLabels (l b) d m) : ProductFactor τ l→ Fin m×Fin d:=
  fun f=>coordinate (τ f.1) (S f.1) (C f.1) (a f.1) (i f.1) (j f.1) (g f.1) f.2

/-- Actual original-color Wick count, including all source/Gram interactions. -/
theorem integral_product_termProduct_global {B : Type*} [Fintype B] {d m : ℕ}
    (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (S : ∀b,Fin ((τ b).squares+1)↪Fin m) (C : ∀b,Fin ((τ b).interior+4)↪Fin d)
    (a : B→ Fin m) (i j : B→ Fin d) (g : ∀b,GramTraceRawLabels (l b) d m) :
    (∫v : Fin m→ Fin d→ℝ,(∏b : B,termProduct (τ b) (k b) v (S b) (C b) (a b) (i b) (j b) (g b))
      ∂gaussianSample d m)=
      (Nat.card (GlobalNumericPairing (productDegree τ k l) (productCoordinate τ l S C a i j g)) : ℝ)*
        (d : ℝ)⁻¹^((∑f : ProductFactor τ l,productDegree τ k l f)/2) := by
  have hp (v : Fin m→ Fin d→ℝ) :
      (∏b : B,termProduct (τ b) (k b) v (S b) (C b) (a b) (i b) (j b) (g b))=
      ∏f : ProductFactor τ l,(sampleHermite d (productDegree τ k l f)).eval
        (v (productCoordinate τ l S C a i j g f).1 (productCoordinate τ l S C a i j g f).2) :=
    (Fintype.prod_sigma' (fun b (f : Factor (τ b) (l b))=>
      (sampleHermite d (degree (τ b) (k b) (l b) f)).eval
        (v (coordinate (τ b) (S b) (C b) (a b) (i b) (j b) (g b) f).1
          (coordinate (τ b) (S b) (C b) (a b) (i b) (j b) (g b) f).2))).symm
  simp_rw [hp]
  exact integral_numeric_hermite_product_global _ _

/-- The added Gram walk contributes exactly its true 4l Gaussian slots;
all three source-sector coefficients keep the same normalization. -/
theorem coefficient_product_integral_normalized {B : Type*} [Fintype B] {d m : ℕ}
    (τ : B→ FramedShape)
    (hrows : ∀b (q : Fin (τ b).squares),∑c : Fin ((τ b).interior+2),(τ b).edge q c=4)
    (k : B→ Fin 3) (l : B→ℕ)
    (S : ∀b,Fin ((τ b).squares+1)↪Fin m) (C : ∀b,Fin ((τ b).interior+4)↪Fin d)
    (a : B→ Fin m) (i j : B→ Fin d) (g : ∀b,GramTraceRawLabels (l b) d m) :
    (∏b : B,VerticalRootPairWick.coefficient d (k b))*
      (∫v : Fin m→ Fin d→ℝ,(∏b : B,termProduct (τ b) (k b) v (S b) (C b) (a b) (i b) (j b) (g b))
        ∂gaussianSample d m)=
      (Nat.card (GlobalNumericPairing (productDegree τ k l) (productCoordinate τ l S C a i j g)) : ℝ)*
        (d : ℝ)⁻¹^(2*(∑b : B,((τ b).squares+2+l b))) := by
  have ht : (∑f : ProductFactor τ l,productDegree τ k l f)+
      2*(∑b : B,VerticalRootPairWick.coefficientPower (k b))=
        4*(∑b : B,((τ b).squares+2+l b)) := by
    rw [Fintype.sum_sigma,Finset.mul_sum,←Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    exact total_degree_with_coefficient (τ b) (hrows b) (k b) (l b)
  have he : (∑f : ProductFactor τ l,productDegree τ k l f)/2+
      (∑b : B,VerticalRootPairWick.coefficientPower (k b))=
        2*(∑b : B,((τ b).squares+2+l b)) := by omega
  rw [integral_product_termProduct_global]
  simp_rw [VerticalRootPairWick.coefficient]
  rw [Finset.prod_pow_eq_pow_sum]
  calc
    _=(Nat.card (GlobalNumericPairing (productDegree τ k l) (productCoordinate τ l S C a i j g)) : ℝ)*
        (d : ℝ)⁻¹^((∑f : ProductFactor τ l,productDegree τ k l f)/2+
          (∑b : B,VerticalRootPairWick.coefficientPower (k b))) := by rw [pow_add];ring
    _=_:=by rw [he]

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `rows` -/

section

/-! # Literal physical rows in the genuine source-plus-Gram walk

Free walk samples may repeat arbitrarily. The last position is the actual
marked source root. A source-row mate cannot remain in that PHYSICAL row;
it may lie in a different position of the same responded copy. Thus no
false source-injectivity assertion is made about the free transfer walk.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram

variable {B : Type*} {d m : ℕ}

abbrev SourceRows (τ : B→ FramedShape):=Σb : B,Fin (τ b).squares
abbrev WalkRows (l : B→ℕ):=Σb : B,Fin (l b+1)
abbrev PhysicalRow (τ : B→ FramedShape) (l : B→ℕ):=SourceRows τ ⊕ WalkRows l

def pathLabels {l d m : ℕ} (A : Fin (l+1)→ Fin m) (D : Fin l→ Fin d×Fin d) :
    GramTraceRawLabels l d m:=((fun e=>(A e.castSucc,A e.succ)),D)

def walkOutput (l : B→ℕ) (A : ∀b,Fin (l b+1)→ Fin m) (b : B) : Fin m:=A b 0

def factorRow (τ : B→ FramedShape) (l : B→ℕ) (f : ProductFactor τ l) : PhysicalRow τ l:=
  match f with
  | ⟨b,Sum.inl (Sum.inl x)⟩=>Sum.inl ⟨b,x.1⟩
  | ⟨b,Sum.inl (Sum.inr u)⟩=>Sum.inr ⟨b,if u.val<2 then 0 else Fin.last (l b)⟩
  | ⟨b,Sum.inr x⟩=>Sum.inr ⟨b,if x.2.val<2 then x.1.castSucc else x.1.succ⟩

def rowLabel (τ : B→ FramedShape) (l : B→ℕ)
    (S : ∀b,Fin ((τ b).squares+1)↪Fin m) (A : ∀b,Fin (l b+1)→ Fin m) :
    PhysicalRow τ l→ Fin m:=
  Sum.elim (fun x=>(S x.1) x.2.succ) (fun x=>A x.1 x.2)

/-- All factor samples agree with the true physical position. The only
identification supplied is the literal last-walk-position/source-root join. -/
theorem rowLabel_factorRow (τ : B→ FramedShape) (l : B→ℕ)
    (S : ∀b,Fin ((τ b).squares+1)↪Fin m) (C : ∀b,Fin ((τ b).interior+4)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d) (i j : B→ Fin d)
    (hanchor : ∀b,A b (Fin.last (l b))=S b 0) (f : ProductFactor τ l) :
    rowLabel τ l S A (factorRow τ l f)=
      (productCoordinate τ l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b)) f).1 := by
  rcases f with ⟨b,f⟩
  cases f with
  | inl f=>
    cases f with
    | inl x=>rfl
    | inr u=>
      fin_cases u <;> simp [rowLabel,factorRow,productCoordinate,coordinate,movingRootCoordinate,
        movingExtraCoordinate,walkOutput,hanchor]
  | inr x=>
    rcases x with ⟨e,u⟩
    fin_cases u <;> rfl

abbrev SourceRowSlots (τ : FramedShape) (q : Fin τ.squares):=
  Σc : Fin (τ.interior+2),Fin (τ.edge q c)

def sourceSlot (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (b : B) (q : Fin (τ b).squares) (u : SourceRowSlots (τ b) q) :
    GlobalSlots (productDegree τ k l):=⟨⟨b,Sum.inl (Sum.inl (q,u.1))⟩,u.2⟩

/-- Every original source slot has a mate in another genuine physical row,
including when the mate is in the same transfer-walk copy. -/
theorem source_slot_mate_row_ne (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (S : ∀b,Fin ((τ b).squares+1)↪Fin m) (C : ∀b,Fin ((τ b).interior+4)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d) (i j : B→ Fin d)
    (W : GlobalNumericPairing (productDegree τ k l)
      (productCoordinate τ l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b))))
    (b : B) (q : Fin (τ b).squares) (u : SourceRowSlots (τ b) q) :
    factorRow τ l (W.val.val (sourceSlot τ k l b q u)).1≠Sum.inl ⟨b,q⟩ := by
  intro hr
  have hc:=W.property (sourceSlot τ k l b q u)
  have hcolor:=W.val.property.2 (sourceSlot τ k l b q u)
  rcases hm : W.val.val (sourceSlot τ k l b q u) with ⟨⟨b',f⟩,z⟩
  rw [hm] at hr hc hcolor
  cases f with
  | inr x=>
    change (Sum.inr (⟨b',if x.2.val<2 then x.1.castSucc else x.1.succ⟩ : WalkRows l) :
      PhysicalRow τ l)=Sum.inl ⟨b,q⟩ at hr
    cases hr
  | inl f=>
    cases f with
    | inr v=>
      change (Sum.inr (⟨b',if v.val<2 then 0 else Fin.last (l b')⟩ : WalkRows l) :
        PhysicalRow τ l)=Sum.inl ⟨b,q⟩ at hr
      cases hr
    | inl x=>
      rcases x with ⟨q',c'⟩
      change (Sum.inl (⟨b',q'⟩ : SourceRows τ) : PhysicalRow τ l)=Sum.inl ⟨b,q⟩ at hr
      have hrow : (⟨b',q'⟩ : SourceRows τ)=⟨b,q⟩:=Sum.inl.inj hr
      have hb:=congrArg Sigma.fst hrow
      change b'=b at hb
      subst b'
      have hq:=congrArg (fun x : SourceRows τ=>x.2.val) hrow
      have hq' : q'=q:=Fin.ext hq
      subst q'
      have hcoord:=congrArg Prod.snd hc
      change (C b) c'.succ.succ=(C b) u.1.succ.succ at hcoord
      have hv:=congrArg Fin.val ((C b).injective hcoord)
      change c'.val+1+1=u.1.val+1+1 at hv
      have hc' : c'=u.1:=Fin.ext (by omega)
      subst c'
      exact hcolor rfl

/-- Each positive old source row has a second actual sample occurrence in
the enlarged source/walk domain, with no walk-label injectivity premise. -/
theorem source_row_has_other_sample (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (S : ∀b,Fin ((τ b).squares+1)↪Fin m) (C : ∀b,Fin ((τ b).interior+4)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d) (i j : B→ Fin d)
    (hanchor : ∀b,A b (Fin.last (l b))=S b 0)
    (W : GlobalNumericPairing (productDegree τ k l)
      (productCoordinate τ l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b))))
    (b : B) (q : Fin (τ b).squares)
    (hpos : 0<∑c : Fin ((τ b).interior+2),(τ b).edge q c) :
    ∃x : PhysicalRow τ l,rowLabel τ l S A x=(S b) q.succ ∧ x≠Sum.inl ⟨b,q⟩ := by
  have hslots : 0< Fintype.card (SourceRowSlots (τ b) q) := by
    simpa only [SourceRowSlots,Fintype.card_sigma,Fintype.card_fin] using hpos
  obtain ⟨u⟩:=Fintype.card_pos_iff.mp hslots
  refine ⟨factorRow τ l (W.val.val (sourceSlot τ k l b q u)).1,?_,
    source_slot_mate_row_ne τ k l S C A D i j W b q u⟩
  exact (rowLabel_factorRow τ l S C A D i j hanchor _).trans
    (congrArg Prod.fst (W.property (sourceSlot τ k l b q u)))

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `normal_geometry` -/

section

/-! # Actual normal incidence transport into source or Gram pieces

Physical circles retain original source columns, the two external ports,
and each distinct Gram edge/coordinate port. Numerical labels may coincide;
normality is a property of their actual full fibers. Genuine Wick slots,
not a supplied decoder, force both paired physical endpoints and their copy.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram

variable {B : Type*} {d m : ℕ}

abbrev SourceCircles (τ : B→ FramedShape):=Σb : B,Fin ((τ b).interior+4)
abbrev OuterCircles (B : Type*):=B×Fin 2
abbrev GramCircles (l : B→ℕ):=Σb : B,Fin (l b)×Fin 2
abbrev PhysicalCircle (τ : B→ FramedShape) (l : B→ℕ):=
  SourceCircles τ ⊕ (OuterCircles B ⊕ GramCircles l)

def physicalRowCopy (τ : B→ FramedShape) (l : B→ℕ) : PhysicalRow τ l→ B:=
  Sum.elim Sigma.fst Sigma.fst

def physicalCircleCopy (τ : B→ FramedShape) (l : B→ℕ) : PhysicalCircle τ l→ B:=
  Sum.elim Sigma.fst (Sum.elim Prod.fst Sigma.fst)

def factorCircle (τ : B→ FramedShape) (l : B→ℕ) (f : ProductFactor τ l) : PhysicalCircle τ l:=
  match f with
  | ⟨b,Sum.inl (Sum.inl x)⟩=>Sum.inl ⟨b,x.2.succ.succ⟩
  | ⟨b,Sum.inl (Sum.inr u)⟩=>
    if hu : u.val<2 then Sum.inr (Sum.inl (b,⟨u.val,hu⟩))
    else Sum.inl ⟨b,⟨u.val-2,by have h:=u.isLt;omega⟩⟩
  | ⟨b,Sum.inr x⟩=>Sum.inr (Sum.inr ⟨b,x.1,⟨x.2.val%2,Nat.mod_lt _ (by omega)⟩⟩)

def circleLabel (τ : B→ FramedShape) (l : B→ℕ)
    (C : ∀b,Fin ((τ b).interior+4)↪Fin d) (D : ∀b,Fin (l b)→ Fin d×Fin d) (i j : B→ Fin d) :
    PhysicalCircle τ l→ Fin d:=
  Sum.elim (fun x=>(C x.1) x.2)
    (Sum.elim (fun x=>if x.2.val=0 then i x.1 else j x.1)
      (fun x=>if x.2.2.val=0 then (D x.1 x.2.1).1 else (D x.1 x.2.1).2))

theorem physicalRowCopy_factorRow (τ : B→ FramedShape) (l : B→ℕ) (f : ProductFactor τ l) :
    physicalRowCopy τ l (factorRow τ l f)=f.1 := by
  rcases f with ⟨b,f⟩
  cases f with
  | inr f=>rfl
  | inl f=>cases f <;> rfl

theorem physicalCircleCopy_factorCircle (τ : B→ FramedShape) (l : B→ℕ) (f : ProductFactor τ l) :
    physicalCircleCopy τ l (factorCircle τ l f)=f.1 := by
  rcases f with ⟨b,f⟩
  cases f with
  | inr f=>rfl
  | inl f=>
    cases f with
    | inl f=>rfl
    | inr u=>fin_cases u <;> rfl

/-- Original factor coordinates agree with the literal physical column,
including both separate first-Hermite ports on a Gram sample loop. -/
theorem circleLabel_factorCircle (τ : B→ FramedShape) (l : B→ℕ)
    (S : ∀b,Fin ((τ b).squares+1)↪Fin m) (C : ∀b,Fin ((τ b).interior+4)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d) (i j : B→ Fin d)
    (f : ProductFactor τ l) :
    circleLabel τ l C D i j (factorCircle τ l f)=
      (productCoordinate τ l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b)) f).2 := by
  rcases f with ⟨b,f⟩
  cases f with
  | inl f=>
    cases f with
    | inl f=>rfl
    | inr u=>fin_cases u <;> rfl
  | inr x=>
    rcases x with ⟨e,u⟩
    fin_cases u <;> norm_num [circleLabel,factorCircle,productCoordinate,coordinate,gramTraceCoordinate,pathLabels]

structure TwoPhysicalRowFiber (τ : B→ FramedShape) (l : B→ℕ)
    (S : ∀b,Fin ((τ b).squares+1)↪Fin m) (A : ∀b,Fin (l b+1)→ Fin m)
    (a b : PhysicalRow τ l) : Prop where
  sameLabel : rowLabel τ l S A a=rowLabel τ l S A b
  distinct : a≠b
  cover : ∀x : PhysicalRow τ l,rowLabel τ l S A x=rowLabel τ l S A a→ x=a ∨ x=b

structure TwoPhysicalCircleFiber (τ : B→ FramedShape) (l : B→ℕ)
    (C : ∀b,Fin ((τ b).interior+4)↪Fin d) (D : ∀b,Fin (l b)→ Fin d×Fin d) (i j : B→ Fin d)
    (a b : PhysicalCircle τ l) : Prop where
  sameLabel : circleLabel τ l C D i j a=circleLabel τ l C D i j b
  distinct : a≠b
  cover : ∀x : PhysicalCircle τ l,circleLabel τ l C D i j x=circleLabel τ l C D i j a→ x=a ∨ x=b

def sourcePhysicalCircle (τ : B→ FramedShape) (l : B→ℕ)
    (c : Σb : B,Fin ((τ b).interior+2)) : PhysicalCircle τ l:=Sum.inl ⟨c.1,c.2.succ.succ⟩

/-- An original source slot cannot mate to its own physical source circle.
This uses the original injective labels and forbidden same-factor pairing. -/
theorem source_slot_mate_circle_ne (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (S : ∀b,Fin ((τ b).squares+1)↪Fin m) (C : ∀b,Fin ((τ b).interior+4)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d) (i j : B→ Fin d)
    (W : GlobalNumericPairing (productDegree τ k l)
      (productCoordinate τ l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b))))
    (b : B) (q : Fin (τ b).squares) (u : SourceRowSlots (τ b) q) :
    factorCircle τ l (W.val.val (sourceSlot τ k l b q u)).1≠sourcePhysicalCircle τ l ⟨b,u.1⟩ := by
  intro hr
  have hb:=congrArg (physicalCircleCopy τ l) hr
  rw [physicalCircleCopy_factorCircle] at hb
  change (W.val.val (sourceSlot τ k l b q u)).1.1=b at hb
  have hc:=congrArg Prod.fst (W.property (sourceSlot τ k l b q u))
  have hn:=source_slot_mate_row_ne τ k l S C A D i j W b q u
  rcases hm : W.val.val (sourceSlot τ k l b q u) with ⟨⟨b',f⟩,z⟩
  rw [hm] at hb hr hc hn
  change b'=b at hb
  subst b'
  cases f with
  | inr x=>
    change (Sum.inr _ : PhysicalCircle τ l)=Sum.inl _ at hr
    cases hr
  | inl f=>
    cases f with
    | inl x=>
      change (S b) x.1.succ=(S b) q.succ at hc
      have hq:=(S b).injective hc
      have hq' : x.1=q := by
        apply Fin.ext
        have h:=congrArg Fin.val hq
        change x.1.val+1=q.val+1 at h
        omega
      apply hn
      change (Sum.inl (⟨b,x.1⟩ : SourceRows τ) : PhysicalRow τ l)=Sum.inl ⟨b,q⟩
      rw [hq']
    | inr v=>
      fin_cases v <;> simp [factorCircle,sourcePhysicalCircle] at hr
      all_goals
        change (S b) 0=(S b) q.succ at hc
        have hs:=(S b).injective hc
        have h:=congrArg Fin.val hs
        change 0=q.val+1 at h
        omega

/-- A two-row NUMERICAL fiber forces the actual target row; the receiver
may be a true free Gram position rather than another source row. -/
theorem source_row_mate_of_twoPhysicalFiber (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (S : ∀b,Fin ((τ b).squares+1)↪Fin m) (C : ∀b,Fin ((τ b).interior+4)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d) (i j : B→ Fin d)
    (hanchor : ∀b,A b (Fin.last (l b))=S b 0)
    (W : GlobalNumericPairing (productDegree τ k l)
      (productCoordinate τ l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b))))
    (a : SourceRows τ) (b : PhysicalRow τ l) (h : TwoPhysicalRowFiber τ l S A (Sum.inl a) b)
    (u : SourceRowSlots (τ a.1) a.2) :
    factorRow τ l (W.val.val (sourceSlot τ k l a.1 a.2 u)).1=b := by
  have hs : rowLabel τ l S A (factorRow τ l (W.val.val (sourceSlot τ k l a.1 a.2 u)).1)=
      rowLabel τ l S A (Sum.inl a) :=
    (rowLabel_factorRow τ l S C A D i j hanchor _).trans
      (congrArg Prod.fst (W.property (sourceSlot τ k l a.1 a.2 u)))
  rcases h.cover _ hs with he|he
  · exact False.elim (source_slot_mate_row_ne τ k l S C A D i j W a.1 a.2 u he)
  · exact he

/-- Both paired physical vertices of a genuine normal incidence lie in the
same actual receiver copy. This includes source-to-Gram transport. -/
theorem normal_source_incidence_partner_copy (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (S : ∀b,Fin ((τ b).squares+1)↪Fin m) (C : ∀b,Fin ((τ b).interior+4)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d) (i j : B→ Fin d)
    (hanchor : ∀b,A b (Fin.last (l b))=S b 0)
    (W : GlobalNumericPairing (productDegree τ k l)
      (productCoordinate τ l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b))))
    (b : B) (q : Fin (τ b).squares) (c : Fin ((τ b).interior+2))
    (r : PhysicalRow τ l) (t : PhysicalCircle τ l)
    (hr : TwoPhysicalRowFiber τ l S A (Sum.inl ⟨b,q⟩) r)
    (ht : TwoPhysicalCircleFiber τ l C D i j (sourcePhysicalCircle τ l ⟨b,c⟩) t)
    (hpos : 0<(τ b).edge q c) : physicalRowCopy τ l r=physicalCircleCopy τ l t := by
  let u : SourceRowSlots (τ b) q:=⟨c,⟨0,hpos⟩⟩
  have hrow:=source_row_mate_of_twoPhysicalFiber τ k l S C A D i j hanchor W ⟨b,q⟩ r hr u
  have hcircle : factorCircle τ l (W.val.val (sourceSlot τ k l b q u)).1=t := by
    have hc : circleLabel τ l C D i j (factorCircle τ l (W.val.val (sourceSlot τ k l b q u)).1)=
        circleLabel τ l C D i j (sourcePhysicalCircle τ l ⟨b,c⟩) :=
      (circleLabel_factorCircle τ l S C A D i j _).trans
        (congrArg Prod.snd (W.property (sourceSlot τ k l b q u)))
    rcases ht.cover _ hc with he|he
    · exact False.elim (source_slot_mate_circle_ne τ k l S C A D i j W b q u he)
    · exact he
  calc
    physicalRowCopy τ l r=physicalRowCopy τ l (factorRow τ l (W.val.val (sourceSlot τ k l b q u)).1):=
      congrArg (physicalRowCopy τ l) hrow.symm
    _=(W.val.val (sourceSlot τ k l b q u)).1.1:=physicalRowCopy_factorRow τ l _
    _=physicalCircleCopy τ l (factorCircle τ l (W.val.val (sourceSlot τ k l b q u)).1):=
      (physicalCircleCopy_factorCircle τ l _).symm
    _=physicalCircleCopy τ l t:=congrArg (physicalCircleCopy τ l) hcircle

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `normal_trace_circles` -/

section

/-! # Normal source-circle partners avoid the actual trace boundary

Every true cyclic matrix-trace coordinate has two distinct original outer
ports. A numerical class containing one source circle and an outer port
therefore has at least three physical representatives. It cannot be a normal
two-point source-circle fiber. Periodic traces require no extra premise.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite OriginalEstimatesProof

variable {K d : ℕ}

private def outerPortTag {τ : Fin K→ FramedShape} {l : Fin K→ℕ} :
    PhysicalCircle τ l→ℕ:=
  Sum.elim (fun _=>2) (Sum.elim (fun x=>x.2.val) (fun _=>3))

/-- Literal cyclic gluing, including periodic configurations, prevents an
outer singleton port from being the sole other source-circle representative. -/
theorem normal_source_circle_partner_not_outer (τ : Fin K→ FramedShape) (l : Fin K→ℕ)
    (C : ∀b,Fin ((τ b).interior+4)↪Fin d)
    (D : ∀b,Fin (l b)→ Fin d×Fin d) (i j : Fin K→ Fin d)
    (htrace : ∀b,j b=i (nextIndex b)) (c : SourceCircles τ) (t : PhysicalCircle τ l)
    (h : TwoPhysicalCircleFiber τ l C D i j (Sum.inl c) t) (b : Fin K) (u : Fin 2) :
    t≠Sum.inr (Sum.inl (b,u)) := by
  intro ht
  subst t
  fin_cases u
  · let E : Fin K≃Fin K:=Equiv.ofBijective nextIndex
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨traceNextIndex_injective,rfl⟩)
    let a:=E.symm b
    have ha : nextIndex a=b:=E.apply_symm_apply b
    have hc : circleLabel τ l C D i j (Sum.inr (Sum.inl (a,1)))=
        circleLabel τ l C D i j (Sum.inl c) := by
      change j a=(C c.1) c.2
      have hs:=h.sameLabel
      change (C c.1) c.2=i b at hs
      exact (htrace a).trans ((congrArg i ha).trans hs.symm)
    rcases h.cover _ hc with he|he
    · cases he
    · have hh:=congrArg outerPortTag he
      change (1 : ℕ)=0 at hh
      omega
  · have hc : circleLabel τ l C D i j (Sum.inr (Sum.inl (nextIndex b,0)))=
        circleLabel τ l C D i j (Sum.inl c) := by
      change i (nextIndex b)=(C c.1) c.2
      have hs:=h.sameLabel
      change (C c.1) c.2=j b at hs
      exact (htrace b).symm.trans hs.symm
    rcases h.cover _ hc with he|he
    · cases he
    · have hh:=congrArg outerPortTag he
      change (0 : ℕ)=1 at hh
      omega

/-- Normal actual receivers are source columns or distinct Gram edge ports. -/
theorem normal_source_circle_partner_kind (τ : Fin K→ FramedShape) (l : Fin K→ℕ)
    (C : ∀b,Fin ((τ b).interior+4)↪Fin d)
    (D : ∀b,Fin (l b)→ Fin d×Fin d) (i j : Fin K→ Fin d)
    (htrace : ∀b,j b=i (nextIndex b)) (c : SourceCircles τ) (t : PhysicalCircle τ l)
    (h : TwoPhysicalCircleFiber τ l C D i j (Sum.inl c) t) :
    (∃a : SourceCircles τ,t=Sum.inl a) ∨ (∃a : GramCircles l,t=Sum.inr (Sum.inr a)) := by
  cases t with
  | inl a=>exact Or.inl ⟨a,rfl⟩
  | inr a=>
    cases a with
    | inl a=>exact False.elim (normal_source_circle_partner_not_outer τ l C D i j htrace c _ h a.1 a.2 rfl)
    | inr a=>exact Or.inr ⟨a,rfl⟩

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
