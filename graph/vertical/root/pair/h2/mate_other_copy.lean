import graph.vertical.root.pair.uncut.normal_mark_dichotomy

/-! # Actual H₂-to-H₂ mates cross original source copies

Every degree-two factor is on a protected original source circle and row.
Within one copy the genuine source row and circle embeddings distinguish
that factor, including the two distinct marked factors of sector zero.
Thus the actual Wick color prohibition excludes every same-copy H₂ mate.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite HorizontalSpaceSupport OuterTransfer
variable {B : Type} [Fintype B]
section Labels
variable {d m : ℕ}
  (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
  (S : ∀b,Fin ((τ b).squares+1)↪Fin m) (C : ∀b,Fin ((τ b).interior+4)↪Fin d)
  (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d) (i j : B→ Fin d)
  (hanchor : ∀b,A b (Fin.last (l b))=S b 0)
include hanchor

 theorem degree_two_factor_numeric_coordinate_injective_same_copy
    (f g : ProductFactor τ l) (hf : productDegree τ k l f=2) (hg : productDegree τ k l g=2)
    (hcopy : f.1=g.1)
    (hcoord : productCoordinate τ l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b)) f=
      productCoordinate τ l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b)) g) : f=g := by
  obtain ⟨⟨b,c⟩,hfc⟩:=degree_two_factor_has_source_circle τ k l f hf
  obtain ⟨⟨a,e⟩,hgc⟩:=degree_two_factor_has_source_circle τ k l g hg
  have hb : b=a:=by
    calc
      b=physicalCircleCopy τ l (factorCircle τ l f):=congrArg (physicalCircleCopy τ l) hfc.symm
      _=f.1:=physicalCircleCopy_factorCircle τ l f
      _=g.1:=hcopy
      _=physicalCircleCopy τ l (factorCircle τ l g):=(physicalCircleCopy_factorCircle τ l g).symm
      _=a:=congrArg (physicalCircleCopy τ l) hgc
  subst a
  obtain ⟨x,hx⟩:=exists_protectedSourceFactor_of_circle τ l f b c hfc
  obtain ⟨y,hy⟩:=exists_protectedSourceFactor_of_circle τ l g b e hgc
  have hfr : factorRow τ l f=protectedSourcePhysicalRow τ l b (protectedFactorRowIndex (τ b) x):=by
    rw [←hx]
    exact protectedSourceFactor_row τ l b x
  have hgr : factorRow τ l g=protectedSourcePhysicalRow τ l b (protectedFactorRowIndex (τ b) y):=by
    rw [←hy]
    exact protectedSourceFactor_row τ l b y
  have hs : rowLabel τ l S A (factorRow τ l f)=rowLabel τ l S A (factorRow τ l g):=
    (rowLabel_factorRow τ l S C A D i j hanchor f).trans
      ((congrArg Prod.fst hcoord).trans (rowLabel_factorRow τ l S C A D i j hanchor g).symm)
  rw [hfr,hgr,protectedSourcePhysicalRow_label τ l S A hanchor,
    protectedSourcePhysicalRow_label τ l S A hanchor] at hs
  have hxy:=(S b).injective hs
  have hrow : factorRow τ l f=factorRow τ l g:=
    hfr.trans ((congrArg (protectedSourcePhysicalRow τ l b) hxy).trans hgr.symm)
  exact degree_two_factor_row_coordinate_injective τ k l S C A D i j f g hf hg hrow
    (congrArg Prod.snd hcoord)

 theorem degree_two_original_mate_other_copy
    (W : GlobalNumericPairing (productDegree τ k l)
      (productCoordinate τ l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b))))
    (z : GlobalSlots (productDegree τ k l)) (hf : productDegree τ k l z.1=2)
    (hg : productDegree τ k l (W.val.val z).1=2) : (W.val.val z).1.1≠z.1.1 := by
  intro hcopy
  have hsame:=degree_two_factor_numeric_coordinate_injective_same_copy τ k l S C A D i j hanchor
    (W.val.val z).1 z.1 hg hf hcopy (W.property z)
  exact W.val.property.2 z hsame
end Labels

 theorem normal_uncut_active_mark_other_copy_or_boundary
    {d m : ℕ} (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (S : ∀b,Fin ((τ b).squares+1)↪Fin m) (C : ∀b,Fin ((τ b).interior+4)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d) (i j : B→ Fin d)
    (W : GlobalNumericPairing (productDegree τ k l)
      (productCoordinate τ l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b))))
    (hshape : ∀b,ProperHorizontalShape (τ b))
    (hanchor : ∀b,A b (Fin.last (l b))=S b 0) (b : B)
    (hnormal : Nat.card {r : PhysicalRow τ l //Quotient.mk (generatedRowSetoid τ k l W.val) r=
      ghostRootClass τ l k W.val b}=2)
    (huncut : ¬HasCircleRowCut τ l k W.val
      (Quotient.mk (pretraceCircleSetoid τ k l W.val) (activeMarkedPhysicalCircle τ l k b))) :
    (∃g : ProductFactor τ l,productDegree τ k l g=2 ∧g.1≠b ∧
      ∀u : Fin 2,(W.val.val (NormalMarkedGram.markSlot τ k l b (activeMarkedPort k b)
        (activeMarkedFactor_degree_two τ l k b) u)).1=g) ∨
    (∃v : Fin 2,3≤(quotientPhysicalSupport (pretraceCircleSetoid τ k l W.val)
      (Quotient.mk _ (NormalMarkedGram.boundaryCircle τ l b v))).card) := by
  rcases normal_uncut_active_mark_aligned_or_boundary τ k l S C A D i j W hshape hanchor b hnormal huncut with
    ⟨g,hg,hne,hall⟩|hbound
  · left
    let z:=NormalMarkedGram.markSlot τ k l b (activeMarkedPort k b) (activeMarkedFactor_degree_two τ l k b) 0
    have hmate : productDegree τ k l (W.val.val z).1=2:=by rw [hall 0];exact hg
    have hcopy:=degree_two_original_mate_other_copy τ k l S C A D i j hanchor W z
      (activeMarkedFactor_degree_two τ l k b) hmate
    rw [hall 0] at hcopy
    exact ⟨g,hg,hcopy,hall⟩
  · exact Or.inr hbound

end EllipsoidFitting.Graph.VerticalRootPairGramWick
