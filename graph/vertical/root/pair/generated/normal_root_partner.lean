import graph.vertical.root.pair.normal.six_root_partner

/-! # The actual other-copy anchored-root partner of a fully normal ghost

The original source/circle and marked-root hypotheses discharge root
selfmate exclusion. Exact six-slot capacity then derives a genuine other
anchored root receiving every original root slot. Its literal copy is
unique; no supplied root matching or copy-propagation premise is used.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite HorizontalSpaceSupport OuterTransfer
variable {B : Type} [Fintype B]

 theorem generated_normal_ghost_root_partner
    {d m : ℕ} (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (S : ∀b,Fin ((τ b).squares+1)↪Fin m) (C : ∀b,Fin ((τ b).interior+4)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d) (i j : B→ Fin d)
    (W : GlobalNumericPairing (productDegree τ k l)
      (productCoordinate τ l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b))))
    (hshape : ∀b,ProperHorizontalShape (τ b))
    (hanchor : ∀b,A b (Fin.last (l b))=S b 0)
    (b : B) (hk : k b≠0) (hij : i b≠j b) (hD : ∀e,(D b e).1≠(D b e).2)
    (hR : ∀q : Fin (τ b).squares,
      (quotientPhysicalSupport (generatedRowSetoid τ k l W.val) (Quotient.mk _ (Sum.inl ⟨b,q⟩))).card=2)
    (hC : ∀c : Fin ((τ b).interior+2),
      (quotientPhysicalSupport (pretraceCircleSetoid τ k l W.val) (Quotient.mk _ (sourcePhysicalCircle τ l ⟨b,c⟩))).card=2)
    (hroot : Nat.card {r : PhysicalRow τ l //Quotient.mk (generatedRowSetoid τ k l W.val) r=
      ghostRootClass τ l k W.val b}=2)
    (huncut : ¬HasCircleRowCut τ l k W.val
      (Quotient.mk (pretraceCircleSetoid τ k l W.val) (activeMarkedPhysicalCircle τ l k b))) :
    ∃!g : B,g≠b ∧
      (Quotient.mk (generatedRowSetoid τ k l W.val) (Sum.inr ⟨g,Fin.last (l g)⟩)=ghostRootClass τ l k W.val b) ∧
      ∀z : GlobalSlots (productDegree τ k l),factorRow τ l z.1=Sum.inr ⟨b,Fin.last (l b)⟩→
        factorRow τ l (W.val.val z).1=Sum.inr ⟨g,Fin.last (l g)⟩ := by
  have hout:=generated_normal_ghost_root_no_internal_mate τ k l S C A D i j W hshape hanchor
    b hk hij hD hR hC hroot huncut
  obtain ⟨g,hgb,hgR,hall⟩:=normalRoot_partner_root_of_external_mates τ k l hshape W.val b hk hroot hout
  refine ⟨g,⟨hgb,hgR,hall⟩,?_⟩
  intro h hh
  let z:=NormalMarkedGram.markSlot τ k l b (activeMarkedPort k b) (activeMarkedFactor_degree_two τ l k b) 0
  have hz : factorRow τ l z.1=Sum.inr ⟨b,Fin.last (l b)⟩:=NormalMarkedGram.markSlot_row τ k l b _ _ 0
  have he : (Sum.inr ⟨h,Fin.last (l h)⟩ : PhysicalRow τ l)=Sum.inr ⟨g,Fin.last (l g)⟩:=
    (hh.2.2 z hz).symm.trans (hall z hz)
  exact congrArg (physicalRowCopy τ l) he

end EllipsoidFitting.Graph.VerticalRootPairGramWick
