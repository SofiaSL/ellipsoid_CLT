import graph.vertical.root.pair.normal.source_receiver_type

/-! # The actual derived root partner prevents old-source/free switching

The original generated source injection separates every old row from its
own anchored root. The common actual receiver copy and the derived root
partner therefore exclude ALL anchored-root receivers of old-source
slots. Connected source-type transport then forces genuine old-source
receivers, with no supplied source-type or separator premise.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite HorizontalSpaceSupport OuterTransfer
variable {B : Type} [Fintype B]
section Actual
variable {d m : ℕ}
  (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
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
    (Quotient.mk (pretraceCircleSetoid τ k l W.val) (activeMarkedPhysicalCircle τ l k b)))
include hshape hanchor hk hij hD hR hC hroot huncut

 theorem generated_normal_source_mates_not_anchored_roots :
    ∀(q : Fin (τ b).squares)(u : SourceRowSlots (τ b) q)(t : B),
      factorRow τ l (W.val.val (sourceSlot τ k l b q u)).1≠Sum.inr ⟨t,Fin.last (l t)⟩ := by
  obtain ⟨g,⟨hgb,hgR,hgm⟩,_⟩:=generated_normal_ghost_root_partner
    τ k l S C A D i j W hshape hanchor b hk hij hD hR hC hroot huncut
  obtain ⟨h,hhb,hsm,hbm⟩:=generated_normal_source_boundary_root_mates_same_other_copy
    τ k l S C A D i j W hanchor b (hshape b) hR hC
  have hg : g=h:=by
    let z:=NormalMarkedGram.boundaryRootSlot τ k l b 0
    have hm:=hgm z (NormalMarkedGram.boundaryRootSlot_row τ k l b 0)
    have hc:=congrArg (physicalRowCopy τ l) hm
    rw [physicalRowCopy_factorRow] at hc
    exact hc.symm.trans (hbm 0)
  subst h
  intro q u t hm
  have ht : t=g:=by
    have hc:=congrArg (physicalRowCopy τ l) hm
    rw [physicalRowCopy_factorRow] at hc
    exact hc.symm.trans (hsm q u)
  subst t
  have hq : Quotient.mk (generatedRowSetoid τ k l W.val) (Sum.inr ⟨g,Fin.last (l g)⟩)=
      Quotient.mk (generatedRowSetoid τ k l W.val) (Sum.inl ⟨b,q⟩):=by
    have h:=Quotient.sound (generatedRowSetoid_mate τ k l W.val (sourceSlot τ k l b q u))
    rw [hm] at h
    exact h
  have he : generatedSourceRowClass τ k l W.val b q.succ=generatedSourceRowClass τ k l W.val b 0:=
    hq.symm.trans hgR
  have hf:=generatedSourceRowClass_injective τ k l S C A D i j W hanchor b he
  have hv:=congrArg Fin.val hf
  change q.val+1=0 at hv
  omega

 theorem generated_normal_source_receiver_rows_old :
    ∀(q : Fin (τ b).squares)(u : SourceRowSlots (τ b) q),
      ∃g : B,∃a : Fin (τ g).squares,
        factorRow τ l (W.val.val (sourceSlot τ k l b q u)).1=Sum.inl ⟨g,a⟩ := by
  let S':=generatedFiniteSourceRows τ k l S C A D i j W hanchor
  let C':=pretraceFiniteSourceCircles τ k l S C A D i j W
  let A':=generatedFiniteWalkRows τ k l W.val
  let D':=pretraceFiniteGramCircles τ k l W.val
  let i':=pretraceFiniteOuterLeft τ k l W.val
  let j':=pretraceFiniteOuterRight τ k l W.val
  let V:=pretraceFinitePairing τ k l S C A D i j W hanchor
  have ha : ∀a,A' a (Fin.last (l a))=S' a 0:=generatedFinite_anchor τ k l S C A D i j W hanchor
  have hr (q : Fin (τ b).squares) : Nat.card {r : PhysicalRow τ l //
      rowLabel τ l S' A' r=rowLabel τ l S' A' (Sum.inl ⟨b,q⟩)}=2:=
    (pretraceFinite_row_fiber_card τ k l S C A D i j W hanchor (Sum.inl ⟨b,q⟩)).trans (hR q)
  have hc (c : Fin ((τ b).interior+2)) : Nat.card {r : PhysicalCircle τ l //
      circleLabel τ l C' D' i' j' r=circleLabel τ l C' D' i' j' (sourcePhysicalCircle τ l ⟨b,c⟩)}=2:=
    (pretraceFinite_circle_fiber_card τ k l S C A D i j W (sourcePhysicalCircle τ l ⟨b,c⟩)).trans (hC c)
  have hn:=generated_normal_source_mates_not_anchored_roots τ k l S C A D i j W
    hshape hanchor b hk hij hD hR hC hroot huncut
  exact normal_source_receiver_rows_old τ k l S' C' A' D' i' j' V ha b (hshape b) hr hc hn
end Actual
end EllipsoidFitting.Graph.VerticalRootPairGramWick
