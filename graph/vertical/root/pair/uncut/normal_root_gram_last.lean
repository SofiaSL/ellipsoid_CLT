import graph.vertical.root.pair.abnormal_ghost_row_charge

/-! # The genuine free endcap of an uncut normal marked root

Both literal endpoints of an uncut Gram circle share its generated row.
A two-row class containing an anchored root can therefore meet that circle
only on the SAME copy's LAST edge. An actual H₁ receiver of an uncut mark
is derived to be one of that edge's original endpoint slots; protected H₁
and one-port outer receivers are excluded by genuine row cuts.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite HorizontalSpaceSupport OuterTransfer
variable {B : Type} [Fintype B]

 theorem normalRoot_uncutGramCircle_last
    (τ : B→ FramedShape) (l : B→ℕ) (k : B→ Fin 3)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ k l)
    (b : B)
    (hcard : Nat.card {r : PhysicalRow τ l //Quotient.mk (generatedRowSetoid τ k l P) r=
      ghostRootClass τ l k P b}=2)
    (a : B) (e : Fin (l a)) (u : Fin 2)
    (huncut : ¬HasCircleRowCut τ l k P
      (Quotient.mk (pretraceCircleSetoid τ k l P) (Sum.inr (Sum.inr ⟨a,e,u⟩))))
    (z : GlobalSlots (productDegree τ k l))
    (hz : factorCircle τ l z.1=Sum.inr (Sum.inr ⟨a,e,u⟩))
    (hrow : Quotient.mk (generatedRowSetoid τ k l P) (factorRow τ l z.1)=ghostRootClass τ l k P b) :
    a=b ∧e.val+1=l a := by
  let R:=ghostRootClass τ l k P b
  let RF:={r : PhysicalRow τ l //Quotient.mk (generatedRowSetoid τ k l P) r=R}
  have heq:=uncutGramCircle_endpoint_row_eq τ l k hshape P a e u huncut
  have hl : Quotient.mk (generatedRowSetoid τ k l P) (Sum.inr ⟨a,e.castSucc⟩)=R:=by
    have hh:=uncutCircleClass_original_slot_row_eq τ l k hshape P _ huncut
      (freeOutgoingSlot τ k l a e u) z
      (congrArg (Quotient.mk (pretraceCircleSetoid τ k l P)) (freeOutgoingSlot_circle τ k l a e u))
      (congrArg (Quotient.mk (pretraceCircleSetoid τ k l P)) hz)
    have hh' : Quotient.mk (generatedRowSetoid τ k l P) (Sum.inr ⟨a,e.castSucc⟩)=
        Quotient.mk (generatedRowSetoid τ k l P) (factorRow τ l z.1):=by
      simpa only [freeOutgoingSlot_row] using hh
    exact hh'.trans hrow
  let v0 : RF:=⟨Sum.inr ⟨b,Fin.last (l b)⟩,rfl⟩
  let v1 : RF:=⟨Sum.inr ⟨a,e.castSucc⟩,hl⟩
  let v2 : RF:=⟨Sum.inr ⟨a,e.succ⟩,heq.symm.trans hl⟩
  have h10 : v1≠v0:=by
    intro h
    have hp : IsProtectedPhysicalRow τ l v1.val:=by
      rw [congrArg Subtype.val h]
      exact ⟨b,0,rfl⟩
    exact freeOutgoingRow_not_protected τ l a e hp
  have h21 : v2≠v1:=by
    intro h
    have hv:=congrArg (fun x : RF=>match x.val with | Sum.inl _=>0 | Sum.inr x=>x.2.val) h
    change e.val+1=e.val at hv
    omega
  obtain ⟨v,hv,hu⟩:=(Nat.card_eq_two_iff' v0).mp hcard
  have h20 : v2=v0:=by
    by_contra h
    exact h21 ((hu v2 h).trans (hu v1 h10).symm)
  have hh:=Sum.inr.inj (congrArg Subtype.val h20)
  have ha : a=b:=congrArg Sigma.fst hh
  have hv:=congrArg (fun x : WalkRows l=>x.2.val) hh
  change e.val+1=l b at hv
  exact ⟨ha,by simpa only [ha] using hv⟩

section Actual
variable {d m : ℕ}
  (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
  (S : ∀b,Fin ((τ b).squares+1)↪Fin m) (C : ∀b,Fin ((τ b).interior+4)↪Fin d)
  (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d) (i j : B→ Fin d)
  (W : GlobalNumericPairing (productDegree τ k l)
    (productCoordinate τ l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b))))
  (hshape : ∀b,ProperHorizontalShape (τ b))
  (hanchor : ∀b,A b (Fin.last (l b))=S b 0)
include hshape hanchor

 theorem uncut_normal_mark_h1_receiver_same_copy_last
    (b : B) (u : Fin 2)
    (hnormal : Nat.card {r : PhysicalRow τ l //Quotient.mk (generatedRowSetoid τ k l W.val) r=
      ghostRootClass τ l k W.val b}=2)
    (huncut : ¬HasCircleRowCut τ l k W.val
      (Quotient.mk (pretraceCircleSetoid τ k l W.val) (activeMarkedPhysicalCircle τ l k b)))
    (h1 : productDegree τ k l (W.val.val
      (NormalMarkedGram.markSlot τ k l b (activeMarkedPort k b) (activeMarkedFactor_degree_two τ l k b) u)).1=1) :
    ∃e : Fin (l b),∃v : Fin 2,e.val+1=l b ∧
      (W.val.val (NormalMarkedGram.markSlot τ k l b (activeMarkedPort k b)
        (activeMarkedFactor_degree_two τ l k b) u)=freeOutgoingSlot τ k l b e v ∨
       W.val.val (NormalMarkedGram.markSlot τ k l b (activeMarkedPort k b)
        (activeMarkedFactor_degree_two τ l k b) u)=gramEdgeRightSlot τ k l b e v) := by
  let z:=NormalMarkedGram.markSlot τ k l b (activeMarkedPort k b) (activeMarkedFactor_degree_two τ l k b) u
  let y:=W.val.val z
  have hz : factorCircle τ l z.1=activeMarkedPhysicalCircle τ l k b:=activeMarkedFactor_circle τ l k b
  have hc : Quotient.mk (pretraceCircleSetoid τ k l W.val) (factorCircle τ l y.1)=
      Quotient.mk (pretraceCircleSetoid τ k l W.val) (activeMarkedPhysicalCircle τ l k b):=
    (Quotient.sound (pretraceCircleSetoid_mate τ k l W.val z)).trans
      (congrArg (Quotient.mk (pretraceCircleSetoid τ k l W.val)) hz)
  have hr : Quotient.mk (generatedRowSetoid τ k l W.val) (factorRow τ l y.1)=
      ghostRootClass τ l k W.val b:=by
    have hh:=Quotient.sound (generatedRowSetoid_mate τ k l W.val z)
    simpa only [z,NormalMarkedGram.markSlot_row,ghostRootClass] using hh
  cases hy : factorCircle τ l y.1 with
  | inl c=>
    rcases c with ⟨a,c⟩
    have hcut:=protectedSourceH1_hasCircleRowCut τ k l S C A D i j W hshape hanchor y.1 h1 a c hy
    have he:=(congrArg (Quotient.mk (pretraceCircleSetoid τ k l W.val)) hy).symm.trans hc
    exact (huncut (he ▸hcut)).elim
  | inr c=>cases c with
    | inl c=>
      rcases c with ⟨a,v⟩
      have hcut:=outerCircle_hasCircleRowCut τ l k W.val a v
      have he:=(congrArg (Quotient.mk (pretraceCircleSetoid τ k l W.val)) hy).symm.trans hc
      exact (huncut (he ▸hcut)).elim
    | inr c=>
      rcases c with ⟨a,e,v⟩
      have he:=(congrArg (Quotient.mk (pretraceCircleSetoid τ k l W.val)) hy).symm.trans hc
      have hu : ¬HasCircleRowCut τ l k W.val
          (Quotient.mk (pretraceCircleSetoid τ k l W.val) (Sum.inr (Sum.inr ⟨a,e,v⟩))):=by
        intro h;exact huncut (he ▸h)
      obtain ⟨ha,helast⟩:=normalRoot_uncutGramCircle_last τ l k hshape W.val b hnormal a e v hu y hy hr
      subst a
      exact ⟨e,v,helast,gramPhysicalCircle_slots τ k l b e v y hy⟩
end Actual
end EllipsoidFitting.Graph.VerticalRootPairGramWick
