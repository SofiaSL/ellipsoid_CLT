import graph.vertical.root.pair.uncut.source_circles
import graph.vertical.root.pair.outer.circle_row_cut

/-!
# Protected row classes

This module collects the following parts, each in its own section:

- `gram_source_exclusion`: Uncut Gram circles cannot meet a normal original source row
- `protected_row_classes`: Uncut classes on entirely protected rows consist of genuine H₂ factors
-/

/-! ## `gram_source_exclusion` -/

section

/-! # Uncut Gram circles cannot meet a normal original source row

The two literal endpoint slots of a Gram circle have distinct free physical
rows. Uncut propagation identifies their generated rows. A generated class
of cardinality two containing an original old-source row cannot also contain
both endpoints. This is an original-slot exclusion, independent of numerical
normality or any preassigned receiver kind.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite HorizontalSpaceSupport OuterTransfer
variable {B : Type} [Fintype B]

 theorem uncutGramCircle_endpoint_row_eq (τ : B→ FramedShape) (l : B→ℕ) (k : B→ Fin 3)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ k l)
    (b : B) (e : Fin (l b)) (u : Fin 2)
    (huncut : ¬HasCircleRowCut τ l k P
      (Quotient.mk (pretraceCircleSetoid τ k l P) (Sum.inr (Sum.inr ⟨b,e,u⟩)))) :
    Quotient.mk (generatedRowSetoid τ k l P) (Sum.inr ⟨b,e.castSucc⟩)=
      Quotient.mk (generatedRowSetoid τ k l P) (Sum.inr ⟨b,e.succ⟩) := by
  have h:=uncutCircleClass_original_slot_row_eq τ l k hshape P _ huncut
    (freeOutgoingSlot τ k l b e u) (gramEdgeRightSlot τ k l b e u)
    (congrArg (Quotient.mk (pretraceCircleSetoid τ k l P)) (freeOutgoingSlot_circle τ k l b e u))
    (congrArg (Quotient.mk (pretraceCircleSetoid τ k l P)) (gramEdgeRightSlot_circle τ k l b e u))
  simpa only [freeOutgoingSlot_row,gramEdgeRightSlot_row] using h

 theorem normalOldSourceRow_not_uncutGramCircle (τ : B→ FramedShape) (l : B→ℕ) (k : B→ Fin 3)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ k l)
    (b : B) (q : Fin (τ b).squares)
    (hnormal : Nat.card {r : PhysicalRow τ l //Quotient.mk (generatedRowSetoid τ k l P) r=
      Quotient.mk (generatedRowSetoid τ k l P) (Sum.inl ⟨b,q⟩)}=2)
    (a : B) (e : Fin (l a)) (u : Fin 2)
    (huncut : ¬HasCircleRowCut τ l k P
      (Quotient.mk (pretraceCircleSetoid τ k l P) (Sum.inr (Sum.inr ⟨a,e,u⟩))))
    (z : GlobalSlots (productDegree τ k l))
    (hz : factorCircle τ l z.1=Sum.inr (Sum.inr ⟨a,e,u⟩))
    (hrow : Quotient.mk (generatedRowSetoid τ k l P) (factorRow τ l z.1)=
      Quotient.mk (generatedRowSetoid τ k l P) (Sum.inl ⟨b,q⟩)) : False := by
  let R:=Quotient.mk (generatedRowSetoid τ k l P) (Sum.inl ⟨b,q⟩)
  have heq:=uncutGramCircle_endpoint_row_eq τ l k hshape P a e u huncut
  have hleft : Quotient.mk (generatedRowSetoid τ k l P) (Sum.inr ⟨a,e.castSucc⟩)=R := by
    have hh:=uncutCircleClass_original_slot_row_eq τ l k hshape P _ huncut
      (freeOutgoingSlot τ k l a e u) z
      (congrArg (Quotient.mk (pretraceCircleSetoid τ k l P)) (freeOutgoingSlot_circle τ k l a e u))
      (congrArg (Quotient.mk (pretraceCircleSetoid τ k l P)) hz)
    have hh' : Quotient.mk (generatedRowSetoid τ k l P) (Sum.inr ⟨a,e.castSucc⟩)=
        Quotient.mk (generatedRowSetoid τ k l P) (factorRow τ l z.1):=by
      simpa only [freeOutgoingSlot_row] using hh
    exact hh'.trans hrow
  let F:={r : PhysicalRow τ l //Quotient.mk (generatedRowSetoid τ k l P) r=R}
  let v0 : F:=⟨Sum.inl ⟨b,q⟩,rfl⟩
  let v1 : F:=⟨Sum.inr ⟨a,e.castSucc⟩,hleft⟩
  let v2 : F:=⟨Sum.inr ⟨a,e.succ⟩,heq.symm.trans hleft⟩
  have h10 : v1≠v0:=by intro h;cases congrArg Subtype.val h
  have h20 : v2≠v0:=by intro h;cases congrArg Subtype.val h
  obtain ⟨v,hv,hu⟩:=(Nat.card_eq_two_iff' v0).mp hnormal
  have hh : v1=v2:=(hu v1 h10).trans (hu v2 h20).symm
  have hval:=congrArg (fun x : F=>match x.val with | Sum.inl _=>0 | Sum.inr a=>a.2.val) hh
  change e.val=e.val+1 at hval
  omega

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

 theorem normalOldSource_uncut_slot_receiver_degree_two
    (b : B) (q : Fin (τ b).squares) (z : GlobalSlots (productDegree τ k l))
    (hz : factorRow τ l z.1=Sum.inl ⟨b,q⟩)
    (hnormal : Nat.card {r : PhysicalRow τ l //Quotient.mk (generatedRowSetoid τ k l W.val) r=
      Quotient.mk (generatedRowSetoid τ k l W.val) (Sum.inl ⟨b,q⟩)}=2)
    (huncut : ¬HasCircleRowCut τ l k W.val
      (Quotient.mk (pretraceCircleSetoid τ k l W.val) (factorCircle τ l z.1))) :
    productDegree τ k l (W.val.val z).1=2 := by
  let y:=W.val.val z
  have hclass : Quotient.mk (pretraceCircleSetoid τ k l W.val) (factorCircle τ l y.1)=
      Quotient.mk (pretraceCircleSetoid τ k l W.val) (factorCircle τ l z.1):=
    Quotient.sound (pretraceCircleSetoid_mate τ k l W.val z)
  have hrow : Quotient.mk (generatedRowSetoid τ k l W.val) (factorRow τ l y.1)=
      Quotient.mk (generatedRowSetoid τ k l W.val) (Sum.inl ⟨b,q⟩):=
    (Quotient.sound (generatedRowSetoid_mate τ k l W.val z)).trans
      (congrArg (Quotient.mk (generatedRowSetoid τ k l W.val)) hz)
  have hdeg:=originalFactorDegree_le_two τ k l hshape y.1
  have hpos : 0< productDegree τ k l y.1:=lt_of_le_of_lt (Nat.zero_le _) y.2.isLt
  change productDegree τ k l y.1=2
  by_contra hn
  have h1 : productDegree τ k l y.1=1:=by omega
  cases hc : factorCircle τ l y.1 with
  | inl c=>
    rcases c with ⟨a,c⟩
    have hcut:=protectedSourceH1_hasCircleRowCut τ k l S C A D i j W hshape hanchor y.1 h1 a c hc
    have he := (congrArg (Quotient.mk (pretraceCircleSetoid τ k l W.val)) hc).symm.trans hclass
    exact huncut (he ▸ hcut)
  | inr c=>cases c with
    | inl c=>
      rcases c with ⟨a,u⟩
      have hcut:=outerCircle_hasCircleRowCut τ l k W.val a u
      have he := (congrArg (Quotient.mk (pretraceCircleSetoid τ k l W.val)) hc).symm.trans hclass
      exact huncut (he ▸ hcut)
    | inr c=>
      rcases c with ⟨a,e,u⟩
      have hh : ¬HasCircleRowCut τ l k W.val
          (Quotient.mk (pretraceCircleSetoid τ k l W.val) (Sum.inr (Sum.inr ⟨a,e,u⟩))):=by
        intro h
        have he := (congrArg (Quotient.mk (pretraceCircleSetoid τ k l W.val)) hc).symm.trans hclass
        exact huncut (he ▸ h)
      exact normalOldSourceRow_not_uncutGramCircle τ l k hshape W.val b q hnormal a e u hh y hc hrow
end Actual
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `protected_row_classes` -/

section

/-! # Uncut classes on entirely protected rows consist of genuine H₂ factors

Every source physical row and anchored root is protected. The outgoing
endpoint of a literal Gram edge is never protected. Thus true uncut
row-label propagation excludes free Gram circles from any class whose
actual generated-row support is entirely protected. Protected H₁ circles
and one-port outer circles are already true cuts, leaving actual H₂ factors.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite HorizontalSpaceSupport OuterTransfer
variable {B : Type} [Fintype B]

 def IsProtectedPhysicalRow (τ : B→ FramedShape) (l : B→ℕ) (r : PhysicalRow τ l) : Prop :=
  ∃b : B,∃a : Fin ((τ b).squares+1),protectedSourcePhysicalRow τ l b a=r

 omit [Fintype B] in
 theorem freeOutgoingRow_not_protected (τ : B→ FramedShape) (l : B→ℕ)
    (b : B) (e : Fin (l b)) : ¬IsProtectedPhysicalRow τ l (Sum.inr ⟨b,e.castSucc⟩) := by
  rintro ⟨c,a,ha⟩
  induction a using Fin.cases with
  | zero=>
    change (Sum.inr ⟨c,Fin.last (l c)⟩ : PhysicalRow τ l)=Sum.inr ⟨b,e.castSucc⟩ at ha
    have hh:=Sum.inr.inj ha
    have hc : c=b:=congrArg Sigma.fst hh
    subst c
    have hv:=congrArg (fun x : WalkRows l=>x.2.val) hh
    change l b=e.val at hv
    have he:=e.isLt
    omega
  | succ a=>
    change (Sum.inl ⟨c,a⟩ : PhysicalRow τ l)=Sum.inr ⟨b,e.castSucc⟩ at ha
    cases ha

 theorem uncutGramCircle_not_in_protected_row_class
    (τ : B→ FramedShape) (l : B→ℕ) (k : B→ Fin 3)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ k l)
    (R : Quotient (generatedRowSetoid τ k l P))
    (hprotected : ∀r,Quotient.mk (generatedRowSetoid τ k l P) r=R→ IsProtectedPhysicalRow τ l r)
    (b : B) (e : Fin (l b)) (u : Fin 2)
    (huncut : ¬HasCircleRowCut τ l k P
      (Quotient.mk (pretraceCircleSetoid τ k l P) (Sum.inr (Sum.inr ⟨b,e,u⟩))))
    (z : GlobalSlots (productDegree τ k l))
    (hz : factorCircle τ l z.1=Sum.inr (Sum.inr ⟨b,e,u⟩))
    (hrow : Quotient.mk (generatedRowSetoid τ k l P) (factorRow τ l z.1)=R) : False := by
  have hh:=uncutCircleClass_original_slot_row_eq τ l k hshape P _ huncut
    (freeOutgoingSlot τ k l b e u) z
    (congrArg (Quotient.mk (pretraceCircleSetoid τ k l P)) (freeOutgoingSlot_circle τ k l b e u))
    (congrArg (Quotient.mk (pretraceCircleSetoid τ k l P)) hz)
  have hh' : Quotient.mk (generatedRowSetoid τ k l P) (Sum.inr ⟨b,e.castSucc⟩)=R:=by
    simpa only [freeOutgoingSlot_row] using hh.trans hrow
  exact freeOutgoingRow_not_protected τ l b e (hprotected _ hh')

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

 theorem uncut_slot_degree_two_of_protected_row_class
    (R : Quotient (generatedRowSetoid τ k l W.val))
    (hprotected : ∀r,Quotient.mk (generatedRowSetoid τ k l W.val) r=R→ IsProtectedPhysicalRow τ l r)
    (z : GlobalSlots (productDegree τ k l))
    (hrow : Quotient.mk (generatedRowSetoid τ k l W.val) (factorRow τ l z.1)=R)
    (huncut : ¬HasCircleRowCut τ l k W.val
      (Quotient.mk (pretraceCircleSetoid τ k l W.val) (factorCircle τ l z.1))) :
    productDegree τ k l z.1=2 := by
  have hhi:=originalFactorDegree_le_two τ k l hshape z.1
  have hlo : 0< productDegree τ k l z.1:=lt_of_le_of_lt (Nat.zero_le _) z.2.isLt
  by_contra hn
  have h1 : productDegree τ k l z.1=1:=by omega
  cases hc : factorCircle τ l z.1 with
  | inl c=>
    rcases c with ⟨b,c⟩
    have hcut:=protectedSourceH1_hasCircleRowCut τ k l S C A D i j W hshape hanchor z.1 h1 b c hc
    exact huncut (by simpa only [hc] using hcut)
  | inr c=>cases c with
    | inl c=>
      rcases c with ⟨b,u⟩
      have hcut:=outerCircle_hasCircleRowCut τ l k W.val b u
      exact huncut (by simpa only [hc] using hcut)
    | inr c=>
      rcases c with ⟨b,e,u⟩
      have hh : ¬HasCircleRowCut τ l k W.val
          (Quotient.mk (pretraceCircleSetoid τ k l W.val) (Sum.inr (Sum.inr ⟨b,e,u⟩))):=by
        simpa only [hc] using huncut
      exact uncutGramCircle_not_in_protected_row_class τ l k hshape W.val R hprotected b e u hh z hc hrow
end Actual
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
