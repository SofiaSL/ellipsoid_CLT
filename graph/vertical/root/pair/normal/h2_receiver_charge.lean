import graph.vertical.root.pair.h2.cut_circle_charge
import graph.vertical.root.pair.normal.h2_factor_alignment
import graph.vertical.root.pair.pretrace.ghost_budget

/-! # A real H₁ receiver of a normal old-source H₂ row pays circle excess

The receiver is counted in its actual generated row class. Its physical
circle has exactly one selected Gaussian slot: the other possible old
source row is excluded by original source-circle injection, and a second
slot at the receiver row is excluded by its actual H₁ degree. True cut
parity pays all H₂ circles of this class by continuation, without a union
bound or a supplied circle-normality premise.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite HorizontalSpaceSupport OuterTransfer
variable {B : Type} [Fintype B] {d m : ℕ}

 omit [Fintype B] in
 theorem sourceSlot_covers_physical_row (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (b : B) (q : Fin (τ b).squares) (w : GlobalSlots (productDegree τ k l))
    (hw : factorRow τ l w.1=Sum.inl ⟨b,q⟩) :
    ∃u : SourceRowSlots (τ b) q,sourceSlot τ k l b q u=w := by
  rcases w with ⟨⟨g,f⟩,v⟩
  cases f with
  | inr f=>cases hw
  | inl f=>
    cases f with
    | inr f=>fin_cases f <;> cases hw
    | inl f=>
      rcases f with ⟨r,c⟩
      have hh:=Sum.inl.inj hw
      have hg : g=b:=congrArg Sigma.fst hh
      subst g
      have hq : r=q:=Fin.ext (congrArg (fun x : SourceRows τ=>x.2.val) hh)
      subst r
      exact ⟨⟨c,v⟩,rfl⟩

section Actual
variable (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
  (S : ∀b,Fin ((τ b).squares+1)↪Fin m) (C : ∀b,Fin ((τ b).interior+4)↪Fin d)
  (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d) (i j : B→ Fin d)
  (W : GlobalNumericPairing (productDegree τ k l)
    (productCoordinate τ l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b))))
  (hshape : ∀b,ProperHorizontalShape (τ b))
  (b : B) (q : Fin (τ b).squares) (c : Fin ((τ b).interior+2)) (h2 : (τ b).edge q c=2)
include hshape

 theorem normal_source_h2_h1_receiver_has_rowCut
    (hnormal : Nat.card {r : PhysicalRow τ l //Quotient.mk (generatedRowSetoid τ k l W.val) r=
      Quotient.mk (generatedRowSetoid τ k l W.val) (Sum.inl ⟨b,q⟩)}=2)
    (h1 : productDegree τ k l (W.val.val (sourceSlot τ k l b q ⟨c,⟨0,by omega⟩⟩)).1=1) :
    (circleRowCutBoundary τ l k W.val
      (Quotient.mk (generatedRowSetoid τ k l W.val) (Sum.inl ⟨b,q⟩))
      (Quotient.mk (pretraceCircleSetoid τ k l W.val) (sourcePhysicalCircle τ l ⟨b,c⟩))).Nonempty := by
  let u0 : SourceRowSlots (τ b) q:=⟨c,⟨0,by omega⟩⟩
  let z:=sourceSlot τ k l b q u0
  let y:=W.val.val z
  let r:=factorRow τ l y.1
  let t:=factorCircle τ l y.1
  let R:=Quotient.mk (generatedRowSetoid τ k l W.val) (Sum.inl ⟨b,q⟩)
  let K:=Quotient.mk (pretraceCircleSetoid τ k l W.val) (sourcePhysicalCircle τ l ⟨b,c⟩)
  have hyR : Quotient.mk (generatedRowSetoid τ k l W.val) r=R:=
    Quotient.sound (generatedRowSetoid_mate τ k l W.val z)
  have hyK : Quotient.mk (pretraceCircleSetoid τ k l W.val) t=K:=
    Quotient.sound (pretraceCircleSetoid_mate τ k l W.val z)
  have hrne : r≠Sum.inl ⟨b,q⟩:=source_slot_mate_row_ne τ k l S C A D i j W b q u0
  let V:={a : PhysicalRow τ l //Quotient.mk (generatedRowSetoid τ k l W.val) a=R}
  let a0 : V:=⟨Sum.inl ⟨b,q⟩,rfl⟩
  let a1 : V:=⟨r,hyR⟩
  have h10 : a1≠a0:=by intro he;exact hrne (congrArg Subtype.val he)
  obtain ⟨v,hv,hunique⟩:=(Nat.card_eq_two_iff' a0).mp hnormal
  have hcover (a : PhysicalRow τ l) (ha : Quotient.mk (generatedRowSetoid τ k l W.val) a=R) :
      a=Sum.inl ⟨b,q⟩ ∨ a=r := by
    let a' : V:=⟨a,ha⟩
    by_cases he : a'=a0
    · exact Or.inl (congrArg Subtype.val he)
    · exact Or.inr (congrArg Subtype.val ((hunique a' he).trans (hunique a1 h10).symm))
  have htne : t≠sourcePhysicalCircle τ l ⟨b,c⟩:=source_slot_mate_circle_ne τ k l S C A D i j W b q u0
  have hone (w : GlobalSlots (productDegree τ k l)) (hwt : factorCircle τ l w.1=t)
      (hwR : Quotient.mk (generatedRowSetoid τ k l W.val) (factorRow τ l w.1)=R) : w=y := by
    rcases hcover (factorRow τ l w.1) hwR with hrow|hrow
    · obtain ⟨u,hu⟩:=sourceSlot_covers_physical_row τ k l b q w hrow
      have hwu : (pretraceCircleSetoid τ k l W.val).r
          (sourcePhysicalCircle τ l ⟨b,u.1⟩) (sourcePhysicalCircle τ l ⟨b,c⟩) := by
        apply Quotient.exact
        change Quotient.mk (pretraceCircleSetoid τ k l W.val)
          (factorCircle τ l (sourceSlot τ k l b q u).1)=K
        rw [hu,hwt]
        exact hyK
      have hnum:=pretraceCircleSetoid_le_numeric τ k l S C A D i j W hwu
      change (C b) u.1.succ.succ=(C b) c.succ.succ at hnum
      have huc:=Fin.succ_injective _ (Fin.succ_injective _ ((C b).injective hnum))
      have hcw : factorCircle τ l w.1=sourcePhysicalCircle τ l ⟨b,c⟩:=by
        rw [←hu]
        change sourcePhysicalCircle τ l ⟨b,u.1⟩=sourcePhysicalCircle τ l ⟨b,c⟩
        rw [huc]
      exact (htne (hwt.symm.trans hcw)).elim
    · have hf : w.1=y.1:=factorRowCircle_injective τ l (Prod.ext hrow hwt)
      by_contra hne
      have hh:=two_distinct_original_slots_degree_ge_two τ k l w y hne hf
      rw [hf] at hh
      change 2≤ productDegree τ k l y.1 at hh
      have hy1 : productDegree τ k l y.1=1:=h1
      omega
  have hcount : circleRowSlotCount τ l k W.val R t=1 := by
    apply Nat.card_eq_one_iff_exists.mpr
    refine ⟨⟨y,rfl,hyR⟩,?_⟩
    intro w
    exact Subtype.ext (hone w.val w.property.1 w.property.2)
  exact ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hyK,hcount⟩⟩

 theorem normal_source_h2_h1_receiver_pays_circle_continuation
    (hnormal : Nat.card {r : PhysicalRow τ l //Quotient.mk (generatedRowSetoid τ k l W.val) r=
      Quotient.mk (generatedRowSetoid τ k l W.val) (Sum.inl ⟨b,q⟩)}=2)
    (h1 : productDegree τ k l (W.val.val (sourceSlot τ k l b q ⟨c,⟨0,by omega⟩⟩)).1=1) :
    (h2PhysicalCirclesInClass τ l k W.val
      (Quotient.mk (pretraceCircleSetoid τ k l W.val) (sourcePhysicalCircle τ l ⟨b,c⟩))).card≤
      (quotientPhysicalSupport (pretraceCircleSetoid τ k l W.val)
        (Quotient.mk (pretraceCircleSetoid τ k l W.val) (sourcePhysicalCircle τ l ⟨b,c⟩))).card-2 :=
  h2PhysicalCirclesInClass_card_le_continuation_of_rowCut τ l k hshape W.val _ _
    (normal_source_h2_h1_receiver_has_rowCut τ k l S C A D i j W hshape b q c h2 hnormal h1)
end Actual
end EllipsoidFitting.Graph.VerticalRootPairGramWick
