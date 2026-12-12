import graph.vertical.root.pair.physical_circle_matching

/-! # A true row-cut crossing sharply pays all H₂ circles in its class

Every original degree-two factor exhausts its physical circle. Its two
slots therefore lie on one actual physical row and cannot cross any
generated row cut. Original parity supplies two distinct non-H₂ crossing
circles, leaving exactly support-cardinality-minus-two for all H₂ circles,
including active marked-root circles.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite HorizontalSpaceSupport OuterTransfer
variable {B : Type} [Fintype B]

 theorem degree_two_factor_circle_port_factor
    (τ : B→ FramedShape) (l : B→ℕ) (k : B→ Fin 3)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (f : ProductFactor τ l)
    (hf : productDegree τ k l f=2)
    (z : GlobalSlots (productDegree τ k l)) (hz : factorCircle τ l z.1=factorCircle τ l f) :
    z.1=f := by
  let z0 : CircleSlotFiber τ k l (factorCircle τ l f):=⟨⟨f,Fin.cast hf.symm 0⟩,rfl⟩
  let z1 : CircleSlotFiber τ k l (factorCircle τ l f):=⟨⟨f,Fin.cast hf.symm 1⟩,rfl⟩
  let fslot : Fin 2→ CircleSlotFiber τ k l (factorCircle τ l f):=fun u=>⟨⟨f,Fin.cast hf.symm u⟩,rfl⟩
  have hinj : Function.Injective fslot:=by
    intro u v h
    exact Fin.ext (congrArg (fun x : CircleSlotFiber τ k l (factorCircle τ l f)=>x.val.2.val) h)
  have hlow:=Nat.card_le_card_of_injective fslot hinj
  have hupp:=physicalCircleSlotFiber_card_le_two τ k l hshape (factorCircle τ l f)
  have hcard : Nat.card (CircleSlotFiber τ k l (factorCircle τ l f))=2:=by
    rw [Nat.card_fin] at hlow
    omega
  have hn : z1≠z0:=by
    intro he
    have hh:=congrArg (fun x : CircleSlotFiber τ k l (factorCircle τ l f)=>x.val.2.val) he
    change (1 : ℕ)=0 at hh
    omega
  obtain ⟨u,hu,hunique⟩:=(Nat.card_eq_two_iff' z0).mp hcard
  let w : CircleSlotFiber τ k l (factorCircle τ l f):=⟨z,hz⟩
  by_cases he : w=z0
  · exact congrArg (fun x=>x.val.1) he
  · have he' : w=z1:=(hunique w he).trans (hunique z1 hn).symm
    exact congrArg (fun x=>x.val.1) he'

 def IsH2PhysicalCircle (τ : B→ FramedShape) (l : B→ℕ) (k : B→ Fin 3)
    (c : PhysicalCircle τ l) : Prop :=
  ∃f : ProductFactor τ l,productDegree τ k l f=2 ∧factorCircle τ l f=c

 theorem h2PhysicalCircle_not_rowCutBoundary
    (τ : B→ FramedShape) (l : B→ℕ) (k : B→ Fin 3)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ k l)
    (R : Quotient (generatedRowSetoid τ k l P))
    (C : Quotient (pretraceCircleSetoid τ k l P)) (c : PhysicalCircle τ l)
    (hc : IsH2PhysicalCircle τ l k c) : c∉circleRowCutBoundary τ l k P R C := by
  intro hboundary
  have hcount:=((Finset.mem_filter.mp hboundary).2).2
  obtain ⟨f,hf,hfc⟩:=hc
  let F:={z : GlobalSlots (productDegree τ k l) //factorCircle τ l z.1=c ∧
    Quotient.mk (generatedRowSetoid τ k l P) (factorRow τ l z.1)=R}
  have hcard : Nat.card F=1:=hcount
  have hp : 0< Fintype.card F:=by rw [←Nat.card_eq_fintype_card,hcard];omega
  obtain ⟨w⟩:=Fintype.card_pos_iff.mp hp
  have hwfactor : w.val.1=f:=degree_two_factor_circle_port_factor τ l k hshape f hf w.val
    (w.property.1.trans hfc.symm)
  have hr : Quotient.mk (generatedRowSetoid τ k l P) (factorRow τ l f)=R:=by
    rw [←hwfactor]
    exact w.property.2
  let zslot : Fin 2→ F:=fun u=>⟨⟨f,Fin.cast hf.symm u⟩,hfc,hr⟩
  have hi : Function.Injective zslot:=by
    intro u v he
    exact Fin.ext (congrArg (fun x : F=>x.val.2.val) he)
  have hb:=Nat.card_le_card_of_injective zslot hi
  rw [Nat.card_fin,hcard] at hb
  omega

noncomputable def h2PhysicalCirclesInClass (τ : B→ FramedShape) (l : B→ℕ) (k : B→ Fin 3)
    (P : RawPairing τ k l) (C : Quotient (pretraceCircleSetoid τ k l P)) : Finset (PhysicalCircle τ l) :=
  (quotientPhysicalSupport (pretraceCircleSetoid τ k l P) C).filter (IsH2PhysicalCircle τ l k)

 theorem h2PhysicalCirclesInClass_card_le_continuation_of_rowCut
    (τ : B→ FramedShape) (l : B→ℕ) (k : B→ Fin 3)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ k l)
    (R : Quotient (generatedRowSetoid τ k l P))
    (C : Quotient (pretraceCircleSetoid τ k l P))
    (hcross : (circleRowCutBoundary τ l k P R C).Nonempty) :
    (h2PhysicalCirclesInClass τ l k P C).card≤
      (quotientPhysicalSupport (pretraceCircleSetoid τ k l P) C).card-2 := by
  obtain ⟨c,hc⟩:=hcross
  obtain ⟨c',hc',hne⟩:=circleRowCutBoundary_has_other τ l k hshape P R C c hc
  let A:=h2PhysicalCirclesInClass τ l k P C
  let S:=quotientPhysicalSupport (pretraceCircleSetoid τ k l P) C
  have hnot (e : PhysicalCircle τ l) (he : e∈circleRowCutBoundary τ l k P R C) : e∉A:=by
    intro heA
    exact h2PhysicalCircle_not_rowCutBoundary τ l k hshape P R C e
      (Finset.mem_filter.mp heA).2 he
  have hmem (e : PhysicalCircle τ l) (he : e∈circleRowCutBoundary τ l k P R C) : e∈S:=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp he).2.1⟩
  have hsub : insert c (insert c' A)⊆S:=by
    intro e he
    rcases Finset.mem_insert.mp he with rfl|he
    · exact hmem _ hc
    · rcases Finset.mem_insert.mp he with rfl|he
      · exact hmem _ hc'
      · exact (Finset.mem_filter.mp he).1
  have hcnot : c∉insert c' A:=by
    simp only [Finset.mem_insert,not_or]
    exact ⟨hne.symm,hnot c hc⟩
  have hb:=Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hcnot,Finset.card_insert_of_notMem (hnot c' hc')] at hb
  change A.card≤ S.card-2
  omega

end EllipsoidFitting.Graph.VerticalRootPairGramWick
