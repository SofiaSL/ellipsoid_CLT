import graph.vertical.root.pair.uncut.source_circles

/-! # Every actual one-port outer circle crosses a generated row cut

The singleton selected fiber is the literal original outer Gaussian slot.
Its unique inverse proves the count exactly, including all repeated free
row labels. Thus an uncut circle class contains no original outer port.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite OuterTransfer
variable {B : Type} [Fintype B]

 omit [Fintype B] in
 theorem outerCircle_rowSlotCount_one (τ : B → FramedShape) (l : B → ℕ) (k : B → Fin 3)
    (P : RawPairing τ k l) (b : B) (u : Fin 2) :
    circleRowSlotCount τ l k P
      (Quotient.mk (generatedRowSetoid τ k l P) (Sum.inr ⟨b,0⟩)) (Sum.inr (Sum.inl (b,u)))=1 := by
  let F:={z : GlobalSlots (productDegree τ k l) //
    factorCircle τ l z.1=Sum.inr (Sum.inl (b,u)) ∧
    Quotient.mk (generatedRowSetoid τ k l P) (factorRow τ l z.1)=
      Quotient.mk (generatedRowSetoid τ k l P) (Sum.inr ⟨b,0⟩)}
  let z : F:=⟨outerSlot τ k l b u,outerSlot_circle τ k l b u,
    congrArg (Quotient.mk (generatedRowSetoid τ k l P)) (outerSlot_row τ k l b u)⟩
  let : Unique F:=⟨⟨z⟩,fun w => Subtype.ext
    (outerPhysicalCircle_slot_unique τ k l b u w.val w.property.1)⟩
  exact Nat.card_unique

 theorem outerCircle_hasCircleRowCut (τ : B → FramedShape) (l : B → ℕ) (k : B → Fin 3)
    (P : RawPairing τ k l) (b : B) (u : Fin 2) :
    HasCircleRowCut τ l k P
      (Quotient.mk (pretraceCircleSetoid τ k l P) (Sum.inr (Sum.inl (b,u)))) := by
  refine ⟨Quotient.mk (generatedRowSetoid τ k l P) (Sum.inr ⟨b,0⟩),
    Sum.inr (Sum.inl (b,u)),?_⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,outerCircle_rowSlotCount_one τ l k P b u⟩

 theorem uncutCircleClass_ne_outer (τ : B → FramedShape) (l : B → ℕ) (k : B → Fin 3)
    (P : RawPairing τ k l) (K : Quotient (pretraceCircleSetoid τ k l P))
    (hK : ¬HasCircleRowCut τ l k P K) (b : B) (u : Fin 2) :
    Quotient.mk (pretraceCircleSetoid τ k l P) (Sum.inr (Sum.inl (b,u)))≠K := by
  intro h
  exact hK (h ▸ outerCircle_hasCircleRowCut τ l k P b u)

end EllipsoidFitting.Graph.VerticalRootPairGramWick
