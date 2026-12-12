import graph.vertical.root.pair.compact.circle_model

/-! Original structural source admissibility expressed on the true
combined-length compact diagram. Every protected source position and
fixed/ghost circle is present. This is an exact domain equivalence, not
clean-primitive stability or an independent numerical fiber. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite VerticalRepeatedRowSplit HorizontalSpaceSupport SourceCollision
variable {B : Type}

def sourceRowMarkerAt (σ : B→ FramedShape) (L : B⊕B→ℕ) (b : B) :
    SourceRowMarker (σ b) (L (.inr b))→ MultiWalkSource.Row (SourceRows σ) (B⊕B) L
  | none=>.inr ⟨.inl b,Fin.last (L (.inl b))⟩
  | some (.inl a)=>.inr ⟨.inr b,a⟩
  | some (.inr q)=>.inl ⟨b,q⟩

def sourceCircleMarkerAt (σ : B→ FramedShape) (L : B⊕B→ℕ) (b : B) :
    SourceCircleMarker (σ b) (L (.inr b))→ CircleAt σ L
  | .inl c=>.inl (.inl ⟨b,c⟩)
  | .inr (e,u)=>.inr ⟨.inr b,e,u⟩

 theorem sourceRowMarkerAt_walkLength (σ : B→ FramedShape) (r l : B→ℕ) (b : B)
    (z : SourceRowMarker (σ b) (r b)) :
    sourceRowMarkerAt σ (walkLength r l) b z=sourceRowMarker σ r l b z := by
  cases z with
  | none=>rfl
  | some z=>cases z <;> rfl

 theorem sourceCircleMarkerAt_assoc (σ : B→ FramedShape) (r l : B→ℕ) (b : B)
    (z : SourceCircleMarker (σ b) (r b)) :
    circleAtAssoc σ r l (sourceCircleMarkerAt σ (walkLength r l) b z)=sourceCircleMarker σ r l b z := by
  cases z <;> rfl

 def StructurallyAdmissibleAt (σ : B→ FramedShape) (κ : B→ Fin 3) (L : B⊕B→ℕ)
    (next : B→ B) (P : MultiWalkSource.RawPairing (retainedDegree σ κ) L) : Prop:=
  (∀b,Function.Injective (fun z : SourceRowMarker (σ b) (L (.inr b))=>Quotient.mk
    (MultiWalkSource.rowSetoid (retainedDegree σ κ) (retainedAttachment σ) L P) (sourceRowMarkerAt σ L b z))) ∧
  (∀b,Function.Injective (fun z : SourceCircleMarker (σ b) (L (.inr b))=>Quotient.mk
    (circleSetoidAt σ κ L next P) (sourceCircleMarkerAt σ L b z))) ∧
  (∀b,(Quotient.mk (circleSetoidAt σ κ L next P) (.inl (.inr (b,0))))≠
    Quotient.mk _ (.inl (.inr (b,1)))) ∧
  ∀b (e : Fin (L (.inl b))),(Quotient.mk (circleSetoidAt σ κ L next P) (.inr ⟨.inl b,e,0⟩))≠
    Quotient.mk _ (.inr ⟨.inl b,e,1⟩)

 theorem structurallyAdmissibleAt_sourceGram_proper (σ : B→ FramedShape) (κ : B→ Fin 3) (L : B⊕B→ℕ)
    (next : B→ B) (P : MultiWalkSource.RawPairing (retainedDegree σ κ) L)
    (h : StructurallyAdmissibleAt σ κ L next P) (b : B) (e : Fin (L (.inr b))) :
    (Quotient.mk (circleSetoidAt σ κ L next P) (.inr ⟨.inr b,e,0⟩))≠
      Quotient.mk _ (.inr ⟨.inr b,e,1⟩) := by
  intro he
  have hh : (Sum.inr (e,(0 : Fin 2)) : SourceCircleMarker (σ b) (L (.inr b)))=.inr (e,1):=
    h.2.1 b he
  have hu : (0 : Fin 2)=1:=congrArg Prod.snd (Sum.inr.inj hh)
  exact (by decide : (0 : Fin 2)≠1) hu

variable [Fintype B]
variable (σ : B→ FramedShape) (r : B→ℕ) (κ : B→ Fin 3) (l : B→ℕ)
  (hσ : ∀b,ProperHorizontalShape (σ b)) (next : B→ B)
  (P : MultiWalkSource.RawPairing (retainedDegree σ κ) (walkLength r l))

noncomputable def circleAtActualQuotientEquiv :
    Quotient (circleSetoidAt σ κ (walkLength r l) next P)≃
      Quotient (generatedCircleSetoid (stemFamily σ r) κ l next (rawPairingEquiv σ r κ l hσ P)):=
  (circleAtQuotientEquiv σ r κ l next P).trans (circleQuotientEquiv σ r κ l hσ next P)

 theorem sourceCircleMarkerAt_class (b : B) (z : SourceCircleMarker (σ b) (r b)) :
    circleAtActualQuotientEquiv σ r κ l hσ next P
      (Quotient.mk _ (sourceCircleMarkerAt σ (walkLength r l) b z))=
      generatedSourceCircleClass (stemFamily σ r) κ l next (rawPairingEquiv σ r κ l hσ P) b
        (sourceCircleSplitEquiv (σ b) (r b) z) := by
  change circleQuotientEquiv σ r κ l hσ next P
    (Quotient.mk _ (circleAtAssoc σ r l (sourceCircleMarkerAt σ (walkLength r l) b z)))=_
  rw [sourceCircleMarkerAt_assoc]
  exact sourceCircleMarker_class σ r κ l hσ P next b z

 theorem sourceCircleMarkerAt_injective_iff (b : B) :
    Function.Injective (fun z : SourceCircleMarker (σ b) (r b)=>Quotient.mk
      (circleSetoidAt σ κ (walkLength r l) next P) (sourceCircleMarkerAt σ (walkLength r l) b z)) ↔
    Function.Injective (generatedSourceCircleClass (stemFamily σ r) κ l next
      (rawPairingEquiv σ r κ l hσ P) b) :=
  injective_congr_charts (sourceCircleSplitEquiv (σ b) (r b))
    (circleAtActualQuotientEquiv σ r κ l hσ next P) _ _ (sourceCircleMarkerAt_class σ r κ l hσ next P b)

 theorem structurallyAdmissibleAt_iff_original :
    StructurallyAdmissibleAt σ κ (walkLength r l) next P ↔
      StructurallyAdmissible (stemFamily σ r) κ l next (rawPairingEquiv σ r κ l hσ P) := by
  constructor
  · intro h
    refine ⟨fun b=>(sourceRowMarker_injective_iff σ r κ l hσ P b).mp (by
        intro z w he
        apply h.1 b
        exact (congrArg (Quotient.mk _) (sourceRowMarkerAt_walkLength σ r l b z)).trans
          (he.trans (congrArg (Quotient.mk _) (sourceRowMarkerAt_walkLength σ r l b w)).symm)),
      fun b=>(sourceCircleMarkerAt_injective_iff σ r κ l hσ next P b).mp (h.2.1 b),?_,?_⟩
    · intro b he
      apply h.2.2.1 b
      apply (circleAtActualQuotientEquiv σ r κ l hσ next P).injective
      exact he
    · intro b e he
      apply h.2.2.2 b e
      apply (circleAtActualQuotientEquiv σ r κ l hσ next P).injective
      exact he
  · intro h
    refine ⟨fun b=>by
        intro z w he
        apply (sourceRowMarker_injective_iff σ r κ l hσ P b).mpr (h.1 b)
        exact (congrArg (Quotient.mk _) (sourceRowMarkerAt_walkLength σ r l b z)).symm.trans
          (he.trans (congrArg (Quotient.mk _) (sourceRowMarkerAt_walkLength σ r l b w))),
      fun b=>(sourceCircleMarkerAt_injective_iff σ r κ l hσ next P b).mpr (h.2.1 b),?_,?_⟩
    · intro b he
      exact h.2.2.1 b (congrArg (circleAtActualQuotientEquiv σ r κ l hσ next P) he)
    · intro b e he
      exact h.2.2.2 b e (congrArg (circleAtActualQuotientEquiv σ r κ l hσ next P) he)
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
