import graph.vertical.root.pair.generated.normal_source_boundary
import graph.vertical.root.pair.generated.label_equiv
import graph.finite.marked_gap_orientation_fibers

/-! Computed maximal normal intervals in the ORIGINAL introduced source
stem. Goodness uses the actual generated supports and the original-sigma
protected row classes. Every good depth is covered by a canonical maximal
interval; each interval of length at least two has the genuine rooted
original-mate payload. One-row intervals are retained as a separate branch. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.NormalStemRuns
open InitialWrapHermite RootedStemPayload VerticalRepeatedRowSplit OriginalEstimatesProof
variable {K d m : ℕ}

section Raw
variable (σ : Fin K→ FramedShape) (r : Fin K→ℕ) (κ : Fin K→ Fin 3) (l : Fin K→ℕ)
  (P : RawPairing (stemFamily σ r) κ l)

def GoodDepth (b : Fin K) (a : Fin (r b+1)) : Prop :=
  Nat.card {x : PhysicalRow (stemFamily σ r) l //
    (generatedRowSetoid (stemFamily σ r) κ l P).r x
      (.inl ⟨b,stemBackboneRow (σ b) (r b) a⟩)}=2 ∧
  Quotient.mk (generatedRowSetoid (stemFamily σ r) κ l P)
    (.inl ⟨b,stemBackboneRow (σ b) (r b) a⟩)∉protectedStemBaseGeneratedRows σ r κ l P ∧
  ∀c : Fin ((stemFamily σ r b).interior+2),
    0<(stemFamily σ r b).edge (stemBackboneRow (σ b) (r b) a) c→
      Nat.card {x : PhysicalCircle (stemFamily σ r) l //
        (generatedCircleSetoid (stemFamily σ r) κ l nextIndex P).r x
          (sourcePhysicalCircle (stemFamily σ r) l ⟨b,c⟩)}=2

abbrev Depth (b : Fin K) := {a : Fin (r b+1) // GoodDepth σ r κ l P b a}
noncomputable instance depthFintype (b : Fin K) : Fintype (Depth σ r κ l P b):=Fintype.ofFinite _

def Step (b : Fin K) (x y : Depth σ r κ l P b) : Prop :=
  x.val.val+1=y.val.val ∨ y.val.val+1=x.val.val

def stepSetoid (b : Fin K) : Setoid (Depth σ r κ l P b):=
  Relation.EqvGen.setoid (Step σ r κ l P b)
abbrev Run (b : Fin K) := Quotient (stepSetoid σ r κ l P b)
noncomputable instance runFintype (b : Fin K) : Fintype (Run σ r κ l P b):=Fintype.ofFinite _

def position (b : Fin K) (x : Depth σ r κ l P b) : ℕ:=x.val.val
noncomputable def root (b : Fin K) (q : Run σ r κ l P b) : Depth σ r κ l P b:=q.out

private theorem step_positions (b : Fin K) (x y : Depth σ r κ l P b)
    (h : Step σ r κ l P b x y) :
    position σ r κ l P b x+1=position σ r κ l P b y ∨
      position σ r κ l P b y+1=position σ r κ l P b x := h

private theorem component_position_injective (b : Fin K) (a : Depth σ r κ l P b) :
    Function.Injective (fun z : AdjacentComponent.Component (Step σ r κ l P b) a=>
      position σ r κ l P b z.val) := by
  intro x y h
  apply Subtype.ext
  apply Subtype.ext
  exact Fin.ext h

noncomputable def offset (b : Fin K) (q : Run σ r κ l P b) : ℕ:=
  AdjacentComponent.lowerPosition (Step σ r κ l P b) (position σ r κ l P b) (root σ r κ l P b q)
noncomputable def predLength (b : Fin K) (q : Run σ r κ l P b) : ℕ:=
  AdjacentComponent.upperPosition (Step σ r κ l P b) (position σ r κ l P b) (root σ r κ l P b q)-
    offset σ r κ l P b q

noncomputable def coordinates (b : Fin K) (q : Run σ r κ l P b) :
    AdjacentComponent.Component (Step σ r κ l P b) (root σ r κ l P b q)≃
      Fin (predLength σ r κ l P b q+1) :=
  AdjacentComponent.componentIntervalEquiv (Step σ r κ l P b) (position σ r κ l P b)
    (step_positions σ r κ l P b) (root σ r κ l P b q)
    (component_position_injective σ r κ l P b (root σ r κ l P b q))

noncomputable def depthAt (b : Fin K) (q : Run σ r κ l P b)
    (i : Fin (predLength σ r κ l P b q+1)) : Depth σ r κ l P b:=
  ((coordinates σ r κ l P b q).symm i).val

theorem depthAt_position (b : Fin K) (q : Run σ r κ l P b)
    (i : Fin (predLength σ r κ l P b q+1)) :
    (depthAt σ r κ l P b q i).val.val=offset σ r κ l P b q+i.val :=
  AdjacentComponent.componentIntervalEquiv_symm_position (Step σ r κ l P b) (position σ r κ l P b)
    (step_positions σ r κ l P b) (root σ r κ l P b q)
    (component_position_injective σ r κ l P b (root σ r κ l P b q)) i

theorem budget (b : Fin K) (q : Run σ r κ l P b) :
    offset σ r κ l P b q+(predLength σ r κ l P b q+1)≤ r b+1 := by
  have hlo:=AdjacentComponent.lowerPosition_le_upperPosition (Step σ r κ l P b)
    (position σ r κ l P b) (root σ r κ l P b q)
  have hhi : AdjacentComponent.upperPosition (Step σ r κ l P b) (position σ r κ l P b)
      (root σ r κ l P b q)< r b+1:=
    (AdjacentComponent.upperVertex (Step σ r κ l P b) (position σ r κ l P b)
      (root σ r κ l P b q)).val.val.isLt
  dsimp only [predLength,offset]
  omega

theorem literalDepth_eq (b : Fin K) (q : Run σ r κ l P b)
    (i : Fin (predLength σ r κ l P b q+1)) :
    (⟨offset σ r κ l P b q+i.val,by
      have hi:=i.isLt;have hb:=budget σ r κ l P b q;omega⟩ : Fin (r b+1))=
        (depthAt σ r κ l P b q i).val := by
  apply Fin.ext
  exact (depthAt_position σ r κ l P b q i).symm

theorem run_rows (b : Fin K) (q : Run σ r κ l P b)
    (i : Fin (predLength σ r κ l P b q+1)) :
    Nat.card {x : PhysicalRow (stemFamily σ r) l //
      (generatedRowSetoid (stemFamily σ r) κ l P).r x (.inl ⟨b,
        literalStemRunRow σ r b (offset σ r κ l P b q) (predLength σ r κ l P b q)
          (budget σ r κ l P b q) i⟩)}=2 := by
  have h:=(depthAt σ r κ l P b q i).property.1
  simpa only [literalStemRunRow,literalDepth_eq] using h

theorem run_protected (b : Fin K) (q : Run σ r κ l P b)
    (i : Fin (predLength σ r κ l P b q+1)) :
    Quotient.mk (generatedRowSetoid (stemFamily σ r) κ l P) (.inl ⟨b,
      literalStemRunRow σ r b (offset σ r κ l P b q) (predLength σ r κ l P b q)
        (budget σ r κ l P b q) i⟩)∉protectedStemBaseGeneratedRows σ r κ l P := by
  have h:=(depthAt σ r κ l P b q i).property.2.1
  simpa only [literalStemRunRow,literalDepth_eq] using h

theorem run_circles (b : Fin K) (q : Run σ r κ l P b)
    (c : Fin ((stemFamily σ r b).interior+2))
    (hc : ∃i : Fin (predLength σ r κ l P b q+1),0<(stemFamily σ r b).edge
      (literalStemRunRow σ r b (offset σ r κ l P b q) (predLength σ r κ l P b q)
        (budget σ r κ l P b q) i) c) :
    Nat.card {x : PhysicalCircle (stemFamily σ r) l //
      (generatedCircleSetoid (stemFamily σ r) κ l nextIndex P).r x
        (sourcePhysicalCircle (stemFamily σ r) l ⟨b,c⟩)}=2 := by
  obtain ⟨i,hi⟩:=hc
  apply (depthAt σ r κ l P b q i).property.2.2 c
  simpa only [literalStemRunRow,literalDepth_eq] using hi

theorem good_depth_covered (b : Fin K) (a : Depth σ r κ l P b) :
    ∃q : Run σ r κ l P b,∃i : Fin (predLength σ r κ l P b q+1),
      (depthAt σ r κ l P b q i).val=a.val := by
  let q : Run σ r κ l P b:=Quotient.mk _ a
  have hroot : Relation.EqvGen (Step σ r κ l P b) (root σ r κ l P b q) a:=
    Quotient.exact (Quotient.out_eq q)
  let x : AdjacentComponent.Component (Step σ r κ l P b) (root σ r κ l P b q):=⟨a,hroot⟩
  refine ⟨q,coordinates σ r κ l P b q x,?_⟩
  exact congrArg (fun z : AdjacentComponent.Component (Step σ r κ l P b) (root σ r κ l P b q)=>z.val.val)
    ((coordinates σ r κ l P b q).symm_apply_apply x)

theorem predecessor_not_good (b : Fin K) (q : Run σ r κ l P b)
    (a : Fin (r b+1)) (ha : a.val+1=offset σ r κ l P b q) :
    ¬GoodDepth σ r κ l P b a := by
  intro hg
  let lo:=AdjacentComponent.lowerVertex (Step σ r κ l P b)
    (position σ r κ l P b) (root σ r κ l P b q)
  let x : Depth σ r κ l P b:=⟨a,hg⟩
  have hstep : Step σ r κ l P b lo.val x := Or.inr ha
  have hr : Relation.EqvGen (Step σ r κ l P b) (root σ r κ l P b q) x :=
    Relation.EqvGen.trans _ lo.val x lo.property (Relation.EqvGen.rel _ _ hstep)
  have hm:=AdjacentComponent.lowerPosition_le (Step σ r κ l P b)
    (position σ r κ l P b) (root σ r κ l P b q) ⟨x,hr⟩
  change offset σ r κ l P b q≤ a.val at hm
  omega

theorem successor_not_good (b : Fin K) (q : Run σ r κ l P b)
    (a : Fin (r b+1)) (ha : a.val=offset σ r κ l P b q+predLength σ r κ l P b q+1) :
    ¬GoodDepth σ r κ l P b a := by
  intro hg
  let hi:=AdjacentComponent.upperVertex (Step σ r κ l P b)
    (position σ r κ l P b) (root σ r κ l P b q)
  let x : Depth σ r κ l P b:=⟨a,hg⟩
  have hlo:=AdjacentComponent.lowerPosition_le_upperPosition (Step σ r κ l P b)
    (position σ r κ l P b) (root σ r κ l P b q)
  have he : position σ r κ l P b hi.val+1=a.val := by
    dsimp only [predLength,offset] at ha
    change AdjacentComponent.upperPosition (Step σ r κ l P b)
      (position σ r κ l P b) (root σ r κ l P b q)+1=a.val
    omega
  have hstep : Step σ r κ l P b hi.val x := Or.inl he
  have hr : Relation.EqvGen (Step σ r κ l P b) (root σ r κ l P b q) x :=
    Relation.EqvGen.trans _ hi.val x hi.property (Relation.EqvGen.rel _ _ hstep)
  have hm:=AdjacentComponent.le_upperPosition (Step σ r κ l P b)
    (position σ r κ l P b) (root σ r κ l P b q) ⟨x,hr⟩
  change a.val≤ position σ r κ l P b hi.val at hm
  omega

theorem run_length_cases (b : Fin K) (q : Run σ r κ l P b) :
    predLength σ r κ l P b q+1=1 ∨ 2≤ predLength σ r κ l P b q+1 := by omega
end Raw

section Payload
variable (σ : Fin K→ FramedShape) (r : Fin K→ℕ) (κ : Fin K→ Fin 3) (l : Fin K→ℕ)
  (P : RawPairing (stemFamily σ r) κ l)
  (X : SameRawNumericLabels (stemFamily σ r) κ l nextIndex P d m)

 include X in
theorem exists_run_payload (b : Fin K) (q : Run σ r κ l P b)
    (hN : 2≤ predLength σ r κ l P b q+1) :
    ∃p : RootedReceiverLadderPayload σ r κ l (predLength σ r κ l P b q+1) hN
      (P.val (literalStemRunSlot σ r κ l b (offset σ r κ l P b q) (predLength σ r κ l P b q)
        (budget σ r κ l P b q) ⟨0,by omega⟩ ⟨0,by omega⟩)),
      ∀i u,P.val (literalStemRunSlot σ r κ l b (offset σ r κ l P b q) (predLength σ r κ l P b q)
        (budget σ r κ l P b q) i u)=rootedReceiverPayloadMate p i u := by
  let W:=X.pairing
  have hraw : W.val=P:=X.pairing_raw
  have hr (i : Fin (predLength σ r κ l P b q+1)) :
      Nat.card {x : PhysicalRow (stemFamily σ r) l //
        (generatedRowSetoid (stemFamily σ r) κ l W.val).r x (.inl ⟨b,
          literalStemRunRow σ r b (offset σ r κ l P b q) (predLength σ r κ l P b q)
            (budget σ r κ l P b q) i⟩)}=2 := by
    rw [hraw]
    exact run_rows σ r κ l P b q i
  have hp (i : Fin (predLength σ r κ l P b q+1)) :
      Quotient.mk (generatedRowSetoid (stemFamily σ r) κ l W.val) (.inl ⟨b,
        literalStemRunRow σ r b (offset σ r κ l P b q) (predLength σ r κ l P b q)
          (budget σ r κ l P b q) i⟩)∉protectedStemBaseGeneratedRows σ r κ l W.val := by
    rw [hraw]
    exact run_protected σ r κ l P b q i
  have hc (c : Fin ((stemFamily σ r b).interior+2))
      (he : ∃i : Fin (predLength σ r κ l P b q+1),0<(stemFamily σ r b).edge
        (literalStemRunRow σ r b (offset σ r κ l P b q) (predLength σ r κ l P b q)
          (budget σ r κ l P b q) i) c) :
      Nat.card {x : PhysicalCircle (stemFamily σ r) l //
        (generatedCircleSetoid (stemFamily σ r) κ l nextIndex W.val).r x
          (sourcePhysicalCircle (stemFamily σ r) l ⟨b,c⟩)}=2 := by
    rw [hraw]
    exact run_circles σ r κ l P b q c he
  have hh:=exists_actual_generated_normal_run_rooted_payload σ r κ l
    X.sourceRows X.sourceCircles X.walkRows X.gramCircles X.outerLeft X.outerRight
    X.anchor X.trace W b (offset σ r κ l P b q) (predLength σ r κ l P b q)
    (budget σ r κ l P b q) hN hr hp hc
  exact hh
end Payload
end EllipsoidFitting.Graph.VerticalRootPairGramWick.NormalStemRuns
