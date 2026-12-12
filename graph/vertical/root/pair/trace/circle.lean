import graph.vertical.root.pair.source.geometry
import graph.matching.fiber_uncut_row_label
import graph.core.physical_circle
import graph.vertical.root.pair.generated.continuation_ledger
import graph.finite.quotient.boundary_merge

/-!
# Circle

This module collects the following parts, each in its own section:

- `circle_matching`: Actual circle swaps with the original cyclic outer trace joins
- `circle_quotient`: Exact original generated circle classes of the cyclic jacket
- `circle_continuation`: Original jacket circle cost is bounded by the actual generated physical-circle cost. Each occupied traced circle has its literal physical section; extra source ghosts and duplicated outer trace ports 
-/

/-! ## `circle_matching` -/

section

/-! # Actual circle swaps with the original cyclic outer trace joins

Internal occupied circles keep their two original Gaussian slots.  The
outgoing outer slot of a copy is paired with the incoming outer slot of
its actual chronological successor.  The certificate uses proved source
incidence data, so it also applies to introduced source stems.
-/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite HorizontalSpaceSupport OriginalEstimatesProof MatchingFiber MatchingEdges
namespace RootPairTrace
variable {K : ℕ}

abbrev TraceCircle (τ : Fin K→ FramedShape) (l : Fin K→ℕ):=ClosedPhysicalCircle τ l

noncomputable def successorEquiv (K : ℕ) : Fin K≃Fin K:=CorePhysical.successorEquiv K

@[simp] theorem successorEquiv_apply (b : Fin K) : successorEquiv K b=nextIndex b:=rfl

def tracedPhysicalCircle (τ : Fin K→ FramedShape) (l : Fin K→ℕ) :
    PhysicalCircle τ l→ TraceCircle τ l
  | .inl c=>.inl c
  | .inr (.inl (b,u))=>.inr (.inl (if u=0 then b else nextIndex b))
  | .inr (.inr c)=>.inr (.inr c)

def tracedSlotCircle (τ : Fin K→ FramedShape) (k : Fin K→ Fin 3) (l : Fin K→ℕ)
    (z : GlobalSlots (productDegree τ k l)) : TraceCircle τ l:=
  tracedPhysicalCircle τ l (factorCircle τ l z.1)

 theorem tracedPhysicalCircle_source_iff (τ : Fin K→ FramedShape) (l : Fin K→ℕ)
    (x : PhysicalCircle τ l) (c : SourceCircles τ) :
    tracedPhysicalCircle τ l x=Sum.inl c ↔ x=Sum.inl c:=by
  cases x with
  | inl x=>simp only [tracedPhysicalCircle,Sum.inl.injEq]
  | inr x=>cases x <;> simp only [tracedPhysicalCircle,Sum.inr_ne_inl,iff_self]

 theorem tracedPhysicalCircle_gram_iff (τ : Fin K→ FramedShape) (l : Fin K→ℕ)
    (x : PhysicalCircle τ l) (c : GramCircles l) :
    tracedPhysicalCircle τ l x=Sum.inr (Sum.inr c) ↔ x=Sum.inr (Sum.inr c):=by
  cases x with
  | inl x=>simp only [tracedPhysicalCircle,Sum.inl_ne_inr,iff_self]
  | inr x=>cases x <;> simp only [tracedPhysicalCircle,Sum.inr.injEq,Sum.inl_ne_inr,iff_self]

 theorem outerSlot_zero_circle (τ : Fin K→ FramedShape) (k : Fin K→ Fin 3) (l : Fin K→ℕ)
    (b : Fin K) : tracedSlotCircle τ k l (outerSlot τ k l b 0)=Sum.inr (Sum.inl b):=by
  unfold tracedSlotCircle
  rw [outerSlot_circle]
  rfl

 theorem outerSlot_one_circle (τ : Fin K→ FramedShape) (k : Fin K→ Fin 3) (l : Fin K→ℕ)
    (b : Fin K) : tracedSlotCircle τ k l (outerSlot τ k l b 1)=Sum.inr (Sum.inl (nextIndex b)):=by
  unfold tracedSlotCircle
  rw [outerSlot_circle]
  rfl

noncomputable def traceOuterSlot (τ : Fin K→ FramedShape) (k : Fin K→ Fin 3) (l : Fin K→ℕ)
    (b : Fin K) (u : Fin 2) : GlobalSlots (productDegree τ k l):=
  if u=0 then outerSlot τ k l b 0 else outerSlot τ k l ((successorEquiv K).symm b) 1

 theorem traceOuterSlot_circle (τ : Fin K→ FramedShape) (k : Fin K→ Fin 3) (l : Fin K→ℕ)
    (b : Fin K) (u : Fin 2) : tracedSlotCircle τ k l (traceOuterSlot τ k l b u)=Sum.inr (Sum.inl b):=by
  fin_cases u
  · exact outerSlot_zero_circle τ k l b
  · change tracedSlotCircle τ k l (outerSlot τ k l ((successorEquiv K).symm b) 1)=_
    rw [outerSlot_one_circle]
    exact congrArg (fun a : Fin K=>(Sum.inr (Sum.inl a) : TraceCircle τ l))
      ((successorEquiv K).apply_symm_apply b)

 theorem traceOuterSlot_injective (τ : Fin K→ FramedShape) (k : Fin K→ Fin 3) (l : Fin K→ℕ)
    (b : Fin K) : Function.Injective (traceOuterSlot τ k l b):=by
  intro u v h
  fin_cases u <;> fin_cases v
  · rfl
  · change outerSlot τ k l b 0=outerSlot τ k l ((successorEquiv K).symm b) 1 at h
    have hh:=congrArg Prod.snd (outerSlot_injective τ k l (a₁:=(b,0)) (a₂:=((successorEquiv K).symm b,1)) h)
    change (0 : Fin 2)=1 at hh
    norm_num at hh
  · change outerSlot τ k l ((successorEquiv K).symm b) 1=outerSlot τ k l b 0 at h
    have hh:=congrArg Prod.snd (outerSlot_injective τ k l (a₁:=((successorEquiv K).symm b,1)) (a₂:=(b,0)) h)
    change (1 : Fin 2)=0 at hh
    norm_num at hh
  · rfl

noncomputable def traceOuterSlotEquiv (τ : Fin K→ FramedShape) (k : Fin K→ Fin 3) (l : Fin K→ℕ)
    (b : Fin K) : Fin 2≃{z : GlobalSlots (productDegree τ k l) //tracedSlotCircle τ k l z=Sum.inr (Sum.inl b)}:=
  Equiv.ofBijective (fun u=>⟨traceOuterSlot τ k l b u,traceOuterSlot_circle τ k l b u⟩) (by
    constructor
    · intro u v h
      exact traceOuterSlot_injective τ k l b (congrArg Subtype.val h)
    · intro z
      have he:=z.property
      change tracedPhysicalCircle τ l (factorCircle τ l z.val.1)=Sum.inr (Sum.inl b) at he
      cases hc : factorCircle τ l z.val.1 with
      | inl c=>rw [hc] at he;simp only [tracedPhysicalCircle,Sum.inl_ne_inr] at he
      | inr c=>
        cases c with
        | inr c=>rw [hc] at he;simp only [tracedPhysicalCircle,Sum.inr.injEq,Sum.inr_ne_inl] at he
        | inl c=>
          rcases c with ⟨a,u⟩
          have hz:=outerPhysicalCircle_slot_unique τ k l a u z.val hc
          rw [hc] at he
          fin_cases u
          · change (Sum.inr (Sum.inl a) : TraceCircle τ l)=Sum.inr (Sum.inl b) at he
            have hab : a=b:=Sum.inl.inj (Sum.inr.inj he)
            subst a
            exact ⟨0,Subtype.ext hz.symm⟩
          · change (Sum.inr (Sum.inl (nextIndex a)) : TraceCircle τ l)=Sum.inr (Sum.inl b) at he
            have hab : nextIndex a=b:=Sum.inl.inj (Sum.inr.inj he)
            have hp : (successorEquiv K).symm b=a:=by
              apply (successorEquiv K).injective
              exact ((successorEquiv K).apply_symm_apply b).trans hab.symm
            refine ⟨1,Subtype.ext ?_⟩
            change outerSlot τ k l ((successorEquiv K).symm b) 1=z.val
            rw [hp]
            exact hz.symm)

 theorem tracedSlotCircle_fiber_card_two (τ : Fin K→ FramedShape) (k : Fin K→ Fin 3) (l : Fin K→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (z : GlobalSlots (productDegree τ k l)) :
    Nat.card {w : GlobalSlots (productDegree τ k l) //tracedSlotCircle τ k l w=tracedSlotCircle τ k l z}=2:=by
  cases hz : factorCircle τ l z.1 with
  | inl c=>
    have he : tracedSlotCircle τ k l z=Sum.inl c:=by
      unfold tracedSlotCircle;rw [hz];rfl
    rw [he]
    let E : {w : GlobalSlots (productDegree τ k l) //tracedSlotCircle τ k l w=Sum.inl c}≃
        CircleSlotFiber τ k l (Sum.inl c):=
      Equiv.subtypeEquivRight (fun w=>tracedPhysicalCircle_source_iff τ l _ c)
    rw [Nat.card_congr E]
    rcases c with ⟨b,c⟩
    apply SourceGeometry.sourceCircleSlots_card_two τ k l G b c
    intro hg
    exact sourceCircleGhost_has_no_original_slot τ k l b c hg z hz
  | inr c=>
    cases c with
    | inl c=>
      rcases c with ⟨b,u⟩
      have he : tracedSlotCircle τ k l z=Sum.inr (Sum.inl (if u=0 then b else nextIndex b)):=by
        unfold tracedSlotCircle;rw [hz];rfl
      rw [he,←Nat.card_congr (traceOuterSlotEquiv τ k l (if u=0 then b else nextIndex b)),
        Nat.card_eq_fintype_card,Fintype.card_fin]
    | inr c=>
      have he : tracedSlotCircle τ k l z=Sum.inr (Sum.inr c):=by
        unfold tracedSlotCircle;rw [hz];rfl
      rw [he]
      let E : {w : GlobalSlots (productDegree τ k l) //tracedSlotCircle τ k l w=Sum.inr (Sum.inr c)}≃
          CircleSlotFiber τ k l (Sum.inr (Sum.inr c)):=
        Equiv.subtypeEquivRight (fun w=>tracedPhysicalCircle_gram_iff τ l _ c)
      rw [Nat.card_congr E]
      rcases c with ⟨b,e,u⟩
      exact gramCircleSlotFiber_card τ k l b e u

noncomputable def circleMate (τ : Fin K→ FramedShape) (k : Fin K→ Fin 3) (l : Fin K→ℕ) :
    GlobalSlots (productDegree τ k l)→ GlobalSlots (productDegree τ k l):=
  normalFiberPartner (tracedSlotCircle τ k l)

 theorem circleMate_spec (τ : Fin K→ FramedShape) (k : Fin K→ Fin 3) (l : Fin K→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (z : GlobalSlots (productDegree τ k l)) :
    tracedSlotCircle τ k l (circleMate τ k l z)=tracedSlotCircle τ k l z ∧
      circleMate τ k l z≠z ∧ ∀w,tracedSlotCircle τ k l w=tracedSlotCircle τ k l z→ w=z ∨ w=circleMate τ k l z:=
  normalFiberPartner_spec (tracedSlotCircle τ k l) z (tracedSlotCircle_fiber_card_two τ k l G z)

 theorem circleMate_involutive (τ : Fin K→ FramedShape) (k : Fin K→ Fin 3) (l : Fin K→ℕ)
    (G : ∀b,SourceGeometry (τ b)) : Function.Involutive (circleMate τ k l):=by
  intro z
  have h:=circleMate_spec τ k l G z
  have hh:=circleMate_spec τ k l G (circleMate τ k l z)
  rcases h.2.2 _ (hh.1.trans h.1) with he|he
  · exact he
  · exact (hh.2.1 he).elim

noncomputable def circleMatching (τ : Fin K→ FramedShape) (k : Fin K→ Fin 3) (l : Fin K→ℕ)
    (G : ∀b,SourceGeometry (τ b)) : ThreeMatching.Matching (GlobalSlots (productDegree τ k l)):=
  ⟨(circleMate_involutive τ k l G).toPerm _,
    ⟨circleMate_involutive τ k l G,fun z=>(circleMate_spec τ k l G z).2.1⟩⟩

 theorem tracedSlotCircle_eq_iff_matching (τ : Fin K→ FramedShape) (k : Fin K→ Fin 3) (l : Fin K→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (x y : GlobalSlots (productDegree τ k l)) :
    tracedSlotCircle τ k l x=tracedSlotCircle τ k l y ↔ (matchingSetoid (circleMatching τ k l G)).r x y:=by
  have h:=circleMate_spec τ k l G y
  constructor
  · exact h.2.2 x
  · rintro (rfl|he)
    · rfl
    · rw [he]
      exact h.1

end RootPairTrace
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `circle_quotient` -/

section

/-! # Exact original generated circle classes of the cyclic jacket

The circle representative map folds only the actual chronological outer
join.  Its two quotient maps are inverse on the original mate and trace
generators.  Empty physical fibers are precisely the original source
ghosts; all occupied classes are the unchanged P/Qtrace components.
-/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.RootPairTrace
open InitialWrapHermite HorizontalSpaceSupport OriginalEstimatesProof MatchingFiber MatchingEdges FiniteIncidence
variable {K : ℕ}

def tracePhysicalSection (τ : Fin K→ FramedShape) (l : Fin K→ℕ) : TraceCircle τ l→ PhysicalCircle τ l
  | Sum.inl c=>Sum.inl c
  | Sum.inr (Sum.inl b)=>Sum.inr (Sum.inl (b,0))
  | Sum.inr (Sum.inr g)=>Sum.inr (Sum.inr g)

 theorem tracedPhysicalCircle_section (τ : Fin K→ FramedShape) (l : Fin K→ℕ) (y : TraceCircle τ l) :
    tracedPhysicalCircle τ l (tracePhysicalSection τ l y)=y:=by
  cases y with
  | inl y=>rfl
  | inr y=>cases y <;> rfl

 theorem section_tracedPhysicalCircle_related (τ : Fin K→ FramedShape) (k : Fin K→ Fin 3)
    (l : Fin K→ℕ) (P : RawPairing τ k l) (x : PhysicalCircle τ l) :
    (generatedCircleSetoid τ k l nextIndex P).r
      (tracePhysicalSection τ l (tracedPhysicalCircle τ l x)) x:=by
  cases x with
  | inl x=>exact (generatedCircleSetoid τ k l nextIndex P).refl _
  | inr x=>
    cases x with
    | inr x=>exact (generatedCircleSetoid τ k l nextIndex P).refl _
    | inl x=>
      rcases x with ⟨b,u⟩
      fin_cases u
      · exact (generatedCircleSetoid τ k l nextIndex P).refl _
      · exact (generatedCircleSetoid τ k l nextIndex P).symm (generatedCircleSetoid_trace τ k l nextIndex P b)

 theorem generatedCircle_le_traceImageLabel (τ : Fin K→ FramedShape) (k : Fin K→ Fin 3)
    (l : Fin K→ℕ) (P : RawPairing τ k l) :
    generatedCircleSetoid τ k l nextIndex P≤ Setoid.ker
      (fun x=>Quotient.mk (imageSetoid (rawSlotMatching τ k l P) (tracedSlotCircle τ k l))
        (tracedPhysicalCircle τ l x)):=by
  apply Setoid.eqvGen_le
  intro a b h
  cases h with
  | mate z=>exact Quotient.sound (Relation.EqvGen.rel _ _ (EdgeStep.edge z))
  | trace b=>rfl

noncomputable def circleToTraceImage (τ : Fin K→ FramedShape) (k : Fin K→ Fin 3)
    (l : Fin K→ℕ) (P : RawPairing τ k l) :
    Quotient (generatedCircleSetoid τ k l nextIndex P)→
      Quotient (imageSetoid (rawSlotMatching τ k l P) (tracedSlotCircle τ k l)):=
  Quotient.lift (fun x=>Quotient.mk _ (tracedPhysicalCircle τ l x))
    (fun _ _ h=>generatedCircle_le_traceImageLabel τ k l P h)

 theorem traceImage_le_sectionClass (τ : Fin K→ FramedShape) (k : Fin K→ Fin 3)
    (l : Fin K→ℕ) (P : RawPairing τ k l) :
    imageSetoid (rawSlotMatching τ k l P) (tracedSlotCircle τ k l)≤ Setoid.ker
      (fun y=>Quotient.mk (generatedCircleSetoid τ k l nextIndex P) (tracePhysicalSection τ l y)):=by
  apply Setoid.eqvGen_le
  intro a b h
  cases h with
  | edge z=>
    let R:=generatedCircleSetoid τ k l nextIndex P
    exact Quotient.sound (R.trans
      (section_tracedPhysicalCircle_related τ k l P (factorCircle τ l (P.val z).1))
      (R.trans (generatedCircleSetoid_mate τ k l nextIndex P z)
        (R.symm (section_tracedPhysicalCircle_related τ k l P (factorCircle τ l z.1)))))

noncomputable def traceImageToCircle (τ : Fin K→ FramedShape) (k : Fin K→ Fin 3)
    (l : Fin K→ℕ) (P : RawPairing τ k l) :
    Quotient (imageSetoid (rawSlotMatching τ k l P) (tracedSlotCircle τ k l))→
      Quotient (generatedCircleSetoid τ k l nextIndex P):=
  Quotient.lift (fun y=>Quotient.mk _ (tracePhysicalSection τ l y))
    (fun _ _ h=>traceImage_le_sectionClass τ k l P h)

noncomputable def generatedCircleTraceImageEquiv (τ : Fin K→ FramedShape) (k : Fin K→ Fin 3)
    (l : Fin K→ℕ) (P : RawPairing τ k l) :
    Quotient (generatedCircleSetoid τ k l nextIndex P)≃
      Quotient (imageSetoid (rawSlotMatching τ k l P) (tracedSlotCircle τ k l)) where
  toFun:=circleToTraceImage τ k l P
  invFun:=traceImageToCircle τ k l P
  left_inv q:=by
    induction q using Quotient.inductionOn with
    | h x=>exact Quotient.sound (section_tracedPhysicalCircle_related τ k l P x)
  right_inv q:=by
    induction q using Quotient.inductionOn with
    | h y=>
      exact congrArg (Quotient.mk (imageSetoid (rawSlotMatching τ k l P) (tracedSlotCircle τ k l))) (tracedPhysicalCircle_section τ l y)

noncomputable def ghostToEmptyTraceCircle (τ : Fin K→ FramedShape) (k : Fin K→ Fin 3) (l : Fin K→ℕ)
    (c : SourceGhost τ k) : {y : TraceCircle τ l //y∉Set.range (tracedSlotCircle τ k l)}:=by
  refine ⟨Sum.inl c.val,?_⟩
  rintro ⟨z,hz⟩
  have hp:=(tracedPhysicalCircle_source_iff τ l (factorCircle τ l z.1) c.val).mp hz
  exact sourceCircleGhost_has_no_original_slot τ k l c.val.1 c.val.2 c.property z hp

 theorem ghostToEmptyTraceCircle_injective (τ : Fin K→ FramedShape) (k : Fin K→ Fin 3) (l : Fin K→ℕ) :
    Function.Injective (ghostToEmptyTraceCircle τ k l):=by
  intro c d h
  apply Subtype.ext
  exact Sum.inl.inj (congrArg Subtype.val h)

 theorem ghostToEmptyTraceCircle_surjective (τ : Fin K→ FramedShape) (k : Fin K→ Fin 3) (l : Fin K→ℕ)
    (G : ∀b,SourceGeometry (τ b)) : Function.Surjective (ghostToEmptyTraceCircle τ k l):=by
  rintro ⟨c,hc⟩
  cases c with
  | inl c=>
    rcases c with ⟨b,c⟩
    have hg : sourceCircleGhost (τ b) (k b) c:=by
      by_contra hn
      obtain ⟨z,hz⟩:=SourceGeometry.sourceCircle_has_original_slot τ k l G b c hn
      apply hc
      refine ⟨z,?_⟩
      change tracedPhysicalCircle τ l (factorCircle τ l z.1)=_
      rw [hz]
      rfl
    exact ⟨⟨⟨b,c⟩,hg⟩,Subtype.ext rfl⟩
  | inr c=>
    cases c with
    | inl b=>
      exfalso
      exact hc ⟨outerSlot τ k l b 0,outerSlot_zero_circle τ k l b⟩
    | inr g=>
      rcases g with ⟨b,e,u⟩
      exfalso
      apply hc
      refine ⟨freeOutgoingSlot τ k l b e u,?_⟩
      unfold tracedSlotCircle
      rw [freeOutgoingSlot_circle]
      rfl

noncomputable def emptyTraceCircleEquiv (τ : Fin K→ FramedShape) (k : Fin K→ Fin 3) (l : Fin K→ℕ)
    (G : ∀b,SourceGeometry (τ b)) :
    {y : TraceCircle τ l //y∉Set.range (tracedSlotCircle τ k l)}≃SourceGhost τ k:=
  (Equiv.ofBijective (ghostToEmptyTraceCircle τ k l)
    ⟨ghostToEmptyTraceCircle_injective τ k l,ghostToEmptyTraceCircle_surjective τ k l G⟩).symm

 theorem generatedCircleCount_eq_pair_add_ghost (τ : Fin K→ FramedShape) (k : Fin K→ Fin 3)
    (l : Fin K→ℕ) (G : ∀b,SourceGeometry (τ b)) (P : RawPairing τ k l) :
    generatedCircleCount τ k l nextIndex P=
      Nat.card (Quotient (pairSetoid (rawSlotMatching τ k l P) (circleMatching τ k l G)))+
        Nat.card (SourceGhost τ k):=by
  calc
    _=Nat.card (Quotient (imageSetoid (rawSlotMatching τ k l P) (tracedSlotCircle τ k l))):=
      Nat.card_congr (generatedCircleTraceImageEquiv τ k l P)
    _=Nat.card (Quotient (pairSetoid (rawSlotMatching τ k l P) (circleMatching τ k l G)))+
        Nat.card {y : TraceCircle τ l //y∉Set.range (tracedSlotCircle τ k l)}:=
      imageQuotient_card (rawSlotMatching τ k l P) (circleMatching τ k l G)
        (tracedSlotCircle τ k l) (tracedSlotCircle_eq_iff_matching τ k l G)
    _=_:=by rw [Nat.card_congr (emptyTraceCircleEquiv τ k l G)]

end EllipsoidFitting.Graph.VerticalRootPairGramWick.RootPairTrace

end

/-! ## `circle_continuation` -/

section

/-! Original jacket circle cost is bounded by the actual generated
physical-circle cost. Each occupied traced circle has its literal
physical section; extra source ghosts and duplicated outer trace ports
stay in the actual physical diagram. Their costs are never discarded
through an asserted equality of the two support cardinalities. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.RootPairTrace
open InitialWrapHermite HorizontalSpaceSupport OriginalEstimatesProof MatchingFiber MatchingEdges FiniteIncidence
variable {K : ℕ}
noncomputable local instance traceCircleCostEdgeFintype {X : Type} [Finite X]
    (Q : Wick.Pairing (id : X→ X)) : Fintype (Edge Q):=Fintype.ofFinite _

noncomputable def circleEdgeToTrace (τ : Fin K→ FramedShape) (k : Fin K→ Fin 3)
    (l : Fin K→ℕ) (G : ∀b,SourceGeometry (τ b)) : Edge (circleMatching τ k l G)→ TraceCircle τ l:=
  Quotient.lift (tracedSlotCircle τ k l)
    (fun x y h=>(tracedSlotCircle_eq_iff_matching τ k l G x y).mpr h)

 theorem circleEdgeToTrace_edgeOf (τ : Fin K→ FramedShape) (k : Fin K→ Fin 3)
    (l : Fin K→ℕ) (G : ∀b,SourceGeometry (τ b)) (z : GlobalSlots (productDegree τ k l)) :
    circleEdgeToTrace τ k l G (edgeOf (circleMatching τ k l G) z)=tracedSlotCircle τ k l z :=rfl

 theorem circleEdgeToTrace_endpoint0 (τ : Fin K→ FramedShape) (k : Fin K→ Fin 3)
    (l : Fin K→ℕ) (G : ∀b,SourceGeometry (τ b)) (a : Edge (circleMatching τ k l G)) :
    circleEdgeToTrace τ k l G a=tracedSlotCircle τ k l (endpoint0 (circleMatching τ k l G) a) :=by
  exact (congrArg (circleEdgeToTrace τ k l G) (edgeOf_endpoint0 (circleMatching τ k l G) a)).symm

noncomputable def circleEdgePhysicalEmbedding (τ : Fin K→ FramedShape) (k : Fin K→ Fin 3)
    (l : Fin K→ℕ) (G : ∀b,SourceGeometry (τ b)) : Edge (circleMatching τ k l G)↪PhysicalCircle τ l where
  toFun a:=tracePhysicalSection τ l (circleEdgeToTrace τ k l G a)
  inj' a b he:=by
    have ht:=congrArg (tracedPhysicalCircle τ l) he
    simp only [tracedPhysicalCircle_section] at ht
    rw [circleEdgeToTrace_endpoint0,circleEdgeToTrace_endpoint0] at ht
    have hm:=(tracedSlotCircle_eq_iff_matching τ k l G _ _).mp ht
    exact (edgeOf_endpoint0 (circleMatching τ k l G) a).symm.trans
      ((Quotient.sound hm).trans (edgeOf_endpoint0 (circleMatching τ k l G) b))

 theorem circleEdgePhysicalEmbedding_edgeOf (τ : Fin K→ FramedShape) (k : Fin K→ Fin 3)
    (l : Fin K→ℕ) (G : ∀b,SourceGeometry (τ b)) (z : GlobalSlots (productDegree τ k l)) :
    circleEdgePhysicalEmbedding τ k l G (edgeOf (circleMatching τ k l G) z)=
      tracePhysicalSection τ l (tracedSlotCircle τ k l z) :=rfl

 theorem circleEdgeImage_forward (τ : Fin K→ FramedShape) (k : Fin K→ Fin 3)
    (l : Fin K→ℕ) (G : ∀b,SourceGeometry (τ b)) (P : RawPairing τ k l) :
    imageSetoid (rawSlotMatching τ k l P) (edgeOf (circleMatching τ k l G))≤
      Setoid.comap (circleEdgePhysicalEmbedding τ k l G) (generatedCircleSetoid τ k l nextIndex P) :=by
  apply Setoid.eqvGen_le
  intro a b h
  cases h with
  | edge z=>
    change (generatedCircleSetoid τ k l nextIndex P).r
      (tracePhysicalSection τ l (tracedSlotCircle τ k l ((rawSlotMatching τ k l P).val z)))
      (tracePhysicalSection τ l (tracedSlotCircle τ k l z))
    exact Quotient.exact (traceImage_le_sectionClass τ k l P
      (Relation.EqvGen.rel _ _ (EdgeStep.edge z)))

 theorem circleEdgeImage_iff (τ : Fin K→ FramedShape) (k : Fin K→ Fin 3)
    (l : Fin K→ℕ) (G : ∀b,SourceGeometry (τ b)) (P : RawPairing τ k l)
    (a b : Edge (circleMatching τ k l G)) :
    (imageSetoid (rawSlotMatching τ k l P) (edgeOf (circleMatching τ k l G))).r a b ↔
      (generatedCircleSetoid τ k l nextIndex P).r
        (circleEdgePhysicalEmbedding τ k l G a) (circleEdgePhysicalEmbedding τ k l G b) :=by
  constructor
  · intro h
    exact circleEdgeImage_forward τ k l G P h
  · intro h
    let Q:=circleMatching τ k l G
    let T:=rawSlotMatching τ k l P
    let tc:=tracedSlotCircle τ k l
    have ht:=generatedCircle_le_traceImageLabel τ k l P h
    change Quotient.mk (imageSetoid T tc)
      (tracedPhysicalCircle τ l (tracePhysicalSection τ l (circleEdgeToTrace τ k l G a)))=
      Quotient.mk (imageSetoid T tc)
      (tracedPhysicalCircle τ l (tracePhysicalSection τ l (circleEdgeToTrace τ k l G b))) at ht
    rw [tracedPhysicalCircle_section,tracedPhysicalCircle_section,
      circleEdgeToTrace_endpoint0,circleEdgeToTrace_endpoint0] at ht
    have hp:=congrArg (imageToParts T Q tc (tracedSlotCircle_eq_iff_matching τ k l G)) ht
    change fiberLabel T Q tc (tc (endpoint0 Q a))=fiberLabel T Q tc (tc (endpoint0 Q b)) at hp
    rw [fiberLabel_image T Q tc (tracedSlotCircle_eq_iff_matching τ k l G),
      fiberLabel_image T Q tc (tracedSlotCircle_eq_iff_matching τ k l G)] at hp
    have hr : (pairSetoid T Q).r (endpoint0 Q a) (endpoint0 Q b):=Quotient.exact (Sum.inl.inj hp)
    have he:=pairSetoid_le_image T Q (edgeOf Q) (fun x y=>Quotient.eq) hr
    change Quotient.mk (imageSetoid T (edgeOf Q)) (edgeOf Q (endpoint0 Q a))=
      Quotient.mk (imageSetoid T (edgeOf Q)) (edgeOf Q (endpoint0 Q b)) at he
    rw [edgeOf_endpoint0,edgeOf_endpoint0] at he
    exact Quotient.exact he

 theorem circle_edge_continuation_le_generated (τ : Fin K→ FramedShape) (k : Fin K→ Fin 3)
    (l : Fin K→ℕ) (G : ∀b,SourceGeometry (τ b)) (P : RawPairing τ k l) :
    quotientContinuationCost (imageSetoid (rawSlotMatching τ k l P) (edgeOf (circleMatching τ k l G)))≤
      generatedCircleContinuationCost τ k l nextIndex P :=by
  exact quotientContinuationCost_le_embedding
    (imageSetoid (rawSlotMatching τ k l P) (edgeOf (circleMatching τ k l G)))
    (generatedCircleSetoid τ k l nextIndex P) (circleEdgePhysicalEmbedding τ k l G)
    (circleEdgeImage_iff τ k l G P)
end EllipsoidFitting.Graph.VerticalRootPairGramWick.RootPairTrace

end
