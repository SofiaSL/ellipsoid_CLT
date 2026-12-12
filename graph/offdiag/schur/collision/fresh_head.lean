import graph.offdiag.schur.collision.trace_fault_geometry
import graph.offdiag.schur.collision.identified_source_receiver

/-!
# Fresh head

This module collects the following parts, each in its own section:

- `fresh_head_cover`: The fresh-sample branch of the actual terminal collision OR. All terms use one original H1-colored pairing and its complete numerical palette. Equality of numerical labels is never promoted to equalit
- `fresh_head_support_count`: Finite actual supported palettes for the fresh-head cover. Geometry faults remain explicit raw predicates. The distinct-class count is used once at a fixed normal head, with no independence between he
-/

/-! ## `fresh_head_cover` -/

section

/-! The fresh-sample branch of the actual terminal collision OR.
All terms use one original H1-colored pairing and its complete numerical
palette. Equality of numerical labels is never promoted to equality of
generated classes. The constant terminal branch is included by headSlot. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.CompensatedHeadPath.CollisionHead.Terminal.TracePhysical.FreshHead
open InitialWrapHermite HorizontalSpaceSupport MatchingEdges
variable {K d m : ℕ}

noncomputable def incomingColumn (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l)
    (X : GeneratedLabels τ l P d m) (b : Fin K) (u : Fin 2) : Fin d :=
  (coordinate τ l X.data X.query (headSlot τ l hshape b (0,u)).1).2

def FreshSample (τ : Fin K → FramedShape) (l : Fin K → ℕ) (P : RawPairing τ l)
    (X : GeneratedLabels τ l P d m) (b : Fin K) : Prop :=
  Terminal.path (X.data b) (Fin.last (l b))∉Set.range (Terminal.rows (X.data b))

/-- This is the ORIGINAL collisionGate, evaluated at the actual four
terminal coordinates. In particular its first disjunct is not discarded
until FreshSample is used. -/
def LiteralCollisionGate (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l)
    (X : GeneratedLabels τ l P d m) (b : Fin K) : Prop :=
  collisionGate (τ b) (Terminal.path (X.data b) (Fin.last (l b)))
    (Terminal.rows (X.data b)) (Terminal.circles (X.data b))
    (incomingColumn τ l hshape P X b 0) (incomingColumn τ l hshape P X b 1)

def SurvivingHead (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (P : RawPairing τ l) (b : Fin K) : Prop :=
  ¬Wick.CopyIsolated (headMark τ l) P (some b)

noncomputable def incomingCircleClassCard (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l)
    (b : Fin K) (u : Fin 2) : ℕ :=
  Nat.card {c : Circle τ l //Quotient.mk (circleSetoid τ l P) c=
    Quotient.mk (circleSetoid τ l P) (headCircle τ l hshape b u)}

def PortFault (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l)
    (b : Fin K) (u : Fin 2) : Prop :=
  headSlot τ l hshape b (0,u)∈largePairSlots (rawMatching τ l P) (angularMatching τ l hshape) ∨
    incomingCircleClassCard τ l hshape P b u ≠ 2

def HeadFault (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l) (b : Fin K) : Prop :=
  ∃u : Fin 2,PortFault τ l hshape P b u

/-- The witness addresses are the two genuine incoming head ports and
one ORIGINAL source-circle address of the same source copy. -/
theorem fresh_literal_gate_iff_coordinate_collision
    (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l)
    (X : GeneratedLabels τ l P d m) (b : Fin K) (hfresh : FreshSample τ l P X b) :
    LiteralCollisionGate τ l hshape P X b  ↔ 
      ∃u : Fin 2,∃t : Fin ((τ b).interior+2),
        incomingColumn τ l hshape P X b u=Terminal.circles (X.data b) t := by
  unfold LiteralCollisionGate collisionGate
  constructor
  · intro h
    rcases h with ha|hq|hr
    · exact False.elim (hfresh ha)
    · obtain ⟨t,ht⟩ := hq
      exact ⟨0,t,ht.symm⟩
    · obtain ⟨t,ht⟩ := hr
      exact ⟨1,t,ht.symm⟩
  · rintro ⟨u,t,ht⟩
    fin_cases u
    · exact Or.inr (Or.inl ⟨t,ht.symm⟩)
    · exact Or.inr (Or.inr ⟨t,ht.symm⟩)

/-- For a fixed ACTUAL collision address, either its own raw geometry
is exceptional or the numerical equality is between DISTINCT classes.
The forbidden identified/normal branch forces the sample into SAME S. -/
theorem fresh_head_collision_address_cover
    (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l)
    (X : GeneratedLabels τ l P d m) (b : Fin K) (u : Fin 2)
    (t : Fin ((τ b).interior+2))
    (hfresh : FreshSample τ l P X b) (hsurv : SurvivingHead τ l P b)
    (hcollision : incomingColumn τ l hshape P X b u=Terminal.circles (X.data b) t) :
    PortFault τ l hshape P b u ∨ DistinctHeadSourceCollision τ l P hshape b X := by
  by_cases hlarge : headSlot τ l hshape b (0,u)∈
      largePairSlots (rawMatching τ l P) (angularMatching τ l hshape)
  · exact Or.inl (Or.inl hlarge)
  by_cases hnormal : incomingCircleClassCard τ l hshape P b u=2
  · by_cases hident : Quotient.mk (circleSetoid τ l P) (.inl ⟨b,t⟩)=
        Quotient.mk (circleSetoid τ l P) (headCircle τ l hshape b u)
    · have hmem := normal_identified_source_head_sample_mem_range
        τ l hshape P X.toNumeric b u t hsurv hlarge hident hnormal
      exact False.elim (hfresh hmem)
    · exact Or.inr ⟨u,t,(fun h => hident h.symm),hcollision⟩
  · exact Or.inl (Or.inr hnormal)

/-- The genuine complete Some-b survivor and ORIGINAL collision gate
supply this cover. No source occupancy, normality, or label independence
is introduced as a substitute assumption. -/
theorem fresh_head_cover
    (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l)
    (X : GeneratedLabels τ l P d m) (b : Fin K)
    (hfresh : FreshSample τ l P X b) (hsurv : SurvivingHead τ l P b)
    (hgate : LiteralCollisionGate τ l hshape P X b) :
    HeadFault τ l hshape P b ∨ DistinctHeadSourceCollision τ l P hshape b X := by
  obtain ⟨u,t,ht⟩ := (fresh_literal_gate_iff_coordinate_collision τ l hshape P X b hfresh).mp hgate
  rcases fresh_head_collision_address_cover τ l hshape P X b u t hfresh hsurv ht with h|h
  · exact Or.inl ⟨u,h⟩
  · exact Or.inr h

/-- Normality on both actual incoming ports closes the identified branch
without removing any source/Gram/output numerical coincidences. -/
theorem fresh_normal_head_has_distinct_collision
    (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l)
    (X : GeneratedLabels τ l P d m) (b : Fin K)
    (hfresh : FreshSample τ l P X b) (hsurv : SurvivingHead τ l P b)
    (hgate : LiteralCollisionGate τ l hshape P X b) (hnormal : ¬HeadFault τ l hshape P b) :
    DistinctHeadSourceCollision τ l P hshape b X :=
  (fresh_head_cover τ l hshape P X b hfresh hsurv hgate).resolve_left hnormal

end EllipsoidFitting.Graph.CompressedLiftGram.CompensatedHeadPath.CollisionHead.Terminal.TracePhysical.FreshHead

end

/-! ## `fresh_head_support_count` -/

section

/-! Finite actual supported palettes for the fresh-head cover.
Geometry faults remain explicit raw predicates. The distinct-class count
is used once at a fixed normal head, with no independence between heads,
no extra source addresses, and no unproved deficit rate for the fault set. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.CompensatedHeadPath.CollisionHead.Terminal.TracePhysical.FreshHead
open InitialWrapHermite HorizontalSpaceSupport MatchingEdges
variable {K d m : ℕ}

section Actual
variable (τ : Fin K → FramedShape) (l : Fin K → ℕ)
  (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l)

abbrev HeadSupportedLabels (b : Fin K) (d m : ℕ) :=
  {X : GeneratedLabels τ l P d m //
    FreshSample τ l P X b ∧ SurvivingHead τ l P b ∧ LiteralCollisionGate τ l hshape P X b}
abbrev FaultHeadSupportedLabels (b : Fin K) (d m : ℕ) :=
  {_X : HeadSupportedLabels τ l hshape P b d m //HeadFault τ l hshape P b}
abbrev NormalHeadSupportedLabels (b : Fin K) (d m : ℕ) :=
  {_X : HeadSupportedLabels τ l hshape P b d m //¬HeadFault τ l hshape P b}

noncomputable local instance supportedHeadFintype (b : Fin K) :
    Fintype (HeadSupportedLabels τ l hshape P b d m) := Fintype.ofFinite _
noncomputable local instance supportedFaultHeadFintype (b : Fin K) :
    Fintype (FaultHeadSupportedLabels τ l hshape P b d m) := Fintype.ofFinite _
noncomputable local instance supportedNormalHeadFintype (b : Fin K) :
    Fintype (NormalHeadSupportedLabels τ l hshape P b d m) := Fintype.ofFinite _

/-- Exact finite partition; a label with several collision witnesses is
still present once, on the unique raw fault side or its complement. -/
noncomputable def headSupportSplitEquiv (b : Fin K) :
    FaultHeadSupportedLabels τ l hshape P b d m ⊕ NormalHeadSupportedLabels τ l hshape P b d m ≃
      HeadSupportedLabels τ l hshape P b d m :=
  Equiv.sumCompl (fun _ : HeadSupportedLabels τ l hshape P b d m => HeadFault τ l hshape P b)

theorem headSupport_card_eq_fault_add_normal (b : Fin K) :
    Nat.card (HeadSupportedLabels τ l hshape P b d m)=
      Nat.card (FaultHeadSupportedLabels τ l hshape P b d m)+
        Nat.card (NormalHeadSupportedLabels τ l hshape P b d m) := by
  rw [←Nat.card_congr (headSupportSplitEquiv (d := d) (m := m) τ l hshape P b),Nat.card_sum]

noncomputable def normalSupportToDistinct (b : Fin K)
    (X : NormalHeadSupportedLabels τ l hshape P b d m) :
    {X : GeneratedLabels τ l P d m //DistinctHeadSourceCollision τ l P hshape b X} :=
  ⟨X.val.val,fresh_normal_head_has_distinct_collision τ l hshape P X.val.val b
    X.val.property.1 X.val.property.2.1 X.val.property.2.2 X.property⟩

theorem normalSupportToDistinct_injective (b : Fin K) :
    Function.Injective (normalSupportToDistinct (d := d) (m := m) τ l hshape P b) := by
  intro X Y h
  have he : X.val.val=Y.val.val := congrArg
    (fun Z : {X : GeneratedLabels τ l P d m //DistinctHeadSourceCollision τ l P hshape b X} => Z.val) h
  apply Subtype.ext
  exact Subtype.ext he

theorem normalHeadSupport_card_le (b : Fin K) :
    Nat.card (NormalHeadSupportedLabels τ l hshape P b d m)  ≤ 
      (2*((τ b).interior+2))*
        (m^Nat.card (RowClass τ l P)*d^(Nat.card (CircleClass τ l P)-1)) :=
  (Nat.card_le_card_of_injective _ (normalSupportToDistinct_injective τ l hshape P b)).trans
    (distinctHeadSourceCollision_card_le τ l P hshape b)

/-- The fault side is bounded only by its actual palette here. In
particular this theorem supplies no hidden continuation or excess charge. -/
theorem faultHeadSupport_card_le (b : Fin K) :
    Nat.card (FaultHeadSupportedLabels τ l hshape P b d m)  ≤ 
      if HeadFault τ l hshape P b then
        m^Nat.card (RowClass τ l P)*d^Nat.card (CircleClass τ l P) else 0 := by
  by_cases hb : HeadFault τ l hshape P b
  · rw [ite_eq_left hb]
    have hi : Function.Injective (fun X : FaultHeadSupportedLabels τ l hshape P b d m => X.val.val) := by
      intro X Y h
      apply Subtype.ext
      exact Subtype.ext h
    exact (Nat.card_le_card_of_injective _ hi).trans (generatedLabels_card_le (τ := τ) (l := l) (P := P))
  · rw [ite_eq_right hb]
    let : IsEmpty (FaultHeadSupportedLabels τ l hshape P b d m) := ⟨fun X => hb X.property⟩
    simp only [Nat.card_of_isEmpty,Nat.le_refl]

theorem headSupport_card_le_partition_bound (b : Fin K) :
    Nat.card (HeadSupportedLabels τ l hshape P b d m)  ≤ 
      (if HeadFault τ l hshape P b then
        m^Nat.card (RowClass τ l P)*d^Nat.card (CircleClass τ l P) else 0)+
      (2*((τ b).interior+2))*(m^Nat.card (RowClass τ l P)*d^(Nat.card (CircleClass τ l P)-1)) := by
  rw [headSupport_card_eq_fault_add_normal]
  exact Nat.add_le_add (faultHeadSupport_card_le τ l hshape P b) (normalHeadSupport_card_le τ l hshape P b)

/-- The sharper piecewise count uses one actual head and preserves the
full source/Gram/output proper palette in both branches. -/
theorem headSupport_card_le (b : Fin K) :
    Nat.card (HeadSupportedLabels τ l hshape P b d m)  ≤ 
      if HeadFault τ l hshape P b then
        m^Nat.card (RowClass τ l P)*d^Nat.card (CircleClass τ l P)
      else (2*((τ b).interior+2))*(m^Nat.card (RowClass τ l P)*d^(Nat.card (CircleClass τ l P)-1)) := by
  by_cases hb : HeadFault τ l hshape P b
  · rw [ite_eq_left hb]
    have hi : Function.Injective (fun X : HeadSupportedLabels τ l hshape P b d m => X.val) :=
      fun _ _ h => Subtype.ext h
    exact (Nat.card_le_card_of_injective _ hi).trans (generatedLabels_card_le (τ := τ) (l := l) (P := P))
  · rw [ite_eq_right hb]
    let enc : HeadSupportedLabels τ l hshape P b d m →
        {X : GeneratedLabels τ l P d m //DistinctHeadSourceCollision τ l P hshape b X} :=
      fun X => ⟨X.val,fresh_normal_head_has_distinct_collision τ l hshape P X.val b
        X.property.1 X.property.2.1 X.property.2.2 hb⟩
    have hi : Function.Injective enc := by
      intro X Y h
      have he : X.val=Y.val := congrArg
        (fun Z : {X : GeneratedLabels τ l P d m //DistinctHeadSourceCollision τ l P hshape b X} => Z.val) h
      exact Subtype.ext he
    exact (Nat.card_le_card_of_injective enc hi).trans
      (distinctHeadSourceCollision_card_le τ l P hshape b)

/-- The entire original label datum is shared between all the head
conditions. This is not a product of per-head numerical palettes. -/
abbrev GlobalSupportedLabels (d m : ℕ) :=
  {X : GeneratedLabels τ l P d m //∀b : Fin K,
    FreshSample τ l P X b ∧ SurvivingHead τ l P b ∧ LiteralCollisionGate τ l hshape P X b}

noncomputable local instance supportedGlobalFintype :
    Fintype (GlobalSupportedLabels τ l hshape P d m) := Fintype.ofFinite _

/-- Existence and selection depend ONLY on the actual raw geometry. -/
def HasNormalHead : Prop := ∃b : Fin K,¬HeadFault τ l hshape P b
noncomputable def chosenNormalHead (h : HasNormalHead τ l hshape P) : Fin K := Classical.choose h

theorem chosenNormalHead_spec (h : HasNormalHead τ l hshape P) :
    ¬HeadFault τ l hshape P (chosenNormalHead τ l hshape P h) := Classical.choose_spec h

abbrev GlobalCaseCode (d m : ℕ) := GeneratedLabels τ l P d m ⊕
  (Σb : Fin K,{X : GeneratedLabels τ l P d m //DistinctHeadSourceCollision τ l P hshape b X})

/-- This is a computed one-branch code. When a normal head exists, its
address is fixed by P, not chosen independently for every label. -/
noncomputable def globalSupportCode (X : GlobalSupportedLabels τ l hshape P d m) :
    GlobalCaseCode τ l hshape P d m :=
  if h : HasNormalHead τ l hshape P then
    .inr ⟨chosenNormalHead τ l hshape P h,X.val,
      fresh_normal_head_has_distinct_collision τ l hshape P X.val (chosenNormalHead τ l hshape P h)
        (X.property _).1 (X.property _).2.1 (X.property _).2.2 (chosenNormalHead_spec τ l hshape P h)⟩
  else .inl X.val

def globalCaseCodeLabels (c : GlobalCaseCode τ l hshape P d m) : GeneratedLabels τ l P d m :=
  match c with | .inl X => X | .inr ⟨_,X⟩ => X.val

theorem globalCaseCodeLabels_supportCode (X : GlobalSupportedLabels τ l hshape P d m) :
    globalCaseCodeLabels τ l hshape P (globalSupportCode τ l hshape P X)=X.val := by
  by_cases h : HasNormalHead τ l hshape P <;>
    simp only [globalSupportCode,h,dite_true,dite_false,globalCaseCodeLabels]

theorem globalSupportCode_injective : Function.Injective (globalSupportCode (d := d) (m := m) τ l hshape P) := by
  intro X Y h
  apply Subtype.ext
  have he := congrArg (globalCaseCodeLabels τ l hshape P) h
  simpa only [globalCaseCodeLabels_supportCode] using he

/-- At one fixed normal head the original palette pays only the actual
2*(interior+2) collision addresses. It does not pay a second head-choice
factor or multiply distinct-class gains across correlated heads. -/
theorem globalSupport_card_le_at_normal_head (b : Fin K) (hb : ¬HeadFault τ l hshape P b) :
    Nat.card (GlobalSupportedLabels τ l hshape P d m)  ≤ 
      (2*((τ b).interior+2))*(m^Nat.card (RowClass τ l P)*d^(Nat.card (CircleClass τ l P)-1)) := by
  let enc : GlobalSupportedLabels τ l hshape P d m →
      {X : GeneratedLabels τ l P d m //DistinctHeadSourceCollision τ l P hshape b X} :=
    fun X => ⟨X.val,fresh_normal_head_has_distinct_collision τ l hshape P X.val b
      (X.property b).1 (X.property b).2.1 (X.property b).2.2 hb⟩
  have hi : Function.Injective enc := by
    intro X Y h
    have he : X.val=Y.val := congrArg
      (fun Z : {X : GeneratedLabels τ l P d m //DistinctHeadSourceCollision τ l P hshape b X} => Z.val) h
    exact Subtype.ext he
  exact (Nat.card_le_card_of_injective enc hi).trans
    (distinctHeadSourceCollision_card_le τ l P hshape b)

/-- Honest complete finite case bound. The all-fault branch is left at
its actual ambient class count until a genuine geometry charge is proved.
K=0 belongs to that branch and introduces no fictitious selected head. -/
theorem globalSupport_card_le :
    Nat.card (GlobalSupportedLabels τ l hshape P d m)  ≤ 
      if h : HasNormalHead τ l hshape P then
        (2*((τ (chosenNormalHead τ l hshape P h)).interior+2))*
          (m^Nat.card (RowClass τ l P)*d^(Nat.card (CircleClass τ l P)-1))
      else m^Nat.card (RowClass τ l P)*d^Nat.card (CircleClass τ l P) := by
  by_cases h : HasNormalHead τ l hshape P
  · rw [dite_eq_left h]
    exact globalSupport_card_le_at_normal_head τ l hshape P _ (chosenNormalHead_spec τ l hshape P h)
  · rw [dite_eq_right h]
    have hi : Function.Injective (fun X : GlobalSupportedLabels τ l hshape P d m => X.val) :=
      fun _ _ h => Subtype.ext h
    exact (Nat.card_le_card_of_injective _ hi).trans (generatedLabels_card_le (τ := τ) (l := l) (P := P))

end Actual
end EllipsoidFitting.Graph.CompressedLiftGram.CompensatedHeadPath.CollisionHead.Terminal.TracePhysical.FreshHead

end
